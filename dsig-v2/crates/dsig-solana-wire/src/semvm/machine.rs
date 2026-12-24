// SPDX-License-Identifier: AGPL-3.0-or-later
//! The check of a transparent `SemVm` proof in as many calls as it takes.
//!
//! A check is an account: the proof, and how far the check has come. The proof is the words its transcript absorbs, in order, and
//! then the openings of its trees. A call goes on from where the last one stopped, spending what [`price`] says each unit
//! of work costs until the next one does not fit; nothing reads the transaction's meter.
//!
//! 1. The key's program runs on the absorbed and the drawn words, and every value it checks is zero. The transcript is run over the
//!    words as the program comes to need them, and the drawn words are kept. The header's words are the key's, but for the
//!    statement's that vary and the root: the check takes them from its key, and nobody writes them ([`written_from`]). So with
//!    words the transcript absorbs that the check has computed by then, the claim batch's count and the values of its claims: the
//!    program lays them ([`op::LAID`]), and a proof has none of them.
//! 2. The openings: each queried fiber is folded and hashed, each tree climbed to its root, and the last folds are the final
//!    polynomial's values.
//!
//! The proof arrives in pieces, in any order, while it is checked ([`super::pieces`]): a call goes on over the words that are there in order from
//! the first, and a word that is there is not written again. So calls are alike: any number may be sent at once, each goes on from whichever ran
//! before it, and one that finds nothing to go on with, or the check done, does nothing.
//!
//! The program is `PanZk.Zkvm.TransparentRun`'s for each coprocessor and the claim batch, made smaller ([`super::key`]), and
//! the arithmetic of the opening. The challenge field is `GF(2^192)`, three words a value over `GF(2^64)`. Field values are in the tower
//! basis of [`crate::field`]; the proof's are not, and are mapped as they are read.

use crate::field::{Ext3, GF2_64, PreMulGf64, SlabExt, ext3_combine, ext3_forms, gf64_mul};
use crate::keccak::{Digest, Keccak256Oracle};

pub const KEY_MAGIC: u64 = u64::from_le_bytes(*b"SSQSVK07");
/// The rows of the circuits that keys run over ([`super::key::book`]).
pub const BOOK_MAGIC: u64 = u64::from_le_bytes(*b"SSQROWS1");
pub const CHECK_MAGIC: u64 = u64::from_le_bytes(*b"SSQCHK04");
/// Words of a value of the challenge field, `GF(2^192)`.
pub const LIMBS: usize = 3;

/// The words of a key before its tables, by name.
pub mod k {
    pub const MAGIC: usize = 0;
    /// Words the transcript absorbs, and of those the header's.
    pub const ABSORBED: usize = 1;
    pub const HEADER: usize = 2;
    /// Where the statement's words are in the header, and the root's.
    pub const STATEMENT: usize = 3;
    pub const ROOT: usize = 4;
    /// The header's words; a word for each run of equal turns of the transcript, the words of the proof absorbed, then those drawn, 16
    /// bits each, and how many turns ([`super::LAID_TURN`] marks one that absorbs laid words after the proof's, and the word after it
    /// is the first of them); a constant, of three words, and a constant of the base field; the program, four units a word: each
    /// where it is in the key and how many.
    pub const HEADER_AT: usize = 5;
    pub const TURNS: usize = 6;
    pub const CONSTS: usize = 8;
    pub const SCALARS: usize = 10;
    pub const OPS: usize = 12;
    pub const REGS: usize = 14;
    pub const DRAWS: usize = 15;
    /// The conjugates `X^(2^a)` of the base field's generator, `a < 64`, then `1 / m'(X^(2^a))` for its minimal polynomial `m`.
    pub const FROB_X: usize = 16;
    /// `dual_Y(v)^(2^b)` by `b` then `v`, as masks.
    pub const FROB_Y: usize = 17;
    /// The opening: `log2` of the domain, stages, queries, the final polynomial's variables.
    pub const DOMAIN: usize = 18;
    pub const STAGES: usize = 19;
    pub const QUERIES: usize = 20;
    pub const FINAL_VARS: usize = 21;
    /// The first drawn word of the queries; the first absorbed word of the final coefficients.
    pub const QUERY_DRAWS: usize = 22;
    pub const FINAL_AT: usize = 23;
    /// By step, [`super::step_len`] words: the coordinate's offset and basis.
    pub const STEPS: usize = 24;
    /// By fold, the first drawn word of its two challenges.
    pub const FOLDS: usize = 25;
    /// Eight words: each stage's variables, then eight: the first absorbed word of its root.
    pub const STAGE_VARS: usize = 26;
    pub const STAGE_ROOTS: usize = 34;
    /// Words of the statement: [`super::STATEMENT_WORDS`] of a state book with the step book's outputs, 15 of a book without any.
    pub const STATEMENT_LEN: usize = 42;
    /// The digest of the account that has the circuits' rows.
    pub const BOOK: usize = 43;
    /// The unit the program starts at. Before it are the bodies it calls.
    pub const START: usize = 47;
    pub const LEN: usize = 48;
}
pub const MAX_STAGES: usize = 8;
/// The bit of a turn's word that says the turn absorbs, after the proof's words, words the check lays: the word after it in the
/// key, and then the values [`op::LAID`] has ready. Such a turn is one by itself.
pub const LAID_TURN: u64 = 1 << 63;
/// Words of step `t` of a code of `2^domain` positions, and where they are among those of all steps.
pub const fn step_len(domain: usize, t: usize) -> usize {
    domain - t
}
const fn step_at(domain: usize, t: usize) -> usize {
    t * domain - t * t.saturating_sub(1) / 2
}
/// Queries a key may have.
pub const MAX_QUERIES: usize = 128;
/// Variables of the point `FROB` takes.
pub const MAX_FROB: usize = 32;
/// The words of a statement: the entry, the arguments and the limit; the root before; two words of the run; the outcome; the root after;
/// the instance; the actions and three digests. A finished check has this many from the statement's first on: of a book whose statement
/// is shorter ([`k::STATEMENT_LEN`]) the rest are the key's.
pub const STATEMENT_WORDS: usize = 32;
/// The first words of a statement are the key's: the entry, the arguments and the limit.
const STATEMENT_FIXED: usize = 4;
/// Whether word `i` of a statement of `n` is one a key leaves to the proof.
pub fn varies(i: usize, n: usize) -> bool {
    i >= STATEMENT_FIXED && i != 10 && i < n
}
/// The first word of a proof of `key` that is its payer's to write. Those before it are header words the key has, and the check
/// absorbs the key's whatever the account holds there; so it does those after it that are not the statement's own or the root.
pub fn written_from(key: &[u64]) -> usize {
    key[k::STATEMENT] as usize + STATEMENT_FIXED
}

// The program's units are 16 bits. An operand is a register, or from `CONST` on a constant.
pub const CONST: u16 = 0xC000;
/// No register: the value is zero, or the proof is refused.
pub const NONE: u16 = 0xBFFF;
pub mod op {
    pub const END: u8 = 0;
    /// `(op, n) dst at`: the `n` absorbed values from `at` on, in registers from `dst` on.
    pub const ABSORBED: u8 = 1;
    /// `(op, n) dst at`: the drawn values from `at` on.
    pub const DRAWN: u8 = 2;
    /// `(op, terms) (products, scaled) dst`, terms, then each product `(left, right)` with its operands, then each scaled
    /// `(scalar) x`: the sum of all. An operand list is a sum; 0 on the right is the left's square.
    pub const SUM: u8 = 3;
    /// `(op, n) dst at`, then `n` times `bit x`: the sum of the `x` whose bit of the absorbed word is set.
    pub const SELECT: u8 = 4;
    /// `at w w w w`: the absorbed word is this one.
    pub const WORD: u8 = 5;
    /// `at at`: two absorbed words are one.
    pub const SAME: u8 = 6;
    /// `dst alpha at`: the ring switch's sum of the 64 absorbed values from `at`.
    pub const RING: u8 = 7;
    /// `(op, n) dst alpha`, `n` operands `z`, `n` operands `r`: the ring switch's weight at `r` of `eq(z, .)`.
    pub const FROB: u8 = 8;
    /// `at bits`: the low bits of the drawn word are zero.
    pub const GRIND: u8 = 9;
    /// `dst a b`: `a b`; `dst a b`: `a + b`; `dst t a b`: `t + a b`. The most frequent sums.
    pub const MUL: u8 = 10;
    pub const ADD: u8 = 11;
    pub const MUL_ADD: u8 = 12;

    // Loops: each leaves its values in registers from `dst` on, and may take several calls.
    /// `(op, n) dst len x`: `eq(x, i)` for `i < len`, of the `n` coordinates in the registers from `x` on.
    pub const TABLE: u8 = 13;
    /// `dst n x`: each of the `n` values from `x` on, added to the one `n` after it.
    pub const HALVE: u8 = 14;
    /// `(op, d) dst n claim absorbed drawn w`: `n` rounds of a sum-check of degree `d`: the challenges, then the claim they leave. The
    /// constants of the degree ([`super::super::key`]) are those of the base field from `w` on.
    pub const ROUNDS: u8 = 15;
    /// `dst n claim absorbed drawn`: `n` rounds `(c0, c2)`.
    pub const QUADS: u8 = 16;
    /// `dst entry rows bits gamma g2`: the constants of a region's rows, the entry of the book, by side: `rows` the `eq` of each row,
    /// `bits` the `eq` table of the bits of a word, `gamma` and `g2` the weights of the second and third sides. A record is
    /// `(side, ends its side) c c c c n row..`: the constant `c` in the `n` rows.
    pub const CONSTANTS: u8 = 17;
    /// `dst entry rows words shifts gamma g2`: the terms of a region's rows, by shift and side:
    /// `sum_shift shifts[shift] sum_side gamma^side sum_record x[key] sum_item y[item]`, `x` the rows and `y` the words when the
    /// record's keys are rows, and the other way when they are words. A record is `(shift, side, keys are rows, ends its side, ends
    /// its shift) key n item..`.
    pub const ROWS: u8 = 18;
    /// `dst n`, then `n` operands: those, in a row.
    pub const COPY: u8 = 19;

    /// `(op, n) _ pc absorbed drawn`, then `n` times `x count`: take the `count` values from `x` on, all of them in a row, into the
    /// first registers, and go on at `pc`, whose places in the transcript are counted from `absorbed` and `drawn`, until `RET`.
    pub const CALL: u8 = 20;
    pub const RET: u8 = 21;
    /// `dst n x`: the `n` registers from `x` on.
    pub const MOVE: u8 = 22;
    /// `(op, n) dst`, then `n` times `a b`: the product of all `1 + x + y`, `x` the registers in a row from `a` on, one more than its
    /// high three bits say, and `y` those from `b` on, or each time the constant `b`.
    pub const PROD: u8 = 23;
    /// `(op, products) terms dst`, terms, then each product's two operands: a `SUM` of single ones.
    pub const DOT: u8 = 24;
    /// `(op, n) dst at x`: the sum of those of the `n` registers from `x` on whose bit of the absorbed word at `at` is set.
    pub const BITS: u8 = 25;
    /// `(op, n) dst x t`, then `n` operands: `t`, or nothing for `NONE`, and the products of the registers from `x` on, each with its operand.
    pub const GATHER: u8 = 26;
    /// `(op, n) dst`, then `n` times `x count`: the `count` registers from `x` on, or the constant `x`, all of them in a row.
    pub const LAY: u8 = 27;

    // Loops over a list, whose first unit is `list`.
    /// `(op, low) dst n list a b`: `a[i mod 2^low] b[i / 2^low]` for the `n` units `i` of the list.
    pub const INDEX: u8 = 28;
    /// `(op, vars) dst n list r`: `eq` at the point `r` of the blocks of the list: `(depth, high) low`, the index `high low` of a block
    /// that the highest `depth` coordinates, five bits of the first unit, choose. After them it keeps `eq` of each of the last block's first coordinates.
    pub const SELECTORS: u8 = 29;
    /// `(op, vars) dst list z r s`: the weight at the point `r` of the tiling of a claim at `z`. The list: `a m b n`, the variables of
    /// two axes, after six of a word, and how many covers of each; `m` and then `n` covers `(free, last) index`; then by cover of the
    /// first axis and of the second which of `s` is the selector of the piece. After the weight it keeps the coefficient of each cover
    /// and `eq` of the first coordinates of the first axis.
    pub const TILING: u8 = 30;

    // More loops over registers in a row.
    /// `dst n x beta`: the sum of the `n` values from `x` on, each by a power of `beta`, from the zeroth on.
    pub const HORNER: u8 = 31;
    /// `dst n x k`: `k` times each of the `n` values from `x` on.
    pub const SCALE: u8 = 32;
    /// `dst n x y`: the products of the `n` values from `x` on, each with one from `y` on, added up.
    pub const INNER: u8 = 33;
    /// `dst list x beta r`: sums of `eq(x, w)` by powers of `beta` over runs of words, `r` the coordinates of the ports or `NONE`. The list:
    /// `n k s e b m o`, the coordinates of `x`, those free in the longest block, and how many squares, products of powers, places, steps and
    /// sums there are. It makes values, and numbers them in this order: `beta^(2^t)` for `t < s`; of each `i j` that comes next in the
    /// list the product of two powers; `prod_(t < f) (1 + x_t + x_t beta^(2^t))` for `f` from 1 to `k`; of each `(free, top) place`, in
    /// their order, `eq` of the place at the coordinates from `free` to `top`; of each `u v c` the value `u + v c`, or when `c` has its
    /// highest bit `u + r_c (u + v)`, where `NONE` is zero. Last are the numbers of the sums (Lean `TransparentRuns`).
    pub const RUNS: u8 = 34;

    // What the transcript absorbs that no proof has.
    /// `dst n`, then `n` operands: those values as a proof has them, in the registers from `dst` on, and the transcript's next turn,
    /// which is the one that absorbs them after its word of the key ([`super::LAID_TURN`]). The turns before it are run first.
    pub const LAID: u8 = 35;
    /// `(op, n) dst at`: the `n` absorbed values from `at` on, which are written and which the transcript has not taken: they are of
    /// the turn that absorbs what the check lays, and what it lays is computed from them.
    pub const WRITTEN: u8 = 36;
}

// The words of a check.
pub mod c {
    pub const MAGIC: usize = 0;
    pub const PAYER: usize = 1;
    pub const KEY: usize = 5;
    pub const PHASE: usize = 9;
    /// Words of the proof.
    pub const PROOF: usize = 10;
    /// Where the current phase is, by its own use.
    pub const AT: usize = 11;
    pub const CHAIN: usize = 20;
    pub const CONSUMED: usize = 28;
    /// Words of the proof the transcript absorbs. Those after are the openings, each read once.
    pub const ABSORBED: usize = 29;
    /// What the payer calls the proof ([`super::super::pieces::id`]).
    pub const ID: usize = 30;
    /// The first word of the proof that is its payer's to write ([`super::written_from`]). The pieces are of the words from there on.
    pub const FROM: usize = 31;
    /// A bit for each piece that is there.
    pub const MARKS: usize = 32;
    pub const LEN: usize = 40;
}
pub const UPLOAD: u64 = 0;
pub const PROGRAM: u64 = 1;
pub const FACTORS: u64 = 2;
pub const LEAVES: u64 = 3;
pub const TREE: u64 = 4;
pub const FINAL: u64 = 5;
pub const DONE: u64 = 6;
/// The batch checked is the next of a vault.
pub const SETTLED: u64 = 7;

// `AT` while the program runs: the transcript's turn, the blocks drawn in it, the words it has absorbed and drawn; the program's next
// unit, and where in the operation there it is, zero at its start.
const TURN: usize = 0;
const BLOCK: usize = 1;
const TAKEN: usize = 2;
const DRAWN: usize = 3;
/// Turns done of the run of equal ones.
const TIMES: usize = 4;
const PC: usize = 5;
const PIECE: usize = 6;
/// In a body: the unit after its call, and in 16 bits each the words its places are counted from, absorbed and drawn.
const CALLED: usize = 7;

const FACTOR_VARS: usize = 40;

/// Compute units of the machine's work, over what it costs at most.
pub mod price {
    /// The instruction, and the one beside it that writes the next words of the proof.
    pub const CALL: u64 = 12_000;
    /// A drawn block of the transcript, and each word absorbed into it.
    pub const BLOCK: u64 = 900;
    pub const BLOCK_WORD: u64 = 5;
    /// A word of the header, taken from the key.
    pub const HEADER_WORD: u64 = 12;
    pub const OP: u64 = 160;
    /// An operation that reads values, beside those.
    pub const READ: u64 = 60;
    pub const HASH: u64 = 450;
    /// A bit of a query's place, a fold.
    pub const PLACE_BIT: u64 = 90;

    // Of field values: one read, a product, a sum, a term of a sum, a product of a sum of products, a square.
    pub const LOAD: u64 = 300;
    pub const MUL: u64 = 1_300;
    pub const ADD: u64 = 110;
    pub const TERM: u64 = 35;
    pub const PRODUCT: u64 = 1_330;
    pub const SQUARE: u64 = 330;
    /// A value times one of the base field.
    pub const SCALED: u64 = 800;
    /// A value times one that many are multiplied by, in a loop over registers.
    pub const PRE: u64 = 1_060;
}

/// The value of the words `l`.
#[inline(always)]
fn of(l: impl Fn(usize) -> u64) -> Ext3 {
    Ext3([l(0), l(1), l(2)])
}

/// `x Y`, `Y` the generator over the base field.
#[inline(always)]
fn times_y(Ext3([a, b, c]): Ext3) -> Ext3 {
    Ext3([c, a ^ c, b])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Refused {
    /// The account is not a check of this key, or not in the state for the call.
    State = 200,
    /// The proof is shorter or longer than the key's proofs.
    Length,
    /// A value of the program is not zero, or a word not the one it must be.
    Program,
    Grinding,
    /// A tree's root is not the transcript's.
    Root,
    /// A fold is not the final polynomial's value.
    Final,
    /// The key names what it does not have, or is none the vault settles by.
    Key,
    /// The deposits or exits told are not those of the proof.
    Flows,
    /// The proof leaves claims that nothing given with it established.
    Claims,
}

#[repr(C, align(8))]
struct Bytes([u8; 8 * 256 * 8]);
static TO_TOWER: Bytes = Bytes(*include_bytes!(concat!(env!("OUT_DIR"), "/to_tower.bin")));
static FROM_TOWER: Bytes = Bytes(*include_bytes!(concat!(env!("OUT_DIR"), "/from_tower.bin")));

#[inline(always)]
fn mapped(t: &'static Bytes, x: u64) -> u64 {
    let t = t.0.as_ptr() as usize;
    // SAFETY: byte `i` of `x` indexes the `i`-th of eight tables of 256 words.
    let at = |i: usize, b: u64| unsafe { *((t + 2048 * i + b as usize) as *const u64) };
    at(0, x << 3 & 0x7f8)
        ^ at(1, x >> 5 & 0x7f8)
        ^ at(2, x >> 13 & 0x7f8)
        ^ at(3, x >> 21 & 0x7f8)
        ^ at(4, x >> 29 & 0x7f8)
        ^ at(5, x >> 37 & 0x7f8)
        ^ at(6, x >> 45 & 0x7f8)
        ^ at(7, x >> 53 & 0x7f8)
}

/// `GF(2^64)` in the proof's basis to the tower's.
#[inline(always)]
pub fn to_tower(x: u64) -> u64 {
    mapped(&TO_TOWER, x)
}

#[inline(always)]
pub fn from_tower(x: u64) -> u64 {
    mapped(&FROM_TOWER, x)
}

/// A key and a check under way. Anyone may seal a key and run a check under it, and only whoever trusts the check has pinned the
/// key: so whatever the key and the book say, what is read is inside the tables they name and what is written is inside the check.
/// [`state_words`] looks at the key's own numbers; each place the program or the book names is looked at where it is read.
pub struct Machine<'a, H> {
    h: &'a H,
    key: &'a [u64],
    book: &'a [u64],
    c: &'a mut [u64],
    draws: usize,
    regs: usize,
    nregs: usize,
    frob: usize,
    query: usize,
    factors: usize,
    proof: usize,
    ops: &'a [u16],
    consts: &'a [u64],
    scalars: &'a [u64],
    /// Words of the proof that are written.
    there: usize,
    left: u64,
    spent: bool,
    /// The words [`op::LAID`] has ready for the turn it runs: where they are, and how many.
    laying: Option<(usize, usize)>,
    /// What the program checks, noted and not checked.
    #[cfg(feature = "std")]
    seen: Option<alloc::vec::Vec<super::key::Check>>,
}

/// The bytes of the proof in the check `w` that are its payer's to write, and the marks of their pieces.
pub fn arriving(w: &mut [u64]) -> Option<(&mut [u64], &mut [u8])> {
    let from = w.len().checked_sub(w[c::PROOF] as usize)?.checked_add(w[c::FROM] as usize)?;
    let (head, rest) = w.split_at_mut_checked(c::LEN)?;
    let to = rest.get_mut(from.checked_sub(c::LEN)?..)?;
    // SAFETY: the bytes of `to`, borrowed for as long.
    let to = unsafe { core::slice::from_raw_parts_mut(to.as_mut_ptr().cast::<u8>(), 8 * to.len()) };
    Some((&mut head[c::MARKS..], to))
}

/// Begin the check in `w` anew, for a proof that its payer calls `id` and which is all of the account past its `state` words. Of the check before it, only whose it is and the
/// key's own numbers stay, so it is a check in a new account.
pub fn again(w: &mut [u64], state: usize, id: u64) {
    w[c::PHASE..c::ABSORBED].fill(0);
    w[c::MARKS..state].fill(0);
    (w[c::PROOF], w[c::ID]) = ((w.len() - state) as u64, id);
}

/// Words of the proof that are there, in order from the first, in the check whose first words are `w`.
pub fn there(w: &[u64]) -> u64 {
    let (from, all) = (w[c::FROM], w[c::PROOF]);
    from + (super::pieces::written(&w[c::MARKS..c::LEN], 8 * all.saturating_sub(from) as usize) / 8) as u64
}

// Words of a check's scratch. The ring switch's: `s`, `t`, the two points and the sum; per query its place in two stages and in the
// tree being climbed, two folds, a digest; the folds' factors.
const FROB_WORDS: usize = LIMBS * (64 + LIMBS + 2 * MAX_FROB + 1);
const QUERY_WORDS: usize = MAX_QUERIES * (3 + 2 * LIMBS + 4);
const FACTOR_WORDS: usize = LIMBS * FACTOR_VARS * FACTOR_VARS;

/// The `n` words of the key's table whose place is its word `at`.
#[inline(always)]
fn table(key: &[u64], at: usize, n: u64) -> Option<&[u64]> {
    let from = *key.get(at)?;
    key.get(from as usize..from.checked_add(n)? as usize)
}

/// Whether the numbers of `key` are those of a key: its tables are in it, the statement and the root in its header, the roots and the
/// final polynomial among the words absorbed, the queries and the challenges of the folds among those drawn, and the opening is one
/// the machine's scratch has room for.
fn sound(key: &[u64]) -> Option<bool> {
    let inside = |at: u64, n: u64, all: u64| at.checked_add(n).is_some_and(|end| end <= all);
    let (absorbed, header, draws) = (key[k::ABSORBED], key[k::HEADER], key[k::DRAWS]);
    let (len, domain, stages, queries, last) = (key[k::STATEMENT_LEN], key[k::DOMAIN], key[k::STAGES], key[k::QUERIES], key[k::FINAL_VARS]);
    if !(STATEMENT_FIXED as u64..=STATEMENT_WORDS as u64).contains(&len)
        || header > absorbed
        || !inside(key[k::STATEMENT], len, header)
        || !inside(key[k::ROOT], 4, header)
        || domain >= FACTOR_VARS as u64
        || !(1..=MAX_STAGES as u64).contains(&stages)
        || !(1..=MAX_QUERIES as u64).contains(&queries)
        || last > 6
        || !inside(key[k::QUERY_DRAWS], queries, draws)
        || !inside(key[k::FINAL_AT], LIMBS as u64 * ((1 << last) + 1), absorbed)
        || key[k::START] >= key[k::OPS + 1]
    {
        return Some(false);
    }
    let mut folds = 0;
    for s in 0..stages as usize {
        // A leaf has room for 32 values of the base field, or 16 of the other.
        let most = if s == 0 { 5 } else { 4 };
        if !(1..=most).contains(&key[k::STAGE_VARS + s]) || !inside(key[k::STAGE_ROOTS + s], 4, absorbed) {
            return Some(false);
        }
        folds += key[k::STAGE_VARS + s];
    }
    // The last point is of the code after every fold and the final polynomial's variables, which has two positions at least.
    if folds + last >= domain {
        return Some(false);
    }
    table(key, k::HEADER_AT, header)?;
    table(key, k::TURNS, key[k::TURNS + 1])?;
    table(key, k::CONSTS, key[k::CONSTS + 1].checked_mul(LIMBS as u64)?)?;
    table(key, k::SCALARS, key[k::SCALARS + 1])?;
    table(key, k::OPS, key[k::OPS + 1].div_ceil(4))?;
    table(key, k::FROB_X, 128)?;
    table(key, k::FROB_Y, (LIMBS * LIMBS) as u64)?;
    table(key, k::STEPS, step_at(domain as usize, (folds + last) as usize + 1) as u64)?;
    Some(table(key, k::FOLDS, folds)?.iter().all(|at| inside(*at, 2 * LIMBS as u64, draws)))
}

/// Words of a check before its proof, if `key` is one.
pub fn state_words(key: &[u64]) -> Option<usize> {
    if key.len() < k::LEN || key[k::MAGIC] != KEY_MAGIC || key[k::DRAWS] > 1 << 16 || key[k::REGS] > NONE as u64 || !sound(key)? {
        return None;
    }
    // The drawn words and the registers make room for what comes after the check.
    let room = key[k::DRAWS] as usize + LIMBS * key[k::REGS] as usize;
    if room < STATEMENT_WORDS + super::settle::WORDS {
        return None;
    }
    Some(c::LEN + room + FROB_WORDS + QUERY_WORDS + FACTOR_WORDS)
}

type Step<T = ()> = Result<T, Refused>;

/// Go on with the check in `c` under `key`, whose circuits' rows `book` has, for `budget` compute units, `there` of its proof's words
/// being written; whether the proof is checked. The book is the one the key names: whoever trusts the check has compared digests.
pub fn crank<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64], budget: u64, there: u64) -> Step<bool> {
    spend(h, key, book, c, budget, there).map(|r| r.0)
}

/// [`crank`], and how many of the units are left.
pub fn spend<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64], budget: u64, there: u64) -> Step<(bool, u64)> {
    let mut m = Machine::new(h, key, book, c, there)?;
    Ok((m.crank(budget)?, m.left))
}

/// Whether the check under `key` whose first words are `c` is in the middle of the ring switch's weight.
pub fn weighing(key: &[u64], c: &[u64]) -> bool {
    let at = c[c::AT + PC];
    let word = key.get(k::OPS).and_then(|ops| key.get(ops.checked_add(at / 4)? as usize));
    c[c::PHASE] == PROGRAM && c[c::AT + PIECE] != 0 && word.is_some_and(|w| (w >> (16 * (at % 4))) as u8 == op::FROB)
}

/// Run the key's program from its start on what the check holds, the transcript being done, and say what it checks.
#[cfg(feature = "std")]
pub fn checks<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64]) -> Step<alloc::vec::Vec<super::key::Check>> {
    Machine::new(h, key, book, c, u64::MAX)?.checks()
}

/// Run the key's program from its start beside the transcript, over whatever words the check holds, asking no value to be zero and
/// no word to be what it must be. A program that does not come to its end so reads the transcript in an order that no check could
/// follow: a turn that absorbs laid words before they are laid, a word past the transcript.
#[cfg(feature = "std")]
pub fn follows<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64]) -> Step {
    transcript_at(h, key, book, c, u64::MAX)?;
    if c[c::PHASE] == FACTORS { Ok(()) } else { Err(Refused::Key) }
}

/// The transcript of the check `c` under `key` where its program, run so from its start, has to stop for a word of the proof past
/// the first `there`: the chain, how many words of it the last turn drew, and the words of the proof it has absorbed. Whoever
/// changes a word of a proof and grinds it again runs the transcript up to the nonce's turn with this, whatever the check lays.
#[cfg(feature = "std")]
pub fn transcript_at<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64], there: u64) -> Step<([u64; 8], u8, usize)> {
    let mut m = Machine::new(h, key, book, c, there)?;
    m.phase(PROGRAM);
    (m.left, m.spent, m.seen) = (u64::MAX, false, Some(alloc::vec::Vec::new()));
    m.program()?;
    Ok((core::array::from_fn(|i| m.c[c::CHAIN + i]), m.c[c::CONSUMED] as u8, m.at(TAKEN)))
}

impl<'a, H: Keccak256Oracle> Machine<'a, H> {
    /// The check in the account `c` under `key`, which has the digest the check names, as `book` has the one the key names.
    pub fn new(h: &'a H, key: &'a [u64], book: &'a [u64], c: &'a mut [u64], there: u64) -> Step<Self> {
        let proof = state_words(key).ok_or(Refused::Key)?;
        if c.len() < proof || c[c::MAGIC] != CHECK_MAGIC || c.len() - proof != c[c::PROOF] as usize || c[c::PROOF] < key[k::ABSORBED] {
            return Err(Refused::Length);
        }
        let draws = c::LEN;
        let regs = draws + key[k::DRAWS] as usize;
        let nregs = key[k::REGS] as usize;
        let frob = regs + LIMBS * nregs;
        let query = frob + FROB_WORDS;
        let there = there.min(c[c::PROOF]) as usize;
        Ok(Machine {
            h,
            key,
            book,
            c,
            draws,
            regs,
            nregs,
            frob,
            query,
            factors: query + QUERY_WORDS,
            proof,
            ops: units(table(key, k::OPS, key[k::OPS + 1].div_ceil(4)).ok_or(Refused::Key)?, key[k::OPS + 1] as usize),
            consts: key[k::CONSTS + 1].checked_mul(LIMBS as u64).and_then(|n| table(key, k::CONSTS, n)).ok_or(Refused::Key)?,
            scalars: table(key, k::SCALARS, key[k::SCALARS + 1]).ok_or(Refused::Key)?,
            there,
            left: 0,
            spent: false,
            laying: None,
            #[cfg(feature = "std")]
            seen: None,
        })
    }

    /// Go on for `budget` compute units; whether the proof is checked.
    pub fn crank(&mut self, budget: u64) -> Step<bool> {
        (self.left, self.spent) = (budget.saturating_sub(price::CALL), false);
        while !self.spent {
            match self.c[c::PHASE] {
                PROGRAM => self.program()?,
                FACTORS => self.factors()?,
                LEAVES => self.leaves()?,
                TREE => self.tree()?,
                FINAL => self.last()?,
                DONE | SETTLED => return Ok(true),
                _ => return Err(Refused::State),
            }
        }
        Ok(false)
    }

    #[cfg(feature = "std")]
    fn checks(&mut self) -> Step<alloc::vec::Vec<super::key::Check>> {
        self.phase(PROGRAM);
        // The transcript is done: every word is taken and drawn.
        self.set(TURN, self.key[k::TURNS + 1] as usize);
        self.set(TAKEN, self.key[k::ABSORBED] as usize);
        self.set(DRAWN, self.key[k::DRAWS] as usize);
        (self.left, self.spent, self.seen) = (u64::MAX, false, Some(alloc::vec::Vec::new()));
        self.program()?;
        Ok(self.seen.take().unwrap_or_default())
    }

    #[cfg(feature = "std")]
    fn note(&mut self, c: impl FnOnce() -> super::key::Check) -> bool {
        self.seen.as_mut().map(|s| s.push(c())).is_some()
    }

    #[cfg(feature = "std")]
    fn made(v: &Ext3) -> super::key::Check {
        super::key::Check::Made(v.0)
    }

    /// Take `n` units for the next piece of work, if there are as many.
    #[inline(always)]
    fn take(&mut self, n: u64) -> bool {
        self.spent = self.left < n;
        if !self.spent {
            self.left -= n;
        }
        !self.spent
    }

    fn phase(&mut self, p: u64) {
        self.c[c::PHASE] = p;
        self.c[c::AT..c::CHAIN].fill(0);
    }

    #[inline(always)]
    fn at(&self, i: usize) -> usize {
        self.c[c::AT + i] as usize
    }

    #[inline(always)]
    fn set(&mut self, i: usize, v: usize) {
        self.c[c::AT + i] = v as u64;
    }

    /// Word `i` of the proof.
    #[inline(always)]
    fn word(&self, i: usize) -> u64 {
        self.c[self.proof + i]
    }

    /// Words of the proof or drawn, as a field value.
    #[inline(never)]
    fn value(&self, at: usize) -> Ext3 {
        let w = &self.c[at..at + LIMBS];
        of(|i| to_tower(w[i]))
    }

    #[inline(always)]
    fn load(&self, at: usize) -> Ext3 {
        let w = &self.c[at..at + LIMBS];
        of(|i| w[i])
    }

    /// The registers from word `at` on, to the last.
    #[inline(always)]
    fn regs_from(&self, at: usize) -> &[u64] {
        &self.c[at..self.frob]
    }

    #[inline(always)]
    fn store(&mut self, at: usize, v: &Ext3) {
        self.c[at..at + LIMBS].copy_from_slice(&v.0);
    }

    #[inline(always)]
    fn drawn(&self, i: usize) -> Ext3 {
        self.value(self.draws + i)
    }

    // --- The transcript (`dsig_binfield::BinTranscript::new_evm`) ---

    /// One more block of the transcript, if the words it absorbs are written and it fits.
    fn turn(&mut self) -> Step<bool> {
        let key = self.key;
        let turns = table(key, k::TURNS, key[k::TURNS + 1]).ok_or(Refused::Key)?;
        // A program that reads past the transcript is no key's.
        let Some(&turn) = turns.get(self.at(TURN)) else { return Err(Refused::Key) };
        let (absorb, draw, times) = (turn as u16 as usize, (turn >> 16) as u16 as usize, ((turn & !LAID_TURN) >> 32) as usize);
        // A turn that draws nothing closes one block, for the frame after it.
        let blocks = draw.div_ceil(8).max(1);
        let n = self.at(BLOCK);
        let pending = if n == 0 { absorb } else { 0 };
        // The words the check lays are absorbed after the proof's: the key's, and then those the program has ready. A turn that has
        // them is run by the operation that makes them, and by no other.
        let laid = turn & LAID_TURN != 0;
        let (word, ready) = match (laid && n == 0, self.laying) {
            (false, _) => ([0u64; 1], 0..0),
            (true, Some((at, len))) => ([*turns.get(self.at(TURN) + 1).ok_or(Refused::Key)?], at..at + len),
            (true, None) => return Err(Refused::Key),
        };
        let lays = if laid && n == 0 { 1 + ready.len() } else { 0 };
        let taken = self.at(TAKEN);
        let header = (key[k::HEADER] as usize).saturating_sub(taken).min(pending);
        if taken + pending > self.there || !self.take(price::BLOCK + price::BLOCK_WORD * (pending + lays) as u64 + price::HEADER_WORD * header as u64) {
            self.spent = true;
            return Ok(false);
        }
        let from = self.proof + taken;
        if from + pending > self.c.len() {
            return Err(Refused::Length);
        }
        if header != 0 {
            // The header's words are the key's: the transcript absorbs those, and the proof's own only where the statement varies
            // and at the root.
            let (st, root) = (key[k::STATEMENT] as usize, key[k::ROOT] as usize);
            let is = key.get(key[k::HEADER_AT] as usize + taken..).and_then(|w| w.get(..header)).ok_or(Refused::Key)?;
            for (i, is) in is.iter().enumerate() {
                let at = taken + i;
                let free = at >= st && varies(at - st, key[k::STATEMENT_LEN] as usize) || (root..root + 4).contains(&at);
                if !free {
                    self.c[from + i] = *is;
                }
            }
        }
        let words = &self.c[from..from + pending];
        let mut head = [4, u8::from(draw == 0), self.c[c::CONSUMED] as u8, b'D', b'R', b'G', b'F', b'1'];
        let (chain, words) = (bytes(&self.c[c::CHAIN..c::CHAIN + 8]), bytes(words));
        let (word, ready) = (bytes(&word[..lays.min(1)]), bytes(self.c.get(ready).ok_or(Refused::Key)?));
        let lo = self.h.keccak256_slices(&[&head, chain, words, word, ready]);
        head[0] = 5;
        let hi = self.h.keccak256_slices(&[&head, chain, words, word, ready]);
        let took = (draw - 8 * n.min(draw / 8)).min(8);
        let to = self.draws + self.at(DRAWN);
        if self.at(DRAWN) + took > key[k::DRAWS] as usize {
            return Err(Refused::Key);
        }
        let out: [u64; 8] = core::array::from_fn(|i| word_of(if i < 4 { &lo } else { &hi }, i % 4));
        self.c[c::CHAIN..c::CHAIN + 8].copy_from_slice(&out);
        self.c[to..to + took].copy_from_slice(&out[..took]);
        self.c[c::CONSUMED] = took as u64;
        self.set(TAKEN, taken + pending);
        self.set(DRAWN, self.at(DRAWN) + took);
        self.set(BLOCK, n + 1);
        if n + 1 == blocks {
            self.set(BLOCK, 0);
            let done = self.at(TIMES) + 1;
            self.set(TIMES, if done == times { 0 } else { done });
            if done == times {
                self.set(TURN, self.at(TURN) + if laid { 2 } else { 1 });
            }
        }
        Ok(true)
    }

    // --- The program ---

    /// Whether the transcript has taken `taken` words and drawn `drawn`, once it has gone on as far as it may.
    #[inline(always)]
    fn reach(&mut self, taken: usize, drawn: usize) -> Step<bool> {
        while taken > self.at(TAKEN) || drawn > self.at(DRAWN) {
            if taken > self.key[k::ABSORBED] as usize {
                return Err(Refused::Key);
            }
            if !self.turn()? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The value in a register or among the constants.
    #[inline(always)]
    fn operand(&self, r: u16) -> Step<Ext3> {
        if r >= CONST {
            return nth(self.consts, (r - CONST) as usize);
        }
        if r as usize >= self.nregs {
            return Err(Refused::Key);
        }
        Ok(self.load(self.regs + LIMBS * r as usize))
    }

    /// The sum of the operands `list`.
    #[inline(always)]
    fn total(&self, list: &[u16]) -> Step<Ext3> {
        let mut s = Ext3::ZERO;
        for r in list {
            s ^= self.operand(*r)?;
        }
        Ok(s)
    }

    /// Leave `v` in the register `dst`, or check that it is zero.
    #[inline(always)]
    fn put(&mut self, dst: u16, v: &Ext3) -> Step {
        #[cfg(feature = "std")]
        if dst == NONE && self.note(|| super::key::Check::Zero(v.0)) {
            return Ok(());
        }
        if dst == NONE {
            return if v.is_zero() { Ok(()) } else { Err(Refused::Program) };
        }
        if dst as usize >= self.nregs {
            return Err(Refused::Key);
        }
        self.store(self.regs + LIMBS * dst as usize, v);
        Ok(())
    }

    /// The program, from where it stopped. An operation waits for the transcript to take the words it reads and to draw those it
    /// reads.
    fn program(&mut self) -> Step {
        let key = self.key;
        let ops = self.ops;
        let (all, l) = (key[k::ABSORBED] as usize, LIMBS);
        let mut pc = if self.at(PC) == 0 { key[k::START] as usize } else { self.at(PC) };
        let (mut absorbed, mut drawn) = self.bases();
        loop {
            let o = ops.get(pc..).ok_or(Refused::Key)?;
            let head = look(o, 0)?;
            let n = (head >> 8) as usize;
            let (taken, draws) = match head as u8 {
                op::END => (all, 0),
                op::ABSORBED => (absorbed + look(o, 2)? as usize + l * n, 0),
                op::DRAWN => (0, drawn + look(o, 2)? as usize + l * n),
                op::SELECT | op::BITS => (look(o, 2)? as usize + 1, 0),
                op::WORD => (look(o, 1)? as usize + 1, 0),
                op::SAME => (look(o, 1)?.max(look(o, 2)?) as usize + 1, 0),
                op::RING => (look(o, 3)? as usize + 64 * l, 0),
                op::GRIND => (0, look(o, 1)? as usize + 1),
                _ => (0, 0),
            };
            if !self.reach(taken, draws)? {
                break;
            }
            if head as u8 == op::END && self.at(TURN) != key[k::TURNS + 1] as usize {
                if !self.turn()? {
                    break;
                }
                continue;
            }
            let len = match head as u8 {
                op::END => {
                    self.phase(FACTORS);
                    return Ok(());
                }
                op::ABSORBED => {
                    if !self.read(self.proof + absorbed + look(o, 2)? as usize, look(o, 1)?, n)? {
                        break;
                    }
                    3
                }
                op::DRAWN => {
                    if !self.read(self.draws + drawn + look(o, 2)? as usize, look(o, 1)?, n)? {
                        break;
                    }
                    3
                }
                op::WRITTEN => {
                    // A word of the header is the key's once the transcript has taken it, and not before.
                    let at = absorbed + look(o, 2)? as usize;
                    if at < key[k::HEADER] as usize || at + l * n > all {
                        return Err(Refused::Key);
                    }
                    if at + l * n > self.there {
                        self.spent = true;
                        break;
                    }
                    if !self.read(self.proof + at, look(o, 1)?, n)? {
                        break;
                    }
                    3
                }
                op::LAID => {
                    let n = look(o, 2)? as usize;
                    if !self.lay_turn(look(o, 1)?, some(o, 3, n)?)? {
                        break;
                    }
                    3 + n
                }
                op::MUL => {
                    if !self.take(price::MUL) {
                        break;
                    }
                    let [dst, a, b] = args(o)?;
                    let v = times(&self.operand(a)?, &self.operand(b)?);
                    self.put(dst, &v)?;
                    4
                }
                op::MUL_ADD => {
                    if !self.take(price::MUL + price::TERM) {
                        break;
                    }
                    let [dst, t, a, b] = args(o)?;
                    let v = self.operand(t)? ^ times(&self.operand(a)?, &self.operand(b)?);
                    self.put(dst, &v)?;
                    5
                }
                op::ADD => {
                    if !self.take(price::ADD) {
                        break;
                    }
                    let [dst, a, b] = args(o)?;
                    let v = self.operand(a)? ^ self.operand(b)?;
                    self.put(dst, &v)?;
                    4
                }
                op::SUM => match self.sum(o, n)? {
                    0 => break,
                    len => len,
                },
                op::SELECT => {
                    if !self.take(price::OP + price::TERM * n as u64) {
                        break;
                    }
                    let w = self.word(look(o, 2)? as usize);
                    let mut s = Ext3::ZERO;
                    for t in some(o, 3, 2 * n)?.chunks_exact(2) {
                        if w >> (t[0] & 63) & 1 == 1 {
                            s ^= self.operand(t[1])?;
                        }
                    }
                    self.put(look(o, 1)?, &s)?;
                    3 + 2 * n
                }
                op::WORD => {
                    if !self.take(price::OP) {
                        break;
                    }
                    let (at, is) = (look(o, 1)? as usize, some(o, 2, 4)?.iter().rev().fold(0, |w, u| w << 16 | *u as u64));
                    #[cfg(feature = "std")]
                    if self.note(|| super::key::Check::Word(at, is)) {
                        pc += 6;
                        continue;
                    }
                    if self.word(at) != is {
                        return Err(Refused::Program);
                    }
                    6
                }
                op::SAME => {
                    if !self.take(price::OP) {
                        break;
                    }
                    let (a, b) = (look(o, 1)? as usize, look(o, 2)? as usize);
                    #[cfg(feature = "std")]
                    if self.note(|| super::key::Check::Same(a, b)) {
                        pc += 3;
                        continue;
                    }
                    if self.word(a) != self.word(b) {
                        return Err(Refused::Program);
                    }
                    3
                }
                op::RING => {
                    if !self.take(price::MUL * 64 * l as u64 + 4_000 * l as u64) {
                        break;
                    }
                    let v = self.ring(look(o, 2)?, look(o, 3)? as usize)?;
                    #[cfg(feature = "std")]
                    self.note(|| Self::made(&v));
                    self.put(look(o, 1)?, &v)?;
                    4
                }
                op::FROB => {
                    if !self.frobenius(o, n)? {
                        break;
                    }
                    3 + 2 * n
                }
                op::CALL => {
                    let Some(next) = self.call(o, n, pc)? else { break };
                    pc = next;
                    (absorbed, drawn) = self.bases();
                    continue;
                }
                op::RET => {
                    pc = self.at(CALLED) & 0xffff_ffff;
                    self.set(CALLED, 0);
                    (absorbed, drawn) = (0, 0);
                    if pc == 0 {
                        return Err(Refused::Key);
                    }
                    continue;
                }
                op::PROD => {
                    let factors = some(o, 2, 2 * n)?;
                    let count: usize = factors.iter().step_by(2).map(|a| 1 + (a >> 13) as usize).sum();
                    if !self.take(price::OP + (price::MUL + 2 * price::TERM) * count as u64) {
                        break;
                    }
                    let (mut v, mut first) = (Ext3::ONE, true);
                    for f in factors.chunks_exact(2) {
                        let (a, b) = (f[0], f[1]);
                        for j in 0..=a >> 13 {
                            let f = self.operand((a & 0x1fff) + j)? ^ self.operand(if b < CONST { b + j } else { b })? ^ Ext3::ONE;
                            v = if first { f } else { times(&v, &f) };
                            first = false;
                        }
                    }
                    self.put(look(o, 1)?, &v)?;
                    2 + 2 * n
                }
                op::LAY => {
                    let runs = some(o, 2, 2 * n)?;
                    let count = laid(runs);
                    if !self.take(price::OP + price::READ * n as u64 + price::ADD * count as u64) {
                        break;
                    }
                    self.lay(runs, look(o, 1)?, count)?;
                    2 + 2 * n
                }
                op::INDEX | op::SELECTORS | op::TILING | op::RUNS => {
                    let done = match head as u8 {
                        op::INDEX => self.index(ops, o, n)?,
                        op::SELECTORS => self.selectors(ops, o, n)?,
                        op::RUNS => self.runs(ops, o)?,
                        _ => self.tiling(ops, o, n)?,
                    };
                    if !done {
                        break;
                    }
                    if head as u8 == op::SELECTORS { 5 } else { 6 }
                }
                op::HORNER | op::SCALE | op::INNER => {
                    let done = match head as u8 {
                        op::HORNER => self.horner(o)?,
                        op::SCALE => self.scale(o)?,
                        _ => self.inner(o)?,
                    };
                    if !done {
                        break;
                    }
                    5
                }
                op::BITS => {
                    if !self.take(price::OP + price::TERM * n as u64) {
                        break;
                    }
                    let (mut w, mut at) = (self.word(look(o, 2)? as usize), self.row(look(o, 3)?, n)?);
                    if n < 64 {
                        w &= (1 << n) - 1;
                    }
                    let mut s = Ext3::ZERO;
                    while w != 0 {
                        if w & 1 == 1 {
                            s ^= self.load(at);
                        }
                        (w, at) = (w >> 1, at + l);
                    }
                    self.put(look(o, 1)?, &s)?;
                    4
                }
                op::GATHER => {
                    if !self.take(price::OP + price::TERM + price::PRODUCT * n as u64) {
                        break;
                    }
                    let at = self.row(look(o, 2)?, n)?;
                    let mut acc = [0u64; 5];
                    for (i, r) in some(o, 4, n)?.iter().enumerate() {
                        product(&mut acc, &self.load(at + l * i), &self.operand(*r)?);
                    }
                    let t = look(o, 3)?;
                    let v = if t == NONE { ext3_combine(acc) } else { self.operand(t)? ^ ext3_combine(acc) };
                    self.put(look(o, 1)?, &v)?;
                    4 + n
                }
                op::DOT => {
                    let terms = look(o, 1)? as usize;
                    if !self.take(price::OP + price::TERM * terms as u64 + price::PRODUCT * n as u64) {
                        break;
                    }
                    let mut v = self.total(some(o, 3, terms)?)?;
                    let mut acc = [0u64; 5];
                    for f in some(o, 3 + terms, 2 * n)?.chunks_exact(2) {
                        product(&mut acc, &self.operand(f[0])?, &self.operand(f[1])?);
                    }
                    v ^= ext3_combine(acc);
                    self.put(look(o, 2)?, &v)?;
                    3 + terms + 2 * n
                }
                op::MOVE => {
                    let n = look(o, 2)? as usize;
                    if !self.take(price::OP + price::ADD * n as u64) {
                        break;
                    }
                    let (to, from) = (self.row(look(o, 1)?, n)?, self.row(look(o, 3)?, n)?);
                    self.c.copy_within(from..from + l * n, to);
                    4
                }
                op::TABLE..=op::COPY => {
                    let done = match head as u8 {
                        op::TABLE => self.table(o, n)?,
                        op::HALVE => self.halve(o)?,
                        op::ROUNDS => self.rounds(o, n)?,
                        op::QUADS => self.quads(o)?,
                        op::CONSTANTS => self.constants(o)?,
                        op::ROWS => self.rows(o)?,
                        _ => self.copy(o)?,
                    };
                    if !done {
                        break;
                    }
                    match head as u8 {
                        op::TABLE | op::HALVE => 4,
                        op::QUADS => 6,
                        op::CONSTANTS | op::ROUNDS => 7,
                        op::ROWS => 8,
                        _ => 3 + look(o, 2)? as usize,
                    }
                }
                op::GRIND => {
                    if !self.take(price::OP) {
                        break;
                    }
                    let (at, bits) = (look(o, 1)? as usize, look(o, 2)? as u32);
                    #[cfg(feature = "std")]
                    if self.note(|| super::key::Check::Grind(at, bits)) {
                        pc += 3;
                        continue;
                    }
                    if bits > 64 || bits != 0 && self.c[self.draws + at] << (64 - bits) != 0 {
                        return Err(Refused::Grinding);
                    }
                    3
                }
                _ => return Err(Refused::Key),
            };
            pc += len;
        }
        self.set(PC, pc);
        Ok(())
    }

    /// [`op::LAID`]: the values `list` as a proof has them, in the registers from `dst` on, and the turn that absorbs them. It is
    /// done at once or not at all: a call that cannot pay for the turn, or has not the words of the proof the turn absorbs before
    /// them, leaves the transcript where it is, and the next one makes the values again.
    #[inline(never)]
    fn lay_turn(&mut self, dst: u16, list: &[u16]) -> Step<bool> {
        let key = self.key;
        let turns = table(key, k::TURNS, key[k::TURNS + 1]).ok_or(Refused::Key)?;
        // With the transcript done there is no turn to run: only what a key's program is, is asked (`checks`).
        let done = self.at(TURN) == turns.len();
        while !done {
            let turn = *turns.get(self.at(TURN)).ok_or(Refused::Key)?;
            if turn & LAID_TURN != 0 && self.at(BLOCK) == 0 {
                break;
            }
            if !self.turn()? {
                return Ok(false);
            }
        }
        let (n, l) = (list.len(), LIMBS);
        if !self.take(price::OP + (price::READ + price::LOAD) * n as u64) {
            return Ok(false);
        }
        let to = self.row(dst, n)?;
        for (i, r) in list.iter().enumerate() {
            let v = self.operand(*r)?;
            #[cfg(feature = "std")]
            self.note(|| super::key::Check::Laid(v.0));
            self.store(to + l * i, &of(|j| from_tower(v.0[j])));
        }
        if done {
            return Ok(true);
        }
        self.laying = Some((to, l * n));
        let ran = self.turn();
        self.laying = None;
        ran
    }

    /// The words that the places of the code that runs are counted from.
    #[inline(always)]
    fn bases(&self) -> (usize, usize) {
        let w = self.c[c::AT + CALLED];
        ((w >> 32) as u16 as usize, (w >> 48) as usize)
    }

    /// [`op::CALL`]: where to go on, if it fits.
    #[inline(never)]
    fn call(&mut self, o: &[u16], n: usize, pc: usize) -> Step<Option<usize>> {
        // A body calls none.
        if self.at(CALLED) != 0 {
            return Err(Refused::Key);
        }
        let runs = some(o, 5, 2 * n)?;
        let count = laid(runs);
        if !self.take(price::OP + price::READ * n as u64 + price::ADD * count as u64) {
            return Ok(None);
        }
        self.lay(runs, 0, count)?;
        self.c[c::AT + CALLED] = (pc + 5 + 2 * n) as u64 | (look(o, 3)? as u64) << 32 | (look(o, 4)? as u64) << 48;
        Ok(Some(look(o, 2)? as usize))
    }

    /// Runs `x count` of registers, or constants, `count` values in all, into the registers from `dst` on.
    #[inline(never)]
    fn lay(&mut self, runs: &[u16], dst: u16, count: usize) -> Step {
        let (mut to, l) = (self.row(dst, count)?, LIMBS);
        for run in runs.chunks_exact(2) {
            let (x, count) = (run[0], run[1] as usize);
            if x < CONST {
                let from = self.row(x, count)?;
                self.c.copy_within(from..from + l * count, to);
            } else if count == 1 {
                let v = self.operand(x)?;
                self.store(to, &v);
            } else {
                return Err(Refused::Key);
            }
            to += l * count;
        }
        Ok(())
    }

    /// `n` values from word `at` on, into registers from `dst` on, if that fits.
    #[inline(always)]
    fn read(&mut self, at: usize, dst: u16, n: usize) -> Step<bool> {
        if !self.take(price::READ + price::LOAD * n as u64) {
            return Ok(false);
        }
        let to = self.row(dst, n)?;
        for i in 0..n {
            let v = self.value(at + LIMBS * i);
            self.store(to + LIMBS * i, &v);
        }
        Ok(true)
    }

    // --- The loops. Each says whether it is done; `AT + PIECE` is where it is, by its own use, and zero before and after. ---

    /// Where the registers `r..r + n` are, which the check has.
    #[inline(always)]
    fn row(&self, r: u16, n: usize) -> Step<usize> {
        if r as usize + n > self.nregs { Err(Refused::Key) } else { Ok(self.regs + LIMBS * r as usize) }
    }

    /// [`op::TABLE`]. `PIECE`: the next of the values to be made from the one its highest bit clears.
    #[inline(never)]
    fn table(&mut self, o: &[u16], n: usize) -> Step<bool> {
        let (l, len) = (LIMBS, look(o, 2)? as usize);
        let (t, x) = (self.row(look(o, 1)?, len)?, self.row(look(o, 3)?, n)?);
        if n == 0 || n > 16 || len == 0 || len > 1 << n {
            return Err(Refused::Key);
        }
        let mut i = self.at(PIECE);
        if i == 0 {
            if !self.take(price::OP + 2 * price::ADD) {
                return Ok(false);
            }
            let r = self.load(x);
            self.store(t, &(r ^ Ext3::ONE));
            if len > 1 {
                self.store(t + l, &r);
            }
            i = 2;
        }
        while i < 1 << n {
            let layer = i.ilog2() as usize;
            let half = 1 << layer;
            let end = half + half.min(len);
            if !self.take(price::OP) {
                break;
            }
            let r = self.load(x + l * layer).pre_mul();
            while i < end && self.take(price::PRE) {
                let low = t + l * (i - half);
                let a = self.load(low);
                let high = Ext3::pre_mul_apply(&r, a);
                self.store(low, &(a ^ high));
                if i < len {
                    self.store(t + l * i, &high);
                }
                i += 1;
            }
            if i < end {
                break;
            }
            i = 2 * half;
        }
        let done = i >= 1 << n;
        self.set(PIECE, if done { 0 } else { i });
        Ok(done)
    }

    /// [`op::HALVE`]. `PIECE`: sums made.
    #[inline(never)]
    fn halve(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let (t, x) = (self.row(look(o, 1)?, n)?, self.row(look(o, 3)?, 2 * n)?);
        let mut i = self.at(PIECE);
        if !self.take(price::OP) {
            return Ok(false);
        }
        while i < n && self.take(price::ADD) {
            let v = self.load(x + l * i) ^ self.load(x + l * (n + i));
            self.store(t + l * i, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// [`op::ROUNDS`]: the polynomial of each round in Newton's form at the nodes `0, 1, ..` of the base field, whose first two
    /// coefficients are its value at 0 and the claim. `PIECE`: rounds done.
    #[inline(never)]
    fn rounds(&mut self, o: &[u16], d: usize) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let (base, w) = (self.bases(), look(o, 6)? as usize);
        let (absorbed, drawn) = (base.0 + look(o, 4)? as usize, base.1 + look(o, 5)? as usize);
        let t = self.row(look(o, 1)?, n + 1)?;
        if d == 0 || d > 16 {
            return Err(Refused::Key);
        }
        let cost = price::OP + price::LOAD * (d as u64 + 1) + (price::SCALED + price::ADD) * (d * (d + 1) / 2 - 1) as u64 + (price::MUL + 60) * d as u64;
        let mut i = self.at(PIECE);
        if i == 0 {
            let claim = self.operand(look(o, 3)?)?;
            self.store(t + l * n, &claim);
        }
        while i < n {
            if !self.reach(absorbed + (i + 1) * d * l, drawn + (i + 1) * l)? || !self.take(cost) {
                break;
            }
            let at = self.proof + absorbed + i * d * l;
            let mut c = [Ext3::ZERO; 17];
            c[0] = self.value(at);
            c[1] = self.load(t + l * n);
            // The values at 1, 2, .. less that at 0.
            let mut y = [Ext3::ZERO; 17];
            y[1] = c[1];
            for j in 2..=d {
                y[j] = self.value(at + (j - 1) * l) ^ c[0];
            }
            let mut k = w;
            for (j, c) in c.iter_mut().enumerate().take(d + 1).skip(2) {
                for y in &y[1..=j] {
                    *c ^= self.scaled(y, k)?;
                    k += 1;
                }
            }
            let r = self.drawn(drawn + i * l);
            let mut v = c[d];
            for j in (0..d).rev() {
                v = c[j] ^ times(&(r ^ Ext3::from_gf64(GF2_64(to_tower(j as u64)))), &v);
            }
            self.store(t + l * i, &r);
            self.store(t + l * n, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// [`op::QUADS`]. `PIECE`: rounds done.
    #[inline(never)]
    fn quads(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let base = self.bases();
        let (absorbed, drawn) = (base.0 + look(o, 4)? as usize, base.1 + look(o, 5)? as usize);
        let t = self.row(look(o, 1)?, n + 1)?;
        let mut i = self.at(PIECE);
        if i == 0 {
            let claim = self.operand(look(o, 3)?)?;
            self.store(t + l * n, &claim);
        }
        while i < n {
            if !self.reach(absorbed + 2 * (i + 1) * l, drawn + (i + 1) * l)? || !self.take(price::OP + 3 * price::LOAD + 2 * price::MUL) {
                break;
            }
            let at = self.proof + absorbed + 2 * i * l;
            let (c0, c2, r) = (self.value(at), self.value(at + l), self.drawn(drawn + i * l));
            let v = c0 ^ times(&r, &(self.load(t + l * n) ^ c2 ^ times(&r, &c2)));
            self.store(t + l * i, &r);
            self.store(t + l * n, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// The units of the book, and where in them entry `i` starts and ends.
    #[inline(always)]
    fn entry(&self, i: usize) -> Step<(&'a [u16], usize, usize)> {
        let b = self.book;
        let n = *b.get(1).filter(|_| b[0] == BOOK_MAGIC).ok_or(Refused::Key)? as usize;
        let at = b.get(2..n.checked_add(3).ok_or(Refused::Key)?).ok_or(Refused::Key)?;
        if i >= n || (at[n] as usize).div_ceil(4) > b.len() - 3 - n || at[i] > at[i + 1] || at[i + 1] > at[n] {
            return Err(Refused::Key);
        }
        Ok((units(&b[3 + n..], at[n] as usize), at[i] as usize, at[i + 1] as usize))
    }

    /// The sum of the values that `list` numbers, of the registers from word `t` on.
    #[inline(always)]
    fn sum_at(&self, t: usize, list: &[u16]) -> Step<Ext3> {
        let (from, mut s) = (self.regs_from(t), Ext3::ZERO);
        for p in list {
            s ^= nth(from, *p as usize)?;
        }
        Ok(s)
    }

    /// `v` times the weight of `side`: one for the first, the operands `o[at]` and `o[at + 1]` for the second and third.
    #[inline(always)]
    fn sided(&self, v: Ext3, side: u16, o: &[u16], at: usize) -> Step<Ext3> {
        Ok(match side {
            0 => v,
            1 => times(&v, &self.operand(look(o, at)?)?),
            _ => times(&v, &self.operand(look(o, at + 1)?)?),
        })
    }

    /// [`op::CONSTANTS`]. `PIECE`: units of the entry done. The register after the sum's has what is added up of the side under way.
    #[inline(never)]
    fn constants(&mut self, o: &[u16]) -> Step<bool> {
        let (b, start, end) = self.entry(look(o, 2)? as usize)?;
        let (dst, rows, bits) = (self.row(look(o, 1)?, 2)?, self.row(look(o, 3)?, 0)?, self.row(look(o, 4)?, 64)?);
        let side_at = dst + LIMBS;
        let mut i = start + self.at(PIECE);
        if i == start {
            self.store(dst, &Ext3::ZERO);
            self.store(side_at, &Ext3::ZERO);
        }
        let (mut total, mut side) = (self.load(dst), self.load(side_at));
        let mut acc = [0u64; 5];
        while i < end {
            let e = &b[i..end];
            let (head, n) = (look(e, 0)?, look(e, 5)? as usize);
            let end_side = head >> 11 & 1 == 1;
            if !self.take(price::OP + price::PRODUCT + price::MUL * u64::from(end_side) + price::TERM * (64 + n) as u64) {
                break;
            }
            let mut c = e[1..5].iter().rev().fold(0, |w, u| w << 16 | *u as u64);
            let mut s = Ext3::ZERO;
            let mut at = bits;
            while c != 0 {
                if c & 1 == 1 {
                    s ^= self.load(at);
                }
                (c, at) = (c >> 1, at + LIMBS);
            }
            product(&mut acc, &s, &self.sum_at(rows, some(e, 6, n)?)?);
            if end_side {
                total ^= self.sided(side ^ ext3_combine(acc), head >> 8 & 3, o, 5)?;
                (side, acc) = (Ext3::ZERO, [0; 5]);
            }
            i += 6 + n;
        }
        self.store(dst, &total);
        self.store(side_at, &(side ^ ext3_combine(acc)));
        self.set(PIECE, if i >= end { 0 } else { i - start });
        Ok(i >= end)
    }

    /// [`op::ROWS`]. `PIECE`: units of the entry done. The two registers after the sum's have what is added up of the shift and of the
    /// side under way.
    #[inline(never)]
    fn rows(&mut self, o: &[u16]) -> Step<bool> {
        let (b, start, end) = self.entry(look(o, 2)? as usize)?;
        let l = LIMBS;
        let row = |i: usize| self.row(look(o, i)?, 0);
        let (dst, rows, words, shifts) = (self.row(look(o, 1)?, 3)?, row(3)?, row(4)?, row(5)?);
        let (shift_at, side_at) = (dst + l, dst + 2 * l);
        let mut i = start + self.at(PIECE);
        if i == start {
            for at in [dst, shift_at, side_at] {
                self.store(at, &Ext3::ZERO);
            }
        }
        let (mut total, mut shift, mut side) = (self.load(dst), self.load(shift_at), self.load(side_at));
        let mut acc = [0u64; 5];
        while i < end {
            let e = &b[i..end];
            let (head, key, n) = (look(e, 0)?, look(e, 1)? as usize, look(e, 2)? as usize);
            let (end_side, end_shift) = (head >> 11 & 1 == 1, head >> 12 & 1 == 1);
            if !self.take(price::OP + price::PRODUCT + price::TERM * n as u64 + price::MUL * (u64::from(end_side) + u64::from(end_shift))) {
                break;
            }
            let (x, y) = if head >> 10 & 1 == 1 { (rows, words) } else { (words, rows) };
            product(&mut acc, &self.sum_at(y, some(e, 3, n)?)?, &nth(self.regs_from(x), key)?);
            if end_side {
                shift ^= self.sided(side ^ ext3_combine(acc), head >> 8 & 3, o, 6)?;
                (side, acc) = (Ext3::ZERO, [0; 5]);
            }
            if end_shift {
                total ^= times(&shift, &nth(self.regs_from(shifts), (head & 0xff) as usize)?);
                shift = Ext3::ZERO;
            }
            i += 3 + n;
        }
        self.store(dst, &total);
        self.store(shift_at, &shift);
        self.store(side_at, &(side ^ ext3_combine(acc)));
        self.set(PIECE, if i >= end { 0 } else { i - start });
        Ok(i >= end)
    }

    /// [`op::INDEX`]. `PIECE`: values made.
    #[inline(never)]
    fn index(&mut self, ops: &[u16], o: &[u16], low: usize) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let t = self.row(look(o, 1)?, n)?;
        let (a, b) = (self.row(look(o, 4)?, 0)?, self.row(look(o, 5)?, 0)?);
        let list = some(ops, look(o, 3)? as usize, n)?;
        if low > 16 {
            return Err(Refused::Key);
        }
        let mut i = self.at(PIECE);
        while i < n && self.take(price::MUL) {
            let x = list[i] as usize;
            let v = times(&nth(self.regs_from(a), x & ((1 << low) - 1))?, &nth(self.regs_from(b), x >> low)?);
            self.store(t + l * i, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// `eq` of a coordinate, the value at `at`, and a bit.
    #[inline(always)]
    fn eq_bit(&self, at: usize, bit: bool) -> Ext3 {
        let x = self.load(at);
        if bit { x } else { x ^ Ext3::ONE }
    }

    /// [`op::SELECTORS`]. `PIECE`: values made.
    #[inline(never)]
    fn selectors(&mut self, ops: &[u16], o: &[u16], vars: usize) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let list = some(ops, look(o, 3)? as usize, 2 * n)?;
        let (t, r) = (self.row(look(o, 1)?, n + 1)?, self.row(look(o, 4)?, vars)?);
        let block = |i: usize| {
            let (a, b) = (list[2 * i], list[2 * i + 1]);
            ((a & 0x1f) as usize, ((a >> 5) as u32) << 16 | b as u32)
        };
        let path = t + l * n;
        let mut i = self.at(PIECE);
        while i < n {
            let (depth, sel) = block(i);
            if depth > vars {
                return Err(Refused::Key);
            }
            self.row(look(o, 1)?, n + 1 + depth)?;
            // The coordinates from the highest on that chose the block before alike.
            let same = if i == 0 {
                0
            } else {
                let (d, s) = block(i - 1);
                let m = d.min(depth);
                let differ = (s >> (d - m)) ^ (sel >> (depth - m));
                m - (32 - differ.leading_zeros() as usize).min(m)
            };
            if !self.take(price::OP + price::MUL * (depth - same) as u64) {
                break;
            }
            let mut v = if same == 0 { Ext3::ONE } else { self.load(path + l * same) };
            for j in same..depth {
                let f = self.eq_bit(r + l * (vars - 1 - j), sel >> (depth - 1 - j) & 1 == 1);
                v = if j == 0 { f } else { times(&v, &f) };
                self.store(path + l * (j + 1), &v);
            }
            self.store(t + l * i, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// The coefficients of an axis's covers, those of `list`, at its coordinates, the `a` from word `z` on: `eq` of the bits that
    /// place a block, and of a cover that is the last one what the others leave. They go to the words from `to` on.
    #[inline(never)]
    fn covers(&mut self, list: &[u16], z: usize, a: usize, to: usize) {
        // `eq` of the coordinates from the highest on, along the last block's place.
        let mut path = [Ext3::ONE; 17];
        let (mut sum, mut before) = (Ext3::ONE, (0usize, 0u32));
        for (i, cover) in list.chunks_exact(2).enumerate() {
            let (head, index) = (cover[0], cover[1] as u32);
            if head >> 8 == 1 {
                self.store(to + LIMBS * i, &sum);
                continue;
            }
            let depth = a - (head as usize).min(a);
            let m = before.0.min(depth);
            let differ = (before.1 >> (before.0 - m)) ^ (index >> (depth - m));
            for j in m - (32 - differ.leading_zeros() as usize).min(m)..depth {
                let f = self.eq_bit(z + LIMBS * (a - 1 - j), index >> (depth - 1 - j) & 1 == 1);
                path[j + 1] = if j == 0 { f } else { times(&path[j], &f) };
            }
            self.store(to + LIMBS * i, &path[depth]);
            sum ^= path[depth];
            before = (depth, index);
        }
    }

    /// `eq` of the first `k` coordinates of an axis, from word `z` on, and as many of the point from word `r` on, for `k` up to `n`.
    #[inline(never)]
    fn prefixes(&self, z: usize, r: usize, n: usize, out: &mut [Ext3; 17]) {
        out[0] = Ext3::ONE;
        for k in 0..n {
            let f = self.load(z + LIMBS * k) ^ self.load(r + LIMBS * k) ^ Ext3::ONE;
            out[k + 1] = if k == 0 { f } else { times(&out[k], &f) };
        }
    }

    /// [`op::TILING`]. `PIECE`: one more than the covers of the first axis done.
    #[inline(never)]
    fn tiling(&mut self, ops: &[u16], o: &[u16], vars: usize) -> Step<bool> {
        let l = LIMBS;
        let list = look(o, 2)? as usize;
        let [a, m, b, n] = *some(ops, list, 4)? else { return Err(Refused::Key) };
        let [a, m, b, n] = [a, m, b, n].map(usize::from);
        if a > 16 || b > 16 || vars != 6 + a + b {
            return Err(Refused::Key);
        }
        let dst = self.row(look(o, 1)?, 2 + m + n + a)?;
        let (z, r, s) = (self.row(look(o, 3)?, vars)?, self.row(look(o, 4)?, 6 + a)?, self.row(look(o, 5)?, 0)?);
        let (first, second) = (some(ops, list + 4, 2 * m)?, some(ops, list + 4 + 2 * m, 2 * n)?);
        let places = some(ops, list + 4 + 2 * (m + n), m * n)?;
        let (ca, cb, pa) = (dst + l, dst + l * (1 + m), dst + l * (1 + m + n));
        let mut p = [Ext3::ONE; 17];
        let mut i = self.at(PIECE);
        if i == 0 {
            // At most two products a cover and one a coordinate.
            if !self.take(price::OP + (price::MUL + price::TERM) * (2 * (m + n) + 2 * a + b) as u64) {
                return Ok(false);
            }
            self.covers(first, z + 6 * l, a, ca);
            self.covers(second, z + (6 + a) * l, b, cb);
            self.prefixes(z + 6 * l, r + 6 * l, a, &mut p);
            for (k, p) in p.iter().enumerate().take(a + 1) {
                self.store(pa + l * k, p);
            }
            self.store(dst, &Ext3::ZERO);
            i = 1;
        }
        let free = |covers: &[u16], i: usize| (covers[2 * i] & 0xff) as usize;
        while i <= m {
            let f = free(first, i - 1).min(a);
            let most = (0..n).map(|j| free(second, j)).max().unwrap_or(0).min(b);
            // The point has the coordinates of the largest piece.
            self.row(look(o, 4)?, 6 + f + most)?;
            if !self.take(price::OP + (price::MUL + price::TERM) * (most + n + 3) as u64) {
                break;
            }
            // `sum_j c_j s_j e(k_j)`, `e(k)` the `eq` of the second axis's first `k` coordinates: each `c_j s_j` among those of its
            // `k`, and one product a coordinate from the last on, so a cover costs one product and not two.
            let mut by = [Ext3::ZERO; 17];
            let selectors = self.regs_from(s);
            for (j, sel) in places[n * (i - 1)..n * i].iter().enumerate() {
                let sel = nth(selectors, *sel as usize)?;
                by[free(second, j).min(b)] ^= times(&self.load(cb + l * j), &sel);
            }
            let (zb, rb) = (z + (6 + a) * l, r + (6 + f) * l);
            let mut sum = by[most];
            for k in (0..most).rev() {
                sum = by[k] ^ times(&sum, &(self.load(zb + l * k) ^ self.load(rb + l * k) ^ Ext3::ONE));
            }
            let u = times(&self.load(ca + l * (i - 1)), &self.load(pa + l * f));
            let v = self.load(dst) ^ times(&sum, &u);
            self.store(dst, &v);
            i += 1;
        }
        if i <= m || !self.take(price::MUL * 7) {
            self.set(PIECE, i);
            return Ok(false);
        }
        self.prefixes(z, r, 6, &mut p);
        let v = times(&self.load(dst), &p[6]);
        self.store(dst, &v);
        self.set(PIECE, 0);
        Ok(true)
    }

    /// [`op::RUNS`]. `PIECE`: one more than the places and steps done. After the sums it keeps `eq` of the last place's highest coordinates,
    /// and the values it makes.
    #[inline(never)]
    fn runs(&mut self, ops: &[u16], o: &[u16]) -> Step<bool> {
        let l = LIMBS;
        let list = look(o, 2)? as usize;
        let [vars, most, squares, more, places, steps, outs] = *some(ops, list, 7)? else { return Err(Refused::Key) };
        let [vars, most, squares, more, places, steps, outs] = [vars, most, squares, more, places, steps, outs].map(usize::from);
        if vars > 16 || most > vars || most > squares || squares == 0 {
            return Err(Refused::Key);
        }
        let before = squares + more + most;
        let dst = self.row(look(o, 1)?, outs + vars + before + places + steps)?;
        let x = self.row(look(o, 3)?, vars)?;
        let path = dst + l * outs;
        let made = path + l * vars;
        let first = list + 7 + 2 * more;
        let (powers, blocks) = (some(ops, list + 7, 2 * more)?, some(ops, first, 2 * places)?);
        let (recipe, sums) = (some(ops, first + 2 * places, 3 * steps)?, some(ops, first + 2 * places + 3 * steps, outs)?);
        let mut i = self.at(PIECE);
        if i == 0 {
            if !self.take(price::OP + (price::SQUARE + price::ADD) * squares as u64 + (price::MUL + price::ADD) * (2 * most + more) as u64) {
                return Ok(false);
            }
            let mut b = self.operand(look(o, 4)?)?;
            for t in 0..squares {
                if t != 0 {
                    b = b.square();
                }
                self.store(made + l * t, &b);
            }
            for t in 0..more {
                let from = self.regs_from(made);
                let (u, v) = (nth(from, powers[2 * t] as usize)?, nth(from, powers[2 * t + 1] as usize)?);
                self.store(made + l * (squares + t), &times(&u, &v));
            }
            let mut p = Ext3::ONE;
            for t in 0..most {
                let f = times(&self.load(x + l * t), &(self.load(made + l * t) ^ Ext3::ONE)) ^ Ext3::ONE;
                p = if t == 0 { f } else { times(&p, &f) };
                self.store(made + l * (squares + more + t), &p);
            }
            i = 1;
        }
        let place = |i: usize| {
            let (a, b) = (blocks[2 * i], blocks[2 * i + 1]);
            ((a & 0xff) as usize, (a >> 8) as usize, b as u32)
        };
        let made = made + l * before;
        while i <= places {
            let (free, top, w) = place(i - 1);
            if top > vars || free >= top {
                return Err(Refused::Key);
            }
            let (same, other) = alike(if i == 1 { None } else { Some(place(i - 2)) }, (free, top, w));
            let depth = top - free;
            // The first coordinate is a value as it is, and so is what the other way leaves.
            let products = depth - same - usize::from(same == 0 || other);
            if !self.take(price::OP + price::MUL * products as u64) {
                break;
            }
            let mut v = if same == 0 { Ext3::ONE } else { self.load(path + l * (same - 1)) };
            for j in same..depth {
                v = if j == same && other {
                    v ^ self.load(path + l * j)
                } else {
                    let f = self.eq_bit(x + l * (top - 1 - j), w >> (depth - 1 - j) & 1 == 1);
                    if j == 0 { f } else { times(&v, &f) }
                };
                self.store(path + l * j, &v);
            }
            self.store(made + l * (i - 1), &v);
            i += 1;
        }
        let all = made - l * before;
        while i > places && i <= places + steps && self.take(price::MUL + 2 * price::ADD) {
            let at = 3 * (i - 1 - places);
            let (u, v, c) = (recipe[at], recipe[at + 1], recipe[at + 2]);
            let from = self.regs_from(all);
            let of = |v: u16| if v == NONE { Ok(Ext3::ZERO) } else { nth(from, v as usize) };
            let (u, v) = (of(u)?, of(v)?);
            let p = if c >> 15 == 1 {
                let r = look(o, 5)?.checked_add(c & 0x7fff).ok_or(Refused::Key)?;
                times(&self.operand(r)?, &(u ^ v))
            } else {
                times(&v, &of(c)?)
            };
            self.store(made + l * (i - 1), &(u ^ p));
            i += 1;
        }
        if i <= places + steps || !self.take(price::OP + price::ADD * outs as u64) {
            self.set(PIECE, i);
            return Ok(false);
        }
        for (t, sum) in sums.iter().enumerate() {
            let v = nth(self.regs_from(all), *sum as usize)?;
            self.store(dst + l * t, &v);
        }
        self.set(PIECE, 0);
        Ok(true)
    }

    /// [`op::HORNER`]. `PIECE`: values taken in, from the last on.
    #[inline(never)]
    fn horner(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let (dst, x) = (self.row(look(o, 1)?, 1)?, self.row(look(o, 3)?, n)?);
        let mut i = self.at(PIECE);
        if !self.take(price::OP + price::ADD) {
            return Ok(false);
        }
        let beta = self.operand(look(o, 4)?)?.pre_mul();
        let mut v = if i == 0 { Ext3::ZERO } else { self.load(dst) };
        while i < n && self.take(price::PRE) {
            let at = self.load(x + l * (n - 1 - i));
            v = if i == 0 { at } else { Ext3::pre_mul_apply(&beta, v) ^ at };
            i += 1;
        }
        self.store(dst, &v);
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// [`op::SCALE`]. `PIECE`: values made.
    #[inline(never)]
    fn scale(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let (t, x) = (self.row(look(o, 1)?, n)?, self.row(look(o, 3)?, n)?);
        let mut i = self.at(PIECE);
        if !self.take(price::OP) {
            return Ok(false);
        }
        let k = self.operand(look(o, 4)?)?.pre_mul();
        while i < n && self.take(price::PRE) {
            let v = Ext3::pre_mul_apply(&k, self.load(x + l * i));
            self.store(t + l * i, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// [`op::INNER`]. `PIECE`: products added.
    #[inline(never)]
    fn inner(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (LIMBS, look(o, 2)? as usize);
        let (dst, x, y) = (self.row(look(o, 1)?, 1)?, self.row(look(o, 3)?, n)?, self.row(look(o, 4)?, n)?);
        let mut i = self.at(PIECE);
        if !self.take(price::OP + price::ADD) {
            return Ok(false);
        }
        let mut acc = [0u64; 5];
        let from = i;
        while i < n && self.take(price::PRODUCT) {
            product(&mut acc, &self.load(x + l * i), &self.load(y + l * i));
            i += 1;
        }
        let v = ext3_combine(acc) ^ if from == 0 { Ext3::ZERO } else { self.load(dst) };
        self.store(dst, &v);
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// [`op::COPY`], in one piece.
    #[inline(never)]
    fn copy(&mut self, o: &[u16]) -> Step<bool> {
        let n = look(o, 2)? as usize;
        let t = self.row(look(o, 1)?, n)?;
        if !self.take(price::OP + price::ADD * n as u64) {
            return Ok(false);
        }
        for (i, r) in some(o, 3, n)?.iter().enumerate() {
            let v = self.operand(*r)?;
            self.store(t + LIMBS * i, &v);
        }
        Ok(true)
    }

    /// The units of the operation, or zero when it does not fit.
    #[inline(always)]
    fn sum(&mut self, o: &[u16], terms: usize) -> Step<usize> {
        let counts = look(o, 1)?;
        let (products, scaled) = ((counts & 0xff) as usize, (counts >> 8) as usize);
        let cost = price::OP + price::TERM * terms as u64 + price::PRODUCT * products as u64 + price::SCALED * scaled as u64;
        if !self.take(cost) {
            return Ok(0);
        }
        let mut at = 3 + terms;
        let mut v = self.total(some(o, 3, terms)?)?;
        if products != 0 {
            let mut acc = [0u64; 5];
            for _ in 0..products {
                let sides = look(o, at)?;
                let (l, r) = ((sides & 0xff) as usize, (sides >> 8) as usize);
                let (left, right) = some(o, at + 1, l + r)?.split_at(l);
                let a = self.total(left)?;
                if r == 0 {
                    v ^= a.square();
                } else {
                    let b = self.total(right)?;
                    product(&mut acc, &a, &b);
                }
                at += 1 + l + r;
            }
            v ^= ext3_combine(acc);
        }
        for x in some(o, at, 2 * scaled)?.chunks_exact(2) {
            v ^= self.scaled(&self.operand(x[1])?, x[0] as usize)?;
        }
        self.put(look(o, 2)?, &v)?;
        Ok(at + 2 * scaled)
    }

    /// `x` times the `i`-th constant of the base field.
    #[inline(never)]
    fn scaled(&self, x: &Ext3, i: usize) -> Step<Ext3> {
        Ok(x.mul_gf64(GF2_64(look(self.scalars, i)?)))
    }

    /// `ring_sigma`: `sum_(k < 64 LIMBS) c_k alpha^k`, the bits of `c_k` those at `k` of the 64 values.
    #[inline(never)]
    fn ring(&self, alpha: u16, at: usize) -> Step<Ext3> {
        let a = self.operand(alpha)?.pre_mul();
        let mut s = Ext3::ZERO;
        for limb in (0..LIMBS).rev() {
            let mut m: [u64; 64] = core::array::from_fn(|u| self.word(at + LIMBS * u + limb));
            transpose(&mut m);
            for c in m.iter().rev() {
                s = Ext3::pre_mul_apply(&a, s) ^ Ext3::from_gf64(GF2_64(to_tower(*c)));
            }
        }
        Ok(s)
    }

    /// `RingFrobCoeffs::eval_sum` of one claim of weight one: `sum_(i < 64 LIMBS) c_i prod_t (1 + r_t + z_t^(2^i))`. Whether it is
    /// done; `AT + PIECE` is how many of its pieces are.
    fn frobenius(&mut self, o: &[u16], n: usize) -> Step<bool> {
        loop {
            if !self.frobenius_piece(o, n)? {
                return Ok(false);
            }
            if self.at(PIECE) == 0 {
                return Ok(true);
            }
        }
    }

    /// One piece, if it fits.
    ///
    /// `c_i = s_(i mod 64) t_(i mod LIMBS)` (`dsig_binfield::pcs::RingFrobCoeffs`), where
    /// `s_a = sum_u alpha^u dual_X(u)^(2^a)` and `t_b = sum_v alpha^(64 v) dual_Y(v)^(2^b)`. The dual of a polynomial basis is
    /// `dual_X(u) = b_u / m'(X)` for `m(T) = (T + X) sum_u b_u T^u`, so `s_a = m(alpha) / ((alpha + X_a) m'(X_a))` with
    /// `X_a = X^(2^a)`, and `m(alpha)` is the product of all `alpha + X_a`: `s_a` is the product of the others over `m'(X_a)`. The
    /// conjugate `i = a + 64 j` of a value is `frob1^j` of its `2^a`-th power, and `frob1` costs no product.
    #[inline(never)]
    fn frobenius_piece(&mut self, o: &[u16], n: usize) -> Step<bool> {
        if n > MAX_FROB {
            return Err(Refused::Key);
        }
        let l = LIMBS;
        let (s, t) = (self.frob, self.frob + l * 64);
        let (zs, rs) = (t + l * l, t + l * l + l * MAX_FROB);
        let acc = rs + l * MAX_FROB;
        let key = self.key;
        let i = self.at(PIECE);
        if i == 0 {
            if !self.take(price::PRODUCT * (3 * 64 + l as u64 + 8) + (price::SCALED + 300) * 64 + 300 * n as u64 + 4_000) {
                return Ok(false);
            }
            let alpha = self.operand(look(o, 2)?)?;
            let points = some(o, 3, 2 * n)?;
            let (xs, ks) = table(key, k::FROB_X, 128).ok_or(Refused::Key)?.split_at(64);
            let factor = |a: usize| alpha ^ Ext3::from_gf64(GF2_64(xs[a]));
            let mut p = Ext3::ONE;
            for a in 0..64 {
                self.store(s + l * a, &p);
                p = times(&p, &factor(a));
            }
            let mut q = Ext3::ONE;
            for a in (0..64).rev() {
                let v = times(&self.load(s + l * a), &q).mul_pre_gf64(&PreMulGf64::new(GF2_64(ks[a])));
                self.store(s + l * a, &v);
                q = times(&q, &factor(a));
            }
            // alpha^(64 v) Y^d.
            let mut beta = alpha;
            for _ in 0..6 {
                beta = beta.square();
            }
            let masks = table(key, k::FROB_Y, (l * l) as u64).ok_or(Refused::Key)?;
            let mut q = Ext3::ONE;
            for b in 0..l {
                self.store(t + l * b, &Ext3::ZERO);
            }
            for v in 0..l {
                let mut x = q;
                for d in 0..l {
                    for b in 0..l {
                        if masks[l * b + v] >> d & 1 == 1 {
                            let y = self.load(t + l * b) ^ x;
                            self.store(t + l * b, &y);
                        }
                    }
                    x = times_y(x);
                }
                q = times(&q, &beta);
            }
            self.store(acc, &Ext3::ZERO);
            for j in 0..n {
                let (z, r) = (self.operand(points[j])?, self.operand(points[n + j])? ^ Ext3::ONE);
                self.store(zs + l * j, &z);
                self.store(rs + l * j, &r);
            }
            self.set(PIECE, 1);
            return Ok(true);
        }
        let a = i - 1;
        if !self.take(price::PRODUCT * (l * n + l + 1) as u64 + price::SQUARE * n as u64 + 60 * (l * n) as u64 + 1_000) {
            return Ok(false);
        }
        let mut inner = Ext3::ZERO;
        for j in 0..l {
            let mut p = self.load(t + l * ((a + 64 * j) % l));
            for v in 0..n {
                let mut z = self.load(zs + l * v);
                for _ in 0..j {
                    z = z.frob1();
                }
                p = times(&p, &(z ^ self.load(rs + l * v)));
            }
            inner ^= p;
        }
        let sum = self.load(acc) ^ times(&self.load(s + l * a), &inner);
        self.store(acc, &sum);
        if a == 63 {
            #[cfg(feature = "std")]
            self.note(|| Self::made(&sum));
            self.set(PIECE, 0);
            self.put(look(o, 1)?, &sum)?;
            return Ok(true);
        }
        for v in 0..n {
            let z = self.load(zs + l * v).square();
            self.store(zs + l * v, &z);
        }
        self.set(PIECE, i + 1);
        Ok(true)
    }

    // --- The openings ---

    #[inline(always)]
    fn places(&self, stage: usize) -> usize {
        self.query + (stage & 1) * MAX_QUERIES
    }

    #[inline(always)]
    fn folds(&self, stage: usize) -> usize {
        self.query + (3 + LIMBS * (stage & 1)) * MAX_QUERIES
    }

    #[inline(always)]
    fn digests(&self) -> usize {
        self.query + (3 + 2 * LIMBS) * MAX_QUERIES
    }

    fn stage_vars(&self, s: usize) -> usize {
        self.key[k::STAGE_VARS + s] as usize
    }

    /// The queries in order, each once; then by fold the factor `x_j + alpha + beta y_j` at `0` and what each bit of `j` adds.
    /// `AT`: folds done.
    fn factors(&mut self) -> Step {
        let (domain, stages, queries) = (self.key[k::DOMAIN] as usize, self.key[k::STAGES] as usize, self.key[k::QUERIES] as usize);
        let l = LIMBS;
        if self.at(0) == 0 {
            if !self.take(40 * (queries * queries) as u64 / 4 + 200 * queries as u64) {
                return Ok(());
            }
            let mask = (1u64 << (domain - self.stage_vars(0))) - 1;
            let (draws, places) = (self.draws + self.key[k::QUERY_DRAWS] as usize, self.places(0));
            let mut n = 0;
            for i in 0..queries {
                let q = self.c[draws + i] & mask;
                let mut j = n;
                while j > 0 && self.c[places + j - 1] > q {
                    j -= 1;
                }
                if j > 0 && self.c[places + j - 1] == q {
                    continue;
                }
                self.c.copy_within(places + j..places + n, places + j + 1);
                self.c[places + j] = q;
                n += 1;
            }
            self.set(3, n);
            self.set(0, 1);
        }
        let folds: usize = (0..stages).map(|s| self.stage_vars(s)).sum();
        while self.at(0) <= folds {
            let t = self.at(0) - 1;
            if !self.take((price::SCALED + 200) * (domain - t) as u64 + 2_000) {
                return Ok(());
            }
            let at = self.key[self.key[k::FOLDS] as usize + t] as usize;
            let (alpha, beta) = (self.drawn(at), self.drawn(at + l));
            let len = step_len(domain, t);
            let steps = &self.key[self.key[k::STEPS] as usize + step_at(domain, t)..][..2 * len - 1];
            let by = |c: u64| beta.mul_pre_gf64(&PreMulGf64::new(GF2_64(c)));
            let row = self.factors + l * FACTOR_VARS * t;
            let zero = alpha ^ by(steps[len]) ^ Ext3::from_gf64(GF2_64(steps[0]));
            self.store(row, &zero);
            for i in 0..domain - 1 - t {
                let f = if i == 0 { beta } else { by(steps[len + i]) } ^ Ext3::from_gf64(GF2_64(steps[1 + i]));
                self.store(row + l + l * i, &f);
            }
            self.set(0, t + 2);
        }
        let n = self.at(3);
        self.phase(LEAVES);
        self.set(2, self.key[k::ABSORBED] as usize);
        self.set(3, n);
        Ok(())
    }

    /// `AT`: stage, queries done, words of the proof read, queries, queries of the stage before and those of them met. A query's
    /// fiber: the values the stage before folded are not sent.
    fn leaves(&mut self) -> Step {
        loop {
            let (s, q) = (self.at(0), self.at(1));
            let vars = self.stage_vars(s);
            if s > 0 && q == 0 && self.at(6) == 0 {
                let (from, to, n) = (self.places(s - 1), self.places(s), self.at(3));
                if !self.take(60 * n as u64) {
                    return Ok(());
                }
                let mut m = 0;
                for i in 0..n {
                    let p = self.c[from + i] >> vars;
                    if m == 0 || self.c[to + m - 1] != p {
                        self.c[to + m] = p;
                        m += 1;
                    }
                }
                self.set(4, n);
                self.set(5, 0);
                self.set(3, m);
                self.set(6, 1);
            }
            if q == self.at(3) {
                // The tree over these leaves, from the leaves up.
                let (from, to) = (self.places(s), self.query + 2 * MAX_QUERIES);
                self.c.copy_within(from..from + q, to);
                self.set(6, 0);
                self.set(7, q);
                self.c[c::PHASE] = TREE;
                return Ok(());
            }
            let width = 1u64 << vars;
            let folds = if s == 0 { (width / 2) * (price::SCALED + 250) + (width / 2) * price::PRODUCT } else { width * price::PRODUCT };
            // The fiber's words are written, or the whole proof is.
            let most = self.at(2) + if s == 0 { 1 } else { LIMBS } * width as usize;
            if most > self.there && self.there != self.c[c::PROOF] as usize {
                self.spent = true;
                return Ok(());
            }
            // Each fold adds up what the bits of the place add to its factor.
            let bits = 64 - self.c[self.places(s) + q].leading_zeros() as u64;
            if !self.take(folds + width * price::LOAD + 1_500 + (400 + price::PLACE_BIT * bits) * vars as u64) {
                return Ok(());
            }
            self.leaf(s, q, vars)?;
            self.set(1, q + 1);
        }
    }

    #[inline(never)]
    fn leaf(&mut self, s: usize, q: usize, vars: usize) -> Step {
        let l = LIMBS;
        let (width, place) = (1usize << vars, self.c[self.places(s) + q]);
        let mut at = self.at(2);
        let mut v = [Ext3::ZERO; 32];
        // A fiber's words as they are hashed; of base values, for the first fold: each `lo`, and `lo + hi` to be scaled.
        let mut raw = [0u64; 16 * LIMBS];
        let head = header(0x1A, s, 0, place);
        let digest;
        if s == 0 {
            let w = self.c.get(self.proof + at..self.proof + at + width).ok_or(Refused::Length)?;
            digest = self.h.keccak256_slices(&[&head, bytes(w)]);
            for (b, w) in raw.chunks_exact_mut(2).zip(w.chunks_exact(2)) {
                b.copy_from_slice(&[to_tower(w[0]), to_tower(w[0] ^ w[1])]);
            }
            at += width;
        } else {
            let (known, before) = (self.places(s - 1), self.at(4));
            let mut met = self.at(5);
            for (i, (v, raw)) in v[..width].iter_mut().zip(raw.chunks_exact_mut(l)).enumerate() {
                if met < before && self.c[known + met] == place << vars | i as u64 {
                    *v = self.load(self.folds(s - 1) + l * met);
                    raw.iter_mut().zip(&v.0).for_each(|(r, x)| *r = from_tower(*x));
                    met += 1;
                } else {
                    raw.copy_from_slice(self.c.get(self.proof + at..self.proof + at + l).ok_or(Refused::Length)?);
                    *v = self.value(self.proof + at);
                    at += l;
                }
            }
            self.set(5, met);
            digest = self.h.keccak256_slices(&[&head, bytes(&raw[..l * width])]);
        }
        let to = self.digests() + 4 * q;
        for i in 0..4 {
            self.c[to + i] = word_of(&digest, i);
        }
        // The folds: `lo + (x + alpha + beta y) (lo + hi)`, at the points under this place.
        let first: usize = (0..s).map(|s| self.stage_vars(s)).sum();
        for t in 0..vars {
            let row = self.factors + l * FACTOR_VARS * (first + t);
            let half = width >> (t + 1);
            let low = vars - 1 - t;
            let mut f = [Ext3::ZERO; 16];
            f[0] = self.load(row);
            let mut j = place;
            let mut bit = low;
            while j != 0 {
                if j & 1 == 1 {
                    f[0] ^= self.load(row + l + l * bit);
                }
                j >>= 1;
                bit += 1;
            }
            for b in 0..low {
                let x = self.load(row + l + l * b);
                for u in 0..1 << b {
                    f[u | 1 << b] = f[u] ^ x;
                }
            }
            if s == 0 && t == 0 {
                for u in 0..half {
                    let (lo, d) = (raw[2 * u], raw[2 * u + 1]);
                    v[u] = f[u].mul_pre_gf64(&PreMulGf64::new(GF2_64(d))) ^ Ext3::from_gf64(GF2_64(lo));
                }
            } else {
                for u in 0..half {
                    let (lo, hi) = (v[2 * u], v[2 * u + 1]);
                    v[u] = lo ^ times(&f[u], &(lo ^ hi));
                }
            }
        }
        let to = self.folds(s) + l * q;
        self.store(to, &v[0]);
        self.set(2, at);
        Ok(())
    }

    /// `AT`: stage, .., words of the proof read, .., the level and how many nodes are known in it.
    fn tree(&mut self) -> Step {
        let s = self.at(0);
        let height = self.key[k::DOMAIN] as usize - (0..=s).map(|s| self.stage_vars(s)).sum::<usize>();
        let (nodes, digests) = (self.query + 2 * MAX_QUERIES, self.digests());
        loop {
            let (level, n) = (self.at(6), self.at(7));
            if level == height {
                let root = self.proof + self.key[k::STAGE_ROOTS + s] as usize;
                if n != 1 || (0..4).any(|i| self.c[digests + i] != self.c[root + i]) {
                    return Err(Refused::Root);
                }
                if s + 1 < self.key[k::STAGES] as usize {
                    self.set(0, s + 1);
                    self.set(1, 0);
                    self.set(6, 0);
                    self.c[c::PHASE] = LEAVES;
                    return Ok(());
                }
                if self.at(2) != self.c[c::PROOF] as usize {
                    return Err(Refused::Length);
                }
                self.set(1, 0);
                self.c[c::PHASE] = FINAL;
                return Ok(());
            }
            // A sibling a node at most.
            if self.at(2) + 4 * n > self.there && self.there != self.c[c::PROOF] as usize {
                self.spent = true;
                return Ok(());
            }
            if !self.take(price::HASH * n as u64) {
                return Ok(());
            }
            let (mut i, mut m, mut at) = (0, 0, self.proof + self.at(2));
            while i < n {
                let node = self.c[nodes + i];
                let head = header(0x1B, s, level as u64 + 1, node >> 1);
                let one = digests + 4 * i;
                let d = if i + 1 < n && self.c[nodes + i + 1] == node ^ 1 {
                    i += 2;
                    self.h.keccak256_slices(&[&head, bytes(&self.c[one..one + 8])])
                } else {
                    i += 1;
                    let sibling = bytes(self.c.get(at..at + 4).ok_or(Refused::Length)?);
                    let known = bytes(&self.c[one..one + 4]);
                    at += 4;
                    self.h.keccak256_slices(&if node & 1 == 0 { [&head, known, sibling] } else { [&head, sibling, known] })
                };
                for w in 0..4 {
                    self.c[digests + 4 * m + w] = word_of(&d, w);
                }
                self.c[nodes + m] = node >> 1;
                m += 1;
            }
            self.set(2, at - self.proof);
            self.set(6, level + 1);
            self.set(7, m);
        }
    }

    /// `AT + 1`: queries done; `AT + 3`: queries of the last stage.
    fn last(&mut self) -> Step {
        let (vars, l) = (self.key[k::FINAL_VARS] as usize, LIMBS);
        let (s, from) = (self.at(0), self.proof + self.key[k::FINAL_AT] as usize);
        loop {
            let q = self.at(1);
            if q == self.at(3) {
                // What was proved, where whoever uses the check finds it whatever its key.
                let (at, len) = (self.key[k::STATEMENT] as usize, self.key[k::STATEMENT_LEN] as usize);
                self.c.copy_within(self.proof + at..self.proof + at + len, c::LEN);
                // After a shorter statement come the header's words after it, as the key has them, and zeros after those.
                let rest = &table(self.key, k::HEADER_AT, self.key[k::HEADER]).ok_or(Refused::Key)?[at + len..];
                for i in len..STATEMENT_WORDS {
                    self.c[c::LEN + i] = rest.get(i - len).copied().unwrap_or(0);
                }
                self.c[c::LEN + STATEMENT_WORDS..c::LEN + STATEMENT_WORDS + super::settle::WORDS].fill(0);
                self.phase(DONE);
                self.spent = true;
                return Ok(());
            }
            let cost = (1u64 << vars) * (price::SCALED + 350) + 500 + if q == 0 { price::LOAD << vars } else { 0 };
            if !self.take(cost) {
                return Ok(());
            }
            if q == 0 {
                for i in 0..=1 << vars {
                    let v = self.value(from + l * i);
                    self.store(self.frob + l * i, &v);
                }
            }
            self.evaluate(s, q, vars)?;
            self.set(1, q + 1);
        }
    }

    /// `final_codeword_at`.
    #[inline(never)]
    fn evaluate(&self, s: usize, q: usize, vars: usize) -> Step {
        let l = LIMBS;
        let mut place = self.c[self.places(s) + q];
        let first: usize = (0..=s).map(|s| self.stage_vars(s)).sum();
        let mut v = [Ext3::ZERO; 32];
        let point = |step: usize, j: u64| {
            let domain = self.key[k::DOMAIN] as usize;
            let w = &self.key[self.key[k::STEPS] as usize + step_at(domain, step)..][..step_len(domain, step)];
            let (mut x, mut j, mut i) = (w[0] ^ j & 1, j >> 1, 1);
            while j != 0 {
                x ^= w[i] & (j & 1).wrapping_neg();
                (j, i) = (j >> 1, i + 1);
            }
            x
        };
        for t in 0..vars {
            let x = PreMulGf64::new(GF2_64(point(first + t, place)));
            for i in 0..1 << (vars - 1 - t) {
                let (lo, hi) = if t == 0 { (self.load(self.frob + 2 * l * i), self.load(self.frob + 2 * l * i + l)) } else { (v[2 * i], v[2 * i + 1]) };
                v[i] = lo ^ hi.mul_pre_gf64(&x);
            }
            place >>= 1;
        }
        let x = PreMulGf64::new(GF2_64(point(first + vars, place)));
        let high = self.load(self.frob + (l << vars)).mul_pre_gf64(&x);
        if v[0] ^ high != self.load(self.folds(s) + l * q) {
            return Err(Refused::Final);
        }
        Ok(())
    }
}

/// Of two places `(free, top) place` one after the other in a list of [`op::RUNS`], how many of the highest coordinates they choose alike,
/// and whether the first went the other way at the next: the two ways add up to what is before them.
#[inline(always)]
pub(super) fn alike(before: Option<(usize, usize, u32)>, (free, top, w): (usize, usize, u32)) -> (usize, bool) {
    let Some((f, t, b)) = before.filter(|p| p.1 == top) else { return (0, false) };
    let (d, depth) = (t - f, top - free);
    let m = d.min(depth);
    let differ = (b >> (d - m)) ^ (w >> (depth - m));
    let same = m - (32 - differ.leading_zeros() as usize).min(m);
    (same, same < m)
}

/// The product. One copy of it serves the program: written out at each place it is needed, the products are most of the program's bytes.
#[inline(never)]
fn times(a: &Ext3, b: &Ext3) -> Ext3 {
    *a * *b
}

/// Add the product, before its evaluations are put together.
#[inline(never)]
fn product(acc: &mut [u64; 5], a: &Ext3, b: &Ext3) {
    let (a, b) = (ext3_forms(*a), ext3_forms(*b));
    for i in 0..5 {
        acc[i] ^= gf64_mul(a[i], b[i]);
    }
}

/// `s[i]`, of a place that a key or its book names.
#[inline(always)]
fn look<T: Copy>(s: &[T], i: usize) -> Step<T> {
    s.get(i).copied().ok_or(Refused::Key)
}

/// The units after the first of the operation `o`.
#[inline(always)]
fn args<const N: usize>(o: &[u16]) -> Step<[u16; N]> {
    o.get(1..).and_then(|o| o.first_chunk()).copied().ok_or(Refused::Key)
}

/// The `n` of `s` from `at` on, of a place that a key or its book names.
#[inline(always)]
fn some<T>(s: &[T], at: usize, n: usize) -> Step<&[T]> {
    s.get(at..at + n).ok_or(Refused::Key)
}

/// The `i`-th value of those in the words `w`.
#[inline(always)]
fn nth(w: &[u64], i: usize) -> Step<Ext3> {
    let w = w.get(LIMBS * i..LIMBS * i + LIMBS).ok_or(Refused::Key)?;
    Ok(of(|i| w[i]))
}

/// The values of the runs `x count`.
#[inline(always)]
fn laid(runs: &[u16]) -> usize {
    runs.iter().skip(1).step_by(2).map(|n| *n as usize).sum()
}

/// Bit `u` of word `k` for bit `k` of word `u`.
fn transpose(m: &mut [u64; 64]) {
    let (mut j, mut mask) = (32, 0x0000_0000_FFFF_FFFFu64);
    while j != 0 {
        let mut i = 0;
        while i < 64 {
            let t = (m[i] >> j ^ m[i | j]) & mask;
            m[i | j] ^= t;
            m[i] ^= t << j;
            i = ((i | j) + 1) & !j;
        }
        j >>= 1;
        mask ^= mask << j;
    }
}

/// `domain, be64 tree, be64 level, be64 index, 0` (`dsig_binfield::merkle`).
#[inline(always)]
fn header(domain: u8, tree: usize, level: u64, index: u64) -> [u8; 26] {
    let mut h = [0; 26];
    h[0] = domain;
    h[8] = tree as u8;
    h[16] = level as u8;
    h[17..25].copy_from_slice(&index.to_be_bytes());
    h
}

#[inline(always)]
fn word_of(d: &Digest, i: usize) -> u64 {
    u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes"))
}

/// Words as the bytes they are on a little-endian machine, which every machine here is.
#[inline(always)]
pub fn bytes(w: &[u64]) -> &[u8] {
    // SAFETY: any 8 bytes are bytes.
    unsafe { core::slice::from_raw_parts(w.as_ptr().cast(), 8 * w.len()) }
}

#[inline(always)]
pub(super) fn units(w: &[u64], n: usize) -> &[u16] {
    let w = &w[..n.div_ceil(4)];
    // SAFETY: as in `bytes`, and `n` units are in these words.
    unsafe { core::slice::from_raw_parts(w.as_ptr().cast(), n) }
}

#[cfg(all(test, feature = "std"))]
#[path = "machine_tests.rs"]
mod tests;
