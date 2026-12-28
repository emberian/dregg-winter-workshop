// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of a step ledger, run by the L1 program itself.
//!
//! The items are those of Lean's `solanaSquaredStepBook` (`PanZk.Zkvm.SolanaSquaredBook.Program`), and
//! [`Run::item`] is its `Step` relation, field by field: each record is opened against the tree's root
//! under the siblings given, what a transaction moves comes to nothing, no balance goes below zero, no
//! transaction is done twice, and a leg or a change of key is signed by the account's own one-time key (`SigOk`). A proof of
//! the book and a run here from one root over one tape end in one root.
//!
//! A deposit always has a place: it goes to a key's account ([`DEPOSIT`]), or to a Solana account or a new one ([`CREDIT`]). An entry that is a call may go back
//! ([`BOUNCE`]); running its message is a claim. So is that it does not run, which nothing here establishes: a vault settled by runs gives every call back on its
//! quorum's word that it had to, and a vault of entries alone settles on proofs. One that is an account is put at its address with its data ([`ARRIVE`]), or goes back the same way.
//!
//! What the book would leave as a claim is refused: writes to Solana accounts, an account
//! with a floor, and a leg or a change of key without a signature. A finished run therefore needs nobody's word, a quorum's included.
//!
//! A run is the bytes of an account ([`RUN_LEN`]) that takes as many transactions as its items need. It
//! holds the ledger's counters, the transaction under way, the signature being read, and what L1 compares
//! with a batch's header: the deposit chain, and the exits as an append-only tree.

use dsig_field::keccak::keccak_p12;

use crate::bridge_vault::{Digest50, EXIT_DEPTH, MAX_EXITS, deposit_link, exit_leaf, exit_node};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::places::{EMPTY, Rise, element, place};

/// Lean `Dg`: four words.
pub type Dg = [u64; 4];

/// A batch's data before its optional directory, after the caller has removed
/// program files and account images. Both directory formats end with a tag
/// and the number of preceding payload words. Never scan user data for a tag.
pub fn before_directory(data: &[u8]) -> Option<&[u8]> {
    let Some((body, tail)) = data.split_last_chunk::<16>() else { return Some(data) };
    if !matches!(&tail[..8], b"ssq-dir2" | b"ssq-dir3") {
        return Some(data);
    }
    let words = usize::try_from(u64::from_le_bytes(*tail.last_chunk::<8>()?)).ok()?;
    body.get(..body.len().checked_sub(words.checked_mul(8)?)?)
}

pub const ZERO: Dg = [0; 4];
/// Levels of a tree of the ledger's maps, and of the tree of one-time keys (Lean `keyDepth`).
pub const DEPTH: usize = crate::places::LEVELS;
pub const KEY_DEPTH: usize = 10;
/// How many one-time keys a key has (Lean `generation`). An account's nonce says which one signs, by its remainder, and by its quotient of which generation the key is.
pub const GENERATION: u64 = 1 << KEY_DEPTH;
/// Of those, the first that sign legs, and the first that sign a change of key (Lean `legKeys`, `changeKeys`): whatever an account signed, a change of key is left to
/// it, and after that its way out ([`LAST_KEY`]).
pub const LEG_KEYS: u64 = GENERATION - 2;
pub const CHANGE_KEYS: u64 = GENERATION - 1;
/// The chains of a one-time key (Lean `sigChains`): one for each two bits of a digest. A chain is three steps long.
pub const SIG_CHAINS: usize = 128;
/// What the base-four digits of a signed message add up to (Lean `sigSum`). One salt in about eight thousand gives this sum, and the
/// signature is then checked by `3 * 128 - 234 = 150` steps of chains.
pub const SIG_SUM: u64 = 234;
pub const LIMIT: u64 = 1 << 62;
const TAG_PLAIN: u64 = 5;
const TAG_FLOOR: u64 = 6;

// The items' tags: the book's regions, and the two parts of a signature.
pub const TICK: u8 = 4;
pub const DEPOSIT: u8 = 5;
pub const BEGIN: u8 = 6;
pub const LEG: u8 = 8;
pub const EXIT: u8 = 9;
pub const END: u8 = 10;
pub const UPGRADE: u8 = 11;
pub const CREDIT: u8 = 12;
pub const ARRIVE: u8 = 13;
pub const CREATE: u8 = 14;
pub const REGISTER: u8 = 15;
pub const BOUNCE: u8 = 17;
/// Values of the signature under way: how many, then one of a chain each.
pub const SHOWN: u8 = 32;
/// The siblings of its one-time key.
pub const KEY_PATH: u8 = 33;

/// The digest of an account of the System program without data (Lean `emptyData`).
pub const EMPTY_DATA: Dg = [0x8d0d4daa0a22a69f, 0xd2225da9f93fa9ce, 0x2963a44310df515a, 0x6125b3c4f7c0e17f];

/// What crosses the boundary of a ledger, either way (Lean `Crossing`): `n` lamports for `to`, and the digest `data` of what comes along.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Crossing {
    pub to: Dg,
    pub n: u64,
    pub kind: u64,
    pub data: Dg,
}

/// Lamports alone (Lean `kValue`).
pub const VALUE: u64 = 0;
/// A call. Down: a message its signers signed above, which runs as its entry is taken or goes back. Up: an instruction for a program
/// above ([`crate::bridge_vault::Call`]).
pub const CALL: u64 = 1;
/// An account of a Solana program, on its way to the other side with its data ([`crate::crossing`]).
pub const ACCOUNT: u64 = 2;
/// Up only: the entry numbered in `data` goes back to whom it named (Lean `kBack`).
pub const BACK: u64 = 3;
/// Tokens of the ledger above, in the kind's first byte; the second has the mint's decimals (Lean `kToken`). Down, the data is of who has them back and the mint. Up, it is
/// the mint. An entry of them is added to an account's balance where the mint is registered and the account has room, and goes back whole anywhere else. 4 is
/// [`crate::bridge_vault::KIND_SEAL`].
pub const TOKEN: u64 = 5;

/// The kind of tokens of a mint with `decimals`.
pub const fn token_kind(decimals: u8) -> u64 {
    TOKEN | (decimals as u64) << 8
}

/// Whether what crosses with this kind is tokens, and no lamports.
pub const fn is_token(kind: u64) -> bool {
    kind & 0xff == TOKEN
}

/// The data of an entry (Lean `carried`): who has it back, and the digest of what it carries, zero for lamports alone.
pub fn carried(back: &Dg, what: &Dg) -> Dg {
    compress(back, what)
}

impl Crossing {
    /// `n` lamports for `to`.
    pub fn value(to: Dg, n: u64) -> Self {
        Crossing { to, n, kind: VALUE, data: ZERO }
    }

    /// The entry number `index`, of `n` lamports, given back.
    pub fn given_back(back: Dg, n: u64, index: u64) -> Self {
        Crossing { to: back, n, kind: BACK, data: [index, 0, 0, 0] }
    }

    /// `n` tokens of the mint at `mint`, whose amounts have `decimals`, that go up to `back`: an entry's return, or what a transaction sends.
    pub fn token_back(back: Dg, n: u64, decimals: u8, mint: Dg) -> Self {
        Crossing { to: back, n, kind: token_kind(decimals), data: mint }
    }

    pub fn is_token(&self) -> bool {
        is_token(self.kind)
    }

    /// The lamports that cross: none with tokens.
    pub fn lamports(&self) -> u64 {
        if self.is_token() { 0 } else { self.n }
    }

    /// As `bridge_vault::CHECK_FLOWS` takes it: to whom, lamports, the kind, the data.
    pub fn to_bytes(&self) -> [u8; 80] {
        let mut b = [0; 80];
        b[..32].copy_from_slice(&bytes(&self.to));
        b[32..40].copy_from_slice(&self.n.to_le_bytes());
        b[40..48].copy_from_slice(&self.kind.to_le_bytes());
        b[48..].copy_from_slice(&bytes(&self.data));
        b
    }

    pub fn from_bytes(b: &[u8; 80]) -> Self {
        let mut r = Reader(b);
        let mut next = || r.word().expect("80 bytes");
        let mut four = |_| -> [u64; 2] { [next(), next()] };
        let [a, b, c, d, e] = [0; 5].map(&mut four);
        Crossing { to: [a[0], a[1], b[0], b[1]], n: c[0], kind: c[1], data: [d[0], d[1], e[0], e[1]] }
    }

    /// Its blocks in the digest of a batch's entries (`tag` 1) or exits (2).
    pub fn blocks(&self, tag: u64) -> [Dg; 3] {
        [self.to, self.data, [tag, self.n, self.kind, 0]]
    }
}

/// The exits a transaction owes, first to last (Lean `owed`).
pub fn owed(exits: &[Crossing]) -> Dg {
    exits.iter().rfold(ZERO, |rest, x| owe(x, &rest))
}

/// What is owed when `x` is and then `rest`.
pub fn owe(x: &Crossing, rest: &Dg) -> Dg {
    compress(&x.to, &compress(&x.data, &compress(&[8, x.n, x.kind, 0], rest)))
}

/// The compression function (Lean `Comp` of the book): one block of TurboSHAKE256 with domain `0x1F`.
pub fn compress(a: &Dg, b: &Dg) -> Dg {
    let mut s = [0; 25];
    s[..4].copy_from_slice(a);
    s[4..8].copy_from_slice(b);
    s[8] = 0x1F;
    s[16] = 1 << 63;
    keccak_p12(&mut s);
    [s[0], s[1], s[2], s[3]]
}

pub fn chain_from(x: Dg, l: &[Dg]) -> Dg {
    l.iter().fold(x, |x, y| compress(&x, y))
}

/// Where the digest of the one-time key for `nonce` starts: at the number of its generation (Lean `genOf`).
pub fn start_of(nonce: u64) -> Dg {
    [0, nonce >> KEY_DEPTH, 0, 0]
}

/// The place among its key's of the one-time key for `nonce`.
pub fn place_of(nonce: u64) -> u64 {
    nonce % GENERATION
}

/// The nonce that an update of an account at the nonce `now` is for, which leaves out `skip` of them (Lean `inKey`, `MayBe`): of the generation that the account is in, and never the last there is. Whoever makes a
/// batch names it where a proof shows the leg and nobody signed for a nonce, so without this two updates could take an account to its end. Whoever signs has a key of this generation alone.
pub fn update_of(now: u64, skip: u64) -> Option<u64> {
    now.checked_add(skip).filter(|n| n >> KEY_DEPTH == now >> KEY_DEPTH && *n < u64::MAX)
}

/// How a leg is signed, as its item has it above the bit that says whether it is (Lean `legProg`): in the low ten bits how many of the account's nonces it leaves out, and above them how many
/// slots after the ledger's the slot is that its signature names, the last it is good in (Lean `GoodIn`). Whoever signs does not know which batch takes the leg, and a one-time key signs once.
pub fn leg_how(skip: u64, far: u64) -> Option<u64> {
    (skip < GENERATION && far < 1 << (63 - KEY_DEPTH)).then_some(far << KEY_DEPTH | skip)
}

/// The first nonce of the generation after that of `nonce`, which an account has after a change of key (Lean `nextFirst`).
pub fn next_first(nonce: u64) -> Option<u64> {
    ((nonce >> KEY_DEPTH) + 1).checked_mul(GENERATION)
}

/// What a one-time key signs of the change of the key `vk` of the account `key` to `next`, in the instance `inst` (Lean `changeOf`). The first digest is that the change is done under.
pub fn change_of(vk: &Dg, key: &Dg, next: &Dg, nonce: u64, inst: &Dg) -> [Dg; 2] {
    let u = chain_from(ZERO, &[*key, *next, [3, nonce, 0, 0]]);
    let claim = chain_from(ZERO, &[*vk, u, [4, 0, 0, 0]]);
    [u, chain_from(ZERO, &[claim, *inst, [12, 0, 0, 0]])]
}

/// The value `steps` along a chain from `x` (Lean `walk`).
pub fn walk(x: Dg, steps: u64) -> Dg {
    (0..steps).fold(x, |x, _| compress(&x, &ZERO))
}

/// The message whose digits a signature of `m` with the salt `salt` opens (Lean `salted`).
pub fn salted(m: &Dg, salt: u64) -> Dg {
    compress(m, &[salt, 0, 0, 0])
}

/// The sum of the base-four digits of `m` (Lean `digitSum sigChains`).
pub fn digit_sum(m: &Dg) -> u64 {
    // Each pair of bits is its low bit and twice its high one.
    m.iter().map(|w| (w & 0x5555_5555_5555_5555).count_ones() as u64 + 2 * (w & 0xAAAA_AAAA_AAAA_AAAA).count_ones() as u64).sum()
}

/// One chain of a signature (Lean `ends`): the value shown at the lowest digit of `*m` is walked to the chain's end and hashed into the
/// one-time key so far; `*m` loses the digit, which is returned.
pub fn open_chain(m: &mut Dg, acc: &mut Dg, shown: &Dg) -> u64 {
    let d = m[0] & 3;
    *acc = compress(acc, &walk(*shown, 3 - d));
    *m = core::array::from_fn(|i| m[i] >> 2 | m.get(i + 1).map_or(0, |w| w << 62));
    d
}

/// The engine's digest that these four words are (Lean `wide`).
pub fn wide(x: &Dg) -> Digest50 {
    let mut d = [0; 50];
    d[..32].copy_from_slice(&bytes(x));
    d
}

pub fn bytes(x: &Dg) -> [u8; 32] {
    let mut d = [0; 32];
    x.iter().zip(d.chunks_exact_mut(8)).for_each(|(w, c)| c.copy_from_slice(&w.to_le_bytes()));
    d
}

/// Why an item is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// Not an item, or cut short.
    Shape,
    /// Not in its place: inside a transaction or outside one, or before a signature is read.
    Order,
    /// Not an account of a key.
    Kind,
    /// An amount, a balance, the vault or a counter out of range.
    Amount,
    /// A record or a transaction that is not in the tree where it is said to be.
    Opening,
    /// What the transaction moved does not come to nothing.
    Unbalanced,
    /// The transaction is not of the accounts it touched, or not of the exits it paid.
    Names,
    /// Not the account's signature.
    Signature,
    /// More exits than a batch may have.
    Exits,
}

/// Lean `Small`: a signed amount.
fn small(x: u64) -> bool {
    x.wrapping_add(LIMIT) < 1 << 63
}

/// The words at the front of an item.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, Refused> {
        let (b, rest) = self.0.split_first().ok_or(Refused::Shape)?;
        self.0 = rest;
        Ok(*b)
    }

    fn word(&mut self) -> Result<u64, Refused> {
        let (w, rest) = self.0.split_first_chunk().ok_or(Refused::Shape)?;
        self.0 = rest;
        Ok(u64::from_le_bytes(*w))
    }

    fn dg(&mut self) -> Result<Dg, Refused> {
        Ok([self.word()?, self.word()?, self.word()?, self.word()?])
    }
}

/// The address of an account that is made (Lean `homeOf`): of its key, its floor, its first commitment and a number its maker chose. An entry of the queue and
/// a payment name an account by its address alone, so no other account is made there.
pub fn home_of(vk: &Dg, floor: Option<&Dg>, commitment: &Dg, number: u64) -> Dg {
    let tag = if floor.is_some() { TAG_FLOOR } else { TAG_PLAIN };
    chain_from(ZERO, &[*vk, floor.copied().unwrap_or(ZERO), *commitment, [tag, number, 0, 0]])
}

/// Which siblings of a leaf are read: the others are an empty tree's.
fn some(b: &mut Reader<'_>) -> Result<u32, Refused> {
    let (n, rest) = b.0.split_first_chunk().ok_or(Refused::Shape)?;
    b.0 = rest;
    Ok(u32::from_le_bytes(*n))
}

/// Lean `Put`: by what is read next, the map with the root `*r` has `v` at `key`, zero where nothing is, and with `w` there the root is the new `*r`. Data: how many trees are over the key; the first of
/// them that it shares with one other key, whose record then is where `v` would be (zero where there is none), and that record, by how many blocks; then of each tree, the last first, which siblings are not an empty tree's, a bit each from the leaf up, and those.
fn put(b: &mut Reader<'_>, key: &Dg, v: Dg, w: Dg, r: &mut Dg) -> Result<(), Refused> {
    let (trees, from) = (b.byte()?, b.byte()?);
    if from >= trees {
        return Err(Refused::Opening);
    }
    let mut other = None;
    if from > 0 {
        let n = b.byte()?;
        if !matches!(n, 2 | 6) {
            return Err(Refused::Opening);
        }
        let first = place(&b.dg()?);
        let mut leaf = first;
        for _ in 1..n {
            leaf = compress(&leaf, &b.dg()?);
        }
        other = Some([first, leaf]);
    }
    let mut rise = Rise::begin(place(key), v, w, trees, from, other).ok_or(Refused::Opening)?;
    loop {
        let some = some(b)?;
        if let Some([old, new]) = rise.tree(|l| if some >> l & 1 == 1 { b.dg() } else { Ok(EMPTY[l]) }, Refused::Opening)? {
            if old != *r {
                return Err(Refused::Opening);
            }
            *r = new;
            return Ok(());
        }
    }
}

/// The set with the root `r` has `x` (Lean `IsIn`), by what is read next.
fn member(b: &mut Reader<'_>, x: &Dg, r: &Dg) -> Result<(), Refused> {
    let v = element(x);
    put(b, x, v, v, &mut { *r })
}

/// Lean `PortAdd`.
fn port_add(p: &Dg, d0: u64, a: u64, d1: u64) -> Result<Dg, Refused> {
    let b = p[1].wrapping_add(d0);
    if !small(d0) || b >= LIMIT {
        return Err(Refused::Amount);
    }
    if a == 0 {
        return Ok([if p[0] == 2 { 2 } else { 1 }, b, p[2], p[3]]);
    }
    let d = p[3].wrapping_add(d1);
    if (p[0] == 2 && p[2] != a) || !small(d1) || d >= LIMIT {
        return Err(Refused::Amount);
    }
    Ok([2, b, a, d])
}

/// Bytes of a run's account.
pub const RUN_LEN: usize = 8 + 32 + 32 + size_of::<Counters>() + 32 + (EXIT_DEPTH + 1) * 32;
pub const RUN_SEED: &[u8; 8] = b"SSQRUN01";

/// The words of a run: Lean `Cx`, what the signature under way still needs, and L1's counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Counters {
    /// The root the run began at.
    pub pre: Dg,
    pub acc: Dg,
    pub done: Dg,
    pub reg: Dg,
    /// The instance's name in the statements its accounts sign.
    pub inst: Dg,
    tx: Dg,
    nm: Dg,
    /// What the transaction still has to pay (Lean `Cx.pay`).
    pay: Dg,
    /// The statement being signed with its salt, less the digits read; the one-time key so far; the account's key.
    sig_m: Dg,
    sig_acc: Dg,
    sig_vk: Dg,
    pub vault: u64,
    pub fees: u64,
    pub inbox: u64,
    pub slot: u64,
    pub bond: u64,
    moved: u64,
    asset: u64,
    moved_asset: u64,
    /// `0` between transactions, `1` in one, `2` once it has a leg; [`CONSENT`]: no batch's run, but a signature alone.
    op: u64,
    sig_nonce: u64,
    /// Values still to be read, and one for the path; `0`: no signature is under way.
    sig_left: u64,
    /// The sum of the digits read.
    sig_sum: u64,
    pub acts: u64,
    pub seq: u64,
    pub exits: u64,
    pub exits_total: u64,
}

/// The one-time key of an account that signs where its lamports go when its ledger ends ([`crate::wind_out`]): the last of the key it has then, which the
/// ledger takes for nothing.
pub const LAST_KEY: u64 = GENERATION - 1;
const CONSENT: u64 = 3;

const COUNTER_WORDS: usize = size_of::<Counters>() / 8;

/// A run between two of its transactions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    /// Who may add to it.
    pub payer: Digest,
    /// The vault whose batch it is.
    pub vault: Digest,
    pub c: Counters,
    /// The deposit chain with the deposits taken in.
    pub inbox_chain: Digest,
    /// Roots of the full subtrees of the exits so far, by level.
    frontier: Frontier,
}

impl Counters {
    fn words(&self) -> [u64; COUNTER_WORDS] {
        // SAFETY: `repr(C)` of `u64`s and arrays of them alone, so of this many words with no padding.
        unsafe { core::mem::transmute(*self) }
    }

    fn of(w: [u64; COUNTER_WORDS]) -> Self {
        // SAFETY: as in `words`; every word is a value of its field.
        unsafe { core::mem::transmute(w) }
    }

    /// Lean `rootOf`, of the counters.
    pub fn root(&self) -> Dg {
        let a = chain_from(ZERO, &[self.acc, self.done, [self.fees, self.inbox, 0, 0]]);
        chain_from(ZERO, &[a, self.reg, [self.vault, self.slot, self.bond, 0]])
    }

    /// A signature of `m` with the salt `salt` by the one-time key of `vk` for `nonce` is to be read next.
    fn sign(&mut self, m: &Dg, salt: u64, vk: Dg, nonce: u64) {
        (self.sig_m, self.sig_acc, self.sig_vk) = (salted(m, salt), start_of(nonce), vk);
        (self.sig_nonce, self.sig_left, self.sig_sum) = (nonce, SIG_CHAINS as u64 + 1, 0);
    }

    /// Whether nothing is under way.
    pub fn idle(&self) -> bool {
        self.op == 0 && self.sig_left == 0
    }
}

impl Run {
    /// Begin at the counters `c`, whose root is `c.pre` of the run.
    pub fn new(payer: Digest, vault: Digest, inbox_chain: Digest, mut c: Counters) -> Self {
        c.pre = c.root();
        Run { payer, vault, c, inbox_chain, frontier: [[0; 32]; EXIT_DEPTH + 1] }
    }

    /// Begin to read a signature of `m` with the salt `salt` by the last one-time key of `vk`, a key of the generation `generation`: [`SHOWN`] and a [`KEY_PATH`], and
    /// nothing else. A signature is good for one generation alone, so whoever says another has none.
    pub fn consent(payer: Digest, vault: Digest, m: Dg, vk: Dg, salt: u64, generation: u64) -> Self {
        let mut c = Counters { op: CONSENT, tx: m, ..Counters::default() };
        c.sign(&m, salt, vk, generation << KEY_DEPTH | LAST_KEY);
        Run { payer, vault, c, inbox_chain: [0; 32], frontier: [[0; 32]; EXIT_DEPTH + 1] }
    }

    /// Whether the holder of `vk` signed `m` for `vault`.
    pub fn consents(&self, vault: &Digest, m: &Dg, vk: &Dg) -> bool {
        let c = &self.c;
        c.op == CONSENT && c.sig_left == 0 && self.vault == *vault && c.tx == *m && c.sig_vk == *vk
    }

    pub fn write(&self, out: &mut [u8; RUN_LEN]) {
        out[..8].copy_from_slice(RUN_SEED);
        out[8..40].copy_from_slice(&self.payer);
        out[40..72].copy_from_slice(&self.vault);
        let (words, rest) = out[72..].split_at_mut(8 * COUNTER_WORDS);
        words.chunks_exact_mut(8).zip(self.c.words()).for_each(|(c, w)| c.copy_from_slice(&w.to_le_bytes()));
        rest[..32].copy_from_slice(&self.inbox_chain);
        rest[32..].copy_from_slice(self.frontier.as_flattened());
    }

    pub fn read(b: &[u8; RUN_LEN]) -> Option<Self> {
        let at = |i: usize| -> Digest { b[i..i + 32].try_into().expect("32 bytes") };
        if &b[..8] != RUN_SEED {
            return None;
        }
        let mut w = [0; COUNTER_WORDS];
        w.iter_mut().zip(b[72..].chunks_exact(8)).for_each(|(w, c)| *w = u64::from_le_bytes(c.try_into().expect("8 bytes")));
        let end = 72 + 8 * COUNTER_WORDS;
        Some(Run {
            payer: at(8),
            vault: at(40),
            c: Counters::of(w),
            inbox_chain: at(end),
            frontier: core::array::from_fn(|i| at(end + 32 + 32 * i)),
        })
    }

    /// Run the items of `b`, one after another.
    pub fn items(&mut self, h: &impl Keccak256Oracle, b: &[u8]) -> Result<(), Refused> {
        let mut b = Reader(b);
        while let Some((&tag, rest)) = b.0.split_first() {
            b.0 = rest;
            self.item(h, tag, &mut b)?;
        }
        Ok(())
    }

    /// One item, by the rule of its region (Lean `Step`).
    fn item(&mut self, h: &impl Keccak256Oracle, tag: u8, b: &mut Reader<'_>) -> Result<(), Refused> {
        if self.c.op == CONSENT && !matches!(tag, SHOWN | KEY_PATH) {
            return Err(Refused::Order);
        }
        // A signature is read whole before anything else happens.
        match (self.c.sig_left, tag) {
            (0, SHOWN | KEY_PATH) => return Err(Refused::Order),
            (0, _) | (2.., SHOWN) | (1, KEY_PATH) => {}
            _ => return Err(Refused::Order),
        }
        match tag {
            TICK => self.tick(),
            DEPOSIT => self.deposit(h, b),
            CREDIT => self.credit(h, b),
            CREATE => self.create(b),
            REGISTER => self.register(b),
            BOUNCE => self.bounce(h, b),
            ARRIVE => self.arrive(h, b),
            UPGRADE => self.upgrade(b),
            BEGIN => self.begin(b),
            LEG => self.leg(b),
            SHOWN => self.shown(b),
            KEY_PATH => self.key_path(b),
            EXIT => self.exit(h, b),
            END => self.end(b),
            _ => Err(Refused::Shape),
        }
    }

    fn between(&self) -> Result<(), Refused> {
        if self.c.op == 0 { Ok(()) } else { Err(Refused::Order) }
    }

    fn inside(&self) -> Result<(), Refused> {
        if self.c.op != 0 { Ok(()) } else { Err(Refused::Order) }
    }

    #[inline(never)]
    fn tick(&mut self) -> Result<(), Refused> {
        self.between()?;
        self.c.slot = self.c.slot.checked_add(1).ok_or(Refused::Amount)?;
        self.c.acts += 1;
        Ok(())
    }

    /// The record's six blocks, the amount, the siblings, the entry's data.
    #[inline(never)]
    fn deposit(&mut self, h: &impl Keccak256Oracle, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let [k, vk, m, fl, cm, pt] = record(b)?;
        let n = b.word()?;
        if n >= LIMIT {
            return Err(Refused::Amount);
        }
        let new = port_add(&pt, n, 0, 0)?;
        let head = chain_from(ZERO, &[k, vk, m, fl, cm]);
        put(b, &k, compress(&head, &pt), compress(&head, &new), &mut self.c.acc)?;
        self.hold(n)?;
        self.queue(h, &Crossing { to: k, n, kind: VALUE, data: b.dg()? })
    }

    /// What every entry does beside its account (Lean `queueM`).
    fn queue(&mut self, h: &impl Keccak256Oracle, x: &Crossing) -> Result<(), Refused> {
        let c = &mut self.c;
        self.inbox_chain = deposit_link(h, &self.inbox_chain, c.inbox, x.n, &wide(&x.to), x.kind, &bytes(&x.data));
        c.inbox = c.inbox.checked_add(1).ok_or(Refused::Amount)?;
        c.acts += 1;
        Ok(())
    }

    fn hold(&mut self, n: u64) -> Result<(), Refused> {
        self.c.vault = self.c.vault.checked_add(n).filter(|v| *v < LIMIT).ok_or(Refused::Amount)?;
        Ok(())
    }

    /// The entry goes back: who has it, and what it carried (Lean `backM`).
    fn give_back(&mut self, h: &impl Keccak256Oracle, to: Dg, n: u64, kind: u64, b: &mut Reader<'_>) -> Result<(), Refused> {
        let (back, what, index) = (b.dg()?, b.dg()?, self.c.inbox);
        self.queue(h, &Crossing { to, n, kind, data: carried(&back, &what) })?;
        self.pay_out(h, &Crossing::given_back(back, n, index))
    }

    /// Whom a call or an account was for, the amount, which of the two; who has it back, what it carried.
    #[inline(never)]
    fn bounce(&mut self, h: &impl Keccak256Oracle, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let (k, n, kind) = (b.dg()?, b.word()?, b.word()?);
        if n >= LIMIT {
            return Err(Refused::Amount);
        }
        if !matches!(kind, CALL | ACCOUNT) {
            return Err(Refused::Kind);
        }
        self.give_back(h, k, n, kind, b)
    }

    /// The address of an account that comes down, the amount, whether lamports alone are there, how many; who has it back, the digest of its
    /// owner and data; the siblings (Lean `Step.arrive`).
    #[inline(never)]
    fn arrive(&mut self, h: &impl Keccak256Oracle, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let (k, n, there, l) = (b.dg()?, b.word()?, b.word()? & 1 == 1, b.word()?);
        let l = if there { l } else { 0 };
        let total = l.wrapping_add(n);
        if n >= LIMIT || total >= LIMIT {
            return Err(Refused::Amount);
        }
        let (back, what) = (b.dg()?, b.dg()?);
        let old = if there { chain_from(ZERO, &[k, EMPTY_DATA, [1, l, 0, 0], ZERO, ZERO, ZERO]) } else { ZERO };
        let new = chain_from(ZERO, &[k, what, [1, total, 0, 0], ZERO, ZERO, ZERO]);
        put(b, &k, old, new, &mut self.c.acc)?;
        self.hold(n)?;
        self.queue(h, &Crossing { to: k, n, kind: ACCOUNT, data: carried(&back, &what) })
    }

    /// The key, data and block of a Solana account; the amount; whether it is there; the siblings; the entry's data. Where nothing is, an
    /// account of the System program without data is made.
    #[inline(never)]
    fn credit(&mut self, h: &impl Keccak256Oracle, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let (k, mut x, mut m, n, there) = (b.dg()?, b.dg()?, b.dg()?, b.word()?, b.word()? & 1 == 1);
        if !there {
            (x, m) = (EMPTY_DATA, [1, 0, 0, 0]);
        }
        if !(1..=3).contains(&m[0]) {
            return Err(Refused::Kind);
        }
        let total = m[1].wrapping_add(n);
        if n >= LIMIT || total >= LIMIT {
            return Err(Refused::Amount);
        }
        let head = chain_from(ZERO, &[k, x]);
        let old = if there { chain_from(head, &[m, ZERO, ZERO, ZERO]) } else { ZERO };
        let new = chain_from(head, &[[m[0], total, m[2], m[3]], ZERO, ZERO, ZERO]);
        put(b, &k, old, new, &mut self.c.acc)?;
        self.hold(n)?;
        self.queue(h, &Crossing { to: k, n, kind: VALUE, data: b.dg()? })
    }

    /// The address, its key, its commitment; the siblings of the address's place, and of the key in the registry.
    #[inline(never)]
    fn create(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let (vk, com, number, there, l) = (b.dg()?, b.dg()?, b.word()?, b.word()? & 1 == 1, b.word()?);
        if vk[0] == 0 {
            return Err(Refused::Kind);
        }
        let k = home_of(&vk, None, &com, number);
        let (old, port) = if there { (chain_from(ZERO, &[k, EMPTY_DATA, [1, l, 0, 0], ZERO, ZERO, ZERO]), [1, l, 0, 0]) } else { (ZERO, ZERO) };
        let new = chain_from(ZERO, &[k, vk, [TAG_PLAIN, 0, 0, 0], ZERO, com, port]);
        put(b, &k, old, new, &mut self.c.acc)?;
        member(b, &vk, &self.c.reg)?;
        self.c.acts += 1;
        Ok(())
    }

    /// A verifier key and a zero, or the address of a mint and a one; its siblings. A mint is kept by the id of its asset (Lean `Step.mint`).
    #[inline(never)]
    fn register(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let (x, mint) = (b.dg()?, b.word()? & 1 == 1);
        let m = chain_from(ZERO, &[x, [2, 0, 0, 0]]);
        let (key, first, kept) = if mint { ([0, m[0], 0, 0], m[0], m) } else { (x, x[0], ZERO) };
        if first == 0 {
            return Err(Refused::Kind);
        }
        put(b, &key, ZERO, chain_from(ZERO, &[key, kept]), &mut self.c.reg)?;
        self.c.acts += 1;
        Ok(())
    }

    /// The record; the key that the account is to have; the siblings of the account, of that key in the registry, and of the change among what is done; the signature's
    /// salt. The present key's signature of the change follows.
    #[inline(never)]
    fn upgrade(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let [k, vk, m, fl, cm, pt] = record(b)?;
        let next = b.dg()?;
        if m[0] != TAG_PLAIN || next[0] == 0 {
            return Err(Refused::Kind);
        }
        let n = update_of(m[1], b.word()?).ok_or(Refused::Amount)?;
        if place_of(n) >= CHANGE_KEYS {
            return Err(Refused::Signature);
        }
        let nonce = next_first(n).ok_or(Refused::Amount)?;
        let old = chain_from(ZERO, &[k, vk, m, fl, cm, pt]);
        put(b, &k, old, chain_from(ZERO, &[k, next, [m[0], nonce, m[2], m[3]], fl, cm, pt]), &mut self.c.acc)?;
        member(b, &next, &self.c.reg)?;
        let [u, signed] = change_of(&vk, &k, &next, n, &self.c.inst);
        put(b, &u, ZERO, element(&u), &mut self.c.done)?;
        self.c.sign(&signed, b.word()?, vk, n);
        self.c.acts += 1;
        Ok(())
    }

    /// The transaction's digest, its salt, what it owes.
    #[inline(never)]
    fn begin(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.between()?;
        let c = &mut self.c;
        c.tx = b.dg()?;
        let salt = b.dg()?;
        c.pay = b.dg()?;
        c.nm = compress(&ZERO, &compress(&salt, &c.pay));
        (c.moved, c.asset, c.moved_asset, c.op) = (0, 0, 0, 1);
        Ok(())
    }

    /// The record, the commitment after, `(lamports, asset, amount)`, how it is signed ([`leg_how`]), the siblings, the signature's salt. The signature follows.
    #[inline(never)]
    fn leg(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.inside()?;
        let [k, vk, m, fl, cm, pt] = record(b)?;
        let com = b.dg()?;
        let (d0, a, d1) = (b.word()?, b.word()?, b.word()?);
        let how = b.word()?;
        // The nonce it is for, and the one after.
        let n = update_of(m[1], how % GENERATION).ok_or(Refused::Amount)?;
        // The slot that the signature names: this one, or a later one.
        let last = self.c.slot.checked_add(how >> KEY_DEPTH).ok_or(Refused::Amount)?;
        if place_of(n) >= LEG_KEYS {
            return Err(Refused::Signature);
        }
        let nonce = n + 1;
        let new = port_add(&pt, d0, a, d1)?;
        self.flow(d0, a, d1)?;
        let head = chain_from(ZERO, &[k, vk]);
        let old = chain_from(head, &[m, fl, cm, pt]);
        put(b, &k, old, chain_from(head, &[[m[0], nonce, m[2], m[3]], fl, com, new]), &mut self.c.acc)?;
        let salt = b.word()?;
        let c = &mut self.c;
        c.nm = compress(&c.nm, &k);
        c.op = 2;
        c.sign(&chain_from(ZERO, &[c.tx, k, com, [d0, a, d1, 0], cm, vk, c.inst, [1, n, last, 0]]), salt, vk, n);
        Ok(())
    }

    /// What the transaction moves in all, with `d0` lamports and `v` of `a` more (Lean `FlowAdd`).
    fn flow(&mut self, d0: u64, a: u64, v: u64) -> Result<(), Refused> {
        let c = &mut self.c;
        c.moved = c.moved.wrapping_add(d0);
        if !small(c.moved) {
            return Err(Refused::Amount);
        }
        if a != 0 && v != 0 {
            if c.asset != 0 && c.asset != a {
                return Err(Refused::Unbalanced);
            }
            c.moved_asset = c.moved_asset.wrapping_add(v);
            if !small(v) || !small(c.moved_asset) {
                return Err(Refused::Amount);
            }
            c.asset = a;
        }
        Ok(())
    }

    /// Some chains of a signature (Lean `ends`, and `chain` of them).
    #[inline(never)]
    fn shown(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        let (&n, rest) = b.0.split_first().ok_or(Refused::Shape)?;
        b.0 = rest;
        let c = &mut self.c;
        if n == 0 || n as u64 >= c.sig_left {
            return Err(Refused::Shape);
        }
        for _ in 0..n {
            c.sig_sum += open_chain(&mut c.sig_m, &mut c.sig_acc, &b.dg()?);
        }
        c.sig_left -= n as u64;
        Ok(())
    }

    #[inline(never)]
    fn key_path(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        let c = &mut self.c;
        // The account's nonce says which of the key's one-time keys signs, once. Another message under that key has a digit
        // below this one's somewhere, because their digits add up to the same.
        if c.sig_sum != SIG_SUM {
            return Err(Refused::Signature);
        }
        let mut v = c.sig_acc;
        for l in 0..KEY_DEPTH {
            let s = b.dg()?;
            v = if c.sig_nonce >> l & 1 == 1 { compress(&s, &v) } else { compress(&v, &s) };
        }
        if v != c.sig_vk {
            return Err(Refused::Signature);
        }
        c.sig_left = 0;
        Ok(())
    }

    /// The recipient on L1, what the transaction owes after this exit, and the lamports. More than a payment is of a message
    /// (Lean `Step.exit`, `told`), so none is here.
    #[inline(never)]
    fn exit(&mut self, h: &impl Keccak256Oracle, b: &mut Reader<'_>) -> Result<(), Refused> {
        self.inside()?;
        let (to, rest, n) = (b.dg()?, b.dg()?, b.word()?);
        if n >= LIMIT {
            return Err(Refused::Amount);
        }
        self.flow(n, 0, 0)?;
        let c = &mut self.c;
        let x = Crossing::value(to, n);
        if c.pay != owe(&x, &rest) {
            return Err(Refused::Names);
        }
        c.pay = rest;
        c.vault = c.vault.checked_sub(n).ok_or(Refused::Amount)?;
        self.pay_out(h, &x)
    }

    /// One more exit of the batch.
    fn pay_out(&mut self, h: &impl Keccak256Oracle, x: &Crossing) -> Result<(), Refused> {
        let c = &mut self.c;
        let leaf = |i| exit_leaf(h, &self.vault, c.seq, i, x);
        push_exit(h, &mut self.frontier, &mut c.exits, leaf)?;
        c.exits_total = c.exits_total.checked_add(x.n).ok_or(Refused::Amount)?;
        Ok(())
    }

    /// The fee and the siblings of the transaction among those done.
    #[inline(never)]
    fn end(&mut self, b: &mut Reader<'_>) -> Result<(), Refused> {
        let c = &mut self.c;
        // With no writes here, a transaction has a leg.
        if c.op != 2 {
            return Err(Refused::Order);
        }
        let fee = b.word()?;
        if fee >= LIMIT {
            return Err(Refused::Amount);
        }
        if c.moved.wrapping_add(fee) != 0 || c.moved_asset != 0 {
            return Err(Refused::Unbalanced);
        }
        if c.nm != c.tx || c.pay != ZERO {
            return Err(Refused::Names);
        }
        put(b, &c.tx, ZERO, element(&c.tx), &mut c.done)?;
        c.fees = c.fees.checked_add(fee).filter(|v| *v < LIMIT).ok_or(Refused::Amount)?;
        c.op = 0;
        c.acts += 1;
        Ok(())
    }

    /// The root of the exits as a batch's header has it: the leaves in order, then zeros.
    pub fn exits_root(&self, h: &impl Keccak256Oracle) -> Digest {
        root_of_exits(h, &self.frontier, self.c.exits as usize)
    }
}

/// The roots of the full subtrees of a batch's exits so far, by level.
pub type Frontier = [Digest; EXIT_DEPTH + 1];

/// One more exit after `n`, of the leaf `leaf` gives for its place.
pub fn push_exit(h: &impl Keccak256Oracle, frontier: &mut Frontier, n: &mut u64, leaf: impl FnOnce(u32) -> Digest) -> Result<(), Refused> {
    if *n as usize >= MAX_EXITS {
        return Err(Refused::Exits);
    }
    let i = *n as u32;
    let mut x = leaf(i);
    // The leaf ends every full subtree whose size divides the new count.
    let level = (i + 1).trailing_zeros() as usize;
    for l in 0..level {
        x = exit_node(h, &frontier[l], &x);
    }
    frontier[level] = x;
    *n += 1;
    Ok(())
}

/// The root of `n` exits as a batch's header has it: the leaves in order, then zeros.
pub fn root_of_exits(h: &impl Keccak256Oracle, frontier: &Frontier, n: usize) -> Digest {
    if n == MAX_EXITS {
        return frontier[EXIT_DEPTH];
    }
    // `x` is the root of the subtree of level `l` that holds leaf `n`, `z` that of zeros alone.
    let (mut x, mut z) = ([0; 32], [0; 32]);
    for l in 0..EXIT_DEPTH {
        x = if n >> l & 1 == 1 { exit_node(h, &frontier[l], &x) } else { exit_node(h, &x, &z) };
        z = exit_node(h, &z, &z);
    }
    x
}

/// A key's account at the front of `b`.
fn record(b: &mut Reader<'_>) -> Result<[Dg; 6], Refused> {
    let r = [b.dg()?, b.dg()?, b.dg()?, b.dg()?, b.dg()?, b.dg()?];
    if r[2][0] == TAG_PLAIN || r[2][0] == TAG_FLOOR { Ok(r) } else { Err(Refused::Kind) }
}
