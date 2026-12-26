//! Batched add-rotate-xor programs as a coprocessor ([`ArxCo`]): BLAKE3, SHA-256 and SHA-512
//! compressions, many instances in one proof.
//!
//! # The program and the relation
//!
//! An [`ArxProgram`] is the bytes Lean emits for a `Dsig.Compiler.Arx.Prog w`
//! (`dsig-v2/lean/Dsig/Compiler/Arx.lean`, `encode`): a straight-line program over `w`-bit
//! registers (`w` 32 or 64) of additions modulo `2^w` (`add`, `addc`), subtractions (`sub`),
//! unsigned comparisons as a word `0` or `1` (`ltu`), affine maps (`lin`: a constant XOR rotated
//! and shifted registers; `andc`: a register AND a constant; `sar`: an arithmetic shift right),
//! `(r_i AND r_j) XOR r_k` (`andx`), the low and high words of an integer product (`mul`, `mulhi`,
//! `w = 64`) and a committed copy (`copy`). Lean's
//! `rel_sound` says what [`ArxCo`] proves: for every instance, the committed words are in
//! `Rel p`, so the output words are `p.eval` of the input words.
//!
//! Per instance the segment holds a **slot** of `w`-bit words: the inputs, then one advice word
//! per advised op (the carries of an addition, bit `b` the carry out of bit `b`; the value
//! `r_i AND r_j` of an `andx`), then the outputs. No other register is committed: given the
//! advice every register is an affine function of the slot (Lean `linOps`), a sum being
//! `x ^ y ^ (c << 1)`.
//!
//! **Two sub-slots.** The slot's `bits = slot_words w` bits are committed as two power-of-two
//! sub-slots in two segments ([`ArxProgram::sub_slots`], [`ArxCo::segments`]): sub-slot A of
//! `2^sa` bits, `sa = floor(log2 bits)`, in segment `seg`, and sub-slot B of `2^sb` bits holding
//! the rest, `sb = max(6, ceil(log2 (bits - 2^sa)))`, in segment `seg_b`. A split slot commits
//! its words advice first, then inputs, then outputs: slot word `k` is committed word `c`
//! (`c = k - inputs` for an advice word, `advice + k` for an input, `k` for an output), and its
//! bit `b` of instance `i` is bit `(i << sa) | (c w + b)` of A when `c w < 2^sa`, else bit
//! `(i << sb) | (c w - 2^sa + b)` of B ([`ArxCo::word_position`]). So the ports, the only words
//! a circuit's wiring touches, are in B, and the wiring's sum-check (which runs over every
//! segment it touches) leaves A alone. BLAKE3's 12,160 bits are `8,192 + 4,096` (256 advice
//! words; 80 advice words and the 44 ports) instead of `16,384`, SHA-256's 24,320 are
//! `16,384 + 8,192` instead of `32,768`.
//! The slot stays one segment of `2^slot_vars` bits when that is no larger (SHA-512's 60,928 bits
//! would be `32,768 + 32,768`) and for a program with products, whose multiplier rows name words
//! of one segment.
//!
//! **Parts.** An [`ArxCo`] holds its instances in parts of distinct powers of two, largest first
//! (the binary digits of its instance count; [`ArxCo::capacity`] rounds a count up to one with at
//! most four parts, 6,076 runs to `4,096 + 2,048`), each part with its own sub-slot segments. The
//! parts share every step below: one zerocheck, one transpose, one positions sum-check.
//!
//! # The checks
//!
//! Constraint `k` (one per advised op in op order, then one per output) is a bitwise relation
//! `A_k & B_k = C_k` on `w` bits with `A_k`, `B_k`, `C_k` affine in the slot:
//!
//! * addition `x + y` with carries `c`, `L = c << 1`: `A = x ^ L`, `B = y ^ L`, `C = c ^ L`;
//! * `sub i j` and `ltu i j`, the sum `x + !y + 1` with carries `c`, `L = (c << 1) ^ 1`:
//!   `A = x ^ L`, `B = !y ^ L`, `C = c ^ L` (Lean `carry1Ok`); the register is
//!   `x ^ !y ^ L = x - y`, or `(c >> (w - 1)) ^ 1`, which is `1` exactly when `x < y`;
//! * `andx i j k` with value `z`: `A = r_i`, `B = r_j`, `C = z`;
//! * `copy i` with word `z`: `A = B = 0`, `C = z ^ r_i`;
//! * `mul i j`, `mulhi i j`: no relation here (`A = B = C = 0`): the register is its advice word,
//!   and [`ArxProgram::mul_pairs`] / [`ArxCo::mul_rows`] give the rows `x * y = lo + 2^64 hi`
//!   that a [`crate::intmul::IntMulCo`] proves in place on the same segment (`MulShape::WORD`;
//!   Lean `Arx.mulPair_ok` turns one row into both ops' relation). Each `mul i j` is followed by
//!   `mulhi i j`, and `i`, `j` are committed words: inputs or registers of `mul`, `mulhi`, `copy`;
//! * output `m` holding register `o`: `A = B = 0`, `C = out_m ^ r_o`.
//!
//! **Rows.** The prover evaluates the registers from the committed slot (never from a fresh
//! run, [`lanes`]: eight groups at a time on whole row words) and packs the `A` and `B` words into
//! words `k + K g` of 64 bits (`K = 2^k_vars >= 2` constraints per group; a group is one instance
//! for `w = 64` and two instances side by side, in the low and high halves, for `w = 32`), one
//! region per part. A zerocheck row is two consecutive words, constraints `2k'` and `2k' + 1` of
//! one group: bit `j` of row `k' + (K / 2) g` is bit `j % 64` of constraint `2k' + j / 64`.
//!
//! **The zerocheck** is [`crate::skip`]'s (Flock, arXiv 2607.27491, sections 4.2 to 4.3, with
//! `C` kept in the rows): the row point `tau` has its first eight coordinates pinned to public
//! constants and the rest drawn; the 128 bits of a row are the values of a polynomial of degree
//! below 128 on a subspace `S`, and one message of 128 field elements (`Q = sum eq (A B + C)` on
//! a coset; `Q` vanishes on `S`) replaces seven rounds over the bit variables and the lowest
//! constraint variable. After the challenge `lambda` the row rounds (degree 3, over the
//! constraint-pair and group variables) end at a row point `s` with each part's `A~, B~, C~`
//! there: the extensions of its rows at the bit weights `L_j(lambda)` and at its prefix of `s`.
//! Constraint `k` of a group carries the weight `eq(k >> 1, .) L_{64 (k & 1) + j}(lambda)` on
//! its bit `j`.
//!
//! **The transpose.** With `gamma`, each part's `A~ + gamma B~ + gamma^2 C~` is
//! `sum_pos W[pos] X~(s_g, pos) + const`: `X` the part's segment, `pos` a position of a group's
//! slots (the half, then the slot bit), `s_g` the group coordinates of `s`, and `W` the weights
//! `eq(. , k >> 1) L_{64 (k & 1) + j}(lambda)` of every operand bit carried back through the
//! program to the slot: a register's weight passes to the registers and advice words it is
//! affine in, in reverse op order (an addition hands its weight to both operands and, shifted
//! down one bit, to its carries; a rotation hands it back rotated). The prover runs it, in
//! `O(ops * w)` field additions and `O(K w)` multiplications, independent of the number of
//! instances; the receiver needs `W` only at `rho` and runs the program forward over the slot
//! whose bits are `eq(rho, pos)` instead (`ArxC`'s module doc). This is the Keccak coprocessor's linear-map transpose
//! ([`dsig_keccak_gkr::wiring_vector_sides`]) for a program, and Flock's (section 4.5) walk of
//! an AND-only circuit.
//!
//! **The positions.** One degree-2 sum-check over the positions of a group's sub-slot A
//! (`sa` variables, and the half for `w = 32`) of `W(x) X(x)`, with
//! `X = sum_p gamma^(3p) X_p~(s_g, .)`, and the same product for sub-slot B zero-extended to A's
//! variables, ends at `rho`. The prover sends every part's `X~` at `(rho, s_g)` for each
//! sub-slot, the coprocessor's claims on the table (one per sub-slot and part), and the verifier
//! checks the sum-check's final claim against them from its own `W` (a zero-extended product
//! carries `z^2`, `z = prod (1 + rho_j)` over the variables B lacks). The table is folded at one
//! group point and the program walked once: the fixed cost per program is one walk and one
//! product per sub-slot.
//!
//! Soundness, round by round over `|E| = 2^320`: the drawn coordinates of `tau` (`V - min(8, V)`,
//! `V` the row variables) and the parts less one for `alpha`, `255` for `lambda`, `3 V` for the
//! row rounds (Lean `Dsig.Compiler.ArxSkipSound`, with `Dsig.Compiler.ArxSkip.pinned_independent`
//! for the pinned coordinates), then `3 parts - 1` for `gamma` and `2 (sa + half)` for the
//! positions. The whole count is a Lean theorem about the compiled receiver,
//! `Dsig.Verifier.ArxCPosSound.receive_sound_full`, and
//! `Dsig.Verifier.ArxCSlotRel.receive_sound_slots` starts it from a slot whose words do not
//! satisfy `Arx.Rel`. Hiding: one product of hidden values (`A~ B~`) per part, everything else
//! linear, the values included ([`crate::hidden`]).
//!
//! **The receiver** after the public header is one Lean definition compiled to C,
//! `Dsig.Verifier.ArxC.receive` (module `lean`); a change of the protocol is a change of that
//! definition. Its rounds are `Dsig.Piop.Twist.nodeNext` (`Dsig.Verifier.ArxCSound`).
//!
//! # Running it as a separate hash-only proof
//!
//! [`ArxCo`] is an ordinary coprocessor of a [`crate::layout::Layout`]: it runs inside a slab
//! proof beside the circuit that uses the hashes, or alone in a slab whose only segment is its own
//! (then the slab's one opening is the hash proof's commitment opening, and a main proof links to
//! it by the committed input and output words). Positions of an instance's words:
//! [`ArxCo::word_position`].

use dsig_binfield::ext::{dot, mul_add_slice, scale_slice};
use dsig_binfield::poly::{BitSums, WordBitMap, eq_table, transpose64};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::skip::{self, BITS, SkipProof, SkipRegion};

const LABEL_PROGRAM: &[u8] = b"dsig-spine/arx/program";
const LABEL_PARAMS: &[u8] = b"dsig-spine/arx/params";
const LABEL_SKIP: &[u8] = b"dsig-spine/arx/skip";
const LABEL_ROWS: &[u8] = b"dsig-spine/arx/rows";
const LABEL_FINALS: &[u8] = b"dsig-spine/arx/finals";
const LABEL_POSITIONS: &[u8] = b"dsig-spine/arx/positions";
const LABEL_VALUE: &[u8] = b"dsig-spine/arx/value";

const MAGIC: &[u8; 4] = b"ARXP";
const VERSION: u32 = 1;

/// A term's shift (Lean `Sh`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sh {
    Id,
    Rotr(u32),
    Shr(u32),
    Shl(u32),
}

/// One op (Lean `Op w`); registers are indices, constants are `w`-bit values in a `u64`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArxOp {
    Add(usize, usize),
    AddC(usize, u64),
    Lin(u64, Vec<(usize, Sh)>),
    AndX(usize, usize, usize),
    /// Low word of the product (`w = 64`); its advice word is the register.
    Mul(usize, usize),
    /// High word of the product (`w = 64`), right after the `Mul` of the same registers.
    MulHi(usize, usize),
    /// The register, committed as its advice word.
    Copy(usize),
    /// `r_i - r_j`, the sum `r_i + !r_j + 1`; its advice word is that sum's carries.
    Sub(usize, usize),
    /// `1` when `r_i < r_j` unsigned, else `0`; its advice word is the carries of `r_i + !r_j + 1`.
    Ltu(usize, usize),
    /// `r_i & c`: linear, no advice.
    AndC(usize, u64),
    /// `r_i` shifted right arithmetically by `k < w`: linear, no advice.
    Sar(usize, u32),
}

impl ArxOp {
    fn advised(&self) -> bool {
        !matches!(self, ArxOp::Lin(..) | ArxOp::AndC(..) | ArxOp::Sar(..))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArxError {
    /// The bytes are not a well-formed `ARXP` v1 program (Lean `Prog.WF` included).
    Malformed(&'static str),
    /// Instances not a multiple of the instances per operand word (two when `w = 32`), parts that
    /// are not the count's binary digits, or a segment missing or of the wrong size.
    InstanceCount,
    /// The proof's messages are not of the lengths the statement gives them.
    ProofShape,
    /// The receiver (`ArxC`) did not accept: the statement's words are not a
    /// program (`wordsOk`), or one of its checks did not hold.
    Refused,
}

/// A Lean-emitted program with its slot layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArxProgram {
    pub width: usize,
    pub inputs: usize,
    pub ops: Vec<ArxOp>,
    pub outputs: Vec<usize>,
    /// Advice index of each op (`usize::MAX` for `lin`).
    advice_of: Vec<usize>,
    advice: usize,
    /// Variables of sub-slot A, and of sub-slot B when the slot is split ([`ArxProgram::sub_slots`]).
    sub: (usize, Option<usize>),
    bytes: Vec<u8>,
}

fn mask(w: usize) -> u64 {
    if w == 64 { u64::MAX } else { (1u64 << w) - 1 }
}

impl Sh {
    /// `x` (of `w` bits) shifted right arithmetically by `k < w` (Lean `BitVec.sshiftRight`).
    #[inline]
    pub(crate) fn sar(x: u64, k: u32, w: usize) -> u64 {
        let m = mask(w);
        let fill = if (x >> (w - 1)) & 1 == 1 { m & !(m >> k) } else { 0 };
        (x >> k) | fill
    }

    #[inline]
    fn apply(self, x: u64, w: usize) -> u64 {
        let m = mask(w);
        match self {
            Sh::Id => x,
            Sh::Rotr(k) => {
                let k = k as usize % w;
                if k == 0 { x } else { ((x >> k) | (x << (w - k))) & m }
            }
            Sh::Shr(k) => if k as usize >= w { 0 } else { x >> k },
            Sh::Shl(k) => if k as usize >= w { 0 } else { (x << k) & m },
        }
    }

    /// Add the transpose of the shift applied to `wr` (weights of the shifted word) into `out`.
    #[inline]
    fn transpose_add(self, wr: &[BinExt], out: &mut [BinExt]) {
        let w = wr.len();
        match self {
            Sh::Id => out.iter_mut().zip(wr).for_each(|(o, &v)| *o ^= v),
            // y[b] = x[(b + k) % w]
            Sh::Rotr(k) => {
                let k = k as usize % w;
                for b in 0..w {
                    out[(b + k) % w] ^= wr[b];
                }
            }
            // y[b] = x[b + k] for b + k < w
            Sh::Shr(k) => {
                let k = k as usize;
                for b in 0..w.saturating_sub(k) {
                    out[b + k] ^= wr[b];
                }
            }
            // y[b] = x[b - k] for b >= k
            Sh::Shl(k) => {
                let k = k as usize;
                for b in k.min(w)..w {
                    out[b - k] ^= wr[b];
                }
            }
        }
    }
}

/// `out[b] ^= v[b + 1]`: the transpose of `c -> c << 1` on `w` bits.
#[inline]
fn add_shl1_transpose(v: &[BinExt], out: &mut [BinExt]) {
    for b in 0..v.len() - 1 {
        out[b] ^= v[b + 1];
    }
}

impl ArxProgram {
    /// Parse and validate `ARXP` v1 bytes (Lean `Dsig.Compiler.Arx.encode`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ArxError> {
        struct Cur<'b>(&'b [u8], usize);
        impl<'b> Cur<'b> {
            fn take(&mut self, n: usize) -> Result<&'b [u8], ArxError> {
                let s = self.0.get(self.1..self.1 + n).ok_or(ArxError::Malformed("truncated"))?;
                self.1 += n;
                Ok(s)
            }
            fn u32(&mut self) -> Result<usize, ArxError> {
                Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
            }
            fn u64(&mut self) -> Result<u64, ArxError> {
                Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
            }
        }
        let mut cur = Cur(bytes, 0);
        if cur.take(4)? != MAGIC {
            return Err(ArxError::Malformed("magic"));
        }
        if cur.u32()? != VERSION as usize {
            return Err(ArxError::Malformed("version"));
        }
        let width = cur.u32()?;
        if width != 32 && width != 64 {
            return Err(ArxError::Malformed("width"));
        }
        let inputs = cur.u32()?;
        let n_ops = cur.u32()?;
        let n_out = cur.u32()?;
        if inputs.checked_add(n_ops).is_none() {
            return Err(ArxError::Malformed("register count"));
        }
        let m = mask(width);
        let mut ops = Vec::with_capacity(n_ops.min(1 << 20));
        for n in 0..n_ops {
            let regs = inputs + n;
            let reg = |r: usize| if r < regs { Ok(r) } else { Err(ArxError::Malformed("register out of range")) };
            let tag = cur.take(1)?[0];
            let op = match tag {
                0 => {
                    let i = cur.u32()?;
                    let j = cur.u32()?;
                    ArxOp::Add(reg(i)?, reg(j)?)
                }
                1 => {
                    let i = cur.u32()?;
                    let c = cur.u64()?;
                    if c & !m != 0 {
                        return Err(ArxError::Malformed("constant wider than the registers"));
                    }
                    ArxOp::AddC(reg(i)?, c)
                }
                2 => {
                    let c = cur.u64()?;
                    if c & !m != 0 {
                        return Err(ArxError::Malformed("constant wider than the registers"));
                    }
                    let terms = cur.u32()?;
                    let mut ts = Vec::with_capacity(terms.min(1024));
                    for _ in 0..terms {
                        let r = cur.u32()?;
                        let sh = cur.take(2)?;
                        let k = sh[1] as u32;
                        if sh[0] != 0 && k as usize >= width {
                            return Err(ArxError::Malformed("shift amount"));
                        }
                        let s = match sh[0] {
                            0 if k == 0 => Sh::Id,
                            1 => Sh::Rotr(k),
                            2 => Sh::Shr(k),
                            3 => Sh::Shl(k),
                            _ => return Err(ArxError::Malformed("shift tag")),
                        };
                        ts.push((reg(r)?, s));
                    }
                    ArxOp::Lin(c, ts)
                }
                3 => {
                    let i = cur.u32()?;
                    let j = cur.u32()?;
                    let k = cur.u32()?;
                    ArxOp::AndX(reg(i)?, reg(j)?, reg(k)?)
                }
                4 | 5 => {
                    if width != 64 {
                        return Err(ArxError::Malformed("a product needs 64-bit registers"));
                    }
                    let i = reg(cur.u32()?)?;
                    let j = reg(cur.u32()?)?;
                    if tag == 4 { ArxOp::Mul(i, j) } else { ArxOp::MulHi(i, j) }
                }
                6 => ArxOp::Copy(reg(cur.u32()?)?),
                7 | 8 => {
                    let i = reg(cur.u32()?)?;
                    let j = reg(cur.u32()?)?;
                    if tag == 7 { ArxOp::Sub(i, j) } else { ArxOp::Ltu(i, j) }
                }
                9 => {
                    let i = reg(cur.u32()?)?;
                    let c = cur.u64()?;
                    if c & !m != 0 {
                        return Err(ArxError::Malformed("constant wider than the registers"));
                    }
                    ArxOp::AndC(i, c)
                }
                10 => {
                    let i = reg(cur.u32()?)?;
                    let k = cur.u32()?;
                    if k >= width {
                        return Err(ArxError::Malformed("shift amount"));
                    }
                    ArxOp::Sar(i, k as u32)
                }
                _ => return Err(ArxError::Malformed("op tag")),
            };
            ops.push(op);
        }
        let mut outputs = Vec::with_capacity(n_out.min(1 << 16));
        for _ in 0..n_out {
            let o = cur.u32()?;
            if o >= inputs + n_ops {
                return Err(ArxError::Malformed("output register out of range"));
            }
            outputs.push(o);
        }
        if cur.1 != bytes.len() {
            return Err(ArxError::Malformed("trailing bytes"));
        }
        // Products: every `mul i j` is followed by `mulhi i j` and every `mulhi` follows its
        // `mul`; the operands are words the multiplier can read in place.
        let committed = |r: usize| {
            r < inputs || matches!(ops[r - inputs], ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Copy(..))
        };
        for (n, op) in ops.iter().enumerate() {
            match *op {
                ArxOp::Mul(i, j) => {
                    if ops.get(n + 1) != Some(&ArxOp::MulHi(i, j)) {
                        return Err(ArxError::Malformed("mul without its mulhi"));
                    }
                    if !committed(i) || !committed(j) {
                        return Err(ArxError::Malformed("a product operand is not a committed word"));
                    }
                }
                ArxOp::MulHi(i, j) => {
                    if n == 0 || ops[n - 1] != ArxOp::Mul(i, j) {
                        return Err(ArxError::Malformed("mulhi without its mul"));
                    }
                }
                _ => {}
            }
        }
        let mut advice = 0;
        let advice_of = ops
            .iter()
            .map(|op| {
                if op.advised() {
                    advice += 1;
                    advice - 1
                } else {
                    usize::MAX
                }
            })
            .collect();
        let mut p = Self { width, inputs, ops, outputs, advice_of, advice, sub: (0, None), bytes: bytes.to_vec() };
        // `rel_sound` has nothing to say of a slot with no words, and it has no sub-slots.
        if p.slot_words() == 0 {
            return Err(ArxError::Malformed("no committed words"));
        }
        p.sub = p.split();
        Ok(p)
    }

    /// Sub-slot A of `2^sa` bits, `sa = floor(log2 bits)`, and sub-slot B of `2^sb` bits for the
    /// rest, `sb = max(6, ceil(log2 (bits - 2^sa)))`; one slot of `2^slot_vars` bits when the slot
    /// is a power of two, when `sb = sa` (splitting saves nothing) or when the program has products
    /// (a multiplier row names words of one segment).
    fn split(&self) -> (usize, Option<usize>) {
        let bits = self.slot_words() * self.width;
        let full = self.slot_vars();
        if bits.is_power_of_two() || !self.mul_pairs().is_empty() {
            return (full, None);
        }
        let sa = full - 1;
        let sb = ((bits - (1 << sa)).next_power_of_two().trailing_zeros() as usize).max(6);
        if sb >= sa { (full, None) } else { (sa, Some(sb)) }
    }

    /// The variables of an instance's sub-slots: A, and B when the slot is split. Committed word
    /// `c` (advice, then inputs, then outputs), bit `b` is bit `c w + b` of A when `c w < 2^sa`,
    /// else bit `c w - 2^sa + b` of B.
    pub fn sub_slots(&self) -> (usize, Option<usize>) {
        self.sub
    }

    /// The bytes this program was read from.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Advice words per instance.
    pub fn advice_words(&self) -> usize {
        self.advice
    }

    /// Committed words per instance: inputs, advice, outputs.
    pub fn slot_words(&self) -> usize {
        self.inputs + self.advice + self.outputs.len()
    }

    /// Variables of the slot's words laid out contiguously (`slot_words * w` bits rounded up to a
    /// power of two): the index space of the positions' weights. The committed layout is
    /// [`ArxProgram::sub_slots`].
    pub fn slot_vars(&self) -> usize {
        (self.slot_words() * self.width).next_power_of_two().trailing_zeros() as usize
    }

    /// AND relations per instance: one per advised op, one per output.
    pub fn constraints(&self) -> usize {
        self.advice + self.outputs.len()
    }

    /// The place of slot word `k` (inputs, advice, outputs) among the committed words of a slot.
    /// A split slot holds its advice words first, then the inputs and the outputs: the ports,
    /// which a circuit's wiring reads, lie together at the end, in sub-slot B once the advice
    /// fills sub-slot A, and the wiring's sum-check runs over B and not over A. An unsplit slot
    /// is in slot order.
    fn committed_index(&self, k: usize) -> usize {
        if self.sub.1.is_none() || k >= self.inputs + self.advice {
            k
        } else if k < self.inputs {
            self.advice + k
        } else {
            k - self.inputs
        }
    }

    /// Slot word of a committed register: an input, or the advice word of a `mul`, `mulhi` or
    /// `copy` op (whose register is that word).
    fn committed_word(&self, r: usize) -> usize {
        if r < self.inputs { r } else { self.inputs + self.advice_of[r - self.inputs] }
    }

    /// One multiplier row per `mul i j`, `mulhi i j` pair, as slot words `[x, y, lo, hi]`:
    /// `x * y = lo + 2^64 hi` over the integers (`MulShape::WORD`). Lean `Arx.mulPair_ok`.
    pub fn mul_pairs(&self) -> Vec<[usize; 4]> {
        let mut rows = Vec::new();
        for (n, op) in self.ops.iter().enumerate() {
            if let ArxOp::Mul(i, j) = *op {
                rows.push([
                    self.committed_word(i),
                    self.committed_word(j),
                    self.inputs + self.advice_of[n],
                    self.inputs + self.advice_of[n + 1],
                ]);
            }
        }
        rows
    }

    /// Constraint variables of a group: at least one, the lowest of which is a skip variable.
    fn k_vars(&self) -> usize {
        (self.constraints().next_power_of_two().trailing_zeros() as usize).max(1)
    }

    /// Instances per 64-bit operand word.
    fn per_word(&self) -> usize {
        64 / self.width
    }

    /// Every register, run from the inputs (Lean `evalOps`).
    pub fn eval(&self, inputs: &[u64]) -> Vec<u64> {
        assert_eq!(inputs.len(), self.inputs);
        let (w, m) = (self.width, mask(self.width));
        let mut regs = inputs.to_vec();
        regs.reserve(self.ops.len());
        for op in &self.ops {
            let v = match op {
                ArxOp::Add(i, j) => regs[*i].wrapping_add(regs[*j]) & m,
                ArxOp::AddC(i, c) => regs[*i].wrapping_add(*c) & m,
                ArxOp::Lin(c, ts) => ts.iter().fold(*c, |acc, &(r, s)| acc ^ s.apply(regs[r], w)),
                ArxOp::AndX(i, j, k) => (regs[*i] & regs[*j]) ^ regs[*k],
                ArxOp::Mul(i, j) => regs[*i].wrapping_mul(regs[*j]),
                ArxOp::MulHi(i, j) => ((regs[*i] as u128 * regs[*j] as u128) >> 64) as u64,
                ArxOp::Copy(i) => regs[*i],
                ArxOp::Sub(i, j) => regs[*i].wrapping_sub(regs[*j]) & m,
                ArxOp::Ltu(i, j) => u64::from(regs[*i] < regs[*j]),
                ArxOp::AndC(i, c) => regs[*i] & c,
                ArxOp::Sar(i, k) => Sh::sar(regs[*i], *k, w),
            };
            regs.push(v);
        }
        regs
    }

    /// The outputs of a run (Lean `Prog.eval`).
    pub fn outputs_of(&self, inputs: &[u64]) -> Vec<u64> {
        let regs = self.eval(inputs);
        self.outputs.iter().map(|&o| regs[o]).collect()
    }

    /// [`Self::outputs_of`] of `L` instances in lockstep: `inputs[i]` holds input `i` of each.
    pub fn outputs_of_lanes<const L: usize>(&self, inputs: &[[u64; L]]) -> Vec<[u64; L]> {
        assert_eq!(inputs.len(), self.inputs);
        let (w, m) = (self.width, mask(self.width));
        let mut regs = Vec::with_capacity(self.inputs + self.ops.len());
        regs.extend_from_slice(inputs);
        for op in &self.ops {
            let v = match op {
                ArxOp::Add(i, j) => core::array::from_fn(|l| regs[*i][l].wrapping_add(regs[*j][l]) & m),
                ArxOp::AddC(i, c) => core::array::from_fn(|l| regs[*i][l].wrapping_add(*c) & m),
                ArxOp::Lin(c, ts) => ts.iter().fold([*c; L], |acc, &(r, s)| {
                    let x = &regs[r];
                    core::array::from_fn(|l| acc[l] ^ s.apply(x[l], w))
                }),
                ArxOp::AndX(i, j, k) => core::array::from_fn(|l| (regs[*i][l] & regs[*j][l]) ^ regs[*k][l]),
                ArxOp::Mul(i, j) => core::array::from_fn(|l| regs[*i][l].wrapping_mul(regs[*j][l])),
                ArxOp::MulHi(i, j) => core::array::from_fn(|l| ((regs[*i][l] as u128 * regs[*j][l] as u128) >> 64) as u64),
                ArxOp::Copy(i) => regs[*i],
                ArxOp::Sub(i, j) => core::array::from_fn(|l| regs[*i][l].wrapping_sub(regs[*j][l]) & m),
                ArxOp::Ltu(i, j) => core::array::from_fn(|l| u64::from(regs[*i][l] < regs[*j][l])),
                ArxOp::AndC(i, c) => regs[*i].map(|x| x & c),
                ArxOp::Sar(i, k) => regs[*i].map(|x| Sh::sar(x, *k, w)),
            };
            regs.push(v);
        }
        self.outputs.iter().map(|&o| regs[o]).collect()
    }

    /// The honest slot words of an instance: inputs, advice (Lean `Prog.advice`), outputs.
    pub fn slot(&self, inputs: &[u64]) -> Vec<u64> {
        let regs = self.eval(inputs);
        let m = mask(self.width);
        // The carries of `x + y + one` on `w`-bit words; `one` is set for a difference or comparison,
        // with `y = !r_j`. The carry into bit b is bit b of `sum ^ x ^ y`, and the carry out of bit b
        // is the carry into b + 1, so bits `1..=w` of that are the word.
        let carries = |x: u64, y: u64, one: bool| -> u64 {
            let (x, y) = ((x & m) as u128, (y & m) as u128);
            let sum = x + y + one as u128;
            ((sum ^ x ^ y) >> 1) as u64
        };
        let mut out = inputs.to_vec();
        for (n, op) in self.ops.iter().enumerate() {
            match op {
                ArxOp::Add(i, j) => out.push(carries(regs[*i], regs[*j], false)),
                ArxOp::AddC(i, c) => out.push(carries(regs[*i], *c, false)),
                ArxOp::Sub(i, j) | ArxOp::Ltu(i, j) => out.push(carries(regs[*i], !regs[*j], true)),
                ArxOp::Lin(..) | ArxOp::AndC(..) | ArxOp::Sar(..) => {}
                ArxOp::AndX(i, j, _) => out.push(regs[*i] & regs[*j]),
                // The register itself.
                ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Copy(..) => out.push(regs[self.inputs + n]),
            }
        }
        out.extend(self.outputs.iter().map(|&o| regs[o]));
        out
    }

    /// Registers from a committed slot (Lean `linOps`): sums from the committed carries. The
    /// reference [`lanes::Rows`] is tested against.
    #[cfg(test)]
    fn lin_registers(&self, slot: &[u64]) -> Vec<u64> {
        let (w, m) = (self.width, mask(self.width));
        let adv = &slot[self.inputs..self.inputs + self.advice];
        let mut regs = slot[..self.inputs].to_vec();
        regs.reserve(self.ops.len());
        for (n, op) in self.ops.iter().enumerate() {
            let a = self.advice_of[n];
            let v = match op {
                ArxOp::Add(i, j) => regs[*i] ^ regs[*j] ^ ((adv[a] << 1) & m),
                ArxOp::AddC(i, c) => regs[*i] ^ c ^ ((adv[a] << 1) & m),
                ArxOp::Lin(c, ts) => ts.iter().fold(*c, |acc, &(r, s)| acc ^ s.apply(regs[r], w)),
                ArxOp::AndX(_, _, k) => adv[a] ^ regs[*k],
                ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Copy(..) => adv[a],
                ArxOp::Sub(i, j) => regs[*i] ^ (!regs[*j] & m) ^ ((adv[a] << 1) & m) ^ 1,
                ArxOp::Ltu(..) => ((adv[a] >> (w - 1)) & 1) ^ 1,
                ArxOp::AndC(i, c) => regs[*i] & c,
                ArxOp::Sar(i, k) => Sh::sar(regs[*i], *k, w),
            };
            regs.push(v);
        }
        regs
    }

    /// The operand words `(A, B, C)` of every constraint of one committed slot: the reference
    /// [`lanes::Rows`] is tested against.
    #[cfg(test)]
    fn operands(&self, slot: &[u64], out: &mut [[u64; 3]]) {
        let m = mask(self.width);
        let regs = self.lin_registers(slot);
        let adv = &slot[self.inputs..self.inputs + self.advice];
        for (n, op) in self.ops.iter().enumerate() {
            let a = self.advice_of[n];
            if a == usize::MAX {
                continue;
            }
            out[a] = match op {
                ArxOp::Add(i, j) => {
                    let l = (adv[a] << 1) & m;
                    [regs[*i] ^ l, regs[*j] ^ l, adv[a] ^ l]
                }
                ArxOp::AddC(i, c) => {
                    let l = (adv[a] << 1) & m;
                    [regs[*i] ^ l, c ^ l, adv[a] ^ l]
                }
                ArxOp::AndX(i, j, _) => [regs[*i], regs[*j], adv[a]],
                ArxOp::Copy(i) => [0, 0, adv[a] ^ regs[*i]],
                ArxOp::Mul(..) | ArxOp::MulHi(..) => [0, 0, 0],
                ArxOp::Sub(i, j) | ArxOp::Ltu(i, j) => {
                    let l = ((adv[a] << 1) & m) ^ 1;
                    [regs[*i] ^ l, (!regs[*j] & m) ^ l, adv[a] ^ l]
                }
                ArxOp::Lin(..) | ArxOp::AndC(..) | ArxOp::Sar(..) => unreachable!(),
            };
        }
        let outs = &slot[self.inputs + self.advice..];
        for (q, &o) in self.outputs.iter().enumerate() {
            out[self.advice + q] = [0, 0, outs[q] ^ regs[o]];
        }
    }

    /// The slot weights `W` of `sides . (A~, B~, C~)` of the instance in half `h` of a group's
    /// rows at the row's bit weights `bitw` and the weights `eq_k` of the constraint pairs:
    /// `sides[0] A~ + sides[1] B~ + sides[2] C~ = sum_pos W[pos] X(pos) + const` with
    /// `A~ = sum_k eq_k[k >> 1] sum_b bitw[64 (k & 1) + h w + b] A_k[b]` (likewise `B~`, `C~`)
    /// and `X` the instance's slot bits, `pos` the committed position `committed_index(k) w + b`
    /// of slot word `k`, bit `b`: sub-slot A's positions, then B's. The constant, which only the
    /// receiver needs, is `ArxC.cstSum`.
    ///
    /// One pass over the ops from the last to the first. An op's register has its whole weight when the
    /// pass reaches it, for only later ops and the outputs read it, and is let go of there: what is held
    /// is the registers that are live, and not all of them ([`LiveWeights`]). The field products are the
    /// constraints' alone, [`SEEDS`] ops of them at a time and in parallel; the rest is XORs.
    fn slot_weights(&self, bitw: &[BinExt; BITS], h: usize, eq_k: &[BinExt], sides: [BinExt; 3]) -> Vec<BinExt> {
        const SEEDS: usize = 512;
        let w = self.width;
        // The bit weights times each side. A constraint `k` weighs its three words by `eq_k` times these.
        let scaled: [Vec<BinExt>; 3] = sides.map(|x| bitw.iter().map(|&b| x * b).collect());
        let seeds = |k: usize, out: &mut [BinExt]| {
            let at = 64 * (k & 1) + h * w;
            for (side, out) in scaled.iter().zip(out.chunks_exact_mut(w)) {
                scale_slice(eq_k[k >> 1], &side[at..at + w], out);
            }
        };
        let mut wr = LiveWeights::new(self.inputs + self.ops.len(), w);
        let mut ws = vec![BinExt::ZERO; (1 << self.sub.0) + self.sub.1.map_or(0, |sb| 1 << sb)];
        let at = |k: usize| self.committed_index(k) * w;
        let adv_at = |a: usize| at(self.inputs + a);
        let add = |out: &mut [BinExt], v: &[BinExt]| out.iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
        let mut words = vec![BinExt::ZERO; 3 * w * SEEDS];
        for (q, &o) in self.outputs.iter().enumerate() {
            let k = self.advice + q;
            seeds(k, &mut words[..3 * w]);
            let c = &words[2 * w..3 * w];
            let p = at(self.inputs + k);
            add(&mut ws[p..p + w], c);
            add(wr.of(o), c);
        }
        for first in (0..self.ops.len()).step_by(SEEDS).rev() {
            let n = SEEDS.min(self.ops.len() - first);
            par::for_each_aligned_chunk_mut(&mut words[..3 * w * n], 3 * w, 32, |off, part| {
                for (i, out) in part.chunks_exact_mut(3 * w).enumerate() {
                    let op = first + off / (3 * w) + i;
                    if self.advice_of[op] != usize::MAX && !matches!(self.ops[op], ArxOp::Mul(..) | ArxOp::MulHi(..)) {
                        seeds(self.advice_of[op], out);
                    }
                }
            });
            for (op, seed) in (first..first + n).zip(words.chunks_exact(3 * w)).rev() {
                let (sa, rest) = seed.split_at(w);
                let (sb, sc) = rest.split_at(w);
                let a = self.advice_of[op];
                // The constraint's own words.
                match &self.ops[op] {
                    // A difference or comparison is `x + !y + 1`: up to constants, which only the
                    // receiver needs, its sides are an addition's.
                    ArxOp::Add(i, _) | ArxOp::AddC(i, _) | ArxOp::Sub(i, _) | ArxOp::Ltu(i, _) => {
                        add(wr.of(*i), sa);
                        if let ArxOp::Add(_, j) | ArxOp::Sub(_, j) | ArxOp::Ltu(_, j) = &self.ops[op] {
                            add(wr.of(*j), sb);
                        }
                        // C = c ^ L, and L = c << 1 enters all three sides: `ws[pa + b] += e[b + 1]`.
                        let pa = adv_at(a);
                        let out = &mut ws[pa..pa + w];
                        add(out, sc);
                        for b in 0..w - 1 {
                            out[b] ^= sa[b + 1] ^ sb[b + 1] ^ sc[b + 1];
                        }
                    }
                    ArxOp::AndX(i, j, _) => {
                        add(wr.of(*i), sa);
                        add(wr.of(*j), sb);
                        let pa = adv_at(a);
                        add(&mut ws[pa..pa + w], sc);
                    }
                    ArxOp::Copy(i) => {
                        let pa = adv_at(a);
                        add(&mut ws[pa..pa + w], sc);
                        add(wr.of(*i), sc);
                    }
                    ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Lin(..) | ArxOp::AndC(..) | ArxOp::Sar(..) => {}
                }
                // The register's weight, onto what the op reads.
                let Some(v) = wr.take(self.inputs + op) else { continue };
                let v = &v[..w];
                match &self.ops[op] {
                    ArxOp::Add(i, j) | ArxOp::Sub(i, j) => {
                        add(wr.of(*i), v);
                        add(wr.of(*j), v);
                        let pa = adv_at(a);
                        add_shl1_transpose(v, &mut ws[pa..pa + w]);
                    }
                    ArxOp::AddC(i, _) => {
                        add(wr.of(*i), v);
                        let pa = adv_at(a);
                        add_shl1_transpose(v, &mut ws[pa..pa + w]);
                    }
                    ArxOp::Lin(_, ts) => {
                        for &(src, s) in ts {
                            s.transpose_add(v, wr.of(src));
                        }
                    }
                    ArxOp::AndX(_, _, k) => {
                        let pa = adv_at(a);
                        add(&mut ws[pa..pa + w], v);
                        add(wr.of(*k), v);
                    }
                    ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Copy(..) => {
                        let pa = adv_at(a);
                        add(&mut ws[pa..pa + w], v);
                    }
                    // Bit 0 is the top carry; the other bits are constants.
                    ArxOp::Ltu(..) => ws[adv_at(a) + w - 1] ^= v[0],
                    ArxOp::AndC(i, c) => {
                        for (b, (x, &y)) in wr.of(*i).iter_mut().zip(v).enumerate() {
                            if (c >> b) & 1 == 1 {
                                *x ^= y;
                            }
                        }
                    }
                    ArxOp::Sar(i, k) => {
                        let out = wr.of(*i);
                        for (b, &y) in v.iter().enumerate() {
                            out[(b + *k as usize).min(w - 1)] ^= y;
                        }
                    }
                }
            }
        }
        for k in 0..self.inputs {
            if let Some(v) = wr.take(k) {
                let p = at(k);
                add(&mut ws[p..p + w], &v[..w]);
            }
        }
        ws
    }

    /// Variable of the half of a group's row an instance occupies: one for `w = 32` (two
    /// instances to a row), none for `w = 64`.
    fn half_vars(&self) -> usize {
        self.per_word().trailing_zeros() as usize
    }

    /// [`ArxProgram::slot_weights`] for a group's rows of 128 bits with the bit weights `bitw`: the
    /// weights of the positions of the group's sub-slots A (`2^(sa + half)` entries, position
    /// `(h << sa) | bit` for the instance in half `h`) and B (`2^(sb + half)`, empty when the slot
    /// is not split). One entry per `(eq_k, sides)` of `each`; the walks of every entry and half
    /// run as tasks of their own.
    fn group_weights(&self, bitw: &[BinExt; BITS], each: &[(&[BinExt], [BinExt; 3])]) -> Vec<(Vec<BinExt>, Vec<BinExt>)> {
        let hv = self.half_vars();
        let per = self.per_word();
        let (sa, sb) = self.sub;
        let walks = par::map_range(each.len() * per, 1, |t| {
            let (eq_k, sides) = each[t / per];
            self.slot_weights(bitw, t % per, eq_k, sides)
        });
        // One instance to a row: its weights are the group's.
        if per == 1 {
            let split = |mut ws: Vec<BinExt>| {
                let b = ws.split_off(1 << sa);
                (ws, b)
            };
            return walks.into_iter().map(split).collect();
        }
        walks
            .chunks(per)
            .map(|halves| {
                let mut out_a = vec![BinExt::ZERO; 1 << (sa + hv)];
                let mut out_b = sb.map_or_else(Vec::new, |sb| vec![BinExt::ZERO; 1 << (sb + hv)]);
                for (h, ws) in halves.iter().enumerate() {
                    out_a[h << sa..(h + 1) << sa].copy_from_slice(&ws[..1 << sa]);
                    if let Some(sb) = sb {
                        out_b[h << sb..(h + 1) << sb].copy_from_slice(&ws[1 << sa..(1 << sa) + (1 << sb)]);
                    }
                }
                (out_a, out_b)
            })
            .collect()
    }
}

/// The weights of the registers that are live, `width` elements each, for [`ArxProgram::slot_weights`].
struct LiveWeights {
    width: usize,
    /// By register: one more than its place among `held`, zero for none.
    place: Vec<u32>,
    held: Vec<BinExt>,
    /// Places that nobody has, all zeros.
    free: Vec<u32>,
}

impl LiveWeights {
    fn new(registers: usize, width: usize) -> Self {
        Self { width, place: vec![0; registers], held: Vec::new(), free: Vec::new() }
    }

    /// The weight of register `r`, zeros when it had none.
    fn of(&mut self, r: usize) -> &mut [BinExt] {
        if self.place[r] == 0 {
            self.place[r] = 1 + self.free.pop().unwrap_or_else(|| {
                self.held.resize(self.held.len() + self.width, BinExt::ZERO);
                (self.held.len() / self.width - 1) as u32
            });
        }
        let at = (self.place[r] as usize - 1) * self.width;
        &mut self.held[at..at + self.width]
    }

    /// The weight of register `r`, which nothing adds to any more; `None` when it is zero.
    fn take(&mut self, r: usize) -> Option<[BinExt; 64]> {
        let place = core::mem::take(&mut self.place[r]).checked_sub(1)?;
        let held = &mut self.held[place as usize * self.width..][..self.width];
        let mut v = [BinExt::ZERO; 64];
        v[..self.width].copy_from_slice(held);
        held.fill(BinExt::ZERO);
        self.free.push(place);
        v.iter().any(|&x| x != BinExt::ZERO).then_some(v)
    }
}

/// One part of an [`ArxCo`]: a power of two of instances, sub-slot A of each in segment `seg`
/// and sub-slot B (when the program's slot is split) in `seg_b`. `first` is the part's first
/// instance among the coprocessor's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArxPart {
    pub seg: SegId,
    pub seg_b: Option<SegId>,
    pub first: usize,
    pub instances: usize,
}

/// `instances` runs of one program in parts of distinct powers of two, largest first: the binary
/// digits of `instances`, a multiple of the instances per 64-bit operand word (two when `w = 32`).
/// [`ArxCo::capacity`] rounds a count up to one with at most four parts.
#[derive(Clone, Debug)]
pub struct ArxCo<'a> {
    pub program: &'a ArxProgram,
    pub parts: Vec<ArxPart>,
    pub instances: usize,
}

/// The messages of one run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArxProof {
    /// The zerocheck: the skip message and the row rounds.
    pub skip: SkipProof,
    /// `(A~, B~, C~)` of each part at the bit weights of the skip challenge and its prefix of the
    /// row point.
    pub finals: Vec<[BinExt; 3]>,
    pub positions: Vec<Vec<BinExt>>,
    /// Per part `X_A~(rho, s_g)`, then `X_B~(rho, s_g)` when the slot is split.
    pub values: Vec<BinExt>,
}

impl ArxProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.skip.skip.len());
        w.exts(&self.skip.skip);
        w.rounds(&self.skip.rows);
        w.count(self.finals.len());
        for f in &self.finals {
            w.exts(f);
        }
        w.rounds(&self.positions);
        w.count(self.values.len());
        w.exts(&self.values);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        if r.count()? != BITS {
            return None;
        }
        let skip = r.exts(BITS)?;
        let rows = r.rounds()?;
        let parts = r.count()?;
        if !(1..=usize::BITS as usize).contains(&parts) {
            return None;
        }
        let finals = (0..parts).map(|_| r.exts(3).map(|f| [f[0], f[1], f[2]])).collect::<Option<Vec<_>>>()?;
        let positions = r.rounds()?;
        let n = r.count()?;
        if n != parts && n != 2 * parts {
            return None;
        }
        let values = r.exts(n)?;
        r.finish()?;
        Some(Self { skip: SkipProof { skip, rows }, finals, positions, values })
    }

    /// Field elements carried.
    pub(crate) fn field_count(&self) -> Option<usize> {
        if !self.skip.rows.iter().all(|m| m.len() == 3) || !self.positions.iter().all(|m| m.len() == 2) {
            return None;
        }
        Some(self.skip.skip.len() + 3 * self.skip.rows.len() + 3 * self.finals.len() + 2 * self.positions.len() + self.values.len())
    }
}

impl<'a> ArxCo<'a> {
    /// The instances of an [`ArxCo`] that holds `count` runs: `count` rounded up to a multiple of
    /// an eighth of its leading power of two (and of the instances per operand word), so at most
    /// four parts and at most an eighth more than `count`. 6,076 runs are `4,096 + 2,048`.
    pub fn capacity(program: &ArxProgram, count: usize) -> usize {
        let min = program.per_word();
        let n = count.max(1).next_multiple_of(min);
        let top = n.ilog2() as usize;
        n.next_multiple_of((1usize << top.saturating_sub(3)).max(min))
    }

    /// The part sizes of `instances`: its binary digits, largest first.
    fn part_sizes(instances: usize) -> impl Iterator<Item = usize> {
        (0..usize::BITS as usize).rev().map(|j| 1usize << j).filter(move |p| instances & p != 0)
    }

    /// `segs` are the sub-slot segments of each part, largest part first; a part's sub-slot B is
    /// given exactly when the program's slot is split ([`ArxProgram::sub_slots`]).
    pub fn new(program: &'a ArxProgram, segs: &[(SegId, Option<SegId>)], instances: usize) -> Result<Self, ArxError> {
        let mut first = 0;
        let parts = Self::part_sizes(instances)
            .zip(segs)
            .map(|(n, &(seg, seg_b))| {
                first += n;
                ArxPart { seg, seg_b, first: first - n, instances: n }
            })
            .collect();
        let co = Self { program, parts, instances };
        if segs.len() != instances.count_ones() as usize {
            return Err(ArxError::InstanceCount);
        }
        co.shape()?;
        Ok(co)
    }

    /// The segment names of part `p` under `name`: `name` and `{name}_b` for the largest part,
    /// `{name}_p{p}` and `{name}_p{p}_b` for the others.
    fn part_names(name: &str, p: usize) -> (String, String) {
        let a = if p == 0 { name.to_string() } else { format!("{name}_p{p}") };
        let b = format!("{a}_b");
        (a, b)
    }

    /// The segments of `instances` runs named under `name`, as `(name, vars)` for
    /// [`Layout::new`]: per part (largest first; [`ArxCo::part_names`]) sub-slot A and, when the
    /// slot is split, sub-slot B.
    pub fn segments(program: &ArxProgram, name: &str, instances: usize) -> Vec<(String, usize)> {
        let (sa, sb) = program.sub_slots();
        let mut out = Vec::new();
        for (p, n) in Self::part_sizes(instances).enumerate() {
            let log_n = n.trailing_zeros() as usize;
            let (a, b) = Self::part_names(name, p);
            out.push((a, sa + log_n));
            if let Some(sb) = sb {
                out.push((b, sb + log_n));
            }
        }
        out
    }

    /// The coprocessor on the segments [`ArxCo::segments`] named under `name` in `layout`.
    pub fn in_layout(program: &'a ArxProgram, layout: &Layout, name: &str, instances: usize) -> Result<Self, ArxError> {
        let mut segs = Vec::new();
        for p in 0..instances.count_ones() as usize {
            let (a, b) = Self::part_names(name, p);
            let seg = layout.id(&a).ok_or(ArxError::InstanceCount)?;
            let seg_b = match program.sub_slots().1 {
                Some(_) => Some(layout.id(&b).ok_or(ArxError::InstanceCount)?),
                None => None,
            };
            segs.push((seg, seg_b));
        }
        Self::new(program, &segs, instances)
    }

    fn shape(&self) -> Result<(), ArxError> {
        let min = self.program.per_word();
        let split = self.program.sub.1.is_some();
        let ok = self.instances >= min
            && self.instances.is_multiple_of(min)
            && Self::part_sizes(self.instances).eq(self.parts.iter().map(|p| p.instances))
            && self.parts.iter().all(|p| p.seg_b.is_some() == split);
        if ok { Ok(()) } else { Err(ArxError::InstanceCount) }
    }

    fn check_layout(&self, layout: &Layout) -> Result<(), ArxError> {
        self.shape()?;
        let (sa, sb) = self.program.sub;
        let ok = self.parts.iter().all(|p| {
            let log_n = p.instances.trailing_zeros() as usize;
            let fits = |seg: SegId, vars: usize| layout.segments().get(seg.0).is_some_and(|s| s.vars == vars + log_n);
            fits(p.seg, sa) && p.seg_b.zip(sb).is_none_or(|(seg, sb)| fits(seg, sb))
        });
        if ok { Ok(()) } else { Err(ArxError::InstanceCount) }
    }

    /// Instance variables of the largest part.
    fn log_instances(&self) -> usize {
        self.parts[0].instances.trailing_zeros() as usize
    }

    /// Row variables of the zerocheck: constraint pairs, then the largest part's groups.
    fn row_vars(&self) -> usize {
        self.program.k_vars() - 1 + self.log_instances() - self.program.half_vars()
    }

    /// The part holding instance `i`.
    fn part_of(&self, i: usize) -> &ArxPart {
        self.parts.iter().find(|p| i < p.first + p.instances).expect("an instance of the coprocessor")
    }

    /// Where bit `b` of slot word `word` lives in `part`: the segment, its sub-slot's variables
    /// and the bit within the sub-slot.
    fn locate(&self, part: &ArxPart, word: usize, b: usize) -> (SegId, usize, usize) {
        let bit = self.program.committed_index(word) * self.program.width + b;
        let (sa, sb) = self.program.sub;
        match (part.seg_b, sb) {
            (Some(seg_b), Some(sb)) if bit >= 1 << sa => (seg_b, sb, bit - (1 << sa)),
            _ => (part.seg, sa, bit),
        }
    }

    /// Table position of bit `b` of slot word `word` (inputs, then advice, then outputs) of
    /// instance `i`.
    pub fn word_position(&self, layout: &Layout, i: usize, word: usize, b: usize) -> usize {
        let part = self.part_of(i);
        let (seg, sv, bit) = self.locate(part, word, b);
        layout.position(seg, ((i - part.first) << sv) | bit)
    }

    /// [`ArxCo::word_point_in`] for a one-part coprocessor (a power of two of instances).
    pub fn word_point(&self, layout: &Layout, word: usize, bit_point: &[BinExt], instance_point: &[BinExt]) -> Vec<BinExt> {
        assert!(self.parts.len() == 1, "one part");
        self.word_point_in(layout, &self.parts[0], word, bit_point, instance_point)
    }

    /// The table point at which the table's extension is slot word `word` of the instances of
    /// `part` (one of [`ArxCo::parts`]), its bit at `bit_point` (`log2 w` coordinates) and its
    /// instance within the part at `instance_point` (one coordinate per instance variable of the
    /// part): for a Boolean point, bit `b` of word `word` of instance `part.first + i`, the bit at
    /// [`ArxCo::word_position`].
    pub fn word_point_in(
        &self,
        layout: &Layout,
        part: &ArxPart,
        word: usize,
        bit_point: &[BinExt],
        instance_point: &[BinExt],
    ) -> Vec<BinExt> {
        let lw = self.program.width.trailing_zeros() as usize;
        let log_n = part.instances.trailing_zeros() as usize;
        assert!(bit_point.len() == lw && instance_point.len() == log_n, "one coordinate per variable");
        let (seg, sv, bit) = self.locate(part, word, 0);
        let mut z = bit_point.to_vec();
        z.extend((lw..sv).map(|j| BinExt::from_bit((bit >> j) & 1 == 1)));
        z.extend_from_slice(instance_point);
        layout.lift(seg, &z)
    }

    /// Slot word index of output `q`.
    pub fn output_word(&self, q: usize) -> usize {
        self.program.inputs + self.program.advice + q
    }

    /// The multiplier rows of every instance of a one-part coprocessor, as 64-bit word indices of
    /// its segment (instance `x`'s slot words start at word `x * 2^(slot_vars - 6)`), for
    /// `IntMulCo::new(layout, seg, mask, MulShape::WORD, rows)`. Empty for a program without
    /// products; products exist only for `w = 64`, whose slot words are whole segment words, and a
    /// program with products keeps its slot in one segment ([`ArxProgram::sub_slots`]).
    pub fn mul_rows(&self) -> Vec<u32> {
        let pairs = self.program.mul_pairs();
        if pairs.is_empty() {
            return Vec::new();
        }
        assert!(self.parts.len() == 1 && self.parts[0].seg_b.is_none(), "one part in one segment");
        let stride = 1usize << (self.program.sub.0 - 6);
        let mut rows = Vec::with_capacity(self.instances * pairs.len() * 4);
        for x in 0..self.instances {
            for row in &pairs {
                rows.extend(row.iter().map(|&k| (x * stride + k) as u32));
            }
        }
        rows
    }

    /// The multiplier's strided form of the product rows, one per part: the part's segment, the
    /// template (every product pair's `[x, y, lo, hi]` slot words, in op order), the stride in
    /// segment words and the count, for `IntMulCo::strided(layout, seg, mask,
    /// MulShape::WORD.into(), template, 0, stride, count)` on a mask segment of its own; the
    /// verifier then evaluates the gather in closed form. Empty without products.
    pub fn mul_templates(&self) -> Vec<(SegId, Vec<u32>, u64, usize)> {
        let pairs = self.program.mul_pairs();
        if pairs.is_empty() {
            return Vec::new();
        }
        let template: Vec<u32> = pairs.iter().flat_map(|row| row.iter().map(|&k| k as u32)).collect();
        let stride = 1u64 << (self.program.sub.0 - 6);
        self.parts.iter().map(|p| (p.seg, template.clone(), stride, p.instances)).collect()
    }

    /// The committed words of instance `i` of a part from the bits of its sub-slot segments `a`
    /// and `b`.
    #[cfg(test)]
    fn read_slot(&self, a: &[u64], b: &[u64], i: usize) -> Vec<u64> {
        let w = self.program.width;
        let (sa, sb) = self.program.sub;
        (0..self.program.slot_words())
            .map(|k| {
                let bit = self.program.committed_index(k) * w;
                let (seg, at) = match sb {
                    Some(sb) if bit >= 1 << sa => (b, (i << sb) + bit - (1 << sa)),
                    _ => (a, (i << sa) + bit),
                };
                (seg[at / 64] >> (at % 64)) & mask(w)
            })
            .collect()
    }

    /// Write the honest slots of `inputs` (one input list per instance) into the table `words`:
    /// the program run eight groups at a time on row words ([`lanes::Rows::run`]), straight into
    /// each part's sub-slot segments.
    pub fn fill(&self, layout: &Layout, inputs: &[Vec<u64>], words: &mut [u64]) {
        assert_eq!(inputs.len(), self.instances);
        let p = self.program;
        let (sa, sb) = p.sub;
        if sa < 6 || sb.is_some_and(|sb| sb < 6) {
            // Sub-slots smaller than a word share words: one instance at a time.
            let slots: Vec<Vec<u64>> = inputs.iter().map(|x| p.slot(x)).collect();
            return self.write_slots(layout, words, &slots);
        }
        let rows = lanes::Rows::new(p);
        for part in &self.parts {
            let at = |seg: SegId, sv: usize| {
                let first = layout.position(seg, 0) / 64;
                assert!(first + ((part.instances << sv) >> 6) <= words.len(), "the segment inside the table");
                first
            };
            let a_first = at(part.seg, sa);
            let b_first = part.seg_b.zip(sb).map_or(0, |(seg, sb)| at(seg, sb));
            let base = SendPtr(words.as_mut_ptr());
            let ins = &inputs[part.first..part.first + part.instances];
            let groups = part.instances / p.per_word();
            par::fold_range(
                groups.div_ceil(lanes::LANES),
                4,
                || rows.scratch(),
                |mut s, c| {
                    let g0 = c * lanes::LANES;
                    // SAFETY: the part's segments lie inside `words` (asserted above), and chunk `c`
                    // alone writes the sub-slots of its groups' instances, whole words each.
                    unsafe { rows.run(ins, g0, (groups - g0).min(lanes::LANES), &mut s, base.get().add(a_first), base.get().add(b_first)) };
                    s
                },
                |x, _| x,
            );
        }
    }

    /// The device run of [`ArxCo::fill`] (`dsig_vulkan`'s `arx_run.comp`): the program's run words
    /// and each part's groups, sub-slot segments in `layout` and first instance; `None` when the
    /// program does not fit the kernel (its live registers, its width, sub-slots under a word).
    #[cfg(feature = "vulkan")]
    pub(crate) fn device_run(&self, layout: &Layout) -> Option<(Vec<u32>, Vec<crate::gpu::ArxRunPart>)> {
        let program = lanes::Rows::new(self.program).device_run_program(crate::gpu::dsig_vulkan::skip::ARX_OPERAND_SLOTS)?;
        let per = self.program.per_word();
        let parts = self
            .parts
            .iter()
            .map(|p| crate::gpu::ArxRunPart {
                groups: p.instances / per,
                seg_a_at: layout.position(p.seg, 0) / 64,
                seg_b_at: p.seg_b.map_or(0, |s| layout.position(s, 0) / 64),
                first: p.first,
            })
            .collect();
        Some((program, parts))
    }

    /// The table words each part's sub-slot segments hold: `(first word, words)` per segment.
    #[cfg(feature = "vulkan")]
    pub(crate) fn segment_words(&self, layout: &Layout) -> Vec<(usize, usize)> {
        self.parts
            .iter()
            .flat_map(|p| [Some(p.seg), p.seg_b])
            .flatten()
            .map(|seg| {
                let r = layout.word_range(seg);
                (r.start, r.len())
            })
            .collect()
    }

    /// The words of this coprocessor's segments its prover reads on the host inside a GPU scope,
    /// `(first word, words)`: a part's segments when its operand rows stay there
    /// ([`Self::skip_region`]), a sub-slot segment whose fold stays there
    /// ([`Self::fold_instances`]), and a segment `read_elsewhere` names (another reader on the
    /// host). The device reads the rest from the resident table.
    #[cfg(feature = "vulkan")]
    pub(crate) fn host_segment_words(&self, layout: &Layout, read_elsewhere: impl Fn(SegId) -> bool) -> Vec<(usize, usize)> {
        let p = self.program;
        let kp = 1usize << p.k_vars();
        let (hv, (sa, sb)) = (p.half_vars(), p.sub);
        let device_program = lanes::Rows::new(p).device_program(kp, crate::gpu::dsig_vulkan::skip::ARX_OPERAND_SLOTS).is_some();
        let folded_there = |part: &ArxPart, sv: usize| sv >= 6 && crate::gpu::fold_slots_on_device(1usize << (self.group_vars(part) + sv));
        let words = |seg: SegId| {
            let r = layout.word_range(seg);
            (r.start, r.len())
        };
        let mut out = Vec::new();
        for part in &self.parts {
            let rows_there = device_program && crate::gpu::skip_rows_on_device(kp * (part.instances / p.per_word()));
            if !rows_there || !folded_there(part, sa + hv) || read_elsewhere(part.seg) {
                out.push(words(part.seg));
            }
            if let Some(seg_b) = part.seg_b
                && (!rows_there || sb.is_some_and(|sb| !folded_there(part, sb + hv)) || read_elsewhere(seg_b))
            {
                out.push(words(seg_b));
            }
        }
        out
    }

    /// Write arbitrary slot words (inputs, advice, outputs per instance) into the table `words`.
    pub fn write_slots(&self, layout: &Layout, words: &mut [u64], slots: &[Vec<u64>]) {
        let w = self.program.width;
        let m = mask(w);
        for (i, slot) in slots.iter().enumerate() {
            assert_eq!(slot.len(), self.program.slot_words());
            for (k, &v) in slot.iter().enumerate() {
                let bit = self.word_position(layout, i, k, 0);
                words[bit / 64] = (words[bit / 64] & !(m << (bit % 64))) | ((v & m) << (bit % 64));
            }
        }
    }

    /// The zerocheck's row point `tau` (its pinned prefix, then the drawn coordinates) and the
    /// scalar `alpha` whose powers weigh the parts.
    fn bind(&self, layout: &Layout, h: &mut PublicHeader<'_>) -> Result<(Vec<BinExt>, BinExt), ArxError> {
        self.absorb_header(layout, h)?;
        let vars = self.row_vars();
        let mut drawn = h.draw_challenges(vars - vars.min(skip::PINNED) + 1);
        let alpha = drawn.pop().expect("one challenge at least");
        Ok((skip::domain().tau(vars, &drawn), alpha))
    }

    /// The public header: the layout checked, the program and the parts' segments absorbed.
    pub(crate) fn absorb_header(&self, layout: &Layout, h: &mut PublicHeader<'_>) -> Result<(), ArxError> {
        self.check_layout(layout)?;
        h.absorb_header(LABEL_PROGRAM, self.program.bytes());
        h.absorb_small(LABEL_PARAMS, &[self.program.width as u8, self.parts.len() as u8]);
        h.absorb_word(LABEL_PARAMS, self.instances as u64);
        for p in &self.parts {
            h.absorb_word(LABEL_PARAMS, p.seg.0 as u64);
            if let Some(seg_b) = p.seg_b {
                h.absorb_word(LABEL_PARAMS, seg_b.0 as u64);
            }
        }
        Ok(())
    }

    /// Group variables of a part: its instances over the instances of a row.
    fn group_vars(&self, part: &ArxPart) -> usize {
        part.instances.trailing_zeros() as usize - self.program.half_vars()
    }

    /// A part's region of the skip zerocheck: inside a GPU scope, from
    /// [`crate::gpu::SKIP_GPU_MIN_ROWS`] rows, its operand words evaluated on the device from the
    /// sub-slot segments (`dsig_vulkan`'s `arx_operands.comp` runs [`lanes::Rows::eval`]), else
    /// [`ArxCo::operand_tables`].
    fn skip_region(&self, instances: usize, seg_a: &[u64], seg_b: &[u64]) -> SkipRegion {
        #[cfg(feature = "vulkan")]
        {
            let p = self.program;
            let kp = 1usize << p.k_vars();
            let program = || lanes::Rows::new(p).device_program(kp, crate::gpu::dsig_vulkan::skip::ARX_OPERAND_SLOTS);
            if let Some(gpu) = crate::gpu::maybe_start_skip_program(program, seg_a, seg_b, instances / p.per_word(), kp) {
                return SkipRegion::on_gpu(gpu);
            }
        }
        let [a, b] = self.operand_tables(instances, seg_a, seg_b);
        SkipRegion::new(a, b)
    }

    /// The operand words `A`, `B` of a part of `instances` runs, words `k + K g`, from its
    /// sub-slot segments ([`lanes::Rows`], eight groups at a time). The zerocheck's prover forms
    /// the `C` side as `A & B`, which it is on every honest slot.
    fn operand_tables(&self, instances: usize, seg_a: &[u64], seg_b: &[u64]) -> [dsig_field::arena::Buf<u64>; 2] {
        let p = self.program;
        let kp = 1usize << p.k_vars();
        let groups = instances / p.per_word();
        let rows = lanes::Rows::new(p);
        // Arena tables, each range zeroed and written by the worker that evaluates it.
        let mut b = dsig_field::arena::fill_aligned(kp * groups, 0u64, kp * lanes::LANES, 4, |_, _| {});
        let b_at = SendPtr(b.as_mut_ptr());
        let a = dsig_field::arena::fill_aligned(kp * groups, 0u64, kp * lanes::LANES, 4, |off, chunk_a| {
            // SAFETY: the chunks of `a` are disjoint, and so are the same ranges of `b`, which has
            // the length of `a` and outlives this call.
            let chunk_b = unsafe { core::slice::from_raw_parts_mut(b_at.get().add(off), chunk_a.len()) };
            let mut scratch = rows.scratch();
            let g_first = off / kp;
            let step = kp * lanes::LANES;
            for (n, (ca, cb)) in chunk_a.chunks_mut(step).zip(chunk_b.chunks_mut(step)).enumerate() {
                let g0 = g_first + n * lanes::LANES;
                rows.eval(seg_a, seg_b, g0, ca.len() / kp, kp, &mut scratch, [ca, cb]);
            }
        });
        [a, b]
    }

    /// `X~(r_i, pos)` for every position of a block of `2^sv` bits: a part's segment folded over
    /// its blocks at `r_i` (a block is an instance's sub-slot, or a group's: then `sv` counts the
    /// half as well and `r_i` is the group point).
    fn fold_instances(&self, seg: &[u64], sv: usize, r_i: &[BinExt]) -> Vec<BinExt> {
        let slot_bits = 1usize << sv;
        let eq_i = eq_table(r_i);
        let n = eq_i.len();
        if sv < 6 {
            // A sub-slot smaller than a word: never for the hash programs; plain loop.
            let mut out = vec![BinExt::ZERO; slot_bits];
            for (i, &e) in eq_i.iter().enumerate() {
                for (pos, o) in out.iter_mut().enumerate() {
                    let bit = (i << sv) | pos;
                    if seg[bit / 64] >> (bit % 64) & 1 == 1 {
                        *o ^= e;
                    }
                }
            }
            return out;
        }
        let slot_words = slot_bits / 64;
        #[cfg(feature = "vulkan")]
        if let Some(out) = crate::gpu::maybe_fold_slots(seg, slot_words, &eq_i) {
            return out;
        }
        // Block by block of 64 slots, which lie together and stay in cache while every position
        // word of the block is transposed and weighed; each worker sums its blocks into a table
        // of its own. (Position-major order reads the segment with a stride of a slot at every
        // step and runs out of the translation buffer.)
        par::fold_range(
            n.div_ceil(64),
            1,
            || BitSums::new(slot_bits),
            |mut out, blk| {
                let live = (n - 64 * blk).min(64);
                let mut wts = [BinExt::ZERO; 64];
                wts[..live].copy_from_slice(&eq_i[64 * blk..64 * blk + live]);
                let map = WordBitMap::new(&wts);
                let base = 64 * blk * slot_words;
                for q in 0..slot_words {
                    let mut m = [0u64; 64];
                    for (t, x) in m.iter_mut().enumerate().take(live) {
                        *x = seg[base + t * slot_words + q];
                    }
                    if m.iter().all(|&x| x == 0) {
                        continue;
                    }
                    // After the transpose word `b` holds bit `b` of the 64 slots.
                    transpose64(&mut m);
                    out.add_at(64 * q, &map, &m);
                }
                out
            },
            |mut x, y| {
                x.absorb(&y);
                x
            },
        )
        .take()
        .to_vec()
    }

    /// Each part's sub-slots folded over its groups at its prefix of the group point `point`:
    /// per part the positions of a group's sub-slot A, and of its sub-slot B (empty when the slot
    /// is not split).
    fn fold_groups(&self, segs_a: &[&[u64]], segs_b: &[&[u64]], point: &[BinExt]) -> (Vec<Vec<BinExt>>, Vec<Vec<BinExt>>) {
        let hv = self.program.half_vars();
        let (sa, sb) = self.program.sub;
        let fold = |segs: &[&[u64]], sv: usize| -> Vec<Vec<BinExt>> {
            self.parts.iter().zip(segs).map(|(p, s)| self.fold_instances(s, sv + hv, &point[..self.group_vars(p)])).collect()
        };
        let a = fold(segs_a, sa);
        let b = sb.map_or_else(|| vec![Vec::new(); self.parts.len()], |sb| fold(segs_b, sb));
        (a, b)
    }

    /// The claims of the positions step, per part: sub-slot A at `(rho, s_g)` and, when split,
    /// sub-slot B at `(rho[..sb + half], s_g)`, with `s_g` the part's prefix of the row point's
    /// group coordinates. `values` holds them in that order.
    fn claims<V: Clone>(&self, layout: &Layout, rho: &[BinExt], s_g: &[BinExt], values: &[V]) -> Vec<(Vec<BinExt>, V)> {
        let hv = self.program.half_vars();
        let per = self.values_per_part();
        let mut out = Vec::with_capacity(per * self.parts.len());
        for (part, vals) in self.parts.iter().zip(values.chunks(per)) {
            let gl = self.group_vars(part);
            let at = |slot: &[BinExt]| -> Vec<BinExt> { slot.iter().chain(&s_g[..gl]).copied().collect() };
            out.push((layout.lift(part.seg, &at(rho)), vals[0].clone()));
            if let (Some(seg_b), Some(sb)) = (part.seg_b, self.program.sub.1) {
                out.push((layout.lift(seg_b, &at(&rho[..sb + hv])), vals[1].clone()));
            }
        }
        out
    }

    /// Values a part sends in the positions step: one per sub-slot.
    fn values_per_part(&self) -> usize {
        1 + self.program.sub.1.is_some() as usize
    }

    /// The scalar of part `p` in the positions step: `gamma^(3p)`, so the parts' sides `A~, B~,
    /// C~` are weighed by the powers `gamma^(3p), gamma^(3p + 1), gamma^(3p + 2)`.
    fn part_scalars(&self, gamma: BinExt) -> Vec<BinExt> {
        let cube = gamma * gamma * gamma;
        let mut s = BinExt::ONE;
        self.parts
            .iter()
            .map(|_| {
                let out = s;
                s *= cube;
                out
            })
            .collect()
    }
}

impl CoProver for ArxCo<'_> {
    type Proof = ArxProof;
    type Error = ArxError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(ArxProof, Vec<Claim>), ArxError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for ArxCo<'_> {
    type Proof = ArxProof;
    type Error = ArxError;

    fn verify(&self, layout: &Layout, proof: &ArxProof, t: &mut BinTranscript) -> Result<Vec<Claim>, ArxError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for both modes ([`crate::hidden`]): in the hiding mode the skip message,
/// the round messages, the finals and the values are padded, and `A~ B~` is the one product of
/// hidden values per part.
impl Coprocessor for ArxCo<'_> {
    type Proof = ArxProof;
    type Error = ArxError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let parts = self.parts.len();
        let positions = self.program.sub.0 + self.program.half_vars();
        HiddenShape {
            sends: BITS + 3 * self.row_vars() + 3 * parts + 2 * positions + self.values_per_part() * parts,
            products: parts,
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(ArxProof, Vec<Claim>), ArxError> {
        let (tau, alpha) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let mut phase = crate::slab::PhaseTimer::start();
        let p = self.program;
        let (kv, hv) = (p.k_vars(), p.half_vars());
        let (sa, sb) = p.sub;
        let segs_a: Vec<&[u64]> = self.parts.iter().map(|part| table.segment(part.seg)).collect();
        let segs_b: Vec<&[u64]> = self.parts.iter().map(|part| part.seg_b.map_or(&[][..], |s| table.segment(s))).collect();
        let regions: Vec<SkipRegion> = self
            .parts
            .iter()
            .enumerate()
            .map(|(m, part)| self.skip_region(part.instances, segs_a[m], segs_b[m]))
            .collect();
        phase.lap("arx: operand words");
        let (skip_proof, out) = skip::prove(&tau, alpha, regions, LABEL_SKIP, LABEL_ROWS, tx);
        phase.lap("arx: zerocheck");
        let finals: Vec<[BinExt; 3]> =
            out.finals.iter().map(|fin| tx.send(LABEL_FINALS, fin).try_into().expect("three finals sent")).collect();
        let gamma = tx.draw_challenge();
        let bitw = skip::domain().bit_weights(out.lambda);
        let (s_k, s_g) = out.point.split_at(kv - 1);
        let (ws_a, ws_b) = p.group_weights(&bitw, &[(&eq_table(s_k), [BinExt::ONE, gamma, gamma * gamma])]).remove(0);
        let scal = self.part_scalars(gamma);
        phase.lap("arx: slot weights");
        let vars = sa + hv;
        let mut positions = Vec::with_capacity(vars);
        let mut values = Vec::with_capacity(self.values_per_part() * self.parts.len());
        let rho = if let [part] = &self.parts[..]
            && self.group_vars(part) == 0
            && vars >= LOG_BLOCK + 2
        {
            // One group: the sub-slots are not folded over anything, and are the bits that are committed.
            let mut products = vec![(ws_a, &segs_a[0][..1 << (vars - 6)])];
            if let Some(sb) = sb {
                products.push((ws_b, &segs_b[0][..1 << (sb + hv - 6)]));
            }
            let (rho, at) = positions_on_bits(products, vars, tx.rounds(LABEL_POSITIONS, &mut positions));
            values.extend(at);
            rho
        } else {
            let (xs_a, xs_b) = self.fold_groups(&segs_a, &segs_b, s_g);
            phase.lap("arx: sub-slots folded at the row point");
            // One sum-check over the positions of a group's sub-slot A of `W X`, `X` the parts' folds
            // weighed by their scalars, and the same for sub-slot B zero-extended.
            let combine = |each: &[Vec<BinExt>]| -> Vec<BinExt> {
                let mut sum = vec![BinExt::ZERO; each[0].len()];
                for (x, &s) in each.iter().zip(&scal) {
                    par::for_each_chunk_mut(&mut sum, 1 << 12, |off, part| mul_add_slice(s, &x[off..off + part.len()], part));
                }
                sum
            };
            let mut products = vec![[ws_a, combine(&xs_a)]];
            if sb.is_some() {
                products.push([ws_b, combine(&xs_b)]);
            }
            let rho = positions_sumcheck(products, vars, tx.rounds(LABEL_POSITIONS, &mut positions));
            let eq_a = eq_table(&rho);
            let eq_b = sb.map(|sb| eq_table(&rho[..sb + hv]));
            for m in 0..self.parts.len() {
                values.push(dot(&xs_a[m], &eq_a));
                if let Some(eq_b) = &eq_b {
                    values.push(dot(&xs_b[m], eq_b));
                }
            }
            rho
        };
        let sent_values = tx.send(LABEL_VALUE, &values);
        phase.lap("arx: positions sum-check and values");
        let proof = ArxProof { skip: skip_proof, finals, positions, values: sent_values };
        Ok((proof, self.claims(table.layout, &rho, s_g, &values)))
    }

    /// The public header, then the receiver (`ArxC.receive`, by [`crate::native::arx`]): a statement
    /// it does not accept, or an evaluation it marks failed, is [`ArxError::Refused`].
    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &ArxProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, ArxError> {
        self.absorb_header(layout, &mut PublicHeader::new(t))?;
        self.receive(crate::flat_lean::Receivers::Rust, layout, proof, a, t)
    }
}

/// The variables that [`positions_on_bits`] binds before it makes a table of the bits.
const LOG_BLOCK: usize = 4;
const BLOCK: usize = 1 << LOG_BLOCK;

/// [`positions_sumcheck`] where each `X_p` is bits, 64 to a word, of `2^6` positions at least: the same messages.
/// Also the value of each `X_p` at the point (its own variables of it).
///
/// The first [`LOG_BLOCK`] rounds are read off `Gamma[b][b'] = sum_h W(h, b) X(h, b')`, `b` and `b'` places in a block of 16
/// positions, whose two indices a round's fold binds. It takes no product: a block's weights are added to a sum for the value
/// of each four bits of it, and `Gamma[.][b']` is the sum of those whose value has bit `b'`. Then the weights are folded
/// at the four challenges at once and the bits looked up at them, which leaves tables of a sixteenth.
fn positions_on_bits(
    products: Vec<(Vec<BinExt>, &[u64])>,
    vars: usize,
    mut send: impl FnMut(&[BinExt]) -> BinExt,
) -> (Vec<BinExt>, Vec<BinExt>) {
    /// Words of a task.
    const WORDS: usize = 1 << 8;
    /// By four bits of a block, their value, and a place: a sum of weights.
    type Sums = [[[BinExt; BLOCK]; 16]; BLOCK / 4];
    use dsig_field::field::Field as _;
    let node2 = BinExt::domain_node(2);
    let mut gammas: Vec<Vec<BinExt>> = products
        .iter()
        .map(|(w, bits)| {
            assert!(w.len() == 64 * bits.len() && bits.len().is_power_of_two() && w.len() <= 1 << vars, "a weight a bit");
            let sums = par::fold_range(
                bits.len().div_ceil(WORDS),
                1,
                || vec![[[[BinExt::ZERO; BLOCK]; 16]; BLOCK / 4]; 1],
                |mut sums: Vec<Sums>, task| {
                    let words = task * WORDS..(task * WORDS + WORDS).min(bits.len());
                    for (&word, w) in bits[words.clone()].iter().zip(w[64 * words.start..].chunks_exact(64)) {
                        for (t, w) in w.chunks_exact(BLOCK).enumerate() {
                            let block = word >> (BLOCK * t);
                            for (n, by_value) in sums[0].iter_mut().enumerate() {
                                let value = (block >> (4 * n)) as usize & 15;
                                if value != 0 {
                                    by_value[value].iter_mut().zip(w).for_each(|(s, &x)| *s ^= x);
                                }
                            }
                        }
                    }
                    sums
                },
                |mut a, b| {
                    a.as_flattened_mut().as_flattened_mut().iter_mut().flatten().zip(b.iter().flatten().flatten().flatten()).for_each(|(x, &y)| *x ^= y);
                    a
                },
            );
            let gamma = |b: usize, b2: usize| (0..16).filter(|v| v >> (b2 % 4) & 1 == 1).fold(BinExt::ZERO, |acc, v| acc ^ sums[0][b2 / 4][v][b]);
            (0..BLOCK * BLOCK).map(|i| gamma(i / BLOCK, i % BLOCK)).collect()
        })
        .collect();
    let mut point = Vec::with_capacity(vars);
    for round in 0..LOG_BLOCK {
        let half = BLOCK >> (round + 1);
        // `Gamma` with both of its indices' lowest variables at `x`.
        let bound = |g: &[BinExt], x: BinExt, i: usize, j: usize| {
            let at = |a: usize, b: usize| g[(2 * i + a) * 2 * half + 2 * j + b];
            let fold = |lo: BinExt, hi: BinExt| lo ^ x * (lo ^ hi);
            fold(fold(at(0, 0), at(0, 1)), fold(at(1, 0), at(1, 1)))
        };
        let trace = |x: BinExt| gammas.iter().flat_map(|g| (0..half).map(move |i| (g, i))).fold(BinExt::ZERO, |acc, (g, i)| acc ^ bound(g, x, i, i));
        let r = send(&[trace(BinExt::ZERO), trace(node2)]);
        // The first source of output k is at least 2*k, so writing the prefix
        // in order cannot clobber a later 2-by-2 block.
        for g in &mut gammas {
            for k in 0..half * half {
                g[k] = bound(g, r, k / half, k % half);
            }
            g.truncate(half * half);
        }
        point.push(r);
    }
    let eq = eq_table(&point);
    let looked: [[BinExt; 16]; BLOCK / 4] =
        core::array::from_fn(|n| core::array::from_fn(|v| (0..4).filter(|b| v >> b & 1 == 1).fold(BinExt::ZERO, |acc, b| acc ^ eq[4 * n + b])));
    let mut folded: Vec<[Vec<BinExt>; 2]> = products
        .into_iter()
        .map(|(w, bits)| {
            let blocks = w.len() / BLOCK;
            let weights = par::map_range(blocks, 1 << 8, |h| {
                let w = &w[BLOCK * h..BLOCK * (h + 1)];
                if w.iter().all(|&x| x == BinExt::ZERO) { BinExt::ZERO } else { dot(w, &eq) }
            });
            let values = par::map_range(blocks, 1 << 12, |h| {
                let block = bits[h / (64 / BLOCK)] >> (BLOCK * (h % (64 / BLOCK)));
                looked.iter().enumerate().fold(BinExt::ZERO, |acc, (n, t)| acc ^ t[(block >> (4 * n)) as usize & 15])
            });
            [weights, values]
        })
        .collect();
    point.extend(fold_positions(&mut folded, vars - LOG_BLOCK, send));
    let at = folded.iter().map(|[_, x]| x[0]).collect();
    (point, at)
}

/// The positions sum-check: `sum_x sum_p W_p(x) X_p(x)` over `vars` variables, product `p` a pair
/// of tables of `2^v_p` entries (`v_p <= vars`) zero-extended to `vars` variables. Each round sends
/// `[s(0), s(node 2)]` of its polynomial of degree two, exactly as
/// [`dsig_field::sumcheck::prove_multivariate_with`] does on the zero-extended tables: a table is
/// held with its lowest unbound variable as its top index bit (bit-reversed once), so a round's
/// sums are dot products of contiguous halves and its fold one pass, and a zero-extended table is
/// never padded (once bound to one entry `v` it pairs with zero: `v (1 + X)` along the round).
fn positions_sumcheck(mut products: Vec<[Vec<BinExt>; 2]>, vars: usize, send: impl FnMut(&[BinExt]) -> BinExt) -> Vec<BinExt> {
    fold_positions(&mut products, vars, send)
}

/// Leave each X at its own point, before zero extension, for the values sent after the rounds.
fn fold_positions(products: &mut [[Vec<BinExt>; 2]], vars: usize, mut send: impl FnMut(&[BinExt]) -> BinExt) -> Vec<BinExt> {
    for t in products.iter_mut().flatten() {
        assert!(t.len().is_power_of_two() && t.len().trailing_zeros() as usize <= vars, "a table of at most 2^vars entries");
        dsig_field::fp::bit_reverse_permute(t);
    }
    use dsig_field::field::Field as _;
    let node2 = BinExt::domain_node(2);
    let one2 = BinExt::ONE ^ node2;
    const CHUNK: usize = 1 << 10;
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let (mut s0, mut s2) = (BinExt::ZERO, BinExt::ZERO);
        for [w, x] in products.iter() {
            let half = w.len() / 2;
            if half == 0 {
                let p = w[0] * x[0];
                s0 ^= p;
                s2 ^= p * one2 * one2;
                continue;
            }
            let (w0, w1) = w.split_at(half);
            let (x0, x1) = x.split_at(half);
            let (a, b) = par::fold_range(
                half.div_ceil(CHUNK),
                1,
                || (BinExt::ZERO, BinExt::ZERO),
                |(a, b), c| {
                    let r = c * CHUNK..(c * CHUNK + CHUNK).min(half);
                    // A small tile keeps both evaluations in L1, including on a short final round.
                    const TILE: usize = 64;
                    let (mut wa, mut xa) = ([BinExt::ZERO; TILE], [BinExt::ZERO; TILE]);
                    let mut b = b;
                    for start in r.clone().step_by(TILE) {
                        let len = TILE.min(r.end - start);
                        for j in 0..len {
                            let i = start + j;
                            wa[j] = w0[i] ^ (w0[i] ^ w1[i]).mul_node(2);
                            xa[j] = x0[i] ^ (x0[i] ^ x1[i]).mul_node(2);
                        }
                        b ^= dot(&wa[..len], &xa[..len]);
                    }
                    (a ^ dot(&w0[r.clone()], &x0[r]), b)
                },
                |p, q| (p.0 ^ q.0, p.1 ^ q.1),
            );
            s0 ^= a;
            s2 ^= b;
        }
        let r = send(&[s0, s2]);
        for pair in products.iter_mut() {
            if pair[0].len() == 1 {
                // Both zero-extended factors gain (1 + r). Carry both factors
                // on W so X stays at its own point, even when r = 1.
                pair[0][0] *= (BinExt::ONE ^ r).square();
                continue;
            }
            for t in pair {
                let n = t.len();
                par::for_each_block_pair_mut(t, n, CHUNK, |_, lo, hi| {
                    // The upper half is dead after the fold. Use it for the differences.
                    hi.iter_mut().zip(lo.iter()).for_each(|(h, &l)| *h ^= l);
                    mul_add_slice(r, hi, lo);
                });
                t.truncate(n / 2);
            }
        }
        point.push(r);
    }
    point
}

/// A pointer that tasks writing disjoint ranges share.
#[derive(Clone, Copy)]
struct SendPtr(*mut u64);
// SAFETY: every task that holds it writes a range of its own.
unsafe impl Send for SendPtr {}
// SAFETY: as above.
unsafe impl Sync for SendPtr {}
impl SendPtr {
    fn get(self) -> *mut u64 {
        self.0
    }
}

mod lanes;
pub(crate) mod lean;

#[cfg(test)]
mod tests;
