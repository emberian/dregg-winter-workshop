//! Batched add-rotate-xor programs as a coprocessor ([`ArxCo`]): BLAKE3, SHA-256 and SHA-512
//! compressions, many instances in one proof.
//!
//! # The program and the relation
//!
//! An [`ArxProgram`] is the bytes Lean emits for a `Dsig.Compiler.Arx.Prog w`
//! (`/dsig-v2/lean/Dsig/Compiler/Arx.lean`, `encode`): a straight-line program over `w`-bit
//! registers (`w` 32 or 64) of additions modulo `2^w` (`add`, `addc`), affine maps (`lin`: a
//! constant XOR rotated and shifted registers), `(r_i AND r_j) XOR r_k` (`andx`), the low and high
//! words of an integer product (`mul`, `mulhi`, `w = 64`) and a committed copy (`copy`). Lean's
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
//! **The zerocheck** is [`crate::skip`]'s (Flock, arXiv 2607.27491, sections 4.2 to 4.4): the
//! row point `tau` has its first eight coordinates pinned to public constants and the rest
//! drawn; the 128 bits of a row are the values of a polynomial of degree below 128 on a subspace
//! `S`, and one message of 256 field elements (the `C` side's weighted column sums on `S`, the
//! weighted products `A B` on a coset) replaces seven rounds over the bit variables and the
//! lowest constraint variable. After the
//! challenge `lambda` the row rounds (degree 3, over the constraint and group variables) end at
//! a row point `s` with each part's `A~, B~` there: the extensions of its rows at the bit
//! weights `L_j(lambda)` and at its prefix of `s`. The `C` side has no table: it is the linear
//! claim `P_c(lambda)` at the bit weights `L_j(lambda)` and the row point `tau`. Constraint `k`
//! of a group then carries the weight `eq(k >> 1, .) L_{64 (k & 1) + j}(lambda)` on its bit `j`.
//!
//! **The transpose.** With `gamma`, each part's `A~ + gamma B~` is
//! `sum_pos W_s[pos] X~(s_g, pos) + const` and its share of `P_c(lambda)` is
//! `sum_pos W_tau[pos] X~(tau_g, pos) + const`: `X` the part's segment, `pos` a position of a
//! group's slots (the half, then the slot bit), `s_g` and `tau_g` the group coordinates of `s`
//! and `tau`, and `W` the weights `eq(. , k >> 1) L_{64 (k & 1) + j}(lambda)` of every operand
//! bit carried back
//! through the program to the slot: a register's weight passes to the registers and advice
//! words it is affine in, in reverse op order (an addition hands its weight to both operands
//! and, shifted down one bit, to its carries; a rotation hands it back rotated). Prover and
//! verifier both run it, in `O(ops * w)` field additions and `O(K w)` multiplications,
//! independent of the number of instances. This is the Keccak coprocessor's linear-map transpose
//! ([`dsig_keccak_gkr::wiring_vector_sides`]) for a program, and Flock's (section 4.5) walk of
//! an AND-only circuit.
//!
//! **The positions.** One degree-2 sum-check over the positions of a group's sub-slot A
//! (`sa` variables, and the half for `w = 32`) of
//! `W_s(x) X_s(x) + W_tau(x) X_tau(x)`, with `X_s = sum_p gamma^(3p) X_p~(s_g, .)` and
//! `X_tau = gamma^2 sum_p rho_p X_p~(tau_g, .)` (`rho_p` the zerocheck's scalar of part `p`),
//! and the same two products for sub-slot B zero-extended to A's variables, ends at `rho`. The
//! prover sends every part's `X~` at `(rho, s_g)` and `(rho, tau_g)` for each sub-slot, the
//! coprocessor's claims on the table (two per sub-slot and part), and the verifier checks the
//! sum-check's final claim against them from its own `W` (a zero-extended product carries
//! `z^2`, `z = prod (1 + rho_j)` over the variables B lacks).
//!
//! Soundness, round by round over `|E| = 2^320`: the drawn coordinates of `tau` (`V - min(8, V)`,
//! `V` the row variables) and the parts less one for `alpha`, `255` for `lambda`, `3 V` for the
//! row rounds (Lean `Dsig.Compiler.ArxSkipSound.skipZerocheck_count`, with
//! `Dsig.Compiler.ArxSkip.pinned_independent` for the pinned coordinates), then `3 parts - 1`
//! for `gamma` and `2 (sa + half)` for the positions (not yet stated in Lean). Hiding: one product of hidden
//! values (`A~ B~`) per part, everything else linear, the values included ([`crate::hidden`]).
//!
//! # Running it as a separate hash-only proof
//!
//! [`ArxCo`] is an ordinary coprocessor of a [`crate::layout::Layout`]: it runs inside a slab
//! proof beside the circuit that uses the hashes, or alone in a slab whose only segment is its own
//! (then the slab's one opening is the hash proof's commitment opening, and a main proof links to
//! it by the committed input and output words). Positions of an instance's words:
//! [`ArxCo::word_position`].

use dsig_binfield::ext::{dot, mul_add_slice};
use dsig_binfield::poly::{WordBitMap, eq_table, transpose64};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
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
}

impl ArxOp {
    fn advised(&self) -> bool {
        !matches!(self, ArxOp::Lin(..))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArxError {
    /// The bytes are not a well-formed `ARXP` v1 program (Lean `Prog.WF` included).
    Malformed(&'static str),
    /// Instances not a multiple of the instances per operand word (two when `w = 32`), parts that
    /// are not the count's binary digits, or a segment missing or of the wrong size.
    InstanceCount,
    ProofShape,
    /// The row rounds do not end at `eq * A B`: some AND relation fails.
    OuterFinal,
    /// The positions sumcheck does not end at `W~(rho) X~(r_i, rho)`.
    PositionsFinal,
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

#[inline]
fn add_scaled(v: &[BinExt], s: BinExt, out: &mut [BinExt]) {
    for (o, &x) in out.iter_mut().zip(v) {
        *o ^= s * x;
    }
}

/// `sum_b v[b] c_b`.
#[inline]
fn const_dot(v: &[BinExt], c: u64) -> BinExt {
    let mut acc = BinExt::ZERO;
    let mut c = c;
    while c != 0 {
        let b = c.trailing_zeros() as usize;
        if b < v.len() {
            acc ^= v[b];
        }
        c &= c - 1;
    }
    acc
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

    /// The honest slot words of an instance: inputs, advice (Lean `Prog.advice`), outputs.
    pub fn slot(&self, inputs: &[u64]) -> Vec<u64> {
        let regs = self.eval(inputs);
        let m = mask(self.width);
        let carries = |x: u64, y: u64| -> u64 {
            let s = x.wrapping_add(y) & m;
            // Carry into bit b is bit b of s ^ x ^ y; carry out of bit b is carry into b + 1, and
            // the carry out of the top bit is the overflow.
            let into = (s ^ x ^ y) & m;
            let over = if self.width == 64 { (s < x) as u64 } else { ((x + y) >> 32) & 1 };
            (into >> 1) | (over << (self.width - 1))
        };
        let mut out = inputs.to_vec();
        for (n, op) in self.ops.iter().enumerate() {
            match op {
                ArxOp::Add(i, j) => out.push(carries(regs[*i], regs[*j])),
                ArxOp::AddC(i, c) => out.push(carries(regs[*i], *c)),
                ArxOp::Lin(..) => {}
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
                ArxOp::Lin(..) => unreachable!(),
            };
        }
        let outs = &slot[self.inputs + self.advice..];
        for (q, &o) in self.outputs.iter().enumerate() {
            out[self.advice + q] = [0, 0, outs[q] ^ regs[o]];
        }
    }

    /// The slot weights `W` and the constant of `sides . (A~, B~, C~)` of the instance in half `h`
    /// of a group's rows at the row's bit weights `bitw` and the weights `eq_k` of the constraint
    /// pairs: `sides[0] A~ + sides[1] B~ + sides[2] C~ = sum_pos W[pos] X(pos) + const` with
    /// `A~ = sum_k eq_k[k >> 1] sum_b bitw[64 (k & 1) + h w + b] A_k[b]` (likewise `B~`, `C~`)
    /// and `X` the instance's slot bits, `pos` the committed position `committed_index(k) w + b`
    /// of slot word `k`, bit `b`.
    fn slot_weights(&self, bitw: &[BinExt; BITS], h: usize, eq_k: &[BinExt], sides: [BinExt; 3]) -> (Vec<BinExt>, BinExt) {
        let w = self.width;
        let [sa, sb, sc] = sides;
        // The bit weights times each side (and times the sum of the sides, for the carry shift
        // `L = c << 1` that enters all three), so a constraint's seed is one scaled add of `w`
        // products per side that is not zero.
        let scaled = |x: BinExt| -> Option<Vec<BinExt>> { (x != BinExt::ZERO).then(|| bitw.iter().map(|&b| x * b).collect()) };
        let [wa, wb, wc, wl] = [sa, sb, sc, sa ^ sb ^ sc].map(scaled);
        let at = |k: usize| 64 * (k & 1) + h * w;
        let seed = |side: &Option<Vec<BinExt>>, ek: BinExt, k: usize, out: &mut [BinExt]| {
            if let Some(sw) = side {
                mul_add_slice(ek, &sw[at(k)..at(k) + w], out);
            }
        };
        let regs = self.inputs + self.ops.len();
        let mut wr = vec![BinExt::ZERO; regs * w];
        let mut ws = vec![BinExt::ZERO; 1 << self.slot_vars()];
        let mut cst = BinExt::ZERO;
        let adv_at = |a: usize| (self.inputs + a) * w;
        // Constraint contributions.
        for (n, op) in self.ops.iter().enumerate() {
            let a = self.advice_of[n];
            if a == usize::MAX {
                continue;
            }
            let ek = eq_k[a >> 1];
            if ek == BinExt::ZERO {
                continue;
            }
            let pa = adv_at(a);
            match op {
                ArxOp::Add(..) | ArxOp::AddC(..) => {
                    let i = match op {
                        ArxOp::Add(i, j) => {
                            seed(&wb, ek, a, &mut wr[j * w..(j + 1) * w]);
                            *i
                        }
                        ArxOp::AddC(i, c) => {
                            if let Some(sw) = &wb {
                                cst ^= ek * const_dot(&sw[at(a)..at(a) + w], *c);
                            }
                            *i
                        }
                        _ => unreachable!(),
                    };
                    seed(&wa, ek, a, &mut wr[i * w..(i + 1) * w]);
                    // C = c ^ L, and L = c << 1 enters all three sides: `ws[pa + b] += e[b + 1]`.
                    seed(&wc, ek, a, &mut ws[pa..pa + w]);
                    if let Some(sw) = &wl {
                        mul_add_slice(ek, &sw[at(a) + 1..at(a) + w], &mut ws[pa..pa + w - 1]);
                    }
                }
                ArxOp::AndX(i, j, _) => {
                    seed(&wa, ek, a, &mut wr[i * w..(i + 1) * w]);
                    seed(&wb, ek, a, &mut wr[j * w..(j + 1) * w]);
                    seed(&wc, ek, a, &mut ws[pa..pa + w]);
                }
                ArxOp::Copy(i) => {
                    seed(&wc, ek, a, &mut ws[pa..pa + w]);
                    seed(&wc, ek, a, &mut wr[i * w..(i + 1) * w]);
                }
                ArxOp::Mul(..) | ArxOp::MulHi(..) => {}
                ArxOp::Lin(..) => unreachable!(),
            }
        }
        let out_at = (self.inputs + self.advice) * w;
        for (q, &o) in self.outputs.iter().enumerate() {
            let k = self.advice + q;
            let ek = eq_k[k >> 1];
            if ek == BinExt::ZERO {
                continue;
            }
            let p = out_at + q * w;
            seed(&wc, ek, k, &mut ws[p..p + w]);
            seed(&wc, ek, k, &mut wr[o * w..(o + 1) * w]);
        }
        // The reverse pass.
        for n in (0..self.ops.len()).rev() {
            let r = self.inputs + n;
            let (lo, hi) = wr.split_at_mut(r * w);
            let v = &hi[..w];
            if v.iter().all(|x| *x == BinExt::ZERO) {
                continue;
            }
            let a = self.advice_of[n];
            match &self.ops[n] {
                ArxOp::Add(i, j) => {
                    lo[i * w..(i + 1) * w].iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
                    lo[j * w..(j + 1) * w].iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
                    let pa = adv_at(a);
                    add_shl1_transpose(v, &mut ws[pa..pa + w]);
                }
                ArxOp::AddC(i, c) => {
                    lo[i * w..(i + 1) * w].iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
                    cst ^= const_dot(v, *c);
                    let pa = adv_at(a);
                    add_shl1_transpose(v, &mut ws[pa..pa + w]);
                }
                ArxOp::Lin(c, ts) => {
                    cst ^= const_dot(v, *c);
                    for &(src, s) in ts {
                        s.transpose_add(v, &mut lo[src * w..(src + 1) * w]);
                    }
                }
                ArxOp::AndX(_, _, k) => {
                    let pa = adv_at(a);
                    ws[pa..pa + w].iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
                    lo[k * w..(k + 1) * w].iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
                }
                ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Copy(..) => {
                    let pa = adv_at(a);
                    ws[pa..pa + w].iter_mut().zip(v).for_each(|(x, &y)| *x ^= y);
                }
            }
        }
        ws[..self.inputs * w].iter_mut().zip(&wr[..self.inputs * w]).for_each(|(x, &y)| *x ^= y);
        if self.sub.1.is_some() {
            // From slot order to the committed order.
            let mut placed = vec![BinExt::ZERO; ws.len()];
            for k in 0..self.slot_words() {
                let at = self.committed_index(k) * w;
                placed[at..at + w].copy_from_slice(&ws[k * w..(k + 1) * w]);
            }
            ws = placed;
        }
        (ws, cst)
    }

    /// Variable of the half of a group's row an instance occupies: one for `w = 32` (two
    /// instances to a row), none for `w = 64`.
    fn half_vars(&self) -> usize {
        self.per_word().trailing_zeros() as usize
    }

    /// [`ArxProgram::slot_weights`] for a group's rows of 128 bits with the bit weights `bitw`: the
    /// weights of the positions of the group's sub-slots A (`2^(sa + half)` entries, position
    /// `(h << sa) | bit` for the instance in half `h`) and B (`2^(sb + half)`, empty when the slot
    /// is not split), and the constant. One entry per `(eq_k, sides)` of `each`; the walks of every
    /// entry and half run as tasks of their own.
    fn group_weights(&self, bitw: &[BinExt; BITS], each: &[(&[BinExt], [BinExt; 3])]) -> Vec<(Vec<BinExt>, Vec<BinExt>, BinExt)> {
        let hv = self.half_vars();
        let per = self.per_word();
        let (sa, sb) = self.sub;
        let walks = par::map_range(each.len() * per, 1, |t| {
            let (eq_k, sides) = each[t / per];
            self.slot_weights(bitw, t % per, eq_k, sides)
        });
        walks
            .chunks(per)
            .map(|halves| {
                let mut out_a = vec![BinExt::ZERO; 1 << (sa + hv)];
                let mut out_b = sb.map_or_else(Vec::new, |sb| vec![BinExt::ZERO; 1 << (sb + hv)]);
                let mut cst = BinExt::ZERO;
                for (h, (ws, c)) in halves.iter().enumerate() {
                    cst ^= *c;
                    out_a[h << sa..(h + 1) << sa].copy_from_slice(&ws[..1 << sa]);
                    if let Some(sb) = sb {
                        out_b[h << sb..(h + 1) << sb].copy_from_slice(&ws[1 << sa..(1 << sa) + (1 << sb)]);
                    }
                }
                (out_a, out_b, cst)
            })
            .collect()
    }

    /// The `C` side of a group's rows summed by column: `out[64 (k & 1) + h w + b] =
    /// sum_k eq_k[k >> 1] C_k[b]` for the instance in half `h`, with `C_k` evaluated as an affine function on field-valued slot
    /// bits: `xa`, `xb` are the group's sub-slots as [`ArxProgram::group_weights`] indexes them
    /// (for the prover, a part's segments folded over its groups), and `one` is what a constant
    /// bit is worth (the sum of the fold's weights). The registers are run forward from the slot
    /// bits as [`ArxProgram::lin_registers`] runs them on words.
    fn c_columns(&self, xa: &[BinExt], xb: &[BinExt], eq_k: &[BinExt], one: BinExt) -> [BinExt; BITS] {
        let w = self.width;
        let (sa, sb) = self.sub;
        let mut out = [BinExt::ZERO; BITS];
        let n_regs = self.inputs + self.ops.len();
        let mut slot = vec![BinExt::ZERO; self.slot_words() * w];
        let mut regs = vec![BinExt::ZERO; n_regs * w];
        let mut col = vec![BinExt::ZERO; w];
        let bit_of = |c: u64, b: usize| if (c >> b) & 1 == 1 { one } else { BinExt::ZERO };
        for h in 0..self.per_word() {
            for k in 0..self.slot_words() {
                let bit = self.committed_index(k) * w;
                let src = match sb {
                    Some(sb) if bit >= 1 << sa => &xb[(h << sb) + bit - (1 << sa)..][..w],
                    _ => &xa[(h << sa) + bit..][..w],
                };
                slot[k * w..(k + 1) * w].copy_from_slice(src);
            }
            regs[..self.inputs * w].copy_from_slice(&slot[..self.inputs * w]);
            for (n, op) in self.ops.iter().enumerate() {
                let a = self.advice_of[n];
                let (lo, hi) = regs.split_at_mut((self.inputs + n) * w);
                let r = &mut hi[..w];
                let reg = |i: usize| &lo[i * w..(i + 1) * w];
                let adv = |a: usize| &slot[(self.inputs + a) * w..(self.inputs + a + 1) * w];
                // The carry word shifted up one bit.
                let carry = |a: usize, b: usize| if b == 0 { BinExt::ZERO } else { adv(a)[b - 1] };
                match op {
                    ArxOp::Add(i, j) => {
                        for b in 0..w {
                            r[b] = reg(*i)[b] ^ reg(*j)[b] ^ carry(a, b);
                            col[b] = adv(a)[b] ^ carry(a, b);
                        }
                    }
                    ArxOp::AddC(i, c) => {
                        for b in 0..w {
                            r[b] = reg(*i)[b] ^ bit_of(*c, b) ^ carry(a, b);
                            col[b] = adv(a)[b] ^ carry(a, b);
                        }
                    }
                    ArxOp::Lin(c, ts) => {
                        for b in 0..w {
                            r[b] = bit_of(*c, b);
                        }
                        for &(src, sh) in ts {
                            let x = reg(src);
                            match sh {
                                Sh::Id => r.iter_mut().zip(x).for_each(|(o, &v)| *o ^= v),
                                Sh::Rotr(k) => {
                                    let k = k as usize % w;
                                    for b in 0..w {
                                        r[b] ^= x[(b + k) % w];
                                    }
                                }
                                Sh::Shr(k) => {
                                    let k = k as usize;
                                    for b in 0..w.saturating_sub(k) {
                                        r[b] ^= x[b + k];
                                    }
                                }
                                Sh::Shl(k) => {
                                    let k = k as usize;
                                    for b in k.min(w)..w {
                                        r[b] ^= x[b - k];
                                    }
                                }
                            }
                        }
                    }
                    ArxOp::AndX(_, _, k) => {
                        for b in 0..w {
                            r[b] = adv(a)[b] ^ reg(*k)[b];
                            col[b] = adv(a)[b];
                        }
                    }
                    ArxOp::Copy(i) => {
                        for b in 0..w {
                            r[b] = adv(a)[b];
                            col[b] = adv(a)[b] ^ reg(*i)[b];
                        }
                    }
                    ArxOp::Mul(..) | ArxOp::MulHi(..) => {
                        r.copy_from_slice(adv(a));
                        col.fill(BinExt::ZERO);
                    }
                }
                if a != usize::MAX && eq_k[a >> 1] != BinExt::ZERO {
                    let at = 64 * (a & 1) + h * w;
                    add_scaled(&col, eq_k[a >> 1], &mut out[at..at + w]);
                }
            }
            let outs = &slot[(self.inputs + self.advice) * w..];
            for (q, &o) in self.outputs.iter().enumerate() {
                let k = self.advice + q;
                let ek = eq_k[k >> 1];
                if ek == BinExt::ZERO {
                    continue;
                }
                let at = 64 * (k & 1) + h * w;
                for b in 0..w {
                    out[at + b] ^= ek * (outs[q * w + b] ^ regs[o * w + b]);
                }
            }
        }
        out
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
    /// `(A~, B~)` of each part at the bit weights of the skip challenge and its prefix of the
    /// row point.
    pub finals: Vec<[BinExt; 2]>,
    pub positions: Vec<Vec<BinExt>>,
    /// Per part `X_A~(rho, s_g)`, `X_A~(rho, tau_g)`, then the same two for sub-slot B when the
    /// slot is split.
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
        if r.count()? != 2 * BITS {
            return None;
        }
        let skip = r.exts(2 * BITS)?;
        let rows = r.rounds()?;
        let parts = r.count()?;
        if !(1..=usize::BITS as usize).contains(&parts) {
            return None;
        }
        let finals = (0..parts).map(|_| r.exts(2).map(|f| [f[0], f[1]])).collect::<Option<Vec<_>>>()?;
        let positions = r.rounds()?;
        let n = r.count()?;
        if n != 2 * parts && n != 4 * parts {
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
        Some(self.skip.skip.len() + 3 * self.skip.rows.len() + 2 * self.finals.len() + 2 * self.positions.len() + self.values.len())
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
        let vars = self.row_vars();
        let mut drawn = h.draw_challenges(vars - vars.min(skip::PINNED) + 1);
        let alpha = drawn.pop().expect("one challenge at least");
        Ok((skip::domain().tau(vars, &drawn), alpha))
    }

    /// Group variables of a part: its instances over the instances of a row.
    fn group_vars(&self, part: &ArxPart) -> usize {
        part.instances.trailing_zeros() as usize - self.program.half_vars()
    }

    /// Row variables of each part's region of the zerocheck: constraint pairs, then the part's
    /// groups.
    fn region_vars(&self) -> Vec<usize> {
        self.parts.iter().map(|p| self.program.k_vars() - 1 + self.group_vars(p)).collect()
    }

    /// The operand words of a part of `instances` runs, words `k + K g`, from its sub-slot
    /// segments ([`lanes::Rows`], eight groups at a time).
    fn operand_tables(&self, instances: usize, seg_a: &[u64], seg_b: &[u64]) -> [Vec<u64>; 2] {
        let p = self.program;
        let kp = 1usize << p.k_vars();
        let groups = instances / p.per_word();
        let rows = lanes::Rows::new(p);
        let mut a = vec![0u64; kp * groups];
        let mut b = vec![0u64; kp * groups];
        let b_at = SendPtr(b.as_mut_ptr());
        par::for_each_aligned_chunk_mut(&mut a, kp * lanes::LANES, 4, |off, chunk_a| {
            // SAFETY: the chunks of `a` are disjoint, and so are the same ranges of `b`, which has
            // the length of `a` and outlives this call.
            let chunk_b = unsafe { core::slice::from_raw_parts_mut(b_at.get().add(off), chunk_a.len()) };
            let mut scratch = rows.scratch();
            let g_first = off / kp;
            for (c, (ca, cb)) in chunk_a.chunks_mut(kp * lanes::LANES).zip(chunk_b.chunks_mut(kp * lanes::LANES)).enumerate() {
                let g0 = g_first + c * lanes::LANES;
                rows.eval(seg_a, seg_b, g0, ca.len() / kp, kp, &mut scratch, ca, cb);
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
        // Block by block of 64 slots, which lie together and stay in cache while every position
        // word of the block is transposed and weighed; each worker sums its blocks into a table
        // of its own. (Position-major order reads the segment with a stride of a slot at every
        // step and runs out of the translation buffer.)
        par::fold_range(
            n.div_ceil(64),
            1,
            || vec![BinExt::ZERO; slot_bits],
            |mut out, blk| {
                let live = (n - 64 * blk).min(64);
                let mut wts = [BinExt::ZERO; 64];
                wts[..live].copy_from_slice(&eq_i[64 * blk..64 * blk + live]);
                let map = WordBitMap::new(&wts);
                let base = 64 * blk * slot_words;
                for (q, part) in out.chunks_exact_mut(64).enumerate() {
                    let mut m = [0u64; 64];
                    for (t, x) in m.iter_mut().enumerate().take(live) {
                        *x = seg[base + t * slot_words + q];
                    }
                    if m.iter().all(|&x| x == 0) {
                        continue;
                    }
                    // After the transpose word `b` holds bit `b` of the 64 slots.
                    transpose64(&mut m);
                    for (oct, out8) in part.chunks_exact_mut(8).enumerate() {
                        let words: [u64; 8] = m[8 * oct..8 * oct + 8].try_into().unwrap();
                        for (o, v) in out8.iter_mut().zip(map.eval8(&words)) {
                            *o ^= v;
                        }
                    }
                }
                out
            },
            |mut x, y| {
                x.iter_mut().zip(&y).for_each(|(a, b)| *a ^= *b);
                x
            },
        )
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

    /// The claims of the positions step, per part: sub-slot A at `(rho, s_g)` and `(rho, tau_g)`
    /// and, when split, sub-slot B at `(rho[..sb + half], s_g)` and `(rho[..sb + half], tau_g)`,
    /// with `s_g`, `tau_g` the part's prefixes of the two group points. `values` holds them in
    /// that order.
    fn claims<V: Clone>(&self, layout: &Layout, rho: &[BinExt], s_g: &[BinExt], tau_g: &[BinExt], values: &[V]) -> Vec<(Vec<BinExt>, V)> {
        let hv = self.program.half_vars();
        let per = self.values_per_part();
        let mut out = Vec::with_capacity(per * self.parts.len());
        for (part, vals) in self.parts.iter().zip(values.chunks(per)) {
            let gl = self.group_vars(part);
            let at = |slot: &[BinExt], g: &[BinExt]| -> Vec<BinExt> { slot.iter().chain(&g[..gl]).copied().collect() };
            out.push((layout.lift(part.seg, &at(rho, s_g)), vals[0].clone()));
            out.push((layout.lift(part.seg, &at(rho, tau_g)), vals[1].clone()));
            if let (Some(seg_b), Some(sb)) = (part.seg_b, self.program.sub.1) {
                out.push((layout.lift(seg_b, &at(&rho[..sb + hv], s_g)), vals[2].clone()));
                out.push((layout.lift(seg_b, &at(&rho[..sb + hv], tau_g)), vals[3].clone()));
            }
        }
        out
    }

    /// Values a part sends in the positions step: two per sub-slot.
    fn values_per_part(&self) -> usize {
        2 * (1 + self.program.sub.1.is_some() as usize)
    }

    /// The scalar of part `p` in the positions step: `gamma^(3p)`, so the parts' sides `A~, B~`
    /// are weighed by the powers `gamma^(3p), gamma^(3p + 1)` and the `C` side by `gamma^2`.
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
            sends: 2 * BITS + 3 * self.row_vars() + 2 * parts + 2 * positions + self.values_per_part() * parts,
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
        // The `C` side: each part's segments folded at tau's group point, and the column sums of
        // `C` on them.
        let eq_tau_k = eq_table(&tau[..kv - 1]);
        let (ta, tb) = self.fold_groups(&segs_a, &segs_b, &tau[kv - 1..]);
        phase.lap("arx: sub-slots folded at the zerocheck point");
        let regions: Vec<SkipRegion> = self
            .parts
            .iter()
            .enumerate()
            .map(|(m, part)| {
                let [a, b] = self.operand_tables(part.instances, segs_a[m], segs_b[m]);
                SkipRegion { a, b, c_s: p.c_columns(&ta[m], &tb[m], &eq_tau_k, BinExt::ONE) }
            })
            .collect();
        phase.lap("arx: operand words and the C columns");
        let (skip_proof, out) = skip::prove(&tau, alpha, regions, LABEL_SKIP, LABEL_ROWS, tx);
        phase.lap("arx: zerocheck");
        let finals: Vec<[BinExt; 2]> =
            out.finals.iter().map(|fin| tx.send(LABEL_FINALS, fin).try_into().expect("two finals sent")).collect();
        let gamma = tx.draw_challenge();
        let bitw = skip::domain().bit_weights(out.lambda);
        let (s_k, s_g) = out.point.split_at(kv - 1);
        let eq_s_k = eq_table(s_k);
        let mut weights = p
            .group_weights(&bitw, &[(&eq_s_k, [BinExt::ONE, gamma, BinExt::ZERO]), (&eq_tau_k, [BinExt::ZERO, BinExt::ZERO, BinExt::ONE])])
            .into_iter();
        let ((ws_a, ws_b, _), (wt_a, wt_b, _)) = (weights.next().expect("two"), weights.next().expect("two"));
        let scal_s = self.part_scalars(gamma);
        let scal_t: Vec<BinExt> =
            skip::region_scalars(&tau, alpha, &self.region_vars()).into_iter().map(|r| gamma * gamma * r).collect();
        phase.lap("arx: slot weights");
        let (xs_a, xs_b) = self.fold_groups(&segs_a, &segs_b, s_g);
        phase.lap("arx: sub-slots folded at the row point");
        // One sum-check over the positions of a group's sub-slot A of
        // `W_s X_s + W_tau X_tau`, and the same for sub-slot B zero-extended.
        let combine = |each: &[Vec<BinExt>], scal: &[BinExt]| -> Vec<BinExt> {
            let mut sum = vec![BinExt::ZERO; each[0].len()];
            for (x, &s) in each.iter().zip(scal) {
                add_scaled(x, s, &mut sum);
            }
            sum
        };
        let mut products = vec![[ws_a, combine(&xs_a, &scal_s)], [wt_a, combine(&ta, &scal_t)]];
        if sb.is_some() {
            products.push([ws_b, combine(&xs_b, &scal_s)]);
            products.push([wt_b, combine(&tb, &scal_t)]);
        }
        let mut positions = Vec::with_capacity(sa + hv);
        let rho = positions_sumcheck(products, sa + hv, tx.rounds(LABEL_POSITIONS, &mut positions));
        let eq_a = eq_table(&rho);
        let eq_b = sb.map(|sb| eq_table(&rho[..sb + hv]));
        let mut values = Vec::with_capacity(self.values_per_part() * self.parts.len());
        for m in 0..self.parts.len() {
            values.push(dot(&xs_a[m], &eq_a));
            values.push(dot(&ta[m], &eq_a));
            if let Some(eq_b) = &eq_b {
                values.push(dot(&xs_b[m], eq_b));
                values.push(dot(&tb[m], eq_b));
            }
        }
        let sent_values = tx.send(LABEL_VALUE, &values);
        phase.lap("arx: positions sum-check and values");
        let proof = ArxProof { skip: skip_proof, finals, positions, values: sent_values };
        Ok((proof, self.claims(table.layout, &rho, s_g, &tau[kv - 1..], &values)))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &ArxProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, ArxError> {
        let (tau, alpha) = self.bind(layout, &mut PublicHeader::new(t))?;
        let p = self.program;
        let (kv, hv) = (p.k_vars(), p.half_vars());
        let (sa, sb) = p.sub;
        let parts = self.parts.len();
        if proof.finals.len() != parts {
            return Err(ArxError::ProofShape);
        }
        let region_vars = self.region_vars();
        let zc = skip::verify(a, t, self.row_vars(), &proof.skip, LABEL_SKIP, LABEL_ROWS).ok_or(ArxError::ProofShape)?;
        // The row rounds end at `eq(tau, s) sum_p alpha^p prod (1 + s_q) A~_p B~_p`.
        let mut fins = Vec::with_capacity(parts);
        let mut products = Vec::with_capacity(parts);
        for fin in &proof.finals {
            let fin = a.recv(t, LABEL_FINALS, fin);
            products.push(a.mul(fin[0].clone(), fin[1].clone()));
            fins.push(fin);
        }
        let weights = skip::final_weights(&tau, alpha, &zc.point, &region_vars);
        if !a.zero(zc.reduced + skip::final_claim(&weights, products)) {
            return Err(ArxError::OuterFinal);
        }
        let gamma = t.challenge_ext();
        let bitw = skip::domain().bit_weights(zc.lambda);
        let (s_k, s_g) = zc.point.split_at(kv - 1);
        let tau_g = &tau[kv - 1..];
        let (eq_s_k, eq_tau_k) = (eq_table(s_k), eq_table(&tau[..kv - 1]));
        let mut weights = p
            .group_weights(&bitw, &[(&eq_s_k, [BinExt::ONE, gamma, BinExt::ZERO]), (&eq_tau_k, [BinExt::ZERO, BinExt::ZERO, BinExt::ONE])])
            .into_iter();
        let ((ws_a, ws_b, cst_s), (wt_a, wt_b, cst_t)) = (weights.next().expect("two"), weights.next().expect("two"));
        let scal_s = self.part_scalars(gamma);
        let rs = skip::region_scalars(&tau, alpha, &region_vars);
        let gamma2 = gamma * gamma;
        let scal_t: Vec<BinExt> = rs.iter().map(|&r| gamma2 * r).collect();
        // `sum_p gamma^(3p) (A~_p + gamma B~_p) + gamma^2 P_c(lambda)`, less the constants.
        let consts = scal_s.iter().fold(BinExt::ZERO, |acc, &s| acc + s * cst_s) + scal_t.iter().fold(BinExt::ZERO, |acc, &s| acc + s * cst_t);
        let target = fins.iter().zip(&scal_s).fold(zc.c_at_lambda * gamma2 + A::V::from(consts), |acc, (fin, &s)| {
            acc + (fin[0].clone() + fin[1].clone() * gamma) * s
        });
        let (rho, reduced) =
            hidden::verify_rounds(a, t, LABEL_POSITIONS, target, &proof.positions, sa + hv, 2).ok_or(ArxError::ProofShape)?;
        let per = self.values_per_part();
        if proof.values.len() != per * parts {
            return Err(ArxError::ProofShape);
        }
        // The weights of a part's values: `W~` of each product at `rho`, a zero-extended product
        // with `z^2`.
        let eq_a = eq_table(&rho);
        let mut value_weights = vec![dot(&ws_a, &eq_a), dot(&wt_a, &eq_a)];
        if let Some(sb) = sb {
            let eq_b = eq_table(&rho[..sb + hv]);
            let z = rho[sb + hv..].iter().fold(BinExt::ONE, |acc, &r| acc * (BinExt::ONE + r));
            value_weights.push(dot(&ws_b, &eq_b) * z * z);
            value_weights.push(dot(&wt_b, &eq_b) * z * z);
        }
        let values = a.recv(t, LABEL_VALUE, &proof.values);
        let mut sum = reduced;
        for (m, vals) in values.chunks(per).enumerate() {
            for (j, v) in vals.iter().enumerate() {
                let scal = if j % 2 == 0 { scal_s[m] } else { scal_t[m] };
                sum = sum + v.clone() * (value_weights[j] * scal);
            }
        }
        if !a.zero(sum) {
            return Err(ArxError::PositionsFinal);
        }
        Ok(self.claims(layout, &rho, s_g, tau_g, &values))
    }
}

/// The positions sum-check: `sum_x sum_p W_p(x) X_p(x)` over `vars` variables, product `p` a pair
/// of tables of `2^v_p` entries (`v_p <= vars`) zero-extended to `vars` variables. Each round sends
/// `[s(0), s(node 2)]` of its polynomial of degree two, exactly as
/// [`dsig_field::sumcheck::prove_multivariate_with`] does on the zero-extended tables: a table is
/// held with its lowest unbound variable as its top index bit (bit-reversed once), so a round's
/// sums are dot products of contiguous halves and its fold one pass, and a zero-extended table is
/// never padded (once bound to one entry `v` it pairs with zero: `v (1 + X)` along the round).
fn positions_sumcheck(products: Vec<[Vec<BinExt>; 2]>, vars: usize, mut send: impl FnMut(&[BinExt]) -> BinExt) -> Vec<BinExt> {
    let reversed = |t: Vec<BinExt>| -> Vec<BinExt> {
        let v = t.len().trailing_zeros();
        assert!(t.len().is_power_of_two() && v as usize <= vars, "a table of at most 2^vars entries");
        if v == 0 {
            return t;
        }
        (0..t.len()).map(|i| t[i.reverse_bits() >> (usize::BITS - v)]).collect()
    };
    let mut products: Vec<[Vec<BinExt>; 2]> = products.into_iter().map(|[w, x]| [reversed(w), reversed(x)]).collect();
    use dsig_field::field::Field as _;
    let node2 = BinExt::domain_node(2);
    let one2 = BinExt::ONE ^ node2;
    const CHUNK: usize = 1 << 10;
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let (mut s0, mut s2) = (BinExt::ZERO, BinExt::ZERO);
        for [w, x] in &products {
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
                    let at2 = |lo: &[BinExt], hi: &[BinExt]| -> Vec<BinExt> {
                        lo.iter().zip(hi).map(|(&l, &h)| l ^ (l ^ h).mul_node(2)).collect()
                    };
                    let (wa, xa) = (at2(&w0[r.clone()], &w1[r.clone()]), at2(&x0[r.clone()], &x1[r.clone()]));
                    (a ^ dot(&w0[r.clone()], &x0[r]), b ^ dot(&wa, &xa))
                },
                |p, q| (p.0 ^ q.0, p.1 ^ q.1),
            );
            s0 ^= a;
            s2 ^= b;
        }
        let r = send(&[s0, s2]);
        for t in products.iter_mut().flatten() {
            let half = t.len() / 2;
            if half == 0 {
                t[0] *= BinExt::ONE ^ r;
                continue;
            }
            let (lo, hi) = t.split_at_mut(half);
            par::for_each_chunk_mut(lo, CHUNK, |off, part| {
                let d: Vec<BinExt> = part.iter().zip(&hi[off..off + part.len()]).map(|(&l, &h)| l ^ h).collect();
                dsig_binfield::ext::mul_add_slice(r, &d, part);
            });
            t.truncate(half);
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

#[cfg(test)]
mod tests;
