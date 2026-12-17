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
//! The prover evaluates the registers from the committed slot (never from a fresh run), packs
//! the operand words into rows `k + K g` (`K = 2^k_vars` constraints per group; a group is one
//! instance for `w = 64` and two instances side by side, in the low and high halves, for
//! `w = 32`), and runs the shared Binius64-style zerocheck ([`crate::word_ops::prove_mixed_zerocheck_in`])
//! over `(bit, row)`, one region per part: a smaller part's rows are zero beyond its own groups,
//! and the regions are weighed by the powers of a challenge `alpha`. It ends at a point
//! `(r_j, r_k, r_g)` with each part's claimed `A~, B~, C~` at its prefix of the point; the instance
//! point `r_i` is `r_g` (with the half bit `r_j[5]` below it when `w = 32`), a part of `2^l`
//! instances having the instance point `r_i[..l]`, and the bit point `r_b` the low `log2 w`
//! coordinates of `r_j`. The verifier's final check weighs part `p`'s `A~ B~ + C~` by `alpha^p`
//! and `prod_j (1 + r_j)` over the variables of the point beyond the part's own.
//!
//! **The transpose.** With `gamma`, `A~ + gamma B~ + gamma^2 C~` is
//! `sum_pos W[pos] X~(r_i, pos) + const`, `X` the segment and `W` the weights
//! `eq(r_k, k) eq(r_b, b)` of every operand bit carried back through the program to the slot: a
//! register's weight passes to the registers and advice words it is affine in, in reverse op order
//! (an addition hands its weight to both operands and, shifted down one bit, to its carries; a
//! rotation hands it back rotated). Prover and verifier both run it, in `O(ops * w)` field
//! additions and `O(K w)` multiplications, independent of the number of instances. This is the
//! Keccak coprocessor's linear-map transpose ([`dsig_keccak_gkr::wiring_vector_sides`]) for a
//! program, and Flock's (Succinct, arXiv 2607.27491, section 4.5) walk of an AND-only circuit.
//!
//! **The positions.** `W` is indexed by the committed slot position `c w + b` (`2^slot_vars`
//! entries); `W_A` is its first `2^sa` entries and `W_B` the `2^sb` after them. One degree-2
//! sumcheck over A's `sa` variables of `W_A(x) X_A~(r_i, x) + W_B'(x) X_B'~(r_i, x)`, with B
//! zero-extended to `sa` variables (`W_B'(x) = W_B(x_low) [x_high = 0]`, likewise `X_B'`), ends at
//! `rho`. The prover sends `v_A = X_A~(r_i, rho)` and `v_B = X_B~(r_i, rho[..sb])`, the
//! coprocessor's two claims on the table, and the verifier checks the sumcheck's final claim is
//! `W_A~(rho) v_A + W_B~(rho[..sb]) z^2 v_B`, `z = prod_{j >= sb} (1 + rho_j)`, from its own `W`
//! (both zero-extended factors carry `z`: the sumcheck's final claim is the product of their
//! extensions). Without
//! a sub-slot B this is one product `W X~` and one claim. With several parts, `W` is the same for
//! all of them (it depends on `r_b`, `r_k` and `gamma` only), so the sum-check runs once on
//! `X = sum_p gamma^(3p) X_p(r_i[..l_p], .)`, part `p`'s sides being weighed by
//! `gamma^(3p), gamma^(3p+1), gamma^(3p+2)`; the prover sends every part's one or two values and
//! the verifier checks the final claim against their sum weighed the same way.
//!
//! Soundness: the zerocheck's (`3 (6 + k_vars + g_vars)` over `|E| = 2^320`, plus the parts less
//! one for `alpha`), the batching (`3 parts - 1`), the positions sumcheck's (`2 sa`). Hiding: one
//! product of hidden values (`A~ B~`) per part, everything else linear, the values included
//! ([`crate::hidden`]).
//!
//! # Running it as a separate hash-only proof
//!
//! [`ArxCo`] is an ordinary coprocessor of a [`crate::layout::Layout`]: it runs inside a slab
//! proof beside the circuit that uses the hashes, or alone in a slab whose only segment is its own
//! (then the slab's one opening is the hash proof's commitment opening, and a main proof links to
//! it by the committed input and output words). Positions of an instance's words:
//! [`ArxCo::word_position`].

use dsig_binfield::ext::dot;
use dsig_binfield::poly::{WordBitMap, eq_eval, eq_table, transpose64};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::word_ops::prove_mixed_zerocheck_in;

const LABEL_PROGRAM: &[u8] = b"dsig-spine/arx/program";
const LABEL_PARAMS: &[u8] = b"dsig-spine/arx/params";
const LABEL_OUTER: &[u8] = b"dsig-spine/arx/outer";
const LABEL_FINALS: &[u8] = b"dsig-spine/arx/finals";
const LABEL_POSITIONS: &[u8] = b"dsig-spine/arx/positions";
const LABEL_VALUE: &[u8] = b"dsig-spine/arx/value";

const MAGIC: &[u8; 4] = b"ARXP";
const VERSION: u32 = 1;
const BIT_VARS: usize = 6;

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
    /// The zerocheck does not end at `eq * (A B + C)`: some AND relation fails.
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
        let sb = ((bits - (1 << sa)).next_power_of_two().trailing_zeros() as usize).max(BIT_VARS);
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

    fn k_vars(&self) -> usize {
        self.constraints().next_power_of_two().trailing_zeros() as usize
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

    /// Registers from a committed slot (Lean `linOps`): sums from the committed carries.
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

    /// The operand words `(A, B, C)` of every constraint of one committed slot.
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

    /// The slot weights `W` and the constant of `A~ + gamma B~ + gamma^2 C~` at `(r_b, r_k)`:
    /// `A~ + gamma B~ + gamma^2 C~ = sum_pos W[pos] X~(r_i, pos) + const`, `pos` the committed
    /// position `committed_index(k) w + b` of slot word `k`, bit `b`.
    fn slot_weights(&self, eq_b: &[BinExt], eq_k: &[BinExt], gamma: BinExt) -> (Vec<BinExt>, BinExt) {
        let w = self.width;
        debug_assert_eq!(eq_b.len(), w);
        let (sa, sb, sc) = (BinExt::ONE, gamma, gamma * gamma);
        let regs = self.inputs + self.ops.len();
        let mut wr = vec![BinExt::ZERO; regs * w];
        let mut ws = vec![BinExt::ZERO; 1 << self.slot_vars()];
        let mut cst = BinExt::ZERO;
        let adv_at = |a: usize| (self.inputs + a) * w;
        let mut e = vec![BinExt::ZERO; w];
        let mut tmp = vec![BinExt::ZERO; w];
        // Constraint contributions.
        for (n, op) in self.ops.iter().enumerate() {
            let a = self.advice_of[n];
            if a == usize::MAX {
                continue;
            }
            let ek = eq_k[a];
            if ek == BinExt::ZERO {
                continue;
            }
            for b in 0..w {
                e[b] = ek * eq_b[b];
            }
            let pa = adv_at(a);
            match op {
                ArxOp::Add(..) | ArxOp::AddC(..) => {
                    let i = match op {
                        ArxOp::Add(i, j) => {
                            add_scaled(&e, sb, &mut wr[j * w..(j + 1) * w]);
                            *i
                        }
                        ArxOp::AddC(i, c) => {
                            cst ^= sb * const_dot(&e, *c);
                            *i
                        }
                        _ => unreachable!(),
                    };
                    add_scaled(&e, sa, &mut wr[i * w..(i + 1) * w]);
                    // C = c ^ L, and L = c << 1 enters all three sides.
                    add_scaled(&e, sc, &mut ws[pa..pa + w]);
                    let s = sa ^ sb ^ sc;
                    for b in 0..w {
                        tmp[b] = s * e[b];
                    }
                    add_shl1_transpose(&tmp, &mut ws[pa..pa + w]);
                }
                ArxOp::AndX(i, j, _) => {
                    add_scaled(&e, sa, &mut wr[i * w..(i + 1) * w]);
                    add_scaled(&e, sb, &mut wr[j * w..(j + 1) * w]);
                    add_scaled(&e, sc, &mut ws[pa..pa + w]);
                }
                ArxOp::Copy(i) => {
                    add_scaled(&e, sc, &mut ws[pa..pa + w]);
                    add_scaled(&e, sc, &mut wr[i * w..(i + 1) * w]);
                }
                ArxOp::Mul(..) | ArxOp::MulHi(..) => {}
                ArxOp::Lin(..) => unreachable!(),
            }
        }
        let out_at = (self.inputs + self.advice) * w;
        for (q, &o) in self.outputs.iter().enumerate() {
            let ek = eq_k[self.advice + q];
            if ek == BinExt::ZERO {
                continue;
            }
            for b in 0..w {
                e[b] = sc * ek * eq_b[b];
            }
            let p = out_at + q * w;
            ws[p..p + w].iter_mut().zip(&e).for_each(|(x, &v)| *x ^= v);
            wr[o * w..(o + 1) * w].iter_mut().zip(&e).for_each(|(x, &v)| *x ^= v);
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
    pub outer: Vec<Vec<BinExt>>,
    /// `(A~, B~, C~)` of each part at its prefix of the zerocheck point.
    pub finals: Vec<[BinExt; 3]>,
    pub positions: Vec<Vec<BinExt>>,
    /// Per part `X_A~(r_i, rho)`, then `X_B~(r_i, rho[..sb])` when the slot is split.
    pub values: Vec<BinExt>,
}

impl ArxProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.rounds(&self.outer);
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
        let outer = r.rounds()?;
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
        Some(Self { outer, finals, positions, values })
    }

    /// Field elements carried.
    pub(crate) fn field_count(&self) -> Option<usize> {
        if !self.outer.iter().all(|m| m.len() == 3) || !self.positions.iter().all(|m| m.len() == 2) {
            return None;
        }
        Some(3 * self.outer.len() + 3 * self.finals.len() + 2 * self.positions.len() + self.values.len())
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

    /// Row variables of the zerocheck: constraints, then the largest part's groups.
    fn row_vars(&self) -> usize {
        self.program.k_vars() + self.log_instances() - (self.program.per_word() - 1)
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

    /// Write the honest slots of `inputs` (one input list per instance) into the table `words`.
    pub fn fill(&self, layout: &Layout, inputs: &[Vec<u64>], words: &mut [u64]) {
        assert_eq!(inputs.len(), self.instances);
        let slots: Vec<Vec<u64>> = par::map_range(self.instances, 16, |i| self.program.slot(&inputs[i]));
        self.write_slots(layout, words, &slots);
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

    /// The zerocheck's point `tau` and the scalar `alpha` whose powers weigh the parts.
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
        let mut tau = h.draw_challenges(BIT_VARS + self.row_vars() + 1);
        let alpha = tau.pop().expect("one challenge at least");
        Ok((tau, alpha))
    }

    /// Variables of a part's region of the zerocheck: bits, constraints, the part's groups.
    fn region_vars(&self, part: &ArxPart) -> usize {
        BIT_VARS + self.program.k_vars() + part.instances.trailing_zeros() as usize - (self.program.per_word() - 1)
    }

    /// `(r_b, r_k, r_i)` from the zerocheck point, `r_i` the largest part's instance point; a
    /// part of `2^l` instances has the instance point `r_i[..l]`.
    fn split_point(&self, r: &[BinExt]) -> (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>) {
        let kv = self.program.k_vars();
        let r_j = &r[..BIT_VARS];
        let r_k = r[BIT_VARS..BIT_VARS + kv].to_vec();
        let r_g = &r[BIT_VARS + kv..];
        if self.program.width == 64 {
            (r_j.to_vec(), r_k, r_g.to_vec())
        } else {
            let mut r_i = vec![r_j[5]];
            r_i.extend_from_slice(r_g);
            (r_j[..5].to_vec(), r_k, r_i)
        }
    }

    /// The operand words of a part of `instances` runs, rows `k + K g`, from its sub-slot
    /// segments.
    fn operand_tables(&self, instances: usize, seg_a: &[u64], seg_b: &[u64]) -> [Vec<u64>; 3] {
        let p = self.program;
        let kp = 1usize << p.k_vars();
        let groups = instances / p.per_word();
        let rows = kp * groups;
        let mut a = vec![0u64; rows];
        let mut b = vec![0u64; rows];
        let mut c = vec![0u64; rows];
        let per = p.per_word();
        let parts: Vec<Vec<[u64; 3]>> = par::map_range(groups, 4, |g| {
            let mut words = vec![[0u64; 3]; kp];
            let mut ops = vec![[0u64; 3]; p.constraints()];
            for h in 0..per {
                p.operands(&self.read_slot(seg_a, seg_b, g * per + h), &mut ops);
                for (k, o) in ops.iter().enumerate() {
                    for s in 0..3 {
                        words[k][s] |= o[s] << (h * p.width);
                    }
                }
            }
            words
        });
        for (g, words) in parts.into_iter().enumerate() {
            for (k, wd) in words.into_iter().enumerate() {
                a[g * kp + k] = wd[0];
                b[g * kp + k] = wd[1];
                c[g * kp + k] = wd[2];
            }
        }
        [a, b, c]
    }

    /// `X~(r_i, pos)` for every position of a sub-slot of `2^sv` bits: a part's segment folded at
    /// its instance point.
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
        let blocks = n.div_ceil(64);
        let maps: Vec<WordBitMap> = (0..blocks)
            .map(|blk| {
                let mut wts = [BinExt::ZERO; 64];
                for (t, x) in wts.iter_mut().enumerate() {
                    if blk * 64 + t < n {
                        *x = eq_i[blk * 64 + t];
                    }
                }
                WordBitMap::new(&wts)
            })
            .collect();
        let mut out = vec![BinExt::ZERO; slot_bits];
        par::for_each_aligned_chunk_mut(&mut out, 64, 1, |off, chunk| {
            for (qi, part) in chunk.chunks_exact_mut(64).enumerate() {
                let q = off / 64 + qi;
                for (blk, map) in maps.iter().enumerate() {
                    let mut m = [0u64; 64];
                    for (t, x) in m.iter_mut().enumerate() {
                        let i = blk * 64 + t;
                        if i < n {
                            *x = seg[i * slot_words + q];
                        }
                    }
                    if m.iter().all(|&x| x == 0) {
                        continue;
                    }
                    // After the transpose word `b` holds bit `b` of the 64 instances.
                    transpose64(&mut m);
                    for (oct, out8) in part.chunks_exact_mut(8).enumerate() {
                        let words: [u64; 8] = m[8 * oct..8 * oct + 8].try_into().unwrap();
                        let vals = map.eval8(&words);
                        for (o, v) in out8.iter_mut().zip(vals) {
                            *o ^= v;
                        }
                    }
                }
            }
        });
        out
    }

    fn eq_b(&self, r_b: &[BinExt]) -> Vec<BinExt> {
        eq_table(r_b)
    }

    /// The claims of the positions step, per part: sub-slot A at `(rho, r_i)` and, when split,
    /// sub-slot B at `(rho[..sb], r_i)`, `r_i` the part's prefix of the instance point.
    fn claims<V: Clone>(&self, layout: &Layout, rho: &[BinExt], r_i: &[BinExt], values: &[V]) -> Vec<(Vec<BinExt>, V)> {
        let per = 1 + self.program.sub.1.is_some() as usize;
        let mut out = Vec::with_capacity(per * self.parts.len());
        for (part, vals) in self.parts.iter().zip(values.chunks(per)) {
            let r_i = &r_i[..part.instances.trailing_zeros() as usize];
            let a: Vec<BinExt> = rho.iter().chain(r_i).copied().collect();
            out.push((layout.lift(part.seg, &a), vals[0].clone()));
            if let (Some(seg_b), Some(sb)) = (part.seg_b, self.program.sub.1) {
                let b: Vec<BinExt> = rho[..sb].iter().chain(r_i).copied().collect();
                out.push((layout.lift(seg_b, &b), vals[1].clone()));
            }
        }
        out
    }

    /// The scalar of part `p` in the positions step: `gamma^(3p)`, so the parts' sides
    /// `A~, B~, C~` are weighed by successive powers of `gamma`.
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

    /// `W_A~(rho)` and, when split, `W_B~(rho[..sb]) z^2` with `z = prod_{j >= sb} (1 + rho_j)`,
    /// once for each zero-extended factor (`W_B'` and `X_B'`): the weights of
    /// the values in the positions sum-check's final claim.
    fn value_weights(&self, ws: &[BinExt], rho: &[BinExt]) -> Vec<BinExt> {
        let (sa, sb) = self.program.sub;
        match sb {
            None => vec![dot(&ws[..1 << sa], &eq_table(rho))],
            Some(sb) => {
                let wa = dot(&ws[..1 << sa], &eq_table(rho));
                let zero_ext = rho[sb..].iter().fold(BinExt::ONE, |acc, &r| acc * (BinExt::ONE + r));
                let wb = dot(&ws[1 << sa..(1 << sa) + (1 << sb)], &eq_table(&rho[..sb])) * zero_ext * zero_ext;
                vec![wa, wb]
            }
        }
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

/// One implementation for both modes ([`crate::hidden`]): in the hiding mode the round messages,
/// the finals and the values are padded, and `A~ B~` is the one product of hidden values.
impl Coprocessor for ArxCo<'_> {
    type Proof = ArxProof;
    type Error = ArxError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let (sa, sb) = self.program.sub;
        let parts = self.parts.len();
        let values = (1 + sb.is_some() as usize) * parts;
        HiddenShape { sends: 3 * (BIT_VARS + self.row_vars()) + 3 * parts + 2 * sa + values, products: parts }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(ArxProof, Vec<Claim>), ArxError> {
        let (tau, alpha) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let mut phase = crate::slab::PhaseTimer::start();
        let segs_a: Vec<&[u64]> = self.parts.iter().map(|p| table.segment(p.seg)).collect();
        let segs_b: Vec<&[u64]> = self.parts.iter().map(|p| p.seg_b.map_or(&[][..], |s| table.segment(s))).collect();
        let tables =
            self.parts.iter().zip(segs_a.iter().zip(&segs_b)).map(|(p, (a, b))| self.operand_tables(p.instances, a, b)).collect();
        phase.lap("arx: operand words");
        let (outer, r, finals) = prove_mixed_zerocheck_in(&tau, alpha, tables, Vec::new(), LABEL_OUTER, tx);
        phase.lap("arx: zerocheck");
        let finals: Vec<[BinExt; 3]> =
            finals.iter().map(|fin| tx.send(LABEL_FINALS, fin).try_into().expect("three finals sent")).collect();
        let gamma = tx.draw_challenge();
        let (r_b, r_k, r_i) = self.split_point(&r);
        let (mut ws, _) = self.program.slot_weights(&self.eq_b(&r_b), &eq_table(&r_k), gamma);
        let (sa, sb) = self.program.sub;
        let scalars = self.part_scalars(gamma);
        phase.lap("arx: slot weights");
        // Per part its sub-slots folded at its instance point, and their sum over the parts
        // weighed by `scalars`: the one table the positions sum-check runs on.
        let fold = |sv: usize, segs: &[&[u64]]| -> (Vec<Vec<BinExt>>, Vec<BinExt>) {
            let each: Vec<Vec<BinExt>> = self
                .parts
                .iter()
                .zip(segs)
                .map(|(p, s)| self.fold_instances(s, sv, &r_i[..p.instances.trailing_zeros() as usize]))
                .collect();
            let mut sum = each[0].clone();
            for (x, &s) in each.iter().zip(&scalars).skip(1) {
                add_scaled(x, s, &mut sum);
            }
            (each, sum)
        };
        let (xa_each, xa) = fold(sa, &segs_a);
        phase.lap("arx: sub-slot A folded at the instance point");
        let mut positions = Vec::with_capacity(sa);
        let (rho, values): (Vec<BinExt>, Vec<BinExt>) = match sb {
            None => {
                ws.truncate(1 << sa);
                let (rho, _) = dsig_field::sumcheck::prove_product_with(vec![ws, xa], tx.rounds(LABEL_POSITIONS, &mut positions));
                let eq_rho = eq_table(&rho);
                let values = xa_each.iter().map(|x| dot(x, &eq_rho)).collect();
                (rho, values)
            }
            // One sum-check over A's variables of `W_A X_A + W_B' X_B'`, B zero-extended from `sb`
            // to `sa` variables.
            Some(sb) => {
                let (xb_each, mut xb) = fold(sb, &segs_b);
                let mut wb = ws[1 << sa..(1 << sa) + (1 << sb)].to_vec();
                wb.resize(1 << sa, BinExt::ZERO);
                xb.resize(1 << sa, BinExt::ZERO);
                ws.truncate(1 << sa);
                let (rho, _) = dsig_field::sumcheck::prove_multivariate_with(
                    vec![ws, xa, wb, xb],
                    2,
                    |t| t[0] * t[1] + t[2] * t[3],
                    tx.rounds(LABEL_POSITIONS, &mut positions),
                );
                let (eq_a, eq_b) = (eq_table(&rho), eq_table(&rho[..sb]));
                let values = xa_each.iter().zip(&xb_each).flat_map(|(a, b)| [dot(a, &eq_a), dot(b, &eq_b)]).collect();
                (rho, values)
            }
        };
        let sent_values = tx.send(LABEL_VALUE, &values);
        phase.lap("arx: sub-slot B folded, positions sum-check, values");
        let proof = ArxProof { outer, finals, positions, values: sent_values };
        Ok((proof, self.claims(table.layout, &rho, &r_i, &values)))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &ArxProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, ArxError> {
        let (tau, alpha) = self.bind(layout, &mut PublicHeader::new(t))?;
        let vars = BIT_VARS + self.row_vars();
        if proof.finals.len() != self.parts.len() {
            return Err(ArxError::ProofShape);
        }
        let (r, f_outer) = hidden::verify_rounds(a, t, LABEL_OUTER, A::V::from(BinExt::ZERO), &proof.outer, vars, 3)
            .ok_or(ArxError::ProofShape)?;
        // Part `p`'s region is zero beyond its own variables: its gate is weighed by `alpha^p`
        // and `prod_{j >= region_vars} (1 + r_j)`.
        let mut gates = A::V::from(BinExt::ZERO);
        let mut fins = Vec::with_capacity(self.parts.len());
        let mut weight = BinExt::ONE;
        for (part, fin) in self.parts.iter().zip(&proof.finals) {
            let fin = a.recv(t, LABEL_FINALS, fin);
            let gate = a.mul(fin[0].clone(), fin[1].clone()) + fin[2].clone();
            let zero_ext = r[self.region_vars(part)..].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE + x));
            gates = gates + gate * (weight * zero_ext);
            weight *= alpha;
            fins.push(fin);
        }
        if !a.zero(f_outer + gates * eq_eval(&tau, &r)) {
            return Err(ArxError::OuterFinal);
        }
        let gamma = t.challenge_ext();
        let (r_b, r_k, r_i) = self.split_point(&r);
        let (ws, cst) = self.program.slot_weights(&self.eq_b(&r_b), &eq_table(&r_k), gamma);
        let scalars = self.part_scalars(gamma);
        let target = fins.iter().zip(&scalars).fold(A::V::from(BinExt::ZERO), |acc, (fin, &s)| {
            acc + (fin[0].clone() + fin[1].clone() * gamma + fin[2].clone() * (gamma * gamma) + A::V::from(cst)) * s
        });
        let sa = self.program.sub.0;
        let (rho, reduced) =
            hidden::verify_rounds(a, t, LABEL_POSITIONS, target, &proof.positions, sa, 2).ok_or(ArxError::ProofShape)?;
        let weights = self.value_weights(&ws, &rho);
        if proof.values.len() != weights.len() * self.parts.len() {
            return Err(ArxError::ProofShape);
        }
        let values = a.recv(t, LABEL_VALUE, &proof.values);
        let sum = values.chunks(weights.len()).zip(&scalars).fold(reduced, |acc, (vals, &s)| {
            vals.iter().zip(&weights).fold(acc, |acc, (v, &w)| acc + v.clone() * (w * s))
        });
        if !a.zero(sum) {
            return Err(ArxError::PositionsFinal);
        }
        Ok(self.claims(layout, &rho, &r_i, &values))
    }
}

#[cfg(test)]
mod tests;
