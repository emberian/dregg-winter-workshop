// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dovetail in zero knowledge: hashing over the binary tower and integer identities over `Ext5` on
//! one committed bit table, with nothing on the wire that is a function of the table alone.
//!
//! [`crate::keccak_dovetail`] opens its table with [`crate::prover::prove_open_linear`], which
//! publishes the table's Hamming weight, 160 integer projections of it, the values of its rows at
//! the opening point and a folded witness, and its Keccak GKR and lift publish evaluations of the
//! table. Each is a linear function of the committed bits under public coefficients, so a holder
//! who shows one table many times gives a verifier a linear system in it. Here every such value
//! is either never sent or sent under a mask that is committed with the table and used once.
//!
//! # The tape
//!
//! The committed vector is a [`Tape`] of bits: the caller's table, then the masks of every
//! sub-protocol. A field mask is the 61 bits of a uniform element of `F_p` ([`FP_CELL_BITS`]; five
//! of them for `Ext5`), a tower mask the 320 bits of a uniform element of `GF(2^320)`, an integer
//! mask its binary digits. The tape is the witness of one [`crate::lnp_lite`] proof
//! ([`ZkTapeParams`]): a Module-LWE hiding commitment made before any challenge
//! ([`commit_tape`]), and a zero-knowledge proof that the committed vector is short and satisfies
//! one `Ext5`-linear form ([`LinAcc`]) that the sub-protocols below assemble. That proof sends no
//! weight, projection or evaluation of the tape ([`crate::lnp_lite::simulate_lnp_lite`]).
//!
//! # The sub-protocols (each adds its claims to the one [`LinAcc`])
//!
//! * **Bits** ([`bool_prove`]): `sum_x eq(tau, x) b(x) (b(x) - 1) = 0` over the whole tape by a
//!   sum-check whose rounds carry a committed Libra mask (`g(x) = a_0 + sum_i g_i(x_i)`, the degree
//!   of the round in each variable) and whose one evaluation `b(r)` is sent as
//!   `b(r) + z r_0 (1 - r_0)` for a committed `z`. `lnp_lite` bounds the vector's norm, so the
//!   committed coefficients are integers far below `p` and the check makes them `0` or `1`.
//! * **Hashing** ([`hash_prove`]): the Libra-masked Keccak GKR of [`dsig_keccak_gkr::zk`]. Its
//!   masks live in a hiding `ZkPcs` bank, except the two that blind the boundary values, which are
//!   tape cells: the boundary claims and the one bank query on the output mask become linear
//!   claims over `GF(2^320)` on tape bits with public values ([`BinClaim`]).
//! * **The lift** ([`lift_prove`]): the claims, batched by `eta`, say `sum_x G(x) b_x = v` in
//!   `GF(2^320)`: for each of its 320 coordinates the integer `c_j = sum_x G(x)_j b_x` has the
//!   parity `v_j`. The prover sends `c_j + 2 m_j` for a committed 58-bit `m_j` and stops if it
//!   leaves a public window, which makes what is sent uniform on the window's integers of parity
//!   `v_j` whatever `c_j` is; `sum_x G(x)_j b_x + 2 m_j` is a linear form on the tape.
//! * **Gates** ([`gate_prove`]): `sum_g M(g) (A(g) B(g) C(g) - D(g)) = 0` for tables linear in the
//!   tape, masked the same way as the bit check; the caller adds the four masked evaluations as
//!   linear claims.
//!
//! # What is public, and why it says nothing
//!
//! `lnp_lite`'s messages (simulated without the witness in its Module-LWE hybrid), the bank's
//! root and opening (hiding), the masked round messages and masked evaluations of the sum-checks
//! (uniform: each mask coefficient is used by one message), and the lifted integers (uniform on a
//! window). A prover whose masked integer leaves its window stops without sending anything; the
//! probability does not depend on the table ([`MaskRejected`]).

use dsig_binfield::zk_masks::{MaskBank, SparseQuery};
use dsig_binfield::zk_pcs::{self, Query, Weight, ZkCommitment, ZkPcsParams, ZkPcsProof};
use dsig_binfield::{BIN_DIGEST_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, fold};
use dsig_field::rng::XofRng;
use dsig_field::transcript::WordChannel;
use dsig_keccak_gkr::zk::zk_bank_vars;
use dsig_keccak_gkr::{GkrError, Variant, ZkKeccakMasks, ZkKeccakProof, prove_zk, verify_zk, zk_keccak_layout};

use crate::jl::TailError;
use crate::keccak_dovetail::{HashBatch, RecordClaim, perm_inputs, record_claims};
use crate::lnp_lite::{
    LnpError, LnpLiteCrs, LnpLiteProof, LnpLiteShape, LnpPrecommit, LnpSegment, LnpStatement, precommit_lnp_lite,
    prove_lnp_lite_precommitted, verify_lnp_lite,
};
use crate::ring71::{DEG71, Ring71Coeff, Ring71Ntt, SecurityTier};

/// Bits of a tape cell holding an element of `F_p` (`p < 2^61`).
pub const FP_CELL_BITS: usize = 61;
/// Bits of a tape cell holding an element of `Ext5`.
pub const EXT_CELL_BITS: usize = 5 * FP_CELL_BITS;
/// Bits of a tape cell holding an element of `GF(2^320)`.
pub const BIN_CELL_BITS: usize = 320;
/// Bits of one lift mask.
pub const LIFT_MASK_BITS: usize = 58;
/// Coordinates of a tower element over `GF(2)`.
pub const LIFT_COORDS: usize = BIN_CELL_BITS;

/// A masked integer left its public window: the prover sends nothing and starts again with fresh
/// masks. The probability is a public constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskRejected;

// ---------------------------------------------------------------------------------------------
// The tape

/// The committed bit vector: the caller's table, then mask cells in the order they were allocated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tape {
    words: Vec<u64>,
    len: usize,
}

impl Tape {
    /// A tape that starts with `table` (whole words).
    pub fn new(table: &[u64]) -> Self {
        Self { words: table.to_vec(), len: 64 * table.len() }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The bits, 64 a word; bits past [`Self::len`] are zero.
    pub fn words(&self) -> &[u64] {
        &self.words
    }

    /// `bits` more cells, zero; returns the first.
    pub fn alloc(&mut self, bits: usize) -> usize {
        let at = self.len;
        self.len += bits;
        self.words.resize(self.len.div_ceil(64), 0);
        at
    }

    #[inline]
    pub fn bit(&self, x: usize) -> bool {
        (self.words[x >> 6] >> (x & 63)) & 1 == 1
    }

    /// The low `width <= 64` bits of `value` at cells `at ..`.
    pub fn put(&mut self, at: usize, width: usize, value: u64) {
        assert!(width <= 64 && at + width <= self.len);
        for k in 0..width {
            let x = at + k;
            self.words[x >> 6] = (self.words[x >> 6] & !(1 << (x & 63))) | (((value >> k) & 1) << (x & 63));
        }
    }

    /// The integer of the `width <= 64` cells at `at`.
    pub fn get(&self, at: usize, width: usize) -> u64 {
        assert!(width <= 64 && at + width <= self.len);
        (0..width).fold(0u64, |acc, k| acc | ((self.bit(at + k) as u64) << k))
    }

    pub fn put_fp(&mut self, at: usize, v: Fp) {
        self.put(at, FP_CELL_BITS, v.value());
    }

    pub fn put_ext(&mut self, at: usize, v: Ext5) {
        for (c, x) in v.0.into_iter().enumerate() {
            self.put_fp(at + FP_CELL_BITS * c, x);
        }
    }

    pub fn put_bin(&mut self, at: usize, v: BinExt) {
        for (d, w) in v.0.into_iter().enumerate() {
            self.put(at + 64 * d, 64, w.0);
        }
    }

    /// Uniform bits at `bits` new cells; returns the first.
    pub fn alloc_random(&mut self, bits: usize, rng: &mut XofRng) -> usize {
        let at = self.alloc(bits);
        let mut k = 0;
        while k < bits {
            let w = (bits - k).min(64);
            self.put(at + k, w, rng.next_u64());
            k += w;
        }
        at
    }

    /// `n` new `Ext5` cells holding uniform elements; returns the first cell and the elements.
    pub fn alloc_ext(&mut self, n: usize, rng: &mut XofRng) -> (usize, Vec<Ext5>) {
        let at = self.alloc(n * EXT_CELL_BITS);
        let vals: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
        for (k, &v) in vals.iter().enumerate() {
            self.put_ext(at + k * EXT_CELL_BITS, v);
        }
        (at, vals)
    }

    /// 70 bits a ring, the last padded with zeros.
    fn rings(&self, rings: usize) -> Vec<Ring71Coeff> {
        assert!(rings * DEG71 >= self.len);
        par::map_range(rings, 64, |j| {
            let mut r = Ring71Coeff::ZERO;
            for k in 0..DEG71 {
                let x = j * DEG71 + k;
                if x < self.len && self.bit(x) {
                    r.0[k] = Fp::ONE;
                }
            }
            r
        })
    }
}

fn rand_bin(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

// ---------------------------------------------------------------------------------------------
// The linear form

/// One `Ext5`-linear claim on the tape, `sum_x w[x] b_x = rhs`, as the sum of the sub-protocols'
/// claims under coefficients each drew after its own messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinAcc {
    pub w: Vec<Ext5>,
    pub rhs: Ext5,
}

fn ext_basis(c: usize) -> Ext5 {
    let mut e = Ext5::ZERO;
    e.0[c] = Fp::ONE;
    e
}

impl LinAcc {
    pub fn new(len: usize) -> Self {
        Self { w: vec![Ext5::ZERO; len], rhs: Ext5::ZERO }
    }

    /// `coeff` times the integer of the `width` cells at `at`.
    pub fn add_int_cell(&mut self, at: usize, width: usize, coeff: Ext5) {
        let mut p = coeff;
        for slot in &mut self.w[at..at + width] {
            *slot += p;
            p = p + p;
        }
    }

    /// `coeff` times the `F_p` cell at `at`.
    pub fn add_fp_cell(&mut self, at: usize, coeff: Ext5) {
        self.add_int_cell(at, FP_CELL_BITS, coeff);
    }

    /// `coeff` times the `Ext5` cell at `at`.
    pub fn add_ext_cell(&mut self, at: usize, coeff: Ext5) {
        for c in 0..5 {
            self.add_fp_cell(at + FP_CELL_BITS * c, coeff * ext_basis(c));
        }
    }

    /// The form's value on `tape` (the prover's and the tests' check that a claim holds).
    pub fn eval(&self, tape: &Tape) -> Ext5 {
        assert_eq!(self.w.len(), tape.len());
        par::fold_range(
            tape.words().len(),
            256,
            || Ext5::ZERO,
            |mut acc, i| {
                let mut bits = tape.words()[i];
                while bits != 0 {
                    acc += self.w[64 * i + bits.trailing_zeros() as usize];
                    bits &= bits - 1;
                }
                acc
            },
            |a, b| a + b,
        )
    }
}

// ---------------------------------------------------------------------------------------------
// The hidden tape

/// Public parameters of a hidden tape of `bits` cells: an `lnp_lite` instance whose witness is
/// the tape, 70 cells a ring.
pub struct ZkTapeParams {
    pub tier: SecurityTier,
    pub bits: usize,
    pub shape: LnpLiteShape,
    pub crs: LnpLiteCrs,
}

impl ZkTapeParams {
    /// The `lnp_lite` shape of a tape of `bits` cells: one segment of coefficients in `{0, 1}`.
    pub fn shape(tier: SecurityTier, bits: usize) -> Option<LnpLiteShape> {
        let rings = bits.div_ceil(DEG71);
        LnpLiteShape::new(tier, &[LnpSegment { rings, inf: 1 }], (rings * DEG71) as u128)
    }

    pub fn setup(tier: SecurityTier, bits: usize, seed: [u8; 32]) -> Option<Self> {
        let shape = Self::shape(tier, bits)?;
        let crs = LnpLiteCrs::setup(&shape, seed);
        Some(Self { tier, bits, shape, crs })
    }

    fn statement(&self, acc: LinAcc) -> LnpStatement {
        let n = self.shape.s_rings * DEG71;
        assert_eq!(acc.w.len(), self.bits);
        let traces = (0..5)
            .map(|c| {
                let mut w = vec![Fp::ZERO; n];
                for (slot, e) in w.iter_mut().zip(&acc.w) {
                    *slot = e.0[c];
                }
                (w, acc.rhs.0[c])
            })
            .collect();
        LnpStatement { lin: vec![Ring71Ntt::ZERO; self.shape.s_rings], rhs: Ring71Coeff::ZERO, traces }
    }
}

/// The bytes a transcript binds for a tape's commitment.
pub fn tape_root_bytes(u_ts: &[Ring71Coeff]) -> Vec<u8> {
    u_ts.iter().flat_map(|e| e.to_wire_bytes()).collect()
}

/// A committed tape: [`Self::root_bytes`] is bound before the first challenge.
pub struct ZkTapeCommitted {
    s: Vec<Ring71Coeff>,
    pre: LnpPrecommit,
}

impl ZkTapeCommitted {
    pub fn root_bytes(&self) -> Vec<u8> {
        tape_root_bytes(self.pre.u_ts())
    }
}

pub fn commit_tape(params: &ZkTapeParams, tape: &Tape, rng: &mut XofRng) -> Result<ZkTapeCommitted, LnpError> {
    if tape.len() != params.bits {
        return Err(LnpError::Shape);
    }
    let s = tape.rings(params.shape.s_rings);
    let pre = precommit_lnp_lite(&params.crs, &params.shape, &s, rng)?;
    Ok(ZkTapeCommitted { s, pre })
}

/// Prove the form `stmt` returns. `stmt` runs once, after the commitment and `lnp_lite`'s
/// projections are bound in `t`: the sub-protocols run inside it.
pub fn prove_tape(
    params: &ZkTapeParams,
    committed: ZkTapeCommitted,
    t: &mut BinTranscript,
    stmt: impl FnOnce(&mut BinTranscript) -> LinAcc,
    rng: &mut XofRng,
) -> Result<LnpLiteProof, LnpError> {
    let ZkTapeCommitted { s, pre } = committed;
    let (proof, _) =
        prove_lnp_lite_precommitted(&params.crs, &params.shape, t, &s, pre, |t| params.statement(stmt(t)), rng)?;
    Ok(proof)
}

/// Verify [`prove_tape`]. `stmt` replays the sub-protocols' verifiers; `None` from it is a
/// rejection ([`TailError::Shape`]).
pub fn verify_tape(
    params: &ZkTapeParams,
    t: &mut BinTranscript,
    stmt: impl FnOnce(&mut BinTranscript) -> Option<LinAcc>,
    proof: &LnpLiteProof,
) -> Result<(), TailError> {
    verify_lnp_lite(
        &params.crs,
        &params.shape,
        t,
        |t| match stmt(t) {
            Some(acc) if acc.w.len() == params.bits => params.statement(acc),
            _ => LnpStatement { lin: Vec::new(), rhs: Ring71Coeff::ZERO, traces: Vec::new() },
        },
        proof,
    )
}

// ---------------------------------------------------------------------------------------------
// Masked sum-check over `Ext5`

fn pow2(k: usize) -> Fp {
    Fp::TWO.pow(k as u64)
}

/// `p(r)` for the polynomial of degree `evals.len() - 1` with `p(k) = evals[k]`.
fn interp(evals: &[Ext5], r: Ext5) -> Ext5 {
    let d = evals.len() - 1;
    let diffs: Vec<Ext5> = (0..=d).map(|m| r - Ext5::from_u64(m as u64)).collect();
    let mut prefix = vec![Ext5::ONE; d + 2];
    for k in 0..=d {
        prefix[k + 1] = prefix[k] * diffs[k];
    }
    let mut suffix = vec![Ext5::ONE; d + 2];
    for k in (0..=d).rev() {
        suffix[k] = suffix[k + 1] * diffs[k];
    }
    let mut acc = Ext5::ZERO;
    for k in 0..=d {
        let mut den = Fp::ONE;
        for m in 0..=d {
            if m != k {
                den *= Fp::from_i64(k as i64 - m as i64);
            }
        }
        acc += (evals[k] * prefix[k] * suffix[k + 1]).mul_base(den.inverse());
    }
    acc
}

/// `sum_e coeffs[e - 1] x^e`.
fn uni(coeffs: &[Ext5], x: Ext5) -> Ext5 {
    coeffs.iter().rev().fold(Ext5::ZERO, |acc, &c| (acc + c) * x)
}

/// `Ext5` cells of a mask `g(x) = a_0 + sum_i sum_{1 <= e <= degrees[i]} a_{i,e} x_i^e`.
pub fn libra_cells(degrees: &[usize]) -> usize {
    1 + degrees.iter().sum::<usize>()
}

fn libra_offsets(degrees: &[usize]) -> Vec<usize> {
    let mut at = 1;
    degrees
        .iter()
        .map(|&d| {
            let o = at;
            at += d;
            o
        })
        .collect()
}

/// A sum-check whose round `i` polynomial is sent as its values at `0, 2, …, degrees[i]` plus
/// `rho` times the mask's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraProof {
    /// `sum_x g(x)`.
    pub mask_sum: Ext5,
    pub rounds: Vec<Vec<Ext5>>,
}

impl LibraProof {
    pub fn wire_bytes(degrees: &[usize]) -> usize {
        EXT_BYTES * (1 + degrees.iter().sum::<usize>())
    }

    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.mask_sum.to_bytes());
        for e in self.rounds.iter().flatten() {
            out.extend_from_slice(&e.to_bytes());
        }
    }

    pub fn read(input: &mut &[u8], degrees: &[usize]) -> Option<Self> {
        let mask_sum = read_ext(input)?;
        let mut rounds = Vec::with_capacity(degrees.len());
        for &d in degrees {
            rounds.push((0..d).map(|_| read_ext(input)).collect::<Option<Vec<_>>>()?);
        }
        Some(Self { mask_sum, rounds })
    }
}

fn read_ext(input: &mut &[u8]) -> Option<Ext5> {
    let (head, rest) = input.split_at_checked(EXT_BYTES)?;
    *input = rest;
    Ext5::from_canonical_bytes(head)
}

/// What a masked sum-check ends on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraOut {
    pub point: Vec<Ext5>,
    pub rho: Ext5,
    /// `F(point) + rho g(point)`.
    pub last: Ext5,
}

/// The summand of a sum-check, one variable at a time, lowest first.
pub trait RoundOracle {
    /// The round's polynomial at `0, …, degree`; `claim` is its value at `0` plus its value at `1`.
    fn evals(&mut self, degree: usize, claim: Ext5) -> Vec<Ext5>;
    fn bind(&mut self, r: Ext5);
}

/// Prove `sum_x F(x) = claim` under the committed mask `mask` ([`libra_cells`] coefficients).
pub fn libra_prove(
    t: &mut BinTranscript,
    claim: Ext5,
    degrees: &[usize],
    mask: &[Ext5],
    oracle: &mut impl RoundOracle,
) -> (LibraProof, LibraOut) {
    let n = degrees.len();
    assert!(n >= 1 && mask.len() == libra_cells(degrees));
    let offs = libra_offsets(degrees);
    let g1: Vec<Ext5> = (0..n).map(|i| mask[offs[i]..offs[i] + degrees[i]].iter().copied().sum()).collect();
    let mut suf: Ext5 = g1.iter().copied().sum();
    let mask_sum = mask[0].mul_base(pow2(n)) + suf.mul_base(pow2(n - 1));
    t.absorb_field(b"zk-dovetail/libra-sum", &[mask_sum]);
    let rho: Ext5 = WordChannel::challenge(t);
    let mut f_claim = claim;
    let mut pref = mask[0];
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);
    for i in 0..n {
        let d = degrees[i];
        suf -= g1[i];
        let f = oracle.evals(d, f_claim);
        assert_eq!(f.len(), d + 1);
        let rem = n - i - 1;
        let tail = if rem >= 1 { suf.mul_base(pow2(rem - 1)) } else { Ext5::ZERO };
        let coeffs = &mask[offs[i]..offs[i] + d];
        let p: Vec<Ext5> = (0..=d)
            .map(|x| f[x] + rho * ((pref + uni(coeffs, Ext5::from_u64(x as u64))).mul_base(pow2(rem)) + tail))
            .collect();
        let mut msg = Vec::with_capacity(d);
        msg.push(p[0]);
        msg.extend_from_slice(&p[2..]);
        t.absorb_field(b"zk-dovetail/libra-round", &msg);
        let r: Ext5 = WordChannel::challenge(t);
        f_claim = interp(&f, r);
        pref += uni(coeffs, r);
        oracle.bind(r);
        rounds.push(msg);
        point.push(r);
    }
    (LibraProof { mask_sum, rounds }, LibraOut { point, rho, last: f_claim + rho * pref })
}

/// The verifier of [`libra_prove`]: `None` on a malformed proof or a zero `rho`.
pub fn libra_verify(t: &mut BinTranscript, claim: Ext5, degrees: &[usize], proof: &LibraProof) -> Option<LibraOut> {
    if proof.rounds.len() != degrees.len() || proof.rounds.iter().zip(degrees).any(|(m, &d)| m.len() != d || d < 1) {
        return None;
    }
    t.absorb_field(b"zk-dovetail/libra-sum", &[proof.mask_sum]);
    let rho: Ext5 = WordChannel::challenge(t);
    if rho == Ext5::ZERO {
        return None;
    }
    let mut cur = claim + rho * proof.mask_sum;
    let mut point = Vec::with_capacity(degrees.len());
    for msg in &proof.rounds {
        let mut p = Vec::with_capacity(msg.len() + 1);
        p.push(msg[0]);
        p.push(cur - msg[0]);
        p.extend_from_slice(&msg[1..]);
        t.absorb_field(b"zk-dovetail/libra-round", msg);
        let r: Ext5 = WordChannel::challenge(t);
        cur = interp(&p, r);
        point.push(r);
    }
    Some(LibraOut { point, rho, last: cur })
}

/// The two claims a masked sum-check leaves on its mask (cells at `at`): its sum is `mask_sum`
/// and its value at the point is `(last - f_last) / rho`, where `f_last` is the summand at the
/// point as the verifier computes it from the masked evaluations.
pub fn libra_claims(
    acc: &mut LinAcc,
    at: usize,
    degrees: &[usize],
    out: &LibraOut,
    mask_sum: Ext5,
    f_last: Ext5,
    lam: [Ext5; 2],
) {
    let n = degrees.len();
    acc.add_ext_cell(at, lam[0].mul_base(pow2(n)) + lam[1]);
    let half = lam[0].mul_base(pow2(n - 1));
    let mut cell = 1;
    for (i, &d) in degrees.iter().enumerate() {
        let mut pw = Ext5::ONE;
        for _ in 0..d {
            pw *= out.point[i];
            acc.add_ext_cell(at + EXT_CELL_BITS * cell, half + lam[1] * pw);
            cell += 1;
        }
    }
    acc.rhs += lam[0] * mask_sum + lam[1] * (out.last - f_last) * out.rho.inverse();
}

fn eq_point(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    a.iter().zip(b).map(|(&x, &y)| x * y + (Ext5::ONE - x) * (Ext5::ONE - y)).product()
}

// ---------------------------------------------------------------------------------------------
// Every cell is a bit

/// Round degrees of the bit check: the first variable carries the evaluation's mask.
pub fn bool_degrees(vars: usize) -> Vec<usize> {
    (0..vars).map(|i| if i == 0 { 5 } else { 3 }).collect()
}

/// Tape cells the bit check's masks take.
pub fn bool_mask_bits(vars: usize) -> usize {
    (libra_cells(&bool_degrees(vars)) + 1) * EXT_CELL_BITS
}

/// Least `vars` with `2^vars` at least `bits` plus the bit check's own masks.
pub fn bool_vars_for(bits: usize) -> usize {
    let mut v = 1;
    while (1usize << v) < bits + bool_mask_bits(v) {
        v += 1;
    }
    v
}

/// Where the bit check's masks are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoolLayout {
    pub vars: usize,
    pub libra_at: usize,
    pub z_at: usize,
}

impl BoolLayout {
    /// The layout [`bool_alloc`] gives on a tape of `at` cells.
    pub fn at(at: usize, vars: usize) -> Self {
        Self { vars, libra_at: at, z_at: at + libra_cells(&bool_degrees(vars)) * EXT_CELL_BITS }
    }
}

pub struct BoolMasks {
    libra: Vec<Ext5>,
    z: Ext5,
}

/// The bit check's masks, as the last cells of the tape.
pub fn bool_alloc(tape: &mut Tape, rng: &mut XofRng) -> (BoolLayout, BoolMasks) {
    let vars = bool_vars_for(tape.len());
    let layout = BoolLayout::at(tape.len(), vars);
    let (_, libra) = tape.alloc_ext(libra_cells(&bool_degrees(vars)), rng);
    let (_, z) = tape.alloc_ext(1, rng);
    (layout, BoolMasks { libra, z: z[0] })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoolProof {
    pub libra: LibraProof,
    /// `b(r) + z r_0 (1 - r_0)`.
    pub b_hat: Ext5,
}

impl BoolProof {
    pub fn write(&self, out: &mut Vec<u8>) {
        self.libra.write(out);
        out.extend_from_slice(&self.b_hat.to_bytes());
    }

    pub fn read(input: &mut &[u8], vars: usize) -> Option<Self> {
        Some(Self { libra: LibraProof::read(input, &bool_degrees(vars))?, b_hat: read_ext(input)? })
    }
}

struct BoolOracle<'a> {
    words: &'a [u64],
    e: Vec<Ext5>,
    b: Vec<Ext5>,
    z: Ext5,
    first: bool,
}

impl BoolOracle<'_> {
    /// Cells `2 j` and `2 j + 1` as a number in `0..4`.
    #[inline]
    fn pattern(&self, j: usize) -> usize {
        self.words.get(j / 32).map_or(0, |w| ((w >> (2 * (j % 32))) & 3) as usize)
    }
}

impl RoundOracle for BoolOracle<'_> {
    fn evals(&mut self, degree: usize, claim: Ext5) -> Vec<Ext5> {
        let half = self.e.len() / 2;
        if self.first {
            let zero = [Ext5::ZERO; 4];
            let (s0, s1) = par::fold_range(
                half,
                1 << 12,
                || (zero, zero),
                |(mut a, mut b), j| {
                    let pat = self.pattern(j);
                    a[pat] += self.e[2 * j];
                    b[pat] += self.e[2 * j + 1];
                    (a, b)
                },
                |(mut a, mut b), (c, d)| {
                    for k in 0..4 {
                        a[k] += c[k];
                        b[k] += d[k];
                    }
                    (a, b)
                },
            );
            return (0..=degree)
                .map(|x| {
                    let xf = Fp::new(x as u64);
                    let zx = self.z.mul_base(Fp::from_i64(x as i64 * (1 - x as i64)));
                    (0..4).fold(Ext5::ZERO, |acc, pat| {
                        let (b0, b1) = ((pat & 1) as i64, (pat >> 1) as i64);
                        let bv = zx + Fp::from_i64(b0 + x as i64 * (b1 - b0));
                        let ex = s0[pat] + (s1[pat] - s0[pat]).mul_base(xf);
                        acc + bv * (bv - Fp::ONE) * ex
                    })
                })
                .collect();
        }
        let zero = Ext5::ZERO;
        let (f0, f2, f3) = par::fold_range(
            half,
            1 << 10,
            || (zero, zero, zero),
            |(f0, f2, f3), j| {
                let (e0, e1, b0, b1) = (self.e[2 * j], self.e[2 * j + 1], self.b[2 * j], self.b[2 * j + 1]);
                let (de, db) = (e1 - e0, b1 - b0);
                let (e2, b2) = (e1 + de, b1 + db);
                let (e3, b3) = (e2 + de, b2 + db);
                (
                    f0 + e0 * b0 * (b0 - Fp::ONE),
                    f2 + e2 * b2 * (b2 - Fp::ONE),
                    f3 + e3 * b3 * (b3 - Fp::ONE),
                )
            },
            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
        );
        vec![f0, claim - f0, f2, f3]
    }

    fn bind(&mut self, r: Ext5) {
        if self.first {
            let shift = self.z * r * (Ext5::ONE - r);
            let v: [Ext5; 4] = core::array::from_fn(|pat| {
                let (b0, b1) = ((pat & 1) as i64, (pat >> 1) as i64);
                shift + r.mul_base(Fp::from_i64(b1 - b0)) + Fp::from_i64(b0)
            });
            self.b = par::map_range(self.e.len() / 2, 1 << 12, |j| v[self.pattern(j)]);
            self.first = false;
        } else {
            self.b = fold(&self.b, r);
        }
        self.e = fold(&self.e, r);
    }
}

/// `eq(point, x)` times `lam` on the first `len` cells of the form.
fn add_eq_weights(acc: &mut LinAcc, len: usize, point: &[Ext5], lam: Ext5) {
    let eq = eq_table(point);
    par::for_each_chunk_mut(&mut acc.w[..len], 1 << 12, |off, part| {
        for (k, slot) in part.iter_mut().enumerate() {
            *slot += lam * eq[off + k];
        }
    });
}

/// The claims the bit check leaves, from what both sides know.
fn bool_claims(
    t: &mut BinTranscript,
    layout: &BoolLayout,
    len: usize,
    tau: &[Ext5],
    proof: &BoolProof,
    out: &LibraOut,
    acc: &mut LinAcc,
) -> Option<()> {
    t.absorb_field(b"zk-dovetail/bits-eval", &[proof.b_hat]);
    let lam: [Ext5; 3] = core::array::from_fn(|_| WordChannel::challenge(t));
    let kappa = out.point[0] * (Ext5::ONE - out.point[0]);
    if kappa == Ext5::ZERO {
        return None;
    }
    add_eq_weights(acc, len, &out.point, lam[0]);
    acc.add_ext_cell(layout.z_at, lam[0] * kappa);
    acc.rhs += lam[0] * proof.b_hat;
    let f_last = eq_point(tau, &out.point) * proof.b_hat * (proof.b_hat - Fp::ONE);
    libra_claims(acc, layout.libra_at, &bool_degrees(layout.vars), out, proof.libra.mask_sum, f_last, [lam[1], lam[2]]);
    Some(())
}

/// Prove that every cell of `tape` is `0` or `1` (as an element of `F_p`), adding the claims to
/// `acc`. `None` only when a challenge is one of two excluded values.
pub fn bool_prove(
    t: &mut BinTranscript,
    tape: &Tape,
    layout: &BoolLayout,
    masks: &BoolMasks,
    acc: &mut LinAcc,
) -> Option<BoolProof> {
    assert!(tape.len() <= 1 << layout.vars && acc.w.len() == tape.len());
    let tau: Vec<Ext5> = (0..layout.vars).map(|_| WordChannel::challenge(t)).collect();
    let mut oracle = BoolOracle { words: tape.words(), e: eq_table(&tau), b: Vec::new(), z: masks.z, first: true };
    let (libra, out) = libra_prove(t, Ext5::ZERO, &bool_degrees(layout.vars), &masks.libra, &mut oracle);
    let proof = BoolProof { libra, b_hat: oracle.b[0] };
    bool_claims(t, layout, tape.len(), &tau, &proof, &out, acc)?;
    Some(proof)
}

pub fn bool_verify(
    t: &mut BinTranscript,
    len: usize,
    layout: &BoolLayout,
    proof: &BoolProof,
    acc: &mut LinAcc,
) -> Option<()> {
    if len > 1 << layout.vars || acc.w.len() != len {
        return None;
    }
    let tau: Vec<Ext5> = (0..layout.vars).map(|_| WordChannel::challenge(t)).collect();
    let out = libra_verify(t, Ext5::ZERO, &bool_degrees(layout.vars), &proof.libra)?;
    bool_claims(t, layout, len, &tau, proof, &out, acc)
}

// ---------------------------------------------------------------------------------------------
// Cubic gates

/// Round degrees of `sum_g M (A B C - D)`: the first variable carries the four evaluations' masks.
pub fn gate_degrees(vars: usize) -> Vec<usize> {
    (0..vars).map(|i| if i == 0 { 7 } else { 4 }).collect()
}

/// Tape cells the gate check's masks take.
pub fn gate_mask_bits(vars: usize) -> usize {
    (libra_cells(&gate_degrees(vars)) + 4) * EXT_CELL_BITS
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GateLayout {
    pub vars: usize,
    pub libra_at: usize,
    /// Four `Ext5` cells: the masks of `A`, `B`, `C`, `D` at the point.
    pub z_at: usize,
}

impl GateLayout {
    pub fn at(at: usize, vars: usize) -> Self {
        Self { vars, libra_at: at, z_at: at + libra_cells(&gate_degrees(vars)) * EXT_CELL_BITS }
    }
}

pub struct GateMasks {
    libra: Vec<Ext5>,
    z: [Ext5; 4],
}

pub fn gate_alloc(tape: &mut Tape, vars: usize, rng: &mut XofRng) -> (GateLayout, GateMasks) {
    let layout = GateLayout::at(tape.len(), vars);
    let (_, libra) = tape.alloc_ext(libra_cells(&gate_degrees(vars)), rng);
    let (_, z) = tape.alloc_ext(4, rng);
    (layout, GateMasks { libra, z: [z[0], z[1], z[2], z[3]] })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GateProof {
    pub libra: LibraProof,
    /// `T(r) + z_T r_0 (1 - r_0)` for `T = A, B, C, D`.
    pub finals: [Ext5; 4],
}

impl GateProof {
    pub fn write(&self, out: &mut Vec<u8>) {
        self.libra.write(out);
        for e in &self.finals {
            out.extend_from_slice(&e.to_bytes());
        }
    }

    pub fn read(input: &mut &[u8], vars: usize) -> Option<Self> {
        let libra = LibraProof::read(input, &gate_degrees(vars))?;
        Some(Self { libra, finals: [read_ext(input)?, read_ext(input)?, read_ext(input)?, read_ext(input)?] })
    }
}

/// What the gate check ends on: the point, and `r_0 (1 - r_0)`, the factor of each mask in its
/// masked evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GateOut {
    pub libra: LibraOut,
    pub kappa: Ext5,
}

struct GateOracle {
    m: Vec<Ext5>,
    t: [Vec<Ext5>; 4],
    z: [Ext5; 4],
    first: bool,
}

impl RoundOracle for GateOracle {
    fn evals(&mut self, degree: usize, claim: Ext5) -> Vec<Ext5> {
        let half = self.m.len() / 2;
        let pair = |v: &[Ext5], j: usize| (v[2 * j], v[2 * j + 1] - v[2 * j]);
        if self.first {
            let zx: Vec<[Ext5; 4]> = (0..=degree)
                .map(|x| core::array::from_fn(|k| self.z[k].mul_base(Fp::from_i64(x as i64 * (1 - x as i64)))))
                .collect();
            return par::fold_range(
                half,
                1 << 8,
                || vec![Ext5::ZERO; degree + 1],
                |mut f, j| {
                    let (mut m, dm) = pair(&self.m, j);
                    let mut v: [(Ext5, Ext5); 4] = core::array::from_fn(|k| pair(&self.t[k], j));
                    for (x, slot) in f.iter_mut().enumerate() {
                        let [a, b, c, d]: [Ext5; 4] = core::array::from_fn(|k| v[k].0 + zx[x][k]);
                        *slot += m * (a * b * c - d);
                        m += dm;
                        for e in &mut v {
                            e.0 += e.1;
                        }
                    }
                    f
                },
                |mut a, b| {
                    a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                    a
                },
            );
        }
        assert_eq!(degree, 4);
        let zero = Ext5::ZERO;
        let s = par::fold_range(
            half,
            1 << 8,
            || [zero; 4],
            |mut f, j| {
                let (m0, dm) = pair(&self.m, j);
                let v: [(Ext5, Ext5); 4] = core::array::from_fn(|k| pair(&self.t[k], j));
                let at = |x: u64| {
                    let xf = Fp::new(x);
                    let [a, b, c, d]: [Ext5; 4] = core::array::from_fn(|k| v[k].0 + v[k].1.mul_base(xf));
                    (m0 + dm.mul_base(xf)) * (a * b * c - d)
                };
                f[0] += m0 * (v[0].0 * v[1].0 * v[2].0 - v[3].0);
                f[1] += at(2);
                f[2] += at(3);
                f[3] += at(4);
                f
            },
            |mut a, b| {
                a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                a
            },
        );
        vec![s[0], claim - s[0], s[1], s[2], s[3]]
    }

    fn bind(&mut self, r: Ext5) {
        self.m = fold(&self.m, r);
        let kappa = r * (Ext5::ONE - r);
        for (k, tab) in self.t.iter_mut().enumerate() {
            *tab = fold(tab, r);
            if self.first {
                let shift = self.z[k] * kappa;
                tab.iter_mut().for_each(|x| *x += shift);
            }
        }
        self.first = false;
    }
}

/// Prove `sum_g m[g] (a[g] b[g] c[g] - d[g]) = 0` over tables of `2^vars` entries.
pub fn gate_prove(
    t: &mut BinTranscript,
    vars: usize,
    m: Vec<Ext5>,
    tables: [Vec<Ext5>; 4],
    masks: &GateMasks,
) -> (GateProof, GateOut) {
    assert!(m.len() == 1 << vars && tables.iter().all(|v| v.len() == 1 << vars));
    let mut oracle = GateOracle { m, t: tables, z: masks.z, first: true };
    let (libra, out) = libra_prove(t, Ext5::ZERO, &gate_degrees(vars), &masks.libra, &mut oracle);
    let finals = core::array::from_fn(|k| oracle.t[k][0]);
    t.absorb_field(b"zk-dovetail/gate-evals", &finals);
    let kappa = out.point[0] * (Ext5::ONE - out.point[0]);
    (GateProof { libra, finals }, GateOut { libra: out, kappa })
}

pub fn gate_verify(t: &mut BinTranscript, vars: usize, proof: &GateProof) -> Option<GateOut> {
    let out = libra_verify(t, Ext5::ZERO, &gate_degrees(vars), &proof.libra)?;
    t.absorb_field(b"zk-dovetail/gate-evals", &proof.finals);
    let kappa = out.point[0] * (Ext5::ONE - out.point[0]);
    (kappa != Ext5::ZERO).then_some(GateOut { libra: out, kappa })
}

/// The gate check's claims on its own masks: the Libra mask's two (`m_at_point` is `M~` at the
/// point), and `lam_evals[k] kappa z_k`, the mask's part of evaluation `k`'s claim
/// `T_k(r) + kappa z_k = finals[k]`, whose table part the caller adds under the same coefficient.
pub fn gate_claims(
    acc: &mut LinAcc,
    layout: &GateLayout,
    proof: &GateProof,
    out: &GateOut,
    m_at_point: Ext5,
    lam_libra: [Ext5; 2],
    lam_evals: [Ext5; 4],
) {
    let [a, b, c, d] = proof.finals;
    libra_claims(
        acc,
        layout.libra_at,
        &gate_degrees(layout.vars),
        &out.libra,
        proof.libra.mask_sum,
        m_at_point * (a * b * c - d),
        lam_libra,
    );
    for (k, &lam) in lam_evals.iter().enumerate() {
        acc.add_ext_cell(layout.z_at + EXT_CELL_BITS * k, lam * out.kappa);
    }
}

// ---------------------------------------------------------------------------------------------
// Claims over the tower

/// `sum_{t, y} eq(rho, t) g[y] b_(t, y) + sum_cells coeff * cell = value` in `GF(2^320)`: a
/// record-separable claim on the table at the head of the tape, plus tower cells elsewhere on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinClaim {
    pub table: Option<RecordClaim>,
    /// `(first bit of a 320-bit cell, coefficient)`.
    pub cells: Vec<(usize, BinExt)>,
    pub value: BinExt,
}

impl BinClaim {
    /// A claim on the table alone.
    pub fn of_table(claim: RecordClaim) -> Self {
        let value = claim.value;
        Self { table: Some(claim), cells: Vec::new(), value }
    }
}

/// `sum_k eta^k claim_k` as one weight a tape bit and one value.
fn combine_claims(claims: &[BinClaim], eta: BinExt, len: usize) -> (Vec<BinExt>, BinExt) {
    let mut g = vec![BinExt::ZERO; len];
    let mut value = BinExt::ZERO;
    let mut pw = BinExt::ONE;
    for c in claims {
        value += pw * c.value;
        if let Some(rc) = &c.table {
            let cells = rc.g.len();
            let et = dsig_binfield::poly::eq_table(&rc.rho);
            for (t, &e) in et.iter().enumerate() {
                let s = pw * e;
                par::for_each_chunk_mut(&mut g[t * cells..(t + 1) * cells], 1 << 12, |off, part| {
                    for (k, slot) in part.iter_mut().enumerate() {
                        let w = rc.g[off + k];
                        if w != BinExt::ZERO {
                            *slot += s * w;
                        }
                    }
                });
            }
        }
        for &(at, coeff) in &c.cells {
            let s = pw * coeff;
            for (i, slot) in g[at..at + BIN_CELL_BITS].iter_mut().enumerate() {
                *slot += s * BinExt::basis(i);
            }
        }
        pw = pw * eta;
    }
    (g, value)
}

fn claims_fit(claims: &[BinClaim], len: usize) -> bool {
    claims.iter().all(|c| {
        c.table.as_ref().is_none_or(|rc| rc.g.len().checked_shl(rc.rho.len() as u32).is_some_and(|n| n <= len))
            && c.cells.iter().all(|&(at, _)| at + BIN_CELL_BITS <= len)
    })
}

// ---------------------------------------------------------------------------------------------
// Hashing

/// The two masks of the hash phase that are tape cells: `R_top(u_0, u_1) = a + b u_0 + c u_1` on
/// the output boundary value and `R_bot(u_0) = a + b u_0` on the input boundary value.
#[derive(Clone, Debug)]
pub struct HashMasks {
    pub at: usize,
    top: [BinExt; 3],
    bot: [BinExt; 2],
}

/// Tape cells of [`HashMasks`].
pub const HASH_MASK_BITS: usize = 5 * BIN_CELL_BITS;

pub fn hash_alloc(tape: &mut Tape, rng: &mut XofRng) -> HashMasks {
    let at = tape.alloc(HASH_MASK_BITS);
    let vals: [BinExt; 5] = core::array::from_fn(|_| rand_bin(rng));
    for (k, &v) in vals.iter().enumerate() {
        tape.put_bin(at + BIN_CELL_BITS * k, v);
    }
    HashMasks { at, top: [vals[0], vals[1], vals[2]], bot: [vals[3], vals[4]] }
}

/// The masked Keccak GKR of a hash batch and the opening of its mask bank.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkHashProof {
    pub bank: ZkCommitment,
    pub gkr: ZkKeccakProof,
    pub opening: ZkPcsProof,
}

impl ZkHashProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let (gkr, opening) = (self.gkr.to_bytes(), self.opening.to_bytes());
        let mut out = Vec::with_capacity(BIN_DIGEST_BYTES + 8 + gkr.len() + opening.len());
        out.extend_from_slice(&self.bank.root);
        out.extend_from_slice(&(gkr.len() as u32).to_le_bytes());
        out.extend_from_slice(&gkr);
        out.extend_from_slice(&(opening.len() as u32).to_le_bytes());
        out.extend_from_slice(&opening);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (root, rest) = bytes.split_at_checked(BIN_DIGEST_BYTES)?;
        let blob = |rest: &mut &[u8]| {
            let (n, tail) = rest.split_at_checked(4)?;
            let (body, tail) = tail.split_at_checked(u32::from_le_bytes(n.try_into().ok()?) as usize)?;
            *rest = tail;
            Some(body.to_vec())
        };
        let mut rest = rest;
        let gkr = ZkKeccakProof::from_bytes(&blob(&mut rest)?)?;
        let opening = ZkPcsProof::from_bytes(&blob(&mut rest)?)?;
        rest.is_empty().then_some(Self { bank: ZkCommitment { root: root.try_into().ok()? }, gkr, opening })
    }
}

fn hash_boundary(hb: &HashBatch, bound: &[u8], bank: &ZkCommitment, t: &mut BinTranscript) -> Vec<u8> {
    t.absorb_header(b"zk-dovetail/hash-statement", hb.statement);
    t.absorb_digest(b"zk-dovetail/hash-bank", &bank.root);
    let mut out = bound.to_vec();
    out.extend_from_slice(&(hb.records as u64).to_le_bytes());
    out.extend_from_slice(&(hb.rec.perms.len() as u64).to_le_bytes());
    out.extend_from_slice(&bank.root);
    out
}

/// The bank queries of a masked GKR, and its claims on the tape: the output and input boundary
/// values under their masks, and the one query on the output mask.
fn hash_claims(
    hb: &HashBatch,
    mask_at: usize,
    top_slot: usize,
    bottom_slot: usize,
    obl: dsig_keccak_gkr::ZkKeccakObligations,
) -> Result<(Vec<SparseQuery>, Vec<BinClaim>), GkrError> {
    let top = |slot: usize| (top_slot..top_slot + 3).contains(&slot);
    let bottom = |slot: usize| (bottom_slot..bottom_slot + 2).contains(&slot);
    let mut bank = Vec::with_capacity(obl.mask_queries.len());
    let mut on_top = Vec::new();
    for q in obl.mask_queries {
        let n_top = q.terms.iter().filter(|&&(s, _)| top(s)).count();
        if q.terms.iter().any(|&(s, _)| bottom(s)) || (n_top != 0 && n_top != q.terms.len()) {
            return Err(GkrError::ProofShape);
        }
        if n_top == 0 {
            bank.push(q);
        } else {
            on_top.push(q);
        }
    }
    // The output mask is read at the boundary point and at the first layer's point: distinct
    // points leave both values uniform.
    let [q_top] = &on_top[..] else { return Err(GkrError::ProofShape) };
    if (obl.top_point[0], obl.top_point[1]) == obl.top_main_u01 || obl.bottom_kappa == BinExt::ZERO {
        return Err(GkrError::Blinding);
    }
    let [out, inp] = record_claims(
        hb.rec,
        hb.records,
        hb.publics,
        hb.public_outs,
        (&obl.top_point, obl.top_masked),
        (&obl.bottom_point, obl.bottom_masked),
    );
    let cell = |k: usize| mask_at + BIN_CELL_BITS * k;
    let mut out = BinClaim::of_table(out);
    out.cells = vec![(cell(0), BinExt::ONE), (cell(1), obl.top_point[0]), (cell(2), obl.top_point[1])];
    let mut inp = BinClaim::of_table(inp);
    inp.cells = vec![(cell(3), obl.bottom_kappa), (cell(4), obl.bottom_kappa * obl.bottom_point[0])];
    let residual = BinClaim {
        table: None,
        cells: q_top.terms.iter().map(|&(s, c)| (cell(s - top_slot), c)).collect(),
        value: q_top.value,
    };
    Ok((bank, vec![out, inp, residual]))
}

fn bank_queries(queries: &[SparseQuery]) -> Vec<Query<'static>> {
    queries.iter().map(|q| (Weight::sparse(q.terms.iter().copied()), q.value)).collect()
}

/// Prove the permutations of `hb` on `table` (the head of the tape) in zero knowledge. `bound` is
/// what the caller binds of its commitment. Returns the proof and the claims left on the tape.
pub fn hash_prove(
    hb: &HashBatch,
    table: &[u64],
    masks: &HashMasks,
    bound: &[u8],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(ZkHashProof, Vec<BinClaim>), GkrError> {
    if !hb.is_valid() {
        return Err(GkrError::ProofShape);
    }
    let total = hb.rec.instances(hb.records);
    let log_total = total.trailing_zeros() as usize;
    let mut inputs = perm_inputs(hb.rec, hb.records, table, hb.publics);
    inputs.resize(total, [0u64; 25]);

    let mut gkr_masks = ZkKeccakMasks::random(Variant::Keccak24, log_total, || rand_bin(rng));
    gkr_masks.top = masks.top;
    gkr_masks.layers.last_mut().ok_or(GkrError::ProofShape)?.below = masks.bot;
    let mut bank = MaskBank::new();
    let layout = gkr_masks.push_into(&mut bank);
    let bottom_slot = layout.layers.last().ok_or(GkrError::ProofShape)?.below_slot;
    // The bank's copies of the two tape masks are never queried: it holds zeros there.
    bank.values[layout.top_slot..layout.top_slot + 3].fill(BinExt::ZERO);
    bank.values[bottom_slot..bottom_slot + 2].fill(BinExt::ZERO);
    let bank_vars = zk_bank_vars(bank.values.len());
    let pcs = ZkPcsParams::qrom_128(bank_vars).map_err(GkrError::Pcs)?;
    let (commitment, state) = zk_pcs::commit(&pcs, &bank.message(bank_vars), || rand_bin(rng));

    let boundary = hash_boundary(hb, bound, &commitment, t);
    let (_, gkr, obl) = prove_zk(Variant::Keccak24, &boundary, &inputs, &gkr_masks, &layout, t)?;
    let (queries, claims) = hash_claims(hb, masks.at, layout.top_slot, bottom_slot, obl)?;
    let opening = zk_pcs::open_structured(state, &bank_queries(&queries), t).map_err(GkrError::Pcs)?;
    Ok((ZkHashProof { bank: commitment, gkr, opening }, claims))
}

/// Verify [`hash_prove`]; on success the claims the caller discharges on the tape.
pub fn hash_verify(
    hb: &HashBatch,
    mask_at: usize,
    bound: &[u8],
    proof: &ZkHashProof,
    t: &mut BinTranscript,
) -> Result<Vec<BinClaim>, GkrError> {
    if !hb.is_valid() {
        return Err(GkrError::ProofShape);
    }
    let total = hb.rec.instances(hb.records);
    let (layout, slots) = zk_keccak_layout(0, Variant::Keccak24, total.trailing_zeros() as usize);
    let bottom_slot = layout.layers.last().ok_or(GkrError::ProofShape)?.below_slot;
    let bank_vars = zk_bank_vars(slots);
    let pcs = ZkPcsParams::qrom_128(bank_vars).map_err(GkrError::Pcs)?;
    let boundary = hash_boundary(hb, bound, &proof.bank, t);
    let obl = verify_zk(Variant::Keccak24, total, &boundary, &layout, &proof.gkr, t)?;
    let (queries, claims) = hash_claims(hb, mask_at, layout.top_slot, bottom_slot, obl)?;
    zk_pcs::verify_structured(&pcs, &proof.bank, &bank_queries(&queries), &proof.opening, t).map_err(GkrError::Pcs)?;
    Ok(claims)
}

// ---------------------------------------------------------------------------------------------
// The lift

/// Tape cells of the lift's masks.
pub const LIFT_MASK_CELLS: usize = LIFT_COORDS * LIFT_MASK_BITS;

/// Uniform lift masks as new tape cells; returns the first.
pub fn lift_alloc(tape: &mut Tape, rng: &mut XofRng) -> usize {
    tape.alloc_random(LIFT_MASK_CELLS, rng)
}

/// Largest value the prover sends: `c + 2 m` with the mask at its largest and `c` at most the
/// window's floor would overshoot it.
const LIFT_TOP: u64 = (1 << (LIFT_MASK_BITS + 1)) - 2;

/// The form of the lifted claim: `sum_x G(x)_j b_x + 2 m_j = lifted[j]` for every coordinate `j`,
/// batched by powers of `xi`.
fn lift_claims(t: &mut BinTranscript, g: &[BinExt], mask_at: usize, lifted: &[u64], acc: &mut LinAcc) {
    t.absorb_words(b"zk-dovetail/lift", lifted);
    let xi: Ext5 = WordChannel::challenge(t);
    let mut pows = Vec::with_capacity(LIFT_COORDS);
    let mut pw = xi;
    for _ in 0..LIFT_COORDS {
        pows.push(pw);
        pw *= xi;
    }
    // `table[256 q + v]`: the sum of the powers of the set bits of byte `q` with value `v`.
    let mut table = vec![Ext5::ZERO; 256 * (LIFT_COORDS / 8)];
    for q in 0..LIFT_COORDS / 8 {
        for v in 1..256usize {
            table[256 * q + v] = table[256 * q + (v & (v - 1))] + pows[8 * q + v.trailing_zeros() as usize];
        }
    }
    par::for_each_chunk_mut(&mut acc.w[..g.len()], 1 << 10, |off, part| {
        for (k, slot) in part.iter_mut().enumerate() {
            let e = g[off + k];
            if e == BinExt::ZERO {
                continue;
            }
            for (d, w) in e.0.into_iter().enumerate() {
                for (b, byte) in w.0.to_le_bytes().into_iter().enumerate() {
                    if byte != 0 {
                        *slot += table[256 * (8 * d + b) + byte as usize];
                    }
                }
            }
        }
    });
    for (j, &u) in lifted.iter().enumerate() {
        acc.add_int_cell(mask_at + LIFT_MASK_BITS * j, LIFT_MASK_BITS, pows[j] + pows[j]);
        acc.rhs += pows[j].mul_base(Fp::new(u));
    }
}

/// Lift `claims` to `Ext5`: returns the 320 masked integers and adds the form to `acc`.
pub fn lift_prove(
    t: &mut BinTranscript,
    tape: &Tape,
    claims: &[BinClaim],
    mask_at: usize,
    acc: &mut LinAcc,
) -> Result<Vec<u64>, MaskRejected> {
    assert!(claims_fit(claims, tape.len()) && acc.w.len() == tape.len());
    let eta = t.challenge_ext();
    let (g, _) = combine_claims(claims, eta, tape.len());
    let counts = par::fold_range(
        tape.words().len(),
        64,
        || vec![0u64; LIFT_COORDS],
        |mut c, i| {
            let mut bits = tape.words()[i];
            while bits != 0 {
                let e = g[64 * i + bits.trailing_zeros() as usize];
                bits &= bits - 1;
                for (d, w) in e.0.into_iter().enumerate() {
                    let mut w = w.0;
                    while w != 0 {
                        c[64 * d + w.trailing_zeros() as usize] += 1;
                        w &= w - 1;
                    }
                }
            }
            c
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
            a
        },
    );
    let floor = tape.len() as u64;
    let lifted: Vec<u64> =
        (0..LIFT_COORDS).map(|j| counts[j] + 2 * tape.get(mask_at + LIFT_MASK_BITS * j, LIFT_MASK_BITS)).collect();
    if lifted.iter().any(|&u| u < floor || u > LIFT_TOP) {
        return Err(MaskRejected);
    }
    lift_claims(t, &g, mask_at, &lifted, acc);
    Ok(lifted)
}

/// Verify the lifted integers against `claims`: their window, their parities, and the form.
pub fn lift_verify(
    t: &mut BinTranscript,
    len: usize,
    claims: &[BinClaim],
    mask_at: usize,
    lifted: &[u64],
    acc: &mut LinAcc,
) -> Option<()> {
    if lifted.len() != LIFT_COORDS || acc.w.len() != len || !claims_fit(claims, len) || mask_at + LIFT_MASK_CELLS > len {
        return None;
    }
    let eta = t.challenge_ext();
    let (g, value) = combine_claims(claims, eta, len);
    let ok = lifted.iter().enumerate().all(|(j, &u)| u >= len as u64 && u <= LIFT_TOP && u & 1 == value.bit(j));
    if !ok {
        return None;
    }
    lift_claims(t, &g, mask_at, lifted, acc);
    Some(())
}

pub fn write_lift(lifted: &[u64], out: &mut Vec<u8>) {
    for &u in lifted {
        out.extend_from_slice(&u.to_le_bytes());
    }
}

pub fn read_lift(input: &mut &[u8]) -> Option<Vec<u64>> {
    let (head, rest) = input.split_at_checked(8 * LIFT_COORDS)?;
    *input = rest;
    Some(head.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak_dovetail::{PermSlots, RecordLayout};
    use dsig_field::keccak::{State, keccak_f};
    use dsig_keccak_gkr::STATE_BITS;

    fn rng(seed: u8) -> XofRng {
        XofRng::from_seed([seed; 32])
    }

    fn random_tape(words: usize, seed: u8) -> Tape {
        let mut r = rng(seed);
        Tape::new(&(0..words).map(|_| r.next_u64()).collect::<Vec<_>>())
    }

    #[test]
    fn interpolation_is_the_polynomial() {
        let mut r = rng(1);
        for d in 1..=7usize {
            let coeffs: Vec<Ext5> = (0..=d).map(|_| r.ext5()).collect();
            let at = |x: Ext5| coeffs.iter().rev().fold(Ext5::ZERO, |acc, &c| acc * x + c);
            let evals: Vec<Ext5> = (0..=d).map(|k| at(Ext5::from_u64(k as u64))).collect();
            let x = r.ext5();
            assert_eq!(interp(&evals, x), at(x));
            assert_eq!(interp(&evals, Ext5::from_u64(2.min(d) as u64)), evals[2.min(d)]);
        }
    }

    #[test]
    fn bit_check_holds_on_bits_and_binds_its_messages() {
        let mut tape = random_tape(40, 2);
        let (layout, masks) = bool_alloc(&mut tape, &mut rng(3));
        assert_eq!(tape.len(), 64 * 40 + bool_mask_bits(layout.vars));
        let run = || BinTranscript::new(b"zk-dovetail/test-bits");
        let mut acc = LinAcc::new(tape.len());
        let proof = bool_prove(&mut run(), &tape, &layout, &masks, &mut acc).unwrap();
        assert_eq!(acc.eval(&tape), acc.rhs);

        let mut bytes = Vec::new();
        proof.write(&mut bytes);
        assert_eq!(BoolProof::read(&mut &bytes[..], layout.vars).unwrap(), proof);

        let check = |p: &BoolProof| {
            let mut acc = LinAcc::new(tape.len());
            bool_verify(&mut run(), tape.len(), &layout, p, &mut acc).map(|()| acc.eval(&tape) == acc.rhs)
        };
        assert_eq!(check(&proof), Some(true));
        let mut bad = proof.clone();
        bad.b_hat += Ext5::ONE;
        assert_ne!(check(&bad), Some(true));
        let mut bad = proof.clone();
        bad.libra.rounds[3][1] += Ext5::ONE;
        assert_ne!(check(&bad), Some(true));
        let mut bad = proof.clone();
        bad.libra.mask_sum += Ext5::ONE;
        assert_ne!(check(&bad), Some(true));
    }

    #[test]
    fn gate_check_holds_and_binds_its_messages() {
        let vars = 6;
        let mut r = rng(4);
        let n = 1usize << vars;
        let [a, b, c]: [Vec<Ext5>; 3] = core::array::from_fn(|_| (0..n).map(|_| r.ext5()).collect());
        let d: Vec<Ext5> = (0..n).map(|g| a[g] * b[g] * c[g]).collect();
        let m: Vec<Ext5> = (0..n).map(|_| r.ext5()).collect();
        let mut tape = Tape::new(&[]);
        let (layout, masks) = gate_alloc(&mut tape, vars, &mut r);
        let run = || BinTranscript::new(b"zk-dovetail/test-gates");
        let (proof, out) = gate_prove(&mut run(), vars, m.clone(), [a.clone(), b.clone(), c.clone(), d.clone()], &masks);
        let tables = [&a, &b, &c, &d];
        let check = |p: &GateProof| {
            let out = gate_verify(&mut run(), vars, p)?;
            let mut acc = LinAcc::new(tape.len());
            let lam: [Ext5; 6] = core::array::from_fn(|k| Ext5::from_u64(3 + k as u64));
            gate_claims(
                &mut acc,
                &layout,
                p,
                &out,
                dsig_field::poly::mle_eval(&m, &out.libra.point),
                [lam[0], lam[1]],
                [lam[2], lam[3], lam[4], lam[5]],
            );
            // The table parts of the four evaluation claims, which a caller adds as tape weights.
            let table_part: Ext5 = (0..4)
                .map(|k| lam[2 + k] * (p.finals[k] - dsig_field::poly::mle_eval(tables[k], &out.libra.point)))
                .sum();
            Some(acc.eval(&tape) == acc.rhs + table_part)
        };
        assert_eq!(gate_verify(&mut run(), vars, &proof).unwrap(), out);
        assert_eq!(check(&proof), Some(true));
        let mut bad = proof.clone();
        bad.finals[1] += Ext5::ONE;
        assert_ne!(check(&bad), Some(true));
        let mut bad = proof.clone();
        bad.libra.rounds[0][4] += Ext5::ONE;
        assert_ne!(check(&bad), Some(true));

        // A gate that does not hold has no accepting proof from the honest prover.
        let mut d_bad = d.clone();
        d_bad[5] += Ext5::ONE;
        let (p_bad, _) = gate_prove(&mut run(), vars, m.clone(), [a.clone(), b.clone(), c.clone(), d_bad.clone()], &masks);
        let tables = [&a, &b, &c, &d_bad];
        let out = gate_verify(&mut run(), vars, &p_bad).unwrap();
        let mut acc = LinAcc::new(tape.len());
        let one = Ext5::ONE;
        gate_claims(&mut acc, &layout, &p_bad, &out, dsig_field::poly::mle_eval(&m, &out.libra.point), [one, one], [one; 4]);
        let table_part: Ext5 =
            (0..4).map(|k| p_bad.finals[k] - dsig_field::poly::mle_eval(tables[k], &out.libra.point)).sum();
        assert_ne!(acc.eval(&tape), acc.rhs + table_part);
    }

    const TABLE_BITS: usize = 1 << 13;

    /// Two chained permutations a record: the first reads 1,600 cells XOR a public state, the
    /// second the first's output; both outputs are stored.
    fn chain_layout() -> RecordLayout {
        let perm = |k: usize| {
            let in_cells = (0..STATE_BITS).map(|j| vec![(STATE_BITS * k + j) as u32]).collect();
            PermSlots::stored((STATE_BITS * (k + 1)) as u32, in_cells)
        };
        RecordLayout { record_vars: 13, perms: vec![perm(0), perm(1)] }
    }

    fn chain_table(public: &State, seed: u8) -> Vec<u64> {
        let mut r = rng(seed);
        let mut bits = vec![0u64; TABLE_BITS / 64];
        let mut state = *public;
        for j in 0..STATE_BITS {
            let b = r.next_u64() & 1;
            bits[j >> 6] |= b << (j & 63);
            state[j / 64] ^= b << (j % 64);
        }
        for k in 1..=2 {
            keccak_f(&mut state);
            for j in 0..STATE_BITS {
                let x = STATE_BITS * k + j;
                bits[x >> 6] |= ((state[j / 64] >> (j % 64)) & 1) << (x & 63);
            }
        }
        bits
    }

    struct Hidden {
        lifted: Vec<u64>,
        hash: ZkHashProof,
        bits: BoolProof,
        tape: LnpLiteProof,
    }

    /// The whole composition on a two-permutation table: commit, hash, lift, bit check, tape proof.
    fn prove_hidden(
        params: &ZkTapeParams,
        rec: &RecordLayout,
        public: &State,
        table: &[u64],
        seed: u8,
    ) -> Result<Hidden, MaskRejected> {
        let mut r = rng(seed);
        let mut tape = Tape::new(table);
        let hash_masks = hash_alloc(&mut tape, &mut r);
        let lift_at = lift_alloc(&mut tape, &mut r);
        let (layout, bool_masks) = bool_alloc(&mut tape, &mut r);
        let committed = commit_tape(params, &tape, &mut r).unwrap();
        let root = committed.root_bytes();
        let mut t = BinTranscript::new(b"zk-dovetail/test-hidden");
        t.absorb_header(b"root", &root);
        let (publics, outs) = ([*public, [0u64; 25]], [[0u64; 25]; 2]);
        let hb = HashBatch { rec, records: 1, publics: &publics, public_outs: &outs, statement: b"a chain of two" };
        let mut parts = None;
        let mut sub_rng = rng(seed.wrapping_add(100));
        let tape_proof = prove_tape(
            params,
            committed,
            &mut t,
            |t| {
                let mut acc = LinAcc::new(tape.len());
                let (hash, claims) = hash_prove(&hb, table, &hash_masks, &root, &mut sub_rng, t).unwrap();
                match lift_prove(t, &tape, &claims, lift_at, &mut acc) {
                    Ok(lifted) => {
                        let bits = bool_prove(t, &tape, &layout, &bool_masks, &mut acc).unwrap();
                        assert_eq!(acc.eval(&tape), acc.rhs);
                        parts = Some((lifted, hash, bits));
                    }
                    Err(MaskRejected) => acc = LinAcc::new(tape.len()),
                }
                acc
            },
            &mut r,
        )
        .unwrap();
        let (lifted, hash, bits) = parts.ok_or(MaskRejected)?;
        Ok(Hidden { lifted, hash, bits, tape: tape_proof })
    }

    fn verify_hidden(params: &ZkTapeParams, rec: &RecordLayout, public: &State, p: &Hidden) -> bool {
        let root = tape_root_bytes(&p.tape.u_ts);
        let mut t = BinTranscript::new(b"zk-dovetail/test-hidden");
        t.absorb_header(b"root", &root);
        let (publics, outs) = ([*public, [0u64; 25]], [[0u64; 25]; 2]);
        let hb = HashBatch { rec, records: 1, publics: &publics, public_outs: &outs, statement: b"a chain of two" };
        let len = params.bits;
        let (mask_at, lift_at) = (TABLE_BITS, TABLE_BITS + HASH_MASK_BITS);
        let layout = BoolLayout::at(lift_at + LIFT_MASK_CELLS, bool_vars_for(lift_at + LIFT_MASK_CELLS));
        verify_tape(
            params,
            &mut t,
            |t| {
                let mut acc = LinAcc::new(len);
                let claims = hash_verify(&hb, mask_at, &root, &p.hash, t).ok()?;
                lift_verify(t, len, &claims, lift_at, &p.lifted, &mut acc)?;
                bool_verify(t, len, &layout, &p.bits, &mut acc)?;
                Some(acc)
            },
            &p.tape,
        )
        .is_ok()
    }

    fn hidden_bits() -> usize {
        let before = TABLE_BITS + HASH_MASK_BITS + LIFT_MASK_CELLS;
        before + bool_mask_bits(bool_vars_for(before))
    }

    #[test]
    fn hidden_hash_table_proves_and_rejects_every_tamper() {
        let rec = chain_layout();
        let public: State = core::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i as u64 + 1));
        let params = ZkTapeParams::setup(SecurityTier::Everyday80, hidden_bits(), [7; 32]).unwrap();
        let table = chain_table(&public, 11);
        let started = std::time::Instant::now();
        let proof = prove_hidden(&params, &rec, &public, &table, 21).unwrap();
        let took = started.elapsed();
        assert!(verify_hidden(&params, &rec, &public, &proof));
        let bytes = proof.hash.to_bytes();
        assert_eq!(ZkHashProof::from_bytes(&bytes).unwrap(), proof.hash);
        println!(
            "hidden two-permutation table: {} tape bits, {} rings, proved in {took:?}; hash {} B, tape {} B",
            params.bits,
            params.shape.s_rings,
            bytes.len(),
            proof.tape.to_bytes(&params.shape).len(),
        );

        // Another public input state is another statement.
        let mut other = public;
        other[3] ^= 1;
        assert!(!verify_hidden(&params, &rec, &other, &proof));
        // Every part of the proof is bound.
        let mut bad = Hidden { lifted: proof.lifted.clone(), hash: proof.hash.clone(), bits: proof.bits.clone(), tape: proof.tape.clone() };
        bad.lifted[17] ^= 2;
        assert!(!verify_hidden(&params, &rec, &public, &bad));
        bad.lifted[17] ^= 3;
        assert!(!verify_hidden(&params, &rec, &public, &bad));
        bad.lifted = proof.lifted.clone();
        bad.bits.b_hat += Ext5::ONE;
        assert!(!verify_hidden(&params, &rec, &public, &bad));
        bad.bits = proof.bits.clone();
        bad.hash.gkr.top_masked += BinExt::ONE;
        assert!(!verify_hidden(&params, &rec, &public, &bad));
        bad.hash = proof.hash.clone();
        bad.tape.v0[0] ^= 1;
        assert!(!verify_hidden(&params, &rec, &public, &bad));

        // A table whose output is not the permutation of its input has no proof.
        let mut wrong = table.clone();
        wrong[30] ^= 1 << 9;
        let forged = prove_hidden(&params, &rec, &public, &wrong, 22);
        assert!(forged.is_ok_and(|p| !verify_hidden(&params, &rec, &public, &p)));
    }

    #[test]
    fn two_showings_of_one_table_share_no_message() {
        let rec = chain_layout();
        let public: State = [5; 25];
        let params = ZkTapeParams::setup(SecurityTier::Everyday80, hidden_bits(), [7; 32]).unwrap();
        let table = chain_table(&public, 12);
        let a = prove_hidden(&params, &rec, &public, &table, 31).unwrap();
        let b = prove_hidden(&params, &rec, &public, &table, 32).unwrap();
        assert!(verify_hidden(&params, &rec, &public, &a) && verify_hidden(&params, &rec, &public, &b));
        assert_ne!(tape_root_bytes(&a.tape.u_ts), tape_root_bytes(&b.tape.u_ts));
        assert_ne!(a.hash.bank, b.hash.bank);
        assert_ne!(a.hash.gkr.top_masked, b.hash.gkr.top_masked);
        assert!(a.lifted.iter().zip(&b.lifted).all(|(x, y)| x != y));
        assert_ne!(a.bits.b_hat, b.bits.b_hat);
        assert!(a.bits.libra.rounds.iter().flatten().zip(b.bits.libra.rounds.iter().flatten()).all(|(x, y)| x != y));
        // The lifted integers fill their window: the top bits of 640 of them are balanced.
        let high = a.lifted.iter().chain(&b.lifted).filter(|&&u| u >> LIFT_MASK_BITS == 1).count();
        assert!((240..=400).contains(&high), "{high} of 640 lifted integers in the upper half");
    }
}
