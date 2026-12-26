// SPDX-License-Identifier: AGPL-3.0-or-later
//! The batched Keccak GKR of `dsig-keccak-gkr` discharged on one `OuterLab71` bit table through the
//! Dovetail lift ([`crate::dovetail_lift`]), so hashing and integer claims share one commitment and
//! one `FastBool` opening. Feature `keccak`.
//!
//! # The committed hash table
//!
//! `B = 2^b` records, each `2^RECORD_VARS` cells of the hash region (record `t` at cells
//! `[t 2^n, (t + 1) 2^n)`, `n` = [`RecordLayout::record_vars`]). A record runs `K` permutations
//! ([`PermSlots`]): permutation `k` writes output bit `j` to a record cell or leaves it public (a
//! digest the statement carries, [`PermSlots::out_cells`]), and its input bit `j` is the XOR of a
//! few record cells ([`PermSlots::in_cells`]) and a public bit (the caller's per-record public
//! input state). No input state and no round state is committed:
//! the sponge chaining, absorbed witness blocks and public message bytes are the input map.
//!
//! # The protocol (one [`BinTranscript`])
//!
//! 1. The `OuterLab71` root is bound, then the GKR of `dsig_keccak_gkr` runs on the `K · B`
//!    permutations (instance `i = k B + t`, padded to `2^(b + κ)` with permutations of the zero
//!    state; `κ = ⌈log₂ K⌉`) and ends with the output claim at `r_top` and the input claim at
//!    `r_bot` on the zero-padded boundary tables.
//! 2. Each is a **record-separable** linear claim on the hash table `H(y, t)`:
//!    `Σ_{y,t} eq(ρ, t) G(y) H(y, t) = θ` ([`RecordClaim`]): `ρ` is the claim point's record
//!    coordinates, `G` scatters `eq(row) eq(k)` onto the cells ([`record_claims`]), and `θ` is the
//!    claimed value minus the pad permutations' outputs and the public input bits.
//! 3. [`reduce_prove`] / [`reduce_verify`] bring the claims to one point: a `b`-round sum-check
//!    over the records of `Σ_j λ^j eq(ρ_j, t) A_j(t)` (`A_j(t) = Σ_y G_j(y) H(y, t)`), the values
//!    `A_j~(τ)`, then an `n`-round sum-check over the cells of `Σ_y (Σ_j γ^j G_j)(y) H~(y, τ)`,
//!    ending at `H~(y*, τ) = v_h`. Rounds are degree 2 and send two elements each.
//! 4. `(r_H, v_h) = ((y*, τ), v_h)` is a claim over the 320-bit tower; [`TowerHash`] reads it in
//!    the polynomial basis `GF(2)[X] / (φ)`, `φ` the minimal polynomial of the tower's
//!    generator ([`PolyBasis`]), and the Dovetail lift ([`crate::dovetail_lift`])
//!    turns it into one linear claim over `Ext5` in the same opening as the integer words.
//!
//! Lean: `Dsig.Crypto.BinaryGkrDovetail` (claim reduction, transport along the isomorphism, the
//! composition with `Dsig.Crypto.DovetailBitLift.lift_sound`).

use std::sync::OnceLock;

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::keccak::{State, keccak_f};
use dsig_field::par;
use dsig_field::poly::{eq_table, mle_eval};
pub use dsig_keccak_gkr::{GkrError, GkrProof};
use dsig_keccak_gkr::{ROW_VARS, STATE_BITS, Variant, prove_padded, verify};

use crate::commit::{OuterLab71Commitment, OuterLab71ProverState};
use crate::dovetail_lift::{self, DovetailLayout, DovetailProof, DovetailStatement, DovetailVerifyError, HashField};
use crate::jl::ProveError;
use crate::params::OuterLab71Params;

// ---------------------------------------------------------------------------------------------
// The 320-bit tower in a polynomial basis

const TOWER_WORDS: usize = 5;
const TOWER_BITS: usize = 64 * TOWER_WORDS;

/// `GF(2^320)` of `dsig-binfield` (`BinExt = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`) as
/// `GF(2)[X] / (φ)`: `θ` = [`ChallengeField::GENERATOR`] has order `2^320 - 1`, so it lies in no
/// proper subfield and its minimal polynomial `φ` has degree 320. `ψ(Σ c_i θ^i) = Σ c_i X^i` is a
/// ring isomorphism `BinExt → GF(2)[X] / (φ)`; this is `M^{-1}` for the matrix `M` of columns
/// `θ^0, …, θ^319` in `BinExt`'s bit basis (bit `64 d + j`: bit `j` of word `d`).
pub struct PolyBasis {
    /// `φ - X^320 = Σ_{i < 320} a_i X^i` with `θ^320 = Σ a_i θ^i`.
    phi_low: [u64; TOWER_WORDS],
    /// `psi[8 q + v]`-style byte tables: `table[256 q + v] = ψ(Σ_{bits t of v} e_(8 q + t))`.
    table: Vec<[u64; TOWER_WORDS]>,
}

fn ext_words(e: BinExt) -> [u64; TOWER_WORDS] {
    core::array::from_fn(|i| e.0[i].0)
}

#[inline]
fn get_bit(v: &[u64], k: usize) -> bool {
    (v[k / 64] >> (k % 64)) & 1 == 1
}

impl PolyBasis {
    fn build() -> Self {
        let theta = <BinExt as ChallengeField>::GENERATOR;
        let mut cols = Vec::with_capacity(TOWER_BITS + 1);
        let mut pw = BinExt::ONE;
        for _ in 0..=TOWER_BITS {
            cols.push(ext_words(pw));
            pw = pw * theta;
        }
        // Gauss-Jordan on `[M | I]`, row `k`: bit `i` of the left half is bit `k` of `θ^i`.
        let mut rows: Vec<[u64; 2 * TOWER_WORDS]> = (0..TOWER_BITS)
            .map(|k| {
                let mut r = [0u64; 2 * TOWER_WORDS];
                for (i, c) in cols[..TOWER_BITS].iter().enumerate() {
                    if get_bit(c, k) {
                        r[i / 64] |= 1 << (i % 64);
                    }
                }
                r[TOWER_WORDS + k / 64] |= 1 << (k % 64);
                r
            })
            .collect();
        for col in 0..TOWER_BITS {
            let piv = (col..TOWER_BITS)
                .find(|&r| get_bit(&rows[r], col))
                .expect("θ^0 … θ^319 are independent: θ generates GF(2^320)");
            rows.swap(col, piv);
            let p = rows[col];
            for (r, row) in rows.iter_mut().enumerate() {
                if r != col && get_bit(row, col) {
                    for (a, b) in row.iter_mut().zip(p.iter()) {
                        *a ^= b;
                    }
                }
            }
        }
        // Row `i` of the right half is row `i` of `M^{-1}`; column `k` is `ψ(e_k)`.
        let psi_basis: Vec<[u64; TOWER_WORDS]> = (0..TOWER_BITS)
            .map(|k| {
                let mut c = [0u64; TOWER_WORDS];
                for (i, row) in rows.iter().enumerate() {
                    if get_bit(&row[TOWER_WORDS..], k) {
                        c[i / 64] |= 1 << (i % 64);
                    }
                }
                c
            })
            .collect();
        let apply = |v: &[u64; TOWER_WORDS]| {
            let mut out = [0u64; TOWER_WORDS];
            for (k, col) in psi_basis.iter().enumerate() {
                if get_bit(v, k) {
                    for (o, c) in out.iter_mut().zip(col) {
                        *o ^= c;
                    }
                }
            }
            out
        };
        let phi_low = apply(&cols[TOWER_BITS]);
        let mut table = vec![[0u64; TOWER_WORDS]; 256 * (TOWER_BITS / 8)];
        for q in 0..TOWER_BITS / 8 {
            for v in 1..256usize {
                let prev = table[256 * q + (v & (v - 1))];
                let col = &psi_basis[8 * q + v.trailing_zeros() as usize];
                table[256 * q + v] = core::array::from_fn(|w| prev[w] ^ col[w]);
            }
        }
        Self { phi_low, table }
    }

    /// The basis of the process.
    pub fn get() -> &'static Self {
        static BASIS: OnceLock<PolyBasis> = OnceLock::new();
        BASIS.get_or_init(Self::build)
    }

    /// `φ - X^320`.
    pub fn phi_low(&self) -> &[u64; TOWER_WORDS] {
        &self.phi_low
    }

    /// `ψ(e)`: the coefficient vector of `e` over `GF(2)[X] / (φ)`.
    pub fn to_poly(&self, e: BinExt) -> [u64; TOWER_WORDS] {
        let mut out = [0u64; TOWER_WORDS];
        for (w, word) in ext_words(e).into_iter().enumerate() {
            for (j, byte) in word.to_le_bytes().into_iter().enumerate() {
                let t = &self.table[256 * (8 * w + j) + byte as usize];
                for (o, x) in out.iter_mut().zip(t) {
                    *o ^= x;
                }
            }
        }
        out
    }
}

/// A [`BinExt`] claim read through [`PolyBasis`]: the [`HashField`] of the lift at `d = 320`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TowerHash(pub BinExt);

impl HashField for TowerHash {
    const WORDS: usize = TOWER_WORDS;
    const ZERO: Self = Self(BinExt::ZERO);
    const ONE: Self = Self(BinExt::ONE);

    #[inline]
    fn add(self, o: Self) -> Self {
        Self(self.0 + o.0)
    }

    #[inline]
    fn mul(self, o: Self) -> Self {
        Self(self.0 * o.0)
    }

    fn phi_low() -> &'static [u64] {
        PolyBasis::get().phi_low()
    }

    fn poly_words(self, out: &mut [u64]) {
        out.copy_from_slice(&PolyBasis::get().to_poly(self.0));
    }

    fn encode(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_bytes());
    }

    fn eq_table(r: &[Self]) -> Vec<Self> {
        let r: Vec<BinExt> = r.iter().map(|x| x.0).collect();
        eq_table(&r).into_iter().map(Self).collect()
    }
}

// ---------------------------------------------------------------------------------------------
// Record layout

/// One permutation of a record: where its output is written and what its input reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermSlots {
    /// Output bit `j < 1600` is record cell `out_cells[j]`, or the public output bit `j` when
    /// `None` (a digest the statement carries).
    pub out_cells: Vec<Option<u32>>,
    /// Input bit `j < 1600` is the XOR of these record cells and the public input bit `j`.
    pub in_cells: Vec<Vec<u32>>,
}

impl PermSlots {
    /// The whole output stored at cells `out_at ..`.
    pub fn stored(out_at: u32, in_cells: Vec<Vec<u32>>) -> Self {
        Self { out_cells: (0..STATE_BITS as u32).map(|j| Some(out_at + j)).collect(), in_cells }
    }
}

/// The permutations of one record and the record's size.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordLayout {
    /// `n`: a record is `2^n` cells of the hash region.
    pub record_vars: usize,
    pub perms: Vec<PermSlots>,
}

impl RecordLayout {
    /// `κ = ⌈log₂ K⌉`.
    pub fn perm_vars(&self) -> usize {
        self.perms.len().next_power_of_two().trailing_zeros() as usize
    }

    /// Every cell inside the record and every input map of 1,600 bits.
    pub fn is_valid(&self) -> bool {
        let cells = 1u64 << self.record_vars;
        !self.perms.is_empty()
            && self.perms.iter().all(|p| {
                p.out_cells.len() == STATE_BITS
                    && p.out_cells.iter().flatten().all(|&c| (c as u64) < cells)
                    && p.in_cells.len() == STATE_BITS
                    && p.in_cells.iter().flatten().all(|&c| (c as u64) < cells)
            })
    }

    /// GKR instances for `records` records: `2^(b + κ)`.
    pub fn instances(&self, records: usize) -> usize {
        records << self.perm_vars()
    }
}

#[inline]
fn bit_at(bits: &[u64], x: usize) -> bool {
    (bits[x >> 6] >> (x & 63)) & 1 == 1
}

#[inline]
fn state_bit(s: &State, j: usize) -> bool {
    (s[j / 64] >> (j % 64)) & 1 == 1
}

/// The GKR inputs read off the committed table: instance `k B + t` is permutation `k` of record
/// `t`, its input bit `j` the XOR of its cells and `publics[t K + k]`.
pub fn perm_inputs(rec: &RecordLayout, records: usize, bits: &[u64], publics: &[State]) -> Vec<State> {
    let k_count = rec.perms.len();
    assert_eq!(publics.len(), records * k_count);
    let mut inputs = vec![[0u64; 25]; k_count * records];
    par::for_each_chunk_mut(&mut inputs, 1, |off, part| {
        for (n, slot) in part.iter_mut().enumerate() {
            let i = off + n;
            let (k, t) = (i / records, i % records);
            let base = t << rec.record_vars;
            let mut s = publics[t * k_count + k];
            for (j, cells) in rec.perms[k].in_cells.iter().enumerate() {
                let x = cells.iter().fold(false, |acc, &c| acc ^ bit_at(bits, base + c as usize));
                if x {
                    s[j / 64] ^= 1 << (j % 64);
                }
            }
            *slot = s;
        }
    });
    inputs
}

/// A record-separable linear claim `Σ_{y,t} eq(ρ, t) G(y) H(y, t) = θ` on the hash table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordClaim {
    /// `b` record coordinates.
    pub rho: Vec<BinExt>,
    /// `G`, `2^n` cell weights.
    pub g: Vec<BinExt>,
    pub value: BinExt,
}

/// The output and input claims of the GKR (`[Output, Input]` from [`verify`]) as record claims:
/// the pad permutations' outputs (`keccak_f(0)`), the public output bits and the public input
/// bits are moved to the right-hand side.
pub fn record_claims(
    rec: &RecordLayout,
    records: usize,
    publics: &[State],
    public_outs: &[State],
    out_claim: (&[BinExt], BinExt),
    in_claim: (&[BinExt], BinExt),
) -> [RecordClaim; 2] {
    let b = records.trailing_zeros() as usize;
    let kv = rec.perm_vars();
    let k_count = rec.perms.len();
    let cells = 1usize << rec.record_vars;
    let split = |pt: &[BinExt]| {
        assert_eq!(pt.len(), ROW_VARS + b + kv);
        let row = eq_table(&pt[..ROW_VARS]);
        let rho = pt[ROW_VARS..ROW_VARS + b].to_vec();
        let ek = eq_table(&pt[ROW_VARS + b..]);
        (row, rho, ek)
    };

    // Output: `Out(j, k B + t) = H(out_cells_k[j], t)` for `k < K` (or the public output bit),
    // `keccak_f(0)` for the pads.
    let (row, rho, ek) = split(out_claim.0);
    let mut g = vec![BinExt::ZERO; cells];
    for (k, p) in rec.perms.iter().enumerate() {
        for (j, &r) in row[..STATE_BITS].iter().enumerate() {
            if let Some(c) = p.out_cells[j] {
                g[c as usize] += r * ek[k];
            }
        }
    }
    let mut zero_out = [0u64; 25];
    keccak_f(&mut zero_out);
    let pad_row = (0..STATE_BITS).filter(|&j| state_bit(&zero_out, j)).fold(BinExt::ZERO, |a, j| a + row[j]);
    let pad_k = ek[k_count..].iter().fold(BinExt::ZERO, |a, &e| a + e);
    let public_out = public_sum(rec, records, public_outs, &rho, &row, &ek, |p, j| p.out_cells[j].is_none());
    let out = RecordClaim { rho, g, value: out_claim.1 + pad_k * pad_row + public_out };

    // Input: `In(j, k B + t) = Σ_{c ∈ in_cells_k[j]} H(c, t) + pub(t, k)_j`, zero for the pads.
    let (row, rho, ek) = split(in_claim.0);
    let mut g = vec![BinExt::ZERO; cells];
    for (k, p) in rec.perms.iter().enumerate() {
        for (j, cs) in p.in_cells.iter().enumerate() {
            let w = row[j] * ek[k];
            for &c in cs {
                g[c as usize] += w;
            }
        }
    }
    let public = public_sum(rec, records, publics, &rho, &row, &ek, |_, _| true);
    let inp = RecordClaim { rho, g, value: in_claim.1 + public };
    [out, inp]
}

/// `Σ_t eq(ρ, t) Σ_{k < K} eq_k(k) Σ_{j: keep(k, j)} eq_row(j) pub(t, k)_j`.
fn public_sum(
    rec: &RecordLayout,
    records: usize,
    publics: &[State],
    rho: &[BinExt],
    row: &[BinExt],
    ek: &[BinExt],
    keep: impl Fn(&PermSlots, usize) -> bool + Sync,
) -> BinExt {
    let k_count = rec.perms.len();
    let et = eq_table(rho);
    par::map_range(records, 1, |t| {
        let mut acc = BinExt::ZERO;
        for (k, p) in rec.perms.iter().enumerate() {
            // The set bits of the state, word by word: most public states are zero.
            let mut v = BinExt::ZERO;
            for (i, &word) in publics[t * k_count + k].iter().enumerate() {
                let mut w = word;
                while w != 0 {
                    let j = 64 * i + w.trailing_zeros() as usize;
                    w &= w - 1;
                    if keep(p, j) {
                        v += row[j];
                    }
                }
            }
            if v != BinExt::ZERO {
                acc += v * ek[k];
            }
        }
        acc * et[t]
    })
    .into_iter()
    .fold(BinExt::ZERO, |a, v| a + v)
}

// ---------------------------------------------------------------------------------------------
// Claim reduction

/// The two sum-checks of the claim reduction: each round `(p(0), c_2)` of `p(X) = c_0 + c_1 X +
/// c_2 X^2` (the verifier recovers `c_1 = claim + c_2`, characteristic 2), the values
/// `A_j~(τ)`, and `v_h = H~(y*, τ)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReductionProof {
    pub records: Vec<[BinExt; 2]>,
    pub values: Vec<BinExt>,
    pub cells: Vec<[BinExt; 2]>,
    pub v_h: BinExt,
}

impl ReductionProof {
    pub fn element_count(&self) -> usize {
        2 * self.records.len() + self.values.len() + 2 * self.cells.len() + 1
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(40 * self.element_count());
        let mut put = |e: &BinExt| out.extend_from_slice(&e.to_bytes());
        self.records.iter().flatten().for_each(&mut put);
        self.values.iter().for_each(&mut put);
        self.cells.iter().flatten().for_each(&mut put);
        put(&self.v_h);
        out
    }

    /// The proof of `claims` claims on `b` record and `n` cell variables.
    pub fn from_bytes(bytes: &[u8], claims: usize, b: usize, n: usize) -> Option<Self> {
        if bytes.len() != 40 * (2 * b + claims + 2 * n + 1) {
            return None;
        }
        let mut it = bytes.chunks_exact(40).map(|c| BinExt::from_bytes(c.try_into().expect("40 bytes")));
        let mut next = || it.next().expect("length checked");
        let records = (0..b).map(|_| [next(), next()]).collect();
        let values = (0..claims).map(|_| next()).collect();
        let cells = (0..n).map(|_| [next(), next()]).collect();
        let v_h = next();
        Some(Self { records, values, cells, v_h })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReductionError {
    Shape,
    /// The record sum-check does not end at `Σ_j λ^j eq(ρ_j, τ) A_j~(τ)`.
    Records,
    /// The cell sum-check does not end at `G~(y*) v_h`.
    Cells,
}

/// One degree-2 product sum-check round on folded tables: `(p(0), c_2)` of
/// `Σ_{pairs} (e_lo + X (e_hi + e_lo)) (a_lo + X (a_hi + a_lo))`.
fn product_round(pairs: &[(&[BinExt], &[BinExt])]) -> [BinExt; 2] {
    let mut p0 = BinExt::ZERO;
    let mut c2 = BinExt::ZERO;
    for (e, a) in pairs {
        let half = e.len() / 2;
        for i in 0..half {
            let (e0, e1, a0, a1) = (e[2 * i], e[2 * i + 1], a[2 * i], a[2 * i + 1]);
            p0 += e0 * a0;
            c2 += (e1 + e0) * (a1 + a0);
        }
    }
    [p0, c2]
}

fn fold(v: &mut Vec<BinExt>, r: BinExt) {
    let half = v.len() / 2;
    for i in 0..half {
        let (lo, hi) = (v[2 * i], v[2 * i + 1]);
        v[i] = lo + r * (hi + lo);
    }
    v.truncate(half);
}

/// `p(r)` from the round message and the claim `p(0) + p(1)`.
#[inline]
fn round_next(claim: BinExt, msg: [BinExt; 2], r: BinExt) -> BinExt {
    let [c0, c2] = msg;
    c0 + (claim + c2) * r + c2 * r * r
}

fn absorb_claims(claims: &[RecordClaim], t: &mut BinTranscript) {
    let values: Vec<BinExt> = claims.iter().map(|c| c.value).collect();
    t.absorb_ext(b"keccak-dovetail/claims", &values);
}

/// Prove the claims on the hash region of `bits` (`b` record variables, `n` cell variables, cell
/// `y` of record `t` at `y + 2^n t`). Returns the proof and `r_H = (y*, τ)`.
pub fn reduce_prove(
    claims: &[RecordClaim],
    n: usize,
    b: usize,
    bits: &[u64],
    t: &mut BinTranscript,
) -> (ReductionProof, Vec<BinExt>) {
    absorb_claims(claims, t);
    let lambda = t.challenge_ext();
    let (records, cells) = (1usize << b, 1usize << n);
    // `E_j(t) = λ^j eq(ρ_j, t)`, `A_j(t) = Σ_y G_j(y) H(y, t)`.
    let mut lam = BinExt::ONE;
    let mut es = Vec::with_capacity(claims.len());
    let mut as_ = Vec::with_capacity(claims.len());
    for c in claims {
        es.push(eq_table(&c.rho).into_iter().map(|e| e * lam).collect::<Vec<_>>());
        lam = lam * lambda;
        as_.push(par::map_range(records, 1, |rt| {
            let base = rt << n;
            let mut acc = BinExt::ZERO;
            for y in 0..cells {
                if bit_at(bits, base + y) {
                    acc += c.g[y];
                }
            }
            acc
        }));
    }
    let mut rec_msgs = Vec::with_capacity(b);
    let mut tau = Vec::with_capacity(b);
    for _ in 0..b {
        let pairs: Vec<(&[BinExt], &[BinExt])> = es.iter().zip(&as_).map(|(e, a)| (&e[..], &a[..])).collect();
        let msg = product_round(&pairs);
        t.absorb_ext(b"keccak-dovetail/record-round", &msg);
        let r = t.challenge_ext();
        es.iter_mut().for_each(|e| fold(e, r));
        as_.iter_mut().for_each(|a| fold(a, r));
        rec_msgs.push(msg);
        tau.push(r);
    }
    let values: Vec<BinExt> = as_.iter().map(|a| a[0]).collect();
    t.absorb_ext(b"keccak-dovetail/record-values", &values);
    let gamma = t.challenge_ext();
    // `G = Σ_j γ^j G_j`, `H_τ(y) = Σ_t eq(τ, t) H(y, t)`.
    let mut g = vec![BinExt::ZERO; cells];
    let mut gam = BinExt::ONE;
    for c in claims {
        for (gy, cy) in g.iter_mut().zip(&c.g) {
            *gy += *cy * gam;
        }
        gam = gam * gamma;
    }
    let et = eq_table(&tau);
    let mut h = vec![BinExt::ZERO; cells];
    par::for_each_chunk_mut(&mut h, 1 << 10, |off, part| {
        for (i, hy) in part.iter_mut().enumerate() {
            let y = off + i;
            for (rt, &e) in et.iter().enumerate() {
                if bit_at(bits, (rt << n) + y) {
                    *hy += e;
                }
            }
        }
    });
    let mut cell_msgs = Vec::with_capacity(n);
    let mut ystar = Vec::with_capacity(n);
    for _ in 0..n {
        let msg = product_round(&[(&g[..], &h[..])]);
        t.absorb_ext(b"keccak-dovetail/cell-round", &msg);
        let r = t.challenge_ext();
        fold(&mut g, r);
        fold(&mut h, r);
        cell_msgs.push(msg);
        ystar.push(r);
    }
    let v_h = h[0];
    t.absorb_ext(b"keccak-dovetail/v_h", &[v_h]);
    let r_h = ystar.into_iter().chain(tau).collect();
    (ReductionProof { records: rec_msgs, values, cells: cell_msgs, v_h }, r_h)
}

/// [`mle_eval`] of a table whose entries from `2^m` on are zero: the extension of its first `2^m`
/// entries at the low coordinates, times `Π (1 + y_i)` over the rest (`1 - y = 1 + y` here).
fn mle_eval_prefix(g: &[BinExt], y: &[BinExt]) -> BinExt {
    let used = g.iter().rposition(|x| *x != BinExt::ZERO).map_or(0, |i| i + 1);
    let m = used.next_power_of_two().trailing_zeros() as usize;
    y[m..].iter().fold(mle_eval(&g[..1 << m], &y[..m]), |acc, &r| acc * (BinExt::ONE + r))
}

/// Verify the reduction; on success the single claim `H~(r_H) = v_h`.
pub fn reduce_verify(
    claims: &[RecordClaim],
    n: usize,
    b: usize,
    proof: &ReductionProof,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), ReductionError> {
    if claims.is_empty()
        || proof.records.len() != b
        || proof.values.len() != claims.len()
        || proof.cells.len() != n
        || claims.iter().any(|c| c.rho.len() != b || c.g.len() != 1 << n)
    {
        return Err(ReductionError::Shape);
    }
    absorb_claims(claims, t);
    let lambda = t.challenge_ext();
    let mut claim = BinExt::ZERO;
    let mut lam = BinExt::ONE;
    for c in claims {
        claim += c.value * lam;
        lam = lam * lambda;
    }
    let mut tau = Vec::with_capacity(b);
    for &msg in &proof.records {
        t.absorb_ext(b"keccak-dovetail/record-round", &msg);
        let r = t.challenge_ext();
        claim = round_next(claim, msg, r);
        tau.push(r);
    }
    let mut expect = BinExt::ZERO;
    let mut lam = BinExt::ONE;
    for (c, &a) in claims.iter().zip(&proof.values) {
        expect += lam * dsig_field::poly::eq_eval(&c.rho, &tau) * a;
        lam = lam * lambda;
    }
    if claim != expect {
        return Err(ReductionError::Records);
    }
    t.absorb_ext(b"keccak-dovetail/record-values", &proof.values);
    let gamma = t.challenge_ext();
    let mut claim = BinExt::ZERO;
    let mut gam = BinExt::ONE;
    for &a in &proof.values {
        claim += a * gam;
        gam = gam * gamma;
    }
    let mut ystar = Vec::with_capacity(n);
    for &msg in &proof.cells {
        t.absorb_ext(b"keccak-dovetail/cell-round", &msg);
        let r = t.challenge_ext();
        claim = round_next(claim, msg, r);
        ystar.push(r);
    }
    let mut g_at = BinExt::ZERO;
    let mut gam = BinExt::ONE;
    for c in claims {
        g_at += mle_eval_prefix(&c.g, &ystar) * gam;
        gam = gam * gamma;
    }
    if claim != g_at * proof.v_h {
        return Err(ReductionError::Cells);
    }
    t.absorb_ext(b"keccak-dovetail/v_h", &[proof.v_h]);
    Ok((ystar.into_iter().chain(tau).collect(), proof.v_h))
}

// ---------------------------------------------------------------------------------------------
// The whole discharge

/// The permutations of a batch of records and their public data: what the GKR and the claim
/// reduction prove about the committed table.
#[derive(Clone, Copy)]
pub struct HashBatch<'a> {
    pub rec: &'a RecordLayout,
    pub records: usize,
    /// Per-record public input states, `publics[t K + k]`.
    pub publics: &'a [State],
    /// Per-record public output states (read where an output cell is `None`), `[t K + k]`.
    pub public_outs: &'a [State],
    /// Bytes the caller binds (a digest of the public statement).
    pub statement: &'a [u8],
}

impl HashBatch<'_> {
    pub fn is_valid(&self) -> bool {
        self.records.is_power_of_two()
            && self.rec.is_valid()
            && self.publics.len() == self.records * self.rec.perms.len()
            && self.public_outs.len() == self.records * self.rec.perms.len()
    }

    /// `n + b`: the variables of the hash table the reduction ends on.
    pub fn table_vars(&self) -> usize {
        self.rec.record_vars + self.records.trailing_zeros() as usize
    }

    fn bind(&self, root: &OuterLab71Commitment, t: &mut BinTranscript) -> Vec<u8> {
        t.absorb_header(b"keccak-dovetail/statement", self.statement);
        let mut bound = root.to_wire_bytes();
        bound.extend_from_slice(&(self.records as u64).to_le_bytes());
        bound.extend_from_slice(&(self.rec.perms.len() as u64).to_le_bytes());
        bound
    }
}

/// The GKR and the claim reduction on the committed table (root `root`): returns both proofs and
/// the point `r_H` of the single claim `H~(r_H) = reduction.v_h`.
pub fn prove_hash(
    root: &OuterLab71Commitment,
    bits: &[u64],
    hb: &HashBatch,
    t: &mut BinTranscript,
) -> (GkrProof, ReductionProof, Vec<BinExt>) {
    prove_hash_with_extra(root, bits, hb, t, &[])
}

/// [`prove_hash`] folding additional record-separable linear claims (`extra`) on the same committed
/// bit table into the single `H~(r_H) = v_h` point before the Dovetail bit lift.
pub fn prove_hash_with_extra(
    root: &OuterLab71Commitment,
    bits: &[u64],
    hb: &HashBatch,
    t: &mut BinTranscript,
    extra: &[RecordClaim],
) -> (GkrProof, ReductionProof, Vec<BinExt>) {
    assert!(hb.is_valid());
    let bound = hb.bind(root, t);
    let inputs = perm_inputs(hb.rec, hb.records, bits, hb.publics);
    let total = hb.rec.instances(hb.records);
    // The claims are read off the verifier's replay of the proof, so the prover reduces exactly the
    // points the verifier will (the replayed transcript is the prover's).
    let mut replay = t.clone();
    let (gkr, _, _) = prove_padded(Variant::Keccak24, &bound, &inputs, total, t);
    let gkr_claims = verify(Variant::Keccak24, total, &bound, &gkr, &mut replay).expect("the honest GKR verifies");
    *t = replay;
    let [out, inp] = &gkr_claims[..] else { unreachable!("Keccak24 has an output and an input claim") };
    let base_claims = record_claims(
        hb.rec,
        hb.records,
        hb.publics,
        hb.public_outs,
        (&out.point, out.value),
        (&inp.point, inp.value),
    );
    let mut all_claims = Vec::with_capacity(base_claims.len() + extra.len());
    all_claims.extend_from_slice(&base_claims);
    all_claims.extend_from_slice(extra);
    let b = hb.records.trailing_zeros() as usize;
    let (reduction, r_h) = reduce_prove(&all_claims, hb.rec.record_vars, b, bits, t);
    (gkr, reduction, r_h)
}

/// Verify [`prove_hash`]'s proofs; on success the claim `H~(r_H) = v_h` the caller discharges.
pub fn verify_hash(
    root: &OuterLab71Commitment,
    hb: &HashBatch,
    gkr: &GkrProof,
    reduction: &ReductionProof,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), KeccakDovetailError> {
    verify_hash_with_extra(root, hb, gkr, reduction, t, &[])
}

/// Verify [`prove_hash_with_extra`]'s proofs with `extra` record-separable linear claims.
pub fn verify_hash_with_extra(
    root: &OuterLab71Commitment,
    hb: &HashBatch,
    gkr: &GkrProof,
    reduction: &ReductionProof,
    t: &mut BinTranscript,
    extra: &[RecordClaim],
) -> Result<(Vec<BinExt>, BinExt), KeccakDovetailError> {
    if !hb.is_valid() {
        return Err(KeccakDovetailError::Shape);
    }
    let bound = hb.bind(root, t);
    let total = hb.rec.instances(hb.records);
    let claims = verify(Variant::Keccak24, total, &bound, gkr, t).map_err(KeccakDovetailError::Gkr)?;
    let [out, inp] = &claims[..] else { return Err(KeccakDovetailError::Shape) };
    let base_claims = record_claims(hb.rec, hb.records, hb.publics, hb.public_outs, (&out.point, out.value), (&inp.point, inp.value));
    let mut all_claims = Vec::with_capacity(base_claims.len() + extra.len());
    all_claims.extend_from_slice(&base_claims);
    all_claims.extend_from_slice(extra);
    let b = hb.records.trailing_zeros() as usize;
    reduce_verify(&all_claims, hb.rec.record_vars, b, reduction, t).map_err(KeccakDovetailError::Reduction)
}

/// A hash batch whose single claim is discharged with Dovetail's word region: the table is
/// `layout` (`hash_vars = n + b`) and the words' balance is `balance`.
pub struct KeccakDovetail<'a> {
    pub hash: HashBatch<'a>,
    pub layout: DovetailLayout,
    pub balance: u64,
}

impl KeccakDovetail<'_> {
    fn check(&self) -> bool {
        self.hash.is_valid()
            && self.layout.hash_vars() == self.hash.table_vars()
            && self.layout.is_valid::<TowerHash>()
    }
}

/// The GKR, the claim reduction and the lifted opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakDovetailProof {
    pub gkr: GkrProof,
    pub reduction: ReductionProof,
    pub lift: DovetailProof,
}

impl KeccakDovetailProof {
    /// `(gkr, reduction, lift)` bytes.
    pub fn byte_sizes(&self) -> (usize, usize, usize) {
        (self.gkr.to_bytes().len(), 40 * self.reduction.element_count(), self.lift.to_bytes().len())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeccakDovetailError {
    Shape,
    Gkr(GkrError),
    Reduction(ReductionError),
    Lift(DovetailVerifyError),
}

/// Prove that the committed `bits` (`state`, [`crate::commit::commit_bits_packed`]) hold `K`
/// permutation pairs per record under the layout, and the Dovetail words' balance.
pub fn prove(
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    bits: &[u64],
    st: &KeccakDovetail,
    t: &mut BinTranscript,
) -> Result<KeccakDovetailProof, ProveError> {
    if !st.check() {
        return Err(ProveError::Shape);
    }
    let (gkr, reduction, r_h) = prove_hash(&state.root, bits, &st.hash, t);
    let ds = DovetailStatement {
        layout: st.layout,
        r_h: r_h.into_iter().map(TowerHash).collect(),
        v_h: TowerHash(reduction.v_h),
        balance: st.balance,
    };
    let lift = dovetail_lift::prove(params, state, bits, &ds, t)?;
    Ok(KeccakDovetailProof { gkr, reduction, lift })
}

/// Verify a [`prove`] proof against the commitment `root`.
pub fn verify_proof(
    params: &OuterLab71Params,
    root: &OuterLab71Commitment,
    st: &KeccakDovetail,
    proof: &KeccakDovetailProof,
    t: &mut BinTranscript,
) -> Result<(), KeccakDovetailError> {
    if !st.check() {
        return Err(KeccakDovetailError::Shape);
    }
    let (r_h, v_h) = verify_hash(root, &st.hash, &proof.gkr, &proof.reduction, t)?;
    let ds = DovetailStatement {
        layout: st.layout,
        r_h: r_h.into_iter().map(TowerHash).collect(),
        v_h: TowerHash(v_h),
        balance: st.balance,
    };
    dovetail_lift::verify(params, root, &ds, &proof.lift, t).map_err(KeccakDovetailError::Lift)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;
    use crate::commit::commit_bits_packed;
    use crate::dovetail_lift::{lift_parity, place_words, word_balance};
    use crate::ring71::SecurityTier;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        let w: [u64; 5] = core::array::from_fn(|_| rng.next_u64());
        BinExt(w.map(dsig_binfield::GF2_64))
    }

    /// `a · b mod φ` over `GF(2)`, schoolbook; [`lift_parity`] reduces modulo `X^320 + φ_low`.
    fn poly_mulmod(a: &[u64; 5], b: &[u64; 5]) -> Vec<u64> {
        let mut prod = vec![0u64; 640];
        for i in 0..320 {
            if get_bit(a, i) {
                for j in 0..320 {
                    if get_bit(b, j) {
                        prod[i + j] ^= 1;
                    }
                }
            }
        }
        lift_parity::<TowerHash>(&prod)
    }

    #[test]
    fn poly_basis_is_a_ring_isomorphism() {
        let pb = PolyBasis::get();
        let low = *pb.phi_low();
        assert_eq!(pb.to_poly(BinExt::ONE), [1, 0, 0, 0, 0]);
        assert_eq!(pb.to_poly(<BinExt as ChallengeField>::GENERATOR), [2, 0, 0, 0, 0]);
        assert_eq!(pb.to_poly(BinExt::ZERO), [0; 5]);
        let mut rng = SplitMix64::new(3);
        for _ in 0..24 {
            let (a, b) = (rand_ext(&mut rng), rand_ext(&mut rng));
            let (pa, pbb) = (pb.to_poly(a), pb.to_poly(b));
            let sum: [u64; 5] = core::array::from_fn(|i| pa[i] ^ pbb[i]);
            assert_eq!(pb.to_poly(a + b), sum);
            assert_eq!(pb.to_poly(a * b).to_vec(), poly_mulmod(&pa, &pbb));
        }
        // `θ^320 = φ_low(θ)`: `ψ(θ^320)` reduces to `φ_low`.
        let theta = <BinExt as ChallengeField>::GENERATOR;
        let t320 = (0..320).fold(BinExt::ONE, |acc, _| acc * theta);
        assert_eq!(pb.to_poly(t320), low);
    }

    /// A toy record: permutation 0 reads 1,088 witness cells (rate) plus a public capacity-free
    /// block, permutation 1 is a squeeze of permutation 0's output, permutation 2 absorbs the
    /// first 512 output bits of permutation 1 with a public pad.
    fn toy_layout() -> RecordLayout {
        let n = 13; // 8,192 cells: outputs at 0, 2048, 4096; witness at 6144.
        let wit = 6144u32;
        let p0 = PermSlots::stored(
            0,
            (0..STATE_BITS as u32).map(|j| if j < 1088 { vec![wit + j] } else { vec![] }).collect(),
        );
        let p1 = PermSlots::stored(2048, (0..STATE_BITS as u32).map(|j| vec![j]).collect());
        // Permutation 2's first 256 output bits are public (a digest the statement carries).
        let mut p2 = PermSlots::stored(
            4096,
            (0..STATE_BITS as u32).map(|j| if j < 512 { vec![2048 + j] } else { vec![] }).collect(),
        );
        p2.out_cells[..256].iter_mut().for_each(|c| *c = None);
        RecordLayout { record_vars: n, perms: vec![p0, p1, p2] }
    }

    struct Fixture {
        rec: RecordLayout,
        records: usize,
        publics: Vec<State>,
        public_outs: Vec<State>,
        layout: DovetailLayout,
        params: OuterLab71Params,
        bits: Vec<u64>,
        balance: u64,
    }

    fn set_bit(bits: &mut [u64], x: usize, v: bool) {
        bits[x >> 6] = (bits[x >> 6] & !(1 << (x & 63))) | ((v as u64) << (x & 63));
    }

    fn write_state(bits: &mut [u64], at: usize, s: &State) {
        for j in 0..STATE_BITS {
            set_bit(bits, at + j, state_bit(s, j));
        }
    }

    fn fixture(records: usize, seed: u64) -> Fixture {
        let rec = toy_layout();
        let b = records.trailing_zeros() as usize;
        let h = rec.record_vars + b;
        let layout = DovetailLayout { chunks: [7, (h - 7) / 2, h - 7 - (h - 7) / 2], word_max: 80, num_words: 64 };
        let params = OuterLab71Params::setup_norm1_for_tier(layout.num_vars(), SecurityTier::Everyday80, [0x31; 32]).unwrap();
        let mut rng = SplitMix64::new(seed);
        let mut bits = vec![0u64; params.shape.num_rings()];
        let mut publics = Vec::with_capacity(records * 3);
        for t in 0..records {
            let base = t << rec.record_vars;
            for j in 0..1088 {
                set_bit(&mut bits, base + 6144 + j, rng.next_u64() & 1 == 1);
            }
            // Public: zero rate under the witness, a random capacity tag for permutation 0, and
            // a pad bit for permutation 2.
            let mut p0 = [0u64; 25];
            p0[20] = rng.next_u64();
            let mut p2 = [0u64; 25];
            p2[8] = 0x1f;
            p2[16] = 1 << 63;
            publics.extend([p0, [0u64; 25], p2]);
        }
        // Honest outputs.
        let mut public_outs = Vec::with_capacity(records * 3);
        for t in 0..records {
            let base = t << rec.record_vars;
            let ins = perm_inputs(&rec, records, &bits, &publics);
            let mut s0 = ins[t];
            keccak_f(&mut s0);
            write_state(&mut bits, base, &s0);
            let ins = perm_inputs(&rec, records, &bits, &publics);
            let mut s1 = ins[records + t];
            keccak_f(&mut s1);
            write_state(&mut bits, base + 2048, &s1);
            let ins = perm_inputs(&rec, records, &bits, &publics);
            let mut s2 = ins[2 * records + t];
            keccak_f(&mut s2);
            write_state(&mut bits, base + 4096, &s2);
            public_outs.extend([[0u64; 25], [0u64; 25], [s2[0], s2[1], s2[2], s2[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]);
        }
        let values: Vec<u64> = (0..layout.num_words).map(|_| rng.next_u64() % 81).collect();
        place_words(&layout, &mut bits, &values);
        let balance = word_balance(&layout, &bits);
        Fixture { rec, records, publics, public_outs, layout, params, bits, balance }
    }

    fn hash_batch<'a>(f: &'a Fixture, publics: &'a [State], public_outs: &'a [State]) -> HashBatch<'a> {
        HashBatch { rec: &f.rec, records: f.records, publics, public_outs, statement: b"toy" }
    }

    fn statement(f: &Fixture) -> KeccakDovetail<'_> {
        KeccakDovetail { hash: hash_batch(f, &f.publics, &f.public_outs), layout: f.layout, balance: f.balance }
    }

    fn run(f: &Fixture, bits: &[u64]) -> Result<(), KeccakDovetailError> {
        let state = commit_bits_packed(&f.params, bits, [0x32; 32]);
        let st = statement(f);
        let proof = prove(&f.params, &state, bits, &st, &mut BinTranscript::new(b"kd-test")).unwrap();
        verify_proof(&f.params, &state.root, &st, &proof, &mut BinTranscript::new(b"kd-test"))
    }

    #[test]
    fn extra_claims_must_match_the_proved_list() {
        let f = fixture(2, 51);
        let state = commit_bits_packed(&f.params, &f.bits, [13; 32]);
        let batch = hash_batch(&f, &f.publics, &f.public_outs);
        let transcript = || BinTranscript::new(b"extra-claims-test");
        let cells = 1 << f.rec.record_vars;
        // One occupied cell in each record gives two honest, distinct point evaluations.
        let claims: Vec<_> = (0..2).map(|record| {
            let cell = (0..cells).find(|&i| bit_at(&f.bits, record * cells + i)).unwrap();
            let mut g = vec![BinExt::ZERO; cells];
            g[cell] = BinExt::ONE;
            RecordClaim { rho: vec![if record == 0 { BinExt::ZERO } else { BinExt::ONE }], g, value: BinExt::ONE }
        }).collect();
        let (proof, reduction, point) = prove_hash_with_extra(&state.root, &f.bits, &batch, &mut transcript(), &claims);
        let verify = |list: &[RecordClaim]| verify_hash_with_extra(&state.root, &batch, &proof, &reduction, &mut transcript(), list);
        assert_eq!(verify(&claims).unwrap().0, point);
        let mut changed = claims.clone();
        changed[0].value += BinExt::ONE;
        assert!(verify(&changed).is_err());
        let mut changed = claims.clone();
        changed[0].rho[0] += BinExt::ONE;
        assert!(verify(&changed).is_err());
        assert!(verify(&claims[..1]).is_err());
        let mut reversed = claims.clone();
        reversed.reverse();
        assert!(verify(&reversed).is_err());
        assert!(verify_hash(&state.root, &batch, &proof, &reduction, &mut transcript()).is_err());
    }

    #[test]
    fn prefix_extension_is_the_extension() {
        let mut t = BinTranscript::new(b"keccak-dovetail/prefix");
        let y: Vec<BinExt> = (0..6).map(|_| t.challenge_ext()).collect();
        for used in [0usize, 1, 2, 5, 16, 17, 64] {
            let mut g = vec![BinExt::ZERO; 64];
            g[..used].iter_mut().for_each(|x| *x = t.challenge_ext());
            assert_eq!(mle_eval_prefix(&g, &y), mle_eval(&g, &y), "{used}");
        }
    }

    #[test]
    fn record_claims_hold_on_the_honest_table() {
        for records in [4usize, 32, 64] {
            record_claims_hold(records);
        }
    }

    fn record_claims_hold(records: usize) {
        let f = fixture(records, 5);
        let mut rng = SplitMix64::new(9);
        let b = records.trailing_zeros() as usize;
        let kv = f.rec.perm_vars();
        let total = f.rec.instances(f.records);
        let inputs = perm_inputs(&f.rec, f.records, &f.bits, &f.publics);
        let mut padded = inputs.clone();
        padded.resize(total, [0u64; 25]);
        let mut outputs = padded.clone();
        outputs.iter_mut().for_each(keccak_f);
        let pt_out: Vec<BinExt> = (0..ROW_VARS + b + kv).map(|_| rand_ext(&mut rng)).collect();
        let pt_in: Vec<BinExt> = (0..ROW_VARS + b + kv).map(|_| rand_ext(&mut rng)).collect();
        let v_out = dsig_binfield::poly::mle_eval_bits(&dsig_keccak_gkr::boundary_words(&outputs), &pt_out);
        let v_in = dsig_binfield::poly::mle_eval_bits(&dsig_keccak_gkr::boundary_words(&padded), &pt_in);
        let claims = record_claims(&f.rec, f.records, &f.publics, &f.public_outs, (&pt_out, v_out), (&pt_in, v_in));
        for c in &claims {
            let et = eq_table(&c.rho);
            let mut lhs = BinExt::ZERO;
            for (t, &e) in et.iter().enumerate() {
                for y in 0..1usize << f.rec.record_vars {
                    if bit_at(&f.bits, (t << f.rec.record_vars) + y) {
                        lhs += e * c.g[y];
                    }
                }
            }
            assert_eq!(lhs, c.value, "records {records}");
        }
        // The reduction alone on the true claims.
        let mut tp = BinTranscript::new(b"red");
        let (proof, r_h) = reduce_prove(&claims, f.rec.record_vars, b, &f.bits, &mut tp);
        let got = reduce_verify(&claims, f.rec.record_vars, b, &proof, &mut BinTranscript::new(b"red"));
        assert_eq!(got.map(|x| x.0), Ok(r_h), "reduction, records {records}");
    }

    /// 64 records: 256 GKR instances, where the GKR's instance variables past the packs reach its
    /// skip width.
    #[test]
    fn keccak_dovetail_large_batch() {
        let f = fixture(64, 11);
        run(&f, &f.bits).unwrap();
    }

    #[test]
    fn keccak_dovetail_completeness_and_refusals() {
        let f = fixture(4, 7);
        run(&f, &f.bits).unwrap();

        // One output bit of permutation 1 of record 2 flipped (a chaining state).
        let mut bad = f.bits.clone();
        let x = (2 << f.rec.record_vars) + 2048 + 700;
        let v = !bit_at(&bad, x);
        set_bit(&mut bad, x, v);
        assert!(run(&f, &bad).is_err());

        // One witness bit flipped with the outputs left as they were.
        let mut bad = f.bits.clone();
        let x = (1 << f.rec.record_vars) + 6144 + 5;
        let v = !bit_at(&bad, x);
        set_bit(&mut bad, x, v);
        assert!(run(&f, &bad).is_err());

        // A wrong public input: the verifier's statement differs from the prover's table.
        let state = commit_bits_packed(&f.params, &f.bits, [0x32; 32]);
        let st = statement(&f);
        let proof = prove(&f.params, &state, &f.bits, &st, &mut BinTranscript::new(b"kd-test")).unwrap();
        let mut publics = f.publics.clone();
        publics[3][20] ^= 1;
        let st_bad = KeccakDovetail { hash: hash_batch(&f, &publics, &f.public_outs), ..statement(&f) };
        assert!(verify_proof(&f.params, &state.root, &st_bad, &proof, &mut BinTranscript::new(b"kd-test")).is_err());

        // A wrong public digest bit (permutation 2's output).
        let mut outs = f.public_outs.clone();
        outs[2 * 3 + 2][1] ^= 1 << 9;
        let st_bad = KeccakDovetail { hash: hash_batch(&f, &f.publics, &outs), ..statement(&f) };
        assert!(verify_proof(&f.params, &state.root, &st_bad, &proof, &mut BinTranscript::new(b"kd-test")).is_err());

        // The reduction alone: a wrong `v_h` is refused by the cell check.
        let mut forged = proof.clone();
        forged.reduction.v_h += BinExt::ONE;
        assert_eq!(
            verify_proof(&f.params, &state.root, &st, &forged, &mut BinTranscript::new(b"kd-test")),
            Err(KeccakDovetailError::Reduction(ReductionError::Cells))
        );
        let bytes = proof.reduction.to_bytes();
        let b = f.records.trailing_zeros() as usize;
        assert_eq!(ReductionProof::from_bytes(&bytes, 2, b, f.rec.record_vars).as_ref(), Some(&proof.reduction));
    }
}
