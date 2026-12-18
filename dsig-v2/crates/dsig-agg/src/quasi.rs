//! QUASI: post-quantum quorum attestation of a pre-validated statement (ePrint 2026/2810).
//!
//! A committee of `n = 3f + 1` parties attests a 32-byte statement digest `M` that its members
//! have already agreed on. Each party authenticates only `d` symbols of a Reed-Solomon codeword
//! of `M`, and `2f + 1` such shares form an attestation:
//!
//! * **Code.** `M` is `m = 32` symbols over `GF(2^8)` (the Wiedemann tower field
//!   [`Wiedemann8`]), read as the coefficients of `p(x) = sum_k M_k x^k`; the codeword is
//!   `c(M)_j = p(j)` at the `m̂ = 96` distinct points `j = 0..96`. Two distinct polynomials of
//!   degree below 32 agree on at most 31 points, so distinct codewords differ in at least
//!   `Dmin = 65 = 2e + 1` positions (`e = 32`), and any 32 symbols determine `M`
//!   ([`rs_decode_erasures`]): the code is MDS.
//! * **Assignment.** Party `i` holds public positions `π_i: [d] -> [96]`, distinct within the
//!   party. [`QuasiParams::randomized`] derives them from a public committee seed with
//!   `TurboSHAKE256`; [`QuasiParams::with_positions`] takes an explicit (deterministic) regime.
//!   Unforgeability (the paper's Theorem 2) needs the coverage condition: every set `H` of
//!   `f + 1` parties covers `|U(H)| >= 32` positions. [`QuasiParams::exact_coverage`] checks it
//!   exhaustively, which is feasible for small committees only.
//! * **One-time signature (QUASI-OTS).** Party `i` signs its word
//!   `a_i(M) = c(M)_{π_i(1)} | ... | c(M)_{π_i(d)}` with plain Winternitz OTS at `w = 2` (chains
//!   of length 4): the `4d` base-4 digits of the `8d`-bit word, most significant first, followed
//!   by the base-4 digits of the checksum `sum (3 - digit)`. This is deliberately *not* the
//!   target-sum WOTS+C of [`crate::sphincs`]: there is no message hash whose counter a signer
//!   could grind, the word is the public codeword itself, and the checksum is what makes any
//!   other word need a chain preimage (some digit must decrease).
//! * **Attestation.** [`verify_quasi_quorum`] accepts exactly `2f + 1` distinct registered
//!   parties in ascending order whose shares all verify on the words read from the *same*
//!   codeword `c(M)`; it does not correct conflicting symbols.
//!
//! Every hash is the FIPS 205 tweakable `Trunc_16(Keccak-256(PK.seed | ADRS | M))` of
//! [`crate::sphincs`], with the QUASI key of party `i` in instance `instance` addressed as the
//! one-time key `layer = QUASI_LAYER, tree = instance, leaf = i`. `QUASI_LAYER` lies far above
//! the hypertree's layers `0..=2`, so no QUASI address equals a `leanSPHINCS` or XMSS one. Chain
//! secrets are `PRF(PK.seed, SK.seed, ADRS(WOTS_PRF, chain))` and the verification key is
//! `T_l` over the chain ends under `WOTS_PK`, exactly as in [`crate::sphincs::scheme`].
//!
//! # Parameters
//!
//! The paper's Table 2 (`m = 32`, `m̂ = 96`, `ε_assign <= 2^-128` from a union and Chernoff bound
//! over *random* assignments), as `(d, n, f)` with all `f` faults Byzantine and a fully
//! adaptive adversary: `(2, 862, 287)`, `(3, 310, 103)`, `(5, 127, 42)`, `(10, 52, 17)`,
//! `(21, 22, 7)`. With `b = 3f/4` Byzantine faults: `(2, 493, 164)`, `(3, 211, 70)`,
//! `(5, 94, 31)`, `(10, 40, 13)`, `(21, 19, 6)`; with `b = f/2`: `(2, 325, 108)`,
//! `(3, 154, 51)`, `(5, 73, 24)`, `(10, 34, 11)`, `(21, 16, 5)`. Semi-adaptive: `d = 1` needs
//! `f = 1272`, `d = 2` needs `f = 161`. Those bounds are the paper's analysis and are not
//! re-derived here; this module claims coverage only for a committee whose
//! [`QuasiParams::exact_coverage`] passed (e.g. the `(21, 22, 7)` row, `C(22, 8) = 319770`
//! subsets).
//!
//! # Hash cost
//!
//! A share costs `C + sum (3 - s_k)` chain steps (`C` the checksum, `s_k` its digits) plus the
//! leaf compression of `4d + t` chain ends: [`max_share_permutations`],
//! [`mean_share_permutations`], and exactly [`share_permutations`]. Mean (max) per share:
//!
//! | `d` | chains | mean (max) | XMSS / share | `leanSPHINCS` / share |
//! |-----|--------|------------|--------------|-----------------------|
//! | 1   | 6      | 11.4 (17)  | 7.2x         | 45x                   |
//! | 2   | 11     | 19.3 (32)  | 4.3x         | 27x                   |
//! | 3   | 15     | 26.6 (45)  | 3.1x         | 19x                   |
//! | 5   | 23     | 38.5 (67)  | 2.1x         | 13x                   |
//! | 10  | 44     | 72.6 (132) | 1.1x         | 7.1x                  |
//! | 21  | 88     | 142.9 (266)| 0.57x        | 3.6x                  |
//!
//! against [`XMSS_VERIFY_PERMUTATIONS`] = 82 (WOTS+C's target sum fixes 64 steps there, and the
//! Merkle path is extra) and [`VERIFY_PERMUTATIONS`] = 515. So at `d = 21` a share costs *more*
//! than one XMSS verification. The paper's "more than 10x" is against authenticating all 32
//! symbols with full hash-based signatures; against XMSS it does not appear at any `d`
//! ([`permutation_ratios`]).
//!
//! # Folding through the wired tick
//!
//! [`share_calls`] lays one share's QOTS verification out as wiring [`Call`]s (chain steps
//! whose start digits come from the public codeword, so no hints are needed, then the leaf
//! compression with its expected digest the party's key), and [`prove_quasi_tick`] /
//! [`verify_quasi_tick`] prove the `2f + 1` verifications of an attestation as one committed
//! `Keccak-GKR` plus wiring sumcheck, bound to the committee, the statement and the signer set.

use dsig_binfield::BinTranscript;
use dsig_binfield::tower::Wiedemann8;
use dsig_field::keccak::{DOMAIN_RNG, State, keccak256, permutations, turboshake256};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{BatchCommitProof, ZkBatchCommitProof};

use crate::sphincs::hash::{Adrs, KeccakTrace, PREFIX_LEN, WOTS_HASH, WOTS_PK, WOTS_PRF, prf, th_digests};
use crate::sphincs::scheme::ExpandedKey;
use crate::sphincs::wots::{OtsKey, chain};
use crate::sphincs::{CHAIN_LEN, Digest, N, SecretKey, VERIFY_PERMUTATIONS, W};
use crate::symphony_tick::{
    TickError, ZkWiringProof, prove_wired_calls, prove_zk_wired_calls, verify_wired_calls, verify_zk_wired_calls,
};
use crate::wiring::{Call, Seg, WiringProof, total_permutations};
use crate::xmss::XMSS_VERIFY_PERMUTATIONS;

/// Statement symbols `m` (bytes of the statement digest).
pub const QUASI_M: usize = 32;
/// Codeword length `m̂ = 3m`.
pub const QUASI_CODE_LEN: usize = 3 * QUASI_M;
/// Minimum distance `Dmin = m̂ - m + 1` of the Reed-Solomon code.
pub const QUASI_DMIN: usize = QUASI_CODE_LEN - QUASI_M + 1;
/// The hypertree `layer` of every QUASI one-time key (the hypertree uses `0..=2`).
pub const QUASI_LAYER: usize = 0x5155_4153;
/// Most `(f + 1)`-subsets [`QuasiParams::exact_coverage`] enumerates.
pub const MAX_COVERAGE_SUBSETS: u128 = 1 << 24;

const POSITIONS_LABEL: &[u8] = b"dsig-agg/quasi/positions/v1";
const COMMITTEE_LABEL: &[u8] = b"dsig-agg/quasi/committee/v1";
const TICK_PROTOCOL: &[u8] = b"dsig-agg/quasi-tick/v1";

const _: () = assert!(QUASI_DMIN == 65);
const _: () = assert!(CHAIN_LEN == 4 && W == 2);

/// A 256-bit pre-validated statement digest.
pub type Statement = [u8; QUASI_M];

// ------------------------------------------------------------------------------------------------
// Reed-Solomon code over GF(2^8)
// ------------------------------------------------------------------------------------------------

fn gmul(a: u8, b: u8) -> u8 {
    (Wiedemann8(a) * Wiedemann8(b)).0
}

/// `a^-1` in `GF(2^8)` as `a^254` (`0` for `0`).
pub fn gf_inv(a: u8) -> u8 {
    let mut acc = 1u8;
    let mut base = a;
    let mut e = 254u32;
    while e > 0 {
        if e & 1 == 1 {
            acc = gmul(acc, base);
        }
        base = gmul(base, base);
        e >>= 1;
    }
    acc
}

/// `c(M)`: `p(j)` for `j = 0..96` with `p(x) = sum_k M_k x^k`.
pub fn rs_encode(statement: &Statement) -> [u8; QUASI_CODE_LEN] {
    core::array::from_fn(|j| statement.iter().rev().fold(0u8, |acc, &coef| gmul(acc, j as u8) ^ coef))
}

/// The statement whose codeword takes `value` at `position` for each of exactly 32 distinct
/// positions below 96 (Lagrange interpolation); `None` for any other input.
pub fn rs_decode_erasures(points: &[(u8, u8)]) -> Option<Statement> {
    if points.len() != QUASI_M {
        return None;
    }
    let mut seen = [false; QUASI_CODE_LEN];
    for &(x, _) in points {
        if x as usize >= QUASI_CODE_LEN || core::mem::replace(&mut seen[x as usize], true) {
            return None;
        }
    }
    // P(x) = prod (x + x_j), degree 32, monic.
    let mut full = [0u8; QUASI_M + 1];
    full[0] = 1;
    for (deg, &(x, _)) in points.iter().enumerate() {
        for k in (0..=deg + 1).rev() {
            let shifted = if k > 0 { full[k - 1] } else { 0 };
            full[k] = shifted ^ gmul(full[k], x);
        }
    }
    let mut out = [0u8; QUASI_M];
    for &(xi, yi) in points {
        // N_i = P / (x + x_i) by synthetic division.
        let mut q = [0u8; QUASI_M];
        let mut carry = 0u8;
        for k in (1..=QUASI_M).rev() {
            carry = full[k] ^ gmul(xi, carry);
            q[k - 1] = carry;
        }
        let denom = q.iter().rev().fold(0u8, |acc, &c| gmul(acc, xi) ^ c);
        let scale = gmul(yi, gf_inv(denom));
        for (o, &c) in out.iter_mut().zip(&q) {
            *o ^= gmul(scale, c);
        }
    }
    Some(out)
}

// ------------------------------------------------------------------------------------------------
// QUASI-OTS: plain WOTS, w = 2, with checksum
// ------------------------------------------------------------------------------------------------

const DIGIT_MAX: usize = CHAIN_LEN - 1;

/// Base-4 checksum digits `t` for a `d`-symbol word: the least `t` with `4^t > 12d`.
pub const fn checksum_digits(d: usize) -> usize {
    let max = 4 * d * DIGIT_MAX;
    let mut t = 1;
    while (1usize << (W * t)) <= max {
        t += 1;
    }
    t
}

/// Chains of a `d`-symbol QUASI-OTS key: `4d` data digits and the checksum digits.
pub const fn qots_chains(d: usize) -> usize {
    4 * d + checksum_digits(d)
}

/// Permutations of the leaf compression `T_l(PK.seed, ADRS, ends)`.
pub const fn leaf_permutations(d: usize) -> usize {
    permutations(PREFIX_LEN + N * qots_chains(d))
}

const fn checksum_steps(c: usize, t: usize) -> usize {
    let mut steps = 0;
    let mut k = 0;
    while k < t {
        steps += DIGIT_MAX - ((c >> (W * k)) & DIGIT_MAX);
        k += 1;
    }
    steps
}

/// The most permutations any share of a `d`-symbol key costs to verify.
pub const fn max_share_permutations(d: usize) -> usize {
    let t = checksum_digits(d);
    let mut best = 0;
    let mut c = 0;
    while c <= 4 * d * DIGIT_MAX {
        let steps = c + checksum_steps(c, t);
        if steps > best {
            best = steps;
        }
        c += 1;
    }
    best + leaf_permutations(d)
}

/// The expected permutations of a share on a uniformly random word (codeword symbols of a
/// uniformly random statement are uniform): exact, from the distribution of the checksum.
pub fn mean_share_permutations(d: usize) -> f64 {
    let digits = 4 * d;
    let mut dist = vec![1.0f64];
    for _ in 0..digits {
        let mut next = vec![0.0; dist.len() + DIGIT_MAX];
        for (c, &p) in dist.iter().enumerate() {
            for s in 0..=DIGIT_MAX {
                next[c + s] += p / CHAIN_LEN as f64;
            }
        }
        dist = next;
    }
    let t = checksum_digits(d);
    let steps: f64 = dist.iter().enumerate().map(|(c, &p)| p * (c + checksum_steps(c, t)) as f64).sum();
    steps + leaf_permutations(d) as f64
}

/// `(XMSS / share, leanSPHINCS / share)` on [`mean_share_permutations`].
pub fn permutation_ratios(d: usize) -> (f64, f64) {
    let share = mean_share_permutations(d);
    (XMSS_VERIFY_PERMUTATIONS as f64 / share, VERIFY_PERMUTATIONS as f64 / share)
}

/// The WOTS digits of a word: its base-4 digits (most significant first) then the checksum's.
pub fn qots_digits(word: &[u8]) -> Vec<u8> {
    let d = word.len();
    let mut out = Vec::with_capacity(qots_chains(d));
    for &b in word {
        for k in (0..4).rev() {
            out.push((b >> (W * k)) & DIGIT_MAX as u8);
        }
    }
    let c: usize = out.iter().map(|&x| DIGIT_MAX - x as usize).sum();
    let t = checksum_digits(d);
    for k in (0..t).rev() {
        out.push(((c >> (W * k)) & DIGIT_MAX) as u8);
    }
    out
}

/// `VerifyQOTS`: the chain values `chains` complete to the key `vk` on `word` under one-time
/// key `key`, recording every permutation input into `trace`.
pub fn verify_qots(vk: &QuasiVk, key: &OtsKey, word: &[u8], chains: &[Digest], trace: &mut impl KeccakTrace) -> bool {
    if word.is_empty() || chains.len() != qots_chains(word.len()) {
        return false;
    }
    let ends: Vec<Digest> = qots_digits(word)
        .iter()
        .zip(chains)
        .enumerate()
        .map(|(i, (&x, &v))| chain(&vk.pk_seed, key, i, x as usize, DIGIT_MAX - x as usize, v, trace))
        .collect();
    th_digests(&vk.pk_seed, &key.adrs(WOTS_PK), &ends, trace) == vk.ots_pk
}

// ------------------------------------------------------------------------------------------------
// Committee, keys, shares
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuasiError {
    /// Invalid committee parameters or assignment.
    Params(&'static str),
    /// The exhaustive check found an `(f + 1)`-subset covering only `min_covered` positions.
    Coverage { min_covered: usize },
    /// More than [`MAX_COVERAGE_SUBSETS`] subsets: the exact check was not run.
    CoverageTooLarge { subsets: u128 },
    /// The committee needs one verification key per party.
    KeyCount { got: usize, need: usize },
    /// An attestation needs exactly `2f + 1` shares.
    QuorumSize { got: usize, need: usize },
    DuplicateParty(u32),
    UnregisteredParty(u32),
    /// Parties are not in strictly ascending order.
    NonCanonicalOrder,
    ShareLength { party: u32, got: usize },
    /// The share does not verify on the party's word of `c(M)`.
    InvalidShare { party: u32 },
}

/// The outcome of the exact coverage check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coverage {
    /// `(f + 1)`-subsets enumerated.
    pub subsets: u128,
    /// `min |U(H)|` over them.
    pub min_covered: usize,
}

/// Public parameters: `f`, `d`, the instance (one-time key index) and the assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiParams {
    pub f: usize,
    pub d: usize,
    pub instance: u64,
    /// `positions[i] = π_i`, `n = 3f + 1` rows of `d` distinct positions below 96.
    pub positions: Vec<Vec<u8>>,
}

fn binomial(n: usize, k: usize) -> u128 {
    (0..k).fold(1u128, |acc, i| acc * (n - i) as u128 / (i as u128 + 1))
}

impl QuasiParams {
    /// Randomized regime: party `i`'s positions are `d` distinct draws from a `TurboSHAKE256`
    /// stream seeded by the committee seed, `f`, `d` and the instance.
    pub fn randomized(f: usize, d: usize, seed: &[u8; 32], instance: u64) -> Result<Self, QuasiError> {
        Self::check_shape(f, d)?;
        let mut input = POSITIONS_LABEL.to_vec();
        input.extend_from_slice(seed);
        input.extend_from_slice(&(f as u64).to_le_bytes());
        input.extend_from_slice(&(d as u64).to_le_bytes());
        input.extend_from_slice(&instance.to_le_bytes());
        let mut stream_seed = [0u8; 32];
        turboshake256(&input, DOMAIN_RNG, &mut stream_seed);
        let mut rng = XofRng::from_seed(stream_seed);
        let positions = (0..3 * f + 1)
            .map(|_| {
                let mut used = [false; QUASI_CODE_LEN];
                let mut row = Vec::with_capacity(d);
                while row.len() < d {
                    let mut b = [0u8];
                    rng.fill(&mut b);
                    // 192 = 2 * 96: reduce without bias.
                    if b[0] < 2 * QUASI_CODE_LEN as u8 {
                        let p = b[0] % QUASI_CODE_LEN as u8;
                        if !core::mem::replace(&mut used[p as usize], true) {
                            row.push(p);
                        }
                    }
                }
                row
            })
            .collect();
        Ok(Self { f, d, instance, positions })
    }

    /// An explicit regime (e.g. deterministic): `3f + 1` rows of `d` distinct positions.
    pub fn with_positions(f: usize, d: usize, instance: u64, positions: Vec<Vec<u8>>) -> Result<Self, QuasiError> {
        let params = Self { f, d, instance, positions };
        params.validate()?;
        Ok(params)
    }

    /// Check the shape invariants (the fields are public, so every consumer that indexes by them
    /// re-checks): `f >= 1`, `1 <= d <= 96`, `3f + 1` rows of `d` distinct positions below 96.
    pub fn validate(&self) -> Result<(), QuasiError> {
        Self::check_shape(self.f, self.d)?;
        if self.positions.len() != 3 * self.f + 1 {
            return Err(QuasiError::Params("need 3f + 1 assignment rows"));
        }
        for row in &self.positions {
            if row.len() != self.d {
                return Err(QuasiError::Params("an assignment row is not d positions"));
            }
            let mut used = [false; QUASI_CODE_LEN];
            for &p in row {
                if p as usize >= QUASI_CODE_LEN || core::mem::replace(&mut used[p as usize], true) {
                    return Err(QuasiError::Params("positions must be distinct and below 96"));
                }
            }
        }
        Ok(())
    }

    fn check_shape(f: usize, d: usize) -> Result<(), QuasiError> {
        if f == 0 {
            return Err(QuasiError::Params("f must be at least 1"));
        }
        if d == 0 || d > QUASI_CODE_LEN {
            return Err(QuasiError::Params("d must be in 1..=96"));
        }
        Ok(())
    }

    pub fn n(&self) -> usize {
        self.positions.len()
    }

    pub fn quorum(&self) -> usize {
        2 * self.f + 1
    }

    /// `a_i(M)`: party `party`'s symbols of `c(M)`, in assignment order.
    pub fn word(&self, party: u32, statement: &Statement) -> Option<Vec<u8>> {
        let row = self.positions.get(party as usize)?;
        if row.len() != self.d || row.iter().any(|&p| p as usize >= QUASI_CODE_LEN) {
            return None;
        }
        let c = rs_encode(statement);
        Some(row.iter().map(|&p| c[p as usize]).collect())
    }

    /// The one-time key address of `party` in this instance.
    pub fn ots_key(&self, party: u32) -> OtsKey {
        OtsKey { layer: QUASI_LAYER, tree: self.instance, leaf: party }
    }

    /// The exact coverage condition: enumerate every `(f + 1)`-subset `H` and require
    /// `|U(H)| >= 32`. Refuses committees with more than [`MAX_COVERAGE_SUBSETS`] subsets.
    pub fn exact_coverage(&self) -> Result<Coverage, QuasiError> {
        self.validate()?;
        let (n, k) = (self.n(), self.f + 1);
        let subsets = binomial(n, k);
        if subsets > MAX_COVERAGE_SUBSETS {
            return Err(QuasiError::CoverageTooLarge { subsets });
        }
        let masks: Vec<u128> = self.positions.iter().map(|row| row.iter().fold(0u128, |m, &p| m | 1 << p)).collect();
        let mut idx: Vec<usize> = (0..k).collect();
        let mut min_covered = QUASI_CODE_LEN;
        loop {
            let covered = idx.iter().fold(0u128, |m, &i| m | masks[i]).count_ones() as usize;
            min_covered = min_covered.min(covered);
            // Next combination in lexicographic order.
            let Some(j) = (0..k).rev().find(|&j| idx[j] < n - k + j) else { break };
            idx[j] += 1;
            for l in j + 1..k {
                idx[l] = idx[l - 1] + 1;
            }
        }
        if min_covered < QUASI_M {
            return Err(QuasiError::Coverage { min_covered });
        }
        Ok(Coverage { subsets, min_covered })
    }
}

/// A party's verification key: its `PK.seed` and the QUASI-OTS leaf (`T_l` over chain ends).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QuasiVk {
    pub pk_seed: Digest,
    pub ots_pk: Digest,
}

/// The registered committee: parameters and one verification key per party.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiCommittee {
    pub params: QuasiParams,
    pub keys: Vec<QuasiVk>,
}

impl QuasiCommittee {
    pub fn new(params: QuasiParams, keys: Vec<QuasiVk>) -> Result<Self, QuasiError> {
        params.validate()?;
        if keys.len() != params.n() {
            return Err(QuasiError::KeyCount { got: keys.len(), need: params.n() });
        }
        Ok(Self { params, keys })
    }

    /// `Keccak-256` of the canonical encoding of parameters, assignment and keys.
    pub fn digest(&self) -> [u8; 32] {
        let p = &self.params;
        let mut b = COMMITTEE_LABEL.to_vec();
        for v in [p.f as u64, p.d as u64, p.instance, p.n() as u64] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        for row in &p.positions {
            b.extend_from_slice(row);
        }
        for k in &self.keys {
            b.extend_from_slice(&k.pk_seed);
            b.extend_from_slice(&k.ots_pk);
        }
        keccak256(&b)
    }
}

/// A party's one-time signing key for one instance. Signing consumes it.
pub struct QuasiSigningKey {
    party: u32,
    positions: Vec<u8>,
    ots: OtsKey,
    cut: ExpandedKey,
}

impl QuasiSigningKey {
    /// `qKeyGen` for party `party`: `PK.seed` and the chain secrets derive from `sk_seed`.
    pub fn generate(params: &QuasiParams, party: u32, sk_seed: &SecretKey) -> Result<Self, QuasiError> {
        let positions = params.positions.get(party as usize).ok_or(QuasiError::UnregisteredParty(party))?.clone();
        Ok(Self { party, positions, ots: params.ots_key(party), cut: ExpandedKey::new(sk_seed) })
    }

    fn secret(&self, i: usize) -> Digest {
        prf(&self.cut.pk_seed, &self.cut.sk_seed, &self.ots.adrs(WOTS_PRF).with_chain(i as u32))
    }

    pub fn verification_key(&self) -> QuasiVk {
        let pk_seed = self.cut.pk_seed;
        let ends: Vec<Digest> =
            (0..qots_chains(self.positions.len())).map(|i| chain(&pk_seed, &self.ots, i, 0, DIGIT_MAX, self.secret(i), &mut ())).collect();
        QuasiVk { pk_seed, ots_pk: th_digests(&pk_seed, &self.ots.adrs(WOTS_PK), &ends, &mut ()) }
    }

    /// `qShareSign`: sign `a_i(M)`.
    pub fn sign(self, statement: &Statement) -> QuasiShare {
        let c = rs_encode(statement);
        let word: Vec<u8> = self.positions.iter().map(|&p| c[p as usize]).collect();
        self.sign_word(&word).expect("the word has d symbols")
    }

    /// `SignQOTS` on an arbitrary `d`-symbol word.
    pub fn sign_word(self, word: &[u8]) -> Result<QuasiShare, QuasiError> {
        if word.len() != self.positions.len() {
            return Err(QuasiError::Params("a word has d symbols"));
        }
        let pk_seed = self.cut.pk_seed;
        let chains =
            qots_digits(word).iter().enumerate().map(|(i, &x)| chain(&pk_seed, &self.ots, i, 0, x as usize, self.secret(i), &mut ())).collect();
        Ok(QuasiShare { party: self.party, chains })
    }
}

/// A qShare: the party index and its QUASI-OTS chain values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiShare {
    pub party: u32,
    pub chains: Vec<Digest>,
}

impl QuasiShare {
    pub fn byte_len(&self) -> usize {
        4 + N * self.chains.len()
    }
}

/// A qAttest: `2f + 1` shares, parties ascending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiAttestation {
    pub shares: Vec<QuasiShare>,
}

impl QuasiAttestation {
    pub fn byte_len(&self) -> usize {
        self.shares.iter().map(QuasiShare::byte_len).sum()
    }

    pub fn signers(&self) -> Vec<u32> {
        self.shares.iter().map(|s| s.party).collect()
    }
}

/// Exactly `2f + 1` distinct registered parties in ascending order.
pub fn check_signers(committee: &QuasiCommittee, signers: &[u32]) -> Result<(), QuasiError> {
    committee.params.validate()?;
    if committee.keys.len() != committee.params.n() {
        return Err(QuasiError::KeyCount { got: committee.keys.len(), need: committee.params.n() });
    }
    let need = committee.params.quorum();
    if signers.len() != need {
        return Err(QuasiError::QuorumSize { got: signers.len(), need });
    }
    let mut seen = vec![false; committee.params.n()];
    for (k, &p) in signers.iter().enumerate() {
        let slot = seen.get_mut(p as usize).ok_or(QuasiError::UnregisteredParty(p))?;
        if core::mem::replace(slot, true) {
            return Err(QuasiError::DuplicateParty(p));
        }
        if k > 0 && signers[k - 1] > p {
            return Err(QuasiError::NonCanonicalOrder);
        }
    }
    Ok(())
}

/// One share's `VerifyQOTS` on `a_i(M)`, recording every permutation input into `trace`.
pub fn verify_share_traced(committee: &QuasiCommittee, statement: &Statement, share: &QuasiShare, trace: &mut impl KeccakTrace) -> Result<(), QuasiError> {
    let p = &committee.params;
    let vk = committee.keys.get(share.party as usize).ok_or(QuasiError::UnregisteredParty(share.party))?;
    if share.chains.len() != qots_chains(p.d) {
        return Err(QuasiError::ShareLength { party: share.party, got: share.chains.len() });
    }
    let word = p.word(share.party, statement).ok_or(QuasiError::UnregisteredParty(share.party))?;
    if verify_qots(vk, &p.ots_key(share.party), &word, &share.chains, trace) {
        Ok(())
    } else {
        Err(QuasiError::InvalidShare { party: share.party })
    }
}

/// `qVerify`.
pub fn verify_quasi_quorum(committee: &QuasiCommittee, statement: &Statement, attestation: &QuasiAttestation) -> Result<(), QuasiError> {
    check_signers(committee, &attestation.signers())?;
    attestation.shares.iter().try_for_each(|s| verify_share_traced(committee, statement, s, &mut ()))
}

/// `qCombine`: order the shares by party and keep them if they form a valid attestation.
pub fn combine(committee: &QuasiCommittee, statement: &Statement, mut shares: Vec<QuasiShare>) -> Result<QuasiAttestation, QuasiError> {
    shares.sort_by_key(|s| s.party);
    let att = QuasiAttestation { shares };
    verify_quasi_quorum(committee, statement, &att)?;
    Ok(att)
}

// ------------------------------------------------------------------------------------------------
// Wiring and the folded tick
// ------------------------------------------------------------------------------------------------

fn prefix(pk_seed: &Digest, adrs: &Adrs) -> Seg {
    let mut b = pk_seed.to_vec();
    b.extend_from_slice(adrs.as_bytes());
    Seg::Const(b)
}

/// Append one share's QOTS verification on `a_i(M)` as calls, in the order
/// [`verify_share_traced`] performs its permutations (digest indices offset by `calls.len()`).
pub fn append_share_calls(calls: &mut Vec<Call>, committee: &QuasiCommittee, party: u32, statement: &Statement) -> Result<(), QuasiError> {
    let p = &committee.params;
    let vk = committee.keys.get(party as usize).ok_or(QuasiError::UnregisteredParty(party))?;
    let word = p.word(party, statement).ok_or(QuasiError::UnregisteredParty(party))?;
    let key = p.ots_key(party);
    let mut ends = Vec::with_capacity(qots_chains(p.d));
    for (i, &x) in qots_digits(&word).iter().enumerate() {
        let adrs = key.adrs(WOTS_HASH).with_chain(i as u32);
        let mut prev = None;
        for from in x as usize..DIGIT_MAX {
            let cur = prev.map_or(Seg::Free(N), |c| Seg::Digest(c, N));
            calls.push(Call { data: vec![prefix(&vk.pk_seed, &adrs.with_hash(from as u32)), cur], expect: None });
            prev = Some(calls.len() - 1);
        }
        ends.push(prev.map_or(Seg::Free(N), |c| Seg::Digest(c, N)));
    }
    let mut leaf = vec![prefix(&vk.pk_seed, &key.adrs(WOTS_PK))];
    leaf.extend(ends);
    calls.push(Call { data: leaf, expect: Some(vk.ots_pk.to_vec()) });
    Ok(())
}

/// [`append_share_calls`] into a fresh list.
pub fn share_calls(committee: &QuasiCommittee, party: u32, statement: &Statement) -> Result<Vec<Call>, QuasiError> {
    let mut calls = Vec::new();
    append_share_calls(&mut calls, committee, party, statement)?;
    Ok(calls)
}

/// Permutations of one share's verification on `M` (data-dependent through the digits).
pub fn share_permutations(committee: &QuasiCommittee, party: u32, statement: &Statement) -> Result<usize, QuasiError> {
    Ok(total_permutations(&share_calls(committee, party, statement)?))
}

/// The calls of every share of a valid signer set, in signer order.
pub fn quorum_calls(committee: &QuasiCommittee, statement: &Statement, signers: &[u32]) -> Result<Vec<Call>, QuasiError> {
    check_signers(committee, signers)?;
    let mut calls = Vec::new();
    for &p in signers {
        append_share_calls(&mut calls, committee, p, statement)?;
    }
    Ok(calls)
}

/// Committed permutation slots for `permutations`: a power of two, at least 4.
pub fn tick_instances(permutations: usize) -> usize {
    permutations.next_power_of_two().max(4)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuasiTickError {
    Quorum(QuasiError),
    /// More traced inputs than the calls' padded permutation count.
    Inputs { got: usize, instances: usize },
    Tick(TickError),
}

impl From<QuasiError> for QuasiTickError {
    fn from(e: QuasiError) -> Self {
        QuasiTickError::Quorum(e)
    }
}

impl From<TickError> for QuasiTickError {
    fn from(e: TickError) -> Self {
        QuasiTickError::Tick(e)
    }
}

/// A folded attestation: the signer set, one committed `Keccak-GKR` + `BinPcs` opening of every
/// share's verification permutations, and the wiring proof connecting them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiTickProof {
    pub signers: Vec<u32>,
    pub batch: BatchCommitProof,
    pub wiring: WiringProof,
}

impl QuasiTickProof {
    pub fn byte_len(&self) -> usize {
        4 * self.signers.len() + self.batch.to_bytes().len() + self.wiring.byte_len()
    }
}

fn tick_transcript(committee: &QuasiCommittee, statement: &Statement, signers: &[u32]) -> BinTranscript {
    let mut t = BinTranscript::new(TICK_PROTOCOL);
    t.absorb_digest32(b"quasi/committee", &committee.digest());
    t.absorb_header(b"quasi/statement", statement);
    let bytes: Vec<u8> = signers.iter().flat_map(|p| p.to_le_bytes()).collect();
    t.absorb_count(b"quasi/signers", signers.len());
    t.absorb_header(b"quasi/signers", &bytes);
    t
}

/// Verify the attestation natively, trace its permutations and fold them.
pub fn prove_quasi_tick(committee: &QuasiCommittee, statement: &Statement, attestation: &QuasiAttestation) -> Result<QuasiTickProof, QuasiTickError> {
    check_signers(committee, &attestation.signers())?;
    let mut inputs = Vec::new();
    for s in &attestation.shares {
        verify_share_traced(committee, statement, s, &mut inputs)?;
    }
    prove_quasi_tick_traced(committee, statement, &attestation.signers(), &inputs)
}

/// [`prove_quasi_tick`] from explicit traced inputs, unchecked: the proof verifies only if the
/// inputs really are the signers' verifications on `statement`.
pub fn prove_quasi_tick_traced(committee: &QuasiCommittee, statement: &Statement, signers: &[u32], inputs: &[State]) -> Result<QuasiTickProof, QuasiTickError> {
    let calls = quorum_calls(committee, statement, signers)?;
    let instances = tick_instances(total_permutations(&calls));
    if inputs.len() > instances {
        return Err(QuasiTickError::Inputs { got: inputs.len(), instances });
    }
    let mut padded = inputs.to_vec();
    padded.resize(instances, [0u64; 25]);
    let mut t = tick_transcript(committee, statement, signers);
    let (batch, wiring) = prove_wired_calls(&calls, &padded, &mut t)?;
    Ok(QuasiTickProof { signers: signers.to_vec(), batch, wiring })
}

/// The committed permutations are exactly the QOTS verifications of `2f + 1` distinct
/// registered parties on their words of `c(M)`, each ending at the party's registered key.
pub fn verify_quasi_tick(committee: &QuasiCommittee, statement: &Statement, proof: &QuasiTickProof) -> Result<(), QuasiTickError> {
    let calls = quorum_calls(committee, statement, &proof.signers)?;
    let instances = tick_instances(total_permutations(&calls));
    let mut t = tick_transcript(committee, statement, &proof.signers);
    verify_wired_calls(&calls, instances, &proof.batch, &proof.wiring, &mut t)?;
    Ok(())
}

/// Hiding Libra-masked QUASI committee tick proof (hiding `Keccak-GKR` + Libra-masked wiring).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkQuasiTickProof {
    pub signers: Vec<u32>,
    pub batch: ZkBatchCommitProof,
    pub wiring: ZkWiringProof,
}

impl ZkQuasiTickProof {
    pub fn byte_len(&self) -> usize {
        4 * self.signers.len() + self.batch.byte_len() + self.wiring.byte_len()
    }
}

/// Verify the attestation natively, trace its permutations, and fold them in hiding Libra-masked mode.
pub fn prove_zk_quasi_tick(
    committee: &QuasiCommittee,
    statement: &Statement,
    attestation: &QuasiAttestation,
    rng: &mut XofRng,
) -> Result<ZkQuasiTickProof, QuasiTickError> {
    check_signers(committee, &attestation.signers())?;
    let mut inputs = Vec::new();
    for s in &attestation.shares {
        verify_share_traced(committee, statement, s, &mut inputs)?;
    }
    prove_zk_quasi_tick_traced(committee, statement, &attestation.signers(), &inputs, rng)
}

/// [`prove_zk_quasi_tick`] from explicit traced inputs.
pub fn prove_zk_quasi_tick_traced(
    committee: &QuasiCommittee,
    statement: &Statement,
    signers: &[u32],
    inputs: &[State],
    rng: &mut XofRng,
) -> Result<ZkQuasiTickProof, QuasiTickError> {
    let calls = quorum_calls(committee, statement, signers)?;
    let instances = tick_instances(total_permutations(&calls));
    if inputs.len() > instances {
        return Err(QuasiTickError::Inputs { got: inputs.len(), instances });
    }
    let mut padded = inputs.to_vec();
    padded.resize(instances, [0u64; 25]);
    let mut t = tick_transcript(committee, statement, signers);
    let (batch, wiring) = prove_zk_wired_calls(&calls, &padded, rng, &mut t)?;
    Ok(ZkQuasiTickProof { signers: signers.to_vec(), batch, wiring })
}

/// Verify a hiding Libra-masked [`ZkQuasiTickProof`].
pub fn verify_zk_quasi_tick(committee: &QuasiCommittee, statement: &Statement, proof: &ZkQuasiTickProof) -> Result<(), QuasiTickError> {
    let calls = quorum_calls(committee, statement, &proof.signers)?;
    let instances = tick_instances(total_permutations(&calls));
    let mut t = tick_transcript(committee, statement, &proof.signers);
    verify_zk_wired_calls(&calls, instances, &proof.batch, &proof.wiring, &mut t)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wiring::check_direct;
    use dsig_binfield::BinExt;
    use dsig_field::keccak::keccak_f;
    use dsig_field::rng::SplitMix64;
    use dsig_keccak_gkr::stacked_boundary_words;

    fn statement(tag: u8) -> Statement {
        let mut out = [0u8; 32];
        turboshake256(&[tag], DOMAIN_RNG, &mut out);
        out
    }

    fn sk(party: u32, salt: u8) -> SecretKey {
        let mut s = [salt; 32];
        s[..4].copy_from_slice(&party.to_le_bytes());
        s
    }

    fn keys(params: &QuasiParams, salt: u8) -> Vec<QuasiSigningKey> {
        (0..params.n() as u32).map(|i| QuasiSigningKey::generate(params, i, &sk(i, salt)).unwrap()).collect()
    }

    fn committee(params: QuasiParams, salt: u8) -> QuasiCommittee {
        let vks = keys(&params, salt).iter().map(QuasiSigningKey::verification_key).collect();
        QuasiCommittee::new(params, vks).unwrap()
    }

    fn signer(c: &QuasiCommittee, party: u32, salt: u8) -> QuasiSigningKey {
        QuasiSigningKey::generate(&c.params, party, &sk(party, salt)).unwrap()
    }

    /// `n = 4, f = 1, d = 21`, exhaustively covered.
    fn small() -> QuasiCommittee {
        let params = QuasiParams::randomized(1, 21, &[0x51; 32], 3).unwrap();
        params.exact_coverage().unwrap();
        committee(params, 9)
    }

    fn weight(a: &[u8; QUASI_CODE_LEN], b: &[u8; QUASI_CODE_LEN]) -> usize {
        a.iter().zip(b).filter(|(x, y)| x != y).count()
    }

    fn table(states: &[State], instances: usize) -> Vec<u64> {
        let mut inputs = states.to_vec();
        inputs.resize(instances, [0; 25]);
        let outputs: Vec<State> = inputs
            .iter()
            .map(|s| {
                let mut o = *s;
                keccak_f(&mut o);
                o
            })
            .collect();
        stacked_boundary_words(&inputs, &outputs)
    }

    #[test]
    fn quasi_rs_code_is_mds_with_distance_65() {
        for a in 1..=255u8 {
            assert_eq!(gmul(a, gf_inv(a)), 1, "GF(2^8) inverse of {a}");
        }
        let mut rng = SplitMix64::new(7);
        for _ in 0..200 {
            let (mut m1, mut m2) = ([0u8; 32], [0u8; 32]);
            rng.fill(&mut m1);
            rng.fill(&mut m2);
            if m1 == m2 {
                continue;
            }
            assert!(weight(&rs_encode(&m1), &rs_encode(&m2)) >= QUASI_DMIN);
            // Any 32 symbols determine the statement (injectivity, and the coverage threshold).
            let mut pos: Vec<u8> = (0..QUASI_CODE_LEN as u8).collect();
            for i in (1..pos.len()).rev() {
                pos.swap(i, (rng.next_u64() % (i as u64 + 1)) as usize);
            }
            let c = rs_encode(&m1);
            let pts: Vec<(u8, u8)> = pos[..32].iter().map(|&p| (p, c[p as usize])).collect();
            assert_eq!(rs_decode_erasures(&pts), Some(m1));
        }
        // Tightness: the statement difference prod_{r in R} (x + r) over 31 points vanishes
        // exactly on R, so two statements agree on 31 symbols and differ on exactly 65.
        let roots: Vec<u8> = (10..41).collect();
        let mut poly = [0u8; 32];
        poly[0] = 1;
        for (deg, &r) in roots.iter().enumerate() {
            for k in (0..=deg + 1).rev() {
                poly[k] = if k > 0 { poly[k - 1] } else { 0 } ^ gmul(poly[k], r);
            }
        }
        let m1 = statement(1);
        let m2: Statement = core::array::from_fn(|k| m1[k] ^ poly[k]);
        let (c1, c2) = (rs_encode(&m1), rs_encode(&m2));
        assert_eq!(weight(&c1, &c2), QUASI_DMIN);
        assert!(roots.iter().all(|&r| c1[r as usize] == c2[r as usize]));
        // 31 shared points do not decode; malformed point sets are refused.
        let pts: Vec<(u8, u8)> = roots.iter().map(|&p| (p, c1[p as usize])).collect();
        assert_eq!(rs_decode_erasures(&pts), None);
        let mut dup = pts.clone();
        dup.push(pts[0]);
        assert_eq!(rs_decode_erasures(&dup), None);
        let mut far = pts;
        far.push((96, 0));
        assert_eq!(rs_decode_erasures(&far), None);
    }

    #[test]
    fn quasi_exact_coverage_on_deterministic_regimes() {
        // Four disjoint 16-blocks: every pair covers exactly 32.
        let blocks: Vec<Vec<u8>> = (0..4u8).map(|i| (16 * i..16 * i + 16).collect()).collect();
        let ok = QuasiParams::with_positions(1, 16, 0, blocks.clone()).unwrap();
        assert_eq!(ok.exact_coverage(), Ok(Coverage { subsets: 6, min_covered: 32 }));
        // Make parties 0 and 1 share one position: that pair covers 31, and the check says so.
        let mut overlap = blocks;
        overlap[1][0] = 0;
        let bad = QuasiParams::with_positions(1, 16, 0, overlap).unwrap();
        assert_eq!(bad.exact_coverage(), Err(QuasiError::Coverage { min_covered: 31 }));
        // Malformed regimes.
        assert!(QuasiParams::with_positions(1, 2, 0, vec![vec![0, 0], vec![1, 2], vec![3, 4], vec![5, 6]]).is_err());
        assert!(QuasiParams::with_positions(1, 2, 0, vec![vec![0, 96], vec![1, 2], vec![3, 4], vec![5, 6]]).is_err());
        assert!(QuasiParams::with_positions(1, 2, 0, vec![vec![0, 1]; 3]).is_err());
        assert!(QuasiParams::randomized(0, 2, &[0; 32], 0).is_err());
    }

    #[test]
    fn quasi_randomized_coverage_table2_row_and_too_small_d() {
        // Table 2, d = 21: n = 22, f = 7. All C(22, 8) subsets enumerated.
        let row = QuasiParams::randomized(7, 21, &[0xa5; 32], 0).unwrap();
        assert_eq!(row.n(), 22);
        for r in &row.positions {
            let mut s = r.clone();
            s.sort();
            s.dedup();
            assert_eq!(s.len(), 21);
        }
        let cov = row.exact_coverage().unwrap();
        assert_eq!(cov.subsets, 319_770);
        assert!(cov.min_covered >= QUASI_M);
        // With d = 3, 8 parties cover at most 24 < 32 positions.
        let thin = QuasiParams::randomized(7, 3, &[0xa5; 32], 0).unwrap();
        assert!(matches!(thin.exact_coverage(), Err(QuasiError::Coverage { min_covered }) if min_covered <= 24));
        // Too many subsets: refused, not silently approximated.
        let big = QuasiParams::randomized(17, 10, &[0xa5; 32], 0).unwrap();
        assert!(matches!(big.exact_coverage(), Err(QuasiError::CoverageTooLarge { .. })));
        // The seed and instance drive the assignment.
        assert_ne!(row.positions, QuasiParams::randomized(7, 21, &[0xa5; 32], 1).unwrap().positions);
    }

    #[test]
    fn quasi_permutation_accounting_matches_brute_force_and_trace() {
        for d in [1usize, 2] {
            let (mut max, mut sum) = (0usize, 0usize);
            for w in 0..1usize << (8 * d) {
                let word: Vec<u8> = (0..d).map(|k| (w >> (8 * k)) as u8).collect();
                let steps: usize = qots_digits(&word).iter().map(|&x| DIGIT_MAX - x as usize).sum();
                max = max.max(steps);
                sum += steps;
            }
            assert_eq!(max + leaf_permutations(d), max_share_permutations(d));
            let mean = sum as f64 / (1u64 << (8 * d)) as f64 + leaf_permutations(d) as f64;
            assert!((mean - mean_share_permutations(d)).abs() < 1e-9);
        }
        assert_eq!(qots_chains(21), 88);
        assert_eq!(qots_chains(2), 11);
        let c = small();
        let m = statement(2);
        for party in 0..c.params.n() as u32 {
            let share = signer(&c, party, 9).sign(&m);
            let mut trace = Vec::new();
            verify_share_traced(&c, &m, &share, &mut trace).unwrap();
            assert_eq!(trace.len(), share_permutations(&c, party, &m).unwrap());
            assert!(trace.len() <= max_share_permutations(21));
        }
        // The honest ratios: at d = 21 a share costs more than XMSS, at d = 2 about 4.3x less.
        let (x21, s21) = permutation_ratios(21);
        assert!(x21 < 1.0 && s21 > 3.0);
        let (x2, s2) = permutation_ratios(2);
        assert!(x2 > 4.0 && s2 > 25.0);
    }

    #[test]
    fn quasi_quorum_accepts_honest_and_rejects_each_fault() {
        let c = small();
        let m = statement(3);
        let other = statement(4);
        let need = c.params.quorum();
        let share = |p: u32| signer(&c, p, 9).sign(&m);
        // Combine orders the shares; the attestation verifies.
        let att = combine(&c, &m, vec![share(3), share(0), share(2)]).unwrap();
        assert_eq!(att.signers(), vec![0, 2, 3]);
        verify_quasi_quorum(&c, &m, &att).unwrap();
        assert!(verify_quasi_quorum(&c, &other, &att).is_err());

        // A share on another statement verifies there, and nowhere else.
        let foreign = signer(&c, 2, 9).sign(&other);
        verify_share_traced(&c, &other, &foreign, &mut ()).unwrap();
        let mut bad = att.clone();
        bad.shares[1] = foreign;
        assert_eq!(verify_quasi_quorum(&c, &m, &bad), Err(QuasiError::InvalidShare { party: 2 }));

        // A corrupt party signs its word with one symbol flipped: a valid QOTS signature on that
        // word, rejected because the word conflicts with c(M).
        let mut word = c.params.word(3, &m).unwrap();
        word[5] ^= 0x40;
        let flipped = signer(&c, 3, 9).sign_word(&word).unwrap();
        assert!(verify_qots(&c.keys[3], &c.params.ots_key(3), &word, &flipped.chains, &mut ()));
        let mut bad = att.clone();
        bad.shares[2] = flipped;
        assert_eq!(verify_quasi_quorum(&c, &m, &bad), Err(QuasiError::InvalidShare { party: 3 }));

        // Quorum size.
        let mut few = att.clone();
        few.shares.pop();
        assert_eq!(verify_quasi_quorum(&c, &m, &few), Err(QuasiError::QuorumSize { got: need - 1, need }));
        let mut many = att.clone();
        many.shares.insert(1, share(1));
        assert_eq!(verify_quasi_quorum(&c, &m, &many), Err(QuasiError::QuorumSize { got: need + 1, need }));
        // A duplicate party (two copies of one valid share) and an unregistered one.
        let dup = QuasiAttestation { shares: vec![share(0), share(2), share(2)] };
        assert_eq!(verify_quasi_quorum(&c, &m, &dup), Err(QuasiError::DuplicateParty(2)));
        let mut stranger = share(3);
        stranger.party = 4;
        let unreg = QuasiAttestation { shares: vec![share(0), share(2), stranger] };
        assert_eq!(verify_quasi_quorum(&c, &m, &unreg), Err(QuasiError::UnregisteredParty(4)));
        let unordered = QuasiAttestation { shares: vec![share(2), share(0), share(3)] };
        assert_eq!(verify_quasi_quorum(&c, &m, &unordered), Err(QuasiError::NonCanonicalOrder));
        // A committee whose public fields were edited out of shape is refused, not indexed.
        let mut broken = c.clone();
        broken.params.positions[0][0] = 200;
        assert!(matches!(verify_quasi_quorum(&broken, &m, &att), Err(QuasiError::Params(_))));
        let mut broken = c.clone();
        broken.params.positions[1].pop();
        assert!(matches!(verify_quasi_quorum(&broken, &m, &att), Err(QuasiError::Params(_))));

        // A tampered chain value, and a truncated share.
        let mut bad = att.clone();
        bad.shares[0].chains[17][3] ^= 1;
        assert_eq!(verify_quasi_quorum(&c, &m, &bad), Err(QuasiError::InvalidShare { party: 0 }));
        let mut bad = att.clone();
        bad.shares[0].chains.pop();
        assert_eq!(verify_quasi_quorum(&c, &m, &bad), Err(QuasiError::ShareLength { party: 0, got: 87 }));

        // The keys are bound to party and instance: another instance's key does not verify.
        let moved = QuasiParams { instance: 4, ..c.params.clone() };
        let share0 = QuasiSigningKey::generate(&moved, 0, &sk(0, 9)).unwrap().sign(&m);
        assert_eq!(verify_share_traced(&c, &m, &share0, &mut ()), Err(QuasiError::InvalidShare { party: 0 }));
        assert_eq!(QuasiCommittee::new(c.params.clone(), c.keys[..3].to_vec()), Err(QuasiError::KeyCount { got: 3, need: 4 }));
    }

    #[test]
    fn quasi_table2_committee_quorum() {
        let params = QuasiParams::randomized(7, 21, &[0xa5; 32], 0).unwrap();
        params.exact_coverage().unwrap();
        let c = committee(params, 1);
        let m = statement(5);
        let shares: Vec<QuasiShare> = (0..22u32).step_by(2).chain([1, 3, 5, 7]).map(|p| signer(&c, p, 1).sign(&m)).collect();
        let att = combine(&c, &m, shares).unwrap();
        assert_eq!(att.shares.len(), 15);
        assert_eq!(att.byte_len(), 15 * (4 + 88 * N));
        assert!(verify_quasi_quorum(&c, &statement(6), &att).is_err());
    }

    #[test]
    fn quasi_tick_round_trip_and_bindings() {
        let c = small();
        let m = statement(7);
        let att = combine(&c, &m, (0..3u32).map(|p| signer(&c, p, 9).sign(&m)).collect()).unwrap();
        let proof = prove_quasi_tick(&c, &m, &att).unwrap();
        verify_quasi_tick(&c, &m, &proof).unwrap();
        assert!(proof.byte_len() > 0);

        // Reference oracle: the traced table satisfies the call graph directly.
        let calls = quorum_calls(&c, &m, &att.signers()).unwrap();
        let mut trace = Vec::new();
        for s in &att.shares {
            verify_share_traced(&c, &m, s, &mut trace).unwrap();
        }
        assert_eq!(trace.len(), total_permutations(&calls));
        let instances = tick_instances(trace.len());
        check_direct(&calls, &table(&trace, instances), instances).unwrap();

        // Bound to the statement, the signer set and the committee; proof fields are checked.
        // (the transcript binds them, so the GKR challenges no longer match the proof).
        assert_eq!(verify_quasi_tick(&c, &statement(8), &proof), Err(QuasiTickError::Tick(TickError::Rejected)));
        let mut moved = proof.clone();
        moved.signers = vec![0, 1, 3];
        assert_eq!(verify_quasi_tick(&c, &m, &moved), Err(QuasiTickError::Tick(TickError::Rejected)));
        let mut few = proof.clone();
        few.signers.pop();
        assert!(matches!(verify_quasi_tick(&c, &m, &few), Err(QuasiTickError::Quorum(QuasiError::QuorumSize { .. }))));
        let mut rekeyed = c.clone();
        rekeyed.keys[1].ots_pk[0] ^= 1;
        assert_eq!(verify_quasi_tick(&rekeyed, &m, &proof), Err(QuasiTickError::Tick(TickError::Rejected)));
        let mut bad = proof;
        bad.wiring.table_eval += BinExt::ONE;
        assert!(matches!(verify_quasi_tick(&c, &m, &bad), Err(QuasiTickError::Tick(TickError::Wiring(_)))));
    }

    /// regression: valid `Keccak-f` pairs of the same signers' honest verifications on another
    /// statement fold into a proof for that statement, and are rejected for `M`.
    #[test]
    fn regression_quasi_tick_rejects_pairs_from_another_statement() {
        let c = small();
        let (m, other) = (statement(9), statement(10));
        let signers = [0u32, 1, 2];
        let foreign = combine(&c, &other, signers.iter().map(|&p| signer(&c, p, 9).sign(&other)).collect()).unwrap();
        let mut trace = Vec::new();
        for s in &foreign.shares {
            verify_share_traced(&c, &other, s, &mut trace).unwrap();
        }
        // The pairs are a genuine verification of `other`.
        let there = prove_quasi_tick_traced(&c, &other, &signers, &trace).unwrap();
        verify_quasi_tick(&c, &other, &there).unwrap();

        let calls = quorum_calls(&c, &m, &signers).unwrap();
        let instances = tick_instances(total_permutations(&calls));
        assert!(trace.len() <= instances, "fixture: the foreign trace fits the table of M");
        assert!(check_direct(&calls, &table(&trace, instances), instances).is_err());
        // Every pair is a valid permutation, so the GKR accepts; the wiring sumcheck rejects.
        let forged = prove_quasi_tick_traced(&c, &m, &signers, &trace).unwrap();
        assert!(matches!(verify_quasi_tick(&c, &m, &forged), Err(QuasiTickError::Tick(TickError::Wiring(_)))));
    }

    #[test]
    fn zk_quasi_tick_round_trip_hides_and_rejects_tamper() {
        let params = QuasiParams::randomized(1, 8, &[0x12; 32], 3).unwrap();
        let c = committee(params, 5);
        let m = statement(11);
        let att = combine(&c, &m, (0..3u32).map(|p| signer(&c, p, 5).sign(&m)).collect()).unwrap();
        let p1 = prove_zk_quasi_tick(&c, &m, &att, &mut XofRng::from_seed([0x10; 32])).unwrap();
        let p2 = prove_zk_quasi_tick(&c, &m, &att, &mut XofRng::from_seed([0x20; 32])).unwrap();
        verify_zk_quasi_tick(&c, &m, &p1).unwrap();
        verify_zk_quasi_tick(&c, &m, &p2).unwrap();
        assert_ne!(p1.batch.table_commitment, p2.batch.table_commitment);
        assert_ne!(p1.batch.mask_commitment, p2.batch.mask_commitment);
        assert!(verify_zk_quasi_tick(&c, &statement(12), &p1).is_err());
        let mut bad = p1;
        bad.wiring.table_eval_masked += BinExt::ONE;
        assert!(verify_zk_quasi_tick(&c, &m, &bad).is_err());
    }
}
