//! QUASI quorum attestation of a pre-validated statement (ePrint 2026/2810), on the
//! `leanSPHINCS` hash, and its folding into one wired `Keccak-GKR` proof.
//!
//! A 256-bit statement digest is `m = 32` symbols over `GF(2^8)`, Reed–Solomon encoded to
//! `m^ = 96` symbols (expansion 3, minimum distance 65). Party `i` of a committee of `n >= 3f + 1`
//! owns `d` public codeword positions and a one-time key; its share ([`QuasiShare`]) is a one-time
//! signature of the `d` codeword symbols at its positions. Any `2f + 1` valid shares of distinct
//! parties form an attestation ([`verify_quasi_quorum`]).
//!
//! # QUASI-OTS
//!
//! The paper authenticates the concatenated `8d`-bit word with WOTS "including its checksum"
//! (§3.1). This module does exactly that with the `leanSPHINCS` chain function and addresses
//! ([`OtsKey`], `w = 2`): `4d` base-4 word digits plus the base-4 digits of the checksum
//! `sum (3 - digit)`. It deliberately does not use the WOTS+C target-sum encoding of
//! [`crate::xmss`]: WOTS+C signs a counter-randomised hash of the message, so on a `8d`-bit word
//! its codeword would carry only `8d` bits of collision resistance, whereas the checksum form
//! needs a chain preimage for any other word. A verification costs `sum (3 - digit)` chain steps
//! plus `ceil((48 + 16 v + 1) / 136)` permutations for the public-key hash; for `d = 3` that is
//! `v = 15` chains and about 26 permutations against 515 for a `leanSPHINCS` verification and 82
//! for [`crate::xmss`] ([`QuasiParams::expected_permutations`]).
//!
//! # Security conditions (from the paper, not checked by verification)
//!
//! Weak-`f`-unforgeability needs the coverage condition: every `f + 1` parties cover at least
//! `m` positions ([`QuasiCommittee::coverage_holds`] decides it exhaustively for small
//! committees; for the randomized assignment at scale the paper bounds its failure probability,
//! e.g. `f >= 103` for `d = 3`). Each one-time key signs one statement; the scheme attests a
//! statement the honest parties pre-validated and is not a signature on arbitrary messages.
//!
//! # Tick folding
//!
//! [`prove_quasi_tick`] traces the `2f + 1` share verifications and proves them with one
//! committed `Keccak-GKR` and the [`crate::wiring`] sumcheck: every chain step carries the
//! previous digest under its address, the public-key hash absorbs the chain ends, and its digest
//! is the party's registered key. The digits are public (they come from the codeword), so
//! [`verify_quasi_tick`] needs the committee, the statement and the signer set only.

use dsig_binfield::BinTranscript;
use dsig_field::keccak::{Digest as WideDigest, State, hash_leaf, permutations, turboshake256};
use dsig_keccak_gkr::BatchCommitProof;

use crate::sphincs::hash::{KeccakTrace, PREFIX_LEN, WOTS_HASH, WOTS_PK, WOTS_PRF, prf, th_digests};
use crate::sphincs::wots::{self, OtsKey};
use crate::sphincs::{CHAIN_LEN, Digest, N, SecretKey, W};
use crate::symphony_tick::{TickError, prove_wired_calls, verify_wired_calls};
use crate::wiring::{Call, Seg, WiringProof};

/// Statement symbols (`256 / 8`).
pub const STATEMENT_SYMBOLS: usize = 32;
/// Codeword symbols (expansion 3).
pub const CODEWORD_SYMBOLS: usize = 96;
/// A pre-validated statement digest.
pub type Statement = [u8; STATEMENT_SYMBOLS];
pub type Codeword = [u8; CODEWORD_SYMBOLS];

const DOMAIN_ASSIGN: u8 = 0x51;
const QUASI_PROTOCOL: &[u8] = b"dsig-agg/quasi-tick/v1";

// ------------------------------------------------------------------------------------------------
// GF(2^8) Reed–Solomon
// ------------------------------------------------------------------------------------------------

/// `GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)` multiplication.
pub const fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0u8;
    while b != 0 {
        if b & 1 == 1 {
            r ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1B;
        }
        b >>= 1;
    }
    r
}

const fn gf256_inv(a: u8) -> u8 {
    // a^254.
    let mut r = 1u8;
    let mut i = 0;
    while i < 254 {
        r = gf256_mul(r, a);
        i += 1;
    }
    r
}

/// `LAGRANGE[j][i] = L_i(j)`: the basis polynomial of statement point `i` at codeword point `j`
/// (points are the field elements `0..96`; the code is systematic on `0..32`).
const LAGRANGE: [[u8; STATEMENT_SYMBOLS]; CODEWORD_SYMBOLS] = {
    let mut t = [[0u8; STATEMENT_SYMBOLS]; CODEWORD_SYMBOLS];
    let mut j = 0;
    while j < CODEWORD_SYMBOLS {
        let mut i = 0;
        while i < STATEMENT_SYMBOLS {
            let (mut num, mut den) = (1u8, 1u8);
            let mut k = 0;
            while k < STATEMENT_SYMBOLS {
                if k != i {
                    num = gf256_mul(num, j as u8 ^ k as u8);
                    den = gf256_mul(den, i as u8 ^ k as u8);
                }
                k += 1;
            }
            t[j][i] = gf256_mul(num, gf256_inv(den));
            i += 1;
        }
        j += 1;
    }
    t
};

/// The `[96, 32, 65]` Reed–Solomon codeword of `statement`: the degree-`< 32` polynomial through
/// `(i, statement[i])` evaluated at `0..96`.
pub fn encode(statement: &Statement) -> Codeword {
    core::array::from_fn(|j| LAGRANGE[j].iter().zip(statement).fold(0, |acc, (&l, &s)| acc ^ gf256_mul(l, s)))
}

// ------------------------------------------------------------------------------------------------
// Parameters, committee
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuasiParams {
    /// Parties.
    pub n: usize,
    /// Corruption bound (`n >= 3f + 1`).
    pub f: usize,
    /// Symbols authenticated per share.
    pub d: usize,
}

impl QuasiParams {
    pub fn new(n: usize, f: usize, d: usize) -> Option<Self> {
        (f >= 1 && n >= 3 * f + 1 && (1..=STATEMENT_SYMBOLS).contains(&d) && n <= u32::MAX as usize).then_some(Self { n, f, d })
    }

    pub fn quorum(&self) -> usize {
        2 * self.f + 1
    }

    /// Base-4 digits of the word.
    pub fn word_digits(&self) -> usize {
        8 * self.d / W
    }

    /// Base-4 digits of the checksum `sum (3 - digit) <= 3 * word_digits`.
    pub fn checksum_digits(&self) -> usize {
        let max = (CHAIN_LEN - 1) * self.word_digits();
        let mut digits = 0;
        let mut cap = 1usize;
        while cap <= max {
            cap *= CHAIN_LEN;
            digits += 1;
        }
        digits
    }

    /// Chains of a one-time key.
    pub fn chains(&self) -> usize {
        self.word_digits() + self.checksum_digits()
    }

    /// Permutations of the public-key hash over the chain ends.
    pub fn key_hash_permutations(&self) -> usize {
        permutations(PREFIX_LEN + N * self.chains())
    }

    /// Mean permutations of a share verification over uniform digits (1.5 steps per chain).
    pub fn expected_permutations(&self) -> f64 {
        1.5 * self.chains() as f64 + self.key_hash_permutations() as f64
    }
}

/// A party's public record: its hash seed and one-time key address, its codeword positions, and
/// its one-time verification key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiVerifyingKey {
    pub pk_seed: Digest,
    pub key: OtsKey,
    pub positions: Vec<u8>,
    pub vk: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiCommittee {
    pub params: QuasiParams,
    pub parties: Vec<QuasiVerifyingKey>,
}

/// A party's signing key for one statement.
pub struct QuasiSigningKey {
    sk_seed: SecretKey,
    pub public: QuasiVerifyingKey,
}

/// A qShare: one chain value per digit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuasiShare {
    pub chain_values: Vec<Digest>,
}

impl QuasiShare {
    pub fn byte_len(&self) -> usize {
        N * self.chain_values.len()
    }
}

/// The randomized assignment: `d` distinct positions per party, expanded from a public seed
/// (rejection-sampled bytes below 96, so each party's set is uniform over `d`-subsets in order).
pub fn randomized_positions(seed: &[u8; 32], party: usize, d: usize) -> Vec<u8> {
    let mut input = seed.to_vec();
    input.extend_from_slice(&(party as u64).to_le_bytes());
    let mut out = Vec::with_capacity(d);
    let mut block = 0u64;
    while out.len() < d {
        let mut inp = input.clone();
        inp.extend_from_slice(&block.to_le_bytes());
        let mut bytes = [0u8; 64];
        turboshake256(&inp, DOMAIN_ASSIGN, &mut bytes);
        for &b in &bytes {
            if (b as usize) < CODEWORD_SYMBOLS && !out.contains(&b) && out.len() < d {
                out.push(b);
            }
        }
        block += 1;
    }
    out
}

/// The cyclic assignment: party `i` owns positions `i d .. i d + d (mod 96)`. Any `k` parties
/// with `k d <= 96` consecutive-free indices cover `k d` positions, so coverage is checkable by
/// [`QuasiCommittee::coverage_holds`] and holds for every `f + 1` parties when `n d <= 96` and
/// `(f + 1) d >= 32`.
pub fn cyclic_positions(party: usize, d: usize) -> Vec<u8> {
    (0..d).map(|t| ((party * d + t) % CODEWORD_SYMBOLS) as u8).collect()
}

/// The digits of a party's word: `4d` base-4 digits of its symbols (most significant first
/// within each symbol), then the checksum digits (most significant first).
pub fn share_digits(params: &QuasiParams, positions: &[u8], codeword: &Codeword) -> Vec<u8> {
    let mut digits = Vec::with_capacity(params.chains());
    for &p in positions {
        let s = codeword[p as usize];
        digits.extend((0..8 / W).map(|k| (s >> (8 - W * (k + 1))) & (CHAIN_LEN as u8 - 1)));
    }
    let checksum: usize = digits.iter().map(|&x| CHAIN_LEN - 1 - x as usize).sum();
    let cs = params.checksum_digits();
    digits.extend((0..cs).map(|k| ((checksum >> (W * (cs - 1 - k))) & (CHAIN_LEN - 1)) as u8));
    digits
}

impl QuasiSigningKey {
    /// Key generation for the one-time key at `key` with the given positions.
    pub fn generate(params: &QuasiParams, sk_seed: &SecretKey, key: OtsKey, positions: Vec<u8>) -> Self {
        assert_eq!(positions.len(), params.d);
        let pk_seed = crate::sphincs::ExpandedKey::new(sk_seed).pk_seed;
        let ends: Vec<Digest> = (0..params.chains())
            .map(|i| wots::chain(&pk_seed, &key, i, 0, CHAIN_LEN - 1, Self::secret(&pk_seed, sk_seed, &key, i), &mut ()))
            .collect();
        let vk = th_digests(&pk_seed, &key.adrs(WOTS_PK), &ends, &mut ());
        Self { sk_seed: *sk_seed, public: QuasiVerifyingKey { pk_seed, key, positions, vk } }
    }

    fn secret(pk_seed: &Digest, sk_seed: &SecretKey, key: &OtsKey, i: usize) -> Digest {
        prf(pk_seed, sk_seed, &key.adrs(WOTS_PRF).with_chain(i as u32))
    }

    /// `qShareSign`: sign the party's symbols of `c(statement)`. One call per key.
    pub fn sign(&self, params: &QuasiParams, statement: &Statement) -> QuasiShare {
        let p = &self.public;
        let digits = share_digits(params, &p.positions, &encode(statement));
        let chain_values = digits
            .iter()
            .enumerate()
            .map(|(i, &x)| wots::chain(&p.pk_seed, &p.key, i, 0, x as usize, Self::secret(&p.pk_seed, &self.sk_seed, &p.key, i), &mut ()))
            .collect();
        QuasiShare { chain_values }
    }
}

impl QuasiCommittee {
    pub fn new(params: QuasiParams, parties: Vec<QuasiVerifyingKey>) -> Option<Self> {
        let ok = parties.len() == params.n
            && parties.iter().all(|p| {
                p.positions.len() == params.d
                    && p.positions.iter().all(|&x| (x as usize) < CODEWORD_SYMBOLS)
                    && p.positions.iter().enumerate().all(|(a, x)| !p.positions[..a].contains(x))
            });
        ok.then_some(Self { params, parties })
    }

    /// `TurboSHAKE256` digest of the parameters and every party record.
    pub fn digest(&self) -> WideDigest {
        let mut b = Vec::with_capacity(32 + self.parties.len() * (64 + self.params.d));
        for x in [self.params.n, self.params.f, self.params.d] {
            b.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for p in &self.parties {
            b.extend_from_slice(&p.pk_seed);
            b.extend_from_slice(&(p.key.layer as u64).to_le_bytes());
            b.extend_from_slice(&p.key.tree.to_le_bytes());
            b.extend_from_slice(&p.key.leaf.to_le_bytes());
            b.extend_from_slice(&p.positions);
            b.extend_from_slice(&p.vk);
        }
        hash_leaf(&b)
    }

    /// The coverage condition, decided exhaustively: every `f + 1` parties cover at least 32
    /// positions. `None` if there are more than `limit` subsets to check.
    pub fn coverage_holds(&self, limit: u64) -> Option<bool> {
        let (n, k) = (self.params.n, self.params.f + 1);
        let mut count = 1u64;
        for i in 0..k {
            count = count.checked_mul((n - i) as u64)? / (i as u64 + 1);
            if count > limit {
                return None;
            }
        }
        let masks: Vec<u128> = self.parties.iter().map(|p| p.positions.iter().fold(0u128, |m, &x| m | 1 << x)).collect();
        let mut idx: Vec<usize> = (0..k).collect();
        loop {
            let covered = idx.iter().fold(0u128, |m, &i| m | masks[i]).count_ones() as usize;
            if covered < STATEMENT_SYMBOLS {
                return Some(false);
            }
            // Next k-subset in lexicographic order.
            let Some(pos) = (0..k).rev().find(|&t| idx[t] != t + n - k) else {
                return Some(true);
            };
            idx[pos] += 1;
            for t in pos + 1..k {
                idx[t] = idx[t - 1] + 1;
            }
        }
    }
}

/// `VerifyQOTS` of `party`'s share against the codeword, recording every permutation input.
pub fn verify_share_traced(
    committee: &QuasiCommittee,
    party: usize,
    codeword: &Codeword,
    share: &QuasiShare,
    trace: &mut impl KeccakTrace,
) -> bool {
    let params = &committee.params;
    let Some(p) = committee.parties.get(party) else {
        return false;
    };
    if share.chain_values.len() != params.chains() {
        return false;
    }
    let digits = share_digits(params, &p.positions, codeword);
    let ends: Vec<Digest> = digits
        .iter()
        .zip(&share.chain_values)
        .enumerate()
        .map(|(i, (&x, &v))| wots::chain(&p.pk_seed, &p.key, i, x as usize, CHAIN_LEN - 1 - x as usize, v, trace))
        .collect();
    th_digests(&p.pk_seed, &p.key.adrs(WOTS_PK), &ends, trace) == p.vk
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuasiError {
    /// Not exactly `2f + 1` shares.
    QuorumSize,
    /// A signer index is out of range or repeated.
    Signers,
    /// Share `index` (in attestation order) does not verify.
    InvalidShare { index: usize },
    Tick(TickError),
}

fn check_signers(committee: &QuasiCommittee, signers: impl ExactSizeIterator<Item = u32> + Clone) -> Result<(), QuasiError> {
    if signers.len() != committee.params.quorum() {
        return Err(QuasiError::QuorumSize);
    }
    let mut seen = vec![false; committee.params.n];
    for s in signers {
        match seen.get_mut(s as usize) {
            Some(x) if !*x => *x = true,
            _ => return Err(QuasiError::Signers),
        }
    }
    Ok(())
}

/// `qVerify`: exactly `2f + 1` distinct registered parties, each share a valid one-time signature
/// of that party's symbols of `c(statement)`.
pub fn verify_quasi_quorum(committee: &QuasiCommittee, statement: &Statement, attestation: &[(u32, QuasiShare)]) -> Result<(), QuasiError> {
    check_signers(committee, attestation.iter().map(|(i, _)| *i))?;
    let codeword = encode(statement);
    for (index, (party, share)) in attestation.iter().enumerate() {
        if !verify_share_traced(committee, *party as usize, &codeword, share, &mut ()) {
            return Err(QuasiError::InvalidShare { index });
        }
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------
// Tick folding
// ------------------------------------------------------------------------------------------------

/// Append the call graph of `party`'s share verification, in [`verify_share_traced`] order.
pub fn append_share_calls(calls: &mut Vec<Call>, committee: &QuasiCommittee, party: usize, codeword: &Codeword) {
    let p = &committee.parties[party];
    let prefix = |adrs: &crate::sphincs::Adrs| {
        let mut b = p.pk_seed.to_vec();
        b.extend_from_slice(adrs.as_bytes());
        Seg::Const(b)
    };
    let digits = share_digits(&committee.params, &p.positions, codeword);
    let mut key_data = vec![prefix(&p.key.adrs(WOTS_PK))];
    for (i, &x) in digits.iter().enumerate() {
        let adrs = p.key.adrs(WOTS_HASH).with_chain(i as u32);
        let mut prev: Option<usize> = None;
        for from in x as usize..CHAIN_LEN - 1 {
            let cur = prev.map_or(Seg::Free(N), Seg::Digest);
            calls.push(Call { data: vec![prefix(&adrs.with_hash(from as u32)), cur], expect: None });
            prev = Some(calls.len() - 1);
        }
        key_data.push(prev.map_or(Seg::Free(N), Seg::Digest));
    }
    calls.push(Call { data: key_data, expect: Some(p.vk) });
}

/// A folded attestation: the signer set and one wired `Keccak-GKR` proof of their share
/// verifications. The shares themselves are not part of the proof.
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

fn tick_transcript(committee: &QuasiCommittee, statement: &Statement, anchor: &WideDigest, signers: &[u32]) -> BinTranscript {
    let mut t = BinTranscript::new(QUASI_PROTOCOL);
    t.absorb_digest(b"quasi-anchor", anchor);
    t.absorb_digest(b"quasi-committee", &committee.digest());
    t.absorb(b"quasi-statement", statement);
    let bytes: Vec<u8> = signers.iter().flat_map(|s| s.to_le_bytes()).collect();
    t.absorb(b"quasi-signers", &(signers.len() as u64).to_le_bytes());
    t.absorb(b"quasi-signers", &bytes);
    t
}

fn tick_calls(committee: &QuasiCommittee, codeword: &Codeword, signers: &[u32]) -> (Vec<Call>, usize) {
    let mut calls = Vec::new();
    for &s in signers {
        append_share_calls(&mut calls, committee, s as usize, codeword);
    }
    let instances = crate::wiring::total_permutations(&calls).next_power_of_two().max(4);
    (calls, instances)
}

/// Permutations of the share verifications of `signers` on `statement` (public: the digits come
/// from the codeword).
pub fn tick_permutations(committee: &QuasiCommittee, statement: &Statement, signers: &[u32]) -> usize {
    crate::wiring::total_permutations(&tick_calls(committee, &encode(statement), signers).0)
}

/// Fold an attestation into one wired `Keccak-GKR` proof (checks the attestation first).
pub fn prove_quasi_tick(
    committee: &QuasiCommittee,
    statement: &Statement,
    anchor: &WideDigest,
    attestation: &[(u32, QuasiShare)],
) -> Result<QuasiTickProof, QuasiError> {
    check_signers(committee, attestation.iter().map(|(i, _)| *i))?;
    let codeword = encode(statement);
    let mut inputs: Vec<State> = Vec::new();
    for (index, (party, share)) in attestation.iter().enumerate() {
        if !verify_share_traced(committee, *party as usize, &codeword, share, &mut inputs) {
            return Err(QuasiError::InvalidShare { index });
        }
    }
    let signers: Vec<u32> = attestation.iter().map(|(i, _)| *i).collect();
    prove_quasi_tick_traced(committee, statement, anchor, &signers, inputs)
}

/// [`prove_quasi_tick`] from explicit traced permutation inputs, unchecked: the proof verifies
/// only if the inputs really are the signers' share verifications.
pub fn prove_quasi_tick_traced(
    committee: &QuasiCommittee,
    statement: &Statement,
    anchor: &WideDigest,
    signers: &[u32],
    mut inputs: Vec<State>,
) -> Result<QuasiTickProof, QuasiError> {
    check_signers(committee, signers.iter().copied())?;
    let (calls, instances) = tick_calls(committee, &encode(statement), signers);
    if inputs.len() > instances {
        return Err(QuasiError::Tick(TickError::WitnessShape(0)));
    }
    inputs.resize(instances, [0u64; 25]);
    let mut t = tick_transcript(committee, statement, anchor, signers);
    let (batch, wiring) = prove_wired_calls(&calls, &inputs, &mut t).map_err(QuasiError::Tick)?;
    Ok(QuasiTickProof { signers: signers.to_vec(), batch, wiring })
}

/// Verify a folded attestation: `2f + 1` distinct parties, and the committed permutations are
/// their share verifications on `c(statement)`, each ending at the party's registered key.
pub fn verify_quasi_tick(committee: &QuasiCommittee, statement: &Statement, anchor: &WideDigest, proof: &QuasiTickProof) -> Result<(), QuasiError> {
    check_signers(committee, proof.signers.iter().copied())?;
    let (calls, instances) = tick_calls(committee, &encode(statement), &proof.signers);
    let mut t = tick_transcript(committee, statement, anchor, &proof.signers);
    verify_wired_calls(&calls, instances, &proof.batch, &proof.wiring, &mut t).map_err(QuasiError::Tick)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `n = 7, f = 2, d = 11`, cyclic positions: any 3 parties cover 33 >= 32 positions.
    fn committee() -> (QuasiCommittee, Vec<QuasiSigningKey>) {
        let params = QuasiParams::new(7, 2, 11).unwrap();
        let keys: Vec<QuasiSigningKey> = (0..7)
            .map(|i| {
                let key = OtsKey { layer: 0, tree: 40 + i as u64, leaf: 3 };
                QuasiSigningKey::generate(&params, &[i as u8 + 1; 32], key, cyclic_positions(i, 11))
            })
            .collect();
        let c = QuasiCommittee::new(params, keys.iter().map(|k| k.public.clone()).collect()).unwrap();
        (c, keys)
    }

    fn attest(c: &QuasiCommittee, keys: &[QuasiSigningKey], m: &Statement, who: &[u32]) -> Vec<(u32, QuasiShare)> {
        who.iter().map(|&i| (i, keys[i as usize].sign(&c.params, m))).collect()
    }

    #[test]
    fn reed_solomon_is_systematic_with_distance_65() {
        let a: Statement = core::array::from_fn(|i| (i * 37 + 5) as u8);
        let ca = encode(&a);
        assert_eq!(ca[..32], a);
        // Linear code: the distance is the minimum weight; single-symbol statements and a
        // pseudo-random sample all have weight >= 65.
        for i in 0..32 {
            let mut e = [0u8; 32];
            e[i] = 1;
            assert!(encode(&e).iter().filter(|&&x| x != 0).count() >= 65);
        }
        let mut b = a;
        b[7] ^= 0x40;
        let diff = ca.iter().zip(encode(&b)).filter(|(x, y)| **x != *y).count();
        assert!(diff >= 65, "{diff}");
        // Evaluation code: any 32 codeword symbols determine the statement (degree < 32), checked
        // through GF(2^8) inverses.
        for x in 1..=255u8 {
            assert_eq!(gf256_mul(x, gf256_inv(x)), 1);
        }
    }

    #[test]
    fn quorum_verifies_and_rejects() {
        let (c, keys) = committee();
        assert_eq!(c.coverage_holds(1 << 20), Some(true));
        let m: Statement = core::array::from_fn(|i| 0xA0 ^ i as u8);
        let att = attest(&c, &keys, &m, &[0, 2, 3, 5, 6]);
        assert_eq!(verify_quasi_quorum(&c, &m, &att), Ok(()));

        // Too few, repeated and unregistered signers.
        assert_eq!(verify_quasi_quorum(&c, &m, &att[..4]), Err(QuasiError::QuorumSize));
        let mut dup = att.clone();
        dup[1] = dup[0].clone();
        assert_eq!(verify_quasi_quorum(&c, &m, &dup), Err(QuasiError::Signers));
        let mut far = att.clone();
        far[0].0 = 7;
        assert_eq!(verify_quasi_quorum(&c, &m, &far), Err(QuasiError::Signers));
        // A share under another party's index.
        let mut swapped = att.clone();
        swapped[0].0 = 1;
        assert_eq!(verify_quasi_quorum(&c, &m, &swapped), Err(QuasiError::InvalidShare { index: 0 }));
        // One flipped bit of one chain value.
        let mut bad = att.clone();
        bad[3].1.chain_values[4][0] ^= 1;
        assert_eq!(verify_quasi_quorum(&c, &m, &bad), Err(QuasiError::InvalidShare { index: 3 }));
        // Another statement: its codeword differs in >= 65 positions, so (by coverage) every
        // quorum has a party whose word changed; here every share fails.
        let mut other = m;
        other[0] ^= 1;
        assert!(matches!(verify_quasi_quorum(&c, &other, &att), Err(QuasiError::InvalidShare { .. })));
    }

    /// A word with any digit lowered needs a chain preimage: advancing chains cannot reach it.
    #[test]
    fn checksum_blocks_digit_advancing() {
        let p = QuasiParams::new(7, 2, 11).unwrap();
        let pos = cyclic_positions(0, 11);
        let (a, b): (Statement, Statement) = ([0x00; 32], [0xFF; 32]);
        let (da, db) = (share_digits(&p, &pos, &encode(&a)), share_digits(&p, &pos, &encode(&b)));
        // Word digits of `b` dominate those of `a`, so the checksum digits must not.
        let w = p.word_digits();
        assert!(da[..w].iter().zip(&db[..w]).all(|(x, y)| x <= y));
        assert!(da[w..].iter().zip(&db[w..]).any(|(x, y)| x > y));
    }

    #[test]
    fn randomized_positions_are_distinct_and_in_range() {
        for party in 0..50 {
            let p = randomized_positions(&[9; 32], party, 5);
            assert_eq!(p.len(), 5);
            assert!(p.iter().all(|&x| x < 96));
            assert!(p.iter().enumerate().all(|(i, x)| !p[..i].contains(x)));
        }
        assert_ne!(randomized_positions(&[9; 32], 0, 5), randomized_positions(&[9; 32], 1, 5));
    }

    #[test]
    fn coverage_detects_a_failing_assignment() {
        let params = QuasiParams::new(7, 2, 11).unwrap();
        let (_, keys) = committee();
        // Every party on the same 11 positions: three parties cover 11 < 32.
        let parties = keys
            .iter()
            .map(|k| QuasiVerifyingKey { positions: cyclic_positions(0, 11), ..k.public.clone() })
            .collect();
        assert_eq!(QuasiCommittee::new(params, parties).unwrap().coverage_holds(1 << 20), Some(false));
    }

    #[test]
    fn quasi_tick_folds_a_quorum_and_rejects_rewiring() {
        let (c, keys) = committee();
        let anchor = [3u8; 50];
        let m: Statement = core::array::from_fn(|i| (i * 11) as u8);
        let who = [1u32, 2, 4, 5, 6];
        let att = attest(&c, &keys, &m, &who);
        let proof = prove_quasi_tick(&c, &m, &anchor, &att).unwrap();
        assert_eq!(verify_quasi_tick(&c, &m, &anchor, &proof), Ok(()));

        // Bound to statement, anchor, signer set and committee.
        let mut other = m;
        other[31] ^= 0x80;
        assert!(verify_quasi_tick(&c, &other, &anchor, &proof).is_err());
        assert!(verify_quasi_tick(&c, &m, &[4u8; 50], &proof).is_err());
        let mut resigned = proof.clone();
        resigned.signers[0] = 0;
        assert!(verify_quasi_tick(&c, &m, &anchor, &resigned).is_err());
        let mut short = proof.clone();
        short.signers.pop();
        assert_eq!(verify_quasi_tick(&c, &m, &anchor, &short), Err(QuasiError::QuorumSize));

        // #tooth: valid Keccak pairs that are party 0's verification, claimed for party 1.
        let codeword = encode(&m);
        let mut trace: Vec<State> = Vec::new();
        for &(i, ref s) in &att {
            let (who, share) = if i == 1 { (0usize, keys[0].sign(&c.params, &m)) } else { (i as usize, s.clone()) };
            assert!(verify_share_traced(&c, who, &codeword, &share, &mut trace));
        }
        if trace.len() <= tick_calls(&c, &codeword, &who).1 {
            let forged = prove_quasi_tick_traced(&c, &m, &anchor, &who, trace).unwrap();
            assert!(verify_quasi_tick(&c, &m, &anchor, &forged).is_err());
        }
        // #tooth: the honest permutations with two chain steps exchanged.
        let mut trace: Vec<State> = Vec::new();
        for (i, s) in &att {
            assert!(verify_share_traced(&c, *i as usize, &codeword, s, &mut trace));
        }
        let honest = prove_quasi_tick_traced(&c, &m, &anchor, &who, trace.clone()).unwrap();
        assert_eq!(verify_quasi_tick(&c, &m, &anchor, &honest), Ok(()));
        trace.swap(0, 5);
        let forged = prove_quasi_tick_traced(&c, &m, &anchor, &who, trace).unwrap();
        assert!(verify_quasi_tick(&c, &m, &anchor, &forged).is_err());
    }

    #[test]
    fn share_costs_a_tenth_of_a_sphincs_verification() {
        let p = QuasiParams::new(310, 103, 3).unwrap();
        assert_eq!((p.word_digits(), p.checksum_digits(), p.chains()), (12, 3, 15));
        assert!(10.0 * p.expected_permutations() < crate::sphincs::VERIFY_PERMUTATIONS as f64);
        // Worst case (all digits 0 is impossible with the checksum; bound by 3 steps per chain).
        assert!(10 * (3 * p.chains() + p.key_hash_permutations()) < crate::sphincs::VERIFY_PERMUTATIONS);
    }
}
