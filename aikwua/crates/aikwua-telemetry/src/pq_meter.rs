//! Anti-kleptographic post-quantum meter enrollment and 2-of-2 co-committed deterministic signing.
//!
//! Mirrors `Aikwua.AntiKleptoPq` in Lean:
//!
//! 1. **[`EnrolledStaticPk`]**: pre-enrolls a FIPS 204 ML-DSA-65 public key (`1952 B`,
//!    `dsig_realcrypto::mldsa65`) into its static registry tuple `(tr, Com(A), t_1)` committed
//!    in one leaf. Pre-enrolling `(tr, Com(A), t_1)` eliminates 165 of 175 Keccak-f
//!    permutations per signature (`ExpandA`: 150 SHAKE128 perms + `tr = SHAKE256(pk)`: 15 perms),
//!    cutting dynamic Keccak work by 17.5x down to 10 permutations (`Mu`, `SampleInBall`,
//!    `Commitment`).
//! 2. **[`HostBoundaryDiode`] + [`CoCommittedPqMeter`]**: replaces unilateral randomized `ES256`
//!    (vulnerable to Young–Yung kleptographic nonce exfiltration) with a 2-of-2 deterministic
//!    post-quantum attestation over `(sk, host_nonce_commit, batch_commit, epoch, meter_id)`.
//!    For fixed inputs the output is unique (zero subliminal bits; `subliminal_channel_capacity_zero`),
//!    and inside the hiding ZK state-chain proof both raw telemetry samples and key preimages
//!    remain private witness.

use dsig_field::keccak::{keccak_f, shake256_parts, turboshake256};
use dsig_realcrypto::mldsa65::{self, K, L, PK_BYTES};
use dsig_slab::turboshake_block as block;

use crate::batch::{BATCH_WORDS, Sample, batch_words};

/// The hash tags of `Aikwua.AntiKleptoPq`.
pub(crate) const STATE_TAG: &[u8] = b"AKW3STA";
pub(crate) const NULLIFIER_TAG: &[u8] = b"AKW3NUL";
pub(crate) const ENROLLED_PK_TAG: &[u8] = b"AKW3KEY";
pub(crate) const BATCH_TAG: &[u8] = b"AKW3BAT";
pub(crate) const ATTEST_TAG: &[u8] = b"AKW3ATT";
/// The diode's commitments, which the circuit reads as public words.
const HOST_NONCE_TAG: &[u8] = b"AKW3HDN";

/// Static ML-DSA-65 Keccak-f permutations amortized by enrollment (`150 ExpandA + 15 Tr = 165`).
pub const MLDSA65_STATIC_PERMS: usize = 165;
/// Dynamic per-signature ML-DSA-65 Keccak-f permutations (`Mu + SampleInBall + Commitment = 10`).
pub const MLDSA65_DYNAMIC_PERMS: usize = 10;
/// Total ML-DSA-65 Keccak-f permutations without static-`pk` pre-enrollment (`175`).
pub const MLDSA65_TOTAL_PERMS: usize = MLDSA65_STATIC_PERMS + MLDSA65_DYNAMIC_PERMS;

/// 32 bytes of `TurboSHAKE256` as little-endian words.
pub type Digest4 = [u64; 4];
/// The meter's enclave secret.
pub type MeterSecret = [u64; 3];
/// The blinding of a state commitment.
pub type Salt = [u64; 4];

fn words_le<const N: usize>(bytes: &[u8]) -> [u64; N] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Squeeze `n_blocks` SHAKE128 blocks (`168` bytes each) from `seed` (matches `ExpandA`).
fn shake128_blocks(seed: &[u8], n_blocks: usize) -> Vec<u8> {
    const RATE_BYTES: usize = 168;
    let mut st = [0u64; 25];
    let mut pos = 0usize;
    for &b in seed {
        st[pos / 8] ^= (b as u64) << (8 * (pos % 8));
        pos += 1;
        if pos == RATE_BYTES {
            keccak_f(&mut st);
            pos = 0;
        }
    }
    st[pos / 8] ^= 0x1fu64 << (8 * (pos % 8));
    st[(RATE_BYTES - 1) / 8] ^= 0x80u64 << (8 * ((RATE_BYTES - 1) % 8));
    let mut out = vec![0u8; n_blocks * RATE_BYTES];
    for blk in 0..n_blocks {
        keccak_f(&mut st);
        for i in 0..RATE_BYTES {
            out[blk * RATE_BYTES + i] = ((st[i / 8] >> (8 * (i % 8))) & 0xff) as u8;
        }
    }
    out
}

/// `TurboSHAKE256(tag || bytes)`, 32 bytes, for the enrollment digests the circuit reads as words.
fn digest_bytes(tag: &[u8], bytes: &[u8]) -> Digest4 {
    let mut out = [0; 32];
    turboshake256(&[tag, bytes].concat(), 0x1F, &mut out);
    words_le(&out)
}

/// Pre-enrolled static-`pk` ML-DSA-65 registry record `(tr, Com(A), t_1)` paired with the meter's
/// enclave secret `sk` (`Aikwua.AntiKleptoPq.EnrolledMeterKey`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnrolledStaticPk {
    pub meter_id: u32,
    /// Full FIPS 204 ML-DSA-65 public key (`1952` bytes = `rho[32] || t1_packed[1920]`).
    pub mldsa65_pk: [u8; PK_BYTES],
    /// Digest of `tr = SHAKE256(pk, 64)` (`15` static Keccak perms).
    pub tr: Digest4,
    /// `Com(A)`: digest of `ExpandA(rho)` (`150` static Keccak perms).
    pub com_a: Digest4,
    /// Digest of the encoded `t_1`.
    pub t1_hash: Digest4,
    /// The meter's enclave secret.
    pub sk: MeterSecret,
}

impl EnrolledStaticPk {
    /// Deterministically derive a test ML-DSA-65 public key + enclave secret from `(meter_id, seed)`
    /// and pre-enroll `(tr, Com(A), t_1)`.
    pub fn enroll_from_seed(meter_id: u32, seed: [u8; 32]) -> Self {
        let mut pk = [0u8; PK_BYTES];
        shake256_parts(&[b"AKW3-PK", &meter_id.to_le_bytes(), &seed], &mut pk);
        let mut sk = [0u8; 24];
        shake256_parts(&[b"AKW3-SK", &meter_id.to_le_bytes(), &seed], &mut sk);
        Self::enroll_from_mldsa65_pk(meter_id, pk, words_le(&sk))
    }

    /// Pre-enroll a FIPS 204 ML-DSA-65 public key (`1952 B`) into its `(tr, Com(A), t_1)` static
    /// registry tuple, performing all 165 static key-only Keccak-f permutations once at enrollment.
    pub fn enroll_from_mldsa65_pk(meter_id: u32, mldsa65_pk: [u8; PK_BYTES], sk: MeterSecret) -> Self {
        // 1. tr = SHAKE256(pk, 64) (15 Keccak-f permutations).
        let mut tr_bytes = [0u8; 64];
        shake256_parts(&[&mldsa65_pk], &mut tr_bytes);
        let tr = digest_bytes(b"AKW3-TR", &tr_bytes);

        // 2. ExpandA(rho) over K x L = 6 x 5 matrix entries (150 SHAKE128 permutations).
        let rho = &mldsa65_pk[0..32];
        let mut a_digest_bytes = Vec::with_capacity(K * L * 32);
        for r in 0..K as u8 {
            for s in 0..L as u8 {
                let mut xof_in = [0u8; 34];
                xof_in[0..32].copy_from_slice(rho);
                xof_in[32] = s;
                xof_in[33] = r;
                let blocks = shake128_blocks(&xof_in, 5);
                let mut poly_hash = [0u8; 32];
                shake256_parts(&[&blocks], &mut poly_hash);
                a_digest_bytes.extend_from_slice(&poly_hash);
            }
        }
        let com_a = digest_bytes(b"AKW3-A", &a_digest_bytes);

        // 3. t_1 commitment over `pk[32..1952]`.
        let t1_hash = digest_bytes(b"AKW3-T1", &mldsa65_pk[32..]);

        Self { meter_id, mldsa65_pk, tr, com_a, t1_hash, sk }
    }

    /// Public registry leaf committed once per meter (`Aikwua.AntiKleptoPq.enrolledPkLeaf`).
    pub fn pk_leaf(&self) -> Digest4 {
        block::hash(ENROLLED_PK_TAG, &self.leaf_words())
    }

    pub(crate) fn leaf_words(&self) -> [u64; 16] {
        let mut w = [0; 16];
        w[0] = u64::from(self.meter_id);
        w[1..].copy_from_slice(&[&self.tr[..], &self.com_a, &self.t1_hash, &self.sk].concat());
        w
    }
}

/// Verify FIPS 204 ML-DSA-65 Keccak-f site accounting directly against `dsig_realcrypto::mldsa65`:
/// returns `(static_expand_a, static_tr, dynamic_other)` for any valid `(pk, msg, sig)`.
pub fn measure_mldsa65_keccak_sites(pk: &[u8], msg: &[u8], sig: &[u8]) -> Option<(usize, usize, usize)> {
    let trace = mldsa65::verify_trace(pk, msg, sig)?;
    let mut expand_a = 0usize;
    let mut tr = 0usize;
    let mut dynamic = 0usize;
    for site in &trace.keccak_sites {
        match site {
            mldsa65::KeccakSite::ExpandA { .. } => expand_a += 1,
            mldsa65::KeccakSite::Tr => tr += 1,
            mldsa65::KeccakSite::Mu
            | mldsa65::KeccakSite::SampleInBall
            | mldsa65::KeccakSite::Commitment => dynamic += 1,
        }
    }
    Some((expand_a, tr, dynamic))
}

/// Host boundary diode issuing fresh per-epoch anti-kleptographic challenges.
#[derive(Clone, Debug)]
pub struct HostBoundaryDiode {
    secret_seed: [u8; 32],
}

impl HostBoundaryDiode {
    pub fn new(secret_seed: [u8; 32]) -> Self {
        Self { secret_seed }
    }

    /// Derive the public host-diode commitment for `(meter_id, epoch)`.
    pub fn epoch_nonce_commit(&self, meter_id: u32, epoch: u64) -> Digest4 {
        let mut raw = [0u8; 32];
        shake256_parts(
            &[b"AKW3-HOST-DIODE", &self.secret_seed, &meter_id.to_le_bytes(), &epoch.to_le_bytes()],
            &mut raw,
        );
        let [a, b, c, d] = words_le(&raw);
        block::hash(HOST_NONCE_TAG, &[u64::from(meter_id), epoch, a, b, c, d])
    }
}

/// The inputs of the batch's four hashes: each takes the last digest, or `(meter_id, epoch, 0, 0)`, and
/// eight words (`Aikwua.StateChain.batchChain`).
pub(crate) fn batch_blocks(meter_id: u32, epoch: u64, words: &[u64; BATCH_WORDS]) -> ([[u64; 12]; 4], Digest4) {
    let mut h = [u64::from(meter_id), epoch, 0, 0];
    let mut inputs = [[0; 12]; 4];
    for (input, chunk) in inputs.iter_mut().zip(words.chunks_exact(8)) {
        input[..4].copy_from_slice(&h);
        input[4..].copy_from_slice(chunk);
        h = block::hash(BATCH_TAG, input);
    }
    (inputs, h)
}

/// The batch commitment of at most 128 samples (`Aikwua.StateChain.batchCommit`).
pub fn batch_commit(meter_id: u32, epoch: u64, samples: &[Sample]) -> Digest4 {
    batch_blocks(meter_id, epoch, &batch_words(samples)).1
}

/// Deterministic 2-of-2 anti-kleptographic PQ attestation tag (`Aikwua.AntiKleptoPq.coCommittedAttest`):
/// uniquely determined by `(sk, host_nonce_commit, batch_commit, epoch, meter_id)` (0 subliminal bits).
pub fn co_committed_attest(
    sk: MeterSecret,
    host_nonce_commit: Digest4,
    batch_commit: Digest4,
    epoch: u64,
    meter_id: u32,
) -> Digest4 {
    block::hash(ATTEST_TAG, &attest_words(sk, host_nonce_commit, batch_commit, epoch, meter_id))
}

pub(crate) fn attest_words(sk: MeterSecret, host: Digest4, batch: Digest4, epoch: u64, meter_id: u32) -> Vec<u64> {
    [&sk[..], &host, &batch, &[epoch, u64::from(meter_id)]].concat()
}

/// Anti-rollback epoch nullifier (`Aikwua.StateChain.epochNullifier`).
pub fn epoch_nullifier(meter_id: u32, epoch: u64, sk: MeterSecret, prev_salt: Salt) -> Digest4 {
    block::hash(NULLIFIER_TAG, &nullifier_words(meter_id, epoch, sk, prev_salt))
}

pub(crate) fn nullifier_words(meter_id: u32, epoch: u64, sk: MeterSecret, prev_salt: Salt) -> Vec<u64> {
    [&[u64::from(meter_id), epoch][..], &sk, &prev_salt].concat()
}
