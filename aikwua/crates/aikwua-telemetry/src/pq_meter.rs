//! Anti-kleptographic post-quantum meter enrollment and 2-of-2 co-committed deterministic signing.
//!
//! Mirrors `Aikwua.AntiKleptoPq` in Lean:
//!
//! 1. **[`EnrolledStaticPk`]**: pre-enrolls a FIPS 204 ML-DSA-65 public key (`1952 B`,
//!    `dsig_realcrypto::mldsa65`) into its static registry tuple `(tr, Com(A), t_1)` committed
//!    under `DOM_ENROLLED_PK`. Pre-enrolling `(tr, Com(A), t_1)` eliminates 165 of 175 Keccak-f
//!    permutations per signature (`ExpandA`: 150 SHAKE128 perms + `tr = SHAKE256(pk)`: 15 perms),
//!    cutting dynamic Keccak work by 17.5x down to 10 permutations (`Mu`, `SampleInBall`,
//!    `Commitment`).
//! 2. **[`HostBoundaryDiode`] + [`CoCommittedPqMeter`]**: replaces unilateral randomized `ES256`
//!    (vulnerable to Young–Yung kleptographic nonce exfiltration) with a 2-of-2 deterministic
//!    post-quantum attestation over `(sk, host_nonce_commit, batch_commit, epoch, meter_id)`.
//!    For fixed inputs the output is unique (zero subliminal bits; `subliminal_channel_capacity_zero`),
//!    and inside the hiding ZK state-chain proof both raw telemetry samples and key preimages
//!    remain private witness.

use dsig_field::keccak::keccak_f;
use dsig_field::poseidon2::{RATE, compress};
use dsig_field::Fp;
use dsig_field::fp::P;
use dsig_realcrypto::mldsa65::{self, K, L, PK_BYTES};

use crate::batch::{BATCH_BYTES, Sample, encode_padded_256, pack_batch_limbs};

/// Domain separation constants matching `Aikwua.AntiKleptoPq` (`< 2^56 < P`).
pub const DOM_STATE: u64 = 0x0141_4b57_5f53_54;
pub const DOM_NULLIFIER: u64 = 0x0241_4b57_5f4e_4c;
pub const DOM_ENROLLED_PK: u64 = 0x0341_4b57_5f50_4b;
pub const DOM_BATCH: u64 = 0x0441_4b57_5f42_43;
pub const DOM_ATTEST: u64 = 0x0541_4b57_5f41_54;
pub const DOM_HOST_NONCE: u64 = 0x0641_4b57_5f48_4e;

/// Static ML-DSA-65 Keccak-f permutations amortized by enrollment (`150 ExpandA + 15 Tr = 165`).
pub const MLDSA65_STATIC_PERMS: usize = 165;
/// Dynamic per-signature ML-DSA-65 Keccak-f permutations (`Mu + SampleInBall + Commitment = 10`).
pub const MLDSA65_DYNAMIC_PERMS: usize = 10;
/// Total ML-DSA-65 Keccak-f permutations without static-`pk` pre-enrollment (`175`).
pub const MLDSA65_TOTAL_PERMS: usize = MLDSA65_STATIC_PERMS + MLDSA65_DYNAMIC_PERMS;

/// Four `Fp` limbs (244-bit width-16 Poseidon2 digest over `F_p`, matching Lean's `poseidonHashNat`).
pub type Digest4 = [Fp; 4];

/// Width-16 Poseidon2 compression over 12 `Fp` rate limbs.
pub fn poseidon2_hash(rate12: &[Fp; RATE]) -> Digest4 {
    compress(rate12)
}

/// Convert a 64-bit value into canonical `Fp` (reducing mod `P`).
#[inline]
pub fn fp(x: u64) -> Fp {
    Fp::new(x % P)
}

/// Squeeze `out.len()` bytes from SHAKE256(msg) using `dsig_field::keccak::keccak_f`
/// (FIPS 202 domain byte `0x1f`, rate 136 bytes).
fn shake256(msg: &[u8], out: &mut [u8]) {
    const RATE_BYTES: usize = 136;
    let mut st = [0u64; 25];
    let mut pos = 0usize;
    for &b in msg {
        st[pos / 8] ^= (b as u64) << (8 * (pos % 8));
        pos += 1;
        if pos == RATE_BYTES {
            keccak_f(&mut st);
            pos = 0;
        }
    }
    st[pos / 8] ^= 0x1fu64 << (8 * (pos % 8));
    st[(RATE_BYTES - 1) / 8] ^= 0x80u64 << (8 * ((RATE_BYTES - 1) % 8));
    keccak_f(&mut st);
    let mut off = 0usize;
    while off < out.len() {
        let take = (out.len() - off).min(RATE_BYTES);
        for i in 0..take {
            out[off + i] = ((st[i / 8] >> (8 * (i % 8))) & 0xff) as u8;
        }
        off += take;
        if off < out.len() {
            keccak_f(&mut st);
        }
    }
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

/// Absorb arbitrary bytes into a 4-limb Poseidon2 sponge (7 bytes = 56 bits `< P` per limb).
fn poseidon2_absorb_bytes(domain: u64, bytes: &[u8]) -> Digest4 {
    let mut limbs = Vec::with_capacity(bytes.len().div_ceil(7));
    for chunk in bytes.chunks(7) {
        let mut v = 0u64;
        for (i, &b) in chunk.iter().enumerate() {
            v |= (b as u64) << (8 * i);
        }
        limbs.push(fp(v));
    }
    let mut h = [fp(domain), fp(bytes.len() as u64), Fp::ZERO, Fp::ZERO];
    for blk in limbs.chunks(8) {
        let mut rate = [Fp::ZERO; RATE];
        rate[0..4].copy_from_slice(&h);
        for (j, &x) in blk.iter().enumerate() {
            rate[4 + j] = x;
        }
        h = poseidon2_hash(&rate);
    }
    h
}

/// Pre-enrolled static-`pk` ML-DSA-65 registry record `(tr, Com(A), t_1)` paired with the meter's
/// enclave secret `sk` (`Aikwua.AntiKleptoPq.EnrolledMeterKey`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnrolledStaticPk {
    pub meter_id: u32,
    /// Full FIPS 204 ML-DSA-65 public key (`1952` bytes = `rho[32] || t1_packed[1920]`).
    pub mldsa65_pk: [u8; PK_BYTES],
    /// `tr = SHAKE256(pk, 64)` compressed to 2 field limbs (`15` static Keccak perms).
    pub tr: [Fp; 2],
    /// `Com(A) = Poseidon2(ExpandA(rho))` compressed to 2 field limbs (`150` static Keccak perms).
    pub com_a: [Fp; 2],
    /// `Poseidon2(t_1)` compressed to 2 field limbs.
    pub t1_hash: [Fp; 2],
    /// Meter hardware-enclave secret key limbs (`sk_0`, `sk_1`).
    pub sk: [Fp; 2],
}

impl EnrolledStaticPk {
    /// Deterministically derive a test ML-DSA-65 public key + enclave secret from `(meter_id, seed)`
    /// and pre-enroll `(tr, Com(A), t_1)`.
    pub fn enroll_from_seed(meter_id: u32, seed: [u8; 32]) -> Self {
        let mut pk = [0u8; PK_BYTES];
        let mut pk_seed = Vec::with_capacity(40);
        pk_seed.extend_from_slice(b"AKW2-PK");
        pk_seed.extend_from_slice(&meter_id.to_le_bytes());
        pk_seed.extend_from_slice(&seed);
        shake256(&pk_seed, &mut pk);

        let mut sk_bytes = [0u8; 16];
        let mut sk_seed = Vec::with_capacity(40);
        sk_seed.extend_from_slice(b"AKW2-SK");
        sk_seed.extend_from_slice(&meter_id.to_le_bytes());
        sk_seed.extend_from_slice(&seed);
        shake256(&sk_seed, &mut sk_bytes);
        let sk0 = fp(u64::from_le_bytes(sk_bytes[0..8].try_into().unwrap()) & ((1u64 << 56) - 1));
        let sk1 = fp(u64::from_le_bytes(sk_bytes[8..16].try_into().unwrap()) & ((1u64 << 56) - 1));

        Self::enroll_from_mldsa65_pk(meter_id, pk, [sk0, sk1])
    }

    /// Pre-enroll a FIPS 204 ML-DSA-65 public key (`1952 B`) into its `(tr, Com(A), t_1)` static
    /// registry tuple, performing all 165 static key-only Keccak-f permutations once at enrollment.
    pub fn enroll_from_mldsa65_pk(meter_id: u32, mldsa65_pk: [u8; PK_BYTES], sk: [Fp; 2]) -> Self {
        // 1. tr = SHAKE256(pk, 64) (15 Keccak-f permutations).
        let mut tr_bytes = [0u8; 64];
        shake256(&mldsa65_pk, &mut tr_bytes);
        let tr_h = poseidon2_absorb_bytes(0x01, &tr_bytes);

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
                shake256(&blocks, &mut poly_hash);
                a_digest_bytes.extend_from_slice(&poly_hash);
            }
        }
        let com_a_h = poseidon2_absorb_bytes(0x02, &a_digest_bytes);

        // 3. t_1 commitment over `pk[32..1952]`.
        let t1_h = poseidon2_absorb_bytes(0x03, &mldsa65_pk[32..]);

        Self {
            meter_id,
            mldsa65_pk,
            tr: [tr_h[0], tr_h[1]],
            com_a: [com_a_h[0], com_a_h[1]],
            t1_hash: [t1_h[0], t1_h[1]],
            sk,
        }
    }

    /// Public registry leaf committed once per meter (`Aikwua.AntiKleptoPq.enrolledPkLeaf`).
    pub fn pk_leaf(&self) -> Digest4 {
        poseidon2_hash(&[
            fp(DOM_ENROLLED_PK),
            fp(self.meter_id as u64),
            self.tr[0],
            self.tr[1],
            self.com_a[0],
            self.com_a[1],
            self.t1_hash[0],
            self.t1_hash[1],
            self.sk[0],
            self.sk[1],
            Fp::ZERO,
            Fp::ZERO,
        ])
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
        let mut msg = Vec::with_capacity(48);
        msg.extend_from_slice(b"AKW2-HOST-DIODE");
        msg.extend_from_slice(&self.secret_seed);
        msg.extend_from_slice(&meter_id.to_le_bytes());
        msg.extend_from_slice(&epoch.to_le_bytes());
        shake256(&msg, &mut raw);
        let n0 = fp(u64::from_le_bytes(raw[0..8].try_into().unwrap()) & ((1u64 << 56) - 1));
        let n1 = fp(u64::from_le_bytes(raw[8..16].try_into().unwrap()) & ((1u64 << 56) - 1));
        let n2 = fp(u64::from_le_bytes(raw[16..24].try_into().unwrap()) & ((1u64 << 56) - 1));
        let n3 = fp(u64::from_le_bytes(raw[24..32].try_into().unwrap()) & ((1u64 << 56) - 1));
        poseidon2_hash(&[
            fp(DOM_HOST_NONCE),
            fp(meter_id as u64),
            fp(epoch),
            n0,
            n1,
            n2,
            n3,
            Fp::ZERO,
            Fp::ZERO,
            Fp::ZERO,
            Fp::ZERO,
            Fp::ZERO,
        ])
    }
}

/// 8-permutation Poseidon2 sponge commitment over a 256-byte encoded sample batch
/// (`Aikwua.StateChain.batchCommit`).
pub fn batch_commit_from_bytes(meter_id: u32, epoch: u64, bytes: &[u8; BATCH_BYTES]) -> (Digest4, Vec<[Fp; RATE]>, Vec<Digest4>) {
    let limbs = pack_batch_limbs(bytes);
    let mut h = [fp(DOM_BATCH), fp(meter_id as u64), fp(epoch), Fp::ZERO];
    let mut inputs = Vec::with_capacity(8);
    let mut outputs = Vec::with_capacity(8);
    for k in 0..8 {
        let mut rate = [Fp::ZERO; RATE];
        rate[0..4].copy_from_slice(&h);
        for j in 0..8 {
            rate[4 + j] = fp(limbs[8 * k + j]);
        }
        let next = poseidon2_hash(&rate);
        inputs.push(rate);
        outputs.push(next);
        h = next;
    }
    (h, inputs, outputs)
}

/// 8-permutation Poseidon2 sponge commitment directly from a slice of `<= 128` samples.
pub fn batch_commit(meter_id: u32, epoch: u64, samples: &[Sample]) -> Digest4 {
    let bytes = encode_padded_256(samples);
    batch_commit_from_bytes(meter_id, epoch, &bytes).0
}

/// Deterministic 2-of-2 anti-kleptographic PQ attestation tag (`Aikwua.AntiKleptoPq.coCommittedAttest`):
/// uniquely determined by `(sk, host_nonce_commit, batch_commit, epoch, meter_id)` (0 subliminal bits).
pub fn co_committed_attest(
    sk: [Fp; 2],
    host_nonce_commit: Digest4,
    batch_commit: Digest4,
    epoch: u64,
    meter_id: u32,
) -> Digest4 {
    let lane11 = fp(epoch) + fp(16_777_216) * fp(meter_id as u64);
    poseidon2_hash(&[
        fp(DOM_ATTEST),
        sk[0],
        sk[1],
        host_nonce_commit[0],
        host_nonce_commit[1],
        host_nonce_commit[2],
        host_nonce_commit[3],
        batch_commit[0],
        batch_commit[1],
        batch_commit[2],
        batch_commit[3],
        lane11,
    ])
}

/// Anti-rollback epoch nullifier (`Aikwua.StateChain.epochNullifier`).
pub fn epoch_nullifier(meter_id: u32, epoch: u64, sk: [Fp; 2], prev_salt: [Fp; 2]) -> Digest4 {
    poseidon2_hash(&[
        fp(DOM_NULLIFIER),
        fp(meter_id as u64),
        fp(epoch),
        sk[0],
        sk[1],
        prev_salt[0],
        prev_salt[1],
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
    ])
}
