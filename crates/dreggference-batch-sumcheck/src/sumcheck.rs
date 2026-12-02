// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc Batched Multi-Projection `PTQ1_0` Sumcheck Verifier over `Fp61 / Ext5`
//! (`Y_c^(l) + Q_5 Z_wrap^(l) = B_c^(l) W^(l) mod p61`), verifying 20–28 Fiat-Shamir
//! degree-2/3 rounds in `< 150k CU` inside Solana SBF and chaining directly into
//! Zero-Copy PDA `Ring71 + OuterLab` static-weight opening.

use solana_sha256_hasher::hashv;

use crate::fp::{Ext5, Fp};
use crate::zero_copy_olab::MAX_SUMCHECK_VARS;

/// Native `sol_sha256`-accelerated Fiat-Shamir duplex transcript for Sumcheck.
/// Packs every hash input into ONE contiguous buffer (single-slice `sol_sha256`, `~170 CU`!)
/// so a full 28-round `Ext5` Sumcheck verifies well under `< 150k CU` in Solana SBF!
#[derive(Clone, Debug)]
pub struct Sha256Transcript {
    state: [u8; 32],
    counter: u64,
    buf: [u8; 32],
    used: usize,
}

impl Sha256Transcript {
    pub fn new(protocol: &[u8]) -> Self {
        let mut msg = [0u8; 96];
        let prefix = b"dreggference/sha256-fs/v1";
        msg[..prefix.len()].copy_from_slice(prefix);
        let n = protocol.len().min(msg.len() - prefix.len());
        msg[prefix.len()..prefix.len() + n].copy_from_slice(&protocol[..n]);
        let state = hashv(&[&msg[..prefix.len() + n]]).to_bytes();
        Self {
            state,
            counter: 0,
            buf: [0u8; 32],
            used: 32,
        }
    }

    /// Absorb a domain tag + payload using ONE contiguous single-slice `sol_sha256` call!
    #[inline(never)]
    pub fn absorb_tagged(&mut self, tag: u8, data: &[u8]) {
        let mut msg = [0u8; 192];
        msg[0] = b'A';
        msg[1] = tag;
        msg[2..34].copy_from_slice(&self.state);
        msg[34..38].copy_from_slice(&(data.len() as u32).to_le_bytes());
        let n = data.len();
        debug_assert!(38 + n <= msg.len());
        msg[38..38 + n].copy_from_slice(data);
        self.state = hashv(&[&msg[..38 + n]]).to_bytes();
        self.counter = 0;
        self.used = 32;
    }

    #[inline(never)]
    pub fn absorb_ext_tagged(&mut self, tag: u8, elems: &[Ext5]) {
        let mut msg = [0u8; 160];
        let n = elems.len() * Ext5::BYTES;
        msg[0] = b'A';
        msg[1] = tag;
        msg[2..34].copy_from_slice(&self.state);
        msg[34..38].copy_from_slice(&(n as u32).to_le_bytes());
        for (i, &e) in elems.iter().enumerate() {
            msg[38 + i * 40..38 + (i + 1) * 40].copy_from_slice(&e.to_bytes());
        }
        self.state = hashv(&[&msg[..38 + n]]).to_bytes();
        self.counter = 0;
        self.used = 32;
    }

    #[inline(never)]
    fn next_u64(&mut self) -> u64 {
        if self.used >= 32 {
            let mut msg = [0u8; 41];
            msg[0] = b'S';
            msg[1..33].copy_from_slice(&self.state);
            msg[33..41].copy_from_slice(&self.counter.to_le_bytes());
            self.buf = hashv(&[&msg]).to_bytes();
            self.counter += 1;
            self.used = 0;
        }
        let v = u64::from_le_bytes(self.buf[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        v
    }

    #[inline(never)]
    pub fn challenge_fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1u64 << 61) - 1);
            if let Some(fp) = Fp::from_canonical(v) {
                return fp;
            }
        }
    }

    /// Sample a degree-2 challenge `r = r0 + r1 X + r2 X^2 in S_3 ⊂ Ext5` (`|S_3| = p61^3 > 2^182.9`).
    /// Fits in ONE single 32-byte `sol_sha256` squeeze (`4` u64s -> `3` Fp61 limbs!), giving `> 177`-bit
    /// Schwartz-Zippel soundness across 28 rounds at half the syscall cost!
    #[inline(never)]
    pub fn challenge_s3(&mut self) -> [Fp; 3] {
        [self.challenge_fp(), self.challenge_fp(), self.challenge_fp()]
    }

    #[inline(never)]
    pub fn challenge_ext(&mut self) -> Ext5 {
        Ext5::from_s3(self.challenge_s3())
    }
}

pub const BPSC_STATE_MAGIC: [u8; 4] = *b"BPS2";
pub const SCPF_PROOF_MAGIC: [u8; 4] = *b"SCPF";

pub const MAX_TAU_P: usize = 8;
pub const MAX_TAU_M: usize = 16;
pub const MAX_TAU_N: usize = 16;

// Fixed layout of `BatchSumcheckSession` account (`BPSC_STATE_LEN = 3,064` bytes).
pub const SC_OFF_MAGIC: usize = 0; // 4 B
pub const SC_OFF_VERIFIED: usize = 4; // 1 B
pub const SC_OFF_IO_VERIFIED: usize = 5; // 1 B
pub const SC_OFF_V_P: usize = 6; // 1 B
pub const SC_OFF_V_M: usize = 7; // 1 B
pub const SC_OFF_V_K: usize = 8; // 1 B
pub const SC_OFF_V_N: usize = 9; // 1 B
pub const SC_OFF_NUM_USERS: usize = 12; // 4 B
pub const SC_OFF_Q_MOD: usize = 16; // 8 B
pub const SC_OFF_AUTHORITY: usize = 24; // 32 B
pub const SC_OFF_WEIGHT_ROOT: usize = 56; // 32 B
pub const SC_OFF_BATCH_B_ROOT: usize = 88; // 32 B
pub const SC_OFF_BATCH_Y_ROOT: usize = 120; // 32 B
pub const SC_OFF_BATCH_Z_ROOT: usize = 152; // 32 B
pub const SC_OFF_Y_EVAL: usize = 184; // 40 B
pub const SC_OFF_Z_EVAL: usize = 224; // 40 B
pub const SC_OFF_B_EVAL: usize = 264; // 40 B
pub const SC_OFF_W_EVAL: usize = 304; // 40 B
pub const SC_OFF_TAU_P: usize = 344; // 8 * 40 = 320 B
pub const SC_OFF_TAU_M: usize = 664; // 16 * 40 = 640 B
pub const SC_OFF_TAU_N: usize = 1304; // 16 * 40 = 640 B
pub const SC_OFF_R_PT: usize = 1944; // 28 * 40 = 1120 B (r_p || r_k || r_n)
/// Reserved header byte set by range-checked IO verification.
pub const SC_OFF_RANGE_VERSION: usize = 10;
pub const Z_MAX: u64 = (crate::fp::HALF_P - 1) / crate::fp::Q5 - 1;
pub const BPSC_STATE_LEN: usize = 3064;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SumcheckError {
    InvalidStatement,
    InvalidProof,
    NonCanonicalField,
    FinalBoundaryMismatch,
    IoRootMismatch,
    IoEvalMismatch,
    AccountTooSmall,
    CorruptState,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchSumcheckStatement {
    pub weight_commit_root: [u8; 32],
    pub batch_b_root: [u8; 32],
    pub batch_y_root: [u8; 32],
    pub batch_z_root: [u8; 32],
    pub q_mod: u64,
    pub num_users: u32,
    pub v_p: u8,
    pub v_m: u8,
    pub v_k: u8,
    pub v_n: u8,
}

impl BatchSumcheckStatement {
    pub const WIRE_LEN: usize = 32 * 4 + 8 + 4 + 4; // 144 bytes

    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        out[0..32].copy_from_slice(&self.weight_commit_root);
        out[32..64].copy_from_slice(&self.batch_b_root);
        out[64..96].copy_from_slice(&self.batch_y_root);
        out[96..128].copy_from_slice(&self.batch_z_root);
        out[128..136].copy_from_slice(&self.q_mod.to_le_bytes());
        out[136..140].copy_from_slice(&self.num_users.to_le_bytes());
        out[140] = self.v_p;
        out[141] = self.v_m;
        out[142] = self.v_k;
        out[143] = self.v_n;
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < Self::WIRE_LEN {
            return None;
        }
        let mut weight_commit_root = [0u8; 32];
        let mut batch_b_root = [0u8; 32];
        let mut batch_y_root = [0u8; 32];
        let mut batch_z_root = [0u8; 32];
        weight_commit_root.copy_from_slice(&bytes[0..32]);
        batch_b_root.copy_from_slice(&bytes[32..64]);
        batch_y_root.copy_from_slice(&bytes[64..96]);
        batch_z_root.copy_from_slice(&bytes[96..128]);
        let q_mod = u64::from_le_bytes(bytes[128..136].try_into().ok()?);
        let num_users = u32::from_le_bytes(bytes[136..140].try_into().ok()?);
        let v_p = bytes[140];
        let v_m = bytes[141];
        let v_k = bytes[142];
        let v_n = bytes[143];
        if q_mod != crate::fp::Q5 || num_users == 0 || num_users > 1u32.checked_shl(v_m as u32)?
            || v_k > 14 // K * 128 * floor(Q5 / 2) fits in the centered field.
            || v_p as usize > MAX_TAU_P
            || v_m as usize > MAX_TAU_M
            || v_k == 0
            || v_n == 0
            || v_n as usize > MAX_TAU_N
        {
            return None;
        }
        let total_w = v_p as usize + v_k as usize + v_n as usize;
        if total_w > MAX_SUMCHECK_VARS
            || v_p as usize + v_m as usize + v_k as usize > MAX_SUMCHECK_VARS
            || v_p as usize + v_m as usize + v_n as usize > MAX_SUMCHECK_VARS
        {
            return None;
        }
        Some(Self {
            weight_commit_root,
            batch_b_root,
            batch_y_root,
            batch_z_root,
            q_mod,
            num_users,
            v_p,
            v_m,
            v_k,
            v_n,
        })
    }

    pub fn v_w(&self) -> usize {
        self.v_p as usize + self.v_k as usize + self.v_n as usize
    }

    pub fn expected_proof_len(&self) -> usize {
        4 + 4
            + 4 * Ext5::BYTES
            + (self.v_p as usize) * 3 * Ext5::BYTES
            + (self.v_k as usize + self.v_n as usize) * 2 * Ext5::BYTES
    }
}

/// Degree-2 univariate reduction over nodes `{0, 1, 2}` at `r in S_3 ⊂ Ext5`:
/// Given `claim = p(0) + p(1)`, `y0 = p(0)`, `y2 = p(2)`, returns `p(r)` using two 11-product `mul_s3`s!
#[inline(never)]
pub fn reduce_deg2_s3(claim: Ext5, y0: Ext5, y2: Ext5, r: &[Fp; 3]) -> Ext5 {
    let y1 = claim - y0;
    let d1 = y1 - y0;
    let d2 = (y2 - y1) - d1;
    let half_d2 = d2.mul_base(Fp::INV_2);
    let r_m1 = [r[0] - Fp::ONE, r[1], r[2]];
    y0 + (d1 + half_d2.mul_s3(&r_m1)).mul_s3(r)
}

/// Degree-3 univariate reduction over nodes `{0, 1, 2, 3}` at `r in S_3 ⊂ Ext5`:
/// Given `claim = p(0) + p(1)`, `y0 = p(0)`, `y2 = p(2)`, `y3 = p(3)`, returns `p(r)` using three `mul_s3`s!
#[inline(never)]
pub fn reduce_deg3_s3(claim: Ext5, y0: Ext5, y2: Ext5, y3: Ext5, r: &[Fp; 3]) -> Ext5 {
    let y1 = claim - y0;
    let d1 = y1 - y0;
    let d2 = (y2 - y1) - d1;
    let d2_hi = (y3 - y2) - (y2 - y1);
    let d3 = d2_hi - d2;
    let c2 = d2.mul_base(Fp::INV_2);
    let c3 = d3.mul_base(Fp::INV_6);
    let r_m1 = [r[0] - Fp::ONE, r[1], r[2]];
    let r_m2 = [r[0] - Fp::TWO, r[1], r[2]];
    y0 + (d1 + (c2 + c3.mul_s3(&r_m2)).mul_s3(&r_m1)).mul_s3(r)
}

/// Degree-2 univariate reduction over nodes `{0, 1, 2}` for general `Ext5` `r`.
#[inline(never)]
pub fn reduce_deg2(claim: Ext5, y0: Ext5, y2: Ext5, r: Ext5) -> Ext5 {
    let y1 = claim - y0;
    let d1 = y1 - y0;
    let d2 = (y2 - y1) - d1;
    let half_d2 = d2.mul_base(Fp::INV_2);
    y0 + r * (d1 + (r - Ext5::ONE) * half_d2)
}

/// Degree-3 univariate reduction over nodes `{0, 1, 2, 3}`:
/// Given `claim = p(0) + p(1)`, `y0 = p(0)`, `y2 = p(2)`, `y3 = p(3)`, returns `p(r)` in 3 `Ext5` muls!
#[inline(never)]
pub fn reduce_deg3(claim: Ext5, y0: Ext5, y2: Ext5, y3: Ext5, r: Ext5) -> Ext5 {
    let y1 = claim - y0;
    let d1 = y1 - y0;
    let d2 = (y2 - y1) - d1;
    let d2_hi = (y3 - y2) - (y2 - y1);
    let d3 = d2_hi - d2;
    let c2 = d2.mul_base(Fp::INV_2);
    let c3 = d3.mul_base(Fp::INV_6);
    let r_m1 = r - Ext5::ONE;
    let r_m2 = r - Ext5::from_base(Fp::TWO);
    y0 + r * (d1 + r_m1 * (c2 + r_m2 * c3))
}

/// Multilinear equality polynomial `eq(a, b) = prod_i (a_i b_i + (1 - a_i)(1 - b_i))`.
#[inline(never)]
pub fn eq_eval(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = Ext5::ONE;
    for (&ai, &bi) in a.iter().zip(b.iter()) {
        let term = ai * bi + (Ext5::ONE - ai) * (Ext5::ONE - bi);
        acc *= term;
    }
    acc
}

/// Compute canonical SHA-256 commitment to a flat `Fp61` matrix buffer (zero alloc, native `sol_sha256` on SBF!).
pub fn hash_batch_matrix(domain: &[u8], dims: [u8; 4], raw_u64_le: &[u8]) -> [u8; 32] {
    hashv(&[domain, &dims, raw_u64_le]).to_bytes()
}

pub const DOMAIN_BATCH_B: &[u8] = b"dreggference/batch-b/v1";
pub const DOMAIN_BATCH_Y: &[u8] = b"dreggference/batch-y/v1";
pub const DOMAIN_BATCH_Z: &[u8] = b"dreggference/batch-z/v1";

/// Verify a Batched Multi-Projection `PTQ1_0` Sumcheck proof directly in Solana SBF
/// (`< 150k CU` for up to 28 rounds!) and populate the `BatchSumcheckSession` account `state`.
#[inline(never)]
pub fn verify_batch_sumcheck(
    state: &mut [u8],
    authority: &[u8; 32],
    stmt: &BatchSumcheckStatement,
    proof: &[u8],
) -> Result<(), SumcheckError> {
    if state.len() < BPSC_STATE_LEN {
        return Err(SumcheckError::AccountTooSmall);
    }
    if state[..4] != [0; 4] {
        return Err(SumcheckError::CorruptState);
    }
    if BatchSumcheckStatement::from_bytes(&stmt.to_bytes()).is_none() {
        return Err(SumcheckError::InvalidStatement);
    }
    if proof.len() != stmt.expected_proof_len() {
        return Err(SumcheckError::InvalidProof);
    }
    if proof[0..4] != SCPF_PROOF_MAGIC {
        return Err(SumcheckError::InvalidProof);
    }
    if proof[4] != stmt.v_p
        || proof[5] != stmt.v_m
        || proof[6] != stmt.v_k
        || proof[7] != stmt.v_n
    {
        return Err(SumcheckError::InvalidProof);
    }

    let y_eval = Ext5::from_canonical_bytes(&proof[8..48]).ok_or(SumcheckError::NonCanonicalField)?;
    let z_eval =
        Ext5::from_canonical_bytes(&proof[48..88]).ok_or(SumcheckError::NonCanonicalField)?;
    let b_eval =
        Ext5::from_canonical_bytes(&proof[88..128]).ok_or(SumcheckError::NonCanonicalField)?;
    let w_eval =
        Ext5::from_canonical_bytes(&proof[128..168]).ok_or(SumcheckError::NonCanonicalField)?;

    let mut tr = Sha256Transcript::new(b"dreggference-ptq1-batch-sc-v1");
    // Absorb the complete 144-byte canonical statement in ONE single-slice `sol_sha256` call!
    tr.absorb_tagged(0x01, &stmt.to_bytes());

    let v_p = stmt.v_p as usize;
    let v_m = stmt.v_m as usize;
    let v_k = stmt.v_k as usize;
    let v_n = stmt.v_n as usize;

    // No redundant full-account zeroing needed (fresh Solana accounts are zeroed by runtime).
    for i in 0..v_p {
        let t = tr.challenge_ext();
        let o = SC_OFF_TAU_P + i * 40;
        state[o..o + 40].copy_from_slice(&t.to_bytes());
    }
    for i in 0..v_m {
        let t = tr.challenge_ext();
        let o = SC_OFF_TAU_M + i * 40;
        state[o..o + 40].copy_from_slice(&t.to_bytes());
    }
    for i in 0..v_n {
        let t = tr.challenge_ext();
        let o = SC_OFF_TAU_N + i * 40;
        state[o..o + 40].copy_from_slice(&t.to_bytes());
    }

    tr.absorb_ext_tagged(0x02, &[y_eval, z_eval]);
    let mut claim = y_eval + z_eval.mul_base(Fp::new(stmt.q_mod));

    let mut off = 168usize;
    let mut r_idx = 0usize;

    // 1. `v_p` degree-3 projection-batching rounds (`r in S_3 ⊂ Ext5`, `|S_3| = p61^3 > 2^182.9`).
    let mut eq_p = Ext5::ONE;
    for i in 0..v_p {
        let y0 = Ext5::from_canonical_bytes(&proof[off..off + 40])
            .ok_or(SumcheckError::NonCanonicalField)?;
        let y2 = Ext5::from_canonical_bytes(&proof[off + 40..off + 80])
            .ok_or(SumcheckError::NonCanonicalField)?;
        let y3 = Ext5::from_canonical_bytes(&proof[off + 80..off + 120])
            .ok_or(SumcheckError::NonCanonicalField)?;
        tr.absorb_tagged(0x10, &proof[off..off + 120]);
        off += 120;
        let r = tr.challenge_s3();
        claim = reduce_deg3_s3(claim, y0, y2, y3, &r);

        let tau_o = SC_OFF_TAU_P + i * 40;
        let tp_full = Ext5::from_canonical_bytes(&state[tau_o..tau_o + 40]).unwrap();
        let tp = [tp_full.0[0], tp_full.0[1], tp_full.0[2]];
        let r_full = Ext5::from_s3(r);
        let prod = Ext5::mul_s3_s3(&tp, &r);
        let term = Ext5::ONE - tp_full - r_full + prod + prod;
        eq_p = if i == 0 { term } else { eq_p * term };

        let ro = SC_OFF_R_PT + r_idx * 40;
        state[ro..ro + 40].copy_from_slice(&r_full.to_bytes());
        r_idx += 1;
    }

    // 2. `v_k` degree-2 inner-dimension matmul rounds.
    for _ in 0..v_k {
        let y0 = Ext5::from_canonical_bytes(&proof[off..off + 40])
            .ok_or(SumcheckError::NonCanonicalField)?;
        let y2 = Ext5::from_canonical_bytes(&proof[off + 40..off + 80])
            .ok_or(SumcheckError::NonCanonicalField)?;
        tr.absorb_tagged(0x11, &proof[off..off + 80]);
        off += 80;
        let r = tr.challenge_s3();
        claim = reduce_deg2_s3(claim, y0, y2, &r);

        let ro = SC_OFF_R_PT + r_idx * 40;
        state[ro..ro + 40].copy_from_slice(&Ext5::from_s3(r).to_bytes());
        r_idx += 1;
    }

    // 3. `v_n` degree-2 output-dimension rounds.
    let mut eq_n = Ext5::ONE;
    for i in 0..v_n {
        let y0 = Ext5::from_canonical_bytes(&proof[off..off + 40])
            .ok_or(SumcheckError::NonCanonicalField)?;
        let y2 = Ext5::from_canonical_bytes(&proof[off + 40..off + 80])
            .ok_or(SumcheckError::NonCanonicalField)?;
        tr.absorb_tagged(0x12, &proof[off..off + 80]);
        off += 80;
        let r = tr.challenge_s3();
        claim = reduce_deg2_s3(claim, y0, y2, &r);

        let tau_o = SC_OFF_TAU_N + i * 40;
        let tn_full = Ext5::from_canonical_bytes(&state[tau_o..tau_o + 40]).unwrap();
        let tn = [tn_full.0[0], tn_full.0[1], tn_full.0[2]];
        let r_full = Ext5::from_s3(r);
        let prod = Ext5::mul_s3_s3(&tn, &r);
        let term = Ext5::ONE - tn_full - r_full + prod + prod;
        eq_n = if i == 0 { term } else { eq_n * term };

        let ro = SC_OFF_R_PT + r_idx * 40;
        state[ro..ro + 40].copy_from_slice(&r_full.to_bytes());
        r_idx += 1;
    }

    debug_assert_eq!(off, proof.len());
    tr.absorb_ext_tagged(0x03, &[b_eval, w_eval]);

    // 4. Final Sumcheck boundary equation: `claim == eq(tau_p, r_p) * eq(tau_n, r_n) * b_eval * w_eval`.
    let expected = eq_p * eq_n * b_eval * w_eval;
    if claim != expected {
        return Err(SumcheckError::FinalBoundaryMismatch);
    }

    // Persist verified session state.
    state[SC_OFF_MAGIC..SC_OFF_MAGIC + 4].copy_from_slice(&BPSC_STATE_MAGIC);
    state[SC_OFF_VERIFIED] = 1;
    state[SC_OFF_IO_VERIFIED] = 0;
    state[SC_OFF_RANGE_VERSION] = 0;
    state[SC_OFF_V_P] = stmt.v_p;
    state[SC_OFF_V_M] = stmt.v_m;
    state[SC_OFF_V_K] = stmt.v_k;
    state[SC_OFF_V_N] = stmt.v_n;
    state[SC_OFF_NUM_USERS..SC_OFF_NUM_USERS + 4].copy_from_slice(&stmt.num_users.to_le_bytes());
    state[SC_OFF_Q_MOD..SC_OFF_Q_MOD + 8].copy_from_slice(&stmt.q_mod.to_le_bytes());
    state[SC_OFF_AUTHORITY..SC_OFF_AUTHORITY + 32].copy_from_slice(authority);
    state[SC_OFF_WEIGHT_ROOT..SC_OFF_WEIGHT_ROOT + 32].copy_from_slice(&stmt.weight_commit_root);
    state[SC_OFF_BATCH_B_ROOT..SC_OFF_BATCH_B_ROOT + 32].copy_from_slice(&stmt.batch_b_root);
    state[SC_OFF_BATCH_Y_ROOT..SC_OFF_BATCH_Y_ROOT + 32].copy_from_slice(&stmt.batch_y_root);
    state[SC_OFF_BATCH_Z_ROOT..SC_OFF_BATCH_Z_ROOT + 32].copy_from_slice(&stmt.batch_z_root);
    state[SC_OFF_Y_EVAL..SC_OFF_Y_EVAL + 40].copy_from_slice(&y_eval.to_bytes());
    state[SC_OFF_Z_EVAL..SC_OFF_Z_EVAL + 40].copy_from_slice(&z_eval.to_bytes());
    state[SC_OFF_B_EVAL..SC_OFF_B_EVAL + 40].copy_from_slice(&b_eval.to_bytes());
    state[SC_OFF_W_EVAL..SC_OFF_W_EVAL + 40].copy_from_slice(&w_eval.to_bytes());
    Ok(())
}

/// Zero-alloc O(2^d) streaming multilinear extension evaluator over canonical little-endian `Fp61`
/// `u64` entries using a tiny `d`-slot carry stack (`<= 28 * 40 = 1,120 B` stack!).
#[inline(never)]
pub fn eval_mle_fp_bytes(raw_u64_le: &[u8], pt: &[Ext5]) -> Result<Ext5, SumcheckError> {
    let d = pt.len();
    if d > MAX_SUMCHECK_VARS {
        return Err(SumcheckError::InvalidStatement);
    }
    let len = 1usize << d;
    if raw_u64_le.len() != len * 8 {
        return Err(SumcheckError::InvalidProof);
    }
    if d == 0 {
        let v = Fp::from_bytes(raw_u64_le[0..8].try_into().unwrap())
            .ok_or(SumcheckError::NonCanonicalField)?;
        return Ok(Ext5::from_base(v));
    }
    // Level 0 pairs are pure base-field `Fp`: fold two `Fp`s into `Ext5` using only 1 `mul_base`!
    let r0 = pt[0];
    let mut stack = [Ext5::ZERO; MAX_SUMCHECK_VARS];
    let pairs = len / 2;
    for pair_idx in 0..pairs {
        let o0 = pair_idx * 16;
        let f0 = Fp::from_bytes(raw_u64_le[o0..o0 + 8].try_into().unwrap())
            .ok_or(SumcheckError::NonCanonicalField)?;
        let f1 = Fp::from_bytes(raw_u64_le[o0 + 8..o0 + 16].try_into().unwrap())
            .ok_or(SumcheckError::NonCanonicalField)?;
        let mut val = Ext5::from_base(f0) + r0.mul_base(f1 - f0);
        let mut k = pair_idx;
        let mut b = 1usize;
        while (k & 1) == 1 {
            let v0 = stack[b];
            let p_b = &pt[b].0;
            val = if p_b[3] == Fp::ZERO && p_b[4] == Fp::ZERO {
                v0 + (val - v0).mul_s3(&[p_b[0], p_b[1], p_b[2]])
            } else {
                v0 + (val - v0) * pt[b]
            };
            k >>= 1;
            b += 1;
        }
        if b < d {
            stack[b] = val;
        } else {
            return Ok(val);
        }
    }
    Err(SumcheckError::CorruptState)
}

/// Verify staged `(B_c, Y_c, Z_wrap)` matrices directly against `sc_state`'s committed roots AND
/// exact multilinear boundary evaluations `(b_eval, y_eval, z_eval)`!
#[inline(never)]
pub fn verify_staged_io_matrices(sc_state: &mut [u8], io_buf: &[u8]) -> Result<(), SumcheckError> {
    if sc_state.len() < BPSC_STATE_LEN
        || sc_state[SC_OFF_MAGIC..SC_OFF_MAGIC + 4] != BPSC_STATE_MAGIC
        || sc_state[SC_OFF_VERIFIED] != 1
    {
        return Err(SumcheckError::CorruptState);
    }
    let v_p = sc_state[SC_OFF_V_P] as usize;
    let v_m = sc_state[SC_OFF_V_M] as usize;
    let v_k = sc_state[SC_OFF_V_K] as usize;
    let v_n = sc_state[SC_OFF_V_N] as usize;
    let dims = [v_p as u8, v_m as u8, v_k as u8, v_n as u8];

    let b_elems = 1usize
        .checked_shl((v_p + v_m + v_k) as u32)
        .ok_or(SumcheckError::InvalidStatement)?;
    let y_elems = 1usize
        .checked_shl((v_p + v_m + v_n) as u32)
        .ok_or(SumcheckError::InvalidStatement)?;
    let b_bytes = b_elems.checked_mul(8).ok_or(SumcheckError::InvalidStatement)?;
    let y_bytes = y_elems.checked_mul(8).ok_or(SumcheckError::InvalidStatement)?;
    let total_bytes = b_bytes
        .checked_add(y_bytes)
        .and_then(|v| v.checked_add(y_bytes))
        .ok_or(SumcheckError::InvalidStatement)?;
    if io_buf.len() != total_bytes {
        return Err(SumcheckError::InvalidProof);
    }

    let b_slice = &io_buf[..b_bytes];
    let y_slice = &io_buf[b_bytes..b_bytes + y_bytes];
    let z_slice = &io_buf[b_bytes + y_bytes..];

    if sc_state[SC_OFF_Q_MOD..SC_OFF_Q_MOD + 8] != crate::fp::Q5.to_le_bytes() || v_k > 14 {
        return Err(SumcheckError::InvalidStatement);
    }
    for (matrix, bound, signed) in [
        (b_slice, crate::fp::Q5 / 2, true),
        (y_slice, crate::fp::Q5 - 1, false),
        (z_slice, Z_MAX, true),
    ] {
        for word in matrix.chunks_exact(8) {
            let x = u64::from_le_bytes(word.try_into().unwrap());
            if x > bound && !(signed && x < crate::fp::P && x >= crate::fp::P - bound) {
                return Err(SumcheckError::NonCanonicalField);
            }
        }
    }
    if hash_batch_matrix(DOMAIN_BATCH_B, dims, b_slice)
        != sc_state[SC_OFF_BATCH_B_ROOT..SC_OFF_BATCH_B_ROOT + 32]
    {
        return Err(SumcheckError::IoRootMismatch);
    }
    if hash_batch_matrix(DOMAIN_BATCH_Y, dims, y_slice)
        != sc_state[SC_OFF_BATCH_Y_ROOT..SC_OFF_BATCH_Y_ROOT + 32]
    {
        return Err(SumcheckError::IoRootMismatch);
    }
    if hash_batch_matrix(DOMAIN_BATCH_Z, dims, z_slice)
        != sc_state[SC_OFF_BATCH_Z_ROOT..SC_OFF_BATCH_Z_ROOT + 32]
    {
        return Err(SumcheckError::IoRootMismatch);
    }

    // Build `(r_p, tau_m, r_k)` for `B_c` and `(tau_p, tau_m, tau_n)` for `Y_c` and `Z_wrap`.
    let mut pt = [Ext5::ZERO; MAX_SUMCHECK_VARS];

    let b_vars = v_p + v_m + v_k;
    if b_vars > MAX_SUMCHECK_VARS {
        return Err(SumcheckError::InvalidStatement);
    }
    for i in 0..v_p {
        let o = SC_OFF_R_PT + i * 40;
        pt[i] = Ext5::from_canonical_bytes(&sc_state[o..o + 40]).unwrap();
    }
    for i in 0..v_m {
        let o = SC_OFF_TAU_M + i * 40;
        pt[v_p + i] = Ext5::from_canonical_bytes(&sc_state[o..o + 40]).unwrap();
    }
    for i in 0..v_k {
        let o = SC_OFF_R_PT + (v_p + i) * 40;
        pt[v_p + v_m + i] = Ext5::from_canonical_bytes(&sc_state[o..o + 40]).unwrap();
    }
    let b_actual = eval_mle_fp_bytes(b_slice, &pt[..b_vars])?;
    let b_claimed = Ext5::from_canonical_bytes(&sc_state[SC_OFF_B_EVAL..SC_OFF_B_EVAL + 40])
        .ok_or(SumcheckError::CorruptState)?;
    if b_actual != b_claimed {
        return Err(SumcheckError::IoEvalMismatch);
    }

    let y_vars = v_p + v_m + v_n;
    if y_vars > MAX_SUMCHECK_VARS {
        return Err(SumcheckError::InvalidStatement);
    }
    for i in 0..v_p {
        let o = SC_OFF_TAU_P + i * 40;
        pt[i] = Ext5::from_canonical_bytes(&sc_state[o..o + 40]).unwrap();
    }
    for i in 0..v_m {
        let o = SC_OFF_TAU_M + i * 40;
        pt[v_p + i] = Ext5::from_canonical_bytes(&sc_state[o..o + 40]).unwrap();
    }
    for i in 0..v_n {
        let o = SC_OFF_TAU_N + i * 40;
        pt[v_p + v_m + i] = Ext5::from_canonical_bytes(&sc_state[o..o + 40]).unwrap();
    }
    let y_actual = eval_mle_fp_bytes(y_slice, &pt[..y_vars])?;
    let y_claimed = Ext5::from_canonical_bytes(&sc_state[SC_OFF_Y_EVAL..SC_OFF_Y_EVAL + 40])
        .ok_or(SumcheckError::CorruptState)?;
    if y_actual != y_claimed {
        return Err(SumcheckError::IoEvalMismatch);
    }
    let z_actual = eval_mle_fp_bytes(z_slice, &pt[..y_vars])?;
    let z_claimed = Ext5::from_canonical_bytes(&sc_state[SC_OFF_Z_EVAL..SC_OFF_Z_EVAL + 40])
        .ok_or(SumcheckError::CorruptState)?;
    if z_actual != z_claimed {
        return Err(SumcheckError::IoEvalMismatch);
    }

    sc_state[SC_OFF_IO_VERIFIED] = 1;
    sc_state[SC_OFF_RANGE_VERSION] = 1;
    Ok(())
}
