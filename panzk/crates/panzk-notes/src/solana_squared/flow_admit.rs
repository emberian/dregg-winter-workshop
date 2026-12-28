// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-knowledge proof that a Hint-MLWE flow-curve ciphertext encrypts the exact funded limit order
//! committed in its `DRGPOOL5` escrow note (Lean `PanZk.Pool.FlowOrderAdmission`).
//!
//! The twelve public words are the escrow and fee commitments and the blinded short-word
//! digest. The verifier specializes a Lean-emitted SLBC4 template with its own market,
//! ladder and two triples of Fiat–Shamir draws, bound to the epoch key and ciphertext.
//! Each triple shares one weighted sum, with independent 100-bit digits.
//!
//! Every rank-dependent dimension is derived from [`FLOW_RANK`] and [`FLOW_DEGREE`], and all large
//! polynomial buffers live on the heap so both native nodes and `wasm32` browser provers remain
//! stack-safe across high Module-LWE ranks.

#![forbid(unsafe_code)]

// Also included by path in the wallet prover.
#[path = "flow_admit/record.rs"]
pub mod record;

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, Receivers, prove_slab_circuit, verify_slab_circuit_by};
use zeroize::Zeroizing;

use super::flow_curve::{
    CrtPoly, FLOW_DEGREE, FLOW_DELTA_MOD_Q0, FLOW_DELTA_MOD_Q1, FLOW_EFF_U_ERR_BOUND,
    FLOW_EFF_W_ERR_BOUND, FLOW_ESCROW_APP_TAG_DOMAIN, FLOW_RANK, FLOW_SHORT_BOUND, FlowEpochKey,
    FlowOrderCiphertext, FlowSide, FlowStepSchedule, Q0, Q1, add_mod, crt_intt256, crt_ntt256,
    crt_ntt_pointwise_mul_acc, crt_poly_sub, crt_reconstruct_centered, expand_flow_matrix_ntt,
    i128_to_crt, intt256_q0, intt256_q1, mul_mod, ntt256_q0, ntt256_q1,
};
use super::flow_keeper::{CLEARING_FEE, FlowLadder, GRAINS, KeeperFillCap, TERMS_TAG};
use super::shielded_note::{Hash, flow_admit_binding, flow_ciphertext_digest, hash32, words};
use super::tape::Tape;
use crate::checked;

/// Number of polynomial coefficients across all `FLOW_RANK` polynomials (`FLOW_RANK * 256`).
pub const RANK_COEFFS: usize = FLOW_RANK * FLOW_DEGREE;
/// Total number of short words proved (`r_o`, `\tilde{e}_1`, `\tilde{e}_2`).
pub const SHORT_WORDS: usize = 2 * RANK_COEFFS + FLOW_DEGREE;
/// Packed `u64` words holding `r_o` (4 bits each, 16 per word).
pub const R_WORDS: usize = RANK_COEFFS / 16;
/// Start word index of packed `\tilde{e}_1` (17 bits each, 3 per word).
pub const E1_BASE: usize = R_WORDS;
/// Packed `u64` words holding `\tilde{e}_1`.
pub const E1_WORDS: usize = RANK_COEFFS.div_ceil(3);
/// Start word index of packed `\tilde{e}_2` (19 bits each, 3 per word).
pub const E2_BASE: usize = E1_BASE + E1_WORDS;
/// Packed `u64` words holding `\tilde{e}_2`.
pub const E2_WORDS: usize = FLOW_DEGREE.div_ceil(3);
/// Total packed `u64` words read by `cuts`.
pub const CUT_WORDS: usize = E2_BASE + E2_WORDS;
/// Number of 12-word `TurboSHAKE256` chain blocks (at least 12 blinding words at the tail).
pub const BLOCKS: usize = (CUT_WORDS + 12).div_ceil(12);

/// Maximum single-order lot count admitted by the ledger.
pub const FLOW_ADMIT_MAX_LOTS: u64 = 1u64 << 30;

// Each sum row accepts at most 1,023 linear terms including the previous sum.
const CHUNK: usize = 960;
const TAIL: usize = 13 * CHUNK;
const TERMS: usize = SHORT_WORDS + FLOW_DEGREE;
const OFFSETS: usize = 16 + 2 * (TERMS + 1);
const _: () = assert!(TAIL <= SHORT_WORDS && TERMS - TAIL + 1 < 1024);
const MASK61: u64 = (1u64 << 61) - 1;
const MODULI: [u64; 6] = [Q0, Q0, Q0, Q1, Q1, Q1];
const CHAIN_TAG: &[u8; 7] = b"DRGFADM";
const NOTE_TAG: &[u8] = b"DRGPN5\x01";

/// Only embedded data names patch sites. No wire or prover-controlled indices.
struct Template {
    raw: Vec<u8>,
    offsets: Vec<usize>,
}

/// Expand the two static files from Lean `PrivateDefiEmit.packAdmission`.
/// This format is only used for embedded data. The verifier reads ordinary SLBC.
fn unpack_admission(src: &[u8]) -> Option<Vec<u8>> {
    fn word(src: &mut &[u8]) -> Option<usize> {
        let (a, rest) = src.split_first_chunk::<4>()?;
        *src = rest;
        Some(u32::from_le_bytes(*a) as usize)
    }
    let mut src = src.strip_prefix(b"FLAD")?;
    let size = word(&mut src)?;
    let mut out = Vec::new();
    out.try_reserve_exact(size).ok()?;
    while !src.is_empty() {
        let (n, d) = (word(&mut src)?, word(&mut src)?);
        if n == 0 || n > size - out.len() {
            return None;
        }
        if d == 0 {
            let (literal, rest) = src.split_at_checked(n)?;
            out.extend_from_slice(literal);
            src = rest;
        } else {
            if d > out.len() / 2 || d % 2 != 0 || n % 2 != 0 {
                return None;
            }
            for _ in 0..n / 2 {
                let prev = |k: usize| {
                    let i = out.len() - k * d;
                    u16::from_le_bytes([out[i], out[i + 1]])
                };
                let x = prev(1).wrapping_mul(2).wrapping_sub(prev(2));
                out.extend_from_slice(&x.to_le_bytes());
            }
        }
    }
    (out.len() == size).then_some(out)
}

fn load_admission(circuit: &[u8], indices: &[u8]) -> Result<Template, &'static str> {
    let raw = unpack_admission(circuit).ok_or("expected a packed FLAD circuit")?;
    let indices = unpack_admission(indices).ok_or("expected packed FLAD weight offsets")?;
    if !raw.starts_with(b"SLBC\x04\0\0\0") || indices.len() != 4 * OFFSETS {
        return Err("expected the compact SLBC4 admission template");
    }
    let mut offsets = Vec::with_capacity(OFFSETS);
    let mut end = 40;
    for (i, &k) in indices.as_chunks::<4>().0.iter().enumerate() {
        let off = u32::from_le_bytes(k) as usize;
        let width = if i < 16 { 8 } else { 40 };
        if off < end || raw.get(off..).and_then(|b| b.get(..width)) != Some(&[0u8; 40][..width]) {
            return Err("invalid admission weight offset");
        }
        offsets.push(off);
        end = off + width;
    }
    Ok(Template { raw, offsets })
}

fn template() -> Result<&'static Template, String> {
    static K: OnceLock<Result<Template, &'static str>> = OnceLock::new();
    K.get_or_init(|| load_admission(
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_order_admit.slbc"),
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_order_admit.kept"),
    )).as_ref().map_err(|e| format!("flow admission key ({e}), run scripts/emit-all panzk/private-defi-flow-admit and rebuild"))
}

/// Public market and ladder parameters for [`FlowAdmissionProof`] (Lean `Market`, `Ladder`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmitStatement {
    pub venue: Hash,
    pub money: Hash,
    pub goods: Hash,
    pub ladder: FlowLadder,
    /// Maximum lots per order (`most <= FLOW_ADMIT_MAX_LOTS`).
    pub most: u64,
}

impl AdmitStatement {
    fn check(&self) -> Result<(), String> {
        if self.money == self.goods || self.most == 0 || self.most > FLOW_ADMIT_MAX_LOTS
            || self.ladder.price(0).is_none() || self.ladder.price(127).is_none()
        {
            return Err("invalid admission statement parameters".into());
        }
        Ok(())
    }
}

/// The 13,056 short-word and 256 step coefficients, then the right side.
struct Equation {
    coef: Vec<u64>,
    rhs: u64,
}

fn settings(st: &AdmitStatement) -> [u64; 16] {
    let mut out = [0; 16];
    for (dst, h) in out.chunks_exact_mut(4).zip([st.venue, st.money, st.goods]) {
        dst.copy_from_slice(&words(&h));
    }
    out[12..].copy_from_slice(&[st.ladder.base, st.ladder.step, st.ladder.size, st.most]);
    out
}

/// Little-endian digits at offsets 0, 100 and 200. Each value fits 100 bits.
fn pack([a, b, c]: [u128; 3]) -> [u64; 5] {
    debug_assert!((a | b | c) < 1 << 100);
    [a as u64, (a >> 64) as u64 | (b << 36) as u64, (b >> 28) as u64,
        (b >> 92) as u64 | (c << 8) as u64, (c >> 56) as u64]
}

fn specialize(st: &AdmitStatement, eqs: &[Equation; 6]) -> Result<LoadedSlabCircuit, String> {
    let t = template()?;
    let mut raw = t.raw.clone();
    let mut offsets = t.offsets.iter();
    for x in settings(st) {
        let &at = offsets.next().expect("one offset per market parameter");
        raw[at..at + 8].copy_from_slice(&x.to_le_bytes());
    }
    let mut put = |weight: [u64; 5]| {
        let &at = offsets.next().expect("one offset per weight");
        for (dst, word) in raw[at..at+40].chunks_exact_mut(8).zip(weight) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
    };
    for triple in eqs.chunks_exact(3) {
        // Product terms precede the linear terms of the last (step) row.
        for i in 0..TERMS {
            if i == TAIL {
                put(pack(std::array::from_fn(|j| triple[j].rhs.into())));
            }
            put(pack(std::array::from_fn(|j| triple[j].coef[i].into())));
        }
    }
    debug_assert!(offsets.next().is_none());
    LoadedSlabCircuit::from_slbc_vec(raw).map_err(|e| format!("flow admission template: {e:?}"))
}

/// Zero-knowledge ciphertext-to-escrow admission proof (`[digest (32 B) || fee commitment (32 B) || proof_bytes]`).
#[derive(Clone, Debug)]
pub struct FlowAdmissionProof {
    pub digest: Hash,
    pub fee_cm: Hash,
    pub proof: SlabCircuitProof,
}

impl FlowAdmissionProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let p = self.proof.to_bytes();
        let mut out = Vec::with_capacity(64 + p.len());
        out.extend_from_slice(&self.digest);
        out.extend_from_slice(&self.fee_cm);
        out.extend_from_slice(&p);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (digest, rest) = b.split_first_chunk::<32>()?;
        let (fee_cm, rest) = rest.split_first_chunk::<32>()?;
        let proof = SlabCircuitProof::from_bytes(rest)?;
        Some(FlowAdmissionProof { digest: *digest, fee_cm: *fee_cm, proof })
    }
}

/// Domain-separated 32-byte digest of `(matrix_seed, b_agg)` for Fiat–Shamir equation binding.
fn epoch_key_digest(epoch_key: &FlowEpochKey) -> Hash {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-admit-key/v1");
    ts.absorb(&epoch_key.matrix_seed);
    for poly in epoch_key.b_agg.iter() {
        for coeff in poly {
            ts.absorb(&coeff[0].to_le_bytes());
            ts.absorb(&coeff[1].to_le_bytes());
        }
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Lean `FlowOrderAdmission.chain`: iterative 1-block `TurboSHAKE256("DRGFADM", s ++ b)` over `BLOCKS` 12-word blocks.
fn chain_blocks(blocks: &[[u64; 12]]) -> [u64; 4] {
    let mut s = [0u64; 4];
    for b in blocks {
        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(CHAIN_TAG);
        for w in s.iter().chain(b.iter()) {
            ts.absorb(&w.to_le_bytes());
        }
        let mut out = [0u8; 32];
        ts.squeeze(&mut out);
        s = words(&out);
    }
    s
}

/// Extract short words from flat block words in the exact order of Lean `FlowOrderAdmission.cuts`.
fn unpack_cuts(flat: &[u64]) -> Vec<u64> {
    let mut xs = Vec::with_capacity(SHORT_WORDS);
    let get = |idx: usize| flat.get(idx).copied().unwrap_or(0);
    for k in 0..RANK_COEFFS {
        let w = get(k / 16);
        xs.push((w >> (4 * (k % 16))) & ((1u64 << 4) - 1));
    }
    for k in 0..RANK_COEFFS {
        let w = get(E1_BASE + k / 3);
        xs.push((w >> (17 * (k % 3))) & ((1u64 << 17) - 1));
    }
    for k in 0..FLOW_DEGREE {
        let w = get(E2_BASE + k / 3);
        xs.push((w >> (19 * (k % 3))) & ((1u64 << 19) - 1));
    }
    xs
}

fn signed_to_crt(p: &[i64; FLOW_DEGREE]) -> CrtPoly {
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        out[i] = i128_to_crt(i128::from(p[i]));
    }
    out
}

/// Sample a polynomial of `FLOW_DEGREE` uniform residues in `[0, q)` from `ts`.
fn sample_poly_mod(ts: &mut TurboShake256, q: u64) -> [u64; FLOW_DEGREE] {
    let mut out = [0u64; FLOW_DEGREE];
    let mut buf = [0u8; 136];
    let mut idx = 0usize;
    while idx < FLOW_DEGREE {
        ts.squeeze(&mut buf);
        for chunk in buf.chunks_exact(8) {
            if idx == FLOW_DEGREE {
                break;
            }
            let v = u64::from_le_bytes(chunk.try_into().expect("8 bytes")) & MASK61;
            if v < q {
                out[idx] = v;
                idx += 1;
            }
        }
    }
    out
}

#[inline]
fn ntt_prime(p: [u64; FLOW_DEGREE], limb_idx: usize) -> [u64; FLOW_DEGREE] {
    if limb_idx == 0 { ntt256_q0(p) } else { ntt256_q1(p) }
}

#[inline]
fn intt_prime(p: [u64; FLOW_DEGREE], limb_idx: usize) -> [u64; FLOW_DEGREE] {
    if limb_idx == 0 { intt256_q0(p) } else { intt256_q1(p) }
}

/// Independent, rejection-sampled coordinates at each prime. The digest fixes
/// the blinded short witness, and cm fixes the step before any draw.
fn derive_flow_admission_equations(
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    statement: &Hash,
) -> Result<[Equation; 6], String> {
    if epoch_key.b_agg.iter().flatten().any(|&[a, b]| a >= Q0 || b >= Q1) {
        return Err("noncanonical flow key coefficient".into());
    }
    let u_decomp = ct.decompress_u().map_err(|e| format!("decompress u: {e:?}"))?;
    let w_decomp = ct.decompress_w().map_err(|e| format!("decompress w: {e:?}"))?;
    let a_hat = expand_flow_matrix_ntt(&epoch_key.matrix_seed);
    let mut eqs = Vec::with_capacity(6);
    for (eq_idx, &q) in MODULI.iter().enumerate() {
        let limb_idx = eq_idx / 3;
        let delta_mod_q = if limb_idx == 0 { FLOW_DELTA_MOD_Q0 } else { FLOW_DELTA_MOD_Q1 };

        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(b"ssq/flow-admit-eq/v2");
        ts.absorb(statement);
        ts.absorb(&[eq_idx as u8]);

        let mut alpha_u = Vec::with_capacity(FLOW_RANK);
        let mut alpha_u_hat = Vec::with_capacity(FLOW_RANK);
        for _ in 0..FLOW_RANK {
            let p = sample_poly_mod(&mut ts, q);
            alpha_u_hat.push(ntt_prime(p, limb_idx));
            alpha_u.push(p);
        }
        let alpha_w = sample_poly_mod(&mut ts, q);
        let alpha_w_hat = ntt_prime(alpha_w, limb_idx);

        // Negacyclic adjoint: <alpha, P * r> = <INTT(NTT(alpha) * rev(NTT(P))), r> in Z_q[X]/(X^256 + 1).
        let mut coeff_r = Vec::with_capacity(FLOW_RANK);
        for j in 0..FLOW_RANK {
            // Canonical NTT factors, 26 products of < 122 bits. Reduce once.
            let mut sums = [0u128; FLOW_DEGREE];
            for i in 0..=FLOW_RANK {
                let (p, alpha) = if i == FLOW_RANK {
                    (&epoch_key.b_agg[j], &alpha_w_hat)
                } else {
                    (&a_hat[i][j], &alpha_u_hat[i])
                };
                for ((dst, x), y) in sums.iter_mut().zip(p.iter().rev()).zip(alpha) {
                    *dst += u128::from(x[limb_idx]) * u128::from(*y);
                }
            }
            let acc_hat = sums.map(|v| (v % u128::from(q)) as u64);
            coeff_r.push(intt_prime(acc_hat, limb_idx));
        }

        // Right-hand side modulo q: <alpha_u, u_decomp> + <alpha_w, w_decomp> + shift offsets.
        let mut rhs = 0u64;
        let mut sum_r = 0u64;
        let mut sum_e1 = 0u64;
        let mut sum_e2 = 0u64;
        for i in 0..FLOW_RANK {
            for c in 0..FLOW_DEGREE {
                rhs = add_mod(rhs, mul_mod(alpha_u[i][c], u_decomp[i][c][limb_idx], q), q);
                sum_r = add_mod(sum_r, coeff_r[i][c], q);
                sum_e1 = add_mod(sum_e1, alpha_u[i][c], q);
            }
        }
        for c in 0..FLOW_DEGREE {
            rhs = add_mod(rhs, mul_mod(alpha_w[c], w_decomp[c][limb_idx], q), q);
            sum_e2 = add_mod(sum_e2, alpha_w[c], q);
        }
        rhs = add_mod(rhs, mul_mod(8, sum_r, q), q);
        rhs = add_mod(rhs, mul_mod(1u64 << 16, sum_e1, q), q);
        rhs = add_mod(rhs, mul_mod(1u64 << 18, sum_e2, q), q);

        let mut coef = Vec::with_capacity(TERMS);
        coef.extend_from_slice(coeff_r.as_flattened());
        coef.extend_from_slice(alpha_u.as_flattened());
        coef.extend_from_slice(&alpha_w);
        coef.extend(alpha_w.map(|v| mul_mod(v, delta_mod_q, q)));
        eqs.push(Equation { coef, rhs });
    }
    Ok(eqs.try_into().ok().expect("six equations"))
}

fn public_words(cm: &Hash, fee_cm: &Hash, digest: &Hash) -> [u64; 12] {
    let mut out = [0; 12];
    for (dst, h) in out.chunks_exact_mut(4).zip([cm, fee_cm, digest]) {
        dst.copy_from_slice(&words(h));
    }
    out
}

fn steps_tape(t: &mut Tape, bits: &[bool], qty: u64) {
    if let Some((&bit, bits)) = bits.split_first() {
        let [lo, hi] = t.words(if bit { [0, qty] } else { [qty, 0] });
        steps_tape(t, bits, lo);
        steps_tape(t, bits, hi);
    }
}

/// Compute shifted effective encryption residuals `(\tilde{e}_1, \tilde{e}_2)` and pack
/// `(r_o + 8, \tilde{e}_1 + 2^16, \tilde{e}_2 + 2^18)` plus random blinding words into `BLOCKS` 12-word blocks.
fn build_short_blocks(
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    r_o: &[[i64; FLOW_DEGREE]],
    schedule: &FlowStepSchedule,
    rng: &mut XofRng,
) -> Result<Vec<[u64; 12]>, String> {
    if r_o.len() != FLOW_RANK {
        return Err("encryption randomness rank mismatch".into());
    }
    for row in r_o {
        if row.iter().any(|&v| v.unsigned_abs() > FLOW_SHORT_BOUND as u64) {
            return Err("encryption randomness exceeds short bound".into());
        }
    }
    let a_hat = expand_flow_matrix_ntt(&epoch_key.matrix_seed);
    let mut r_hat = Vec::with_capacity(FLOW_RANK);
    for row in r_o {
        r_hat.push(crt_ntt256(&signed_to_crt(row)));
    }
    let u_decomp = ct.decompress_u().map_err(|e| format!("decompress u: {e:?}"))?;
    let w_decomp = ct.decompress_w().map_err(|e| format!("decompress w: {e:?}"))?;

    let mut flat = vec![0u64; BLOCKS * 12];

    // Pack r_o + 8 (4 bits each, 16 per u64) into words 0..R_WORDS.
    for (i, row) in r_o.iter().enumerate() {
        for (c, &v) in row.iter().enumerate() {
            let k = i * FLOW_DEGREE + c;
            let shifted = u64::try_from(v + 8).map_err(|_| "negative shifted r_o")?;
            if shifted >= 16 {
                return Err("shifted r_o out of 4-bit range".into());
            }
            flat[k / 16] |= shifted << (4 * (k % 16));
        }
    }

    // Pack \tilde{e}_1 + 2^16 (17 bits each, 3 per u64) into words E1_BASE..E2_BASE.
    for i in 0..FLOW_RANK {
        let mut prod_u_hat = [[0u64; 2]; FLOW_DEGREE];
        for j in 0..FLOW_RANK {
            crt_ntt_pointwise_mul_acc(&mut prod_u_hat, &a_hat[i][j], &r_hat[j]);
        }
        let a_mul_r = crt_intt256(&prod_u_hat);
        let tilde_e1 = crt_poly_sub(&u_decomp[i], &a_mul_r);
        for c in 0..FLOW_DEGREE {
            let centered = crt_reconstruct_centered(tilde_e1[c]);
            if centered.abs() > FLOW_EFF_U_ERR_BOUND {
                return Err("effective u residual exceeds bound".into());
            }
            let shifted = u64::try_from(centered + (1i128 << 16)).map_err(|_| "shifted e1 underflow")?;
            if shifted >= (1u64 << 17) {
                return Err("shifted e1 out of 17-bit range".into());
            }
            let k = i * FLOW_DEGREE + c;
            flat[E1_BASE + k / 3] |= shifted << (17 * (k % 3));
        }
    }

    // Pack \tilde{e}_2 + 2^18 (19 bits each, 3 per u64) into words E2_BASE..CUT_WORDS.
    let mut prod_w_hat = [[0u64; 2]; FLOW_DEGREE];
    for j in 0..FLOW_RANK {
        crt_ntt_pointwise_mul_acc(&mut prod_w_hat, &epoch_key.b_agg[j], &r_hat[j]);
    }
    let b_dot_r = crt_intt256(&prod_w_hat);
    let w_minus_br = crt_poly_sub(&w_decomp, &b_dot_r);
    let tilde_e2 = crt_poly_sub(&w_minus_br, &schedule.scaled_crt_poly());
    for c in 0..FLOW_DEGREE {
        let centered = crt_reconstruct_centered(tilde_e2[c]);
        if centered.abs() > FLOW_EFF_W_ERR_BOUND {
            return Err("effective w residual exceeds bound".into());
        }
        let shifted = u64::try_from(centered + (1i128 << 18)).map_err(|_| "shifted e2 underflow")?;
        if shifted >= (1u64 << 19) {
            return Err("shifted e2 out of 19-bit range".into());
        }
        flat[E2_BASE + c / 3] |= shifted << (19 * (c % 3));
    }

    // Fill the trailing blinding words (at least 12 full 64-bit words) with fresh randomness.
    for slot in &mut flat[CUT_WORDS..] {
        *slot = rng.next_u64();
    }

    let blocks: Vec<[u64; 12]> = flat.chunks_exact(12).map(|ch| ch.try_into().expect("12 words")).collect();
    Ok(blocks)
}

/// The trace of Lean `Compact.portsM` and its two running sums.
fn build_witness(
    st: &AdmitStatement,
    cap: &KeeperFillCap,
    blocks: &[[u64; 12]],
    eqs: &[Equation; 6],
    public: &[u64],
) -> Result<Zeroizing<Vec<u64>>, String> {
    let mask = |b: bool| if b { u64::MAX } else { 0 };
    let salt = |s: &[u8; 24]| -> [u64; 3] { std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes"))) };
    let sell = cap.spec.side == FlowSide::Sell;
    let tick_u64 = u64::from(cap.spec.limit_tick);
    let qty = cap.spec.lot_qty;
    if tick_u64 >= 128 || qty == 0 || qty > st.most {
        return Err("order tick or quantity outside admission bounds".into());
    }

    let (venue_w, money_w, goods_w) = (words(&st.venue), words(&st.money), words(&st.goods));
    let mut t = Tape(public.to_vec());

    t.words(settings(st));
    t.word(1);
    // `orderM`:
    t.word(0); // zero ← litW 0
    t.words([0; 4]); // none4 ← allocPrivVec 4
    t.word(mask(sell)); // sell
    let tick_bits: [bool; 7] = std::array::from_fn(|i| ((tick_u64 >> (6 - i)) & 1) != 0);
    for &b in &tick_bits {
        t.word(mask(b)); // bitsM 7
    }
    // `weighM zero ticks`: allocate (c, x) downward for k = 6..0, then `addNoOverflowW` upward for k = 0..6.
    for (i, &b) in tick_bits.iter().enumerate() {
        let weight = 1u64 << (6 - i);
        t.word(weight); // litW (2 ^ l.length)
        t.word(if b { weight } else { 0 }); // selectMaskW b c zero
    }
    let mut partial = 0u64;
    for i in (0..7).rev() {
        if tick_bits[i] {
            partial += 1u64 << (6 - i);
        }
        t.word(partial); // addNoOverflowW x r
    }
    debug_assert_eq!(partial, tick_u64);

    t.word(qty);
    t.nonzero(qty);
    t.at_most(qty, st.most);
    t.words([cap.amount, cap.collateral_per_lot]);
    let owner = t.words(words(&cap.owner));
    let salt_in = t.words(salt(&cap.salt));
    let money_owner = t.words(words(&cap.to.money_owner));
    let goods_owner = t.words(words(&cap.to.goods_owner));
    let salt_out = t.words(salt(&cap.to.salt));
    let steps = t.word(st.ladder.step.checked_mul(tick_u64).ok_or("ladder step overflow")?);
    let price = t.add(st.ladder.base, steps).ok_or("ladder price overflow")?;
    let [unit] = t.select(sell, [st.ladder.size], [price]);
    let full = t.word(GRAINS);
    let least = t.word(full.checked_mul(unit).ok_or("collateral floor overflow")?);
    if least > cap.collateral_per_lot {
        return Err("order collateral_per_lot below ladder minimum".into());
    }
    t.at_most(least, cap.collateral_per_lot);
    let need = t.word(qty.checked_mul(cap.collateral_per_lot).ok_or("escrow need overflow")?);
    if need > cap.amount {
        return Err("escrow amount below required collateral".into());
    }
    t.at_most(need, cap.amount);
    let asset = t.select(sell, goods_w, money_w);
    let terms = t.sponge(TERMS_TAG, &[&money_owner[..], &goods_owner, &salt_out, &[mask(sell), tick_u64, qty]].concat());
    let tag = t.sponge(FLOW_ESCROW_APP_TAG_DOMAIN, &[&venue_w[..], &terms, &[cap.collateral_per_lot]].concat());
    let cm = t.sponge(NOTE_TAG, &[&asset[..], &[cap.amount], &owner, &tag, &salt_in].concat());
    let rate = t.word(CLEARING_FEE);
    let [buy_lots] = t.select(sell, [0], [qty]);
    let fee = t.word(buy_lots.checked_mul(rate).ok_or("flow fee overflow")?);
    t.sponge(NOTE_TAG, &[&asset[..], &[fee], &owner, &cm, &salt_in].concat());

    // `allocBlocks blocks`
    for b in blocks {
        t.words(*b);
    }

    // `chainM x.none4 bs`
    let mut s = [0u64; 4];
    for b in blocks {
        s = t.sponge(CHAIN_TAG, &[&s[..], &b[..]].concat());
    }

    let xs = Zeroizing::new(unpack_cuts(blocks.as_flattened()));
    for (part, lo, hi) in [
        (&xs[..RANK_COEFFS], 4, 12),
        (&xs[RANK_COEFFS..2 * RANK_COEFFS], 32764, 98308),
        (&xs[2 * RANK_COEFFS..], 131068, 393220),
    ] {
        t.0.extend_from_slice(part);
        t.words([lo, hi]);
        for &x in part {
            t.at_most(lo, x);
            t.at_most(x, hi);
        }
    }
    let mut bits = [sell; 8];
    bits[1..].copy_from_slice(&tick_bits);
    steps_tape(&mut t, &bits, qty);

    let place = usize::from(sell) * 128 + usize::from(cap.spec.limit_tick);
    for (group, triple) in eqs.chunks_exact(3).enumerate() {
        let q = u128::from(MODULI[3 * group]);
        let mut sums = [0u128; 3];
        for (k, chunk) in xs[..TAIL].chunks_exact(CHUNK).enumerate() {
            for (acc, eq) in sums.iter_mut().zip(triple) {
                for (&x, &c) in chunk.iter().zip(&eq.coef[k * CHUNK..]) {
                    *acc += u128::from(x) * u128::from(c);
                }
            }
            t.words(pack(sums));
        }
        for (acc, eq) in sums.into_iter().zip(triple) {
            let tail: u128 = xs[TAIL..].iter().zip(&eq.coef[TAIL..SHORT_WORDS])
                .map(|(&x, &c)| u128::from(x) * u128::from(c)).sum();
            let total = acc + tail + u128::from(qty) * u128::from(eq.coef[SHORT_WORDS + place]);
            if total % q != u128::from(eq.rhs) || total / q >= 1 << 35 {
                return Err("ciphertext does not satisfy derived MLWE admission equation".into());
            }
            t.word((total / q) as u64);
        }
    }

    Ok(Zeroizing::new(t.0))
}

/// Prove that `ct` encrypts the exact funded limit order opening `cap` under `epoch_key`
/// (`PanZk.Pool.FlowOrderAdmission.Compact.rows`).
#[allow(clippy::too_many_arguments)]
pub fn prove_flow_admission(
    st: &AdmitStatement,
    cap: &KeeperFillCap,
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    r_o: &[[i64; FLOW_DEGREE]],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<FlowAdmissionProof, String> {
    st.check()?;
    if cap.venue_id != st.venue || ct.venue_id != st.venue {
        return Err("flow admission venue mismatch".into());
    }
    cap.funded(&st.ladder).map_err(|e| format!("order unfunded: {e:?}"))?;
    let cm = cap.escrow(&st.money, &st.goods).commitment();
    if cm != ct.escrow_note_cm {
        return Err("ciphertext escrow_note_cm does not match cap".into());
    }
    let schedule = FlowStepSchedule::from_limit_order(cap.spec).map_err(|e| format!("schedule: {e:?}"))?;
    let ct_dg = flow_ciphertext_digest(&ct.to_bytes());
    let mut blind_rng = XofRng::bound(seed, b"solana-squared/flow-admit-blind/v1", &[&st.venue, &cm, &ct_dg], &[]);
    let blocks = build_short_blocks(epoch_key, ct, r_o, &schedule, &mut blind_rng)?;
    let digest_w = chain_blocks(&blocks);
    let digest: Hash = std::array::from_fn(|i| digest_w[i / 8].to_le_bytes()[i % 8]);
    let key_dg = epoch_key_digest(epoch_key);
    let fee_cm = cap.fee_note(&cap.escrow(&st.money, &st.goods)).ok_or("flow fee overflow")?.commitment();
    let binding = binding(st, &cm, &fee_cm, &digest, &key_dg, &ct_dg);
    let eqs = derive_flow_admission_equations(epoch_key, ct, &binding)?;
    let public = public_words(&cm, &fee_cm, &digest);
    let w = build_witness(st, cap, &blocks, &eqs, &public)?;
    let circuit = specialize(st, &eqs)?;
    let mut prove_rng = XofRng::bound(seed, b"solana-squared/flow-admit-prove/v1", &[&binding], &[&w]);
    let proof = prove_slab_circuit(&circuit, &public, &w, &binding, profile, Destination::Chain, &mut prove_rng)
        .map_err(|e| format!("flow admission proof: {e:?}"))?;
    Ok(FlowAdmissionProof { digest, fee_cm, proof })
}

/// One transcript prefix for the six draws, the proof and the verification cache.
/// Both note commitments and the blinded chain digest precede every draw.
fn binding(st: &AdmitStatement, cm: &Hash, fee: &Hash, digest: &Hash, key: &Hash, ct: &Hash) -> Hash {
    let market = settings(st).map(u64::to_le_bytes);
    hash32(b"ssq/flow-admit/v2", &[&flow_admit_binding(&st.venue, cm, digest, ct), fee, key, market.as_flattened()])
}

/// The typed public statement shared by both admission receivers.
#[derive(Clone, Copy)]
struct Statement {
    binding: Hash,
    public: [u64; 12],
}

fn statement(
    st: &AdmitStatement,
    cm: &Hash,
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    admit: &FlowAdmissionProof,
) -> Result<Statement, String> {
    st.check()?;
    if ct.venue_id != st.venue || ct.escrow_note_cm != *cm || *cm == [0; 32] {
        return Err("flow admission ciphertext header mismatch".into());
    }
    // Check both vector lengths before looking up their concatenated wire digest.
    if ct.u_compressed.len() != super::flow_curve::FLOW_U_COMPRESSED_BYTES
        || ct.w_compressed.len() != super::flow_curve::FLOW_W_COMPRESSED_BYTES {
        return Err("flow admission ciphertext length mismatch".into());
    }
    let key_dg = epoch_key_digest(epoch_key);
    let ct_dg = flow_ciphertext_digest(&ct.to_bytes());
    let binding = binding(st, cm, &admit.fee_cm, &admit.digest, &key_dg, &ct_dg);
    let public = public_words(cm, &admit.fee_cm, &admit.digest);
    Ok(Statement { binding, public })
}

impl Statement {
    fn circuit(&self, st: &AdmitStatement, key: &FlowEpochKey, ct: &FlowOrderCiphertext) -> Result<LoadedSlabCircuit, String> {
        specialize(st, &derive_flow_admission_equations(key, ct, &self.binding)?)
    }

    fn verify(&self, st: &AdmitStatement, key: &FlowEpochKey, ct: &FlowOrderCiphertext,
              admit: &FlowAdmissionProof, profile: BinZkProfile, by: Receivers) -> Result<(), String> {
        let circuit = self.circuit(st, key, ct)?;
        verify_slab_circuit_by(&circuit, &self.public, &self.binding, profile, Destination::Chain, &admit.proof, by)
            .map_err(|e| format!("flow order admission: {e:?}"))
    }
}

/// Verify a [`FlowAdmissionProof`] against `(st, cm, epoch_key, ct)` without knowing any order plaintext.
pub fn verify_flow_admission(
    st: &AdmitStatement,
    cm: &Hash,
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    admit: &FlowAdmissionProof,
    profile: BinZkProfile,
) -> Result<(), String> {
    let stmt = statement(st, cm, epoch_key, ct, admit)?;
    let cache = checked::key("flow-admission-v2", &[&stmt.binding, &[profile.id()], &admit.proof.to_bytes()]);
    let st = *st;
    let check = move |key: &FlowEpochKey, ct: &FlowOrderCiphertext, proof: &FlowAdmissionProof| {
        stmt.verify(&st, key, ct, proof, profile, Receivers::Rust)
    };
    checked::once(cache, || check(epoch_key, ct, admit), || {
        let (key, ct, admit) = (epoch_key.clone(), ct.clone(), admit.clone());
        Box::new(move || check(&key, &ct, &admit))
    })
}

/// Synchronously replay the public Chain proof with the compiled Lean flat
/// receivers, including all SLBC4 multiplier runs. Never defer this check,
/// reuse a native verdict or fall back to a different receiver. The host
/// still supplies the arena and checks the bound PCS opening. This does
/// not register a recursive child or authorize a settlement.
pub fn verify_flow_admission_compiled(
    st: &AdmitStatement,
    cm: &Hash,
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    admit: &FlowAdmissionProof,
    profile: BinZkProfile,
) -> Result<(), String> {
    statement(st, cm, epoch_key, ct, admit)?.verify(st, epoch_key, ct, admit, profile, Receivers::Lean)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::flow_curve::{FlowKeyDeal, FlowOrderSpec, encrypt_flow_limit_order};
    use super::super::flow_keeper::FlowPayee;

    const LADDER: FlowLadder = FlowLadder { base: 10, step: 1, size: 7 };

    fn fixture(side: FlowSide, lot_qty: u64, limit_tick: u8, n: u8) -> (AdmitStatement, FlowEpochKey, KeeperFillCap, FlowOrderCiphertext, Vec<[i64; FLOW_DEGREE]>) {
        let st = AdmitStatement { venue: [9; 32], money: [1; 32], goods: [2; 32], ladder: LADDER, most: FLOW_ADMIT_MAX_LOTS };
        let key = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 16).unwrap().epoch_key;
        let collateral_per_lot = LADDER.collateral(side, limit_tick).unwrap();
        let cap = KeeperFillCap {
            venue_id: st.venue,
            spec: FlowOrderSpec { side, lot_qty, limit_tick },
            collateral_per_lot,
            amount: lot_qty * collateral_per_lot + 17,
            owner: [n; 32],
            salt: [n ^ 0x11; 24],
            to: FlowPayee { money_owner: [n ^ 0x22; 32], goods_owner: [n ^ 0x33; 32], salt: [n ^ 0x44; 24] },
        };
        let escrow = cap.escrow(&st.money, &st.goods);
        let (ct, wit) = encrypt_flow_limit_order(&key, st.venue, cap.spec, collateral_per_lot, escrow, cap.to, &[n ^ 0x55; 32]).unwrap();
        (st, key, cap, ct, wit.r_o.to_vec())
    }

    #[test]
    fn negacyclic_adjoint_identity_holds_for_both_crt_primes() {
        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(b"test-negacyclic-adjoint");
        for (limb_idx, q) in [(0usize, Q0), (1usize, Q1)] {
            let p_hat = sample_poly_mod(&mut ts, q);
            let r = sample_poly_mod(&mut ts, q);
            let alpha = sample_poly_mod(&mut ts, q);
            let r_hat = ntt_prime(r, limb_idx);
            let mut pr_hat = [0u64; FLOW_DEGREE];
            for t in 0..FLOW_DEGREE {
                pr_hat[t] = mul_mod(p_hat[t], r_hat[t], q);
            }
            let pr = intt_prime(pr_hat, limb_idx);
            let mut lhs = 0u64;
            for c in 0..FLOW_DEGREE {
                lhs = add_mod(lhs, mul_mod(alpha[c], pr[c], q), q);
            }
            let alpha_hat = ntt_prime(alpha, limb_idx);
            let mut adj_hat = [0u64; FLOW_DEGREE];
            for t in 0..FLOW_DEGREE {
                adj_hat[t] = mul_mod(alpha_hat[t], p_hat[FLOW_DEGREE - 1 - t], q);
            }
            let adj = intt_prime(adj_hat, limb_idx);
            let mut rhs = 0u64;
            for k in 0..FLOW_DEGREE {
                rhs = add_mod(rhs, mul_mod(adj[k], r[k], q), q);
            }
            assert_eq!(lhs, rhs, "negacyclic adjoint mismatch for prime {q}");
        }
    }

    #[test]
    fn admission_rejects_malformed_and_incomplete_embedded_keys() {
        let pack = |raw: &[u8]| {
            let n = (raw.len() as u32).to_le_bytes();
            [&b"FLAD"[..], &n, &n, &[0; 4], raw].concat()
        };
        let raw = b"SLBC\x04\0\0\0";
        let literal = pack(raw);
        assert!(load_admission(&literal, &pack(&[0; 4])).is_err());
        assert!(load_admission(&literal, &pack(&vec![0; 4 * OFFSETS])).is_err());
        assert!(load_admission(b"SLBC", &[]).is_err());
        for n in 0..literal.len() {
            assert!(unpack_admission(&literal[..n]).is_none());
        }
        // No previous pair of words, and a distance shorter than a word.
        assert!(unpack_admission(b"FLAD\x02\0\0\0\x02\0\0\0\x02\0\0\0").is_none());
        assert!(unpack_admission(b"FLAD\x04\0\0\0\x02\0\0\0\0\0\0\0ab\x02\0\0\0\x01\0\0\0").is_none());
    }

    #[test]
    fn compact_range_endpoints_are_inclusive() {
        // Isolate the range checks. Zero weights remove the ciphertext equations
        // from this fixture only. Recompute the chain and its public digest after
        // every edit, so only the interval can distinguish the two witnesses.
        let (st, _, cap, ct, _) = fixture(FlowSide::Sell, FLOW_ADMIT_MAX_LOTS, 127, 3);
        let cm = ct.escrow_note_cm;
        let fee_cm = cap.fee_note(&cap.escrow(&st.money, &st.goods)).unwrap().commitment();
        let eqs = std::array::from_fn(|_| Equation { coef: vec![0; TERMS], rhs: 0 });
        let circuit = specialize(&st, &eqs).unwrap();
        let mut blocks = vec![[0; 12]; BLOCKS];
        let segments = [(0, E1_BASE, 4, 16, 4, 12),
            (E1_BASE, E2_BASE, 17, 3, 32764, 98308),
            (E2_BASE, CUT_WORDS, 19, 3, 131068, 393220)];
        for (start, end, width, count, lo, hi) in segments {
            let word = (0..count).fold(0u64, |w, i| w | (if i == 1 { hi } else { lo }) << (i * width));
            blocks.as_flattened_mut()[start..end].fill(word);
        }
        let check = |bs: &[[u64; 12]]| {
            let dg = chain_blocks(bs);
            let digest = std::array::from_fn(|i| dg[i / 8].to_le_bytes()[i % 8]);
            let public = public_words(&cm, &fee_cm, &digest);
            let full = build_witness(&st, &cap, bs, &eqs, &public).unwrap();
            circuit.lean_check(&public, &full)
        };
        assert!(check(&blocks));
        for (start, _, width, _, _, _) in segments {
            let saved = blocks.as_flattened()[start];
            for bad in [saved - 1, saved + (1 << width)] {
                blocks.as_flattened_mut()[start] = bad;
                assert!(!check(&blocks), "word {start}");
            }
            blocks.as_flattened_mut()[start] = saved;
        }
    }

    #[test]
    fn maximum_short_words_and_lots_have_separate_accumulators() {
        let (st, _, cap, ct, _) = fixture(FlowSide::Sell, FLOW_ADMIT_MAX_LOTS, 127, 3);
        let fee = cap.fee_note(&cap.escrow(&st.money, &st.goods)).unwrap().commitment();
        let mut blocks = vec![[0; 12]; BLOCKS];
        let flat = blocks.as_flattened_mut();
        flat[..E1_BASE].fill(0xcccc_cccc_cccc_cccc);
        flat[E1_BASE..E2_BASE].fill(98308 * (1 + (1 << 17) + (1 << 34)));
        flat[E2_BASE..CUT_WORDS].fill(393220 * (1 + (1 << 19) + (1 << 38)));
        let dg = chain_blocks(&blocks);
        let digest = std::array::from_fn(|i| dg[i / 8].to_le_bytes()[i % 8]);
        let public = public_words(&ct.escrow_note_cm, &fee, &digest);
        let total = 6400 * (12 + 98308) + 256 * 393220 + FLOW_ADMIT_MAX_LOTS;
        let eqs = std::array::from_fn(|i| {
            // Each weight is -(i+1) in its prime. Compute the right side
            // independently of both the witness loop and the NTT.
            let n = (i + 1) as u64;
            let q = MODULI[i];
            Equation { coef: vec![q - n; TERMS], rhs: q - total * n }
        });
        let w = build_witness(&st, &cap, &blocks, &eqs, &public).unwrap();
        assert!(specialize(&st, &eqs).unwrap().lean_check(&public, &w));
    }

    #[test]
    fn flow_admission_witness_passes_lean_check_and_rejects_poisoned_ciphertext() {
        for (side, qty, tick, n) in [(FlowSide::Buy, 3, 73, 1), (FlowSide::Sell, 5, 42, 2)] {
            let (st, key, cap, ct, r_o) = fixture(side, qty, tick, n);
            let schedule = FlowStepSchedule::from_limit_order(cap.spec).unwrap();
            let cm = cap.escrow(&st.money, &st.goods).commitment();
            let mut rng = XofRng::bound([n; 32], b"test-blind", &[], &[]);
            let blocks = build_short_blocks(&key, &ct, &r_o, &schedule, &mut rng).unwrap();
            let digest_w = chain_blocks(&blocks);
            let digest: Hash = std::array::from_fn(|i| digest_w[i / 8].to_le_bytes()[i % 8]);
            let note = cap.fee_note(&cap.escrow(&st.money, &st.goods)).unwrap();
            assert_eq!(note.amount, if side == FlowSide::Buy { 15_000 } else { 0 });
            let fee_cm = note.commitment();
            let bind = |bytes: &[u8]| binding(&st, &cm, &fee_cm, &digest, &epoch_key_digest(&key), &flow_ciphertext_digest(bytes));
            let eqs = derive_flow_admission_equations(&key, &ct, &bind(&ct.to_bytes())).unwrap();
            let public = public_words(&cm, &fee_cm, &digest);
            let full = build_witness(&st, &cap, &blocks, &eqs, &public).unwrap();
            let circuit = specialize(&st, &eqs).unwrap();
            let (words, and, mul, reads, calls) = circuit.mosaic_cost_counts();
            let products: usize = circuit.mul_shapes().iter().map(|(_, n)| n).sum();
            assert_eq!(circuit.pub_io_len(), 12);
            assert!(words <= 115_361 && and <= 138_684);
            assert_eq!((mul, products - mul), (4, 28));
            println!("compact admission {words} words, {and} AND, {mul} mul, {} sum rows", products - mul);
            assert_eq!((reads, calls), (0, 0));
            assert!(circuit.lean_check(&public, &full), "side={side:?}");
            let mut changed = full.clone();
            // Two tails of 13 five-word partial sums and three quotient digits.
            for end in [full.len() - (13 * 5 + 3), full.len()] {
                for i in end - 3..end {
                    changed[i] ^= 1;
                    assert!(!circuit.lean_check(&public, &changed), "quotient at {i}");
                    changed[i] ^= 1;
                }
            }
            let bad_st = AdmitStatement { most: st.most - 1, ..st };
            assert!(!specialize(&bad_st, &eqs).unwrap().lean_check(&public, &full));

            // Poisoning a ciphertext byte breaks the derived equations.
            let mut poisoned_bytes = ct.to_bytes();
            let last = poisoned_bytes.len() - 1;
            poisoned_bytes[last] ^= 1;
            let poisoned_ct = FlowOrderCiphertext::from_bytes(&poisoned_bytes).unwrap();
            let bad_eqs = derive_flow_admission_equations(&key, &poisoned_ct, &bind(&poisoned_bytes)).unwrap();
            assert!(build_witness(&st, &cap, &blocks, &bad_eqs, &public).is_err());
            assert!(!specialize(&st, &bad_eqs).unwrap().lean_check(&public, &full));
        }
    }

    #[test]
    fn flow_admission_proof_verifies_and_rejects_tampering() {
        let (st, key, cap, ct, r_o) = fixture(FlowSide::Buy, 4, 65, 7);
        let cm = cap.escrow(&st.money, &st.goods).commitment();
        let started = std::time::Instant::now();
        let admit = prove_flow_admission(&st, &cap, &key, &ct, &r_o, BinZkProfile::Everyday80, [0x77; 32]).unwrap();
        let proving = started.elapsed();
        let wire = admit.to_bytes();
        let started = std::time::Instant::now();
        let decoded = FlowAdmissionProof::from_bytes(&wire).unwrap();
        verify_flow_admission(&st, &cm, &key, &ct, &decoded, BinZkProfile::Everyday80).unwrap();

        println!("flow admission Everyday80, {} bytes, prove {proving:?}, decode and verify {:?}", wire.len(), started.elapsed());
        // Use the same serialized proof as the native path. Its two prime
        // systems cannot be handed to the word-and-wiring-only machine.
        let compiled = |p: &FlowAdmissionProof| {
            verify_flow_admission_compiled(&st, &cm, &key, &ct, p, BinZkProfile::Everyday80)
        };
        compiled(&decoded).unwrap();
        assert_eq!(decoded.to_bytes(), wire);
        let stmt = statement(&st, &cm, &key, &ct, &decoded).unwrap();
        let circuit = stmt.circuit(&st, &key, &ct).unwrap();
        let shapes = circuit.mul_shapes();
        let total = shapes.iter().map(|(_, n)| n).sum::<usize>();
        let (_, _, mul, _, _) = circuit.mosaic_cost_counts();
        assert_eq!((mul, total - mul), (4, 28));
        println!("admission: {mul} word products, {} sums, {} shapes, {} multiplier proofs",
            total - mul, shapes.len(), decoded.proof.mul_proofs.len());
        record::check_fixture(&st, &cm, &key, &ct, &decoded, &circuit);
        assert!(matches!(
            dsig_slab::slab_circuit::machine::record320(&circuit, &stmt.public, &stmt.binding, &decoded.proof),
            Err(dsig_slab::slab_circuit::SlabCircuitError::Unsupported(
                "the hiding machine child requires word rows and public wiring only"))
        ));
        let mut missing = decoded.clone();
        missing.proof.mul_proofs.pop().unwrap();
        assert!(compiled(&missing).is_err());
        assert!(verify_flow_admission_compiled(&st, &cm, &key, &ct, &decoded, BinZkProfile::Standard128).is_err());
        let mut other = key.clone();
        other.matrix_seed[0] ^= 1;
        assert!(verify_flow_admission_compiled(&st, &cm, &other, &ct, &decoded, BinZkProfile::Everyday80).is_err());

        let mut changed = decoded.clone();
        changed.digest[0] ^= 1;
        assert!(compiled(&changed).is_err());
        assert!(verify_flow_admission(&st, &cm, &key, &ct, &changed, BinZkProfile::Everyday80).is_err());

        let mut shifted = ct.clone();
        shifted.w_compressed.insert(0, shifted.u_compressed.pop().unwrap());
        assert_eq!(shifted.to_bytes(), ct.to_bytes());
        assert!(verify_flow_admission(&st, &cm, &key, &shifted, &decoded, BinZkProfile::Everyday80).is_err());

        let mut changed = decoded.clone();
        changed.fee_cm[0] ^= 1;
        assert!(compiled(&changed).is_err());
        assert!(verify_flow_admission(&st, &cm, &key, &ct, &changed, BinZkProfile::Everyday80).is_err());

        // Poisoned ciphertext must fail verification.
        let mut bad_ct_bytes = ct.to_bytes();
        bad_ct_bytes[80] ^= 0x01;
        let bad_ct = FlowOrderCiphertext::from_bytes(&bad_ct_bytes).unwrap();
        assert!(verify_flow_admission(&st, &cm, &key, &bad_ct, &decoded, BinZkProfile::Everyday80).is_err());
        assert!(verify_flow_admission_compiled(&st, &cm, &key, &bad_ct, &decoded, BinZkProfile::Everyday80).is_err());

        // Different escrow commitment must fail verification.
        let mut bad_cm = cm;
        bad_cm[0] ^= 1;
        assert!(verify_flow_admission(&st, &bad_cm, &key, &ct, &decoded, BinZkProfile::Everyday80).is_err());

        // Different ladder must fail verification.
        for ladder in [FlowLadder { base: 0, ..LADDER }, FlowLadder { size: 0, ..LADDER },
            FlowLadder { step: u64::MAX / 126, ..LADDER }] {
            assert!(AdmitStatement { ladder, ..st }.check().is_err());
        }
        let bad_st = AdmitStatement { ladder: FlowLadder { base: LADDER.base + 1, ..LADDER }, ..st };
        assert!(verify_flow_admission(&bad_st, &cm, &key, &ct, &decoded, BinZkProfile::Everyday80).is_err());
        assert!(verify_flow_admission_compiled(&bad_st, &cm, &key, &ct, &decoded, BinZkProfile::Everyday80).is_err());
    }
}
