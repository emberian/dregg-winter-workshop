// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-knowledge proof that a Hint-MLWE flow-curve ciphertext encrypts the exact funded limit order
//! committed in its `DRGPOOL5` escrow note (Lean `PanZk.Pool.FlowOrderAdmission`).
//!
//! Public inputs are the market `(venue, money, goods)`, price ladder `(base, step, size, most)`,
//! escrow and fee commitments, blinded `TurboSHAKE256` chain digest `digest` of the packed short words
//! `(r_o, \tilde{e}_1, \tilde{e}_2)`, and four Fiat–Shamir random linear combinations of the CRT
//! MLWE equations modulo `[Q0, Q0, Q1, Q1]` derived deterministically from `(market, ladder, cm,
//! digest, epoch_key, ciphertext)`.
//!
//! Every rank-dependent dimension is derived from [`FLOW_RANK`] and [`FLOW_DEGREE`], and all large
//! polynomial buffers live on the heap so both native nodes and `wasm32` browser provers remain
//! stack-safe across high Module-LWE ranks.

#![forbid(unsafe_code)]

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit};
use zeroize::Zeroizing;

use super::flow_curve::{
    CrtPoly, FLOW_DEGREE, FLOW_DELTA_MOD_Q0, FLOW_DELTA_MOD_Q1, FLOW_EFF_U_ERR_BOUND,
    FLOW_EFF_W_ERR_BOUND, FLOW_ESCROW_APP_TAG_DOMAIN, FLOW_RANK, FLOW_SHORT_BOUND, FlowEpochKey,
    FlowOrderCiphertext, FlowSide, FlowStepSchedule, Q0, Q1, add_mod, crt_intt256, crt_ntt256,
    crt_ntt_pointwise_mul_acc, crt_poly_sub, crt_reconstruct_centered, expand_flow_matrix_ntt,
    i128_to_crt, intt256_q0, intt256_q1, mul_mod, ntt256_q0, ntt256_q1,
};
use super::flow_keeper::{CLEARING_FEE, FlowLadder, GRAINS, KeeperFillCap, TERMS_TAG};
use super::shielded_note::{Hash, flow_admit_binding, flow_ciphertext_digest, words};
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

/// Maximum single-order lot count admissible by `admitCircuit` without 64-bit limb overflow
/// (`2^30` lots; `g_lo < 2^31` => `g_lo * qty < 2^61`).
pub const FLOW_ADMIT_MAX_LOTS: u64 = 1u64 << 30;

const LIMB_BITS: u32 = 31;
const LIMB: u64 = 1u64 << LIMB_BITS;
const LIMB_MASK: u64 = LIMB - 1;
const MASK61: u64 = (1u64 << 61) - 1;
const MODULI: [u64; 4] = [Q0, Q0, Q1, Q1];
const CHAIN_TAG: &[u8; 7] = b"DRGFADM";
const NOTE_TAG: &[u8] = b"DRGPN5\x01";

/// A circuit, and for each of its words the word of Lean `admitCircuit` it is.
struct Key {
    circuit: LoadedSlabCircuit,
    kept: Vec<usize>,
}

/// Expand the two static files from Lean `PrivateDefiEmit.packAdmission`.
/// This format is only used for embedded data. The verifier reads ordinary SLBC.
fn unpack_admission(src: &[u8]) -> Option<Vec<u8>> {
    fn word(src: &mut &[u8]) -> Option<usize> {
        let (a, rest) = src.split_first_chunk::<4>()?;
        *src = rest;
        Some(u32::from_le_bytes(*a) as usize)
    }
    let mut src = src.strip_prefix(b"FAP1")?;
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

// The pre-FAP1 circuit used a different wire order. Rebuild the pair together
// instead of interpreting an old SLBC with the current witness layout.
fn load_admission(circuit: &[u8], kept: &[u8]) -> Result<Key, &'static str> {
    let c = unpack_admission(circuit).ok_or("expected a packed FAP1 circuit")?;
    let kept = unpack_admission(kept).ok_or("expected packed FAP1 word indices")?;
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&c).map_err(|_| "invalid SLBC")?;
    let (indices, tail) = kept.as_chunks::<4>();
    if !tail.is_empty() || indices.len() != circuit.num_words() {
        return Err("expected one index per circuit word");
    }
    Ok(Key { circuit, kept: indices.iter().map(|k| u32::from_le_bytes(*k) as usize).collect() })
}

fn admit_key() -> Result<&'static Key, String> {
    static K: OnceLock<Result<Key, &'static str>> = OnceLock::new();
    K.get_or_init(|| load_admission(
        include_bytes!("../../artifacts/private_defi/flow_order_admit.slbc"),
        include_bytes!("../../artifacts/private_defi/flow_order_admit.kept"),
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

/// One Fiat–Shamir random linear combination of the CRT Hint-MLWE equations (Lean `Equation`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionEquation {
    pub lo: Vec<u64>,
    pub hi: Vec<u64>,
    pub lot_lo: [u64; FLOW_DEGREE],
    pub lot_hi: [u64; FLOW_DEGREE],
    pub side_lo: u64,
    pub side_hi: u64,
}

impl AdmissionEquation {
    fn extend_public(&self, out: &mut Vec<u64>) {
        out.extend_from_slice(&self.lo);
        out.extend_from_slice(&self.hi);
        out.extend_from_slice(&self.lot_lo);
        out.extend_from_slice(&self.lot_hi);
        out.push(self.side_lo);
        out.push(self.side_hi);
    }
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

/// Deterministically derive the 4 Fiat–Shamir CRT linear equations modulo `[Q0, Q0, Q1, Q1]`
/// tying the short encryption words `(r_o, \tilde{e}_1, \tilde{e}_2)` and order `(place, qty)`
/// to the decompressed Hint-MLWE ciphertext `ct` under `epoch_key`.
pub fn derive_flow_admission_equations(
    st: &AdmitStatement,
    cm: &Hash,
    digest: &Hash,
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
) -> Result<[(u64, AdmissionEquation); 4], String> {
    let u_decomp = ct.decompress_u().map_err(|e| format!("decompress u: {e:?}"))?;
    let w_decomp = ct.decompress_w().map_err(|e| format!("decompress w: {e:?}"))?;
    let a_hat = expand_flow_matrix_ntt(&epoch_key.matrix_seed);
    let key_dg = epoch_key_digest(epoch_key);
    let ct_bytes = ct.to_bytes();

    let mut eqs = Vec::with_capacity(4);
    for (eq_idx, &q) in MODULI.iter().enumerate() {
        let limb_idx = if eq_idx < 2 { 0 } else { 1 };
        let delta_mod_q = if limb_idx == 0 { FLOW_DELTA_MOD_Q0 } else { FLOW_DELTA_MOD_Q1 };

        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(b"ssq/flow-admit-eq/v1");
        ts.absorb(&st.venue);
        ts.absorb(&st.money);
        ts.absorb(&st.goods);
        ts.absorb(&st.ladder.base.to_le_bytes());
        ts.absorb(&st.ladder.step.to_le_bytes());
        ts.absorb(&st.ladder.size.to_le_bytes());
        ts.absorb(&st.most.to_le_bytes());
        ts.absorb(cm);
        ts.absorb(digest);
        ts.absorb(&key_dg);
        ts.absorb(&ct_bytes);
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
            let mut acc_hat = [0u64; FLOW_DEGREE];
            for i in 0..FLOW_RANK {
                let p_hat = &a_hat[i][j];
                let au_hat = &alpha_u_hat[i];
                for t in 0..FLOW_DEGREE {
                    let rev = p_hat[FLOW_DEGREE - 1 - t][limb_idx];
                    acc_hat[t] = add_mod(acc_hat[t], mul_mod(au_hat[t], rev, q), q);
                }
            }
            let b_hat = &epoch_key.b_agg[j];
            for t in 0..FLOW_DEGREE {
                let rev = b_hat[FLOW_DEGREE - 1 - t][limb_idx];
                acc_hat[t] = add_mod(acc_hat[t], mul_mod(alpha_w_hat[t], rev, q), q);
            }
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

        let mut lo = Vec::with_capacity(SHORT_WORDS);
        let mut hi = Vec::with_capacity(SHORT_WORDS);
        for row in &coeff_r {
            for &v in row {
                lo.push(v & LIMB_MASK);
                hi.push(v >> LIMB_BITS);
            }
        }
        for row in &alpha_u {
            for &v in row {
                lo.push(v & LIMB_MASK);
                hi.push(v >> LIMB_BITS);
            }
        }
        for &v in &alpha_w {
            lo.push(v & LIMB_MASK);
            hi.push(v >> LIMB_BITS);
        }

        let mut lot_lo = [0u64; FLOW_DEGREE];
        let mut lot_hi = [0u64; FLOW_DEGREE];
        for c in 0..FLOW_DEGREE {
            let v = mul_mod(alpha_w[c], delta_mod_q, q);
            lot_lo[c] = v & LIMB_MASK;
            lot_hi[c] = v >> LIMB_BITS;
        }

        eqs.push((q, AdmissionEquation { lo, hi, lot_lo, lot_hi, side_lo: rhs & LIMB_MASK, side_hi: rhs >> LIMB_BITS }));
    }
    Ok(eqs.try_into().expect("4 equations"))
}

/// Assemble Lean `FlowOrderAdmission.publics`:
/// `venue(4) ++ money(4) ++ goods(4) ++ [base, step, size, most] ++ cm(4) ++ fee_cm(4) ++ digest(4) ++ eqWords(eqs)`.
pub fn public_words(st: &AdmitStatement, cm: &Hash, fee_cm: &Hash, digest: &Hash, eqs: &[(u64, AdmissionEquation); 4]) -> Vec<u64> {
    let mut out = Vec::with_capacity(28 + 4 * (2 * SHORT_WORDS + 2 * FLOW_DEGREE + 2));
    for h in [&st.venue, &st.money, &st.goods] {
        out.extend_from_slice(&words(h));
    }
    out.extend_from_slice(&[st.ladder.base, st.ladder.step, st.ladder.size, st.most]);
    out.extend_from_slice(&words(cm));
    out.extend_from_slice(&words(fee_cm));
    out.extend_from_slice(&words(digest));
    for (_, eq) in eqs {
        eq.extend_public(&mut out);
    }
    out
}

/// Post-order binary-tree mux matching Lean `FlowOrderAdmission.pickM`.
fn pick_tape(t: &mut Tape, bits: &[bool], table: &[u64]) -> u64 {
    match bits.split_first() {
        None => table.first().copied().unwrap_or(0),
        Some((&b, rest)) => {
            let half = 1usize << rest.len();
            let lo = pick_tape(t, rest, &table[..half.min(table.len())]);
            let hi = pick_tape(t, rest, if table.len() > half { &table[half..] } else { &[] });
            t.select(b, [hi], [lo])[0]
        }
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

/// Lean `productsM` followed by the levels of `treeSumM`. The last unpaired
/// word of an odd level passes through without allocating another wire.
fn dot_tape(t: &mut Tape, xs: &[u64], coeffs: &[u64]) -> Result<u64, String> {
    let mut level = Zeroizing::new(Vec::with_capacity(xs.len()));
    for (&x, &c) in xs.iter().zip(coeffs) {
        level.push(t.word(x.checked_mul(c).ok_or("dot product overflow")?));
    }
    let mut n = level.len();
    while n > 1 {
        for i in 0..n / 2 {
            level[i] = t.add(level[2 * i], level[2 * i + 1]).ok_or("dot sum overflow")?;
        }
        if n % 2 == 1 {
            level[n / 2] = level[n - 1];
        }
        n = n.div_ceil(2);
    }
    Ok(level.first().copied().unwrap_or(0))
}

/// Synthesize the full Lean `FlowOrderAdmission.admitM` witness trace.
fn build_witness(
    st: &AdmitStatement,
    cap: &KeeperFillCap,
    blocks: &[[u64; 12]],
    eqs: &[(u64, AdmissionEquation); 4],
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

    // `cutsM (bs.flatMap words) x.zero cuts`
    let xs = unpack_cuts(blocks.as_flattened());
    for &x in &xs {
        t.word(x);
    }

    // `equationsM x.zero xs (x.sell :: x.ticks) x.qty eqs`
    let mut place_bits = [false; 8];
    place_bits[0] = sell;
    place_bits[1..].copy_from_slice(&tick_bits);

    for (q, eq) in eqs {
        let s_lo = dot_tape(&mut t, &xs, &eq.lo)?;
        let s_hi = dot_tape(&mut t, &xs, &eq.hi)?;
        let g_lo = pick_tape(&mut t, &place_bits, &eq.lot_lo);
        let g_hi = pick_tape(&mut t, &place_bits, &eq.lot_hi);
        let m_lo = t.word(g_lo.checked_mul(qty).ok_or("lot lo mul overflow")?);
        let m_hi = t.word(g_hi.checked_mul(qty).ok_or("lot hi mul overflow")?);
        let l_lo = t.add(s_lo, m_lo).ok_or("lhs lo overflow")?;
        let l_hi = t.add(s_hi, m_hi).ok_or("lhs hi overflow")?;

        let lhs_total = u128::from(l_lo) + (u128::from(l_hi) << LIMB_BITS);
        let rhs_total = u128::from(eq.side_lo) + (u128::from(eq.side_hi) << LIMB_BITS);
        if lhs_total < rhs_total || (lhs_total - rhs_total) % u128::from(*q) != 0 {
            return Err("ciphertext does not satisfy derived MLWE admission equation".into());
        }
        let times = u64::try_from((lhs_total - rhs_total) / u128::from(*q)).map_err(|_| "quotient exceeds u64")?;
        t.word(times);
        let q_lo = t.word(*q & LIMB_MASK);
        let q_hi = t.word(*q >> LIMB_BITS);
        let n_lo = t.word(q_lo.checked_mul(times).ok_or("q_lo * times overflow")?);
        let n_hi = t.word(q_hi.checked_mul(times).ok_or("q_hi * times overflow")?);
        let r_lo = t.add(eq.side_lo, n_lo).ok_or("rhs lo overflow")?;
        let r_hi = t.add(eq.side_hi, n_hi).ok_or("rhs hi overflow")?;

        let diff = i128::from(l_lo) - i128::from(r_lo);
        if diff.unsigned_abs() & u128::from(LIMB_MASK) != 0 {
            return Err("limb carry alignment mismatch".into());
        }
        let (x, y) = if diff >= 0 {
            (0u64, u64::try_from(diff >> LIMB_BITS).map_err(|_| "carry y overflow")?)
        } else {
            (u64::try_from((-diff) >> LIMB_BITS).map_err(|_| "carry x overflow")?, 0u64)
        };
        t.words([x, y, LIMB]);
        let kx = t.word(LIMB.checked_mul(x).ok_or("limb * x overflow")?);
        let ky = t.word(LIMB.checked_mul(y).ok_or("limb * y overflow")?);
        let a = t.add(l_lo, kx).ok_or("a = l_lo + k*x overflow")?;
        let b = t.add(r_lo, ky).ok_or("b = r_lo + k*y overflow")?;
        if a != b {
            return Err("low limb equation mismatch".into());
        }
        let c = t.add(l_hi, y).ok_or("c = l_hi + y overflow")?;
        let d = t.add(r_hi, x).ok_or("d = r_hi + x overflow")?;
        if c != d {
            return Err("high limb equation mismatch".into());
        }
    }

    Ok(Zeroizing::new(t.0))
}

/// Prove that `ct` encrypts the exact funded limit order opening `cap` under `epoch_key`
/// (`PanZk.Pool.FlowOrderAdmission.admitKey`).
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
    if st.money == st.goods || st.most == 0 || st.most > FLOW_ADMIT_MAX_LOTS {
        return Err("invalid admission statement parameters".into());
    }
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
    let eqs = derive_flow_admission_equations(st, &cm, &digest, epoch_key, ct)?;
    let fee_cm = cap.fee_note(&cap.escrow(&st.money, &st.goods)).ok_or("flow fee overflow")?.commitment();
    let public = public_words(st, &cm, &fee_cm, &digest, &eqs);
    let full = build_witness(st, cap, &blocks, &eqs, &public)?;
    let key = admit_key()?;
    let mut w = Zeroizing::new(Vec::with_capacity(key.kept.len()));
    for &k in &key.kept {
        w.push(*full.get(k).ok_or("flow admission key index outside the witness")?);
    }
    drop(full);
    let binding = flow_admit_binding(&st.venue, &cm, &digest, &ct_dg);
    let mut prove_rng = XofRng::bound(seed, b"solana-squared/flow-admit-prove/v1", &[&binding], &[&w]);
    let proof = prove_slab_circuit(&key.circuit, &public, &w, &binding, profile, Destination::Offchain, &mut prove_rng)
        .map_err(|e| format!("flow admission proof: {e:?}"))?;
    Ok(FlowAdmissionProof { digest, fee_cm, proof })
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
    if st.money == st.goods || st.most == 0 || st.most > FLOW_ADMIT_MAX_LOTS {
        return Err("invalid admission statement parameters".into());
    }
    if ct.venue_id != st.venue || ct.escrow_note_cm != *cm || *cm == [0; 32] {
        return Err("flow admission ciphertext header mismatch".into());
    }
    let eqs = derive_flow_admission_equations(st, cm, &admit.digest, epoch_key, ct)?;
    let public = public_words(st, cm, &admit.fee_cm, &admit.digest, &eqs);
    let ct_dg = flow_ciphertext_digest(&ct.to_bytes());
    let binding = flow_admit_binding(&st.venue, cm, &admit.digest, &ct_dg);
    checked::slab(&admit_key()?.circuit, &public, &binding, profile, &admit.proof)
        .map_err(|e| format!("flow order admission: {e}"))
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
    fn admission_rejects_stale_and_incomplete_embedded_keys() {
        let pack = |raw: &[u8]| {
            let n = (raw.len() as u32).to_le_bytes();
            [&b"FAP1"[..], &n, &n, &[0; 4], raw].concat()
        };
        // One circuit word. Its index must have exactly four bytes.
        let mut raw = [0u8; 32];
        raw[..4].copy_from_slice(b"SLBC");
        raw[4] = 1;
        raw[8] = 1;
        let literal = pack(&raw);
        assert_eq!(load_admission(&literal, &pack(&[0; 4])).unwrap().kept, [0]);
        for n in [3, 5, 8] {
            assert_eq!(load_admission(&literal, &pack(&[0; 8][..n])).err(), Some("expected one index per circuit word"));
        }
        assert_eq!(load_admission(b"SLBC", &[]).err(), Some("expected a packed FAP1 circuit"));
        assert_eq!(load_admission(&literal, &[0; 4]).err(), Some("expected packed FAP1 word indices"));
        for n in 0..literal.len() {
            assert!(unpack_admission(&literal[..n]).is_none());
        }
        // No previous pair of words, and a distance shorter than a word.
        assert!(unpack_admission(b"FAP1\x02\0\0\0\x02\0\0\0\x02\0\0\0").is_none());
        assert!(unpack_admission(b"FAP1\x04\0\0\0\x02\0\0\0\0\0\0\0ab\x02\0\0\0\x01\0\0\0").is_none());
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
            let eqs = derive_flow_admission_equations(&st, &cm, &digest, &key, &ct).unwrap();
            let note = cap.fee_note(&cap.escrow(&st.money, &st.goods)).unwrap();
            assert_eq!(note.amount, if side == FlowSide::Buy { 15_000 } else { 0 });
            let fee_cm = note.commitment();
            let public = public_words(&st, &cm, &fee_cm, &digest, &eqs);
            let full = build_witness(&st, &cap, &blocks, &eqs, &public).unwrap();
            let adm_key = admit_key().unwrap();
            let w: Vec<u64> = adm_key.kept.iter().map(|&k| full[k]).collect();
            assert!(adm_key.circuit.lean_check(&public, &w), "side={side:?}");

            // Poisoning a ciphertext byte breaks the derived equations.
            let mut poisoned_bytes = ct.to_bytes();
            let last = poisoned_bytes.len() - 1;
            poisoned_bytes[last] ^= 1;
            let poisoned_ct = FlowOrderCiphertext::from_bytes(&poisoned_bytes).unwrap();
            let bad_eqs = derive_flow_admission_equations(&st, &cm, &digest, &key, &poisoned_ct).unwrap();
            let bad_pub = public_words(&st, &cm, &fee_cm, &digest, &bad_eqs);
            assert!(build_witness(&st, &cap, &blocks, &bad_eqs, &bad_pub).is_err());
        }
    }

    #[test]
    fn flow_admission_proof_verifies_and_rejects_tampering() {
        let (st, key, cap, ct, r_o) = fixture(FlowSide::Buy, 4, 65, 7);
        let cm = cap.escrow(&st.money, &st.goods).commitment();
        let admit = prove_flow_admission(&st, &cap, &key, &ct, &r_o, BinZkProfile::Everyday80, [0x77; 32]).unwrap();
        let wire = admit.to_bytes();
        let decoded = FlowAdmissionProof::from_bytes(&wire).unwrap();
        verify_flow_admission(&st, &cm, &key, &ct, &decoded, BinZkProfile::Everyday80).unwrap();

        let mut changed = decoded.clone();
        changed.fee_cm[0] ^= 1;
        assert!(verify_flow_admission(&st, &cm, &key, &ct, &changed, BinZkProfile::Everyday80).is_err());

        // Poisoned ciphertext must fail verification.
        let mut bad_ct_bytes = ct.to_bytes();
        bad_ct_bytes[80] ^= 0x01;
        let bad_ct = FlowOrderCiphertext::from_bytes(&bad_ct_bytes).unwrap();
        assert!(verify_flow_admission(&st, &cm, &key, &bad_ct, &decoded, BinZkProfile::Everyday80).is_err());

        // Different escrow commitment must fail verification.
        let mut bad_cm = cm;
        bad_cm[0] ^= 1;
        assert!(verify_flow_admission(&st, &bad_cm, &key, &ct, &decoded, BinZkProfile::Everyday80).is_err());

        // Different ladder must fail verification.
        let bad_st = AdmitStatement { ladder: FlowLadder { base: LADDER.base + 1, ..LADDER }, ..st };
        assert!(verify_flow_admission(&bad_st, &cm, &key, &ct, &decoded, BinZkProfile::Everyday80).is_err());
    }
}
