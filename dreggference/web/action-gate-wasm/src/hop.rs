// SPDX-License-Identifier: AGPL-3.0-or-later
//! The verdict of `SINGLE_HOP_COLUMN_SLASH` on one evidence payload: the operator's signature over its
//! receipt, the openings against the registered matrix, and one output against the rounding contract.

use crate::Lines;
use dreggference_wire::hop_slash::{
    HopError, HopEvidence, HopStatement, RoundingContract, Y_TILE, verify_hop_fault,
};
use dreggference_wire::pq_receipt::{MldsaJobKind, PqAttestation};
use dreggference_wire::receipt::{DeploymentDomain, sha256};

/// What the program and its registry fix: `program(32) || matrix root(32) || K_le4 || N_le4`.
pub const REGISTRY: usize = 72;

pub fn bf16(b: &[u8]) -> f64 {
    f64::from(f32::from_bits(
        u32::from(u16::from_le_bytes([b[0], b[1]])) << 16,
    ))
}

/// The committed output, the exact product and the contract's radius, as doubles for display. The
/// verdict does not use them.
fn numbers(st: &HopStatement, opening: &[u8]) -> Option<[f64; 3]> {
    let word = |i: usize| {
        Some(u32::from_le_bytes(
            opening.get(4 * i..4 * i + 4)?.try_into().ok()?,
        ))
    };
    let (j, scale) = (
        word(1)? as usize,
        f64::from(f32::from_bits(word(2)?)) * f64::from(f32::from_bits(word(3)?)),
    );
    let k = 2 * st.dim_k as usize;
    let tile = 2 * (st.dim_n as usize - j / Y_TILE * Y_TILE).min(Y_TILE);
    let (rest, x) = opening.split_at_checked(opening.len().checked_sub(k)?)?;
    let (rest, w) = rest.split_at_checked(rest.len().checked_sub(k)?)?;
    let y = bf16(
        rest.get(rest.len().checked_sub(tile)? + 2 * (j % Y_TILE)..)?
            .get(..2)?,
    );
    let terms = || {
        x.chunks_exact(2)
            .zip(w.chunks_exact(2))
            .map(|(a, b)| scale * bf16(a) * bf16(b))
    };
    let (sum, size) = (terms().sum::<f64>(), terms().map(f64::abs).sum::<f64>());
    let RoundingContract {
        store_bits,
        depth,
        floor_exp,
        ..
    } = st.contract;
    let store = 0.5f64.powi(store_bits.into());
    let radius =
        sum.abs() * store + 2.0 * (1.0 + store) * f64::from(depth) * 0.5f64.powi(24) * size;
    Some([y, sum, radius + 0.5f64.powi(floor_exp.into())])
}

/// Input: `registry || ML-DSA-44 key and signature || evidence payload`. Accepts a proven fault.
pub fn judge(input: &[u8], out: &mut Lines) -> Result<(), String> {
    let short = || String::from("Malformed");
    let (registry, rest) = input.split_at_checked(REGISTRY).ok_or_else(short)?;
    let (attestation, payload) = rest
        .split_at_checked(PqAttestation::LEN)
        .ok_or_else(short)?;
    let attestation = PqAttestation::read(attestation).ok_or_else(short)?;
    let e = HopEvidence::split(payload, 1).ok_or_else(short)?;
    let word = |i: usize| u32::from_le_bytes(registry[i..i + 4].try_into().unwrap());

    let deployment = DeploymentDomain::new(registry[..32].try_into().unwrap(), e.cluster_genesis);
    let digest = e.receipt.digest_in(sha256, &deployment);
    if attestation.pk_hash(sha256) != e.receipt.mldsa44_pk_hash
        || !attestation.verify_kind_in(MldsaJobKind::LayerReceipt, &deployment, &digest)
    {
        return Err("InvalidSignature".into());
    }
    let name = |e: HopError| format!("{e:?}");
    let st = e
        .statement(
            sha256,
            1,
            registry[32..64].try_into().unwrap(),
            (word(64), word(68)),
        )
        .map_err(name)?;
    let verdict = verify_hop_fault(sha256, &st, e.opening);
    if matches!(verdict, Ok(_) | Err(HopError::WithinRadius))
        && let Some([y, exact, radius]) = numbers(&st, e.opening)
    {
        out.put("committed", y);
        out.put("exact", exact);
        out.put("radius", radius);
    }
    let fault = verdict.map_err(name)?;
    out.put("row", fault.row_t);
    out.put("column", fault.col_j);
    Ok(())
}
