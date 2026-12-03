// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Re-exports the single authoritative `#![no_std]` + `alloc` custodian-attested
//! [`ErasureReceipt`] (`1,072 B` `v4` `(program, job_id)`-bound) from `hfhss-wire`.

use alloc::boxed::Box;

pub use hfhss_wire::erasure::{
    erasure_core_commit, erasure_transcript_tag, settled_commits_root, ErasureReceipt,
    ErasureReject, ErasureScope, DS_COMMIT, ERASURE_ATTEST_DOMAIN, ERASURE_RECEIPT_ATTESTED_BYTES,
    ERASURE_RECEIPT_BYTES, ERASURE_RECEIPT_CORE_BYTES,
};

/// Canonical 32-byte `v4` attestation digest scoped to `(program, job_id)`.
pub fn erasure_attestation_digest(
    program: &[u8; 32],
    job_id: u64,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]; 3],
    commits: &[[u8; 32]; 3],
    core_bytes: &[u8],
) -> [u8; 32] {
    let scope = ErasureScope {
        program: *program,
        job_id,
    };
    hfhss_wire::erasure::erasure_attestation_digest(
        &scope,
        realm,
        target,
        prev_commits,
        commits,
        core_bytes,
    )
}

/// Decode a `688 B` algebraic core, attach `prev_commits`, and verify only the algebraic core.
pub fn verify_algebraic_core_with_prev(
    b: &[u8],
    prev_commits: [[u8; 32]; 3],
) -> Result<Box<ErasureReceipt>, ErasureReject> {
    let mut r = ErasureReceipt::from_core_bytes_box(b)?;
    r.prev_commits = prev_commits;
    r.verify_algebraic_core_only()?;
    Ok(r)
}

/// Attach `prev_commits` and sign [`ErasureReceipt::attestation_digest`] with all 3 custodian keys.
#[cfg(feature = "std")]
pub fn attest_erasure_receipt(
    mut receipt: ErasureReceipt,
    program: &[u8; 32],
    job_id: u64,
    prev_commits: [[u8; 32]; 3],
    signing_keys: &[&ed25519_dalek::SigningKey; 3],
) -> ErasureReceipt {
    use ed25519_dalek::Signer;
    let scope = ErasureScope {
        program: *program,
        job_id,
    };
    receipt.prev_commits = prev_commits;
    for i in 0..3 {
        receipt.custodian_pks[i] = signing_keys[i].verifying_key().to_bytes();
    }
    let msg = receipt.attestation_digest(&scope);
    for i in 0..3 {
        receipt.signatures[i] = signing_keys[i].sign(&msg).to_bytes();
    }
    receipt
}
