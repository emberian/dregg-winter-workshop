//! Portable, observation-only settlement notices. The package contains its
//! signer and form. Establish their provenance by authenticating the SHA-256
//! of the entire file independently before calling [`verify`]. A notice
//! proves transcript consistency, not payment, HTTP delivery or a Bushel
//! resume. It conveys no right to debit a capability.
//!
//! DRGFIAC1 || form (50 B) || charge (32 B) || recipient (32 B) || paid
//! (u64 little endian) || the unmodified canonical three-hop DSIG receipt.

use crate::{
    ActionKind, PublicAction, Receipt, ReceiptError, TrustedPins, VerifiedCallTree,
    calltree::hex,
    descriptors::pin_from_hex,
    policy::{encode_manifest, manifest_digest},
    receipt::MAX_RECEIPT_BYTES,
};
use dsig_field::keccak::digest50_framed;

const MAGIC: &[u8; 8] = b"DRGFIAC1";
pub const HEADER_BYTES: usize = 8 + 50 + 32 + 32 + 8;
pub const MAX_NOTICE_BYTES: usize = HEADER_BYTES + MAX_RECEIPT_BYTES;

/// Short routing ID derived once the owner has fixed the complete form.
pub fn call_tree_id(context: &[u8; 50]) -> [u8; 16] {
    digest50_framed(b"bushel.agent.tool.calltree.id.v1", &[context])[..16]
        .try_into()
        .unwrap()
}

/// Append to the public policy request after its last ordinary header
/// value. XMSS covers the entire request, including this canonical suffix.
pub fn call_tree_policy_suffix(context: &[u8; 50]) -> Vec<u8> {
    [
        b"\r\nX-Call-Id: ".as_slice(),
        &hex(&call_tree_id(context)),
        b"\r\nX-Bushel-Form: ",
        &hex(context),
        b"\r\n\r\n",
    ]
    .concat()
}

/// Match both the short ID and the full signed form commitment. The
/// latter is essential even when the short ID matches.
pub fn check_context(context: &[u8; 50], verified: &VerifiedCallTree) -> bool {
    verified.call_id == call_tree_id(context)
        && verified
            .policy_request
            .ends_with(&call_tree_policy_suffix(context))
}

fn id(text: &[u8]) -> Result<[u8; 32], ReceiptError> {
    let s = std::str::from_utf8(text).map_err(|_| ReceiptError::Malformed)?;
    pin_from_hex(s)
        .filter(|v| hex(v) == text)
        .ok_or(ReceiptError::Malformed)
}

/// Package an existing verified settlement observation without regenerating
/// its proof. This encoder checks the header and length only. Use [`verify`]
/// to authenticate the receipt and its exact binding to these fields.
pub fn encode(
    form: &[u8; 50],
    action: &PublicAction,
    receipt: &[u8],
) -> Result<Vec<u8>, ReceiptError> {
    if !(1..=MAX_RECEIPT_BYTES).contains(&receipt.len()) {
        return Err(ReceiptError::Malformed);
    }
    if action.kind != ActionKind::Webhook || action.amount == 0 || !crate::public::cap_ok(action.amount) {
        return Err(ReceiptError::ActionMismatch);
    }
    let mut bytes = Vec::with_capacity(HEADER_BYTES + receipt.len());
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(form);
    bytes.extend_from_slice(&id(&action.charge)?);
    bytes.extend_from_slice(&id(&action.recipient)?);
    bytes.extend_from_slice(&action.amount.to_le_bytes());
    bytes.extend_from_slice(receipt);
    Ok(bytes)
}

/// Verify an independently authenticated package. Its transcript signer
/// comes from the file itself. A digest supplied alongside an untrusted
/// file cannot establish that this key belongs to the expected issuer.
pub fn verify(bytes: &[u8]) -> Result<VerifiedCallTree, ReceiptError> {
    if !(HEADER_BYTES + 1..=MAX_NOTICE_BYTES).contains(&bytes.len()) || !bytes.starts_with(MAGIC) {
        return Err(ReceiptError::Malformed);
    }
    let (head, receipt) = bytes.split_at(HEADER_BYTES);
    let form = head[8..58].try_into().unwrap();
    let amount = u64::from_le_bytes(head[122..130].try_into().unwrap());
    if amount == 0 || !crate::public::cap_ok(amount) {
        return Err(ReceiptError::ActionMismatch);
    }
    let action = PublicAction {
        kind: ActionKind::Webhook,
        amount,
        charge: hex(&head[58..90]),
        recipient: hex(&head[90..122]),
    };
    let policy = encode_manifest(amount, &[ActionKind::Webhook]);
    let pins = TrustedPins::lean_emitted(manifest_digest(&policy));
    let r = Receipt::from_bytes(receipt).ok_or(ReceiptError::Malformed)?;
    let verified = crate::calltree::verify_decoded(&pins, &r.signer_pk, &action, &r)?;
    // The general contract permits clipping to the policy limit. Here
    // the order amount and the entire claimed payment must coincide.
    if verified.charge_amount != amount || !check_context(form, &verified) {
        return Err(ReceiptError::ActionMismatch);
    }
    Ok(verified)
}
