// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Proof-carrying client receipt acceptance and payment capability.
//!
//! [`VerifiedReceipt`] has no public fields and no public struct constructor. The only way to obtain
//! one is [`VerifiedReceipt::verify`], which binds the expected worker, model, matrix, row count,
//! nonzero operator ML-DSA-44 pin, client QAUTH, response `y_root`, and live slot clock. A tick
//! payment consumes [`VerifiedPayment`], which additionally consumes a [`SketchVerifiedOutput`]:
//! the token [`sketch_verify_direct`] / [`sketch_verify_packed`] return only after the client's own
//! sketch accepted the response and the output was decrypted. Payment requires the token's
//! response roots to equal the ones the receipt was verified against, so the receipt and the
//! sketch check are over one and the same worker response. Neither type is `Clone`: one verified
//! response pays at most once.

use dark_pouw::stream_reinspire::{
    BsgsPublicMask, BsgsSubringLayerParams, BsgsSubringPending, BsgsSubringResponse,
    BsgsSubringSession, BsgsSubringSketch, DirectStreamSketch, PackedDirectStreamSketch,
    PackedStreamLayerParams, PackedStreamPending, PackedStreamResponse, StreamLayerParams,
    StreamMaskPublic, StreamPending, StreamReject, StreamResponse, StreamSession,
};
use dreggference_wire::receipt::sha256;
use thiserror::Error;

pub use crate::channel::RECEIPT_MAX_SLOT_SKEW as MAX_ALLOWED_SLOT_SKEW;
use crate::slot_clock::SlotClock;
use crate::stream_dispute::{SignedStreamQueryAuth, SignedStreamReceipt};
use crate::worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt};

/// Slot-window probe used only to distinguish a stale local clock from every other receipt fault.
const SLOT_WINDOW_PROBE_SKEW: u64 = u64::MAX / 4;

#[derive(Clone, Debug, Error, PartialEq, Eq)]
#[error("receipt verification failed: {reason}")]
pub struct VerifiedReceiptError {
    pub reason: String,
    /// Every binding held and only `issued_slot` lay outside the window, even after a slot
    /// refresh: a clock disagreement, not a protocol fault.
    pub slot_skew_only: bool,
}

fn err(reason: impl Into<String>) -> VerifiedReceiptError {
    VerifiedReceiptError { reason: reason.into(), slot_skew_only: false }
}

/// Client-owned expectations. The ML-DSA pin is mandatory and checked for zero by the constructor.
#[derive(Clone, Copy, Debug)]
pub struct ReceiptExpectation<K> {
    pub expected_worker_pk: K,
    pub expected_model_id: u64,
    pub expected_matrix_idx: u32,
    pub expected_m_rows: u32,
    pub non_zero_mldsa44_pin: [u8; 32],
    pub max_slot_skew: u64,
}

#[doc(hidden)]
#[derive(Clone, Debug)]
pub enum VerifiedReceiptKind {
    Ed25519(SignedStreamReceipt),
    Ed448(WorkerStreamReceipt),
}

/// Non-forgeable witness that every client receipt check succeeded for one response.
#[derive(Debug)]
pub struct VerifiedReceipt {
    kind: VerifiedReceiptKind,
    digest: [u8; 32],
    observed_slot: u64,
    /// The first check failed on freshness alone and passed after a slot-clock refresh.
    slot_refreshed: bool,
    b_star_root: [u8; 32],
    response_fingerprint: [u8; 32],
}

/// Worker responses a receipt can be verified against. Sealed: the fingerprint below must be the
/// one [`SketchVerifiedOutput`] records for the same bytes.
pub trait VerifiableResponse: sealed::SealedResponse {
    fn y_root(&self) -> [u8; 32];
    fn b_star(&self) -> &[u64];
    /// Canonical `Dispute58` root over `b*`, the value the worker's receipt signs.
    fn b_star_root(&self) -> Option<[u8; 32]>;
}

impl VerifiableResponse for StreamResponse {
    fn y_root(&self) -> [u8; 32] {
        self.y_root
    }
    fn b_star(&self) -> &[u64] {
        &self.b_star
    }
    fn b_star_root(&self) -> Option<[u8; 32]> {
        self.dispute58_b_star_root()
    }
}

impl VerifiableResponse for PackedStreamResponse {
    fn y_root(&self) -> [u8; 32] {
        self.y_root
    }
    fn b_star(&self) -> &[u64] {
        &self.b_star
    }
    fn b_star_root(&self) -> Option<[u8; 32]> {
        self.dispute58_b_star_root()
    }
}

/// Collision-resistant identity of one response (`y_root` and every `b*` word), cheap next to the
/// `Dispute58` Merkle root, so a sketch pass need not rebuild that tree to be bound to a receipt.
fn response_fingerprint<R: VerifiableResponse + ?Sized>(resp: &R) -> [u8; 32] {
    let b = resp.b_star();
    let mut h = blake3::Hasher::new_derive_key("dreggference/verified-payment/response/v1");
    h.update(&resp.y_root());
    h.update(&(b.len() as u64).to_le_bytes());
    for &v in b {
        h.update(&v.to_le_bytes());
    }
    h.finalize().into()
}

/// Proof that the client's own sketch accepted one worker response and its output decrypted.
///
/// Constructed only by [`sketch_verify_direct`] and [`sketch_verify_packed`], which run the
/// `dark-pouw` verify-then-decrypt themselves; it records the roots of the response they checked
/// and a digest of the decrypted values.
#[derive(Debug)]
pub struct SketchVerifiedOutput {
    response_fingerprint: [u8; 32],
    output_digest: [u8; 32],
}

impl SketchVerifiedOutput {
    pub fn output_digest(&self) -> [u8; 32] {
        self.output_digest
    }

    fn new(response_fingerprint: [u8; 32], decrypted: &[i64]) -> Self {
        let mut h = blake3::Hasher::new_derive_key("dreggference/verified-payment/output/v1");
        h.update(&(decrypted.len() as u64).to_le_bytes());
        for &v in decrypted {
            h.update(&v.to_le_bytes());
        }
        Self { response_fingerprint, output_digest: h.finalize().into() }
    }
}

/// Verify one direct (`DirectStreamSketch`) response and decrypt it, returning the values and the
/// [`SketchVerifiedOutput`] a payment consumes.
pub fn sketch_verify_direct(
    session: &StreamSession,
    pending: StreamPending,
    lp: &StreamLayerParams,
    resp: &StreamResponse,
    mask: &StreamMaskPublic,
    sketch: &DirectStreamSketch,
) -> Result<(Vec<i64>, SketchVerifiedOutput), StreamReject> {
    let values = session.verify_and_decrypt(pending, lp, resp, mask, sketch)?;
    if values.is_empty() {
        return Err(StreamReject::Shape);
    }
    let token = SketchVerifiedOutput::new(response_fingerprint(resp), &values);
    Ok((values, token))
}

/// Packed (`PackedDirectStreamSketch`) counterpart of [`sketch_verify_direct`].
pub fn sketch_verify_packed(
    session: &StreamSession,
    pending: PackedStreamPending,
    plp: &PackedStreamLayerParams,
    resp: &PackedStreamResponse,
    mask: &StreamMaskPublic,
    sketch: &PackedDirectStreamSketch,
) -> Result<(Vec<i64>, SketchVerifiedOutput), StreamReject> {
    let values = session.verify_and_decrypt_packed(pending, plp, resp, mask, sketch)?;
    if values.is_empty() {
        return Err(StreamReject::Shape);
    }
    let token = SketchVerifiedOutput::new(response_fingerprint(resp), &values);
    Ok((values, token))
}

/// Wrapper binding a [`BsgsSubringResponse`] with its committed `y_root` for [`VerifiableResponse`].
#[derive(Clone, Copy, Debug)]
pub struct BsgsVerifiableResponse<'a> {
    pub response: &'a BsgsSubringResponse,
    pub y_root: [u8; 32],
}

impl VerifiableResponse for BsgsVerifiableResponse<'_> {
    fn y_root(&self) -> [u8; 32] {
        self.y_root
    }
    fn b_star(&self) -> &[u64] {
        &self.response.b_star
    }
    fn b_star_root(&self) -> Option<[u8; 32]> {
        self.response.dispute58_b_star_root()
    }
}

/// Shift-equivariant constant-time 3-probe BSGS (`BsgsSubringSketch`) counterpart of
/// [`sketch_verify_direct`]: verifies every active slice row individually using bitwise-OR
/// accumulation strictly BEFORE touching destination secret `v` (`sk_reads == 0` on tamper), and
/// returns the [`SketchVerifiedOutput`] token required before releasing any PayWord tick!
pub fn sketch_verify_bsgs(
    session: &BsgsSubringSession,
    pending: BsgsSubringPending,
    lp: &BsgsSubringLayerParams,
    resp: &BsgsSubringResponse,
    y_root: [u8; 32],
    mask: &BsgsPublicMask,
    sketch: &BsgsSubringSketch,
) -> Result<(Vec<i64>, SketchVerifiedOutput), StreamReject> {
    let values = session.verify_and_decrypt_slice(pending, lp, resp, mask, sketch)?;
    if values.is_empty() {
        return Err(StreamReject::Shape);
    }
    let env = BsgsVerifiableResponse { response: resp, y_root };
    let token = SketchVerifiedOutput::new(response_fingerprint(&env), &values);
    Ok((values, token))
}

/// A verified receipt consumed together with the sketch-verified output of the same response.
#[derive(Debug)]
pub struct VerifiedPayment {
    receipt: VerifiedReceipt,
    output_digest: [u8; 32],
}

impl VerifiedPayment {
    pub fn receipt_digest(&self) -> [u8; 32] {
        self.receipt.digest
    }

    pub fn output_digest(&self) -> [u8; 32] {
        self.output_digest
    }

    pub fn observed_slot(&self) -> u64 {
        self.receipt.observed_slot
    }
}

mod sealed {
    pub trait SealedResponse {}
    impl SealedResponse for dark_pouw::stream_reinspire::StreamResponse {}
    impl SealedResponse for dark_pouw::stream_reinspire::PackedStreamResponse {}
    impl SealedResponse for super::BsgsVerifiableResponse<'_> {}
    pub trait Sealed {}
    impl Sealed for crate::stream_dispute::SignedStreamReceipt {}
    impl Sealed for crate::worker_ed448::WorkerStreamReceipt {}
}

/// Receipt forms admitted by the single constructor. Sealed so downstream code cannot implement a
/// third form that manufactures a [`VerifiedReceipt`] without proving all of the same bindings.
pub trait ReceiptProof: sealed::Sealed + Clone {
    type WorkerKey: Copy + Eq + std::fmt::Debug;
    type QueryAuth;
    /// Whether the receipt's `y_root` is the response's own `y_root` (Ed448 DPW receipts). An L1
    /// receipt's `y_root` is the `Dispute58` Y-cell tree root, which only the worker (and a court
    /// recomputing `Y`) can derive; it is bound by the signature and checked in dispute.
    const Y_ROOT_IS_RESPONSE_ROOT: bool;

    fn worker_key(&self) -> Self::WorkerKey;
    fn model_id(&self) -> u64;
    fn matrix_idx(&self) -> u32;
    fn m_rows(&self) -> u32;
    fn y_root(&self) -> [u8; 32];
    fn mldsa44_pin(&self) -> [u8; 32];
    fn receipt_digest(&self) -> [u8; 32];
    fn into_kind(self) -> VerifiedReceiptKind;
    fn verify_client_auth(
        &self,
        auth: &Self::QueryAuth,
        response_b_star_root: &[u8; 32],
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), VerifiedReceiptError>;
}

impl VerifiedReceipt {
    /// The one receipt-verifying constructor. No caller chooses `observed_slot` directly: the live
    /// clock reads and, only when the failure is slot-only, refreshes before the final decision.
    /// The response's roots are computed here from `response` itself, never taken from the caller.
    pub fn verify<R: ReceiptProof, S: VerifiableResponse>(
        receipt: &R,
        expected: ReceiptExpectation<R::WorkerKey>,
        client_qauth: &R::QueryAuth,
        response: &S,
        live_slot_clock: &SlotClock,
    ) -> Result<Self, VerifiedReceiptError> {
        if expected.non_zero_mldsa44_pin == [0u8; 32] {
            return Err(err("operator ML-DSA-44 pin is zero"));
        }
        if expected.max_slot_skew > MAX_ALLOWED_SLOT_SKEW {
            return Err(err(format!(
                "max_slot_skew {} exceeds the {MAX_ALLOWED_SLOT_SKEW}-slot receipt window",
                expected.max_slot_skew
            )));
        }
        if expected.expected_m_rows == 0 {
            return Err(err("expected row count is zero"));
        }
        if receipt.worker_key() != expected.expected_worker_pk {
            return Err(err("worker public key differs from the client pin"));
        }
        if receipt.model_id() != expected.expected_model_id {
            return Err(err("model_id differs from the client configuration"));
        }
        if receipt.matrix_idx() != expected.expected_matrix_idx {
            return Err(err("matrix_idx differs from the requested matrix"));
        }
        if receipt.m_rows() != expected.expected_m_rows {
            return Err(err("row count differs from the requested query"));
        }
        if receipt.mldsa44_pin() != expected.non_zero_mldsa44_pin {
            return Err(err("ML-DSA-44 key differs from the operator's on-chain pin"));
        }
        if R::Y_ROOT_IS_RESPONSE_ROOT && receipt.y_root() != response.y_root() {
            return Err(err("receipt y_root does not match the worker response"));
        }
        let b_star_root = response
            .b_star_root()
            .ok_or_else(|| err("response b* has no canonical Dispute58 root"))?;
        let response_b_star_root = &b_star_root;

        let observed = live_slot_clock.maybe_refresh();
        let first = receipt.verify_client_auth(
            client_qauth,
            response_b_star_root,
            observed,
            expected.max_slot_skew,
        );
        let (observed_slot, slot_refreshed) = match first {
            Ok(()) => (observed, false),
            Err(first_err) => {
                // Re-probe with a huge window: success here means only freshness failed. Any other
                // error remains a hard reject and must not trigger an RPC retry loop.
                receipt.verify_client_auth(
                    client_qauth,
                    response_b_star_root,
                    observed,
                    SLOT_WINDOW_PROBE_SKEW,
                )?;
                let refreshed = live_slot_clock.refresh();
                receipt.verify_client_auth(
                    client_qauth,
                    response_b_star_root,
                    refreshed,
                    expected.max_slot_skew,
                )
                .map_err(|_| VerifiedReceiptError { slot_skew_only: true, ..first_err })?;
                (refreshed, true)
            }
        };
        Ok(Self {
            digest: receipt.receipt_digest(),
            kind: receipt.clone().into_kind(),
            observed_slot,
            slot_refreshed,
            b_star_root,
            response_fingerprint: response_fingerprint(response),
        })
    }

    /// Consume this witness with the sketch-verified output of the response it was verified
    /// against. A token from any other response (different `b*` or `y` root) is refused.
    pub fn bind_decrypted_output(
        self,
        output: SketchVerifiedOutput,
    ) -> Result<VerifiedPayment, VerifiedReceiptError> {
        if output.response_fingerprint != self.response_fingerprint {
            return Err(err("sketch-verified output is not of the response this receipt signs"));
        }
        let mut h = blake3::Hasher::new_derive_key("dreggference/verified-payment/bound/v1");
        h.update(&self.digest);
        h.update(&output.output_digest);
        Ok(VerifiedPayment {
            receipt: self,
            output_digest: h.finalize().into(),
        })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    /// Whether acceptance needed a slot-clock refresh.
    pub fn slot_refreshed(&self) -> bool {
        self.slot_refreshed
    }

    /// The `Dispute58` `b*` root of the verified response (what the receipt signs).
    pub fn b_star_root(&self) -> [u8; 32] {
        self.b_star_root
    }

    pub fn as_ed448(&self) -> Option<&WorkerStreamReceipt> {
        match &self.kind {
            VerifiedReceiptKind::Ed448(receipt) => Some(receipt),
            VerifiedReceiptKind::Ed25519(_) => None,
        }
    }

    pub fn as_ed25519(&self) -> Option<&SignedStreamReceipt> {
        match &self.kind {
            VerifiedReceiptKind::Ed25519(receipt) => Some(receipt),
            VerifiedReceiptKind::Ed448(_) => None,
        }
    }
}

impl ReceiptProof for WorkerStreamReceipt {
    type WorkerKey = [u8; 57];
    type QueryAuth = WorkerQueryAuth;
    const Y_ROOT_IS_RESPONSE_ROOT: bool = true;

    fn worker_key(&self) -> Self::WorkerKey {
        self.worker.0
    }
    fn model_id(&self) -> u64 {
        self.model_id
    }
    fn matrix_idx(&self) -> u32 {
        self.matrix_idx
    }
    fn m_rows(&self) -> u32 {
        self.m_rows
    }
    fn y_root(&self) -> [u8; 32] {
        self.y_root
    }
    fn mldsa44_pin(&self) -> [u8; 32] {
        self.mldsa44_pk_hash()
    }
    fn receipt_digest(&self) -> [u8; 32] {
        self.digest()
    }
    fn into_kind(self) -> VerifiedReceiptKind {
        VerifiedReceiptKind::Ed448(self)
    }
    fn verify_client_auth(
        &self,
        auth: &Self::QueryAuth,
        response_b_star_root: &[u8; 32],
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), VerifiedReceiptError> {
        self.verify_against_client_auth(auth, response_b_star_root, observed_slot, max_skew)
            .map_err(|e| err(e.to_string()))
    }
}

impl ReceiptProof for SignedStreamReceipt {
    type WorkerKey = [u8; 32];
    type QueryAuth = SignedStreamQueryAuth;
    const Y_ROOT_IS_RESPONSE_ROOT: bool = false;

    fn worker_key(&self) -> Self::WorkerKey {
        self.receipt.worker
    }
    fn model_id(&self) -> u64 {
        self.receipt.model_id
    }
    fn matrix_idx(&self) -> u32 {
        self.receipt.matrix_idx
    }
    fn m_rows(&self) -> u32 {
        self.receipt.m_rows
    }
    fn y_root(&self) -> [u8; 32] {
        self.receipt.y_root
    }
    fn mldsa44_pin(&self) -> [u8; 32] {
        self.pq.pk_hash(sha256)
    }
    fn receipt_digest(&self) -> [u8; 32] {
        self.digest()
    }
    fn into_kind(self) -> VerifiedReceiptKind {
        VerifiedReceiptKind::Ed25519(self)
    }
    fn verify_client_auth(
        &self,
        auth: &Self::QueryAuth,
        response_b_star_root: &[u8; 32],
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), VerifiedReceiptError> {
        if !self.verify_worker_sig() {
            return Err(err("worker Ed25519 or ML-DSA-44 signature is invalid"));
        }
        if !auth.verify() {
            return Err(err("client QAUTH signature is invalid"));
        }
        let r = &self.receipt;
        if (r.tab, r.seq, r.fee) != (auth.channel, auth.seq, auth.fee) {
            return Err(err("receipt channel, sequence, or fee differs from QAUTH"));
        }
        if &r.b_star_root != response_b_star_root {
            return Err(err("receipt b_star_root differs from the response"));
        }
        r.verify_client_acceptance(
            &auth.query_root,
            &auth.ksk_root,
            auth.min_slot,
            observed_slot,
            max_skew,
        )
        .map_err(|e| err(e.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt_pq::ReceiptPqKey;
    use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};
    use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;
    use dreggference_wire::pq_receipt::PqAttestation;

    fn response(b_star: Vec<u64>) -> StreamResponse {
        StreamResponse { rows: 2, n_cols: b_star.len() / 2, b_star, y_root: [6; 32] }
    }

    fn signed_worker_receipt(
        worker: &Ed448SigningKey,
        pq: &ReceiptPqKey,
        model_id: u64,
        resp: &StreamResponse,
    ) -> WorkerStreamReceipt {
        WorkerStreamReceipt {
            channel: [3; 32],
            worker: worker.verifying_key(),
            model_id,
            matrix_idx: 7,
            m_rows: 2,
            seq: 1,
            issued_slot: 100,
            query_root: [4; 32],
            ksk_root: [5; 32],
            y_root: resp.y_root,
            b_star_root: resp.dispute58_b_star_root().unwrap(),
            fee: 11,
            signature: Ed448Signature([0; 114]),
            pq: PqAttestation { pk: *pq.pk(), signature: [0; MLDSA44_SIG_LEN] },
        }
        .sign_with(worker, pq)
    }

    #[test]
    fn constructor_binds_every_expectation_and_payment_binds_the_sketched_response() {
        let worker = Ed448SigningKey::from_seed([8; 57]);
        let pq = ReceiptPqKey::from_ed448(&worker);
        let client = Ed448SigningKey::from_seed([9; 57]);
        let resp = response(vec![1, 2, 3, 4]);
        let receipt = signed_worker_receipt(&worker, &pq, 42, &resp);
        let b_root = resp.dispute58_b_star_root().unwrap();
        let auth = WorkerQueryAuth::sign([3; 32], 1, [4; 32], [5; 32], 100, 11, &client);
        let clock = SlotClock::manual(100);
        let expected = ReceiptExpectation {
            expected_worker_pk: worker.verifying_key().0,
            expected_model_id: 42,
            expected_matrix_idx: 7,
            expected_m_rows: 2,
            non_zero_mldsa44_pin: pq.pk_hash(),
            max_slot_skew: 8,
        };
        let verified = VerifiedReceipt::verify(&receipt, expected, &auth, &resp, &clock).unwrap();
        assert_eq!(verified.b_star_root(), b_root);
        let payment = verified
            .bind_decrypted_output(SketchVerifiedOutput::new(response_fingerprint(&resp), &[1, -2, 3]))
            .unwrap();
        assert_eq!(payment.receipt_digest(), receipt.digest());
        assert!(payment.output_digest().iter().any(|&b| b != 0));

        // A sketch pass over any other response cannot pay for this receipt.
        let other_b = response(vec![1, 2, 3, 5]);
        let mut other_y = resp.clone();
        other_y.y_root = [9; 32];
        for other in [&other_b, &other_y] {
            let verified = VerifiedReceipt::verify(&receipt, expected, &auth, &resp, &clock).unwrap();
            let token = SketchVerifiedOutput::new(response_fingerprint(other), &[1]);
            assert!(verified.bind_decrypted_output(token).is_err());
        }
        // And the receipt itself does not verify against a response it does not sign.
        assert!(VerifiedReceipt::verify(&receipt, expected, &auth, &other_b, &clock).is_err());
        assert!(VerifiedReceipt::verify(&receipt, expected, &auth, &other_y, &clock).is_err());

        let wrong_model = ReceiptExpectation { expected_model_id: 41, ..expected };
        assert!(VerifiedReceipt::verify(&receipt, wrong_model, &auth, &resp, &clock).is_err());
        let zero_pin = ReceiptExpectation { non_zero_mldsa44_pin: [0; 32], ..expected };
        assert!(VerifiedReceipt::verify(&receipt, zero_pin, &auth, &resp, &clock).is_err());

        // The caller cannot widen the freshness window past the protocol bound.
        let wide = ReceiptExpectation { max_slot_skew: MAX_ALLOWED_SLOT_SKEW + 1, ..expected };
        assert!(VerifiedReceipt::verify(&receipt, wide, &auth, &resp, &clock).is_err());
        let at_bound = ReceiptExpectation { max_slot_skew: MAX_ALLOWED_SLOT_SKEW, ..expected };
        assert!(VerifiedReceipt::verify(&receipt, at_bound, &auth, &resp, &clock).is_ok());
    }
}
