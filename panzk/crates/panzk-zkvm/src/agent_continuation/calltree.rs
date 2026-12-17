//! DSIG call-tree evidence for one pre-authorized Bushel continuation.
//!
//! The signer vouches for the transcript. The DSIG verifier checks the
//! redacted JSON proof, pinned public policy and exact synthesized request.
//! This authorizes a local resume, not a claim that a remote endpoint acted.
use super::{ContinuationError, Digest50, digest50};
use crate::wire::{WireError, WireReader, WireWriter};
use dsig_calltree::{ActionKind, PublicAction, TrustedPins, XmssPublicKey, synth::MAX_ID_LEN};

/// Public expectations fixed by the owner before the transcript is signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallTreeSpec {
    pins: TrustedPins,
    signer: XmssPublicKey,
    action: PublicAction,
}

/// The DSIG wire carries a 16-byte call identifier. Derive it only after
/// fixing the complete form so its own digest is not a circular input.
/// This short ID is for routing. The signed request also binds the full digest.
pub fn call_tree_id(context: &Digest50) -> [u8; 16] {
    digest50(b"bushel.agent.tool.calltree.id.v1", &[context])[..16]
        .try_into()
        .unwrap()
}

/// Append these exact bytes to the public policy request after its last
/// ordinary header value. The DSIG signer commits the entire request.
/// Require a single canonical suffix so interpretation is independent
/// of any HTTP parser, case folding or duplicate header handling.
pub fn call_tree_policy_suffix(context: &Digest50) -> Vec<u8> {
    use dsig_calltree::calltree::hex;
    [
        b"\r\nX-Call-Id: ".as_slice(),
        &hex(&call_tree_id(context)),
        b"\r\nX-Bushel-Form: ",
        &hex(context),
        b"\r\n\r\n",
    ]
    .concat()
}

impl CallTreeSpec {
    pub const MAX_RECEIPT_BYTES: usize = dsig_calltree::receipt::MAX_RECEIPT_BYTES;

    pub fn new(
        pins: TrustedPins,
        signer: XmssPublicKey,
        action: PublicAction,
    ) -> Result<Self, ContinuationError> {
        if TrustedPins::lean_emitted(pins.policy_manifest) != pins {
            return Err(ContinuationError::SpecMismatch("calltree descriptor pins"));
        }
        if [&action.charge, &action.recipient].iter().any(|id| {
            !(1..=MAX_ID_LEN).contains(&id.len())
                || !id.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        }) || action.amount >= 1 << 24
        {
            return Err(ContinuationError::SpecMismatch("calltree action"));
        }
        Ok(Self {
            pins,
            signer,
            action,
        })
    }

    pub fn action(&self) -> &PublicAction {
        &self.action
    }

    pub(super) fn encode(&self, w: &mut WireWriter) {
        w.raw(&self.pins.json);
        w.raw(&self.pins.policy);
        w.raw(&self.pins.policy_manifest);
        w.raw(&self.signer.pk_seed);
        w.raw(&self.signer.root);
        w.u64(self.signer.tree);
        w.u8(match self.action.kind {
            ActionKind::Refund => 0,
            ActionKind::Webhook => 1,
        });
        w.u64(self.action.amount);
        w.blob(&self.action.recipient);
        w.blob(&self.action.charge);
    }

    pub(super) fn decode(r: &mut WireReader<'_>) -> Result<Self, WireError> {
        let pins = TrustedPins {
            json: r.arr()?,
            policy: r.arr()?,
            policy_manifest: r.arr()?,
        };
        let signer = XmssPublicKey {
            pk_seed: r.arr()?,
            root: r.arr()?,
            tree: r.u64()?,
        };
        let kind = match r.u8()? {
            0 => ActionKind::Refund,
            1 => ActionKind::Webhook,
            _ => return Err(WireError::Invalid("calltree action kind")),
        };
        let action = PublicAction {
            kind,
            amount: r.u64()?,
            recipient: r.blob(MAX_ID_LEN)?.to_vec(),
            charge: r.blob(MAX_ID_LEN)?.to_vec(),
        };
        Self::new(pins, signer, action).map_err(WireError::nested)
    }

    pub(super) fn digest(&self) -> Digest50 {
        let mut bytes = WireWriter::new();
        self.encode(&mut bytes);
        digest50(b"bushel.agent.tool.spec.calltree.v1", &[&bytes.finish()])
    }

    pub(super) fn verify(&self, bytes: &[u8], context: &Digest50) -> Result<(), ContinuationError> {
        let verified =
            dsig_calltree::verify_calltree_receipt(&self.pins, &self.signer, &self.action, bytes)
                .map_err(|e| ContinuationError::ToolProof(format!("calltree: {e:?}")))?;
        if verified.call_id != call_tree_id(context)
            || !verified
                .policy_request
                .ends_with(&call_tree_policy_suffix(context))
        {
            return Err(ContinuationError::SpecMismatch("calltree form binding"));
        }
        Ok(())
    }

    pub(super) fn check_charge(&self, debit: u64) -> Result<(), ContinuationError> {
        if self.action.kind != ActionKind::Refund || debit == 0 || debit != self.action.amount {
            return Err(ContinuationError::SpecMismatch("calltree refund amount"));
        }
        Ok(())
    }
}

#[test]
fn form_id_agrees_with_lean() {
    assert_eq!(
        call_tree_id(&[0; 50]),
        [
            146, 158, 183, 74, 99, 226, 243, 241, 203, 114, 50, 66, 10, 3, 5, 38
        ]
    );
}
