//! Publish a verified endpoint change as a Lair downcall. The anchor
//! consumes the prior checkpoint and records the next checkpoint. It
//! never interprets statement words as assets or grants a withdrawal.
use super::*;
use crate::anchor_powercall::AnchorcallReadRoots;
use crate::anchor_powercall::{AnchorcallEmitCommits, AnchorcallHostIo, AnchorcallNullifierBurn};
use crate::dag_pcd::DagPcdError;
use crate::fixed_point_recursion::checkpoint::{CheckedSuffix, EndpointJournal};
use crate::layerless_spine::NullifierClass;
use dsig_field::keccak::{DOMAIN_NFT_STATE, turboshake256};

#[derive(Debug, PartialEq, Eq)]
pub enum JournalError {
    Registration,
    Proof(DagPcdError),
    Dispatch(LairError),
}

impl From<DagPcdError> for JournalError {
    fn from(e: DagPcdError) -> Self {
        Self::Proof(e)
    }
}
impl From<LairError> for JournalError {
    fn from(e: LairError) -> Self {
        Self::Dispatch(e)
    }
}

fn publication(
    kernel: [u8; 32],
    read_roots: AnchorcallReadRoots,
    old: [u8; 32],
    new: [u8; 32],
) -> AnchorcallFrame {
    AnchorcallFrame {
        vk_kernel: kernel,
        read_roots,
        burn_nullifiers: vec![AnchorcallNullifierBurn {
            class: NullifierClass::Eternal,
            nullifier: digest50(b"lair.endpoint.consume.v1", &[&kernel, &old]),
        }],
        emit_commits: AnchorcallEmitCommits {
            commitments: vec![digest50(b"lair.endpoint.publish.v1", &[&kernel, &new])],
            da_payload_root: new,
        },
        host_io: AnchorcallHostIo::default(),
    }
}

/// Observer inputs obtained independently of the publisher. Each decision
/// starts from the last known latch tip and the pre-call portal roots.
/// The observer need not receive account witnesses, proofs or previous entries.
pub struct JournalObservation<'a> {
    pub kernel: [u8; 32],
    pub lair_id: LairId,
    pub signer: &'a [u8; MLDSA44_PK_LEN],
    pub next_seq: u64,
    pub latch_head: Digest50,
    pub before: AnchorcallReadRoots,
}

impl JournalObservation<'_> {
    /// Check the signed publication of one exact change against observed
    /// post-call roots. This authenticates the Lair's decision only. It
    /// gives no independent proof of execution, storage or chain finality.
    pub fn confirms(
        &self,
        old: [u8; 32],
        new: [u8; 32],
        after: AnchorcallReadRoots,
        entry: &BeltLatchEntry,
    ) -> bool {
        let statement = publication(self.kernel, self.before, old, new).statement_digest();
        entry.lair_id == self.lair_id
            && entry.seq == self.next_seq
            && entry.prev_head == self.latch_head
            && after.era == self.before.era
            && after.mortal_wheel_root == self.before.mortal_wheel_root
            && entry.payload_digest
                == anchor_receipt_digest(&statement, &after.state_root, &after.eternal_gap_root)
            && entry.verify(self.signer)
    }
}

impl<A: CallAuthenticator, F: FloorChecker> Lair<A, F> {
    /// Pin this kernel at enrollment, independently of an update.
    /// The application supplies the policy domain to EndpointJournal::new.
    pub fn journal_kernel(&self, journal: &EndpointJournal<'_>) -> [u8; 32] {
        let mut data = b"PanZK/Lair/endpoint/v1".to_vec();
        data.extend(self.lair_id.to_le_bytes());
        data.extend(self.vat.principal.to_le_bytes());
        data.extend(self.vat.mldsa44_pk);
        data.extend(journal.registration());
        let mut kernel = [0; 32];
        turboshake256(&data, DOMAIN_NFT_STATE, &mut kernel);
        kernel
    }

    /// Application policy selects the checked update to publish. Recheck
    /// the live pin under exclusive access. Even a second receiver restored
    /// from an old image must burn the same eternal predecessor nullifier.
    /// Uses the portal's local witness mirror. Persist the resulting image
    /// with its independently retained pin before acknowledging delivery.
    pub fn anchor_journal(
        &mut self,
        portal: &mut AnchorPortalHost,
        journal: &mut EndpointJournal<'_>,
        update: &CheckedSuffix,
        signer: &dyn WormholeSigner,
    ) -> Result<(AnchorcallReceipt, BeltLatchEntry), JournalError> {
        let kernel = self.journal_kernel(journal);
        if signer.public_key() != self.vat.mldsa44_pk
            || portal.vk_kernel() != kernel
            || self.latch.lair_id() != self.lair_id
            || self.vat.vat_id != self.lair_id
        {
            return Err(JournalError::Registration);
        }
        journal.commit_with(update, || {
            // Construct the only authorized frame from the checked endpoints
            // and live anchor, without accepting a producer-proposed verb.
            let frame = publication(
                kernel,
                portal.current_read_roots(),
                update.previous_pin(),
                update.next_pin(),
            );
            let authorized = frame.statement_digest();
            let (eternal, mortal) = portal
                .prepare_burn_witnesses(&frame.burn_nullifiers)
                .map_err(LairError::from)?;
            Ok(self.dispatch_anchorcall(
                portal,
                &frame,
                eternal.as_ref(),
                &mortal,
                |vk, stmt| *vk == kernel && *stmt == authorized,
                signer,
            )?)
        })
    }
}
