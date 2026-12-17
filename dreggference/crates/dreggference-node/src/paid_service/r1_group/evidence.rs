//! One buyer-local R1 check per absolute matrix, in decode order.
//!
//! The native buyer loads the pinned GGUF and registers its ordered tensors.
//! A worker signature alone says nothing about which weights were used. Each
//! entry consumes the client's sketch-verified, response-bound payment witness.
//! The resulting digest belongs in the buyer's private approval. It does not
//! prove arithmetic to a third party or authorize a PayWord tick on its own.
use crate::{
    paid_service::{REGISTERED, SHA256},
    verified_receipt::VerifiedPayment,
    worker_ed448::WorkerStreamReceipt,
};
use dreggference_wire::receipt::sha256;

type Word = [u8; 32];
const COUNT: usize = 24;

pub struct GroupEvidence {
    leaf: Word,
    worker: [u8; 57],
    pq: Word,
    first: u32,
    records: Vec<CheckedProjection>,
}

/// Borrowed from the completed group. No plaintext outputs or payment seeds.
pub struct CheckedProjection {
    pub receipt: WorkerStreamReceipt,
    pub output_digest: Word,
    pub observed_slot: u64,
}

pub struct VerifiedGroup {
    digest: Word,
    records: Vec<CheckedProjection>,
}

impl GroupEvidence {
    /// The first matrix advances with the model even when a replacement
    /// operator starts a new PayWord channel with local tick zero.
    pub fn new(leaf: Word, worker: [u8; 57], pq: Word, first: u32) -> Result<Self, String> {
        if leaf == [0; 32]
            || worker == [0; 57]
            || pq == [0; 32]
            || !matches!(first, 0 | 24 | 48 | 72)
        {
            return Err("invalid R1 group identity or first matrix".into());
        }
        Ok(Self {
            leaf,
            worker,
            pq,
            first,
            records: Vec::with_capacity(COUNT),
        })
    }

    pub fn push(
        &mut self,
        receipt: WorkerStreamReceipt,
        payment: VerifiedPayment,
    ) -> Result<(), String> {
        let index = self.first + self.records.len() as u32;
        if self.records.len() >= COUNT
            || receipt.channel != self.leaf
            || receipt.model_id != 1
            || receipt.matrix_idx != index
            || receipt.seq != u64::from(index) + 1
            || receipt.m_rows != 1
            || receipt.fee != 0
            || receipt.worker.as_bytes() != &self.worker
            || receipt.mldsa44_pk_hash() != self.pq
            || receipt.digest() != payment.receipt_digest()
            || !receipt.verify_worker_sig()
        {
            return Err(format!("expected checked R1 projection at matrix {index}"));
        }
        self.records.push(CheckedProjection {
            receipt,
            output_digest: payment.output_digest(),
            observed_slot: payment.observed_slot(),
        });
        Ok(())
    }

    pub fn finish(self) -> Result<VerifiedGroup, String> {
        if self.records.len() != COUNT {
            return Err("incomplete R1 group".into());
        }
        let mut digest = sha256(&[
            b"DWW/R1/verified-group/v1",
            &REGISTERED,
            SHA256.as_bytes(),
            &self.leaf,
            &self.worker,
            &self.pq,
            &self.first.to_le_bytes(),
        ]);
        for record in &self.records {
            digest = sha256(&[
                b"DWW/R1/verified-projection/v1",
                &digest,
                &record.receipt.digest(),
                &record.output_digest,
                &record.observed_slot.to_le_bytes(),
            ]);
        }
        Ok(VerifiedGroup {
            digest,
            records: self.records,
        })
    }
}

impl VerifiedGroup {
    pub fn digest(&self) -> Word {
        self.digest
    }

    pub fn records(&self) -> &[CheckedProjection] {
        &self.records
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_groups_only_and_no_empty_finish() {
        for first in 0..=96 {
            let group = GroupEvidence::new([1; 32], [2; 57], [3; 32], first);
            assert_eq!(group.is_ok(), first < 96 && first % 24 == 0);
            if let Ok(group) = group {
                assert!(group.finish().is_err());
            }
        }
        assert!(GroupEvidence::new([0; 32], [2; 57], [3; 32], 0).is_err());
        assert!(GroupEvidence::new([1; 32], [0; 57], [3; 32], 0).is_err());
        assert!(GroupEvidence::new([1; 32], [2; 57], [0; 32], 0).is_err());
    }
}
