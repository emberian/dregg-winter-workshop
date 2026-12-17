//! What a fee sponsor requires of a job before its key signs anything.
use super::*;
use dreggference_sdk::dreggfi_router::inference_funding::FundingPool;
use dreggference_wire::pool5_discovery::{v3_envelope, TREE_POOL5_L1};

/// Length of one unframed discovery envelope.
const ENVELOPE: usize = 2126;

impl Job {
    /// Check that this job is a worker's collection of earned ticks in
    /// `deployment`, verified under the key account `vk`, paying the pinned
    /// `owner` and no token account, or kept with a retained exit ticket of
    /// the operator `owner` with that operator's approval, with the
    /// deliveries a collection has: a
    /// full payout carries one discovery envelope, and a partial close carries
    /// the worker's and the buyer's in that order. A timeout refund is never
    /// a collection. The proof itself is checked by [`Job::verify`], which
    /// [`Job::run_until`] calls before the first packet.
    pub fn worker_collection(
        &self,
        deployment: &FundingPool,
        vk: &Address,
        owner: &[u8; 32],
        envelopes: &[Vec<u8>],
    ) -> Result<(), ChainError> {
        let (args, _) = self.statement()?;
        let r = &self.route;
        let recipient = match &self.ledger {
            None => r.recipient == *owner && r.recipient_token.is_none(),
            // statement() has checked that the ticket is the recipient.
            Some(l) => l.arm == Arm::Retain && l.operator == *owner && self.check_approval().is_ok(),
        };
        if self.scope != deployment.scope
            || self.tier != SolanaSecurityTier::Everyday80.tag()
            || r.program != deployment.program.to_bytes()
            || r.pool_id != deployment.pool_id
            || r.verifier != deployment.verifier.to_bytes()
            || r.vk != vk.to_bytes()
            || deployment.payword_vk != sbf_key_digest()
            || *owner == [0; 32]
            || !recipient
        {
            return Err(bad("unexpected deployment, tier or recipient"));
        }
        if args.settle_mode != PAYWORD_SETTLE_MODE_TICKS || args.payee_proceeds_cm == [0; 32] {
            return Err(bad("expected worker collection, never timeout"));
        }
        if args.payer_refund_cm != [0; 32] {
            let ordered = envelopes.len() == 2
                && envelopes
                    .iter()
                    .zip(0..)
                    .all(|(frame, slot)| v3_envelope(frame, TREE_POOL5_L1, slot).is_some());
            if !ordered {
                return Err(bad("expected ordered worker and refund deliveries"));
            }
        } else if !matches!(envelopes, [one] if one.len() == ENVELOPE && one.starts_with(b"DRGDISC2"))
        {
            return Err(bad("expected a single full worker payout"));
        }
        Ok(())
    }
}
