//! A verified decision and a worker's durable acceptance are distinct.
//! Retrying the same decision never invokes inference or advances PayWord.
use super::{Funding, PaidClient};
use crate::paid_service::purchase::ServingWorker;
use dreggference_wire::tab_voucher::{TabTickFrame, TabTickVoucher};

/// The worker may be missing the last delivery, or may have written it
/// just before the connection broke. Never send a frame to another lease,
/// nor accept a worker rollback past a previously confirmed delivery.
fn check_prefix(
    frame: &TabTickFrame,
    tokens: &[u32],
    acknowledged: u32,
    voucher: &TabTickVoucher,
    accepted: &[u32],
) -> Result<(), String> {
    if frame.tick == 0
        || frame.tick as usize != tokens.len()
        || frame.tab_id != voucher.tab_id
        || frame.allowance_id != voucher.allowance_id
        || voucher.tick < acknowledged
        || voucher.tick as usize != accepted.len()
        || !matches!(frame.tick.checked_sub(voucher.tick), Some(0 | 1))
        || !tokens.starts_with(accepted)
    {
        return Err("worker history differs from verified payments".into());
    }
    Ok(())
}

/// A matching tick alone is insufficient. Check the escrow identity,
/// allowance, chain position and the worker's entire accepted prefix.
fn check_tip(
    frame: &TabTickFrame,
    tokens: &[u32],
    voucher: &TabTickVoucher,
    accepted: &[u32],
) -> Result<(), String> {
    check_prefix(frame, tokens, frame.tick, voucher, accepted)?;
    if frame.preimage != voucher.preimage {
        return Err("worker acknowledgement differs from issued payment".into());
    }
    Ok(())
}

// Transport-independent delivery verification. A remote success bit is not
// evidence: only a matching full payment history completes the local frontier.
#[allow(clippy::too_many_arguments)]
fn reconcile_delivery<W: ServingWorker + ?Sized>(
    worker: &mut W,
    frame: &TabTickFrame,
    tokens: &[u32],
    acknowledged: u32,
    leaf: [u8; 32],
    index: u64,
    digest: [u8; 32],
) -> Result<bool, String> {
    let history = worker.payment_history()?;
    if history.leaf != leaf || history.index != index {
        return Err("different funded leaf for payment delivery".into());
    }
    check_prefix(
        &frame,
        tokens,
        acknowledged,
        &history.voucher,
        &history.accepted_tokens,
    )?;
    let changed = history.voucher.tick != frame.tick;
    worker.reconcile_payment(&frame.to_wire_bytes(), frame.tick, digest)?;
    let accepted = worker.payment_history()?;
    if accepted.leaf != leaf || accepted.index != index {
        return Err("different funded leaf in payment acknowledgement".into());
    }
    check_tip(&frame, tokens, &accepted.voucher, &accepted.accepted_tokens)?;
    Ok(changed)
}

impl PaidClient<'_> {
    /// True after verification and durable authorization until the same
    /// worker confirms the exact payment and continuation. This also applies
    /// to the last tick, even though the lease cannot issue another one.
    pub fn awaiting_ack(&self) -> bool {
        self.meter.released() != self.acknowledged
    }

    pub fn acknowledged_ticks(&self) -> u32 {
        self.acknowledged
    }

    /// Deliver only the already issued frame, including after reopening
    /// both journals. True means the worker advanced, false means it had
    /// already durably accepted this very payment. A mismatch leaves the
    /// buyer's delivery outstanding. This grants no authority for new work.
    pub fn reconcile_worker<W: ServingWorker + ?Sized>(
        &mut self,
        worker: &mut W,
    ) -> Result<bool, String> {
        let frame = self.meter.issued_frame().ok_or("no issued payment")?;
        let tokens = self.meter.tokens();
        let Funding::Bound(leaf, index) = self.funding else {
            return Err("lease not funded".into());
        };
        let changed = reconcile_delivery(
            worker,
            &frame,
            tokens,
            self.acknowledged,
            leaf,
            index,
            self.meter.last_response_digest(),
        )?;
        self.acknowledged = frame.tick;
        self.publish(None);
        Ok(changed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::{ShieldedPayWordPayer, ShieldedPayWordVerifier};

    #[test]
    fn acknowledgement_binds_payment_and_continuation() {
        let scope = [2; 32];
        let mut payer =
            ShieldedPayWordPayer::new([1; 32], scope, 2, 5, 100, [3; 32], [4; 32]).unwrap();
        let mut worker = ShieldedPayWordVerifier::new(*payer.terms(), scope, 1).unwrap();
        let first = payer.issue_tick(1).unwrap();
        worker.verify_wire_tick(&first.to_wire_bytes()).unwrap();
        let stale = worker.current_voucher();
        let frame = payer.issue_tick(2).unwrap();
        let tokens = [7, 11];
        check_prefix(&frame, &tokens, 1, &stale, &[7]).unwrap();
        assert!(check_prefix(&frame, &tokens, 2, &stale, &[7]).is_err());
        assert!(check_prefix(&frame, &tokens, 1, &stale, &[5]).is_err());
        assert!(check_tip(&frame, &tokens, &stale, &tokens).is_err());
        worker.verify_wire_tick(&frame.to_wire_bytes()).unwrap();
        let tip = worker.current_voucher();
        check_prefix(&frame, &tokens, 1, &tip, &tokens).unwrap();
        check_tip(&frame, &tokens, &tip, &tokens).unwrap();
        assert!(check_tip(&frame, &tokens, &tip, &[6, 11]).is_err());
        assert!(check_tip(&frame, &tokens, &tip, &[7]).is_err());
        let mut wrong = tip;
        wrong.allowance_id[0] ^= 1;
        assert!(check_tip(&frame, &tokens, &wrong, &tokens).is_err());
        let mut wrong = tip;
        wrong.tab_id[0] ^= 1;
        assert!(check_tip(&frame, &tokens, &wrong, &tokens).is_err());
        let mut wrong = tip;
        wrong.preimage[0] ^= 1;
        assert!(check_tip(&frame, &tokens, &wrong, &tokens).is_err());
    }
    #[test]
    fn remote_success_bit_cannot_confirm_payment() {
        use crate::bonsai_engine::meter::VrfServerCommitment;
        use crate::paid_service::{
            purchase::WorkerPaymentHistory,
            session::{SessionChallenge, SessionResponse},
        };
        struct Peer {
            meter: ShieldedPayWordVerifier,
            tokens: Vec<u32>,
            accept: bool,
            reply: bool,
            leaf: [u8; 32],
        }
        impl ServingWorker for Peer {
            fn authenticate_session(
                &mut self,
                _: &SessionChallenge,
            ) -> Result<SessionResponse, String> {
                Err("unused".into())
            }
            fn offer(&mut self, _: u64) -> Result<VrfServerCommitment, String> {
                Err("unused".into())
            }
            fn respond(&mut self, _: [u8; 32], _: u64) -> Result<Vec<u8>, String> {
                Err("unused".into())
            }
            fn payment_history(&mut self) -> Result<WorkerPaymentHistory, String> {
                Ok(WorkerPaymentHistory {
                    leaf: self.leaf,
                    index: 9,
                    voucher: self.meter.current_voucher(),
                    accepted_tokens: self.tokens.clone(),
                })
            }
            fn reconcile_payment(
                &mut self,
                frame: &[u8],
                _: u32,
                _: [u8; 32],
            ) -> Result<bool, String> {
                if self.accept {
                    self.meter
                        .verify_wire_tick(frame)
                        .map_err(|e| format!("{e:?}"))?;
                    self.tokens = vec![7];
                }
                Ok(self.reply)
            }
        }
        let scope = [2; 32];
        let mut payer =
            ShieldedPayWordPayer::new([1; 32], scope, 2, 5, 100, [3; 32], [4; 32]).unwrap();
        let meter = ShieldedPayWordVerifier::new(*payer.terms(), scope, 1).unwrap();
        let frame = payer.issue_tick(1).unwrap();
        let mut peer = Peer {
            meter,
            tokens: vec![],
            accept: false,
            reply: true,
            leaf: [6; 32],
        };
        // A successful RPC with unchanged durable history proves nothing.
        assert!(reconcile_delivery(&mut peer, &frame, &[7], 0, [6; 32], 9, [8; 32]).is_err());
        peer.accept = true;
        peer.reply = false;
        // Conversely the peer's arbitrary boolean cannot hide verified progress.
        assert!(reconcile_delivery(&mut peer, &frame, &[7], 0, [6; 32], 9, [8; 32]).unwrap());
        peer.accept = false;
        assert!(!reconcile_delivery(&mut peer, &frame, &[7], 1, [6; 32], 9, [8; 32]).unwrap());
        peer.leaf = [9; 32];
        assert!(reconcile_delivery(&mut peer, &frame, &[7], 1, [6; 32], 9, [8; 32]).is_err());
    }
}
