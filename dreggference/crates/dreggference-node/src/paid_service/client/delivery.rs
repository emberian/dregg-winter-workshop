//! A verified decision and a worker's durable acceptance are distinct.
//! Retrying the same decision never invokes inference or advances PayWord.
use super::{Funding, PaidClient};
use crate::paid_service::PaidWorker;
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
    pub fn reconcile_worker(&mut self, worker: &mut PaidWorker<'_>) -> Result<bool, String> {
        let frame = self.meter.issued_frame().ok_or("no issued payment")?;
        let tokens = self.meter.tokens();
        let Funding::Bound(leaf, index) = self.funding else {
            return Err("lease not funded".into());
        };
        if !worker.matches_lease(leaf, index) {
            return Err("different funded leaf for payment delivery".into());
        }
        check_prefix(
            &frame,
            tokens,
            self.acknowledged,
            &worker.voucher(),
            worker.accepted_tokens(),
        )?;
        let changed = worker.reconcile_payment(
            &frame.to_wire_bytes(),
            self.meter.released(),
            self.meter.last_response_digest(),
        )?;
        check_tip(&frame, tokens, &worker.voucher(), worker.accepted_tokens())?;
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
}
