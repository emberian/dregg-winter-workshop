//! Restartable open-solver recovery. Authority comes from an authenticated
//! current bank. A checkpoint only prevents a locally observed regression.
//! The operator persists the checkpoint before dispatch and reconciles the
//! escrow after any uncertain result, including a losing transaction.

use super::{
    claim, refund, request, Address, EscrowLifecycle, Instruction, OriginPolicy, Reservation,
};
use dreggference_wire::{
    interchain::{RecoveryStep, SolanaOpenOrder},
    receipt::sha256,
    solana_fill::{
        evidence::{self, Checkpoint, VerifiedFill},
        SolanaFillLane,
    },
};

/// Retain independently of the relay. Intent binds both chains and the
/// open-order salt. Recheck the RPC genesis against the expected cluster.
pub struct OriginWatch {
    pub genesis: [u8; 32],
    pub program: Address,
    pub intent: [u8; 32],
    pub maker: Address,
    pub policy: OriginPolicy,
}

/// An accepted observation. Discard it after every transport attempt.
pub struct Snapshot<'a> {
    pub(super) watch: &'a OriginWatch,
    account: Reservation,
}

pub struct Observation<'a> {
    pub address: Address,
    pub owner: Address,
    pub data: &'a [u8],
    pub winner: Address,
    pub timestamp: u64,
    pub index: u64,
    pub siblings: &'a [[u8; 32]],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Next {
    WaitUntil(u64),
    Submit(Instruction),
    /// Use watch.id() as an idempotency key for the durable consumer.
    /// Replaying a callback on a new Lair must not pay a second time.
    Terminal(EscrowLifecycle),
}

impl OriginWatch {
    /// Names one business effect across all fee payers, local callback
    /// identities, signatures and competing terminal outcomes.
    pub fn id(&self) -> [u8; 32] {
        sha256(&[
            b"DRG/ORIGIN/WATCH/v1",
            &self.genesis,
            self.program.as_ref(),
            &self.intent,
        ])
    }

    /// Check the current program account and (if present) an independently
    /// retained prior copy of its bytes. Re-read the current owner and
    /// address from the same bank. A fork contradicting a persisted outcome
    /// must be resolved by the operator before a callback is dispatched.
    pub fn resume(
        &self,
        genesis: [u8; 32],
        address: Address,
        owner: Address,
        current: &[u8],
        prior: Option<&[u8]>,
    ) -> Option<Snapshot<'_>> {
        if genesis != self.genesis {
            return None;
        }
        let read = |bytes: &[u8]| {
            let r = self
                .policy
                .read(self.program, self.intent, address, owner, bytes)?;
            let mut canonical = [0; Reservation::LEN];
            r.pack(&mut canonical)?;
            (canonical == bytes && r.maker == self.maker.to_bytes()).then_some(r)
        };
        let live = read(current)?;
        if let Some(old) = prior {
            let prev = read(old)?;
            use EscrowLifecycle::*;
            match (prev.status, live.status) {
                (Open, _)
                | (RefundRequested { .. }, SettledOpenSolana { .. } | RefundedToMaker) => {}
                (a, b) if a == b => {}
                _ => return None,
            }
        }
        Some(Snapshot {
            watch: self,
            account: live,
        })
    }
}

impl Snapshot<'_> {
    /// Projection into a fresh or continuing Lair. The account remains
    /// authoritative even if an old callback expired while offline.
    pub fn view(&self) -> super::InterchainSettlementVerifier {
        let r = &self.account;
        let mut view = super::InterchainSettlementVerifier::new(r.spine, r.grace);
        view.escrows.insert(self.watch.intent, (r.terms, r.status));
        view
    }

    // A target receipt cannot tell us which Spine the maker selected.
    // Reconstruct every byte of the expected prefix from local state.
    fn matches_order(&self, lane: &SolanaFillLane, order: &SolanaOpenOrder, prefix: &[u8]) -> bool {
        lane.program == self.watch.program.to_bytes()
            && lane.genesis == self.watch.genesis
            && lane.spine_scope == self.watch.policy.spine
            && prefix
                == [
                    &lane.program[..],
                    &lane.genesis,
                    &lane.origin_pool,
                    &lane.chain_id.to_be_bytes(),
                    &lane.vault,
                    &lane.target_pool,
                    &lane.spine_scope,
                    &order.salt,
                    &self.account.terms.encode(),
                ]
                .concat()
    }

    /// Check inclusion at the independently pinned target block. Publishing
    /// an observation under the configured adapter remains a separate step.
    pub fn checked_fill(
        &self,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
    ) -> Result<VerifiedFill, &'static str> {
        let v = evidence::verify(pin, bytes)?;
        if !self.matches_order(lane, order, &v.legacy[..596]) {
            return Err("target order differs from funded reservation");
        }
        Ok(v)
    }

    /// Optional relay rule for operators that require a post-expiry
    /// non-membership witness. The origin program itself allows timer-only
    /// requests and refunds, including from another operator.
    pub fn plan_if_empty(
        &self,
        now: u64,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
    ) -> Result<Next, &'static str> {
        let v = evidence::verify_empty(pin, bytes)?;
        if v.intent_id != self.watch.intent || !self.matches_order(lane, order, &v.order) {
            return Err("target order differs from funded reservation");
        }
        self.plan(now, None).ok_or("no origin action")
    }

    /// Use the origin clock (Unix seconds). A valid claim can still win
    /// after the challenge deadline until the refund is actually applied.
    /// An invalid supplied observation fails closed. Omit the observation
    /// explicitly to exercise the maker's timer-based exit policy.
    pub fn plan(&self, now: u64, evidence: Option<Observation<'_>>) -> Option<Next> {
        let mut local = self.account;
        let view = self.view();
        let watch = self.watch;
        let step = view.recovery_step(&watch.intent).ok()?;
        if matches!(step, RecoveryStep::PaidSolver | RecoveryStep::RefundedMaker) {
            return Some(Next::Terminal(local.status));
        }
        if let Some(e) = evidence {
            if e.owner != watch.policy.adapter || e.siblings.len() > 64 {
                return None;
            }
            let ix = claim(
                watch.program,
                watch.intent,
                e.winner,
                e.address,
                e.timestamp,
                e.index,
                e.siblings,
            );
            local.claim(e.winner.to_bytes(), &ix.data[1..], e.data)?;
            return Some(Next::Submit(ix));
        }
        match step {
            RecoveryStep::RequestFrom(t) | RecoveryStep::FinalizeFrom(t) if now < t => {
                Some(Next::WaitUntil(t))
            }
            RecoveryStep::RequestFrom(_) => {
                local.request(now)?;
                Some(Next::Submit(request(watch.program, watch.intent)))
            }
            RecoveryStep::FinalizeFrom(_) => {
                local.refund(now, watch.maker.to_bytes())?;
                Some(Next::Submit(refund(
                    watch.program,
                    watch.intent,
                    watch.maker,
                )))
            }
            _ => None,
        }
    }
}
