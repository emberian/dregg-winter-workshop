//! One signed v1 transaction for a checkpoint-backed response. The fee
//! payer and a fresh ephemeral result key sign. Neither party to the
//! reservation needs to come back online. No checkpoint is published here.

use super::{
    recovery::{Next, Observation, Snapshot},
    AccountMeta, Address, Instruction, SolanaFillLane, SolanaOpenOrder,
};
use crate::scan_slash::ix_create_scan_evidence_account;
use dreggference_wire::solana_fill::evidence::Checkpoint;

pub const RESULT_BYTES: usize = 104;

pub struct Relay {
    pub payer: Address,
    /// Existing, independently authenticated checkpoint account.
    pub checkpoint: Address,
    /// Fresh keypair. Never split the packet across transactions.
    pub result: Address,
    /// Fetch the current minimum for RESULT_BYTES from the origin.
    pub rent: u64,
}

impl Relay {
    fn packet(
        &self,
        adapter: Address,
        op: u8,
        evidence: &[u8],
        response: Instruction,
    ) -> [Instruction; 4] {
        // Close requires the same fresh signature as creation.
        [
            ix_create_scan_evidence_account(
                &adapter,
                &self.payer,
                &self.result,
                self.rent,
                RESULT_BYTES,
            ),
            Instruction {
                program_id: adapter,
                accounts: vec![
                    AccountMeta::new_readonly(self.checkpoint, false),
                    AccountMeta::new(self.result, false),
                ],
                data: [&[op][..], evidence].concat(),
            },
            response,
            Instruction {
                program_id: adapter,
                accounts: vec![
                    AccountMeta::new(self.result, true),
                    AccountMeta::new(self.payer, false),
                ],
                data: vec![3],
            },
        ]
    }

    /// Verify and bind the target order locally before signing. On-chain
    /// the adapter repeats verification and writes the singleton outbox.
    /// The origin consumes the adapter output and moves the principal.
    pub fn claim(
        &self,
        state: &Snapshot<'_>,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
    ) -> Result<[Instruction; 4], &'static str> {
        let verified = state.checked_fill(lane, order, pin, bytes)?;
        let expected = verified.first_record().ok_or("expected first insertion")?;
        let fill = verified.fill;
        let adapter = state.watch.policy.adapter;
        let observation = Observation {
            address: self.result,
            owner: adapter,
            data: &expected,
            winner: Address::from(fill.payout_account),
            timestamp: fill.claim.fill_timestamp,
            index: 0,
            siblings: &[],
        };
        let Some(Next::Submit(ix)) = state.plan(0, Some(observation)) else {
            return Err("no claim pending");
        };
        Ok(self.packet(adapter, 1, bytes, ix))
    }

    /// The strict branch consumes the adapter result directly. For a
    /// challenge-window order a relayer can still choose this extra check.
    pub fn recover(
        &self,
        state: &Snapshot<'_>,
        now: u64,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
    ) -> Result<[Instruction; 4], &'static str> {
        let ix = match state.plan_if_empty(now, lane, order, pin, bytes)? {
            Next::Submit(ix) => ix,
            Next::RequireAbsence => {
                let w = state.watch;
                let mut ix = super::refund(w.program, w.intent, w.maker);
                ix.accounts
                    .push(AccountMeta::new_readonly(self.result, false));
                ix
            }
            _ => return Err("no recovery action due"),
        };
        Ok(self.packet(state.watch.policy.adapter, 2, bytes, ix))
    }
}
