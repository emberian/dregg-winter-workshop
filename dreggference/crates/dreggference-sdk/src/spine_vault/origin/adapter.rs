//! Signed v1 transactions for a checkpoint-backed response. The fee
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
    /// Fresh ephemeral keypair. Retain until verification or explicit close.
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
            self.close(adapter),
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
        if verified.index != 0 || bytes.len() > 3500 {
            return Err("use staged claim");
        }
        let ix = self.response(state, &verified)?;
        Ok(self.packet(state.watch.policy.adapter, 1, bytes, ix))
    }

    fn response(
        &self,
        state: &Snapshot<'_>,
        verified: &dreggference_wire::solana_fill::evidence::VerifiedFill,
    ) -> Result<Instruction, &'static str> {
        let expected = verified.record().ok_or("invalid insertion position")?;
        let observation = Observation {
            address: self.result,
            owner: state.watch.policy.adapter,
            data: &expected,
            winner: Address::from(verified.fill.payout_account),
            timestamp: verified.fill.claim.fill_timestamp,
            index: 0,
            siblings: &[],
        };
        let Some(Next::Submit(ix)) = state.plan(0, Some(observation)) else {
            return Err("no claim pending");
        };
        Ok(ix)
    }

    pub fn close(&self, adapter: Address) -> Instruction {
        Instruction {
            program_id: adapter,
            accounts: vec![
                AccountMeta::new(self.result, true),
                AccountMeta::new(self.payer, false),
            ],
            data: vec![3],
        }
    }

    /// One fresh result signer and fee payer for the entire attempt.
    /// No intermediate upload can move principal. On a failed final
    /// packet retry at its old cursor or close the stage explicitly.
    pub fn claim_packets(
        &self,
        state: &Snapshot<'_>,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
        rent_min: impl Fn(usize) -> u64,
    ) -> Result<Vec<Vec<Instruction>>, &'static str> {
        let verified = state.checked_fill(lane, order, pin, bytes)?;
        let adapter = state.watch.policy.adapter;
        let response = self.response(state, &verified)?;
        if verified.index == 0 && bytes.len() <= 3500 {
            return Ok(vec![self.packet(adapter, 1, bytes, response).to_vec()]);
        }
        const PAGE: usize = 3200;
        let size = 12 + bytes.len();
        let mut packets = vec![];
        // Always start with a nonterminal upload. Keep enough room in
        // the last transaction for the rent transfer, response and close.
        let mut cursor = 0;
        let chunk = |op: u8, start: usize, end: usize| Instruction {
            program_id: adapter,
            accounts: vec![
                AccountMeta::new_readonly(
                    if op == 4 { self.payer } else { self.checkpoint },
                    op == 4,
                ),
                AccountMeta::new(self.result, true),
            ],
            data: [&[op][..], &(start as u32).to_le_bytes(), &bytes[start..end]].concat(),
        };
        while cursor == 0 || bytes.len() - cursor > PAGE {
            let end = (cursor + PAGE).min(bytes.len() - 1);
            let mut upload = vec![];
            if cursor == 0 {
                upload.push(ix_create_scan_evidence_account(
                    &adapter,
                    &self.payer,
                    &self.result,
                    rent_min(size),
                    size,
                ));
            }
            upload.push(chunk(4, cursor, end));
            packets.push(upload);
            cursor = end;
        }
        let mut finish = vec![chunk(5, cursor, bytes.len())];
        if state.watch.policy.rule == super::RefundRule::ProvenEmpty && verified.index != 0 {
            use super::Reservation;
            let base = Reservation::FIRST_LEN;
            let amount = rent_min(base + Reservation::growth(verified.index))
                .checked_sub(rent_min(base))
                .ok_or("invalid rent schedule")?;
            let escrow = super::reservation(state.watch.program, state.watch.intent);
            finish.push(Instruction {
                program_id: super::system_program::ID,
                accounts: vec![
                    AccountMeta::new(self.payer, true),
                    AccountMeta::new(escrow, false),
                ],
                data: [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat(),
            });
        }
        finish.push(response);
        finish.push(self.close(adapter));
        packets.push(finish);
        Ok(packets)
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
