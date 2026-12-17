//! Signed v1 transactions for a checkpoint-backed response. The fee
//! payer and a fresh ephemeral result key sign. Neither party to the
//! reservation needs to come back online. The ethereum module submits a
//! separate finalized checkpoint update to the private cluster writer.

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
        self.stage(state, Some(verified.index), bytes, response, rent_min)
    }

    const PAGE: usize = 3200;

    fn chunk(&self, adapter: Address, op: u8, start: usize, bytes: &[u8]) -> Instruction {
        Instruction {
            program_id: adapter,
            accounts: vec![
                AccountMeta::new_readonly(
                    if op == 4 { self.payer } else { self.checkpoint },
                    op == 4,
                ),
                AccountMeta::new(self.result, true),
            ],
            data: [&[op][..], &(start as u32).to_le_bytes(), bytes].concat(),
        }
    }

    // Some(index) denotes an insertion, None a proven post-expiry gap.
    fn stage(
        &self,
        state: &Snapshot<'_>,
        index: Option<u32>,
        bytes: &[u8],
        response: Instruction,
        rent_min: impl Fn(usize) -> u64,
    ) -> Result<Vec<Vec<Instruction>>, &'static str> {
        let adapter = state.watch.policy.adapter;
        let size = 12 + bytes.len();
        let mut packets = vec![];
        // Both the first and last chunks can be the same packet.
        let mut cursor = 0;
        let create = ix_create_scan_evidence_account(
            &adapter,
            &self.payer,
            &self.result,
            rent_min(size),
            size,
        );
        let op = if index.is_some() { 5 } else { 6 };
        let mut finish = vec![self.chunk(adapter, op, 0, &[])];
        if let Some(position) =
            index.filter(|&i| i != 0 && state.watch.policy.rule == super::RefundRule::ProvenEmpty)
        {
            use super::Reservation;
            let base = Reservation::FIRST_LEN;
            let amount = rent_min(base + Reservation::growth(position))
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
        // Opcodes 5/6 accept a complete witness at cursor zero. Measure
        // the actual v1 frame including an optional historical close and
        // its third signature. Keep both closes atomic even at the limit.
        let mut frame = Vec::with_capacity(finish.len() + 2);
        frame.push(create.clone());
        frame.extend_from_slice(&finish);
        frame.push(
            Relay {
                result: self.checkpoint,
                ..*self
            }
            .close(adapter),
        );
        if history::packet_room(&self.payer, &frame, 3).is_some_and(|room| bytes.len() <= room) {
            frame.pop();
            frame[1] = self.chunk(adapter, op, 0, bytes);
            return Ok(vec![frame]);
        }
        while cursor == 0 || bytes.len() - cursor > Self::PAGE {
            let end = (cursor + Self::PAGE).min(bytes.len() - 1);
            let mut upload = vec![];
            if cursor == 0 {
                upload.push(create.clone());
            }
            upload.push(self.chunk(adapter, 4, cursor, &bytes[cursor..end]));
            packets.push(upload);
            cursor = end;
        }
        finish[0] = self.chunk(adapter, op, cursor, &bytes[cursor..]);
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
        if bytes.len() > 3500 {
            return Err("use staged recovery");
        }
        let ix = self.refund_action(state, now, lane, order, pin, bytes)?;
        Ok(self.packet(state.watch.policy.adapter, 2, bytes, ix))
    }

    pub fn recover_packets(
        &self,
        state: &Snapshot<'_>,
        now: u64,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
        rent_min: impl Fn(usize) -> u64,
    ) -> Result<Vec<Vec<Instruction>>, &'static str> {
        let ix = self.refund_action(state, now, lane, order, pin, bytes)?;
        if bytes.len() <= 3500 {
            return Ok(vec![self
                .packet(state.watch.policy.adapter, 2, bytes, ix)
                .to_vec()]);
        }
        self.stage(state, None, bytes, ix, rent_min)
    }

    fn refund_action(
        &self,
        state: &Snapshot<'_>,
        now: u64,
        lane: &SolanaFillLane,
        order: &SolanaOpenOrder,
        pin: &Checkpoint,
        bytes: &[u8],
    ) -> Result<Instruction, &'static str> {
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
        Ok(ix)
    }

    /// Select the unsent suffix of a locally regenerated plan after a lost
    /// acknowledgement. Always re-read the escrow from the same bank first.
    /// This checks upload progress only. Never accept a counterparty's
    /// instructions as the local plan or use the cursor as payment evidence.
    pub fn resume_packets(
        &self,
        adapter: Address,
        address: Address,
        owner: Address,
        data: &[u8],
        evidence: &[u8],
        packets: &[Vec<Instruction>],
    ) -> Result<Vec<Vec<Instruction>>, &'static str> {
        use dreggference_wire::solana_fill::origin::STAGING_TAG;
        if address != self.result
            || adapter != owner
            || data.len() < 12
            || data.len() - 12 != evidence.len()
            || &data[..8] != STAGING_TAG
            || packets.len() < 2
        {
            return Err("wrong evidence stage");
        }
        let written = u32::from_le_bytes(data[8..12].try_into().unwrap()) as usize;
        if written == 0
            || written >= evidence.len()
            || data[12..12 + written] != evidence[..written]
        {
            return Err("different uploaded evidence");
        }
        let mut at = 0;
        let mut resume = None;
        for (i, packet) in packets.iter().enumerate() {
            let last = i + 1 == packets.len();
            let ix =
                if last { packet.first() } else { packet.last() }.ok_or("empty evidence packet")?;
            let [op, off @ ..] = ix.data.as_slice() else {
                return Err("missing upload");
            };
            if ix.program_id != adapter
                || off.len() <= 4
                || (!last && *op != 4)
                || (last && !matches!(*op, 5 | 6))
                || off[..4] != (at as u32).to_le_bytes()
                || ix.accounts.get(1).map(|m| m.pubkey) != Some(address)
                || ix.accounts.first().map(|m| m.pubkey)
                    != Some(if last { self.checkpoint } else { self.payer })
                || evidence.get(at..at + off.len() - 4) != Some(&off[4..])
            {
                return Err("different packet plan");
            }
            at += off.len() - 4;
            if at == written {
                resume = Some(i + 1);
            }
        }
        if at != evidence.len() {
            return Err("incomplete plan");
        }
        Ok(packets[resume.ok_or("partial packet")?..].to_vec())
    }
}

pub mod ethereum;
pub mod history;
