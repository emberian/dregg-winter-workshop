//! Preflight a bounded archive walk before paying for its first packet.
//! Keep the original tip and the cursor key across retries. Only the
//! configured checkpoint owner may supply the starting account.
use super::{
    ix_create_scan_evidence_account, AccountMeta, Address, Checkpoint, Instruction, Relay,
};
use dreggference_wire::solana_fill::evidence::history::{Cursor, MAX_LINKS, SIZE};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Transport {
    Raw,
    Delta,
}

/// Coalesce changed runs across gaps cheaper than another four-byte range.
/// The first header in every page is relative to zero.
fn delta(previous: &[u8], next: &[u8]) -> Vec<u8> {
    let mut out = (next.len() as u16).to_be_bytes().to_vec();
    out.push(0);
    let mut changed = (0..next.len())
        .filter(|&i| previous.get(i).copied().unwrap_or(0) != next[i])
        .peekable();
    while let Some(start) = changed.next() {
        let mut end = start + 1;
        while changed.peek().is_some_and(|&i| i <= end + 4) {
            end = changed.next().unwrap() + 1;
        }
        out[2] += 1;
        out.extend_from_slice(&(start as u16).to_be_bytes());
        out.extend_from_slice(&((end - start) as u16).to_be_bytes());
        out.extend_from_slice(&next[start..end]);
    }
    out
}

pub(super) fn packet_room(
    payer: &Address,
    ixs: &[Instruction],
    signatures: usize,
) -> Option<usize> {
    use crate::pool_tab::{zk_v1_config, SOLANA_V1_TX_MAX_BYTES};
    use solana_message::{v1::Message, Hash};
    let msg =
        Message::try_compile_with_config(payer, ixs, Hash::default(), zk_v1_config(None)).ok()?;
    SOLANA_V1_TX_MAX_BYTES.checked_sub(1 + msg.size() + 64 * signatures)
}

/// The caller must collect all listed signatures. A separate close is
/// sent only after the ordinary two-signer settlement has landed.
#[derive(Debug, PartialEq, Eq)]
pub enum Reclaim {
    Combined {
        packet: Vec<Instruction>,
        signers: [Address; 3],
    },
    Separate {
        close: Instruction,
        signers: [Address; 2],
    },
}

pub struct Walk {
    adapter: Address,
    cursor: Address,
    start: Option<Cursor>,
    pin: Checkpoint,
    pages: Vec<(Vec<Instruction>, Cursor)>,
}

impl Walk {
    /// Pass the cursor key as relay.result. Header lookup is by expected
    /// block number. Every page and the final fact are checked locally.
    /// Pass the resulting pin to the ordinary claim or refund planner
    /// and check the exact reservation before submitting any packet.
    pub fn plan(
        relay: &Relay,
        adapter: Address,
        spine: [u8; 32],
        tip: Checkpoint,
        height: u64,
        target: u64,
        budget: u8,
        transport: Transport,
        proof: &[u8],
        rent: impl FnOnce(usize) -> u64,
        header: impl FnMut(u64) -> Result<Vec<u8>, &'static str>,
    ) -> Result<Self, &'static str> {
        let count = height.checked_sub(target).ok_or("tip too early")?;
        if count == 0 || count > u64::from(budget.min(MAX_LINKS)) {
            return Err("ancestry budget");
        }
        Self::build(
            relay,
            adapter,
            Cursor::new(spine, tip),
            Some(rent(SIZE)),
            height,
            target,
            transport,
            proof,
            header,
        )
    }

    /// Re-plan only the unfinished suffix, even across a transport change.
    /// Before sending each packet, persist its predicted cursor from the
    /// checked local plan. Match it against a fresh, authenticated bank read.
    /// Never use the observed bytes as their own expected value. Check the
    /// reservation is still open separately, particularly after an absent
    /// cursor or lost terminal acknowledgement.
    pub fn resume(
        relay: &Relay,
        adapter: Address,
        expected: &Cursor,
        observed: (Address, Address, &[u8]),
        target: u64,
        remaining_budget: u8,
        transport: Transport,
        proof: &[u8],
        header: impl FnMut(u64) -> Result<Vec<u8>, &'static str>,
    ) -> Result<Self, &'static str> {
        let (address, owner, bytes) = observed;
        if address != relay.result
            || owner != adapter
            || Cursor::decode(bytes).as_ref() != Some(expected)
        {
            return Err("unconfirmed history cursor");
        }
        let count = expected.height.checked_sub(target).ok_or("past target")?;
        if count > u64::from(remaining_budget.min(MAX_LINKS)) {
            return Err("ancestry budget");
        }
        Self::build(
            relay,
            adapter,
            *expected,
            None,
            expected.height,
            target,
            transport,
            proof,
            header,
        )
    }

    fn build(
        relay: &Relay,
        adapter: Address,
        mut state: Cursor,
        create_rent: Option<u64>,
        height: u64,
        target: u64,
        transport: Transport,
        proof: &[u8],
        mut header: impl FnMut(u64) -> Result<Vec<u8>, &'static str>,
    ) -> Result<Self, &'static str> {
        let mut pages = Vec::new();
        let start = create_rent.is_none().then_some(state);
        let first = vec![
            ix_create_scan_evidence_account(
                &adapter,
                &relay.payer,
                &relay.result,
                create_rent.unwrap_or(0),
                SIZE,
            ),
            Instruction {
                program_id: adapter,
                accounts: vec![
                    AccountMeta::new_readonly(relay.checkpoint, false),
                    AccountMeta::new(relay.result, true),
                ],
                data: vec![7],
            },
        ];
        let continuation = vec![Instruction {
            program_id: adapter,
            accounts: vec![
                AccountMeta::new_readonly(relay.payer, true),
                AccountMeta::new(relay.result, true),
            ],
            data: vec![8],
        }];
        // v1 uses fixed-width instruction lengths. Only the first packet
        // allocates the cursor and includes the checkpoint. Both have two
        // signatures. Account for the version prefix outside Message::size.
        let capacity = |ixs: &[Instruction]| {
            packet_room(&relay.payer, ixs, 2).ok_or("cannot fit history packet")
        };
        let more_room = capacity(&continuation)?;
        let mut packet = if start.is_some() {
            continuation.clone()
        } else {
            first
        };
        let mut room = capacity(&packet)?;
        let mut previous = Vec::new();
        let mut in_page = 0;
        for n in (target..height).rev().map(|n| n + 1) {
            let h = header(n)?;
            if h.len() > more_room {
                return Err("header exceeds packet budget");
            }
            let compact = transport == Transport::Delta && h.len() <= 1024;
            let mut encoded = if compact {
                delta(&previous, &h)
            } else {
                h.clone()
            };
            let data = &packet.last().unwrap().data;
            if in_page != 0
                && (data.len() - 1 + encoded.len() > room
                    || in_page >= 32
                    || compact != (data[1] == 0))
            {
                pages.push((packet, state));
                packet = continuation.clone();
                room = more_room;
                in_page = 0;
                if compact {
                    encoded = delta(&[], &h);
                }
            }
            let data = &mut packet.last_mut().unwrap().data;
            if in_page == 0 && compact {
                data.push(0);
            }
            if data.len() - 1 + encoded.len() > room {
                return Err("header exceeds packet budget");
            }
            in_page += 1;
            state = state.advance_at(&h, n, None)?;
            data.extend_from_slice(&encoded);
            previous = h;
        }
        state.check_target(proof)?;
        if in_page != 0 {
            pages.push((packet, state));
        }
        Ok(Self {
            adapter,
            cursor: relay.result,
            start,
            pin: state.pin,
            pages,
        })
    }

    pub fn pin(&self) -> Checkpoint {
        self.pin
    }

    /// Plan the terminal evidence check against this walk's endpoint.
    /// The result signer must be distinct from the cursor signer.
    pub fn settlement(
        &self,
        payer: Address,
        result: Address,
        rent: u64,
    ) -> Result<(Checkpoint, Relay), &'static str> {
        if self.cursor == result || self.cursor == payer || result == payer {
            return Err("distinct payer, cursor and result required");
        }
        Ok((
            self.pin,
            Relay {
                payer,
                checkpoint: self.cursor,
                result,
                rent,
            },
        ))
    }

    /// Plan rent recovery from a locally generated final packet. Does
    /// not change the original plan. Skip to keep sharing the cursor.
    pub fn reclaim(
        &self,
        relay: &Relay,
        terminal: &[Instruction],
    ) -> Result<Reclaim, &'static str> {
        self.settlement(relay.payer, relay.result, relay.rent)?;
        if relay.checkpoint != self.cursor
            || terminal.last() != Some(&relay.close(self.adapter))
            || !terminal.iter().any(|ix| {
                ix.program_id == self.adapter
                    && matches!(ix.data.first(), Some(1 | 2 | 5 | 6))
                    && ix.accounts.first().map(|k| k.pubkey) == Some(self.cursor)
                    && ix.accounts.get(1).map(|k| k.pubkey) == Some(relay.result)
            })
        {
            return Err("different settlement plan");
        }
        let close = Relay {
            result: self.cursor,
            ..*relay
        }
        .close(self.adapter);
        let mut packet = terminal.to_vec();
        packet.push(close.clone());
        if packet_room(&relay.payer, &packet, 3).is_some() {
            Ok(Reclaim::Combined {
                packet,
                signers: [relay.payer, relay.result, self.cursor],
            })
        } else if packet_room(&relay.payer, terminal, 2).is_some() {
            Ok(Reclaim::Separate {
                close,
                signers: [relay.payer, self.cursor],
            })
        } else {
            Err("settlement exceeds packet budget")
        }
    }

    /// Pass None only for an unallocated account. After a lost reply,
    /// match the entire authenticated cursor against regenerated pages.
    pub fn remaining(
        &self,
        address: Address,
        observed: Option<(Address, &[u8])>,
    ) -> Result<&[(Vec<Instruction>, Cursor)], &'static str> {
        if address != self.cursor {
            return Err("wrong cursor");
        }
        let Some((owner, bytes)) = observed else {
            if self.start.is_some() {
                return Err("missing history cursor");
            }
            return Ok(&self.pages);
        };
        if owner != self.adapter {
            return Err("wrong cursor owner");
        }
        if self.start.is_some_and(|s| s.encode() == bytes) {
            return Ok(&self.pages);
        }
        let i = self
            .pages
            .iter()
            .position(|(_, c)| c.encode() == bytes)
            .ok_or("different history")?;
        Ok(&self.pages[i + 1..])
    }
}
