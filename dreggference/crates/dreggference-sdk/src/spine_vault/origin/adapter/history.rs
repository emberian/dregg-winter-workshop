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

pub struct Walk {
    adapter: Address,
    cursor: Address,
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
        mut header: impl FnMut(u64) -> Result<Vec<u8>, &'static str>,
    ) -> Result<Self, &'static str> {
        let count = height.checked_sub(target).ok_or("tip too early")?;
        if count == 0 || count > u64::from(budget.min(MAX_LINKS)) {
            return Err("ancestry budget");
        }
        let mut pages = Vec::new();
        let mut page = vec![7];
        let mut state = Cursor::new(spine, tip);
        let mut create = Some(ix_create_scan_evidence_account(
            &adapter,
            &relay.payer,
            &relay.result,
            rent(SIZE),
            SIZE,
        ));
        let mut flush = |page: &mut Vec<u8>, state: Cursor| {
            let start = create.is_some();
            let mut packet = Vec::from_iter(create.take());
            packet.push(Instruction {
                program_id: adapter,
                accounts: vec![
                    AccountMeta::new_readonly(
                        if start { relay.checkpoint } else { relay.payer },
                        !start,
                    ),
                    AccountMeta::new(relay.result, true),
                ],
                data: std::mem::replace(page, vec![8]),
            });
            pages.push((packet, state));
        };
        let mut previous = Vec::new();
        let mut in_page = 0;
        for n in (target + 1..=height).rev() {
            let h = header(n)?;
            if h.len() > 3600 {
                return Err("header exceeds packet budget");
            }
            let compact = transport == Transport::Delta && h.len() <= 1024;
            let mut encoded = if compact {
                delta(&previous, &h)
            } else {
                h.clone()
            };
            if in_page != 0
                && (page.len() + encoded.len() > 3601 || in_page >= 32 || compact != (page[1] == 0))
            {
                flush(&mut page, state);
                in_page = 0;
                if compact {
                    encoded = delta(&[], &h);
                }
            }
            if in_page == 0 && compact {
                page.push(0);
            }
            in_page += 1;
            state = state.advance_at(&h, n, None)?;
            page.extend_from_slice(&encoded);
            previous = h;
        }
        state.check_target(proof)?;
        flush(&mut page, state);
        Ok(Self {
            adapter,
            cursor: relay.result,
            pages,
        })
    }

    pub fn pin(&self) -> Checkpoint {
        self.pages.last().unwrap().1.pin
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
            return Ok(&self.pages);
        };
        if owner != self.adapter {
            return Err("wrong cursor owner");
        }
        let i = self
            .pages
            .iter()
            .position(|(_, c)| c.encode() == bytes)
            .ok_or("different history")?;
        Ok(&self.pages[i + 1..])
    }
}
