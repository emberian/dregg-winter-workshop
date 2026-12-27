// SPDX-License-Identifier: AGPL-3.0-or-later
//! The host and the browser read exactly the same accounts, trees and item tape.
//! The browser needs no step book, witness generator or proving runtime.
#![allow(dead_code)]

use dsig_solana_wire::ledger_run::{Dg as Root, chain_from, wide};
type Digest = [u8; 50];
const NATIVE: u64 = 0;
fn chain(l: &[Root]) -> Root {
    chain_from(ZERO, l)
}
use dsig_solana_wire::ledger_run::{ZERO, compress, home_of};

type Asset = u64;
type Balances = Vec<(Asset, i128)>;
const DEPTH: usize = dsig_solana_wire::places::LEVELS;
const LIMIT: u64 = 1 << 62;

fn h(a: Root, b: Root) -> Root {
    compress(&a, &b)
}

#[derive(Debug)]
pub enum StepError {
    Shape(&'static str),
    Place,
    NoAccount,
}

#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/accounts.rs"]
mod accounts;
pub use accounts::{Account, VkAccount, bump, net};
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/step/state.rs"]
mod state;
#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/step/encoding.rs"]
mod encoding;
#[allow(unused_imports)]
pub use state::{Ledger, l1_asset};
use state::narrow;

#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/step/replay.rs"]
mod replay;
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/step/tree.rs"]
mod tree;

#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/stripes.rs"]
pub mod stripes;

/// The wallet verified the header signatures. Recheck every addressed row,
/// replay each transition and compare the final root and inbox independently.
pub fn replay_job(job: &[u8]) -> Result<Vec<u8>, String> {
    use dsig_solana_wire::bridge_vault::Header;
    fn take<'a, const N: usize>(b: &mut &'a [u8]) -> Result<&'a [u8; N], String> {
        let (a, rest) = b.split_first_chunk().ok_or("truncated frozen job")?;
        *b = rest;
        Ok(a)
    }
    fn frame<'a>(b: &mut &'a [u8]) -> Result<&'a [u8], String> {
        let n = u32::from_le_bytes(*take(b)?) as usize;
        let (a, rest) = b.split_at_checked(n).ok_or("truncated frozen frame")?;
        *b = rest;
        Ok(a)
    }
    let mut b = job.strip_prefix(b"SSQZODA1").ok_or("not a frozen replay job")?;
    let root = take::<32>(&mut b)?;
    let inbox = u64::from_le_bytes(*take(&mut b)?);
    let account = take::<32>(&mut b)?;
    let mut ledger = Ledger::from_snapshot_bytes(frame(&mut b)?).ok_or("invalid genesis")?;
    let mut tapes = Vec::new();
    while !b.is_empty() {
        let h = Header::from_bytes(take(&mut b)?);
        if h.prev_state != ledger.commitment() || h.seq != tapes.len() as u64 {
            return Err("discontinuous replay".into());
        }
        let mut rows = stripes::Collector::new(&h.zoda);
        for _ in 0..u32::from_le_bytes(*take(&mut b)?) {
            rows.take(frame(&mut b)?);
        }
        let data = rows.finish().map_err(|e| format!("batch {}: {e:?}", h.seq))?;
        ledger.replay(&data).map_err(|e| format!("batch {}: {e:?}", h.seq))?;
        if h.post_state != ledger.commitment() || h.inbox != ledger.inbox {
            return Err(format!("batch {} leaves another state", h.seq));
        }
        tapes.push(data);
    }
    if &ledger.commitment()[..32] != root || ledger.inbox != inbox {
        return Err("the replay differs from the frozen vault".into());
    }
    let opening = ledger
        .escape(&dsig_solana_wire::claim_run::dg(account), 0)
        .ok_or("no account at the frozen root")?;
    let mut out = Vec::new();
    for v in std::iter::once(opening).chain(tapes) {
        out.extend((v.len() as u32).to_le_bytes());
        out.extend(v);
    }
    Ok(out)
}
