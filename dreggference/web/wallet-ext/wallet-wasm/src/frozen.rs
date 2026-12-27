// SPDX-License-Identifier: AGPL-3.0-or-later
//! The host and the browser read exactly the same accounts, trees and item tape.
//! The browser needs no step book, witness generator or proving runtime.
#![allow(dead_code)]

use crate::engine::step::{Root, chain, wide};
use crate::engine::{Digest, NATIVE};
use dsig_solana_wire::ledger_run::{ZERO, compress, home_of};
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};
use tree::{Map, Record, Way};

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

include!("../../../../../panzk/crates/panzk-zkvm/src/solana_squared/accounts.rs");
include!("../../../../../panzk/crates/panzk-zkvm/src/solana_squared/step/state.rs");

#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/step/replay.rs"]
mod replay;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/step/tree.rs"]
mod tree;

use crate::json::{Bytes, Hex, Num};
use crate::light::{Reader, Row, certified_stripes, entry};
use dsig_solana_wire::keccak::HostKeccak256;

#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/stripes.rs"]
pub mod stripes;

record! {
    /// The opening is in the same format as VerifyAccount. The tapes include
    /// encrypted note records and public history for the local note prover.
    pub struct FrozenPage {
        pub state_root: Hex<32>,
        pub opening: Bytes,
        pub tapes: Vec<Row>,
    }
}

/// The blob holds the L1 vault bytes, genesis snapshot and one group per
/// settled batch. Strings of bytes are prefixed by a LE32 size. A group
/// starts with a LE32 count, followed by that many framed HTTP replies.
pub fn reconstruct_escape_from_zoda_stripes(pins: &crate::intent::Pins, account: &[u8; 32], blob: &[u8]) -> Result<FrozenPage, String> {
    let mut input = Reader(blob);
    let raw = input.frame().ok_or("missing vault")?;
    crate::custody::head(pins, raw, None)?;
    let v = dsig_solana_wire::bridge_vault::VaultV3::from_bytes(raw).ok_or("invalid vault")?;
    let anchor = entry(&pins.anchor.as_ref().ok_or("missing committee anchor")?.0)?;
    if !v.frozen || Some(anchor.instance) != pins.vault.as_ref().map(|p| p.0) {
        return Err("expected a frozen vault of the pinned committee".into());
    }
    let mut ledger = Ledger::from_snapshot_bytes(input.frame().ok_or("missing genesis")?).ok_or("invalid genesis")?;
    let mut trail = [0; 32];
    let mut tapes = vec![];
    for seq in 0..v.batch_seq {
        let mut group = None;
        let prev = ledger.commitment();
        for _ in 0..input.length().ok_or("missing seat count")? {
            let b = input.frame().ok_or("truncated seat response")?;
            let Some((h, packet)) = certified_stripes(&anchor, seq, &prev, &trail, b) else {
                continue;
            };
            let (header, rows) = group.get_or_insert_with(|| (h, stripes::Collector::new(&h.zoda)));
            if *header == h {
                rows.take(packet);
            }
        }
        let (h, rows) = group.ok_or_else(|| format!("no certified header for {seq}"))?;
        let data = rows.finish().map_err(|e| format!("batch {seq}: {e:?}"))?;
        ledger.replay(&data).map_err(|e| format!("batch {seq}: {e:?}"))?;
        if h.post_state != ledger.commitment() || h.inbox != ledger.inbox {
            return Err(format!("batch {seq} leaves another state"));
        }
        trail = h.leaves(&HostKeccak256);
        tapes.push(Row {
            seq: Num(seq),
            data_hex: Bytes(data),
        });
    }
    if !input.0.is_empty() || ledger.commitment()[..32] != v.state_root || ledger.inbox != v.consumed_seq {
        return Err("the replay differs from the frozen vault".into());
    }
    let opening = ledger
        .escape(&dsig_solana_wire::claim_run::dg(account), 0)
        .ok_or("no account at the frozen root")?;
    Ok(FrozenPage {
        state_root: Hex(v.state_root),
        opening: Bytes(opening),
        tapes,
    })
}
