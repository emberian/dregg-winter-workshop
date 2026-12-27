// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consume slot-receipt stream output from an independently held parent.
//! An .anchor file cannot select the bank the receiver authenticates.
use std::fs;
use std::path::{Path, PathBuf};

use panzk_zkvm::solana_slot::{Capture, Standard128, stream::WarmChainReceiver};
use panzk_zkvm::solana_squared::market_evidence::Slots;
use serde::Deserialize;

use super::Word;
use crate::chains::MOST_SLOTS;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Checkpoint {
    genesis: Word,
    capture_root: PathBuf,
    first_slot: u64,
    carrier: u64,
    directory: PathBuf,
}

pub(super) struct Stream {
    pub directory: PathBuf,
    next: u64,
    receiver: WarmChainReceiver<Standard128>,
}

impl Stream {
    pub fn open(path: &Path, genesis: Word) -> Result<Self, String> {
        let cfg: Checkpoint = serde_json::from_slice(&fs::read(path).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        if cfg.genesis != genesis || cfg.first_slot == 0 {
            return Err("receipt checkpoint does not name this cluster and first slot".into());
        }
        let cap = Capture { root: cfg.capture_root, slot: cfg.first_slot, carrier: cfg.carrier, bank_dirs: String::new() };
        let ranks = cap.ranks()?;
        let version = cap.certificate(cap.carrier, ranks)?.shred_version;
        let receiver = WarmChainReceiver::new(cap.held(version.into())?, ranks);
        Ok(Self { directory: cfg.directory, next: cap.slot, receiver })
    }

    pub fn tick(&mut self, slots: &mut Slots) -> Result<bool, String> {
        let path = self.directory.join(format!("slot-{}.slotrcp2", self.next));
        if !path.try_exists().map_err(|e| e.to_string())? { return Ok(false) }
        if fs::metadata(&path).map_err(|e| e.to_string())?.len() > 64 << 20 {
            return Err("slot receipt exceeds 64 MiB".into());
        }
        let bytes = fs::read(&path).map_err(|e| e.to_string())?;
        let next = self.next.checked_add(1).ok_or("last slot")?;
        let (_, _, _, _, anchor) = self.receiver.receive_next_slot(self.next, &bytes)?;
        if slots.iter().count() == MOST_SLOTS {
            let mut window = Slots::default();
            for old in slots.iter().skip(MOST_SLOTS / 2) { window.push(old.clone())?; }
            *slots = window;
        }
        slots.push(anchor)?;
        self.next = next;
        // The receiver uses the last slot to check succession.
        if self.receiver.verified_slots.len() > 1 { self.receiver.verified_slots.remove(0); }
        Ok(true)
    }
}
