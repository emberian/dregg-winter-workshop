// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional second check at the wallet's local gateway. The wallet supplies
//! its own consecutive anchors, exported with Slots::write after receiving
//! SlotReceipts (`slot-receipt stream --export-account-proof <dir> --account SLOT:KEY` writes them and
//! the proofs beside them). The answering node never supplies a trust root.
//!
//! Live accounts open against the last slot that wrote them, with a silence
//! proof through every subsequent slot up to the same tip. Closed positions
//! still depend on the read quorum. All reads here are local and bounded.

use std::io::Read as _;
use std::path::{Path, PathBuf};

use dsig_solana_wire::bridge_vault as v;
use panzk_zkvm::solana_slot::account_proof::{AccountInfoProof, SilenceProof};
use panzk_zkvm::solana_squared::market_evidence::Slots;
use serde_json::Value;
use solana_address::Address;

pub(super) struct Pins {
    file: PathBuf,
    directory: PathBuf,
    program: [u8; 32],
}

/// Bound both bytes and work even when many accounts have not changed for a while.
struct Budget {
    files: usize,
    bytes: usize,
}

impl Budget {
    fn read(&mut self, path: &Path) -> Result<Vec<u8>, String> {
        self.files = self.files.checked_sub(1).ok_or("too many slot proofs for one snapshot")?;
        let mut bytes = Vec::new();
        std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?
            .take(self.bytes as u64 + 1).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
        self.bytes = self.bytes.checked_sub(bytes.len()).ok_or("slot proofs exceed the snapshot budget")?;
        Ok(bytes)
    }
}

impl Pins {
    pub(super) fn open(file: &Path, program: [u8; 32]) -> Result<Self, String> {
        let pins = Self { file: file.into(), directory: file.parent().ok_or("missing slot proof directory")?.into(), program };
        pins.slots()?;
        Ok(pins)
    }

    /// The receiver adds slots while the gateway runs, so each snapshot is checked against the export as it is then.
    fn slots(&self) -> Result<Slots, String> {
        let bytes = Budget { files: 1, bytes: 8 << 20 }.read(&self.file)?;
        let mut rest = bytes.as_slice();
        Slots::read(&mut rest).filter(|s| rest.is_empty() && s.span().is_some() && s.iter().count() <= crate::chains::MOST_SLOTS)
            .ok_or_else(|| "expected consecutive locally verified slot anchors".into())
    }

    fn account(&self, slots: &Slots, budget: &mut Budget, key: [u8; 32], data: &[u8]) -> Result<(), String> {
        let name = hex::encode(key);
        let proof = AccountInfoProof::from_bytes(&budget.read(&self.directory.join(format!("{name}.acctproof")))?)?;
        let mut chain = slots.iter().skip_while(|a| a.slot < proof.slot);
        let anchor = chain.next().filter(|a| a.slot == proof.slot).ok_or("account proof outside the received slots")?;
        let a = proof.verify(anchor)?;
        if a.pubkey != key || a.owner != self.program || a.executable || a.data != data {
            return Err("account differs from the one opened under the wallet's slot receipt".into());
        }
        for later in chain {
            let file = self.directory.join(format!("{name}.{}.silence", later.slot));
            let silent = SilenceProof::from_bytes(&budget.read(&file)?)?;
            if silent.address != key { return Err("silence proof for another address".into()) }
            silent.verify(later)?;
        }
        Ok(())
    }

    /// Only after verifying the quorum, canonical ranges and row encodings.
    pub(super) fn check(&self, vault: &[u8; 32], value: &Value) -> Result<(), String> {
        let slots = self.slots()?;
        let mut budget = Budget { files: 1024, bytes: 64 << 20 };
        let decode = |v: &Value| hex::decode(v.as_str().ok_or("missing snapshot data")?).map_err(|e| e.to_string());
        let data = decode(&value["vault_hex"])?;
        self.account(&slots, &mut budget, *vault, &data)?;
        let out = if data.len() == v::VAULT_V3_LEN { v::OUTBOX_V3_SEED } else { v::BATCH_SEED };
        for (field, seed) in [("inbox", v::INBOX_V3_SEED), ("records", out)] {
            for r in value[field].as_array().ok_or("missing snapshot records")? {
                let n: u64 = r["seq"].as_str().and_then(|s| s.parse().ok()).ok_or("missing record index")?;
                let key = Address::find_program_address(&[seed, vault, &n.to_le_bytes()], &self.program.into()).0;
                self.account(&slots, &mut budget, key.to_bytes(), &decode(&r["data_hex"])?)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::canonical_markets::fixtures::Solana;
    use panzk_zkvm::solana_squared::market_evidence::Shown;
    use panzk_zkvm::solana_squared::market_rule::Feed;
    use serde_json::json;

    #[test]
    fn a_snapshot_is_the_accounts_of_the_wallets_own_slots() {
        let (vault, was, now) = ([0x77; 32], vec![1; 48], vec![2; 48]);
        let mut chain = Solana::new(9);
        chain.slot(100, &[(vault, was.clone())]);
        chain.slot(101, &[]);
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        let name = hex::encode(vault);
        // What the receiver exports when `wrote` is the last slot that wrote the vault and `tip` the last it has.
        let export = |chain: &mut Solana, wrote: u64, tip: u64| {
            let mut anchors = vec![];
            chain.followed().write(&mut anchors);
            std::fs::write(at("slots.anchors"), anchors).unwrap();
            let feed = Feed::Solana { chain: [1; 32], address: vault, offset: 0 };
            let Shown::Solana { wrote, silent, .. } = chain.shows(&feed, wrote, tip).unwrap() else { unreachable!() };
            std::fs::write(at(&format!("{name}.acctproof")), wrote.to_bytes()).unwrap();
            for s in silent {
                std::fs::write(at(&format!("{name}.{}.silence", s.slot)), s.to_bytes()).unwrap();
            }
        };
        let of = |data: &[u8]| json!({ "vault_hex": hex::encode(data), "inbox": [], "records": [] });

        export(&mut chain, 100, 101);
        let pins = Pins::open(&at("slots.anchors"), [0x11; 32]).unwrap();
        pins.check(&vault, &of(&was)).unwrap();
        assert!(pins.check(&vault, &of(&now)).unwrap_err().contains("differs"));
        assert!(pins.check(&[0x78; 32], &of(&was)).is_err());
        assert!(Pins::open(&at("slots.anchors"), [0x12; 32]).unwrap().check(&vault, &of(&was)).unwrap_err().contains("differs"));

        // A slot that wrote the vault again. Without its silence the old state is not the tip's, and a silence of another slot does not stand in for it.
        chain.slot(102, &[(vault, now.clone())]);
        let mut anchors = vec![];
        chain.followed().write(&mut anchors);
        std::fs::write(at("slots.anchors"), anchors).unwrap();
        assert!(pins.check(&vault, &of(&was)).unwrap_err().contains("102.silence"));
        std::fs::copy(at(&format!("{name}.101.silence")), at(&format!("{name}.102.silence"))).unwrap();
        assert!(pins.check(&vault, &of(&was)).is_err());

        // The same gateway takes the new state once the receiver has exported it.
        export(&mut chain, 102, 102);
        pins.check(&vault, &of(&now)).unwrap();
        assert!(pins.check(&vault, &of(&was)).is_err());
    }
}
