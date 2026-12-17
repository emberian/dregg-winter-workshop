//! Public finalized identifiers and local freeze observations from a stopped Agave ledger.
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Hash = [u8; 32];
pub struct Log {
    pub blocks: BTreeMap<u64, Hash>,
    pub freezes: BTreeMap<u64, (Hash, Hash)>,
}

pub fn b58(s: &str) -> Result<Hash> {
    bs58::decode(s)
        .into_vec()?
        .try_into()
        .map_err(|_| "expected 32 bytes".into())
}

impl Log {
    pub fn parse(text: &str) -> Result<Self> {
        let mut blocks = BTreeMap::new();
        let mut freezes = BTreeMap::new();
        for line in text.lines() {
            if let Some((_, rest)) = line.split_once("Finalized Block { slot: ") {
                let (slot, tail) = rest
                    .split_once(", block_id: BlockId(")
                    .ok_or("finalized slot")?;
                let id = b58(tail.split_once(')').ok_or("finalized id")?.0)?;
                if blocks.insert(slot.parse()?, id).is_some_and(|v| v != id) {
                    return Err("conflicting finalized block".into());
                }
            }
            if let Some((_, rest)) = line.split_once("bank frozen: ") {
                let (slot, rest) = rest.split_once(" hash: ").ok_or("frozen slot")?;
                let (bank, rest) = rest.split_once(" signature_count: ").ok_or("frozen hash")?;
                let tick = rest
                    .split_once(" last_blockhash: ")
                    .ok_or("frozen tick")?
                    .1
                    .split_whitespace()
                    .next()
                    .ok_or("missing tick")?;
                let pair = (b58(bank)?, b58(tick)?);
                if freezes
                    .insert(slot.parse()?, pair)
                    .is_some_and(|v| v != pair)
                {
                    return Err("conflicting freeze".into());
                }
            }
        }
        Ok(Self { blocks, freezes })
    }
}
