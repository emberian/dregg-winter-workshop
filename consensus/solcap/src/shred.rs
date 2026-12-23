//! Merkle shreds, as Agave lays them out (`ledger/src/shred.rs`, `shred/merkle.rs`).
//!
//! Common header (83 bytes): leader signature over the erasure batch's Merkle root (64),
//! variant (1), slot (8), index (4), shred version (2), FEC set index (4). A data shred adds
//! parent offset (2), flags (1) and size (2): `size` counts the bytes of the payload in use,
//! headers included, so the shred's ledger data is `payload[88..size]`. Every variant in use
//! is chained: `0x9?` data, `0xb?` data whose last batch is re-signed by retransmitters,
//! `0x6?`/`0x7?` coding; the low nibble is the Merkle proof's length.

pub const DATA_HEADERS: usize = 88;
pub const DATA_PAYLOAD: usize = 1203;
const DATA_COMPLETE: u8 = 0b0100_0000;
const LAST_IN_SLOT: u8 = 0b1100_0000;
/// Hash prefixes of the shred Merkle tree (`shred/merkle_tree.rs`).
const LEAF: &[u8] = b"\x00SOLANA_MERKLE_SHREDS_LEAF";
const NODE: &[u8] = b"\x01SOLANA_MERKLE_SHREDS_NODE";
const PROOF_ENTRY: usize = 20;

#[derive(Clone, Debug)]
pub struct Shred {
    pub payload: Vec<u8>,
    pub variant: u8,
    pub slot: u64,
    pub index: u32,
    pub version: u16,
    pub fec_set_index: u32,
}

fn le<const N: usize>(b: &[u8], at: usize) -> [u8; N] {
    b[at..at + N].try_into().unwrap()
}

impl Shred {
    pub fn parse(payload: Vec<u8>) -> Result<Shred, String> {
        if payload.len() < DATA_HEADERS {
            return Err(format!("{} bytes is shorter than a shred header", payload.len()));
        }
        let variant = payload[64];
        Ok(Shred {
            variant,
            slot: u64::from_le_bytes(le(&payload, 65)),
            index: u32::from_le_bytes(le(&payload, 73)),
            version: u16::from_le_bytes(le(&payload, 77)),
            fec_set_index: u32::from_le_bytes(le(&payload, 79)),
            payload,
        })
    }

    pub fn is_data(&self) -> bool {
        matches!(self.variant & 0xF0, 0x90 | 0xb0) && self.payload.len() == DATA_PAYLOAD
    }
    fn proof_size(&self) -> usize {
        (self.variant & 0x0F) as usize
    }
    fn resigned(&self) -> bool {
        self.variant & 0xF0 == 0xb0
    }
    pub fn parent_offset(&self) -> u16 {
        u16::from_le_bytes(le(&self.payload, 83))
    }
    pub fn flags(&self) -> u8 {
        self.payload[85]
    }
    pub fn data_complete(&self) -> bool {
        self.flags() & DATA_COMPLETE == DATA_COMPLETE
    }
    pub fn last_in_slot(&self) -> bool {
        self.flags() & LAST_IN_SLOT == LAST_IN_SLOT
    }
    /// The ledger bytes this shred carries.
    pub fn data(&self) -> Result<&[u8], String> {
        let size = u16::from_le_bytes(le(&self.payload, 86)) as usize;
        if size < DATA_HEADERS || size > self.body_end() {
            return Err(format!("shred {} of slot {}: size {size} out of range", self.index, self.slot));
        }
        Ok(&self.payload[DATA_HEADERS..size])
    }

    /// End of the erasure-coded part: the chained Merkle root, the proof and (when re-signed)
    /// the retransmitter signature follow it.
    fn body_end(&self) -> usize {
        DATA_PAYLOAD - 32 - PROOF_ENTRY * self.proof_size() - if self.resigned() { 64 } else { 0 }
    }

    /// The Merkle root of the shred's erasure batch: the leaf is the hash of everything after
    /// the signature up to the proof (the body and the chained root), and the proof climbs from
    /// the shred's position in the batch, data shreds first.
    pub fn merkle_root(&self) -> Result<[u8; 32], String> {
        use sha2::{Digest, Sha256};
        if !self.is_data() {
            return Err(format!("shred {} of slot {}: not a whole chained data shred", self.index, self.slot));
        }
        let proof_at = self.body_end() + 32;
        let leaf: [u8; 32] = Sha256::new().chain_update(LEAF).chain_update(&self.payload[64..proof_at]).finalize().into();
        let mut node = leaf;
        let mut pos = self
            .index
            .checked_sub(self.fec_set_index)
            .ok_or_else(|| format!("shred {} lies before its FEC set {}", self.index, self.fec_set_index))?
            as usize;
        for k in 0..self.proof_size() {
            let sib = &self.payload[proof_at + k * PROOF_ENTRY..proof_at + (k + 1) * PROOF_ENTRY];
            let mut h = Sha256::new().chain_update(NODE);
            if pos % 2 == 0 {
                h.update(&node[..PROOF_ENTRY]);
                h.update(sib);
            } else {
                h.update(sib);
                h.update(&node[..PROOF_ENTRY]);
            }
            node = h.finalize().into();
            pos /= 2;
        }
        if pos != 0 {
            return Err(format!("shred {} of slot {}: proof too short for its position", self.index, self.slot));
        }
        Ok(node)
    }

    /// The shred as an opening reads it (`consensus/src/footer.rs` `packet_root`, Lean
    /// `Solana.AlpenglowBlock.Packet`): the 24 header bytes after the leader signature, the
    /// ledger bytes, and the chained root with the six proof entries. The data region after the
    /// ledger bytes must be zero, since the reader restores it as padding.
    pub fn opening(&self) -> Result<[Vec<u8>; 3], String> {
        if !self.is_data() || self.proof_size() != 6 {
            return Err(format!("shred {} of slot {}: not a data shred of a 32+32 batch", self.index, self.slot));
        }
        let (size, end) = (DATA_HEADERS + self.data()?.len(), self.body_end());
        if self.payload[size..end].iter().any(|&b| b != 0) {
            return Err(format!("shred {} of slot {}: nonzero bytes after its data", self.index, self.slot));
        }
        Ok([
            self.payload[64..DATA_HEADERS].to_vec(),
            self.payload[DATA_HEADERS..size].to_vec(),
            self.payload[end..end + 32 + PROOF_ENTRY * 6].to_vec(),
        ])
    }

    /// The Merkle root of the previous erasure batch, which this shred carries.
    pub fn chained_root(&self) -> [u8; 32] {
        let at = self.body_end();
        self.payload[at..at + 32].try_into().unwrap()
    }

    /// The leader's signature over the batch root verifies under `leader`.
    pub fn verify(&self, leader: &[u8; 32]) -> Result<(), String> {
        use ed25519_dalek::{Signature, Verifier, VerifyingKey};
        let root = self.merkle_root()?;
        let vk = VerifyingKey::from_bytes(leader).map_err(|e| e.to_string())?;
        let sig = Signature::from_bytes(self.payload[..64].try_into().unwrap());
        vk.verify(&root, &sig).map_err(|_| format!("shred {} of slot {}: leader signature does not verify", self.index, self.slot))
    }
}
