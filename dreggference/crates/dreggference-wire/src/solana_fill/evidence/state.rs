// SPDX-License-Identifier: AGPL-3.0-or-later
//! A storage word of an Ethereum contract under a block's state root (Lean `Finality.Trie.lookup`, `Dreggference.Evm.MarketEvidence`).
//! The caller has the block's hash from a receiver of Ethereum's finality, such as the head account of the fill adapter.
use super::*;

/// What a block's header says that a reader of its state needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Header {
    pub parent: Word,
    pub state: Word,
    pub number: u64,
    pub timestamp: u64,
}

/// Read the header with the hash `hash`.
pub fn header(raw: &[u8], hash: &Word) -> Check<Header> {
    if keccak256_hash(raw) != *hash {
        return Err("untrusted header");
    }
    let h = Item::parse(raw)?.items(32)?;
    let field = |i: usize| h.get(i).ok_or("short header").and_then(|x| x.bytes());
    Ok(Header { parent: array(field(0)?)?, state: array(field(3)?)?, number: integer(field(8)?)?, timestamp: integer(field(11)?)? })
}

/// The nodes of a proof, each a byte string.
fn nodes<'a>(proof: &'a [Vec<u8>]) -> Vec<Item<'a>> {
    proof.iter().map(|n| Item { list: false, body: n, raw: n }).collect()
}

/// The word at `slot` in the storage of `account` under the state root `state`, big-endian. An account that is not there, and a slot nobody wrote, have zero, as the machine
/// reads them. `account_proof` and `storage_proof` are the nodes `eth_getProof` gives, from the root down; the second is empty where the account has no storage.
pub fn storage_word(state: &Word, account: &[u8; 20], slot: &Word, account_proof: &[Vec<u8>], storage_proof: &[Vec<u8>]) -> Check<Word> {
    /// Keccak-256 of the empty trie.
    const EMPTY: Word = [
        0x56, 0xe8, 0x1f, 0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48, 0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63,
        0xb4, 0x21,
    ];
    let nothing = |rest: &[Vec<u8>]| if rest.is_empty() { Ok([0; 32]) } else { Err("a proof of a storage that is not there") };
    if account_proof.len() > 65 || storage_proof.len() > 65 {
        return Err("a proof longer than a path");
    }
    let Some(leaf) = lookup(*state, &keccak256_hash(account), &nodes(account_proof))? else {
        return nothing(storage_proof);
    };
    let [_, _, storage, _] = Item::parse(leaf)?.fields()?;
    let storage: Word = array(storage.bytes()?)?;
    if storage == EMPTY {
        return nothing(storage_proof);
    }
    let Some(value) = lookup(storage, &keccak256_hash(slot), &nodes(storage_proof))? else {
        return Ok([0; 32]);
    };
    // A word is the number without its leading zeros.
    let n = Item::parse(value)?.bytes()?;
    if n.is_empty() || n.len() > 32 || n[0] == 0 {
        return Err("a storage word");
    }
    let mut word = [0; 32];
    word[32 - n.len()..].copy_from_slice(n);
    Ok(word)
}
