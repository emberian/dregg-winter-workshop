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
/// reads them. `account_proof` and `storage_proof` are the nodes `eth_getProof` gives, from the root down; where the account has no storage the second is empty, or the one node `0x80` of the empty trie.
/// A state without accounts has that node for its root too, and every word in it is zero.
pub fn storage_word(state: &Word, account: &[u8; 20], slot: &Word, account_proof: &[Vec<u8>], storage_proof: &[Vec<u8>]) -> Check<Word> {
    Account::open(state, account, account_proof)?.word(slot, storage_proof)
}

/// Reuse one authenticated account across storage queries in a single state.
/// Keep the unparsed fields private. Each operation validates just the field
/// it needs, as in the one-shot accessors.
pub struct Account<'a>(Option<&'a [u8]>);

impl<'a> Account<'a> {
    pub fn open(state: &Word, account: &[u8; 20], proof: &'a [Vec<u8>]) -> Check<Self> {
        if proof.len() > 65 {
            return Err("a proof longer than a path");
        }
        Ok(Self(lookup(*state, &keccak256_hash(account), &nodes(proof))?))
    }

    pub fn code_hash(&self) -> Check<Word> {
        let [_, _, _, code] = Item::parse(self.0.ok_or("no such account")?)?.fields()?;
        array(code.bytes()?)
    }

    pub fn word(&self, slot: &Word, storage_proof: &[Vec<u8>]) -> Check<Word> {
        /// Keccak-256 of the empty trie.
        const EMPTY: Word = [
            0x56, 0xe8, 0x1f, 0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48, 0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63,
            0xb4, 0x21,
        ];
        let nothing = |rest: &[Vec<u8>]| if rest.is_empty() { Ok([0; 32]) } else { Err("a proof of a storage that is not there") };
        if storage_proof.len() > 65 {
            return Err("a proof longer than a path");
        }
        let Some(leaf) = self.0 else {
            return nothing(storage_proof);
        };
        let [_, _, storage, _] = Item::parse(leaf)?.fields()?;
        let storage: Word = array(storage.bytes()?)?;
        if storage == EMPTY {
            return nothing(if matches!(storage_proof, [n] if n[..] == [0x80]) { &[] } else { storage_proof });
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
}

/// The hash of the code of `account` under the state root `state`, by the nodes `eth_getProof` gives. An account that is not there has none.
pub fn code_hash(state: &Word, account: &[u8; 20], proof: &[Vec<u8>]) -> Check<Word> {
    Account::open(state, account, proof)?.code_hash()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unhex(s: &str) -> Word {
        core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
    }

    /// An RLP string or list of `body`, which has 56 to 255 bytes.
    fn long(list: bool, body: &[u8]) -> Vec<u8> {
        [&[if list { 0xf8 } else { 0xb8 }, body.len() as u8][..], body].concat()
    }

    /// Lean `Solana.MarketAccount.evmKeccak_known`, `emptyTrieRoot_known`.
    #[test]
    fn keccak_known_answers() {
        assert_eq!(keccak256_hash(&[]), unhex("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"));
        assert_eq!(keccak256_hash(b"abc"), unhex("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"));
        assert_eq!(keccak256_hash(&[0x80]), unhex("56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421"));
    }

    /// Lean `Trie.empty_absent`, `Evm.MarketEvidence.empty_state_word`.
    #[test]
    fn a_state_without_accounts_reads_zero() {
        let empty = keccak256_hash(&[0x80]);
        let (account, slot, node) = ([7; 20], [9; 32], [0x80].to_vec());
        assert_eq!(storage_word(&empty, &account, &slot, &[node.clone()], &[]), Ok([0; 32]));
        // No node, a node too many, a storage under an account that is not there, another node, and another root.
        assert!(storage_word(&empty, &account, &slot, &[], &[]).is_err());
        assert!(storage_word(&empty, &account, &slot, &[node.clone(), node.clone()], &[]).is_err());
        assert!(storage_word(&empty, &account, &slot, &[node.clone()], &[node.clone()]).is_err());
        assert!(storage_word(&empty, &account, &slot, &[[0x81, 0x80].to_vec()], &[]).is_err());
        assert!(storage_word(&keccak256_hash(&[]), &account, &slot, &[node], &[]).is_err());
    }

    /// Lean `Solana.MarketAccount.evmStorage_no_storage`: a state of one account, whose storage root is that of the empty trie.
    #[test]
    fn an_account_without_storage_reads_zero() {
        let empty = keccak256_hash(&[0x80]);
        let (account, slot) = ([7; 20], [9; 32]);
        // Nonce 1, no balance, no storage, some code.
        let record = long(true, &[&[1, 0x80, 0xa0][..], &empty, &[0xa0], &[5; 32]].concat());
        // A leaf at the whole key: the flag of a leaf with an even path, then the key.
        let path = [&[0xa1, 0x20][..], &keccak256_hash(&account)].concat();
        let leaf = long(true, &[path, long(false, &record)].concat());
        let state = keccak256_hash(&leaf);
        let node = [0x80].to_vec();
        for storage in [&[][..], &[node.clone()]] {
            assert_eq!(storage_word(&state, &account, &slot, &[leaf.clone()], storage), Ok([0; 32]));
        }
        // Two nodes of the empty trie, and a node that is not it.
        assert!(storage_word(&state, &account, &slot, &[leaf.clone()], &[node.clone(), node.clone()]).is_err());
        assert!(storage_word(&state, &account, &slot, &[leaf.clone()], &[[0xc0].to_vec()]).is_err());
        // Another account is not in that state, and has no storage to show.
        assert_eq!(storage_word(&state, &[8; 20], &slot, &[leaf.clone()], &[]), Ok([0; 32]));
        assert!(storage_word(&state, &[8; 20], &slot, &[leaf], &[node]).is_err());
    }
}
