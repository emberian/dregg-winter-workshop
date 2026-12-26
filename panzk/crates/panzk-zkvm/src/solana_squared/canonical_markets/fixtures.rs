// SPDX-License-Identifier: AGPL-3.0-or-later
//! States of chains made up for a test, with the evidence of them that a receiver takes: every hash, trie, header and opening is what [`super::super::market_evidence`] checks of a real one. What is
//! made up is what a receiver has by following a chain, a final header of Ethereum and a slot's anchor of Solana, for nobody has proofs of those for a chain that never was.
//!
//! [`Tries`] walks the nodes of recorded blocks of Ethereum's mainnet too.

use dsig_binfield::{BinPcsParams, BinTarget, BinTranscript, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::layout::Layout;
use dsig_slab::slab::SlabProver;
use dsig_slab::slab_circuit::CommittedSlabTable;
use dsig_slab::wiring::Wiring;

pub use super::tries::{Ethereum, Tries, items, keccak, text};
use crate::solana_slot::account_proof::{AccountInfoProof, AccountInfoSnapshot, BANK_AFTER_HEADER_WORDS, BANK_RECORD_WORDS, BankOpenStructure, BankTable, LightClientSlotAnchor, SilenceProof};
use crate::solana_squared::market_evidence::{Blocks, Shown, Slots};
use crate::solana_squared::market_rule::Feed;

// --- Ethereum ---

/// The evidence of a storage word under the state root `state`, which is the block `time`'s.
pub fn shows(tries: &Tries, feed: &Feed, time: u64, state: &[u8; 32]) -> Option<Shown> {
    let Feed::Evm { account, slot, .. } = feed else { return None };
    let [account, storage] = tries.word(state, account, slot)?;
    Some(Shown::Evm { feed: feed.clone(), time, account, storage })
}

/// What a receiver has for whom the last block of `e` is final.
pub fn followed(e: &Ethereum) -> Blocks {
    let mut b = Blocks::default();
    b.follow(&keccak(&e.headers[0]), &e.headers).expect("headers that hang together");
    b
}

// --- Solana ---

/// Slots in a row, each with the accounts that it wrote, in tables of the bank step's form.
pub struct Solana {
    rng: XofRng,
    slots: Vec<(LightClientSlotAnchor, CommittedSlabTable, Vec<AccountInfoSnapshot>)>,
}

/// Accounts that a slot can write here, and what proves its table.
const RECORDS: usize = 8;
const TARGET: BinTarget = BinTarget::Everyday80;
const BIT_VARS: usize = 18;

fn records() -> BankOpenStructure {
    BankOpenStructure { after_base: 0, after_count: RECORDS, old_pack_bases: Default::default() }
}

impl Solana {
    pub fn new(seed: u8) -> Self {
        Solana { rng: XofRng::from_seed([seed; 32]), slots: vec![] }
    }

    /// The slot `slot`, which wrote `accounts`: each its address and its data.
    pub fn slot(&mut self, slot: u64, accounts: &[([u8; 32], Vec<u8>)]) {
        assert!(accounts.len() <= RECORDS);
        let of = |(pubkey, data): &([u8; 32], Vec<u8>)| AccountInfoSnapshot { pubkey: *pubkey, lamports: 1 << 30, owner: [0x11; 32], executable: false, data: data.clone() };
        // Every slot writes others too, and has all its records.
        let others = (0..RECORDS as u8).map(|i| ([0xf0 + i; 32], slot.to_le_bytes().to_vec()));
        let all: Vec<_> = accounts.iter().cloned().chain(others).take(RECORDS).map(|a| of(&a)).collect();
        let mut words = vec![0; 1 << (BIT_VARS - 6)];
        for (i, a) in all.iter().enumerate() {
            words[BANK_RECORD_WORDS * i..][..BANK_AFTER_HEADER_WORDS].copy_from_slice(&a.expected_after_header_words());
        }
        let params = BinPcsParams::for_destination(BIT_VARS, TARGET, Destination::Offchain).expect("parameters");
        let layout = Layout::new(&[("committed", BIT_VARS)]).expect("a layout");
        let mut t = BinTranscript::new(b"a slot made up");
        let mut p = SlabProver::commit_with_params(layout, words, params, b"a slot made up", &mut t).expect("a table");
        // Any run leaves a claim on the whole table at a drawn point, as the bank step's own does.
        let mut one = Wiring::default();
        one.fix_word(0, p.words()[0], 64);
        p.run(&one, &mut self.rng, &mut t).expect("a run");
        let words_claim = p.collected_claims()[0].clone();
        let (_, table) = p.open_direct_retaining_table(&mut t).expect("an opening");
        let table = CommittedSlabTable { table, words_word_offset: 0, words_claim };
        let anchor = LightClientSlotAnchor { slot, bank_hash: keccak(&slot.to_le_bytes()), bank: BankTable::of_committed(&table), target: TARGET, bit_vars: BIT_VARS, words_word_offset: 0, after_base: 0, after_count: RECORDS };
        self.slots.push((anchor, table, all));
    }

    /// What a receiver has who received all of them.
    pub fn followed(&self) -> Slots {
        let mut s = Slots::default();
        self.slots.iter().for_each(|(a, ..)| s.push(a.clone()).expect("slots in a row"));
        s
    }

    /// The evidence of `feed` from the slot `wrote`, which wrote its account, through the slot `to`, each between silent of it.
    pub fn shows(&mut self, feed: &Feed, wrote: u64, to: u64) -> Result<Shown, String> {
        let Feed::Solana { address, .. } = feed else { return Err("a feed of another chain".into()) };
        let first = self.slots.iter().position(|s| s.0.slot == wrote).ok_or("no such slot")?;
        let (_, table, all) = &self.slots[first];
        let i = all.iter().position(|a| a.pubkey == *address).ok_or("a slot that did not write it")?;
        let proof = AccountInfoProof::prove(wrote, &records(), table, i, all[i].clone(), &mut self.rng)?;
        let silent = self.slots[first + 1..].iter().take_while(|s| s.0.slot <= to).map(|(a, table, _)| SilenceProof::prove(a.slot, &records(), table, *address, &mut self.rng)).collect::<Result<_, _>>()?;
        Ok(Shown::Solana { feed: feed.clone(), wrote: Box::new(proof), silent })
    }
}
