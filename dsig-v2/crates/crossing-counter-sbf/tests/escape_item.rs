// SPDX-License-Identifier: AGPL-3.0-or-later
//! The run by which `escape_item.so` (Lean `SolanaLift.Shown.EscapeItem`) opens a frozen state, by hashes alone: from the root to the account of private notes, its key and its state, to an escrow that waits. Every
//! byte that is shown is one that has to be right. The proofs and the payment are in `panzk-zkvm`'s `frozen_escape` tests, which have the prover.

use dsig_field::keccak::{digest50_framed, hash_node};
use dsig_solana_wire::ledger_run::{Dg, LIMIT, ZERO, bytes, chain_from};
use dsig_solana_wire::places::{EMPTY, digit, lone, place};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const PROGRAM: Address = Address::new_from_array([0x5E; 32]);
const FROM: Address = Address::new_from_array([0xF7; 32]);
const NOTES: Dg = [5, 6, 7, 8];
const DEEP: usize = 24;
/// Where a run has what it reads next (Lean `nw 7`); 3 is nothing more.
const READ_NEXT: usize = 448 + 8 * 7;

type D50 = [u8; 50];

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    salt: u64,
}

impl Chain {
    fn new() -> Self {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/escape_item.so");
        let mut svm = LiteSVM::new().with_feature_set(LiteSVM::mainnet_feature_set()).with_builtins().with_precompiles().with_sigverify(true);
        svm.add_program(PROGRAM, &std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all writes it)"))).unwrap();
        let payer = Keypair::new_from_array([2; 32]);
        svm.airdrop(&payer.pubkey(), 1 << 39).unwrap();
        Chain { svm, payer, salt: 0 }
    }

    /// The units, or the number of the check that refused. What a transaction has no room for is in an account.
    fn send(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Result<u64, u32> {
        self.svm.expire_blockhash();
        let limit = Instruction { program_id: "ComputeBudget111111111111111111111111111111".parse().unwrap(), accounts: vec![], data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat() };
        let ix = Instruction { program_id: PROGRAM, accounts, data };
        let tx = Transaction::new_signed_with_payer(&[limit, ix], Some(&self.payer.pubkey()), &[&self.payer], self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| {
            let said = format!("{:?}", e.err);
            said.split("Custom(").nth(1).and_then(|t| t.split(')').next()?.parse::<u32>().ok()).unwrap_or_else(|| panic!("no check's refusal: {said} {:?}", e.meta.logs)) - 1
        })
    }

    /// Begin a run and read `items`: how it is after them, or at which call it was refused and by which check.
    fn read(&mut self, begun: &[u8], items: &[Vec<u8>]) -> Result<(Vec<u8>, Vec<u64>), (usize, u32)> {
        self.salt += 1;
        let me = self.payer.pubkey();
        let run = Address::find_program_address(&[b"SSQESRUN", me.as_ref(), &self.salt.to_le_bytes()], &PROGRAM).0;
        let open = [&[10u8][..], &self.salt.to_le_bytes(), begun].concat();
        let mut units = vec![self.send(vec![AccountMeta::new(me, true), AccountMeta::new(run, false), AccountMeta::new_readonly(Address::default(), false)], open).map_err(|e| (0, e))?];
        for (i, item) in items.iter().enumerate() {
            self.svm.set_account(FROM, Account { lamports: 1 << 40, data: item.clone(), owner: Address::default(), executable: false, rent_epoch: u64::MAX }).unwrap();
            let data = [&[11u8, 1][..], &0u32.to_le_bytes(), &(item.len() as u32).to_le_bytes()].concat();
            units.push(self.send(vec![AccountMeta::new(me, true), AccountMeta::new(run, false), AccountMeta::new_readonly(FROM, false)], data).map_err(|e| (i + 1, e))?);
        }
        Ok((self.svm.get_account(&run).unwrap().data, units))
    }
}

fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

struct FrozenCase {
    n: usize,
    at: usize,
    /// `rec[5]`: `[has_port, port_balance, 0, 0]` (`w8 r 160` and `w8 r 168`).
    has_port: u64,
    port: u64,
    out: u64,
    item: Option<[u8; 32]>,
    /// Minimum proof tier pinned in `dPins[128..136]` (checked by `open_` 1218 and `certify` 1255).
    tier: u64,
    /// Key tier byte in `kTier` (checked by `open_` 1215).
    key_tier: u8,
    tick: u8,
    price: u64,
    size: u64,
    k_buy: u64,
    k_sell: u64,
}

impl Default for FrozenCase {
    fn default() -> Self {
        Self { n: 2, at: 1, has_port: 1, port: 40_000_000, out: 3_584_000, item: None, tier: 1, key_tier: 1, tick: 60, price: 7_000, size: 4_096, k_buy: 100, k_sell: 256 }
    }
}

/// A frozen state with one account of private notes, in which `c.n` escrows wait, and what is shown of the one at `c.at`.
fn frozen_case(c: &FrozenCase) -> (Vec<u8>, [Vec<u8>; 2]) {
    let escrow = |i: usize| if i == c.at { c.item.unwrap_or([i as u8 + 1; 32]) } else { [i as u8 + 1; 32] };
    let clear = [&[c.tick][..], &c.price.to_le_bytes(), &c.size.to_le_bytes(), &c.k_buy.to_le_bytes(), &c.k_sell.to_le_bytes()].concat();
    let base: D50 = [13; 50];
    let mut row: Vec<D50> = (0..c.n).map(|i| digest50_framed(b"solana-squared.flow-waiting/v1", &[&escrow(i), &clear])).collect();
    let (mut empty, mut path) = ([0; 50], vec![]);
    for l in 0..DEEP {
        path.push(row.get((c.at >> l) ^ 1).copied().unwrap_or(empty));
        row = row.chunks(2).map(|p| hash_node(&p[0], p.get(1).unwrap_or(&empty))).collect();
        empty = hash_node(&empty, &empty);
    }
    let growing = digest50_framed(b"solana-squared.flow-pending/v2", &[&base, &row[0]]);
    // The notes' state: two roots, and nullifiers of which nothing is asked but that the ladder is the account's.
    let words = |l: &[u64]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let head = words(&[8, 16, 0, 5]);
    let mut open = vec![0u8; 66 * 9];
    open[..8].copy_from_slice(&5u64.to_le_bytes());
    let (active, closed) = ([3u8; 100], [4u8; 32]);
    let nullifiers = digest50_framed(b"solana-squared.routed-nullifiers/v2", &[&head, &active[..50], &active[50..], &open, &closed]);
    let anchors = [6u8; 64];
    let commitment = digest50_framed(b"solana-squared.shielded/v3", &[&growing, &anchors, &nullifiers]);
    let state = [&growing[..], &2u16.to_le_bytes(), &anchors, &head, &active, &open, &closed].concat();
    // The account's key, its record and the ledger's root.
    let key = [&[21u8; 50][..], &[22; 50], &[23; 50], &words(&[7, 0, 0, 1, 2, 8, 16, 9, 9]), &[98; 32], &[99; 32], &[c.key_tier]].concat();
    let vk = digest50_framed(b"solana-squared.vk.shielded/v4", &[&key[..50], &key[50..100], &key[100..150], &key[150..222], &key[222..]]);
    let dg = |b: &[u8]| -> Dg { std::array::from_fn(|i| word(b, 8 * i)) };
    let rec = [NOTES, dg(&vk), [5, 3, 0, 0], ZERO, dg(&commitment), [c.has_port, c.port, 0, 0]];
    let accounts = lone(digit(&place(&NOTES), 0), chain_from(ZERO, &rec));
    let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
    let root = bytes(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]));
    let record = words(&[[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat());
    let begun = [&[2u8][..], &[8; 32], &root, &3u64.to_le_bytes(), &[31; 128], &c.tier.to_le_bytes(), &[0xB0; 32], &c.out.to_le_bytes(), &escrow(c.at), &clear, &key, &record].concat();
    (begun, [state, [&base[..], &(c.at as u64).to_le_bytes(), path.as_flattened()].concat()])
}

fn frozen(n: usize, at: usize) -> (Vec<u8>, [Vec<u8>; 2]) {
    frozen_case(&FrozenCase { n, at, ..Default::default() })
}

#[test]
fn an_escrow_that_waits_is_read_out_of_a_frozen_state() {
    let mut c = Chain::new();
    for (n, at) in [(1, 0), (2, 1), (9, 0), (9, 5), (9, 8)] {
        let (begun, items) = frozen(n, at);
        let (run, units) = c.read(&begun, &items).unwrap_or_else(|e| panic!("{at} of {n}: call {}, check {}", e.0, e.1));
        assert_eq!((run.len(), &run[..8], word(&run, READ_NEXT)), (616, &b"SSQESRUN"[..], 3), "whole");
        println!("{at} of {n}: {units:?} units");
    }
}

#[test]
fn no_byte_of_what_is_shown_can_be_another() {
    let mut c = Chain::new();
    let (begun, items) = frozen(9, 5);
    // What the run is told and does not check by single-bit flip is in the statement or name: vault, pins (except tier at 201..209), recipient, and amount (checked by bounds below).
    let told = |at: usize| (1..33).contains(&at) || (73..201).contains(&at) || (209..249).contains(&at);
    let mut seen = std::collections::BTreeSet::new();
    for at in (0..begun.len()).filter(|a| !told(*a)).step_by(13).chain([33, 65, 201, 202, 208, 249, 281, 282, 313, 314]) {
        let mut b = begun.clone();
        b[at] ^= 1;
        seen.insert(c.read(&b, &items).expect_err(&format!("byte {at} of the beginning")).1);
    }
    for (i, item) in items.iter().enumerate() {
        for at in (0..item.len()).step_by(61).chain([0, item.len() - 1]) {
            let mut other = items.clone();
            other[i][at] ^= 1;
            assert_eq!(c.read(&begun, &other).expect_err(&format!("byte {at} of item {i}")).0, i + 1);
        }
    }
    println!("refused by checks {seen:?}");
}

#[test]
fn escape_amount_tier_and_clearing_bounds_are_enforced() {
    let mut c = Chain::new();

    // Positive controls covering lower and upper boundaries of amount, unsigned port comparison, tier, item, and clearing parameters.
    let mut high_byte_item = [0u8; 32];
    high_byte_item[31] = 1;
    for (label, case) in [
        ("minimum nonzero amount out == 1 and zero tick/k_buy/k_sell", FrozenCase { out: 1, tick: 0, k_buy: 0, k_sell: 0, ..Default::default() }),
        ("unsigned port comparison accepts out == 1 when port has high bit set (u64::MAX)", FrozenCase { port: u64::MAX, out: 1, ..Default::default() }),
        ("exact balance boundary and max clearing bounds", FrozenCase { out: 40_000_000, tier: 2, key_tier: 2, tick: 127, k_buy: 256, k_sell: 256, ..Default::default() }),
        ("pinned minimum tier 2 with key tier 1 is accepted at open_ (checked against proof tier at certify 1255)", FrozenCase { tier: 2, key_tier: 1, ..Default::default() }),
        ("upper limit boundary out == LIMIT - 1", FrozenCase { port: LIMIT - 1, out: LIMIT - 1, ..Default::default() }),
        ("nonzero check covers last byte of 32-byte item id", FrozenCase { item: Some(high_byte_item), ..Default::default() }),
    ] {
        let (begun, items) = frozen_case(&case);
        let (run, _) = c.read(&begun, &items).unwrap_or_else(|e| panic!("{label}: call {}, check {}", e.0, e.1));
        assert_eq!(word(&run, READ_NEXT), 3, "{label}");
    }

    // Check 1215: key tier outside {1, 2} is refused.
    for key_tier in [0u8, 3] {
        let (begun, items) = frozen_case(&FrozenCase { key_tier, ..Default::default() });
        assert_eq!(c.read(&begun, &items).expect_err(&format!("key_tier {key_tier}")), (0, 1215));
    }

    // Check 1216: zero amount, port + 1, LIMIT, high-bit amounts (1<<63, u64::MAX), and absent port (has_port == 0).
    for (label, case) in [
        ("zero amount", FrozenCase { out: 0, ..Default::default() }),
        ("one lamport over shielded balance", FrozenCase { out: 40_000_001, ..Default::default() }),
        ("at ledger_run LIMIT even when port exceeds LIMIT", FrozenCase { port: LIMIT + 100, out: LIMIT, ..Default::default() }),
        ("high-bit amount 1 << 63", FrozenCase { port: u64::MAX, out: 1u64 << 63, ..Default::default() }),
        ("maximum u64 amount u64::MAX", FrozenCase { port: u64::MAX, out: u64::MAX, ..Default::default() }),
        ("account without port forces bPort == 0", FrozenCase { has_port: 0, port: 40_000_000, out: 1, ..Default::default() }),
    ] {
        let (begun, items) = frozen_case(&case);
        assert_eq!(c.read(&begun, &items).expect_err(label), (0, 1216), "{label}");
    }

    // Check 1217: zero escrow item id is refused.
    let (begun_zero_item, items_zero_item) = frozen_case(&FrozenCase { item: Some([0; 32]), ..Default::default() });
    assert_eq!(c.read(&begun_zero_item, &items_zero_item).expect_err("zero item"), (0, 1217));

    // Check 1218: tiers outside {1, 2}, including high-byte values catching narrowed w1/w4 reads, are refused.
    for tier in [0u64, 3, 0x101, (1u64 << 32) | 1] {
        let (begun, items) = frozen_case(&FrozenCase { tier, ..Default::default() });
        assert_eq!(c.read(&begun, &items).expect_err(&format!("tier {tier:#x}")), (0, 1218));
    }

    // Check 1219: clearing bounds (tick >= 128, price == 0, size == 0, k_buy/k_sell > 256 or high-bit unsigned u64::MAX).
    for (label, case) in [
        ("tick == 128", FrozenCase { tick: 128, ..Default::default() }),
        ("price == 0", FrozenCase { price: 0, ..Default::default() }),
        ("size == 0", FrozenCase { size: 0, ..Default::default() }),
        ("k_buy == 257", FrozenCase { k_buy: 257, ..Default::default() }),
        ("k_sell == 257", FrozenCase { k_sell: 257, ..Default::default() }),
        ("k_buy == u64::MAX (unsigned compare)", FrozenCase { k_buy: u64::MAX, ..Default::default() }),
        ("k_sell == u64::MAX (unsigned compare)", FrozenCase { k_sell: u64::MAX, ..Default::default() }),
    ] {
        let (begun, items) = frozen_case(&case);
        assert_eq!(c.read(&begun, &items).expect_err(label), (0, 1219), "{label}");
    }
}
