// SPDX-License-Identifier: AGPL-3.0-or-later
//! The core vault (Lean `SolanaLift.Vault.Core`) with the program that checks last proofs, both as Lean writes them, in LiteSVM with the
//! features active on mainnet: a vault opened, deposits, a batch settled on a proof checked in two transactions, its exits claimed, and the end of a vault.
//!
//! The proof is of a sample circuit whose statement is the batch's words, so it says nothing about a ledger: what is tried here is
//! what the vault makes of a check, not the check.

use dsig_lastproof::circuit::{WORDS, sample};
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired::{Key, prove, statement_bytes};
use dsig_solana_wire::ledger_run::{Crossing, DEPTH, Dg, ZERO, bytes, carried, chain_from, compress};
use litesvm::LiteSVM;
use litesvm::types::TransactionResult;
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const VAULT: Address = Address::new_from_array([0xC0; 32]);
const CHECKER: Address = Address::new_from_array([0xA5; 32]);
const CLOCK: Address = Address::from_str_const("SysvarC1ock11111111111111111111111111111111");
const REFUSED: &str = "reading 8 bytes at address 0xdead00000000";

const QUEUE: usize = 128;
const VAULT_LEN: usize = 8 * (64 + 16 * QUEUE);
const RECORD_LEN: usize = 8 * (16 + 8 * 64);
const NODE_LEN: usize = 64;
const OPEN: u64 = 0;
const DEPOSIT: u64 = 1;
const SETTLE: u64 = 2;
const CLAIM: u64 = 3;
const FREEZE: u64 = 4;
const RECLAIM: u64 = 5;
const ESCAPE: u64 = 6;
const CLOSE: u64 = 7;
const WINDOW: u64 = 100;
const LEASE: u64 = 200;
const WIND: u64 = 300;
const LEAST: u64 = 1000;
const INSTANCE: Dg = [21, 22, 23, 24];
const GENESIS: Dg = [31, 32, 33, 34];
const SETTLER: [u8; 32] = *b"SSQ exit to whoever settled this";

fn dg(b: &[u8]) -> Dg {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn artifact(name: &str) -> Vec<u8> {
    let dir = std::env::var_os("LAST_PROOF").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts").into(), std::path::PathBuf::from);
    std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// What a batch did, as its proof's statement has it.
#[derive(Clone)]
struct Batch {
    pre: Dg,
    post: Dg,
    instance: Dg,
    claims: Dg,
    deposits: Vec<Crossing>,
    exits: Vec<Crossing>,
}

impl Batch {
    fn statement(&self) -> [u64; WORDS] {
        let digest = |tag, l: &[Crossing]| chain_from(ZERO, &l.iter().flat_map(|c| c.blocks(tag)).collect::<Vec<_>>());
        let words = [
            &[0, 0, 0, 1 << 32][..], &self.pre, &[7, 1 << 20, 0], &self.post, &self.instance, &[3], &self.claims,
            &digest(1, &self.deposits), &digest(2, &self.exits), &[0; 7],
        ]
        .concat();
        words.try_into().unwrap()
    }
}

struct World {
    svm: LiteSVM,
    payer: Keypair,
    vault: Address,
    key: Key,
    state_len: usize,
    next: u8,
}

impl World {
    fn new() -> World {
        let mut budget = ComputeBudget::new_with_defaults(false);
        budget.compute_unit_limit = 1_400_000;
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins().with_compute_budget(budget);
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 1 << 40).unwrap();
        svm.add_program(VAULT, &artifact("core-vault.so")).unwrap();
        svm.add_program(CHECKER, &artifact("wired-9.so")).unwrap();
        svm.warp_to_slot(1000);
        let plan = String::from_utf8(artifact("wired-9.plan")).unwrap();
        let state_len = plan.lines().nth(2).unwrap().split(' ').nth(3).unwrap().parse().unwrap();
        let key = Key::new(Plan::read(&plan).unwrap(), sample(9, 400).0).unwrap();
        World { svm, payer, vault: Address::default(), key, state_len, next: 0 }
    }
    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> TransactionResult {
        self.svm.expire_blockhash();
        let signers = [&[&self.payer], signers].concat();
        self.svm.send_transaction(Transaction::new_signed_with_payer(ixs, Some(&self.payer.pubkey()), &signers, self.svm.latest_blockhash()))
    }
    /// An account with zero data for `owner`, as its maker would have the system program make it.
    fn made(&mut self, owner: Address, len: usize) -> Address {
        self.next += 1;
        let at = Address::new_from_array([self.next; 32]);
        let lamports = self.svm.minimum_balance_for_rent_exemption(len);
        self.svm.set_account(at, Account { lamports, data: vec![0; len], owner, executable: false, rent_epoch: u64::MAX }).unwrap();
        at
    }
    fn words(&self, at: Address) -> Vec<u64> {
        self.svm.get_account(&at).map_or(vec![], |a| a.data.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect())
    }
    fn lamports(&self, at: Address) -> u64 {
        self.svm.get_account(&at).map_or(0, |a| a.lamports)
    }
    fn open(&mut self) -> TransactionResult {
        let vault = Keypair::new();
        self.vault = vault.pubkey();
        let rent = self.svm.minimum_balance_for_rent_exemption(VAULT_LEN);
        let data = [&0u32.to_le_bytes()[..], &rent.to_le_bytes(), &(VAULT_LEN as u64).to_le_bytes(), &VAULT.to_bytes()].concat();
        let make = Instruction { program_id: Address::default(), accounts: vec![AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(self.vault, true)], data };
        let args = [&GENESIS[..], &INSTANCE, &dg(&CHECKER.to_bytes()), &dg(&self.key.name), &[WINDOW, LEASE, WIND, LEAST]].concat();
        let open = ix(OPEN, vec![AccountMeta::new(self.vault, true), AccountMeta::new_readonly(CLOCK, false)], &args);
        self.send(&[make, open], &[&vault])
    }
    fn pay_in(&self, n: u64) -> Instruction {
        let data = [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat();
        Instruction { program_id: Address::default(), accounts: vec![AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(self.vault, false)], data }
    }
    fn deposit(&self, n: u64, to: Dg, back: Address) -> Instruction {
        ix(DEPOSIT, vec![AccountMeta::new(self.vault, false), AccountMeta::new_readonly(CLOCK, false)], &[&[n][..], &to, &dg(&back.to_bytes())].concat())
    }
    /// The check's state account after its two transactions, each within a transaction's units.
    fn checked(&mut self, b: &Batch) -> Address {
        let statement = b.statement();
        let (circuit, mut streams) = sample(9, 400);
        circuit.statement.iter().zip(statement).for_each(|(off, x)| streams[0][*off as usize] = x);
        let (table, said) = self.key.circuit.fill(&streams).unwrap();
        assert_eq!(said, statement);
        let held = [&[0u8; 64][..], &statement_bytes(&said), &prove(&self.key, &table, &said)].concat();
        let proof = self.made(CHECKER, held.len());
        let mut a = self.svm.get_account(&proof).unwrap();
        a.data = held;
        self.svm.set_account(proof, a).unwrap();
        let state = self.made(CHECKER, self.state_len);
        let two = [AccountMeta::new_readonly(proof, false), AccountMeta::new(state, false)];
        let first = Instruction { program_id: CHECKER, accounts: [&two[..], &[AccountMeta::new_readonly(self.payer.pubkey(), true)]].concat(), data: vec![0] };
        let second = Instruction { program_id: CHECKER, accounts: two.to_vec(), data: vec![1] };
        let units = [first, second].map(|i| self.send(&[i], &[]).expect("a half of the check").compute_units_consumed);
        println!("the check: {units:?} units");
        state
    }
    fn settle(&self, inbox: u64, exits: &[Crossing], record: Address, state: Address) -> Instruction {
        let list = exits.iter().flat_map(|e| [&e.to[..], &[e.n, e.kind], &e.data].concat()).collect::<Vec<_>>();
        let accounts = vec![
            AccountMeta::new(self.vault, false), AccountMeta::new_readonly(CLOCK, false), AccountMeta::new(record, false), AccountMeta::new_readonly(state, false),
        ];
        ix(SETTLE, accounts, &[&[inbox, exits.len() as u64][..], &list].concat())
    }
    fn claim(&self, record: Address, i: u64, to: Address) -> Instruction {
        ix(CLAIM, vec![AccountMeta::new(self.vault, false), AccountMeta::new(record, false), AccountMeta::new(to, false)], &[i])
    }
    fn freeze(&self, node: Address) -> Instruction {
        ix(FREEZE, vec![AccountMeta::new(self.vault, false), AccountMeta::new_readonly(CLOCK, false), AccountMeta::new(node, false)], &[])
    }
    fn reclaim(&self, i: u64, to: Address) -> Instruction {
        ix(RECLAIM, vec![AccountMeta::new(self.vault, false), AccountMeta::new(to, false)], &[i])
    }
    fn escape(&self, a: &Leaf, before: Address, node: Address, to: Address) -> Instruction {
        let accounts = vec![AccountMeta::new(self.vault, false), AccountMeta::new(before, false), AccountMeta::new(node, false), AccountMeta::new(to, false)];
        ix(ESCAPE, accounts, &a.opening())
    }
    fn ok(&mut self, what: &str, ixs: &[Instruction]) {
        let r = self.send(ixs, &[]).unwrap_or_else(|e| panic!("{what}: {}", e.meta.logs.join("\n")));
        println!("{what}: {} units", r.compute_units_consumed);
    }
    /// The program refuses, by a comparison of its own, and the vault is as it was.
    fn no(&mut self, what: &str, i: Instruction) {
        let was = self.svm.get_account(&self.vault).unwrap();
        let log = self.send(&[i], &[]).expect_err(what).meta.logs.join("\n");
        assert!(log.contains(REFUSED), "{what}: {log}");
        assert_eq!(self.svm.get_account(&self.vault).unwrap(), was);
    }
}

fn ix(op: u64, accounts: Vec<AccountMeta>, args: &[u64]) -> Instruction {
    Instruction { program_id: VAULT, accounts, data: [&[op][..], args].concat().iter().flat_map(|w| w.to_le_bytes()).collect() }
}

/// A ledger of two Solana accounts at places that part at the last level, and one of them opened.
#[derive(Clone)]
struct Leaf {
    rec: [Dg; 6],
    siblings: Vec<Dg>,
}

const DONE: Dg = [7; 4];
const REG: Dg = [8; 4];
const IN_VAULT: u64 = 1;
const FEES: u64 = 2;
const SLOT: u64 = 4;
const BOND: u64 = 5;

impl Leaf {
    fn opening(&self) -> Vec<u64> {
        [&DONE[..], &REG, &[IN_VAULT, FEES, SLOT, BOND], self.rec.as_flattened(), self.siblings.as_flattened()].concat()
    }
}

fn ledger(of: [(Address, u64); 2], inbox: u64) -> ([Leaf; 2], Dg) {
    let rec = of.map(|(a, n)| [dg(&a.to_bytes()), [2; 4], [1, n, 0, 0], ZERO, ZERO, ZERO]);
    let place = rec.map(|r| r[0][0] as u32);
    // The highest level at which they differ: below it each has empty siblings.
    let split = 31 - (place[0] ^ place[1]).leading_zeros() as usize;
    let step = |p: u32, l: usize, v: Dg, s: Dg| if p >> l & 1 == 1 { compress(&s, &v) } else { compress(&v, &s) };
    let below = [0, 1].map(|i| (0..split).fold(chain_from(ZERO, &rec[i]), |v, l| step(place[i], l, v, ZERO)));
    let root = (split + 1..DEPTH).fold(step(place[0], split, below[0], below[1]), |v, l| step(place[0], l, v, ZERO));
    let leaves = [0, 1].map(|i| Leaf { rec: rec[i], siblings: (0..DEPTH).map(|l| if l == split { below[1 - i] } else { ZERO }).collect() });
    let a = chain_from(ZERO, &[root, DONE, [FEES, inbox, 0, 0]]);
    (leaves, chain_from(ZERO, &[a, REG, [IN_VAULT, SLOT, BOND, 0]]))
}

fn who(i: u8) -> Address {
    Address::new_from_array([i; 32])
}

/// Compile the pieces of one vault's life, and what is refused at each step.
#[test]
fn a_vaults_life() {
    const SOL: u64 = 1_000_000_000;
    let mut w = World::new();
    println!("open: {} units", w.open().expect("open").compute_units_consumed);
    let rent = w.lamports(w.vault);
    let again = ix(OPEN, vec![AccountMeta::new_readonly(w.vault, false), AccountMeta::new_readonly(CLOCK, false)], &[0; 20]);
    w.no("an open vault opened", again);

    // Deposits.
    let (alice, bob, carol) = (who(0xA1), who(0xB2), who(0xC3));
    w.no("a deposit nobody paid in", w.deposit(SOL, [1; 4], alice));
    for (n, back) in [(5 * SOL, alice), (3 * SOL, bob), (2 * SOL, carol)] {
        let ixs = [w.pay_in(n), w.deposit(n, dg(&back.to_bytes()), back)];
        w.ok("deposit", &ixs);
    }
    w.no("the same lamports again", w.deposit(2 * SOL, [1; 4], carol));
    w.no("less than the least", w.deposit(LEAST - 1, [1; 4], carol));
    let v = w.words(w.vault);
    assert_eq!((v[3], v[24], v[25], v[26]), (10 * SOL, 3, 0, 10 * SOL));
    assert_eq!(w.lamports(w.vault), rent + 10 * SOL);

    // A batch that takes two of the three and pays two exits, one to whoever opened its check.
    let entry = |n, back: Address| Crossing { to: dg(&back.to_bytes()), n, kind: 0, data: carried(&dg(&back.to_bytes()), &ZERO) };
    let (leaves, post) = ledger([(alice, 4 * SOL), (bob, 2 * SOL)], 2);
    let exits = vec![Crossing::value(dg(&alice.to_bytes()), SOL), Crossing::value(dg(&SETTLER), SOL / 2)];
    let batch = Batch { pre: GENESIS, post, instance: INSTANCE, claims: ZERO, deposits: vec![entry(5 * SOL, alice), entry(3 * SOL, bob)], exits: exits.clone() };
    let state = w.checked(&batch);
    let record = w.made(VAULT, RECORD_LEN);
    let good = w.settle(2, &exits, record, state);
    w.no("another number of entries", w.settle(1, &exits, record, state));
    w.no("more entries than were made", w.settle(4, &exits, record, state));
    w.no("an exit left out", w.settle(2, &exits[..1], record, state));
    let mut more = exits.clone();
    more[0].n += 1;
    w.no("an exit of more lamports", w.settle(2, &more, record, state));
    // The check's account: another owner, another circuit, only half done, another statement.
    let kept = w.svm.get_account(&state).unwrap();
    for (what, at) in [("half a check", 0), ("another circuit's", 8), ("a run from elsewhere", 136), ("a run that failed", 136 + 80), ("another state before", 136 + 32),
        ("another ledger", 136 + 120), ("claims left open", 136 + 160), ("other deposits", 136 + 192), ("other exits", 136 + 224)]
    {
        let mut a = kept.clone();
        a.data[at] ^= 1;
        w.svm.set_account(state, a).unwrap();
        w.no(what, good.clone());
    }
    w.svm.set_account(state, Account { owner: who(0x77), ..kept.clone() }).unwrap();
    w.no("a check by another program", good.clone());
    w.svm.set_account(state, kept).unwrap();
    // The third entry is left behind: not past its window.
    w.svm.warp_to_slot(1000 + WINDOW + 1);
    w.no("an entry left behind too long", good.clone());
    w.svm.warp_to_slot(1000 + WINDOW);
    w.ok("settle", &[good.clone()]);
    let fresh = w.made(VAULT, RECORD_LEN);
    w.no("the batch again", w.settle(2, &exits, fresh, state));
    let v = w.words(w.vault);
    assert_eq!((dg4(&v[4..]), v[23], v[25], v[27], v[28], v[29]), (post, 1000 + WINDOW, 2, 8 * SOL, 1, 3 * SOL / 2));

    // Its exits.
    let opener = w.payer.pubkey();
    w.no("an exit to somebody else", w.claim(record, 0, bob));
    w.no("an exit there is not", w.claim(record, 2, alice));
    let close = |to| ix(CLOSE, vec![AccountMeta::new(record, false), AccountMeta::new(to, false)], &[]);
    w.no("a record with exits left", close(opener));
    w.ok("claim", &[w.claim(record, 0, alice)]);
    assert_eq!(w.lamports(alice), SOL);
    w.no("an exit twice", w.claim(record, 0, alice));
    w.ok("claim by who opened the check", &[w.claim(record, 1, opener)]);
    w.no("the record's rent to somebody else", close(bob));
    w.ok("close", &[close(opener)]);
    assert_eq!(w.lamports(record), 0);

    // The end.
    let head = w.made(VAULT, NODE_LEN);
    w.no("an entry back from a live vault", w.reclaim(2, carol));
    w.svm.warp_to_slot(1000 + WINDOW + LEASE + WIND);
    w.no("a freeze too soon", w.freeze(head));
    w.svm.warp_to_slot(1000 + WINDOW + LEASE + WIND + 1);
    w.ok("freeze", &[w.freeze(head)]);
    w.no("a deposit to a frozen vault", w.deposit(SOL, [1; 4], carol));
    w.no("an entry a batch took", w.reclaim(1, bob));
    w.no("an entry to somebody else", w.reclaim(2, bob));
    w.ok("reclaim", &[w.reclaim(2, carol)]);
    assert_eq!(w.lamports(carol), 2 * SOL);
    w.no("an entry twice", w.reclaim(2, carol));

    // The ledger's accounts, the higher place first.
    let mut order = [(leaves[0].clone(), alice), (leaves[1].clone(), bob)];
    order.sort_by_key(|(l, _)| std::cmp::Reverse(l.rec[0][0] as u32));
    let [(high, h), (low, l)] = order;
    let nodes = [0; 3].map(|_| w.made(VAULT, NODE_LEN));
    let mut richer = high.clone();
    richer.rec[2][1] += 1;
    w.no("an account with more than it has", w.escape(&richer, head, nodes[0], h));
    w.no("an account to somebody else", w.escape(&high, head, nodes[0], carol));
    w.ok("escape", &[w.escape(&high, head, nodes[0], h)]);
    w.no("an account twice", w.escape(&high, head, nodes[1], h));
    w.no("an account twice, after itself", w.escape(&high, nodes[0], nodes[1], h));
    w.no("a place not after the node", w.escape(&low, nodes[0], nodes[1], l));
    w.ok("escape between two nodes", &[w.escape(&low, head, nodes[1], l)]);
    // What is left is what the ledger's vault had beyond its accounts.
    let v = w.words(w.vault);
    assert_eq!(v[3], 10 * SOL - 3 * SOL / 2 - 2 * SOL - 6 * SOL);
    assert_eq!(w.lamports(w.vault), rent + v[3]);
}

fn dg4(w: &[u64]) -> Dg {
    w[..4].try_into().unwrap()
}
