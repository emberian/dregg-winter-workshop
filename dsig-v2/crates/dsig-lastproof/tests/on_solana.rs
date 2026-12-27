// SPDX-License-Identifier: AGPL-3.0-or-later
//! A last proof checked by the program Lean writes, in LiteSVM with the features active on mainnet.
//!
//! A program is of one circuit, by the commitment in its read-only data. Those of the sample circuits are in `artifacts`
//! (`scripts/emit-all solift/last-proof`), or where `LAST_PROOF` says: for `2^k` rows `wired-<k>.plan`, `wired-<k>.so`, and `marked-<k>.so`,
//! which logs the units left after each part of the check; `hashed-<k>.so` and `hashed-marked-<k>.so` are of the sample circuits whose streams are hashed in their
//! rows, and `lanes-10.so` of the one whose transcript takes the opening's lanes. The plan of `2^9` rows is checked in two calls, that of `2^10` in
//! three, the others in one.

use dsig_lastproof::circuit::{Circuit, Gate, Streams, WORDS, sample, sample_hashed, sample_lanes};
use dsig_lastproof::hashing::Kind;
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired::{Key, prove, prove_in, statement_bytes};
use litesvm::LiteSVM;
use litesvm::types::TransactionResult;
use sha2::{Digest, Sha256};
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const PROGRAM: Address = Address::new_from_array([0xA5; 32]);
const PROOF: Address = Address::new_from_array([0x22; 32]);
/// Where the first of two calls leaves its work for the second.
const STATE: Address = Address::new_from_array([0x33; 32]);

/// What a transaction may take.
const LIMIT: u64 = 1_400_000;

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
}

impl Chain {
    /// The meter is let run past a transaction's limit, so that a check which needs more says how much; `circuit_of` holds it to the limit.
    fn new(so: &[u8]) -> Chain {
        Chain::with_limit(so, 10 * LIMIT)
    }
    fn with_limit(so: &[u8], limit: u64) -> Chain {
        let mut budget = ComputeBudget::new_with_defaults(false);
        budget.compute_unit_limit = limit;
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins().with_compute_budget(budget);
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        svm.add_program(PROGRAM, so).unwrap();
        Chain { svm, payer }
    }
    /// The units the check took, or those it had taken when it found the proof wrong (the program then reads address `0xdead00000000`,
    /// where nothing is). Any other end is a panic.
    fn check(&mut self, statement: &[u8], proof: &[u8]) -> Result<u64, u64> {
        self.end(statement, proof).map_err(|log| {
            assert!(log.contains(REFUSED), "{log}");
            log.split(" consumed ").nth(1).and_then(|l| l.split(' ').next()).unwrap().parse().unwrap()
        })
    }
    /// How many parts of the check a marked program ended before it stopped, and the units left at each.
    fn marks(&mut self, statement: &[u8], proof: &[u8]) -> Vec<u64> {
        marks(&self.send(statement, proof).map_or_else(|e| e.meta.logs, |r| r.logs))
    }
    /// The units the check took, or the log of the transaction that failed.
    fn end(&mut self, statement: &[u8], proof: &[u8]) -> Result<u64, String> {
        self.send(statement, proof).map(|r| r.compute_units_consumed).map_err(|e| e.meta.logs.join("\n"))
    }
    fn send(&mut self, statement: &[u8], proof: &[u8]) -> TransactionResult {
        self.put(PROOF, PROGRAM, [&[0u8; 64][..], statement, proof].concat());
        self.run(&[Instruction { program_id: PROGRAM, accounts: vec![AccountMeta::new_readonly(PROOF, false)], data: vec![] }], &[])
    }
    fn put(&mut self, at: Address, owner: Address, data: Vec<u8>) {
        self.svm.set_account(at, Account { lamports: 1 << 40, data, owner, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    fn run(&mut self, instructions: &[Instruction], signers: &[&Keypair]) -> TransactionResult {
        self.svm.expire_blockhash();
        let signers = [&[&self.payer], signers].concat();
        let tx = Transaction::new_signed_with_payer(instructions, Some(&self.payer.pubkey()), &signers, self.svm.latest_blockhash());
        self.svm.send_transaction(tx)
    }
}

/// What the log of a program says that found something wrong.
const REFUSED: &str = "reading 8 bytes at address 0xdead00000000";

/// The units left at each mark of a marked program's log.
fn marks(log: &[String]) -> Vec<u64> {
    log.iter().filter_map(|l| l.strip_prefix("Program consumption: ")?.split(' ').next()?.parse().ok()).collect()
}

/// A program that checks in several calls (`SolanaLift.LastProof.inCalls`), and what is in its two accounts.
struct Two {
    chain: Chain,
    /// The bytes of its state account.
    size: usize,
    /// The bytes that call its parts, in order.
    parts: Vec<u8>,
}

/// The calls of a check in three, and the one that closes the state account. A check in two has the first two.
const FIRST: &[u8] = &[0];
const SECOND: &[u8] = &[1];
const THIRD: &[u8] = &[3];
const CLOSE: &[u8] = &[2];

/// Where the state account's data has the name of the plan and circuit, the digest of statement and proof, the opener's address, the
/// statement, and the heap.
const NAME: usize = 8;
const DIGEST: usize = 72;
const OPENER: usize = 104;
const SAID: usize = 136;
const HEAP: usize = SAID + 8 * WORDS;

impl Two {
    /// `plan` is the text of the plan's file, which says the size of the state account; none if the plan has no cut.
    fn new(so: &[u8], plan: &str, limit: u64) -> Option<Two> {
        let mut line = plan.lines().nth(2)?.split(' ').filter_map(|w| w.parse().ok());
        let (calls, size): (usize, usize) = (line.next()?, line.next()?);
        let parts = (0..=calls as u8).filter(|b| *b != CLOSE[0]).collect();
        let mut two = Two { chain: Chain::with_limit(so, limit), size, parts };
        two.set(vec![0; size]);
        Some(two)
    }
    fn set(&mut self, state: Vec<u8>) {
        self.chain.put(STATE, PROGRAM, state);
    }
    fn state(&self) -> Vec<u8> {
        self.chain.svm.get_account(&STATE).unwrap().data
    }
    fn hold(&mut self, statement: &[u8], proof: &[u8]) {
        self.chain.put(PROOF, PROGRAM, [&[0u8; 64][..], statement, proof].concat());
    }
    /// A half of the check; the payer opens it.
    fn instruction(&self, state: Address, half: &[u8]) -> Instruction {
        let accounts = [vec![AccountMeta::new_readonly(PROOF, false), AccountMeta::new(state, false)], self.opener(half)].concat();
        Instruction { program_id: PROGRAM, accounts, data: half.to_vec() }
    }
    /// The accounts a half has after the first two.
    fn opener(&self, half: &[u8]) -> Vec<AccountMeta> {
        if half.first() == Some(&0) { vec![AccountMeta::new_readonly(self.chain.payer.pubkey(), true)] } else { vec![] }
    }
    fn close(opener: AccountMeta, recipient: AccountMeta) -> Instruction {
        Instruction { program_id: PROGRAM, accounts: vec![opener, AccountMeta::new(STATE, false), recipient], data: CLOSE.to_vec() }
    }
    fn call(&mut self, half: &[u8]) -> TransactionResult {
        let call = self.instruction(STATE, half);
        self.chain.run(&[call], &[])
    }
    /// The program itself refuses the call, by a check of its own.
    fn refuses(&mut self, instruction: Instruction, what: &str) {
        self.refuses_signed(instruction, &[], what);
    }
    fn refuses_signed(&mut self, instruction: Instruction, signers: &[&Keypair], what: &str) {
        let log = self.chain.run(&[instruction], signers).expect_err(what).meta.logs.join("\n");
        assert!(log.contains(REFUSED), "{what}: {log}");
    }
    /// Every part in order, up to the one that is refused: the units of each.
    fn all(&mut self) -> Result<Vec<u64>, usize> {
        self.set(vec![0; self.size]);
        let parts = self.parts.clone();
        parts.iter().enumerate().map(|(i, b)| self.call(&[*b]).map(|r| r.compute_units_consumed).map_err(|_| i)).collect()
    }
    fn refuses_second(&mut self, what: &str) {
        self.refuses(self.instruction(STATE, SECOND), what);
    }
}

fn artifacts() -> std::path::PathBuf {
    std::env::var_os("LAST_PROOF").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts").into(), std::path::PathBuf::from)
}

/// The parts of the check of a wired table, as a marked program ends them; `Rows(i)` are the rows of round `i` read.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Part {
    Start,
    Cells,
    Rows,
    Hash,
    Reads,
    Wires,
    Public,
    Folds(usize),
    Read(usize),
    Sent,
    Weights,
    Last,
}

fn parts(plan: &Plan) -> Vec<Part> {
    let rounds = (0..plan.rounds.len()).flat_map(|i| [Part::Folds(i), Part::Read(i)]);
    [Part::Start, Part::Cells, Part::Rows, Part::Hash, Part::Reads, Part::Wires, Part::Public].into_iter().chain(rounds).chain([Part::Sent, Part::Weights, Part::Last]).collect()
}

/// A sample circuit with its key, its streams, its programs, plain and marked.
struct Sample {
    key: Key,
    streams: Streams,
    chain: Chain,
    marked: Chain,
}

impl Sample {
    fn new(k: usize, used: usize) -> Sample {
        Sample::of(k, sample(k, used), ["wired", "marked"])
    }
    fn hashed(k: usize, used: usize) -> Sample {
        Sample::of(k, sample_hashed(k, used), ["hashed", "hashed-marked"])
    }
    fn of(k: usize, (circuit, streams): (Circuit, Streams), names: [&str; 2]) -> Sample {
        let dir = artifacts();
        let file = |name: String| std::fs::read(dir.join(&name)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let plan = Plan::read(&String::from_utf8(file(format!("wired-{k}.plan"))).unwrap()).unwrap();
        let key = Key::new(plan, circuit).unwrap();
        let [so, marked] = names.map(|name| file(format!("{name}-{k}.so")));
        let cap = key.cap();
        for so in [&so, &marked] {
            assert!(so.windows(cap.len()).any(|w| w == cap), "the program is of another circuit than this one of 2^{k} rows");
        }
        Sample { key, streams, chain: Chain::new(&so), marked: Chain::new(&marked) }
    }
    /// The part of the check that stops a proof, if one does.
    fn stops(&mut self, statement: &[u64; WORDS], proof: &[u8]) -> Option<Part> {
        let s = statement_bytes(statement);
        let part = parts(&self.key.plan).get(self.marked.marks(&s, proof).len()).copied();
        assert_eq!(self.chain.check(&s, proof).is_err(), part.is_some());
        part
    }
}

fn circuit_of(mut c: Sample) {
    let (k, used) = (c.key.circuit.k, c.key.circuit.gates.len());
    let (table, statement) = c.key.circuit.fill(&c.streams).unwrap();
    let clock = std::time::Instant::now();
    let proof = prove(&c.key, &table, &statement);
    let took = clock.elapsed();
    let s = statement_bytes(&statement);
    let units = c.chain.check(&s, &proof).unwrap_or_else(|units| {
        let ended = c.marked.marks(&s, &proof).len();
        panic!("a good proof is stopped in {:?}, after {units} units", parts(&c.key.plan).get(ended))
    });
    println!(
        "{used} rows of 2^{k}: {units} units, {} B of proof ({} siblings read together), {} transactions of 3,600 B, proved in {took:.2?}",
        proof.len(),
        (proof.len() - c.key.plan.bytes) / 32,
        proof.len().div_ceil(3_600)
    );
    let left = c.marked.marks(&s, &proof);
    let spent = left.windows(2).map(|w| w[0] - w[1]);
    println!("{}", parts(&c.key.plan)[1..].iter().zip(spent).map(|(p, u)| format!("{p:?} {u}")).collect::<Vec<_>>().join(", "));
    assert!(units <= LIMIT, "{units} units are more than a transaction may take");
    // One changed bit in each word of the statement and in each part of the proof.
    for at in (0..s.len()).step_by(8) {
        let mut s = s.clone();
        s[at + at / 8 % 8] ^= 1 << (at / 8 % 7);
        assert!(c.chain.check(&s, &proof).is_err(), "statement byte {at}");
    }
    let mut ends = vec![0];
    c.key.plan.parts().iter().for_each(|p| ends.push(ends.last().unwrap() + p));
    let places = ends.windows(2).flat_map(|e| (0..12).map(move |i| e[0] + (e[1] - e[0]) * i / 12)).chain((0..proof.len()).step_by(proof.len() / 151));
    for at in places {
        let mut p = proof.clone();
        p[at] ^= 1;
        assert!(c.chain.check(&s, &p).is_err(), "proof byte {at}");
    }
}

/// Provers that commit to a table which is not a run of the circuit and follow the protocol from there: hashes, paths and foldings all
/// agree, and what stops each is the check its fault is for.
#[test]
fn tables_that_are_not_the_circuits() {
    let mut c = Sample::new(6, 64);
    let (table, statement) = c.key.circuit.fill(&c.streams).unwrap();
    let cell = |r: usize, b: usize, u: usize| b + 32 * u + 2048 * r;
    let find = |f: &dyn Fn(&Gate) -> bool| c.key.circuit.gates.iter().rposition(|g| f(g)).unwrap();
    let product = find(&|g| g.sv && !g.cp && !g.cm && g.addr[0] != 0);
    let (copy, added) = (find(&|g| g.cp), find(&|g| g.sv && g.cm));
    // A bit of the first carry above zero, and where it is.
    let carry = (0..3 * 2048).map(|i| cell(product, 6 + i % 20, i / 20 % 64)).find(|at| table[*at] != 0).unwrap();
    let word = c.key.circuit.gates[find(&|g| !g.sv && g.cm)].addr[2] as usize;
    let mut stops = |fault: &dyn Fn(&mut Vec<u8>)| {
        let mut t = table.clone();
        fault(&mut t);
        let proof = prove(&c.key, &t, &statement);
        c.stops(&statement, &proof)
    };
    assert_eq!(stops(&|_| ()), None, "the circuit's own table");
    // A word no row reads and no equation has may hold any digit, and no cell may hold anything else.
    assert_eq!(stops(&|t| t[cell(63, 26, 9)] = 4), None, "a digit in a word that nothing reads");
    assert_eq!(stops(&|t| t[cell(63, 26, 9)] = 5), Some(Part::Cells), "a cell that is not a digit");
    assert_eq!(stops(&|t| t[carry] += 5), Some(Part::Cells), "a carry's digit past four");
    for r in [product, copy, added] {
        assert_eq!(stops(&|t| t[cell(r, 0, 7)] ^= 1), Some(Part::Rows), "a value's bit in row {r}");
        assert_eq!(stops(&|t| t[cell(r, 2, 63)] += 2), Some(Part::Rows), "a value's digit of the same parity in row {r}");
    }
    assert_eq!(stops(&|t| t[cell(product, 4, 11)] ^= 1), Some(Part::Rows), "a bit of a quotient");
    assert_eq!(stops(&|t| t[carry] -= 1), Some(Part::Rows), "a carry");
    assert_eq!(stops(&|t| t[cell(product, 25, 3)] += 1), Some(Part::Rows), "a carry's fourth digit");
    assert_eq!(stops(&|t| t[cell(word / 32, word % 32, 1)] ^= 1), Some(Part::Rows), "a stream's word that is not the statement's");
    // A table that is a run of the circuit, said to be of another statement.
    let mut other = statement;
    other[17] ^= 1 << 40;
    let proof = prove(&c.key, &table, &other);
    assert_eq!(c.stops(&other, &proof), Some(Part::Last), "a public word that is not the statement's");
}

/// A proof that the rows hold, for rows that differ from the program's in one address.
#[test]
fn rows_that_are_not_the_programs() {
    let mut c = Sample::new(6, 64);
    let differs = |t: usize| {
        let gates = &c.key.circuit.gates;
        (0..gates.len()).filter(|r| gates[*r].sv && !gates[*r].cm && gates[*r].addr[t] >= 32).find_map(|r| {
            let mut circuit: Circuit = c.key.circuit.clone();
            circuit.gates[r].addr[t] -= 32;
            let run = circuit.fill(&c.streams).ok()?;
            Some((circuit, run))
        })
    };
    let forged: Vec<_> = (0..4).map(|t| differs(t).expect("another circuit with a run")).collect();
    for (circuit, (table, statement)) in forged {
        let mut key = Key::new(c.key.plan.clone(), circuit).unwrap();
        // With its own name the proof is of another transcript; with the program's, all agrees but the fixed words' tree.
        let proof = prove(&key, &table, &statement);
        assert_eq!(c.stops(&statement, &proof), Some(Part::Cells));
        key.name = c.key.name;
        let proof = prove(&key, &table, &statement);
        assert_eq!(c.stops(&statement, &proof), Some(Part::Read(0)));
    }
}

/// Circuits the prover does not fill: a row that keeps no value and does not come out zero, a read of a row's carries.
#[test]
fn rows_that_do_not_hold() {
    let (circuit, streams) = sample(6, 64);
    circuit.fill(&streams).unwrap();
    assert_eq!(Circuit::read(&circuit.bytes()).unwrap(), circuit);
    let mut c = circuit.clone();
    c.gates[63].kappa ^= 1;
    assert!(c.fill(&streams).unwrap_err().contains("row 63 keeps no value"));
    let mut c = circuit.clone();
    c.gates[40].addr[2] = 32 * 33 + 7;
    assert!(c.fill(&streams).unwrap_err().contains("row 40 reads address 1063"));
    let mut c = circuit;
    c.gates[40].addr[2] = 32 * 33 + 30;
    assert!(c.check().is_err());
}

/// Openings of a round's rows that are not the one the drawn places have. In each every digest sent is a node of the tree.
#[test]
fn rows_not_opened_as_drawn() {
    let Sample { key, streams, mut chain, .. } = Sample::new(6, 64);
    let plan = &key.plan;
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    let bytes = statement_bytes(&statement);
    let proof = prove(&key, &table, &statement);
    chain.check(&bytes, &proof).expect("a good proof");
    // The siblings read together: one fewer, one more, the first one last. The program reads the sibling that is missing where the
    // account's data has ended, which the machine does not let it do.
    let fixed = plan.bytes;
    assert!(proof.len() >= fixed + 64 && (proof.len() - fixed) % 32 == 0);
    let log = chain.end(&bytes, &proof[..proof.len() - 32]).expect_err("the last sibling missing");
    assert!(log.contains("account data too small"), "{log}");
    let mut refused = |p: &[u8], what: &str| assert!(chain.check(&bytes, p).is_err(), "{what}");
    refused(&[&proof[..], &[0u8; 32]].concat(), "32 bytes after the last sibling");
    refused(&[&proof[..], &proof[proof.len() - 32..]].concat(), "the last sibling twice");
    refused(&[&proof[..fixed], &proof[fixed + 32..], &proof[fixed..fixed + 32]].concat(), "the first sibling last");
    for (i, r) in plan.rounds.iter().enumerate() {
        let (at, (row, path)) = (plan.rows_at(i), plan.row(i));
        let rows = at + r.t;
        let whole = row + path;
        // Two rows in each other's place, each with its number and its own siblings.
        let mut p = proof.clone();
        p.swap(at, at + 1);
        let (first, second) = p[rows..rows + 2 * whole].split_at_mut(whole);
        first.swap_with_slice(second);
        refused(&p, "two rows out of the order of their places");
        // A row said to answer another draw, a draw answered twice, a number no draw has.
        let mut p = proof.clone();
        p.swap(at, at + 1);
        refused(&p, "two rows with each other's numbers");
        let mut p = proof.clone();
        p[at + 1] = p[at];
        refused(&p, "one draw answered by two rows");
        for none in [r.t as u8, 255] {
            let mut p = proof.clone();
            p[at + r.t - 1] = none;
            refused(&p, "a number that is no draw's");
        }
        // A row read twice in place of its neighbour.
        let mut p = proof.clone();
        p.copy_within(rows..rows + whole, rows + whole);
        refused(&p, "one row in two places");
    }
    // Proofs made with the rows in another order: every row is a drawn one and every sibling is the tree's, so each hash agrees.
    let orders: [fn(&mut Vec<(usize, usize)>); 3] = [|_| (), |d| d.sort_by(|a, b| b.cmp(a)), |d| {
        d.sort();
        d.swap(7, 8)
    }];
    for order in orders {
        refused(&prove_in(&key, &table, &statement, &mut |_, _| (), &order), "rows in an order that is not that of their places");
    }
}

#[test]
fn a_circuit_of_64() {
    circuit_of(Sample::new(6, 64));
}
#[test]
fn a_circuit_of_128() {
    circuit_of(Sample::new(7, 101));
}
#[test]
fn a_circuit_of_256() {
    circuit_of(Sample::new(8, 256));
}

#[test]
fn a_circuit_that_hashes() {
    circuit_of(Sample::hashed(8, 64));
}

/// A row's own equation is off where the circuit says so and nowhere else.
#[test]
fn rows_that_are_off() {
    let mut c = Sample::hashed(8, 64);
    let (table, statement) = c.key.circuit.fill(&c.streams).unwrap();
    let cell = |r: usize, b: usize, u: usize| b + 32 * u + 2048 * r;
    let base = c.key.circuit.hashing.base as usize;
    let gates = &c.key.circuit.gates;
    // A row with a value that no other row reads.
    let last = (0..gates.len()).rev().find(|r| gates[*r].sv && gates.iter().all(|g| g.addr.iter().all(|a| *a as usize / 32 != *r))).unwrap();
    let copied = gates.iter().find(|g| g.cp).unwrap().addr[1] as usize;
    let mut stops = |fault: &dyn Fn(&mut Vec<u8>)| {
        let mut t = table.clone();
        fault(&mut t);
        let proof = prove(&c.key, &t, &statement);
        c.stops(&statement, &proof)
    };
    assert_eq!(stops(&|_| ()), None, "the circuit's own table");
    assert!(copied / 32 >= base);
    assert_eq!(stops(&|t| t[cell(copied / 32, copied % 32, 5)] ^= 1), Some(Part::Rows), "a word that hashes and that a gate reads");
    assert_eq!(stops(&|t| t[cell(last, 0, 7)] ^= 1), Some(Part::Rows), "a value's bit");
    // The same with the row said to be off, by a table whose fixed cell is not the circuit's; and a row that is off said to be on.
    for (r, value) in [(last, true), (base + 1, false)] {
        let stopped = stops(&|t| {
            t[cell(r, 31, 7)] ^= 1;
            t[cell(r, 0, 7)] ^= value as u8;
        });
        println!("row {r}: {stopped:?}");
        assert!(stopped.is_some(), "row {r} switched");
    }
}

/// Tables whose rows that hash are not the calls', proved as the protocol says: the hashing's check stops each, and the opening one whose fixed
/// cells are not the circuit's.
#[test]
fn rows_that_do_not_hash() {
    let mut c = Sample::hashed(8, 64);
    let (table, statement) = c.key.circuit.fill(&c.streams).unwrap();
    let cell = |r: usize, b: usize, u: usize| b + 32 * u + 2048 * r;
    let base = c.key.circuit.hashing.base as usize;
    let schedule = c.key.circuit.hashing.schedule();
    let last = |kind: Kind| base + schedule.iter().rposition(|h| h.kind == kind).unwrap();
    let gates = c.key.circuit.gates.clone();
    let plan = c.key.plan.clone();
    let mut proved = |fault: &dyn Fn(&mut Vec<u8>)| {
        let mut t = table.clone();
        fault(&mut t);
        let proof = prove(&c.key, &t, &statement);
        (c.stops(&statement, &proof), proof)
    };
    let (stopped, proof) = proved(&|_| ());
    assert_eq!(stopped, None, "the circuit's own table");
    // A cell of each kind of row: an offset of theta, a lane of a state, a word of the capacity.
    for (kind, word) in [(Kind::Theta0, 7), (Kind::Sigma0, 9), (Kind::Absorb, 20), (Kind::First, 20), (Kind::Theta, 7), (Kind::Sigma, 9), (Kind::Out, 20)] {
        assert_eq!(proved(&|t| t[cell(last(kind), word, 5)] ^= 1).0, Some(Part::Hash), "a cell of a row that is {kind:?}");
    }
    assert_eq!(proved(&|t| t[cell(last(Kind::Theta), 12, 40)] += 1).0, Some(Part::Hash), "a carry of a column's sum");
    assert_eq!(proved(&|t| t[cell(last(Kind::Theta), 25, 3)] ^= 1).0, Some(Part::Hash), "lane 0 of a round's input");
    // A word of a tree's message that no gate reads, in a chain's first state: with a cell that is 2 the state's own equation holds, and so
    // does the column's with one more in its carry. The cell is no bit.
    let (row, word) = (last(Kind::First), 5);
    assert!(gates.iter().all(|g| g.addr.iter().all(|a| *a as usize != 32 * row + word)));
    let place = (0..64).find(|u| table[cell(row, word, *u)] == 0).unwrap();
    let no_bit = |t: &mut Vec<u8>| {
        t[cell(row, word, place)] = 2;
        t[cell(row + 1, 10 + word % 5, place)] += 1;
    };
    let mut t = table.clone();
    no_bit(&mut t);
    assert_eq!(dsig_lastproof::hashing::defect(&t, row, word, place), [0, 2]);
    assert_eq!(dsig_lastproof::hashing::defect(&t, row + 1, word % 5, place), [0, 0]);
    assert_eq!(proved(&no_bit).0, Some(Part::Hash), "a first state's cell that is no bit");
    // A last state that is not the round's, in a row said to be of no kind: every equation holds, of a table whose fixed cell is not the
    // one the circuit commits to.
    let stopped = proved(&|t| {
        t[cell(last(Kind::Out), 31, 28)] = 0;
        t[cell(last(Kind::Out), 20, 5)] ^= 1;
    })
    .0;
    assert!(matches!(stopped, Some(Part::Read(_) | Part::Last)), "a row's kind that is not the circuit's: {stopped:?}");
    // Each of the values the check ends on, changed.
    let ends: usize = plan.parts()[..4].iter().sum();
    let s = statement_bytes(&statement);
    for j in 0..42 {
        let mut p = proof.clone();
        p[ends - 24 * (42 - j) + j % 24] ^= 1 << (j % 8);
        assert!(c.chain.check(&s, &p).is_err(), "the hashing's value {j}");
    }
    // And a byte of each of its rounds.
    let start: usize = plan.parts()[..3].iter().sum();
    let k = plan.k;
    for i in 0..11 + k {
        let at = start + if i < k + 5 { 144 * i } else { 144 * (k + 5) + 120 * (i - k - 5) };
        let mut p = proof.clone();
        p[at + 5 * i % 120] ^= 1;
        assert!(c.chain.check(&s, &p).is_err(), "round {i} of the hashing's check");
    }
}

/// A circuit whose transcript takes the opening's lanes, which 64 of its rows hold by columns: its check, in three calls; and a column that is
/// not the lanes'.
#[test]
fn a_circuit_with_lanes() {
    let k = 10;
    let dir = artifacts();
    let file = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let plan_text = String::from_utf8(file("wired-10.plan")).unwrap();
    let (circuit, streams) = sample_lanes(k, 192);
    assert_eq!(Circuit::read(&circuit.bytes()).unwrap(), circuit);
    let key = Key::new(Plan::read(&plan_text).unwrap(), circuit).unwrap();
    let so = file("lanes-10.so");
    assert!(so.windows(key.cap().len()).any(|w| w == key.cap()), "the program is of another circuit");
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    let (base, right) = (key.circuit.hashing.base as usize, key.circuit.lanes.unwrap().1 as usize);
    let cell = |r: usize, b: usize, u: usize| b + 32 * u + 2048 * r;
    // The columns are the lanes' bits.
    assert!((0..64).all(|i| (0..64).all(|u| (0..3).all(|e| table[cell(base + i, e, u)] == table[cell(right + u, e, i)]))));
    let s = statement_bytes(&statement);
    let mut two = Two::new(&so, &plan_text, LIMIT).expect("a plan with cuts");
    let proof = prove(&key, &table, &statement);
    two.hold(&s, &proof);
    let units = two.all().expect("a good proof");
    println!("{units:?} units, {} B of proof, {} B of state", proof.len(), two.size);
    assert_eq!(proof.len() - key.plan.bytes, (proof.len() - key.plan.bytes) / 32 * 32);
    // A bit of a column: nothing but the columns' check reads it.
    for (i, e, u) in [(0, 0, 0), (17, 1, 40), (63, 2, 63)] {
        let mut t = table.clone();
        t[cell(base + i, e, u)] ^= 1;
        two.hold(&s, &prove(&key, &t, &statement));
        assert_eq!(two.all(), Err(2), "bit {u} of word {e} of column {i}");
    }
    // The columns' value, and a hashing's value before it.
    let ends: usize = key.plan.parts()[..4].iter().sum();
    for at in [ends - 1, ends - 24, ends - 25, ends - 24 * 43] {
        let mut p = proof.clone();
        p[at] ^= 1;
        two.hold(&s, &p);
        assert!(two.all().is_err(), "proof byte {at}");
    }
}

/// A check in three calls: each in its turn, on the statement and proof of the first, and none in another's.
#[test]
fn a_check_in_three_calls() {
    let Sample { key, streams, .. } = Sample::hashed(10, 800);
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    let (proof, statement) = (prove(&key, &table, &statement), statement_bytes(&statement));
    let file = |name: &str| std::fs::read(artifacts().join(name)).unwrap();
    let mut two = Two::new(&file("hashed-10.so"), std::str::from_utf8(&file("wired-10.plan")).unwrap(), LIMIT).expect("a plan with cuts");
    assert_eq!(two.parts, [FIRST[0], SECOND[0], THIRD[0]]);
    two.hold(&statement, &proof);
    let units = two.all().expect("a good proof");
    println!("{units:?} units, {} B of proof, {} B of state", proof.len(), two.size);
    let done = two.state();
    assert_eq!(done[..NAME], 2u64.to_le_bytes());
    assert_eq!(done[NAME..NAME + 32], key.name);
    assert_eq!(done[SAID..HEAP], statement);
    for part in [FIRST, SECOND, THIRD, &[4], &[5]] {
        two.refuses(two.instruction(STATE, part), "a part of a check that is done");
    }
    // Only the part that is next runs, and only the last says what was checked.
    let mut states = vec![vec![0; two.size]];
    for (i, part) in [FIRST, SECOND].into_iter().enumerate() {
        two.set(states[i].clone());
        two.call(part).expect("a part in its turn");
        states.push(two.state());
        assert!(states[i + 1][SAID..HEAP].iter().all(|b| *b == 0), "no statement before the check is done");
    }
    assert_eq!([&states[1][..NAME], &states[2][..NAME]], [1u64.to_le_bytes(), 3u64.to_le_bytes()]);
    for (i, state) in states.iter().enumerate() {
        for (j, part) in [FIRST, SECOND, THIRD].into_iter().enumerate().filter(|(j, _)| *j != i) {
            two.set(state.clone());
            two.refuses(two.instruction(STATE, part), &format!("part {j} where part {i} is next"));
        }
    }
    // Another statement or proof under a later part, and a state that is not of this one.
    let places = places(&key.plan, &proof);
    for (state, part) in [(&states[1], SECOND), (&states[2], THIRD)] {
        for at in places.iter().step_by(5) {
            let mut p = proof.clone();
            p[*at] ^= 1;
            two.hold(&statement, &p);
            two.set(state.clone());
            two.refuses(two.instruction(STATE, part), &format!("proof byte {at}"));
        }
        let mut s = statement.clone();
        s[100] ^= 1;
        two.hold(&s, &proof);
        two.refuses(two.instruction(STATE, part), "another statement");
        two.hold(&statement, &proof);
        for at in (NAME..OPENER).step_by(7) {
            let mut other = state.clone();
            other[at] ^= 1;
            two.set(other);
            two.refuses(two.instruction(STATE, part), &format!("byte {at} of what the state is of"));
        }
    }
    // A proof changed from the start is stopped by one part or another.
    let mut stopped = [0; 3];
    for at in &places {
        let mut p = proof.clone();
        p[*at] ^= 1;
        two.hold(&statement, &p);
        stopped[two.all().expect_err(&format!("proof byte {at}"))] += 1;
    }
    println!("stopped by each part: {stopped:?}");
    assert!(stopped[0] > 10 && stopped[1] > 10);
}

/// The circuit of `2^9` rows, its proof, and its program in two calls.
fn cut_circuit() -> (Key, Vec<u8>, Vec<u8>, Two) {
    let Sample { key, streams, .. } = Sample::new(9, 400);
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    let proof = prove(&key, &table, &statement);
    let file = |name: &str| std::fs::read(artifacts().join(name)).unwrap();
    let two = Two::new(&file("wired-9.so"), std::str::from_utf8(&file("wired-9.plan")).unwrap(), LIMIT).expect("a plan with a cut");
    (key, statement_bytes(&statement), proof, two)
}

/// Some places in each part of a proof, the commitments and rows of each round among them.
fn places(plan: &Plan, proof: &[u8]) -> Vec<usize> {
    let mut ends = vec![0];
    plan.parts().iter().for_each(|p| ends.push(ends.last().unwrap() + p));
    (0..plan.rounds.len()).for_each(|i| ends.extend([plan.rows_at(i), plan.rows_at(i) + plan.rounds[i].t]));
    ends.extend([plan.bytes, proof.len()]);
    ends.windows(2).flat_map(|e| (0..6).map(move |i| e[0] + (e[1] - e[0]) * i / 6)).chain([proof.len() - 1]).collect()
}

/// The two halves in order, in transactions of the usual limit, the state account made in the first; and each half where it is not its turn.
#[test]
fn a_check_in_two_calls() {
    let (key, statement, proof, mut two) = cut_circuit();
    two.hold(&statement, &proof);
    // An account made for the program in the transaction of the first half: nobody else can have used it before.
    let state = Keypair::new();
    let mut data = vec![0u8; 4];
    data.extend(two.chain.svm.minimum_balance_for_rent_exemption(two.size).to_le_bytes());
    data.extend((two.size as u64).to_le_bytes());
    data.extend(PROGRAM.to_bytes());
    let payer = two.chain.payer.pubkey();
    let make = Instruction { program_id: Address::default(), accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(state.pubkey(), true)], data };
    let (first, second) = (two.instruction(state.pubkey(), FIRST), two.instruction(state.pubkey(), SECOND));
    let held = |two: &Two| two.chain.svm.get_account(&state.pubkey()).unwrap().data;
    let one = two.chain.run(&[make, first.clone()], &[&state]).expect("the first half").compute_units_consumed;
    let half = held(&two);
    assert_eq!(half[..NAME], 1u64.to_le_bytes());
    assert_eq!(half[OPENER..SAID], payer.to_bytes());
    assert!(half[SAID..HEAP].iter().all(|b| *b == 0), "no statement before the check is done");
    two.refuses(first.clone(), "the first half twice");
    let other = two.chain.run(&[second.clone()], &[]).expect("the second half").compute_units_consumed;
    // What another program reads: the word, the plan and circuit, the statement.
    let done = held(&two);
    assert_eq!(done[..NAME], 2u64.to_le_bytes());
    assert_eq!(done[NAME..NAME + 32], key.name);
    assert_eq!(done[SAID..HEAP], statement);
    println!("{one} and {other} units, {} B of state", two.size);
    two.refuses(second, "the second half twice");
    two.refuses(first, "the first half of a check that is done");
    two.refuses_second("the second half without the first");
}

/// Between the halves the first account is another's to write: a second half on anything but what the first half read is refused.
#[test]
fn a_statement_or_proof_changed_between_the_calls() {
    let (key, statement, proof, mut two) = cut_circuit();
    two.hold(&statement, &proof);
    two.call(FIRST).expect("the first half");
    let saved = two.state();
    for at in 0..statement.len() / 8 {
        let mut s = statement.clone();
        s[8 * at + at % 8] ^= 1 << (at % 7);
        two.hold(&s, &proof);
        two.refuses_second(&format!("the statement's word {at}"));
    }
    let places = places(&key.plan, &proof);
    for at in &places {
        let mut p = proof.clone();
        p[*at] ^= 1;
        two.hold(&statement, &p);
        two.refuses_second(&format!("proof byte {at}"));
    }
    two.hold(&statement, &proof[..proof.len() - 32]);
    two.refuses_second("the last sibling missing");
    two.hold(&statement, &[&proof[..], &[0; 32]].concat());
    two.refuses_second("32 bytes after the last sibling");

    // With the digest of the changed bytes put in its place: the second half reads again, of what the first has read, the commitment to
    // the table after the cut's round and nothing else.
    let cut = 1;
    let end = key.plan.rows_at(cut) + key.plan.rounds[cut].t * (1 + key.plan.row(cut).0 + key.plan.row(cut).1);
    let after = key.plan.rows_at(cut) - 8 - 24 - (32 << key.plan.rounds[cut + 1].cap);
    let commitment = after..after + (32 << key.plan.rounds[cut + 1].cap);
    // The siblings the two rounds before the cut read together, whose number is in the saved heap.
    let pool = u64::from_le_bytes(saved[HEAP + 96..][..8].try_into().unwrap()) as usize - (0x400000060 + 64 + statement.len());
    assert!((key.plan.bytes..proof.len()).contains(&pool));
    let mut kept = [0; 2];
    // A node of the commitment may have no row under it, so its bytes are changed together, below.
    for at in places.iter().copied().filter(|at| !commitment.contains(at)) {
        let mut p = proof.clone();
        p[at] ^= 1;
        two.hold(&statement, &p);
        let mut state = saved.clone();
        state[DIGEST..OPENER].copy_from_slice(&Sha256::new().chain_update(&statement).chain_update(&p).finalize());
        two.set(state);
        let read = (end..key.plan.bytes).contains(&at) || at >= pool;
        assert_eq!(two.call(SECOND).is_err(), read, "proof byte {at}");
        kept[read as usize] += 1;
    }
    assert!(kept.iter().all(|n| *n > 10), "{kept:?}");
    let mut p = proof.clone();
    commitment.for_each(|at| p[at] ^= 1);
    two.hold(&statement, &p);
    let mut state = saved.clone();
    state[DIGEST..OPENER].copy_from_slice(&Sha256::new().chain_update(&statement).chain_update(&p).finalize());
    two.set(state);
    two.refuses_second("another commitment");

    two.hold(&statement, &proof);
    two.set(saved);
    two.call(SECOND).expect("the second half, after all that");
}

/// A proof with a changed bit from the start stops one half or the other.
#[test]
fn a_changed_proof_in_two_calls() {
    let (key, statement, proof, mut two) = cut_circuit();
    let mut stopped = [0; 2];
    for at in places(&key.plan, &proof) {
        let mut p = proof.clone();
        p[at] ^= 1;
        two.hold(&statement, &p);
        two.set(vec![0; two.size]);
        let half = two.call(FIRST).is_ok() as usize;
        stopped[half] += 1;
        assert!(half == 0 || two.call(SECOND).is_err(), "proof byte {at}");
    }
    println!("{} stopped by the first half, {} by the second", stopped[0], stopped[1]);
    assert!(stopped.iter().all(|n| *n > 10));
}

/// State accounts that are not what this proof's first half left, and instructions of another form.
#[test]
fn a_state_that_is_not_the_first_halfs() {
    let (key, statement, proof, mut two) = cut_circuit();
    // Another statement's proof, of the same circuit.
    let (_, mut streams) = sample(9, 400);
    streams.iter_mut().for_each(|s| s.iter_mut().for_each(|w| *w = w.rotate_left(7) ^ 0x9e37));
    let (table, words) = key.circuit.fill(&streams).expect("a run on other streams");
    let (other, its) = (prove(&key, &table, &words), statement_bytes(&words));
    assert_ne!(its, statement);
    two.hold(&its, &other);
    two.call(FIRST).expect("the other proof's first half");
    let others = two.state();
    two.hold(&statement, &proof);
    two.refuses_second("the state of another proof's first half");

    two.set(vec![0; two.size]);
    two.call(FIRST).expect("the first half");
    let saved = two.state();
    assert_ne!(saved, others);
    for at in 0..OPENER {
        let mut s = saved.clone();
        s[at] ^= 1;
        two.set(s);
        two.refuses_second(&format!("byte {at} of what the state is of"));
    }
    // The same bytes at another address.
    let elsewhere = Address::new_from_array([0x23; 32]);
    two.chain.put(elsewhere, PROGRAM, [&[0u8; 64][..], &statement, &proof].concat());
    two.set(saved.clone());
    let (its, writes) = (AccountMeta::new_readonly(PROOF, false), AccountMeta::new(STATE, false));
    let with = |accounts: Vec<AccountMeta>, data: &[u8]| Instruction { program_id: PROGRAM, accounts, data: data.to_vec() };
    two.refuses(with(vec![AccountMeta::new_readonly(elsewhere, false), writes.clone()], SECOND), "the proof in another account");

    let zeros = vec![0; two.size];
    for (half, state) in [(FIRST, &zeros), (SECOND, &saved)] {
        let rest = two.opener(half);
        let with = |accounts: Vec<AccountMeta>| Instruction { program_id: PROGRAM, accounts: [accounts, rest.clone()].concat(), data: half.to_vec() };
        two.chain.put(STATE, Address::new_from_array([0x44; 32]), state.clone());
        two.refuses(two.instruction(STATE, half), "a state account of another program");
        two.set([&state[..], &[0; 8]].concat());
        two.refuses(two.instruction(STATE, half), "a state account too long");
        two.set(state[..state.len() - 8].to_vec());
        two.refuses(two.instruction(STATE, half), "a state account too short");
        two.set(state.clone());
        two.refuses(with(vec![its.clone(), AccountMeta::new_readonly(STATE, false)]), "a state account that may not be written");
        two.refuses(with(vec![its.clone()]), "no state account");
        two.refuses(with(vec![its.clone(), its.clone()]), "the proof's account twice");
        two.refuses(with(vec![its.clone(), writes.clone(), its.clone()]), "an account too many");
        two.refuses(two.instruction(STATE, &[half, &[0]].concat()), "two bytes of data");
        two.refuses(two.instruction(STATE, &[]), "no data");
        two.refuses(two.instruction(STATE, THIRD), "a part that this check has not");
    }
    two.set(zeros);
    let unsigned = AccountMeta::new_readonly(elsewhere, false);
    two.refuses(with(vec![its, writes, unsigned], FIRST), "an opener who did not sign");
    two.set(saved);
    two.call(SECOND).expect("the second half, after all that");
}

/// The opener, and nobody else, closes a state account, whether the check is done or not: its lamports go to the recipient, and nothing that
/// reads as a check, or could be finished to one, is left.
#[test]
fn a_state_account_closed() {
    let (_, statement, proof, mut two) = cut_circuit();
    two.hold(&statement, &proof);
    let (opener, other) = (Keypair::new(), Keypair::new());
    let to = Address::new_from_array([0x55; 32]);
    let [signed, others] = [&opener, &other].map(|k| AccountMeta::new_readonly(k.pubkey(), true));
    let recipient = AccountMeta::new(to, false);
    let mut first = two.instruction(STATE, FIRST);
    first.accounts[2] = signed.clone();
    let held = |two: &Two, at: Address| two.chain.svm.get_account(&at).map_or(0, |a| a.lamports);

    two.refuses_signed(Two::close(signed.clone(), recipient.clone()), &[&opener], "a check nobody opened");
    for done in [false, true] {
        two.set(vec![0; two.size]);
        two.chain.run(&[first.clone()], &[&opener]).expect("the first half");
        if done {
            two.call(SECOND).expect("the second half");
        }
        let before = two.state();
        two.refuses_signed(Two::close(others.clone(), recipient.clone()), &[&other], "another signer");
        two.refuses(Two::close(AccountMeta::new_readonly(opener.pubkey(), false), recipient.clone()), "the opener without a signature");
        two.refuses_signed(Two::close(signed.clone(), AccountMeta::new(STATE, false)), &[&opener], "the state account as recipient");
        two.refuses_signed(Two::close(signed.clone(), AccountMeta::new_readonly(to, false)), &[&opener], "a recipient that may not be written");
        let mut two_accounts = Two::close(signed.clone(), recipient.clone());
        two_accounts.accounts.pop();
        two.refuses_signed(two_accounts, &[&opener], "no recipient");
        assert_eq!(two.state(), before);

        // The recipient another account, then the opener itself.
        for recipient in [recipient.clone(), AccountMeta::new(opener.pubkey(), true)] {
            two.set(before.clone());
            let (lamports, had) = (held(&two, STATE), held(&two, recipient.pubkey));
            let units = two.chain.run(&[Two::close(signed.clone(), recipient.clone())], &[&opener]).expect("closing").compute_units_consumed;
            println!("closing: {units} units");
            assert_eq!(held(&two, recipient.pubkey), had + lamports);
            assert!(two.chain.svm.get_account(&STATE).is_none_or(|a| a.lamports == 0 && a.data.iter().all(|b| *b == 0)));
            two.refuses_second("a second half after closing");
            two.refuses_signed(Two::close(signed.clone(), recipient), &[&opener], "closing twice");
        }

        // Given lamports again in the transaction that closes it, the account stays, and is as it was first made.
        two.set(before);
        let payer = two.chain.payer.pubkey();
        let mut data = 2u32.to_le_bytes().to_vec();
        data.extend(200_000_000u64.to_le_bytes());
        let give = Instruction { program_id: Address::default(), accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(STATE, false)], data };
        two.chain.run(&[Two::close(signed.clone(), recipient.clone()), give], &[&opener]).expect("closing, and lamports after it");
        assert_eq!(two.state(), vec![0; two.size]);
        two.refuses_second("a second half on an account closed and kept");
    }
}

/// The check of a proof made elsewhere: `LAST_PROOF_OF` is a directory with `lastproof.statement`, `lastproof.proof`, `last-proof.plan` (the
/// plan's file), `last-proof.so`, and `marked.so`. Says the units of each part. Several calls are held to a transaction's limit each; one is not.
/// A check in several calls is then refused with a changed word of the statement and with a changed byte in the middle of the proof, and so is
/// the statement and proof of the directory `LAST_PROOF_OTHER`, of another circuit, if that is set.
#[test]
#[ignore = "reads LAST_PROOF_OF"]
fn a_proof_made_elsewhere() {
    let dir = std::path::PathBuf::from(std::env::var_os("LAST_PROOF_OF").expect("LAST_PROOF_OF"));
    let file = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let (statement, proof) = (file("lastproof.statement"), file("lastproof.proof"));
    let plan = String::from_utf8(file("last-proof.plan")).unwrap();
    println!("{} B of proof, {} transactions of 3,600 B", proof.len(), proof.len().div_ceil(3_600));
    let between = |left: &[u64]| left.windows(2).map(|w| w[0] - w[1]).collect::<Vec<_>>();
    if let Some(mut two) = Two::new(&file("last-proof.so"), &plan, LIMIT) {
        two.hold(&statement, &proof);
        let units = two.all().expect("a good proof");
        println!("{units:?} units, {} B of state", two.size);
        assert_eq!(two.state()[SAID..HEAP], statement);
        let mut marked = Two::new(&file("marked.so"), &plan, LIMIT).unwrap();
        marked.hold(&statement, &proof);
        for part in marked.parts.clone() {
            let left = marks(&marked.call(&[part]).expect("a good proof").logs);
            println!("units before the first mark {}, between marks {:?}", LIMIT - left[0], between(&left));
        }
        let mut refused = |statement: &[u8], proof: &[u8], what: &str| {
            two.hold(statement, proof);
            let call = two.all().expect_err(what);
            println!("{what}: refused by call {}", call + 1);
        };
        let mut other = statement.clone();
        other[8 * 17 + 3] ^= 0x10;
        refused(&other, &proof, "a changed word of the statement");
        let mut other = proof.clone();
        other[proof.len() / 2] ^= 1;
        refused(&statement, &other, "a changed byte in the middle of the proof");
        if let Some(dir) = std::env::var_os("LAST_PROOF_OTHER").map(std::path::PathBuf::from) {
            let file = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
            refused(&file("lastproof.statement"), &file("lastproof.proof"), "the statement and proof of another circuit");
        }
    } else {
        let units = Chain::new(&file("last-proof.so")).check(&statement, &proof).expect("a good proof");
        println!("{units} units; between marks {:?}", between(&Chain::new(&file("marked.so")).marks(&statement, &proof)));
    }
}

/// The same statement and circuit key on both devices. Execute the bytes
/// from the GPU with the actual emitted program, including the cut check.
#[cfg(feature = "vulkan")]
#[test]
fn vulkan_proofs_are_identical_and_accepted() {
    let device = dsig_vulkan::Device::open().expect("a Vulkan device for the GPU gate");
    let dir = artifacts();
    // 1. Differential check of hashed::alone_gpu across selected cuts covering immediate bound
    //    (cut=1), packed+bound transitions, and all-packed (cut=k), exercising LastHashedR0
    //    (digits and non-digit bytes), Packed mode, Bound mode, in-place Bound folds, and all
    //    three Ended fields (point, rows, values).
    {
        let (c, streams) = sample_hashed(8, 64);
        let (table, _) = c.fill(&streams).unwrap();
        let cpu = dsig_lastproof::hashed::alone_ended(&table, 8, true, [7; 32]);
        for cut in [1, 2, 3, 4, 8] {
            let gpu = dsig_lastproof::hashed::alone_gpu(&device, &table, 8, Some(cut), [7; 32]).unwrap();
            assert_eq!(gpu, cpu, "hashed::alone_gpu mismatch on sample_hashed(8) at cut={cut}");
        }
        // Arbitrary random multi-kind table with both digit (<5) and non-digit (0..255) bytes.
        let mut next = dsig_lastproof::circuit::random(11);
        let mut rand_digits: Vec<u8> = (0..1 << (11 + 6)).map(|_| (next() % 5) as u8).collect();
        for cut in [1, 2, 3, 6] {
            let cpu = dsig_lastproof::hashed::alone_ended(&rand_digits, 6, true, [19; 32]);
            let gpu = dsig_lastproof::hashed::alone_gpu(&device, &rand_digits, 6, Some(cut), [19; 32]).unwrap();
            assert_eq!(gpu, cpu, "hashed::alone_gpu mismatch on random digit table at cut={cut}");
        }
        for b in rand_digits.iter_mut().step_by(17) {
            *b = (next() % 256) as u8;
        }
        let cpu_raw = dsig_lastproof::hashed::alone_ended(&rand_digits, 6, false, [23; 32]);
        for cut in [1, 3, 6] {
            let gpu_raw = dsig_lastproof::hashed::alone_gpu(&device, &rand_digits, 6, Some(cut), [23; 32]).unwrap();
            assert_eq!(gpu_raw, cpu_raw, "hashed::alone_gpu mismatch on non-digit byte table at cut={cut}");
        }
    }
    // Past 4,096 pairs a workgroup takes several, and past 65,535 workgroups a dispatch is a grid of rows: neither happens at the sizes
    // above. The cut is the prover's own.
    {
        let (c, streams) = sample_hashed(14, 64);
        let (table, _) = c.fill(&streams).unwrap();
        let cpu = dsig_lastproof::hashed::alone_ended(&table, 14, true, [29; 32]);
        let gpu = dsig_lastproof::hashed::alone_gpu(&device, &table, 14, None, [29; 32]).unwrap();
        assert!(gpu == cpu, "hashed::alone_gpu mismatch on sample_hashed(14)");
    }
    // 2. Full wired proofs + emitted Solana verifier acceptance across wired, hashed, and lanes circuits.
    for (k, used, kind) in [(6, 64, "wired"), (8, 256, "wired"), (10, 800, "hashed"), (10, 192, "lanes")] {
        let (circuit, streams) = match kind {
            "hashed" => sample_hashed(k, used),
            "lanes" => dsig_lastproof::circuit::sample_lanes(k, used),
            _ => sample(k, used),
        };
        let plan = std::fs::read_to_string(dir.join(format!("wired-{k}.plan"))).unwrap();
        let key = Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
        let (table, statement) = key.circuit.fill(&streams).unwrap();
        let cpu = prove(&key, &table, &statement);
        let start = std::time::Instant::now();
        let gpu = dsig_lastproof::wired::prove_gpu(&device, &key, &table, &statement).unwrap();
        let elapsed = start.elapsed();
        assert!(dsig_lastproof::wired::prove_gpu(&device, &key, &table[1..], &statement).is_err());
        println!("k={k} ({kind}) GPU {:?}, {} bytes, peak {} B", elapsed, gpu.len(), device.meter().vram_peak);
        assert_eq!(cpu.len(), gpu.len());
        assert_eq!(cpu.iter().zip(&gpu).position(|(x, y)| x != y), None, "first differing byte at k={k} ({kind})");
        let so = std::fs::read(dir.join(format!("{kind}-{k}.so"))).unwrap();
        let said = statement_bytes(&statement);
        if let Some(mut check) = Two::new(&so, &plan, LIMIT) {
            check.hold(&said, &gpu);
            check.all().expect("all cuts accepted");
        } else {
            Chain::with_limit(&so, LIMIT).check(&said, &gpu).expect("accepted");
        }
    }
}

/// A recorded custody-room run (the four streams of its native proof).
/// The CPU reference may be made on a separate build machine with
/// `last-proof-wired prove wired-18.plan DIR` and the same emitted rows.
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "requires LAST_PROOF_CUSTODY with streams.bin and a CPU reference, and a hardware GPU"]
fn vulkan_custody_proof_matches_the_recording() {
    let dir = std::path::PathBuf::from(std::env::var_os("LAST_PROOF_CUSTODY").expect("custody recording"));
    let files = artifacts();
    let circuit = Circuit::read(&std::fs::read(files.join("last_proof.rows")).unwrap()).unwrap();
    let plan = std::fs::read_to_string(files.join(format!("wired-{}.plan", circuit.k))).unwrap();
    let key = Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
    let streams = dsig_lastproof::circuit::read_streams(&std::fs::read(dir.join("streams.bin")).unwrap()).unwrap();
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    let device = dsig_vulkan::Device::open_lastproof().unwrap();
    let start = std::time::Instant::now();
    let proof = dsig_lastproof::wired::prove_gpu(&device, &key, &table, &statement).unwrap();
    println!("k={} {:?}, peak {} B, {:?}", key.plan.k, start.elapsed(), device.meter().vram_peak, device.transfer_stats());
    assert!(device.meter().vram_peak < 4u64 << 30);
    assert!(proof == std::fs::read(dir.join("lastproof.proof")).unwrap(), "CPU and GPU differ");
    let mut check = Two::new(&std::fs::read(files.join("last_proof.so")).unwrap(), &plan, LIMIT).unwrap();
    check.hold(&statement_bytes(&statement), &proof);
    println!("accepted in {:?} units", check.all().unwrap());
}
