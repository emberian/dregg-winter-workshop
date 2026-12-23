// SPDX-License-Identifier: AGPL-3.0-or-later
//! A last proof checked by the program Lean writes, in LiteSVM with the features active on mainnet.
//!
//! A program is of one circuit, by the commitment in its read-only data. Those of the sample circuits are in `artifacts`
//! (`scripts/emit-all solift/last-proof`), or where `LAST_PROOF` says: for `2^k` rows `wired-<k>.plan`, `wired-<k>.so`, and `marked-<k>.so`,
//! which logs the units left after each part of the check.

use dsig_lastproof::circuit::{Circuit, Gate, Streams, WORDS, sample};
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired::{Key, prove, prove_in, statement_bytes};
use litesvm::LiteSVM;
use litesvm::types::TransactionResult;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const PROGRAM: Address = Address::new_from_array([0xA5; 32]);
const PROOF: Address = Address::new_from_array([0x22; 32]);

/// What a transaction may take.
const LIMIT: u64 = 1_400_000;

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
}

impl Chain {
    fn new(so: &[u8]) -> Chain {
        // The meter is let run past a transaction's limit, so that a check which needs more says how much; `circuit_of` holds it to the limit.
        let mut budget = ComputeBudget::new_with_defaults(false);
        budget.compute_unit_limit = 10 * LIMIT;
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
            assert!(log.contains("reading 8 bytes at address 0xdead00000000"), "{log}");
            log.split(" consumed ").nth(1).and_then(|l| l.split(' ').next()).unwrap().parse().unwrap()
        })
    }
    /// How many parts of the check a marked program ended before it stopped, and the units left at each.
    fn marks(&mut self, statement: &[u8], proof: &[u8]) -> Vec<u64> {
        let log = self.send(statement, proof).map_or_else(|e| e.meta.logs, |r| r.logs);
        log.iter().filter_map(|l| l.strip_prefix("Program consumption: ")?.split(' ').next()?.parse().ok()).collect()
    }
    /// The units the check took, or the log of the transaction that failed.
    fn end(&mut self, statement: &[u8], proof: &[u8]) -> Result<u64, String> {
        self.send(statement, proof).map(|r| r.compute_units_consumed).map_err(|e| e.meta.logs.join("\n"))
    }
    fn send(&mut self, statement: &[u8], proof: &[u8]) -> TransactionResult {
        let data = [&[0u8; 64][..], statement, proof].concat();
        self.svm.set_account(PROOF, Account { lamports: 1 << 40, data, owner: PROGRAM, executable: false, rent_epoch: u64::MAX }).unwrap();
        let ix = Instruction { program_id: PROGRAM, accounts: vec![AccountMeta::new_readonly(PROOF, false)], data: vec![] };
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&[ix], Some(&self.payer.pubkey()), &[&self.payer], self.svm.latest_blockhash());
        self.svm.send_transaction(tx)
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
    [Part::Start, Part::Cells, Part::Rows, Part::Reads, Part::Wires, Part::Public].into_iter().chain(rounds).chain([Part::Sent, Part::Weights, Part::Last]).collect()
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
        let dir = artifacts();
        let file = |name: String| std::fs::read(dir.join(&name)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let plan = Plan::read(&String::from_utf8(file(format!("wired-{k}.plan"))).unwrap()).unwrap();
        let (circuit, streams) = sample(k, used);
        let key = Key::new(plan, circuit).unwrap();
        let [so, marked] = ["wired", "marked"].map(|name| file(format!("{name}-{k}.so")));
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

fn circuit_of(k: usize, used: usize) {
    let mut c = Sample::new(k, used);
    let (table, statement) = c.key.circuit.fill(&c.streams).unwrap();
    let clock = std::time::Instant::now();
    let proof = prove(&c.key, &table, &statement);
    let took = clock.elapsed();
    let s = statement_bytes(&statement);
    let units = c.chain.check(&s, &proof).expect("a good proof");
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
    circuit_of(6, 64);
}
#[test]
fn a_circuit_of_128() {
    circuit_of(7, 101);
}
#[test]
fn a_circuit_of_256() {
    circuit_of(8, 256);
}

/// The check of a proof made elsewhere: `LAST_PROOF_OF` is a directory with `lastproof.statement`, `lastproof.proof`, `last-proof.so`, and
/// `marked.so`. Says the units of each part, and does not hold them to a transaction's limit.
#[test]
#[ignore = "reads LAST_PROOF_OF"]
fn a_proof_made_elsewhere() {
    let dir = std::path::PathBuf::from(std::env::var_os("LAST_PROOF_OF").expect("LAST_PROOF_OF"));
    let file = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let (statement, proof) = (file("lastproof.statement"), file("lastproof.proof"));
    let units = Chain::new(&file("last-proof.so")).check(&statement, &proof).expect("a good proof");
    println!("{units} units, {} B of proof, {} transactions of 3,600 B", proof.len(), proof.len().div_ceil(3_600));
    let left = Chain::new(&file("marked.so")).marks(&statement, &proof);
    println!("units spent between marks: {:?}", left.windows(2).map(|w| w[0] - w[1]).collect::<Vec<_>>());
}
