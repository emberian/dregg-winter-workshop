// SPDX-License-Identifier: AGPL-3.0-or-later
//! A last proof checked by the program Lean writes, in LiteSVM with the features active on mainnet.
//!
//! The programs are in `artifacts` (`scripts/emit-all solift/last-proof`), or where `LAST_PROOF` says.

use dsig_lastproof::prover::{Plan, prove};
use dsig_lastproof::run::Run;
use litesvm::LiteSVM;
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
        // The meter is let run past a transaction's limit, so that a check which needs more says how much; `run_of` holds it to the limit.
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
        let data = [&[0u8; 64][..], statement, proof].concat();
        self.svm.set_account(PROOF, Account { lamports: 1 << 40, data, owner: PROGRAM, executable: false, rent_epoch: u64::MAX }).unwrap();
        let ix = Instruction { program_id: PROGRAM, accounts: vec![AccountMeta::new_readonly(PROOF, false)], data: vec![] };
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&[ix], Some(&self.payer.pubkey()), &[&self.payer], self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|r| r.compute_units_consumed).map_err(|e| {
            let log = e.meta.logs.join("\n");
            assert!(log.contains("reading 8 bytes at address 0xdead00000000"), "{log}");
            log.split(" consumed ").nth(1).and_then(|l| l.split(' ').next()).unwrap().parse().unwrap()
        })
    }
}

fn artifacts() -> std::path::PathBuf {
    std::env::var_os("LAST_PROOF").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts").into(), std::path::PathBuf::from)
}

fn run_of(k: usize) {
    let dir = artifacts();
    let plan = Plan::read(&std::fs::read_to_string(dir.join(format!("last-proof-{k}.plan"))).unwrap()).unwrap();
    // `LAST_PROOF_SAVE`: keep the proof there, and read it back when it is there.
    let kept = std::env::var_os("LAST_PROOF_SAVE").map(|d| std::path::PathBuf::from(d).join(format!("run-{k}.proof")));
    let mut chain = Chain::new(&std::fs::read(dir.join(format!("last-proof-{k}.so"))).unwrap());
    let run = Run::new(k, [3, 5, 7], [11 << 40, 13, 17 << 60], [19, 23 << 32, 29]);
    let clock = std::time::Instant::now();
    let proof = kept.as_ref().and_then(|p| std::fs::read(p).ok()).unwrap_or_else(|| prove(&plan, &run));
    let took = clock.elapsed();
    if let Some(p) = kept {
        std::fs::write(p, &proof).unwrap();
    }
    let units = chain.check(&run.statement(), &proof).expect("a good proof");
    println!("2^{k} values: {units} units, {} B of proof, {} transactions of 3,600 B, proved in {took:.2?}", proof.len(), proof.len().div_ceil(3_600));

    assert!(units <= LIMIT, "{units} units are more than a transaction may take");

    // Another last value, and one changed bit in each part of the proof.
    for at in (0..96).step_by(11) {
        let mut s = run.statement();
        s[at] ^= 1;
        assert!(chain.check(&s, &proof).is_err(), "statement byte {at}");
    }
    for at in (0..proof.len()).step_by(proof.len() / 151) {
        let mut p = proof.clone();
        p[at] ^= 1;
        assert!(chain.check(&run.statement(), &p).is_err(), "proof byte {at}");
    }
}

/// Provers that commit to a table which is not a run's and follow the protocol from there: hashes, paths and foldings all agree, and
/// what stops each is the check its fault is for.
#[test]
fn a_table_that_is_not_a_run() {
    let dir = artifacts();
    let plan = Plan::read(&std::fs::read_to_string(dir.join("last-proof-6.plan")).unwrap()).unwrap();
    let so = std::fs::read(dir.join("last-proof-6.so")).unwrap();
    let units = |fault: fn(&mut Run)| {
        let mut run = Run::new(6, [1, 2, 3], [4, 5, 6], [7, 8, 9]);
        fault(&mut run);
        Chain::new(&so).check(&run.statement(), &prove(&plan, &run))
    };
    let whole = units(|_| ()).expect("a run");
    // A cell no equation reads may hold any digit, and no cell may hold anything else.
    units(|r| r.table[63 << 11 | 200] = 4).expect("a digit in a cell that stands in no equation");
    let cell = units(|r| r.table[63 << 11 | 200] = 5).expect_err("a cell that is not a digit");
    assert_eq!(units(|r| r.table[50 << 11 | 2 * 512 + 100] += 5), Err(cell), "a carry's digit past four");
    let row = units(|r| r.table[9 << 11 | 77] ^= 1).expect_err("a bit of a value");
    assert_eq!(units(|r| r.table[9 << 11 | 77] += 2), Err(row), "a value's digit of the same parity");
    assert_eq!(units(|r| r.table[30 << 11 | 256 + 5] ^= 1), Err(row), "a bit of a quotient");
    assert_eq!(units(|r| r.table[50 << 11 | 3 * 512 + 100] ^= 1), Err(row), "a carry");
    let end = units(|r| r.values.last_mut().unwrap()[1] ^= 1 << 9).expect_err("another last value");
    println!("stopped after: cells {cell}, rows {row}, the end {end}; a run takes {whole}");
    // The cells' check comes first, then the rows', and the ends are in the last comparison.
    assert!(cell < row && row < whole / 2 && end > whole - 1_000);
}

#[test]
fn a_run_of_64() {
    run_of(6);
}
#[test]
fn a_run_of_256() {
    run_of(8);
}
#[test]
fn a_run_of_1024() {
    run_of(10);
}
/// The prover takes some 7 GB.
#[test]
#[ignore = "7 GB"]
fn a_run_of_32768() {
    run_of(15);
}
