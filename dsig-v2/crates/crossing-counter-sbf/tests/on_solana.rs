// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter goes down to an instance and comes home, on Solana: the bridge program and the counter in LiteSVM (Lean `PanZk.Zkvm.AccountHomes`).
//! What the instance does between is the exit and the settled state these tests write into the vault's own records.
//!
//! Needs `../solana-squared-sbf/target/deploy/solana_squared_sbf.so` (or `SOLANA_SQUARED_SBF_SO`) and `artifacts/crossing_counter.so`.

use dsig_solana_wire::bridge_vault::{self as v, EXIT_DEPTH, exit_leaf, exit_root_of_path};
use dsig_solana_wire::claim_run::{BRIDGE, bytes, dg};
use dsig_solana_wire::crossing::*;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::places::{among, digit, place};
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, EMPTY_DATA, RUN_LEN, RUN_SEED, Run, SIG_CHAINS, ZERO, carried, chain_from, wide};
use dsig_solana_wire::{vault_floor, wind_out};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[path = "on_solana/ledger.rs"]
mod ledger;
#[path = "on_solana/tokens.rs"]
mod tokens;

const PROGRAM: Address = Address::new_from_array([97; 32]);
const COUNTERS: Address = Address::new_from_array([0xC0; 32]);
const COUNTER: Address = Address::new_from_array([0xC1; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
/// `ComputeBudget111111111111111111111111111111`.
const COMPUTE_BUDGET: Address = Address::new_from_array([
    3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231, 188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0,
]);
const LAMPORTS: u64 = 5_000_000;

struct Net {
    svm: LiteSVM,
    alice: Keypair,
    payer: Keypair,
    vault: Address,
    /// The counter the calls are about.
    counter: Address,
    /// The keys that the vault's ledger is named with.
    keys: Vec<u8>,
    /// What the payer paid for signatures so far.
    fees: u64,
}

fn rw(k: Address) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn ro(k: Address) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}
fn at(seeds: &[&[u8]], id: &Address) -> Address {
    Address::find_program_address(seeds, id).0
}
fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

impl Net {
    /// A vault whose ledger has the counters' program ([`ledger`]), and alice's counter at 3.
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let so = std::env::var("SOLANA_SQUARED_SBF_SO").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../solana-squared-sbf/target/deploy/solana_squared_sbf.so").into());
        svm.add_program(PROGRAM, &std::fs::read(so).unwrap()).unwrap();
        svm.add_program(COUNTERS, &std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/crossing_counter.so")).unwrap()).unwrap();
        let [alice, payer] = [1, 2].map(|n| Keypair::new_from_array([n; 32]));
        for k in [&alice, &payer] {
            svm.airdrop(&k.pubkey(), 10_000_000_000).unwrap();
        }
        let (vault, bump) = Address::find_program_address(&[v::VAULT_SEED, payer.pubkey().as_ref(), &[0; 32]], &PROGRAM);
        let mut net = Net { svm, alice, payer, vault, counter: COUNTER, keys: vec![], fees: 0 };
        let mut b = vec![0; v::VAULT_SPACE];
        b[..8].copy_from_slice(v::VAULT_SEED);
        b[v::V_AUTHORITY..v::V_NAMESPACE].copy_from_slice(net.payer.pubkey().as_ref());
        b[v::V_BUMP] = bump;
        let of = ledger::with(&vault, &COUNTERS, include_bytes!("../artifacts/crossing_counter.so"));
        b[v::V_EXECUTION..v::V_WINDOW].copy_from_slice(&of.execution);
        net.put(vault, PROGRAM, 50_000_000, b);
        net.put(ledger::CLAIMS, PROGRAM, 1_000_000_000, of.claims);
        net.put(ledger::SEALED, PROGRAM, 1_000_000_000, of.sealed);
        net.keys = of.keys;
        net.put(COUNTER, COUNTERS, LAMPORTS, vec![0; 40]);
        net.count(0).unwrap();
        net.count(3).unwrap();
        net
    }

    fn put(&mut self, k: Address, owner: Address, lamports: u64, data: Vec<u8>) {
        self.svm.set_account(k, Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX }).unwrap();
    }

    fn get(&self, k: &Address) -> Account {
        self.svm.get_account(k).unwrap_or_default()
    }

    fn vault_put(&mut self, at: usize, b: &[u8]) {
        let mut a = self.get(&self.vault);
        a.data[at..at + b.len()].copy_from_slice(b);
        self.svm.set_account(self.vault, a).unwrap();
    }

    fn send(&mut self, program: Address, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let ix = Instruction { program_id: program, accounts, data };
        // The most units a transaction may ask for.
        let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
        let mut by = vec![&self.payer];
        by.extend(ix.accounts.iter().any(|a| a.is_signer && a.pubkey == self.alice.pubkey()).then_some(&self.alice));
        self.fees += 5_000 * by.len() as u64;
        let tx = Transaction::new_signed_with_payer(&[limit, ix], Some(&self.payer.pubkey()), &by, self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| format!("{:?}", e.err))
    }

    fn count(&mut self, n: u8) -> Result<u64, String> {
        self.send(COUNTERS, vec![rw(self.counter), AccountMeta::new_readonly(self.alice.pubkey(), true)], vec![n])
    }

    fn shell(&self) -> Address {
        at(&[SHELL_SEED, self.counter.as_ref()], &PROGRAM)
    }

    fn bump(&self) -> u8 {
        Address::find_program_address(&[SIGNER_SEED], &COUNTERS).1
    }

    fn signing(&self) -> Address {
        at(&[SIGNER_SEED], &COUNTERS)
    }

    fn mover(&mut self) -> Result<u64, String> {
        let loader = self.get(&COUNTERS).owner;
        let code = at(&[COUNTERS.as_ref()], &loader);
        let record = at(&[MOVER_SEED, self.vault.as_ref(), COUNTERS.as_ref()], &PROGRAM);
        let payer = AccountMeta::new(self.payer.pubkey(), true);
        let data = [&[MOVER][..], &self.keys].concat();
        self.send(PROGRAM, vec![payer, ro(self.vault), ro(ledger::CLAIMS), ro(ledger::SEALED), ro(COUNTERS), ro(code), rw(record), ro(SYSTEM)], data)
    }

    fn leave(&mut self) -> Result<u64, String> {
        let index = word(&self.get(&self.vault).data, v::V_DEPOSITS);
        let record = at(&[v::DEPOSIT_SEED, self.vault.as_ref(), &index.to_le_bytes()], &PROGRAM);
        let mover = at(&[MOVER_SEED, self.vault.as_ref(), COUNTERS.as_ref()], &PROGRAM);
        let accounts = vec![
            rw(self.counter), ro(self.signing()), AccountMeta::new(self.payer.pubkey(), true), rw(self.shell()), rw(self.vault), ro(mover), rw(record),
            ro(SYSTEM), ro(PROGRAM), AccountMeta::new_readonly(self.alice.pubkey(), true),
        ];
        self.send(COUNTERS, accounts, [&b"SSQcross"[..], &[0, self.bump()]].concat())
    }

    fn fetch(&mut self) -> Result<u64, String> {
        let payer = self.payer.pubkey();
        let accounts = vec![rw(self.counter), ro(self.signing()), rw(self.shell()), rw(payer), rw(payer), ro(PROGRAM)];
        self.send(COUNTERS, accounts, [&b"SSQcross"[..], &[1, self.bump()]].concat())
    }

    /// A settled batch whose third exit is `x`, and the data of a claim of it.
    fn settled(&mut self, x: &Crossing) -> (Address, Vec<u8>) {
        let (seq, index, path) = (4u64, 2u32, [[7; 32]; EXIT_DEPTH]);
        let leaf = exit_leaf(&H, self.vault.as_array(), seq, index, x);
        let mut b = vec![0; v::BATCH_LEN];
        b[..8].copy_from_slice(v::BATCH_SEED);
        b[v::B_EXITS..v::B_SETTLER].copy_from_slice(&exit_root_of_path(&H, leaf, index, &path));
        b[v::B_PAYER..v::B_LEFT].copy_from_slice(self.payer.pubkey().as_ref());
        b[v::B_LEFT..v::B_LEFT + 8].copy_from_slice(&x.n.to_le_bytes());
        let batch = at(&[v::BATCH_SEED, self.vault.as_ref(), &seq.to_le_bytes()], &PROGRAM);
        self.put(batch, PROGRAM, 10_000_000, b);
        self.vault_put(v::V_EXITED, &x.n.to_le_bytes());
        self.vault_put(v::V_CLAIMED, &[0; 8]);
        let claim = [&seq.to_le_bytes()[..], &index.to_le_bytes(), &x.n.to_le_bytes(), &x.kind.to_le_bytes(), &bytes(&x.data)[..], path.as_flattened()].concat();
        (batch, claim)
    }

    /// Land the counter by the exit `x`, as its program's; or, without `rest`, as it left.
    fn land(&mut self, x: &Crossing, rest: &[u8]) -> Result<u64, String> {
        let owner = if rest.is_empty() { &[][..] } else { COUNTERS.as_ref() };
        self.land_as(x, &[owner, rest].concat(), &[])
    }

    fn land_as(&mut self, x: &Crossing, rest: &[u8], more: &[Address]) -> Result<u64, String> {
        let (batch, claim) = self.settled(x);
        let payer = self.payer.pubkey();
        let mut accounts = vec![AccountMeta::new(payer, true), rw(self.vault), rw(batch), rw(payer), rw(self.counter), rw(self.shell()), ro(SYSTEM), ro(SYSTEM)];
        accounts.extend(more.iter().map(|k| ro(*k)));
        self.send(PROGRAM, accounts, [&[LAND][..], &claim, rest].concat())
    }

    /// The counter as it would be at `n`.
    fn at_count(&self, n: u64) -> Vec<u8> {
        [self.alice.pubkey().as_ref(), &n.to_le_bytes()].concat()
    }

    fn away(&self) -> bool {
        self.get(&self.counter).owner == PROGRAM
    }
}

const DENIED: &str = "MissingRequiredSignature";
const STATE: &str = "InvalidAccountData";

fn refused(r: Result<u64, String>, why: &str) {
    assert!(r.as_ref().is_err_and(|e| e.contains(why)), "{r:?}, not {why}");
}

fn gone() -> Net {
    let mut net = Net::new();
    net.mover().unwrap();
    net.leave().unwrap();
    net
}

fn exit_of(net: &Net, mark: u64, n: u64, lamports: u64) -> Crossing {
    Crossing { to: dg(COUNTER.as_ref()), n: lamports, kind: ACCOUNT, data: marked(mark, COUNTERS.as_array(), &net.at_count(n)) }
}

#[test]
fn entries_only_vault_refuses_account_departure_without_advancing_the_queue() {
    let mut net = Net::new();
    net.mover().unwrap();
    net.vault_put(v::V_ENTRIES, &[1]);
    let before = net.get(&net.vault);
    refused(net.leave(), STATE);
    assert_eq!(net.get(&net.vault), before);
    assert_eq!(net.get(&COUNTER).data, net.at_count(3));
}

#[test]
fn down_and_home_with_what_it_became() {
    let mut net = Net::new();
    let before = net.get(&net.vault).lamports;
    refused(net.leave(), STATE); // Its program is not one whose accounts cross.
    let mover = net.mover().unwrap();
    let (purse, fees) = (net.get(&net.payer.pubkey()).lamports, net.fees);
    let leave = net.leave().unwrap();
    // The address is the bridge's and empty; the lamports are the vault's; the queue has the account under its number.
    let (k, vault, shell) = (net.get(&COUNTER), net.get(&net.vault), net.get(&net.shell()));
    assert_eq!((k.owner, k.data.len(), vault.lamports), (PROGRAM, 0, before + LAMPORTS));
    assert_eq!((&shell.data[S_DATA..], shell.data[S_PHASE], word(&shell.data, S_MARK)), (&net.at_count(3)[..], AWAY, 0));
    let x = marked(0, COUNTERS.as_array(), &net.at_count(3));
    let data = *bytes(&carried(&dg(net.shell().as_ref()), &x));
    let link = v::deposit_link(&H, &[0; 32], 0, LAMPORTS, &wide(&dg(COUNTER.as_ref())), ACCOUNT, &data);
    assert_eq!(vault.data[v::V_CHAIN..v::V_DEPOSITED], link);
    let entry = net.get(&at(&[v::DEPOSIT_SEED, net.vault.as_ref(), &0u64.to_le_bytes()], &PROGRAM)).data;
    assert_eq!((word(&entry, v::D_KIND), &entry[v::DEPOSIT_LEN..]), (ACCOUNT, &bytes(&x)[..]));
    // Nobody counts on it here, and it does not leave twice.
    assert!(net.count(1).is_err() && net.leave().is_err() && net.fetch().is_err());

    // Below it counted to 9 and gave 1,000 lamports away.
    let landed = exit_of(&net, 0, 9, LAMPORTS - 1_000);
    let land = net.land(&landed, &[&[0][..], &net.at_count(9)].concat()).unwrap();
    assert!(net.count(1).is_err(), "it is home, and its program has not fetched it");
    let fetch = net.fetch().unwrap();
    let home = net.get(&COUNTER);
    assert_eq!((home.owner, home.lamports, home.data), (COUNTERS, LAMPORTS - 1_000, net.at_count(9)));
    net.count(1).unwrap();
    assert_eq!(net.get(&COUNTER).data, net.at_count(10));
    // The shell is gone. Whoever paid for it, and for the address, has that back: what is left spent is the fees and the entry's record.
    assert_eq!(net.get(&net.shell()).lamports, 0);
    let record = net.get(&at(&[v::DEPOSIT_SEED, net.vault.as_ref(), &0u64.to_le_bytes()], &PROGRAM)).lamports;
    let batch = 10_000_000; // The batch's record, which had this payer's name and went with its last claim.
    assert_eq!(purse + batch - record - net.get(&net.payer.pubkey()).lamports, net.fees - fees);
    println!("units: a program's accounts may cross {mover}, leave {leave}, land {land}, fetch {fetch}");
}

#[test]
fn it_goes_and_comes_again_under_another_number() {
    let mut net = gone();
    let first = exit_of(&net, 0, 9, LAMPORTS);
    net.land(&first, &[&[0][..], &net.at_count(9)].concat()).unwrap();
    net.fetch().unwrap();
    net.leave().unwrap();
    assert_eq!(word(&net.get(&net.shell()).data, S_MARK), 1);
    // What was made for its first absence does not end its second, claimed or not.
    assert!(net.land(&first, &[&[0][..], &net.at_count(9)].concat()).is_err());
    net.land(&exit_of(&net, 1, 11, LAMPORTS), &[&[0][..], &net.at_count(11)].concat()).unwrap();
    net.fetch().unwrap();
    assert_eq!(net.get(&COUNTER).data, net.at_count(11));
}

#[test]
fn only_its_own_exit_lands_it() {
    let mut net = gone();
    let good = exit_of(&net, 0, 9, LAMPORTS);
    let nine = [&[0][..], &net.at_count(9)].concat();
    for (what, x, rest, why) in [
        ("other bytes than the exit's", good, [&[0][..], &net.at_count(10)].concat(), DENIED),
        ("another number", exit_of(&net, 1, 9, LAMPORTS), nine.clone(), DENIED),
        ("another account's exit", Crossing { to: [5; 4], ..good }, nine.clone(), STATE),
        ("a payment to its address", Crossing { kind: 0, ..good }, nine.clone(), DENIED),
        ("another program's account", Crossing { data: marked(0, &[9; 32], &net.at_count(9)), ..good }, nine.clone(), DENIED),
        ("another entry given back", Crossing::given_back(dg(net.shell().as_ref()), LAMPORTS, 1), vec![], DENIED),
    ] {
        println!("{what}");
        refused(net.land(&x, &rest), why);
        assert!(net.away());
    }
    // Nor is the exit paid out as lamports to the address, which would leave the account without one.
    let (batch, claim) = net.settled(&good);
    let payer = net.payer.pubkey();
    refused(net.send(PROGRAM, vec![rw(net.vault), rw(batch), rw(COUNTER), rw(payer)], [&[v::CLAIM][..], &claim].concat()), DENIED);
    net.land(&good, &nine).unwrap();
}

#[test]
fn a_departure_that_found_its_place_taken_comes_back_as_it_left() {
    let mut net = gone();
    let back = Crossing::given_back(dg(net.shell().as_ref()), LAMPORTS, 0);
    // It is no payment to the shell.
    let (batch, claim) = net.settled(&back);
    let (payer, shell) = (net.payer.pubkey(), net.shell());
    refused(net.send(PROGRAM, vec![rw(net.vault), rw(batch), rw(shell), rw(payer)], [&[v::CLAIM][..], &claim].concat()), DENIED);
    net.land(&back, &[]).unwrap();
    net.fetch().unwrap();
    let home = net.get(&COUNTER);
    assert_eq!((home.owner, home.lamports, home.data), (COUNTERS, LAMPORTS, net.at_count(3)));
}

#[test]
fn a_dead_instance_gives_its_accounts_back() {
    // One that no batch took in.
    let mut net = gone();
    let record = at(&[v::DEPOSIT_SEED, net.vault.as_ref(), &0u64.to_le_bytes()], &PROGRAM);
    let (payer, vault, shell) = (net.payer.pubkey(), net.vault, net.shell());
    let reclaim = vec![rw(vault), rw(record), rw(payer), rw(COUNTER), rw(shell)];
    refused(net.send(PROGRAM, reclaim.clone(), vec![RECLAIM]), STATE); // The instance lives.
    net.vault_put(v::V_FROZEN, &[1]);
    refused(net.send(PROGRAM, vec![rw(vault), rw(record), rw(shell), rw(payer)], vec![v::RECLAIM]), "InvalidInstructionData"); // Not as lamports.
    net.send(PROGRAM, reclaim, vec![RECLAIM]).unwrap();
    net.fetch().unwrap();
    assert_eq!((net.get(&COUNTER).lamports, net.get(&COUNTER).data), (LAMPORTS, net.at_count(3)));

    // One that was below, at 12, when the last batch settled; and one its program below had already given up to go home.
    for given in [None, Some(BRIDGE)] {
        let mut net = gone();
        let twelve = net.at_count(12);
        let x = given.map_or(marked(0, COUNTERS.as_array(), &twelve), |to| sealed(0, &to, COUNTERS.as_array(), &twelve));
        let (state, opening) = state_of(1, &[[dg(COUNTER.as_ref()), x, [1, LAMPORTS, 0, 0], ZERO, ZERO, ZERO]]);
        net.settled_at(&state, LAMPORTS);
        let data = |n: &[u8]| escaping(&[&[0][..], &opening[0]].concat(), given, n);
        refused(net.escape(data(&twelve), &[]), STATE); // The instance lives.
        net.vault_put(v::V_FROZEN, &[1]);
        refused(net.escape(data(&net.at_count(13)), &[]), DENIED);
        let units = net.escape(data(&twelve), &[]).unwrap();
        println!("units: out of a dead instance {units}");
        refused(net.escape(data(&twelve), &[]), STATE); // Once.
        net.fetch().unwrap();
        assert_eq!((net.get(&COUNTER).lamports, net.get(&COUNTER).data), (LAMPORTS, twelve));
    }
}

const BOTTOM: [[u64; 4]; 2] = [[1; 4], [2; 4]];

/// A state with `records` in it and no others, after `inbox` entries; and what opens each.
fn state_of(inbox: u64, records: &[[[u64; 4]; 6]]) -> ([u8; 50], Vec<Vec<u8>>) {
    let leaves: Vec<_> = records.iter().map(|r| (digit(&place(&r[0]), 0), chain_from(ZERO, r))).collect();
    let up = |r: &[[u64; 4]; 6]| among(&leaves, digit(&place(&r[0]), 0));
    let acc = up(&records[0]).1;
    let counters = [LAMPORTS, 0, 5, 0];
    let top = chain_from(ZERO, &[acc, BOTTOM[0], [counters[1], inbox, 0, 0]]);
    let state = wide(&chain_from(ZERO, &[top, BOTTOM[1], [counters[0], counters[2], counters[3], 0]]));
    let words = |l: &[[u64; 4]]| l.iter().flat_map(|x| *bytes(x)).collect::<Vec<u8>>();
    let opening = |r: &[[u64; 4]; 6]| [words(&[BOTTOM[0], BOTTOM[1], counters]), words(r), 1u64.to_le_bytes().to_vec(), words(&up(r).0)].concat();
    (state, records.iter().map(opening).collect())
}

fn escaping(found: &[u8], given: Option<[u8; 32]>, data: &[u8]) -> Vec<u8> {
    let given = given.map_or(vec![0], |to| [&[1][..], &to].concat());
    [&[ESCAPE, 0][..], found, &given, COUNTERS.as_ref(), &[0], data].concat()
}

impl Net {
    fn settled_at(&mut self, state: &[u8; 50], taken: u64) {
        self.vault_put(v::V_STATE, state);
        self.vault_put(v::V_INBOX, &1u64.to_le_bytes());
        self.vault_put(v::V_TAKEN, &taken.to_le_bytes());
    }

    /// Where it is kept what left the account of a key at `key`.
    fn went(&self, key: &[u8; 32]) -> Address {
        at(&[v::WENT_SEED, self.vault.as_ref(), key], &PROGRAM)
    }

    /// The instruction by which alice signs `m`.
    fn signed(&self, m: &[u8; 50]) -> Instruction {
        let head: Vec<u8> = [16u16, 0xffff, 80, 0xffff, 112, m.len() as u16, 0xffff].iter().flat_map(|x| x.to_le_bytes()).collect();
        Instruction { program_id: ED25519, accounts: vec![], data: [&[1, 0][..], &head, self.alice.sign_message(m).as_ref(), self.alice.pubkey().as_ref(), m].concat() }
    }

    /// The payer's transaction of `first`, if any, and the bridge's instruction with the most units.
    fn send_after(&mut self, first: Option<Instruction>, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
        let all: Vec<Instruction> = first.into_iter().chain([limit, Instruction { program_id: PROGRAM, accounts, data }]).collect();
        let tx = Transaction::new_signed_with_payer(&all, Some(&self.payer.pubkey()), &[&self.payer], self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| format!("{:?}", e.err))
    }

    /// Alice has what is left of the lamports of the account at `key`, which is under her key and which `opening` opens, at `to`.
    fn by_key(&mut self, key: &[u8; 32], opening: &[u8], to: Address) -> Result<u64, String> {
        let signed = self.signed(&wide(&wind_out::consent(self.vault.as_array(), &dg(key), to.as_array())));
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(self.went(key)), rw(to), ro(SYSTEM), ro(INSTRUCTIONS)];
        self.send_after(Some(signed), accounts, [&[v::ESCAPE, wind_out::SIGNER][..], opening, &[0]].concat())
    }

    /// What waits at `key`, the address of an account that was not made, goes to `to`: `found` is the kind, what opens the record there and what the address is made of.
    fn unmade(&mut self, key: &[u8; 32], found: &[u8], more: &[u8], to: Address, shown: Shown) -> Result<u64, String> {
        let places = at(&[v::ESCAPE_SEED, self.vault.as_ref(), key], &PROGRAM);
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(places), rw(self.went(key)), rw(to), ro(SYSTEM)];
        let (first, index) = match shown {
            Shown::Signed(m) => {
                accounts.push(ro(INSTRUCTIONS));
                (Some(self.signed(&m)), &[0][..])
            }
            Shown::Run(run) => {
                accounts.push(ro(run));
                (None, &[][..])
            }
            Shown::Nothing => (None, &[][..]),
        };
        self.send_after(first, accounts, [&[v::ESCAPE_UNMADE][..], found, index, more].concat())
    }

    /// The account at `key`, which `opening` opens, is paid at its own address, as a Solana account of the ledger is.
    fn to_itself(&mut self, key: &[u8; 32], opening: &[u8]) -> Result<u64, String> {
        let places = at(&[v::ESCAPE_SEED, self.vault.as_ref(), key], &PROGRAM);
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(places), rw(Address::new_from_array(*key)), ro(SYSTEM)];
        self.send_after(None, accounts, [&[v::ESCAPE, wind_out::SELF][..], opening].concat())
    }

    /// Where what left the account below is counted that `way` leads to, its own address the last.
    fn paid_below(&self, way: &[[u8; 32]]) -> Address {
        at(&[PORT_SEED, self.vault.as_ref(), &name_along(self.vault.as_array(), way)], &PROGRAM)
    }

    /// The account at `key` of the instance at `instance` leaves for `to`. `found`: how many ledgers down it is, what opens the instance, how many entries it had taken in, the kind, and what opens the
    /// account under it. What a key signed is in the instruction; the rest in an account, after 5 bytes of something else.
    fn below(&mut self, instance: &[u8; 32], key: &[u8; 32], found: &[u8], to: Address, shown: Shown) -> Result<u64, String> {
        let records = [self.went(instance), self.paid_below(&[*instance, *key])].map(rw);
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(to), ro(SYSTEM)];
        let (first, data) = match shown {
            Shown::Signed(m) => {
                accounts.push(ro(SYSTEM));
                accounts.extend(records);
                accounts.push(ro(INSTRUCTIONS));
                (Some(self.signed(&m)), [&[v::ESCAPE_BELOW, 0][..], found, &[0]].concat())
            }
            Shown::Nothing | Shown::Run(_) => {
                let from = Address::new_from_array([0xBC; 32]);
                self.put(from, SYSTEM, 100_000_000, [&[9; 5][..], found].concat());
                accounts.push(ro(from));
                accounts.extend(records);
                accounts.extend(if let Shown::Run(run) = shown { Some(ro(run)) } else { None });
                (None, [&[v::ESCAPE_BELOW, 1][..], &5u32.to_le_bytes(), &(found.len() as u32).to_le_bytes()].concat())
            }
        };
        self.send_after(first, accounts, data)
    }

    /// Begin to read a one-time signature under `vk` that sends the account at `key` to `to`, of an instance below if one is named: the run.
    fn consent(&mut self, salt: u64, key: &[u8; 32], vk: &[u64; 4], to: &Address, instance: Option<&[u8; 32]>) -> Address {
        let run = at(&[RUN_SEED, self.vault.as_ref(), self.payer.pubkey().as_ref(), &salt.to_le_bytes()], &PROGRAM);
        let data = [&[v::ESCAPE_CONSENT][..], &salt.to_le_bytes(), key, bytes(vk), to.as_ref(), &7u64.to_le_bytes(), &2u64.to_le_bytes(), instance.map_or(&[][..], |i| i)].concat();
        self.send(PROGRAM, vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(run), ro(SYSTEM)], data).unwrap();
        run
    }

    /// The run as it is once every chain of the signature and the key's path were read: these tests have no one-time keys, and what reads them does not know the message.
    fn read_whole(&mut self, run: Address) {
        let mut a = self.get(&run);
        let left: Vec<usize> = (72..RUN_LEN - 7).step_by(8).filter(|at| word(&a.data, *at) == SIG_CHAINS as u64 + 1).collect();
        assert_eq!(left.len(), 1, "the one word that counts what is left to read");
        a.data[left[0]..left[0] + 8].fill(0);
        self.svm.set_account(run, a).unwrap();
    }

    /// The same out of an account, after 5 bytes of something else, when a transaction has no room for it.
    fn escape(&mut self, mut data: Vec<u8>, ports: &[Address]) -> Result<u64, String> {
        let mut from = SYSTEM;
        if data.len() > 2_000 {
            from = Address::new_from_array([0xBB; 32]);
            let held = [&[9; 5][..], &data[2..]].concat();
            data = [&[ESCAPE, 1][..], &5u32.to_le_bytes(), &(held.len() as u32 - 5).to_le_bytes()].concat();
            self.put(from, SYSTEM, 100_000_000, held);
        }
        let places = at(&[v::ESCAPE_SEED, self.vault.as_ref(), self.counter.as_ref()], &PROGRAM);
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(places), rw(self.counter), rw(self.shell()), ro(SYSTEM), ro(from)];
        accounts.extend(ports.iter().map(|p| rw(*p)));
        self.send(PROGRAM, accounts, data)
    }
}

/// What an account below shows for its kind: the message alice signed, the run that read a one-time signature, or nothing.
enum Shown {
    Nothing,
    Signed([u8; 50]),
    Run(Address),
}

/// `Ed25519SigVerify111111111111111111111111111` and `Sysvar1nstructions1111111111111111111111111`.
const ED25519: Address = Address::new_from_array([
    3, 125, 70, 214, 124, 147, 251, 190, 18, 249, 66, 143, 131, 141, 64, 255, 5, 112, 116, 73, 39, 244, 138, 100, 252, 202, 112, 68, 128, 0, 0, 0,
]);
const INSTRUCTIONS: Address = Address::new_from_array([
    6, 167, 213, 23, 24, 123, 209, 102, 53, 218, 212, 4, 85, 253, 194, 192, 193, 36, 198, 143, 33, 86, 117, 165, 219, 186, 203, 95, 8, 0, 0, 0,
]);

/// An instance is one account of the ledger above it, with one port. What its key takes and what comes home from below it are out of that one port, in either order: two
/// counts of it would pay it twice, the second time with what others have in the vault.
#[test]
fn an_instance_is_paid_out_of_once() {
    const TO: Address = Address::new_from_array([0x77; 32]);
    let (k, own) = (dg(COUNTER.as_ref()), COUNTERS.as_array());
    let child: [u8; 32] = core::array::from_fn(|i| if i == 0 { COUNTER.as_ref()[0] ^ 1 } else if i < 4 { COUNTER.as_ref()[i] } else { 1 });
    for (key_first, more) in [(true, 0), (false, 0), (false, 2_000_000)] {
        let mut net = gone();
        net.put(TO, SYSTEM, LAMPORTS, vec![]);
        let (three, twelve) = (net.at_count(3), net.at_count(12));
        let sol = |x, n| [k, x, [1, n, 0, 0], ZERO, ZERO, ZERO];
        let away = marked(0, &BELOW, &[&child[..], own, &bytes(&marked(0, own, &three))[..]].concat());
        // Whoever made the instance has its key, and says what its state is.
        let vk = dg(&dsig_field::keccak::digest50_framed(b"solana-squared.vk.signer/v1", &[net.alice.pubkey().as_ref()])[..32]);
        let (s1, o1) = state_of(6, &[sol(marked(0, own, &twelve), LAMPORTS)]);
        let (s0, o0) = state_of(1, &[sol(away, 0), [dg(&child), vk, [5, 3, 0, 0], ZERO, dg(&s1[..32]), [1, LAMPORTS + more, 0, 0]]]);
        // The vault has more: that is somebody else's.
        net.settled_at(&s0, 3 * LAMPORTS);
        net.vault_put(v::V_FROZEN, &[1]);
        let found = [&[1][..], &o0[0], &child[..], own, bytes(&marked(0, own, &three)), &o0[1], &6u64.to_le_bytes(), &o1[0]].concat();
        let port = net.went(&child);
        let below = |net: &mut Net| net.escape(escaping(&found, None, &twelve), &[port]);
        let by_key = |net: &mut Net| net.by_key(&child, &o0[1], TO);
        let (first, second) = if key_first { (by_key(&mut net), below(&mut net)) } else { (below(&mut net), by_key(&mut net)) };
        first.unwrap();
        // The key has what is left, if anything is.
        assert_eq!(second.is_ok(), more != 0, "{second:?}");
        assert_eq!(word(&net.get(&net.vault).data, v::V_ESCAPED), LAMPORTS + more);
        assert_eq!(net.get(&TO).lamports, LAMPORTS + if key_first { LAMPORTS } else { more });
    }
}

/// The instance dies with an account of it two levels further down. Solana follows the shells to where it is, and pays no more out of an instance on the
/// way than the ledger above it holds for it.
#[test]
fn a_dead_instance_gives_back_what_went_on_below_it() {
    let (k, own) = (dg(COUNTER.as_ref()), COUNTERS.as_array());
    // Addresses beside the counter's place, so that one path serves both.
    let beside = |n: u8| -> [u8; 32] { core::array::from_fn(|i| if i == 0 { COUNTER.as_ref()[0] ^ 1 } else if i < 4 { COUNTER.as_ref()[i] } else { n }) };
    let (one, two) = (beside(1), beside(2));
    let away = |child: &[u8; 32], left: &[u8]| marked(0, &BELOW, &[&child[..], own, &bytes(&marked(0, own, left))[..]].concat());
    let sol = |x, n| [k, x, [1, n, 0, 0], ZERO, ZERO, ZERO];
    let instance = |at: &[u8; 32], state: &[u8; 50], port: u64| [dg(at), [7; 4], [5, 3, 0, 0], ZERO, dg(&state[..32]), [1, port, 0, 0]];
    for (ports, held, ok) in [([LAMPORTS, LAMPORTS], LAMPORTS, true), ([LAMPORTS, LAMPORTS - 1], LAMPORTS, false), ([LAMPORTS - 1, LAMPORTS], LAMPORTS, false), ([LAMPORTS + 9, LAMPORTS], LAMPORTS - 7, true)] {
        let mut net = gone();
        let (three, five, twelve) = (net.at_count(3), net.at_count(5), net.at_count(12));
        let (s2, o2) = state_of(8, &[sol(marked(0, own, &twelve), held)]);
        let (s1, o1) = state_of(6, &[sol(away(&two, &five), 0), instance(&two, &s2, ports[1])]);
        let (s0, o0) = state_of(1, &[sol(away(&one, &three), 7), instance(&one, &s1, ports[0])]);
        net.settled_at(&s0, 2 * LAMPORTS);
        net.vault_put(v::V_FROZEN, &[1]);
        let step = |child: &[u8; 32], left: &[u8], instance: &[u8], inbox: u64, there: &[u8]| [&child[..], own, bytes(&marked(0, own, left)), instance, &inbox.to_le_bytes(), there].concat();
        let found = [&[2][..], &o0[0], &step(&one, &three, &o0[1], 6, &o1[0]), &step(&two, &five, &o1[1], 8, &o2[0])].concat();
        let first = name_below(&dg(net.vault.as_ref()), &one);
        let records = [net.went(&one), at(&[PORT_SEED, net.vault.as_ref(), &name_below(&dg(&first), &two)], &PROGRAM)];
        let data = escaping(&found, None, &twelve);
        if !ok {
            refused(net.escape(data, &records), "InsufficientFunds");
            assert!(net.away());
            continue;
        }
        // Not as it was on the way, not without the records of what is paid, and not with the instances in another order.
        refused(net.escape(escaping(&found, None, &five), &records), DENIED);
        refused(net.escape(data.clone(), &records[..1]), "InvalidInstructionData");
        assert!(net.escape(data.clone(), &[records[1], records[0]]).is_err());
        // Nor by stopping at the shell, which is not the account.
        refused(net.escape(escaping(&[&[0][..], &o0[0]].concat(), None, &three), &[]), DENIED);
        let units = net.escape(data, &records).unwrap();
        println!("units: from two instances further down {units}");
        net.fetch().unwrap();
        // With what somebody paid its place above meanwhile.
        assert_eq!((net.get(&COUNTER).lamports, net.get(&COUNTER).data.clone()), (held + 7, twelve));
        assert_eq!(records.map(|r| word(&net.get(&r).data, 8)), [held; 2]);
    }
}

/// What somebody has in an instance under a key leaves a frozen vault as an account of the vault's ledger does, by what its kind asks, out of what the ledger holds for
/// the instance (Lean `Moves.below`). The holder of a key signs for one instance: the same account in another, or in the vault's ledger, does not move by that.
#[test]
fn an_account_of_a_key_below_leaves_once() {
    const TO: Address = Address::new_from_array([0x77; 32]);
    const M: u64 = 1_000_000;
    let mut net = Net::new();
    net.put(TO, SYSTEM, LAMPORTS, vec![]);
    let vault = *net.vault.as_array();
    let beside = |bit: u8, n: u8| -> [u8; 32] { core::array::from_fn(|i| if i == 0 { 0x40 | bit } else if i < 4 { 0x51 } else { n }) };
    // Two instances in the same state: alice has 3 of her key in each at one address, and 2 at another. The ledger holds 10 for one and 4 for the other.
    let ([one, two], [hers, more]) = ([beside(0, 1), beside(1, 2)], [beside(0, 3), beside(1, 4)]);
    let vk = dg(&dsig_field::keccak::digest50_framed(b"solana-squared.vk.signer/v1", &[net.alice.pubkey().as_ref()])[..32]);
    let held = |at: &[u8; 32], n: u64| [dg(at), vk, [5, 3, 0, 0], ZERO, ZERO, [1, n, 0, 0]];
    let (state, o1) = state_of(6, &[held(&hers, 3 * M), held(&more, 2 * M)]);
    let instance = |at: &[u8; 32], port| [dg(at), vk, [5, 3, 0, 0], ZERO, dg(&state[..32]), [1, port, 0, 0]];
    let (s0, o0) = state_of(1, &[instance(&one, 10 * M), instance(&two, 4 * M)]);
    net.settled_at(&s0, 20 * M);
    let found = |i: usize, by: u8, j: usize| [&[1][..], &o0[i], &6u64.to_le_bytes(), &[by], &o1[j]].concat();
    let names = [one, two].map(|i| name_below(&dg(&vault), &i));
    let consent = |of: &[u8; 32], key: &[u8; 32]| wind_out::consent(of, &dg(key), TO.as_array());
    let signed = |of: &[u8; 32], key: &[u8; 32]| Shown::Signed(wide(&consent(of, key)));
    let (by_key, of_more) = (found(1, wind_out::SIGNER, 0), |i: usize| found(i, wind_out::SIGNER, 1));

    refused(net.below(&two, &hers, &by_key, TO, signed(&names[1], &hers)), STATE); // The instance lives.
    net.vault_put(v::V_FROZEN, &[1]);

    // Out of the first by a one-time signature. L1 begins to read one for the instance that it is told, and for the vault's own ledger when it is told none.
    let by_run = found(0, wind_out::ONE_TIME, 0);
    let [of_vault, of_two, of_one] = [(1, None), (2, Some(&two)), (3, Some(&one))].map(|(salt, i)| net.consent(salt, &hers, &vk, &TO, i));
    let mut begun = [0; RUN_LEN];
    Run::consent(*net.payer.pubkey().as_array(), vault, consent(&names[0], &hers), vk, 7, 2).write(&mut begun);
    assert_eq!(net.get(&of_one).data, begun);
    refused(net.below(&one, &hers, &by_run, TO, Shown::Run(of_one)), DENIED); // Not read to its end.
    [of_vault, of_two, of_one].iter().for_each(|run| net.read_whole(*run));
    refused(net.below(&one, &hers, &by_run, TO, Shown::Run(of_vault)), DENIED);
    refused(net.below(&one, &hers, &by_run, TO, Shown::Run(of_two)), DENIED);
    let units = net.below(&one, &hers, &by_run, TO, Shown::Run(of_one)).unwrap();
    println!("units: an account below by a one-time signature, its openings in an account {units}");
    refused(net.below(&one, &hers, &by_run, TO, Shown::Run(of_one)), STATE); // Once.
    assert_eq!((net.get(&TO).lamports, word(&net.get(&net.vault).data, v::V_ESCAPED)), (LAMPORTS + 3 * M, 3 * M));

    // Out of the second by her Ed25519 key, which signs for that instance and that account.
    refused(net.below(&two, &hers, &by_key, TO, signed(&vault, &hers)), DENIED);
    refused(net.below(&two, &hers, &by_key, TO, signed(&names[0], &hers)), DENIED);
    refused(net.below(&two, &hers, &by_key, TO, signed(&names[1], &more)), DENIED);
    let units = net.below(&two, &hers, &by_key, TO, signed(&names[1], &hers)).unwrap();
    println!("units: an account below by an Ed25519 key, its openings in the instruction {units}");
    assert!(net.below(&two, &hers, &by_key, TO, signed(&names[1], &hers)).is_err());

    // The second instance has 1 left of its 4: not the 2 of her other account there. Its own key takes the 1, and then nothing is left. The first has them.
    refused(net.below(&two, &more, &of_more(1), TO, signed(&names[1], &more)), "InsufficientFunds");
    net.by_key(&two, &o0[1], TO).unwrap();
    refused(net.below(&two, &more, &of_more(1), TO, signed(&names[1], &more)), "InsufficientFunds");
    net.below(&one, &more, &of_more(0), TO, signed(&names[0], &more)).unwrap();
    assert_eq!((net.get(&TO).lamports, word(&net.get(&net.vault).data, v::V_ESCAPED)), (LAMPORTS + 9 * M, 9 * M));
    // What left each, and how much was shown of it: its proofs do not go on.
    let went = [one, two].map(|i| wind_out::Went::read(net.get(&net.went(&i)).data[8..].try_into().unwrap()));
    assert_eq!(went.map(|w| (w.paid, w.shown, w.legs)), [(5 * M, 2, 0), (4 * M, 1, 0)]);
}

const TO: Address = Address::new_from_array([0x77; 32]);

/// A frozen vault whose ledger has 3,000,000 at the address of an account of a key that nobody made, and twice that beside: what the address is made of, the address, and what
/// opens the record there. `record` makes the record.
fn waiting(of: impl Fn(&Net) -> wind_out::Unmade, record: impl Fn([u64; 4]) -> [[u64; 4]; 6]) -> (Net, wind_out::Unmade, [u8; 32], Vec<u8>) {
    let mut net = Net::new();
    net.put(TO, SYSTEM, LAMPORTS, vec![]);
    let of = of(&net);
    let (state, opening) = state_of(1, &[record(of.address())]);
    net.settled_at(&state, 9_000_000);
    net.vault_put(v::V_FROZEN, &[1]);
    (net, of, *bytes(&of.address()), opening[0].clone())
}

/// Lamports alone, as a deposit to an address without an account leaves them.
fn lamports_at(k: [u64; 4]) -> [[u64; 4]; 6] {
    [k, EMPTY_DATA, [1, 3_000_000, 0, 0], ZERO, ZERO, ZERO]
}

fn of_alice(net: &Net) -> wind_out::Unmade {
    let vk = dg(&dsig_field::keccak::digest50_framed(b"solana-squared.vk.signer/v1", &[net.alice.pubkey().as_ref()])[..32]);
    wind_out::Unmade { vk, floor: None, commitment: [1, 0, 0, 0], number: 4 }
}

/// Lamports sent to the address of an account of a key, which nobody made before the vault froze, go where the key signs, once (Lean `Takes.unmade`,
/// `all_that_waits_goes_where_its_key_signs`). `ESCAPE` pays a record of the same look at its own address when that address signs: nobody does here, so nobody can send what is hers where it would be lost.
#[test]
fn what_waits_at_a_keys_address_goes_where_the_key_signs() {
    const ELSEWHERE: &str = "Custom(306)";
    const RULE: &str = "Custom(311)";
    let consent = |net: &Net, key: &[u8; 32], to: &Address| Shown::Signed(wide(&wind_out::consent(net.vault.as_array(), &dg(key), to.as_array())));
    let found = |by: u8, opening: &[u8], of: &wind_out::Unmade| [&[by][..], opening, &of.bytes()].concat();

    let (mut net, of, key, opening) = waiting(of_alice, lamports_at);
    let hers = found(wind_out::SIGNER, &opening, &of);
    net.vault_put(v::V_FROZEN, &[0]);
    refused(net.unmade(&key, &hers, &[], TO, consent(&net, &key, &TO)), STATE); // The vault lives: she makes the account.
    net.vault_put(v::V_FROZEN, &[1]);
    refused(net.to_itself(&key, &opening), DENIED);
    // Another key, floor, commitment or number is another address, whoever signs.
    let others = [
        wind_out::Unmade { vk: [5; 4], ..of },
        wind_out::Unmade { floor: Some([5; 4]), ..of },
        wind_out::Unmade { commitment: [2, 0, 0, 0], ..of },
        wind_out::Unmade { number: 5, ..of },
    ];
    for other in others {
        refused(net.unmade(&key, &found(wind_out::SIGNER, &opening, &other), &[], TO, consent(&net, &key, &TO)), ELSEWHERE);
    }
    // She signs for this vault, this address and whom she names; and somebody has to sign.
    let elsewhere = Shown::Signed(wide(&wind_out::consent(&[9; 32], &dg(&key), TO.as_array())));
    refused(net.unmade(&key, &hers, &[], TO, elsewhere), DENIED);
    refused(net.unmade(&key, &hers, &[], TO, consent(&net, &[9; 32], &TO)), DENIED);
    refused(net.unmade(&key, &hers, &[], TO, consent(&net, &key, &COUNTERS)), DENIED);
    refused(net.unmade(&key, &hers, &[], TO, Shown::Nothing), "InvalidInstructionData");
    let units = net.unmade(&key, &hers, &[], TO, consent(&net, &key, &TO)).unwrap();
    println!("units: what waited for an Ed25519 key {units}");
    let paid = |net: &Net| (net.get(&TO).lamports - LAMPORTS, word(&net.get(&net.vault).data, v::V_ESCAPED));
    assert_eq!(paid(&net), (3_000_000, 3_000_000));
    // All of it left at once, so nothing is counted beside the mark.
    assert_eq!(net.get(&net.went(&key)).lamports, 0);
    refused(net.unmade(&key, &hers, &[], TO, consent(&net, &key, &TO)), STATE);
    refused(net.to_itself(&key, &opening), DENIED);
    assert_eq!(paid(&net), (3_000_000, 3_000_000));

    // Under one-time keys: the run that reads their last signature is the one that an account's holder begins.
    let (mut net, of, key, opening) = waiting(|_| wind_out::Unmade { vk: [6; 4], floor: None, commitment: [1, 0, 0, 0], number: 0 }, lamports_at);
    let [good, other] = [(1, of.vk), (2, [7; 4])].map(|(salt, vk)| net.consent(salt, &key, &vk, &TO, None));
    let by_run = found(wind_out::ONE_TIME, &opening, &of);
    refused(net.unmade(&key, &by_run, &[], TO, Shown::Run(good)), DENIED); // Not read to its end.
    [good, other].iter().for_each(|run| net.read_whole(*run));
    refused(net.unmade(&key, &by_run, &[], TO, Shown::Run(other)), DENIED);
    let units = net.unmade(&key, &by_run, &[], TO, Shown::Run(good)).unwrap();
    println!("units: what waited for one-time keys {units}");
    refused(net.unmade(&key, &by_run, &[], TO, Shown::Run(good)), STATE);
    assert_eq!(paid(&net), (3_000_000, 3_000_000));

    // An account that was made is `ESCAPE`'s, by the key it is under now: hers was handed to another key, and the address is still of the first.
    let handed = |k| [k, [8; 4], [5, 1, 0, 0], ZERO, [1, 0, 0, 0], [1, 3_000_000, 0, 0]];
    let (mut net, of, key, opening) = waiting(of_alice, handed);
    refused(net.unmade(&key, &found(wind_out::SIGNER, &opening, &of), &[], TO, consent(&net, &key, &TO)), RULE);
    // Nor is anything else than lamports.
    let (mut net, of, key, opening) = waiting(of_alice, |k| [k, [8; 4], [1, 3_000_000, 0, 0], ZERO, ZERO, ZERO]);
    refused(net.unmade(&key, &found(wind_out::SIGNER, &opening, &of), &[], TO, consent(&net, &key, &TO)), RULE);
    assert_eq!(paid(&net), (0, 0));
}

/// A treasury whose lamports came before it was made is paid by updates of its circuit, as one that was made: no signature of its owner has all of them, and between two updates
/// what is left is no stranger's to send to the address.
#[test]
fn what_waits_for_a_treasury_leaves_by_its_updates() {
    const M: u64 = 1_000_000;
    let word_of = |tag: u8, n: u64| [&[tag][..], &n.to_le_bytes()].concat();
    // `n * 1 = w0`, `inp + w0 = out`: an update releases half of what is there.
    let code = |n: u64| {
        let mul = [vec![1], word_of(3, n), word_of(3, 1), word_of(2, 0)].concat();
        [&1u64.to_le_bytes()[..], &mul, &[0], &word_of(0, 0), &word_of(2, 0), &word_of(1, 0)].concat()
    };
    let (floor, code) = ([5; 50], code(3 * M / 2));
    let circuit = vault_floor::Circuit::read(&code).unwrap().digest();
    let digest = |label: &[u8], parts: &[&[u8]]| dg(&dsig_field::keccak::digest50_framed(label, parts)[..32]);
    let of = |net: &Net| wind_out::Unmade {
        vk: digest(b"solana-squared.vk.vault/v1", &[&floor, &circuit, net.alice.pubkey().as_ref()]),
        floor: Some([3; 4]),
        commitment: digest(b"solana-squared.cell/v1", &[&10u64.to_le_bytes()]),
        number: 0,
    };
    let (mut net, of, key, opening) = waiting(of, lamports_at);
    let vault = *net.vault.as_array();
    let found = |by: u8| [&[by][..], &opening, &of.bytes()].concat();
    let update = |paid: u64| {
        let words = |l: &[u64]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let n = 3 * M / 2;
        let data = [&floor[..], &words(&[10, n]), &(code.len() as u16).to_le_bytes(), &code, &[1], &words(&[n, 10 + paid + n])].concat();
        (data, wide(&wind_out::release(&vault, &dg(&key), TO.as_array(), 10 + paid, 10 + paid + n)))
    };
    let all = wide(&wind_out::consent(&vault, &dg(&key), TO.as_array()));
    refused(net.unmade(&key, &found(wind_out::SIGNER), &[], TO, Shown::Signed(all)), DENIED);
    let half = 3 * M / 2;
    let (data, message) = update(0);
    refused(net.unmade(&key, &found(wind_out::TREASURY), &data, TO, Shown::Signed(all)), DENIED);
    let units = net.unmade(&key, &found(wind_out::TREASURY), &data, TO, Shown::Signed(message)).unwrap();
    println!("units: what waited for a treasury, one update {units}");
    assert_eq!(net.get(&TO).lamports, LAMPORTS + half);
    refused(net.to_itself(&key, &opening), DENIED);
    assert!(net.unmade(&key, &found(wind_out::TREASURY), &data, TO, Shown::Signed(message)).is_err(), "the same update again");
    let (data, message) = update(half);
    net.unmade(&key, &found(wind_out::TREASURY), &data, TO, Shown::Signed(message)).unwrap();
    assert_eq!((net.get(&TO).lamports, word(&net.get(&net.vault).data, v::V_ESCAPED)), (LAMPORTS + 2 * half, 2 * half));
    let (data, message) = update(2 * half);
    refused(net.unmade(&key, &found(wind_out::TREASURY), &data, TO, Shown::Signed(message)), STATE);
    refused(net.to_itself(&key, &opening), DENIED);
}

/// A Solana account of an instance is not paid by that instruction, away or home again. One that came down from Solana goes home with its data, and the vault keeps
/// nothing that tells it, once it is home and its program has it, from one that was made there: paid at its address, it would have what it had below twice.
#[test]
fn the_bare_address_below_signs_for_its_balance_once() {
    let mut net = Net::new();
    let owner = net.alice.pubkey();
    let child = [0x71; 32];
    let key = *owner.as_array();
    let (s1, o1) = state_of(6, &[[dg(&key), EMPTY_DATA, [1, LAMPORTS, 0, 0], ZERO, ZERO, ZERO]]);
    let (s0, o0) = state_of(1, &[[dg(&child), [7; 4], [5, 3, 0, 0], ZERO, dg(&s1[..32]), [1, 2 * LAMPORTS, 0, 0]]]);
    net.settled_at(&s0, 2 * LAMPORTS);
    net.vault_put(v::V_FROZEN, &[1]);
    let found = [&[1][..], &o0[0], &6u64.to_le_bytes(), &[wind_out::SELF], &o1[0]].concat();
    let had = net.get(&owner).lamports;
    refused(net.below(&child, &key, &found, owner, Shown::Nothing), DENIED);
    assert_eq!(net.get(&owner).lamports, had);
    let from = Address::new_from_array([0xBC; 32]);
    let accounts = vec![AccountMeta::new(net.payer.pubkey(), true), rw(net.vault), AccountMeta::new(owner, true), ro(SYSTEM), ro(from),
        rw(net.went(&child)), rw(net.paid_below(&[child, key]))];
    let data = [&[v::ESCAPE_BELOW, 1][..], &5u32.to_le_bytes(), &(found.len() as u32).to_le_bytes()].concat();
    net.send(PROGRAM, accounts.clone(), data.clone()).unwrap();
    refused(net.send(PROGRAM, accounts, data), STATE);
    assert_eq!((net.get(&owner).lamports, word(&net.get(&net.vault).data, v::V_ESCAPED)), (had + LAMPORTS, LAMPORTS));
}

#[test]
fn a_solana_account_below_is_not_paid_as_one_made_there() {
    const RULE: &str = "Custom(311)";
    let (k, own) = (dg(COUNTER.as_ref()), COUNTERS.as_array());
    let child: [u8; 32] = core::array::from_fn(|i| if i == 0 { COUNTER.as_ref()[0] ^ 1 } else if i < 4 { COUNTER.as_ref()[i] } else { 1 });
    let mut net = gone();
    let (three, twelve) = (net.at_count(3), net.at_count(12));
    let sol = |x, n| [k, x, [1, n, 0, 0], ZERO, ZERO, ZERO];
    let away = marked(0, &BELOW, &[&child[..], own, &bytes(&marked(0, own, &three))[..]].concat());
    let (s1, o1) = state_of(6, &[sol(marked(0, own, &twelve), LAMPORTS)]);
    // The ledger holds three times as much for the instance: others have accounts there.
    let (s0, o0) = state_of(1, &[sol(away, 0), [dg(&child), [7; 4], [5, 3, 0, 0], ZERO, dg(&s1[..32]), [1, 3 * LAMPORTS, 0, 0]]]);
    net.settled_at(&s0, 5 * LAMPORTS);
    net.vault_put(v::V_FROZEN, &[1]);
    let made_there = [&[1][..], &o0[1], &6u64.to_le_bytes(), &[wind_out::SELF], &o1[0]].concat();
    refused(net.below(&child, COUNTER.as_array(), &made_there, COUNTER, Shown::Nothing), RULE);
    let found = [&[1][..], &o0[0], &child[..], own, bytes(&marked(0, own, &three)), &o0[1], &6u64.to_le_bytes(), &o1[0]].concat();
    net.escape(escaping(&found, None, &twelve), &[net.went(&child)]).unwrap();
    net.fetch().unwrap();
    assert!(!net.away());
    refused(net.below(&child, COUNTER.as_array(), &made_there, COUNTER, Shown::Nothing), RULE);
    assert_eq!((net.get(&COUNTER).lamports, word(&net.get(&net.vault).data, v::V_ESCAPED)), (LAMPORTS, LAMPORTS));
}

#[test]
fn a_program_somebody_can_change_does_not_send_its_accounts() {
    let mut net = Net::new();
    let loader = net.get(&COUNTERS).owner;
    let code = at(&[COUNTERS.as_ref()], &loader);
    let mut a = net.get(&code);
    a.data[12] = 1;
    net.svm.set_account(code, a.clone()).unwrap();
    refused(net.mover(), STATE);
    // Once nobody can, it does.
    a.data[12] = 0;
    net.svm.set_account(code, a).unwrap();
    net.mover().unwrap();
}

// --- Accounts made on either side ---

/// `[SSQcross, EMPTY]`.
const EMPTY: [u8; 9] = *b"SSQcross\x02";

impl Net {
    /// Alice's counter at the address its program derives for her, which holds nothing yet.
    fn born() -> (Self, u8) {
        let mut net = Net::new();
        let (k, bump) = Address::find_program_address(&[b"counter", net.alice.pubkey().as_ref()], &COUNTERS);
        net.counter = k;
        (net, bump)
    }

    fn make(&mut self, how: u8, bump: u8) -> Result<u64, String> {
        self.send(COUNTERS, vec![rw(self.counter), AccountMeta::new(self.alice.pubkey(), true), ro(SYSTEM)], vec![how, bump])
    }

    /// The program looks for the address, makes the counter if none is there, and counts.
    fn make_found(&mut self, n: u8) -> Result<u64, String> {
        self.send(COUNTERS, vec![rw(self.counter), AccountMeta::new(self.alice.pubkey(), true), ro(SYSTEM)], vec![4, n])
    }

    fn close(&mut self) -> Result<u64, String> {
        self.send(COUNTERS, vec![rw(self.counter), AccountMeta::new(self.alice.pubkey(), true)], vec![])
    }

    fn queued(&self) -> Address {
        let index = word(&self.get(&self.vault).data, v::V_DEPOSITS);
        at(&[v::DEPOSIT_SEED, self.vault.as_ref(), &index.to_le_bytes()], &PROGRAM)
    }

    /// The program sends the address where nothing is.
    fn send_empty(&mut self, by: AccountMeta, bump: u8) -> Result<u64, String> {
        let accounts = vec![rw(self.counter), AccountMeta::new(self.payer.pubkey(), true), rw(self.shell()), rw(self.vault), rw(self.queued()), ro(SYSTEM), ro(PROGRAM), by];
        self.send(COUNTERS, accounts, [&EMPTY[..], &[bump]].concat())
    }

    fn signs(&self) -> AccountMeta {
        AccountMeta::new_readonly(self.alice.pubkey(), true)
    }

    fn record(&self) -> Address {
        at(&[MOVER_SEED, self.vault.as_ref(), COUNTERS.as_ref()], &PROGRAM)
    }

    /// An exit of the address as an account of `owner`.
    fn exit_as(&self, mark: u64, owner: &Address, data: &[u8], n: u64) -> Crossing {
        Crossing { to: dg(self.counter.as_ref()), n, kind: ACCOUNT, data: marked(mark, owner.as_array(), data) }
    }

    /// An empty address that landed is free again. Anybody sends this.
    fn free(&mut self) -> Result<u64, String> {
        let payer = self.payer.pubkey();
        self.send(PROGRAM, vec![rw(self.counter), ro(SYSTEM), rw(self.shell()), rw(payer), rw(payer)], vec![BACK])
    }
}

/// Rent is on an instance what it is here.
#[test]
fn an_instances_rent_is_solanas() {
    let net = Net::new();
    let rent = net.get(&Address::new_from_array(dsig_solana_wire::claim_run::RENT_ID));
    assert_eq!(rent.data, dsig_solana_wire::claim_run::RENT);
}

#[test]
fn an_address_goes_down_empty_and_comes_home_with_what_was_made_there() {
    let (mut net, bump) = Net::born();
    let before = net.get(&net.vault).lamports;
    // The address is for whoever may make a counter there: not for another, and not with another bump.
    refused(net.send_empty(ro(net.alice.pubkey()), bump), DENIED);
    assert!(net.send_empty(net.signs(), bump.wrapping_sub(1)).is_err());
    let sent = net.send_empty(net.signs(), bump).unwrap();
    let (k, vault, shell) = (net.get(&net.counter), net.get(&net.vault), net.get(&net.shell()));
    assert_eq!((k.owner, k.data.len(), vault.lamports), (PROGRAM, 0, before + 1));
    assert_eq!((shell.data.len(), shell.data[S_PHASE], word(&shell.data, S_MARK)), (S_DATA, AWAY, 0));
    let nothing = marked(0, SYSTEM.as_array(), &[]);
    let data = *bytes(&carried(&dg(net.shell().as_ref()), &nothing));
    assert_eq!(vault.data[v::V_CHAIN..v::V_DEPOSITED], v::deposit_link(&H, &[0; 32], 0, 1, &wide(&dg(net.counter.as_ref())), ACCOUNT, &data));
    // While it is away nobody makes a counter there, in either way, and it does not leave twice.
    for how in [0, 1] {
        assert!(net.make(how, bump).is_err());
    }
    assert!(net.send_empty(net.signs(), bump).is_err());
    // Nor does its program by looking for the address itself, which it does for any other holder of nothing.
    assert!(net.make_found(1).is_err());

    // Below the counter was made there, with 1,000,000 lamports, and counted to 7.
    let (seven, record) = (net.at_count(7), net.record());
    let x = net.exit_as(0, &COUNTERS, &seven, 1_000_000);
    let rest = [COUNTERS.as_ref(), &[0], &seven].concat();
    refused(net.land_as(&x, &rest, &[record]), STATE); // Its accounts do not cross to this vault.
    net.mover().unwrap();
    refused(net.land_as(&x, &rest, &[]), STATE);
    refused(net.land_as(&x, &[SYSTEM.as_ref(), &[0], &seven].concat(), &[record]), DENIED); // Nor is it another's.
    let landed = net.land_as(&x, &rest, &[record]).unwrap();
    let fetched = net.fetch().unwrap();
    assert_eq!((net.get(&net.counter).owner, net.get(&net.counter).data), (COUNTERS, seven));
    net.count(1).unwrap();
    assert_eq!(net.get(&net.counter).data, net.at_count(8));
    assert_eq!(net.get(&net.shell()).lamports, 0);
    println!("units: an empty address leaves {sent}, lands as a counter {landed}, is fetched {fetched}");
}

#[test]
fn a_program_that_looks_for_its_address_makes_its_counter_there() {
    let (mut net, _) = Net::born();
    let first = net.make_found(3).unwrap();
    let again = net.make_found(4).unwrap();
    assert_eq!((net.get(&net.counter).owner, net.get(&net.counter).data), (COUNTERS, net.at_count(7)));
    println!("units: looked for and made {first}, looked for and counted {again}");
}

#[test]
fn an_address_that_is_empty_again_is_free_on_solana() {
    for born_here in [true, false] {
        let (mut net, bump) = Net::born();
        net.mover().unwrap();
        // It left as a counter, which its program closed below; or empty, and nothing was made there.
        if born_here {
            let made = net.make(0, bump).unwrap();
            net.count(5).unwrap();
            println!("units: a counter is made on Solana {made}");
            net.leave().unwrap();
        } else {
            net.send_empty(net.signs(), bump).unwrap();
        }
        let x = net.exit_as(0, &SYSTEM, &[], 1);
        let landed = net.land_as(&x, &[SYSTEM.as_ref(), &[0]].concat(), &[]).unwrap();
        assert!(net.fetch().is_err() && net.make(1, bump).is_err(), "it is the bridge's");
        let freed = net.free().unwrap();
        assert_eq!((net.get(&net.counter).owner, net.get(&net.counter).data.len(), net.get(&net.shell()).lamports), (SYSTEM, 0, 0));
        // The program makes a counter there again, in the way for an address with lamports, and it counts from nothing.
        let made = net.make(1, bump).unwrap();
        net.count(1).unwrap();
        assert_eq!((net.get(&net.counter).owner, net.get(&net.counter).data), (COUNTERS, net.at_count(1)));
        println!("units: an empty address lands {landed}, is free {freed}; a counter is made there {made}");
        net.close().unwrap();
        assert_eq!(net.get(&net.counter).lamports, 0);
        net.make(1, bump).unwrap();
    }
}

/// The holder of a key sends its address by the bridge's own instruction.
#[test]
fn a_holder_sends_the_address_of_a_key() {
    let mut net = Net::new();
    net.counter = net.alice.pubkey();
    let accounts = |net: &Net, signs: bool| {
        let k = AccountMeta::new(net.counter, signs);
        vec![k.clone(), k, AccountMeta::new(net.payer.pubkey(), true), rw(net.shell()), rw(net.vault), rw(net.queued()), ro(SYSTEM)]
    };
    refused(net.send(PROGRAM, accounts(&net, false), vec![TAKE]), DENIED);
    let held = net.get(&net.counter).lamports;
    let before = net.get(&net.vault).lamports;
    net.send(PROGRAM, accounts(&net, true), vec![TAKE]).unwrap();
    assert_eq!((net.get(&net.counter).owner, net.get(&net.vault).lamports), (PROGRAM, before + held));
    // An account with something in it is not empty, whoever signs.
    let mut net = Net::new();
    net.counter = net.alice.pubkey();
    let owned = Account { owner: COUNTERS, data: vec![0; 40], ..net.get(&net.counter) };
    net.svm.set_account(net.counter, owned).unwrap();
    refused(net.send(PROGRAM, accounts(&net, true), vec![TAKE]), DENIED);
}

/// An address that a dead instance has comes back: as it left, or as the counter that was made there.
#[test]
fn a_dead_instance_gives_an_address_back() {
    let (mut net, bump) = Net::born();
    let record = net.queued();
    net.send_empty(net.signs(), bump).unwrap();
    net.vault_put(v::V_FROZEN, &[1]);
    let payer = net.payer.pubkey();
    net.send(PROGRAM, vec![rw(net.vault), rw(record), rw(payer), rw(net.counter), rw(net.shell())], vec![RECLAIM]).unwrap();
    net.free().unwrap();
    net.make(0, bump).unwrap();

    let (mut net, bump) = Net::born();
    net.send_empty(net.signs(), bump).unwrap();
    let twelve = net.at_count(12);
    let (state, opening) = state_of(1, &[[dg(net.counter.as_ref()), marked(0, COUNTERS.as_array(), &twelve), [1, LAMPORTS, 0, 0], ZERO, ZERO, ZERO]]);
    net.settled_at(&state, LAMPORTS);
    net.mover().unwrap();
    net.vault_put(v::V_FROZEN, &[1]);
    let data = escaping(&[&[0][..], &opening[0]].concat(), None, &twelve);
    refused(net.escape(data.clone(), &[]), STATE);
    let units = net.escape(data, &[net.record()]).unwrap();
    println!("units: a counter that was made there, out of a dead instance {units}");
    net.fetch().unwrap();
    assert_eq!((net.get(&net.counter).lamports, net.get(&net.counter).data), (LAMPORTS, twelve));
}

/// The program's own rule about an address where nothing is, which an instance keeps by not telling it that of an address that may be above.
#[test]
fn a_counter_counts_unless_an_account_is_there() {
    let mut net = Net::new();
    let stop = Address::new_from_array([0x57; 32]);
    let ask = |net: &mut Net| net.send(COUNTERS, vec![rw(COUNTER), net.signs(), ro(stop)], vec![2, 4]);
    ask(&mut net).unwrap();
    assert_eq!(net.get(&COUNTER).data, net.at_count(7));
    net.put(stop, COUNTERS, LAMPORTS, vec![0; 40]);
    refused(ask(&mut net), "AccountAlreadyInitialized");
}

/// What leaves with less than its rent would not be exempt from it when it is home.
#[test]
fn an_account_leaves_with_its_rent() {
    let mut net = Net::new();
    net.mover().unwrap();
    let short = net.svm.minimum_balance_for_rent_exemption(40) - 1;
    let was = net.get(&COUNTER);
    net.put(COUNTER, COUNTERS, short, was.data.clone());
    refused(net.leave(), "InsufficientFunds");
    net.put(COUNTER, COUNTERS, short + 1, was.data);
    net.leave().unwrap();
}
