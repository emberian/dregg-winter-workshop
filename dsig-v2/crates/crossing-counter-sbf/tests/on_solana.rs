// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter goes down to an instance and comes home, on Solana: the bridge program and the counter in LiteSVM (Lean `PanZk.Zkvm.AccountHomes`).
//! What the instance does between is the exit and the settled state these tests write into the vault's own records.
//!
//! Needs `../solana-squared-sbf/target/deploy/solana_squared_sbf.so` (or `SOLANA_SQUARED_SBF_SO`) and `artifacts/crossing_counter.so`.

use dsig_solana_wire::bridge_vault::{self as v, EXIT_DEPTH, exit_leaf, exit_root_of_path};
use dsig_solana_wire::claim_run::{BRIDGE, bytes, dg};
use dsig_solana_wire::crossing::*;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, DEPTH, ZERO, carried, chain_from, compress, wide};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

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
    /// A vault its committee vouches for, and alice's counter at 3.
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let so = std::env::var("SOLANA_SQUARED_SBF_SO").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../solana-squared-sbf/target/deploy/solana_squared_sbf.so").into());
        svm.add_program(PROGRAM, &std::fs::read(so).unwrap()).unwrap();
        svm.add_program(COUNTERS, &std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/crossing_counter.so")).unwrap()).unwrap();
        let [alice, payer] = [1, 2].map(|n| Keypair::new_from_array([n; 32]));
        for k in [&alice, &payer] {
            svm.airdrop(&k.pubkey(), 10_000_000_000).unwrap();
        }
        let vault = at(&[v::VAULT_SEED, payer.pubkey().as_ref(), &[0; 32]], &PROGRAM);
        let mut net = Net { svm, alice, payer, vault, fees: 0 };
        let mut b = vec![0; v::VAULT_LEN];
        b[..8].copy_from_slice(v::VAULT_SEED);
        b[v::V_AUTHORITY..v::V_NAMESPACE].copy_from_slice(net.payer.pubkey().as_ref());
        net.put(vault, PROGRAM, 50_000_000, b);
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
        self.send(COUNTERS, vec![rw(COUNTER), AccountMeta::new_readonly(self.alice.pubkey(), true)], vec![n])
    }

    fn shell(&self) -> Address {
        at(&[SHELL_SEED, COUNTER.as_ref()], &PROGRAM)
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
        let alice = AccountMeta::new_readonly(self.alice.pubkey(), true);
        self.send(PROGRAM, vec![payer, ro(self.vault), alice, ro(SYSTEM), ro(COUNTERS), ro(code), rw(record), ro(SYSTEM)], vec![MOVER])
    }

    fn leave(&mut self) -> Result<u64, String> {
        let index = word(&self.get(&self.vault).data, v::V_DEPOSITS);
        let record = at(&[v::DEPOSIT_SEED, self.vault.as_ref(), &index.to_le_bytes()], &PROGRAM);
        let mover = at(&[MOVER_SEED, self.vault.as_ref(), COUNTERS.as_ref()], &PROGRAM);
        let accounts = vec![
            rw(COUNTER), ro(self.signing()), AccountMeta::new(self.payer.pubkey(), true), rw(self.shell()), rw(self.vault), ro(mover), rw(record),
            ro(SYSTEM), ro(PROGRAM), AccountMeta::new_readonly(self.alice.pubkey(), true),
        ];
        self.send(COUNTERS, accounts, [&b"SSQcross"[..], &[0, self.bump()]].concat())
    }

    fn fetch(&mut self) -> Result<u64, String> {
        let payer = self.payer.pubkey();
        let accounts = vec![rw(COUNTER), ro(self.signing()), rw(self.shell()), rw(payer), rw(payer), ro(PROGRAM)];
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

    fn land(&mut self, x: &Crossing, rest: &[u8]) -> Result<u64, String> {
        let (batch, claim) = self.settled(x);
        let payer = self.payer.pubkey();
        let accounts = vec![AccountMeta::new(payer, true), rw(self.vault), rw(batch), rw(payer), rw(COUNTER), rw(self.shell()), ro(SYSTEM), ro(SYSTEM)];
        self.send(PROGRAM, accounts, [&[LAND][..], &claim, rest].concat())
    }

    /// The counter as it would be at `n`.
    fn at_count(&self, n: u64) -> Vec<u8> {
        [self.alice.pubkey().as_ref(), &n.to_le_bytes()].concat()
    }

    fn away(&self) -> bool {
        self.get(&COUNTER).owner == PROGRAM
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
    for given in [0u8, 1] {
        let mut net = gone();
        let twelve = net.at_count(12);
        let x = if given == 0 { marked(0, COUNTERS.as_array(), &twelve) } else { sealed(0, &BRIDGE, COUNTERS.as_array(), &twelve) };
        let k = dg(COUNTER.as_ref());
        let record = [k, x, [1, LAMPORTS, 0, 0], ZERO, ZERO, ZERO];
        let siblings = [[3u64; 4]; DEPTH];
        let acc = siblings.iter().enumerate().fold(chain_from(ZERO, &record), |n, (l, s)| if k[0] >> l & 1 == 1 { compress(s, &n) } else { compress(&n, s) });
        let (done, reg, counters) = ([1; 4], [2; 4], [LAMPORTS, 0, 5, 0]);
        let top = chain_from(ZERO, &[acc, done, [counters[1], 1, 0, 0]]);
        let state = wide(&chain_from(ZERO, &[top, reg, [counters[0], counters[2], counters[3], 0]]));
        net.vault_put(v::V_STATE, &state);
        net.vault_put(v::V_INBOX, &1u64.to_le_bytes());
        net.vault_put(v::V_TAKEN, &LAMPORTS.to_le_bytes());
        let opening: Vec<u8> = [&[done, reg, counters][..], &record, &siblings].concat().iter().flat_map(|x| *bytes(x)).collect();
        let places = at(&[v::ESCAPE_SEED, vault.as_ref(), &(k[0] as u32 >> v::ESCAPE_BITS).to_le_bytes()], &PROGRAM);
        let accounts = vec![AccountMeta::new(payer, true), rw(vault), rw(places), rw(COUNTER), rw(shell), ro(SYSTEM), ro(SYSTEM)];
        let data = |n: &[u8]| [&[ESCAPE][..], &opening, &[given, 0], n].concat();
        refused(net.send(PROGRAM, accounts.clone(), data(&twelve)), STATE); // The instance lives.
        net.vault_put(v::V_FROZEN, &[1]);
        refused(net.send(PROGRAM, accounts.clone(), data(&net.at_count(13))), DENIED);
        let units = net.send(PROGRAM, accounts.clone(), data(&twelve)).unwrap();
        println!("units: out of a dead instance {units}");
        refused(net.send(PROGRAM, accounts, data(&twelve)), STATE); // Once.
        net.fetch().unwrap();
        assert_eq!((net.get(&COUNTER).lamports, net.get(&COUNTER).data), (LAMPORTS, twelve));
    }
}

#[test]
fn a_program_somebody_can_change_does_not_send_its_accounts() {
    let mut net = Net::new();
    let loader = net.get(&COUNTERS).owner;
    let code = at(&[COUNTERS.as_ref()], &loader);
    let mut a = net.get(&code);
    a.data[12] = 1;
    net.svm.set_account(code, a).unwrap();
    refused(net.mover(), STATE);
}
