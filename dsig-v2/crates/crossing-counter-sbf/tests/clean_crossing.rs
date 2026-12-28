// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter goes down to the ledger of a proof vault and comes home, in LiteSVM: Lean's `crossing.so` (`SolanaLift.Vault.CleanCrossing`)
//! beside the seven instructions of `vault_node.so` and `trampoline.so`. The counter's program is the one that crosses to the committee's
//! vault, unchanged: it sends `TAKE` and `SEAL` to the bridge it was built for, and knows nothing of the vault's queue.
//!
//! What the ledger does between is a settled batch that these tests write, with a receipt in the decider's name.

use dsig_solana_wire::bridge_vault as v;
use dsig_solana_wire::claim_run::{BRIDGE, TOKEN, child, dg};
use dsig_solana_wire::crossing as x;
use dsig_solana_wire::crossing::{MINT_LEN, TOKEN_LEN};
use dsig_solana_wire::escape_item as item;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::{Dg, ZERO, bytes as dg_bytes, chain_from};
use dsig_solana_wire::places::{EMPTY, among, digit, lone, place};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

/// Where the counter's program looks for the bridge.
const CROSSING: Address = Address::new_from_array([97; 32]);
const VAULT_PROGRAM: Address = Address::new_from_array([94; 32]);
const TRAMPOLINE: Address = Address::new_from_array([98; 32]);
const DECIDER: Address = Address::new_from_array([95; 32]);
/// The program of the vault's way out, which is not the one that settles.
const ESCAPER: Address = Address::new_from_array([99; 32]);
const COUNTERS: Address = Address::new_from_array([0xC0; 32]);
const COUNTER: Address = Address::new_from_array([0xC1; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const SPL: Address = Address::new_from_array(TOKEN);
const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const LOADER: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const BATCH_KEY: [u8; 32] = [0xC1; 32];
const LAMPORTS: u64 = 5_000_000;
const FEE: u64 = 5_000;
const WIND: u64 = 300;

fn rw(k: Address) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn ro(k: Address) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}
fn by(k: Address) -> AccountMeta {
    AccountMeta::new(k, true)
}
fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}
fn metas(ms: &[v::V3AccountMeta]) -> Vec<AccountMeta> {
    ms.iter().map(|m| AccountMeta { pubkey: Address::new_from_array(m.pubkey), is_signer: m.is_signer, is_writable: m.is_writable }).collect()
}
fn alice() -> Keypair {
    Keypair::new_from_array([1; 32])
}
/// What the vault pins of the program of its way out, and its name.
fn pins() -> [u8; item::PINS] {
    let mut p = [31; item::PINS];
    p[128..136].copy_from_slice(&1u64.to_le_bytes());
    p
}
fn escape_key() -> [u8; 32] {
    item::pinned_name(&H, &pins())
}
fn count(n: u64) -> Vec<u8> {
    [alice().pubkey().as_ref(), &n.to_le_bytes()].concat()
}
/// A check's number, or none for a fault of another kind.
type Sent = Result<u64, Option<u64>>;

struct World {
    svm: LiteSVM,
    payer: Keypair,
    vault: Address,
    /// Signatures paid for, by the payer.
    signed: u64,
    /// The number of the last departure, once its shell is gone.
    mark_was: u64,
}

impl World {
    fn artifact(name: &str) -> Vec<u8> {
        let path = format!("{}/artifacts/{name}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all writes it)"))
    }

    /// The vault, the mint of its tickets, the counter and the record that its program's accounts cross.
    fn new() -> Self {
        let mut svm = LiteSVM::new().with_feature_set(LiteSVM::mainnet_feature_set()).with_builtins().with_precompiles().with_sigverify(true);
        for (at, so) in [(CROSSING, "crossing.so"), (VAULT_PROGRAM, "vault_node.so"), (TRAMPOLINE, "trampoline.so"), (COUNTERS, "crossing_counter.so"), (ESCAPER, "escape_item.so")] {
            svm.add_program(at, &Self::artifact(so)).unwrap();
        }
        let payer = Keypair::new_from_array([2; 32]);
        let ns = [0x77; 32];
        let vault = Address::find_program_address(&[v::VAULT_SEED, payer.pubkey().as_ref(), &ns], &VAULT_PROGRAM).0;
        let mut w = World { svm, payer, vault, signed: 0, mark_was: 0 };
        w.put(w.payer.pubkey(), SYSTEM, 10_000_000_000, vec![]);
        w.put(alice().pubkey(), SYSTEM, 1_000_000_000, vec![]);
        w.put(COUNTER, COUNTERS, LAMPORTS, count(3));
        w.clock(100);
        let ix = v::encode_init_vault_v3(
            &ns,
            DECIDER.as_array(),
            TRAMPOLINE.as_array(),
            &v::settle_vk_hash_v3(&H, DECIDER.as_array(), &BATCH_KEY, vault.as_array()),
            &v::escape_vk_hash_v3(&H, ESCAPER.as_array(), &escape_key(), vault.as_array()),
            &[0x55; 32],
            &[0xEE; 32],
            &[0x11; 32],
            50,
            100,
            WIND,
            0,
            0,
        );
        let me = w.payer.pubkey();
        w.send(VAULT_PROGRAM, metas(&v::init_vault_v3_accounts(*me.as_array(), *vault.as_array(), *SYSTEM.as_array())), ix.to_vec(), &[]).unwrap();
        w.send(CROSSING, vec![by(me), ro(vault), rw(w.mint()), ro(SYSTEM), ro(SPL)], vec![x::OPEN], &[]).unwrap();
        let code = Address::find_program_address(&[COUNTERS.as_ref()], &LOADER).0;
        w.send(CROSSING, vec![by(me), ro(vault), rw(w.mover()), ro(COUNTERS), ro(code), ro(SYSTEM)], vec![x::MOVER], &[]).unwrap();
        // The payer's own account for tickets.
        w.put(w.tickets(), SPL, w.rent(TOKEN_LEN), token(&w.mint(), &me, 0));
        w
    }

    fn put(&mut self, k: Address, owner: Address, lamports: u64, data: Vec<u8>) {
        self.svm.set_account(k, Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    fn clock(&mut self, slot: u64) {
        self.svm.set_sysvar(&Clock { slot, unix_timestamp: 1_000, ..Default::default() });
    }
    fn get(&self, k: &Address) -> Account {
        self.svm.get_account(k).unwrap_or_default()
    }
    fn rent(&self, len: usize) -> u64 {
        self.svm.minimum_balance_for_rent_exemption(len)
    }
    fn at(&self, seeds: &[&[u8]], program: &Address) -> Address {
        Address::find_program_address(seeds, program).0
    }
    fn mint(&self) -> Address {
        self.at(&[x::TICKET_SEED, self.vault.as_ref()], &CROSSING)
    }
    fn mover(&self) -> Address {
        self.at(&[x::MOVER_SEED, self.vault.as_ref(), COUNTERS.as_ref()], &CROSSING)
    }
    fn shell(&self) -> Address {
        self.at(&[x::SHELL_SEED, COUNTER.as_ref()], &CROSSING)
    }
    fn tickets(&self) -> Address {
        Address::new_from_array([0xA7; 32])
    }
    fn reserve(&self) -> Address {
        self.at(&[v::RESERVE_V3_SEED, self.vault.as_ref(), self.mint().as_ref()], &VAULT_PROGRAM)
    }
    fn entry(&self, seq: u64) -> Address {
        self.at(&[v::INBOX_V3_SEED, self.vault.as_ref(), &seq.to_le_bytes()], &VAULT_PROGRAM)
    }
    fn state(&self) -> v::VaultV3 {
        v::VaultV3::from_bytes(&self.get(&self.vault).data).unwrap()
    }
    fn phase(&self) -> u8 {
        self.get(&self.shell()).data[x::S_PHASE]
    }
    fn mark(&self) -> u64 {
        word(&self.get(&self.shell()).data, x::S_MARK)
    }

    fn send(&mut self, program: Address, accounts: Vec<AccountMeta>, data: Vec<u8>, extra: &[&Keypair]) -> Sent {
        let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat() };
        let ixs = [limit, Instruction { program_id: program, accounts, data }];
        let payer = self.payer.insecure_clone();
        let mut signers: Vec<&Keypair> = vec![&payer];
        signers.extend_from_slice(extra);
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&ixs, Some(&payer.pubkey()), &signers, self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) {
            Ok(m) => {
                self.signed += signers.len() as u64;
                Ok(m.compute_units_consumed)
            }
            Err(e) => {
                // A transaction that fails is paid for too.
                self.signed += signers.len() as u64;
                let log = e.meta.logs.join("\n");
                let prefix = format!("Program {program} failed: custom program error: 0x");
                let check = log.lines().find(|l| l.contains(&prefix)).and_then(|l| u64::from_str_radix(l.strip_prefix(&prefix)?, 16).ok()?.checked_sub(1));
                assert!(!log.contains("ccess violation"), "a fault that is no check's: {log}");
                if check.is_none() {
                    println!("{log}");
                }
                Err(check)
            }
        }
    }

    /// The counter's program sends its account away: `TAKE`, and `SEAL` once it has emptied it.
    fn leave(&mut self) -> Sent {
        let (signing, bump) = Address::find_program_address(&[x::SIGNER_SEED], &COUNTERS);
        let accounts = vec![
            rw(COUNTER), ro(signing), by(self.payer.pubkey()), rw(self.shell()), ro(self.vault), ro(self.mover()), ro(SYSTEM), ro(SYSTEM), ro(CROSSING),
            AccountMeta::new_readonly(alice().pubkey(), true),
        ];
        self.send(COUNTERS, accounts, [&b"SSQcross"[..], &[0, bump]].concat(), &[&alice()])
    }

    fn send_accounts(&self) -> Vec<AccountMeta> {
        let seq = self.state().inbox_seq;
        vec![
            by(self.payer.pubkey()), rw(COUNTER), rw(self.shell()), rw(self.vault), rw(self.entry(seq)), rw(self.entry(seq + 1)), ro(SYSTEM),
            rw(self.mint()), rw(self.tickets()), rw(self.reserve()), ro(SPL), ro(VAULT_PROGRAM),
        ]
    }
    /// The account goes into the vault's queue.
    fn depart(&mut self) -> Sent {
        let accounts = self.send_accounts();
        self.send(CROSSING, accounts, vec![x::SEND], &[])
    }

    /// The counter's program takes its account back and closes the shell.
    fn fetch(&mut self) -> Sent {
        let (signing, bump) = Address::find_program_address(&[x::SIGNER_SEED], &COUNTERS);
        let payer = self.payer.pubkey();
        let accounts = vec![rw(COUNTER), ro(signing), rw(self.shell()), rw(payer), rw(payer), ro(CROSSING)];
        self.send(COUNTERS, accounts, [&b"SSQcross"[..], &[1, bump]].concat(), &[])
    }

    /// Settle a batch that takes in the whole queue and has the exits `exits`.
    fn settle(&mut self, exits: &[v::ExitV3]) -> (u64, Address) {
        let mut post = self.state().state_root;
        post[0] = post[0].wrapping_add(1);
        self.settle_to(post, exits)
    }

    /// The same, to the state with the root `post_root`.
    fn settle_to(&mut self, post_root: [u8; 32], exits: &[v::ExitV3]) -> (u64, Address) {
        let (vault, me, s) = (self.vault, self.payer.pubkey(), self.state());
        let stmt = v::SettleStatementV3 {
            instance_id: *vault.as_array(),
            pre_root: s.state_root,
            post_root,
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: v::exit_v3_root(&H, vault.as_array(), exits),
            exits_count: exits.len() as u32,
            exits_sol_total: exits.iter().map(|e| e.amount).sum(),
            proved_committee_root: s.committee_root,
            consumed_inbox_chain: if s.consumed_seq == s.inbox_seq { [0; 32] } else { s.inbox_chain },
            consumed_to: s.inbox_seq,
            l1_ref_slot: 100,
        };
        let rcpt = Address::new_from_array([0x69; 32]);
        let outbox = self.at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &s.batch_seq.to_le_bytes()], &VAULT_PROGRAM);
        self.put(rcpt, DECIDER, 10_000_000, stmt.to_verified_receipt(&BATCH_KEY, &[1; 32], &[2; 32], me.as_array()).to_vec());
        let accounts = metas(&v::settle_v3_accounts(*me.as_array(), *vault.as_array(), *rcpt.as_array(), *outbox.as_array(), *SYSTEM.as_array(), *vault.as_array(), *vault.as_array()));
        self.send(VAULT_PROGRAM, accounts, vec![v::OP_SETTLE], &[]).unwrap();
        (s.batch_seq, outbox)
    }

    fn caller(&self) -> Address {
        self.at(&[v::CALLER_SEED, self.vault.as_ref(), &BRIDGE], &TRAMPOLINE)
    }
    /// The call that the ledger's exit for the counter names: what it is now, or its departure given back.
    fn landing(&self, now: Option<&[u8]>) -> Vec<u8> {
        let digest = now.map(|d| dg_bytes(&x::marked(self.mark(), COUNTERS.as_array(), d)));
        x::land_call(
            CROSSING.as_array(),
            self.caller().as_array(),
            self.vault.as_array(),
            COUNTER.as_array(),
            self.shell().as_array(),
            self.entry(self.mark() - 1).as_array(),
            VAULT_PROGRAM.as_array(),
            digest.as_ref(),
        )
    }
    /// The trampoline's claim of exit `index` of the batch, which calls `call` from `from`.
    fn claim(&self, batch: u64, outbox: Address, exits: &[v::ExitV3], index: usize, from: &[u8; 32], call: &[u8]) -> (Vec<AccountMeta>, Vec<u8>) {
        let (_, path) = v::exit_v3_proof(&H, self.vault.as_array(), exits, index);
        let claim = v::encode_claim_exit_v3(batch, index as u64, &exits[index], &path);
        let pda = self.at(&[v::TRAMPOLINE_SEED, self.vault.as_ref()], &TRAMPOLINE);
        let to = Address::new_from_array(exits[index].recipient);
        let mut accounts = vec![rw(self.vault), rw(outbox), rw(to), rw(self.payer.pubkey()), ro(pda), ro(VAULT_PROGRAM), ro(Address::new_from_array(call[..32].try_into().unwrap()))];
        let c = v::Call::read(call).unwrap();
        accounts.extend(c.accounts().map(|(k, w)| AccountMeta { pubkey: Address::new_from_array(*k), is_signer: false, is_writable: w }));
        (accounts, v::encode_trampoline_v3(&claim, from, call))
    }
    fn exit_of(&self, call: &[u8], from: &[u8; 32], amount: u64) -> v::ExitV3 {
        v::ExitV3 { mint: [0; 32], amount, decimals: 0, recipient: *COUNTER.as_array(), call_hash: dg_bytes(&v::call_digest(from, call)) }
    }

    /// Anybody tells the bytes of the digest that landed.
    fn fill(&mut self, owner: &Address, data: &[u8]) -> Sent {
        let accounts = vec![by(self.payer.pubkey()), ro(COUNTER), rw(self.shell()), ro(SYSTEM), ro(SPL)];
        self.send(CROSSING, accounts, [&[x::FILL][..], owner.as_ref(), &[0], data].concat(), &[])
    }

    /// The ticket's entry, which a batch took in, is closed for who paid for it.
    fn close_ticket(&mut self) {
        let (me, entry) = (self.payer.pubkey(), self.entry(self.mark_was));
        self.send(VAULT_PROGRAM, metas(&v::close_consumed_inbox_v3_accounts(*self.vault.as_array(), *entry.as_array(), *me.as_array(), *me.as_array())), vec![v::OP_CLOSE_CONSUMED_INBOX], &[]).unwrap();
    }
}

fn token(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; TOKEN_LEN];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

/// What the payer has paid when all is home, beyond the fees: nothing that somebody else holds for it.
fn paid(w: &World, began: u64) -> u64 {
    began - w.get(&w.payer.pubkey()).lamports - FEE * w.signed
}

/// A counter on its way, in the vault's queue: the world, and what the payer had before it left.
fn away() -> (World, u64) {
    let mut w = World::new();
    let began = w.get(&w.payer.pubkey()).lamports;
    w.signed = 0;
    w.leave().unwrap();
    assert_eq!(w.phase(), x::SEALED_UP);
    let c = w.get(&COUNTER);
    assert_eq!((c.owner, c.data.len(), c.lamports), (CROSSING, 0, LAMPORTS));
    let seq = w.state().inbox_seq;
    let units = w.depart().unwrap();
    println!("SEND: {units} units");
    assert_eq!((w.phase(), w.mark(), w.state().inbox_seq), (x::AWAY, seq + 1, seq + 2));
    (w, began)
}

#[test]
fn the_program_has_eleven_instructions_and_the_vault_seven() {
    let ops = |name: &str| -> Vec<u8> { String::from_utf8(World::artifact(name)).unwrap().lines().map(|l| l.parse().unwrap()).collect() };
    let mut beside = x::BESIDE.to_vec();
    beside.sort();
    assert_eq!(ops("crossing.opcodes"), beside);
    assert_eq!(ops("vault_node.opcodes"), v::VAULT_NODE_OPCODES);
    // The vault takes none of them.
    let mut w = World::new();
    for op in x::BESIDE {
        assert_eq!(w.send(VAULT_PROGRAM, vec![], vec![op], &[]), Err(Some(8)), "{op}");
    }
}

#[test]
fn a_departure_is_two_entries_and_only_this_program_makes_its_ticket() {
    let (mut w, _) = away();
    let (mark, shell) = (w.mark(), w.shell());
    let (lamports, _) = v::InboxRecordV3::from_account_bytes(&w.get(&w.entry(mark - 1)).data).unwrap();
    assert_eq!((lamports.mint, lamports.amount, lamports.refund_to, lamports.l2_recipient), ([0; 32], LAMPORTS, *shell.as_array(), *COUNTER.as_array()));
    let entry = w.get(&w.entry(mark));
    let (ticket, brings) = v::InboxRecordV3::from_account_bytes(&entry.data).unwrap();
    assert_eq!((ticket.mint, ticket.amount, ticket.l2_recipient), (*w.mint().as_array(), 1, *COUNTER.as_array()));
    assert_eq!(ticket.refund_to, *w.payer.pubkey().as_array());
    let digest = dg_bytes(&x::marked(mark, COUNTERS.as_array(), &count(3)));
    assert_eq!(brings, x::departure(COUNTERS.as_array(), &digest));
    assert_eq!(x::read_departure(brings), Some((COUNTERS.as_array(), &digest)));
    // The vault counts the lamports, its reserve has the ticket, and the payer's account for tickets has none.
    assert_eq!(word(&w.get(&w.vault).data, 400), LAMPORTS);
    assert_eq!((word(&w.get(&w.reserve()).data, 64), word(&w.get(&w.tickets()).data, 64)), (1, 0));
    // The mint's authority is its own address, and one ticket was ever made.
    let mint = w.get(&w.mint());
    assert_eq!((&mint.data[4..36], word(&mint.data, 36), mint.data[44]), (w.mint().as_ref(), 1, 0));
    // Nobody else mints one: the token program asks for the mint's signature, which only this program gives, and only in `SEND`.
    let (me, tickets) = (w.payer.pubkey(), w.tickets());
    let mint_to = [&[7u8][..], &1u64.to_le_bytes()].concat();
    assert!(w.send(SPL, vec![rw(w.mint()), rw(tickets), by(me)], mint_to, &[]).is_err());
    // The account is sent once.
    assert_eq!(w.depart(), Err(Some(935)));
    assert_eq!(w.leave().map_err(|_| ()), Err(()));
}

#[test]
fn a_counter_goes_down_and_comes_home_changed() {
    let (mut w, began) = away();
    w.mark_was = w.mark();
    // Below, its program counted to 7 and the account paid 1,000 lamports away. The ledger's exit is a call of `LAND` by its bridge, which pays the account.
    let call = w.landing(Some(&count(7)));
    let exits = [w.exit_of(&call, &BRIDGE, LAMPORTS - 1_000)];
    let (batch, outbox) = w.settle(&exits);
    let (accounts, data) = w.claim(batch, outbox, &exits, 0, &BRIDGE, &call);
    // Nobody but the trampoline lands it: not who has the call's bytes, and not a call that another account of the ledger asked for.
    let direct: Vec<AccountMeta> = accounts[7..].to_vec();
    assert_eq!(w.send(CROSSING, direct, x::land_data(Some(&[9; 32])).to_vec(), &[]), Err(Some(954)));
    let units = w.send(TRAMPOLINE, accounts.clone(), data.clone(), &[]).unwrap();
    println!("the claim and LAND: {units} units");
    assert_eq!(w.phase(), x::LANDED);
    assert!(w.send(TRAMPOLINE, accounts, data, &[]).is_err(), "an exit is claimed once");
    // The entry of its lamports is closed, and what it cost is the shell's.
    assert_eq!(w.get(&w.entry(w.mark() - 1)).lamports, 0);
    // The bytes are those of the digest and no others.
    assert_eq!(w.fill(&COUNTERS, &count(8)), Err(Some(285)));
    assert_eq!(w.fill(&SPL, &count(7)), Err(Some(266)));
    assert_eq!(w.fetch().map_err(|_| ()), Err(()), "the program has no account to fetch before its bytes are told");
    w.fill(&COUNTERS, &count(7)).unwrap();
    assert_eq!(w.phase(), x::HOME);
    w.fetch().unwrap();
    let c = w.get(&COUNTER);
    assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(7), LAMPORTS - 1_000));
    assert_eq!(w.get(&w.shell()).lamports, 0);
    w.close_ticket();
    // The payer has all back but what the vault keeps for good: its reserve of tickets, made with the first departure.
    assert_eq!(paid(&w, began), w.rent(TOKEN_LEN));
    // And the vault what the account paid away below.
    assert_eq!(w.get(&w.vault).lamports, w.rent(v::VAULT_V3_LEN) + 1_000);
}

#[test]
fn a_departure_given_back_comes_home_as_it_left() {
    let (mut w, began) = away();
    w.mark_was = w.mark();
    let call = w.landing(None);
    let exits = [w.exit_of(&call, &BRIDGE, LAMPORTS)];
    let (batch, outbox) = w.settle(&exits);
    let (accounts, data) = w.claim(batch, outbox, &exits, 0, &BRIDGE, &call);
    w.send(TRAMPOLINE, accounts, data, &[]).unwrap();
    assert_eq!(w.phase(), x::HOME);
    w.fetch().unwrap();
    let c = w.get(&COUNTER);
    assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(3), LAMPORTS));
    w.close_ticket();
    assert_eq!(paid(&w, began), w.rent(TOKEN_LEN));
}

#[test]
fn a_call_that_the_bridge_did_not_ask_for_lands_nothing() {
    let (mut w, _) = away();
    // An account of the ledger asks for the same call. The trampoline signs for that account, and `LAND` asks for the bridge's address.
    let from = [0x33; 32];
    let mut call = w.landing(Some(&count(1_000_000)));
    let theirs = w.at(&[v::CALLER_SEED, w.vault.as_ref(), &from], &TRAMPOLINE);
    call[34..66].copy_from_slice(theirs.as_ref());
    let exits = [w.exit_of(&call, &from, 1)];
    let (batch, outbox) = w.settle(&exits);
    let (accounts, data) = w.claim(batch, outbox, &exits, 0, &from, &call);
    assert!(w.send(TRAMPOLINE, accounts, data, &[]).is_err());
    assert_eq!(w.phase(), x::AWAY);
}

#[test]
fn out_of_a_frozen_vault_that_never_took_it_in() {
    for direct in [false, true] {
        let (mut w, began) = away();
        let (mark, me, shell) = (w.mark(), w.payer.pubkey(), w.shell());
        let accounts = vec![rw(w.vault), rw(w.entry(mark - 1)), rw(COUNTER), rw(shell), ro(VAULT_PROGRAM)];
        // While the vault lives, its queue has the account.
        assert!(w.send(CROSSING, accounts.clone(), vec![x::RECLAIM], &[]).is_err());
        w.clock(100 + WIND + 1);
        if direct {
            // Somebody sends the vault's own instruction first. The lamports are the shell's then, and no entry is left to ask for.
            let sol = metas(&v::reclaim_unconsumed_sol_v3_accounts(*w.vault.as_array(), *w.entry(mark - 1).as_array(), *shell.as_array()));
            w.send(VAULT_PROGRAM, sol, vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[]).unwrap();
        }
        w.send(CROSSING, accounts.clone(), vec![x::RECLAIM], &[]).unwrap();
        assert_eq!((w.phase(), w.get(&w.vault).data[409]), (x::HOME, 1));
        assert!(w.send(CROSSING, accounts, vec![x::RECLAIM], &[]).is_err(), "once");
        w.fetch().unwrap();
        let c = w.get(&COUNTER);
        assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(3), LAMPORTS));
        assert_eq!((w.get(&shell).lamports, word(&w.get(&w.vault).data, 400)), (0, 0));
        // The ticket's entry gives the payer what it cost, and the ticket goes back to the payer's account: the vault takes no entry any more.
        let spl = metas(&v::reclaim_unconsumed_spl_v3_accounts(
            *w.vault.as_array(), *w.entry(mark).as_array(), *me.as_array(), *w.reserve().as_array(), *w.mint().as_array(), *w.tickets().as_array(), TOKEN,
        ));
        w.send(VAULT_PROGRAM, spl, vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[]).unwrap();
        assert_eq!(paid(&w, began), w.rent(TOKEN_LEN), "direct {direct}");
        assert_eq!(w.get(&w.vault).lamports, w.rent(v::VAULT_V3_LEN));
        assert!(w.leave().is_err(), "a frozen vault takes no account");
    }
}

#[test]
fn out_of_a_frozen_vault_by_its_last_state() {
    for direct in [false, true] {
        let (mut w, began) = away();
        w.mark_was = w.mark();
        w.settle(&[]);
        w.clock(100 + WIND + 1);
        let (mark, me, shell) = (w.mark(), w.payer.pubkey(), w.shell());
        // What the last state has at the counter's address: its program counted to 5 there, and it has two lamports fewer.
        let receipt = |w: &World, data: &[u8], to: &Address| {
            let stmt = v::EscapeStatementV3 {
                instance_id: *w.vault.as_array(),
                frozen_state_root: w.state().state_root,
                escape_item_id: dg_bytes(&x::marked(mark, COUNTERS.as_array(), data)),
                mint: [0; 32],
                recipient: *to.as_array(),
                decimals: 0,
                amount: LAMPORTS - 2,
            };
            stmt.to_verified_receipt(&escape_key(), &[1; 32], &[2; 32], me.as_array()).to_vec()
        };
        let rcpt = Address::new_from_array([0x6A; 32]);
        w.put(rcpt, ESCAPER, 10_000_000, receipt(&w, &count(5), &COUNTER));
        let used = w.at(&[b"SSQESCAP", w.vault.as_ref(), &dg_bytes(&x::marked(mark, COUNTERS.as_array(), &count(5)))], &VAULT_PROGRAM);
        let accounts = vec![by(me), rw(w.vault), ro(rcpt), rw(used), rw(COUNTER), ro(SYSTEM), rw(shell), rw(w.entry(mark - 1)), ro(VAULT_PROGRAM), ro(SPL)];
        let told = |data: &[u8]| [&[x::ESCAPE][..], COUNTERS.as_ref(), &[0], data].concat();
        // No batch will take it in: it is in the state, and the way of an entry that was never taken is closed.
        let reclaim = vec![rw(w.vault), rw(w.entry(mark - 1)), rw(COUNTER), rw(shell), ro(VAULT_PROGRAM)];
        assert!(w.send(CROSSING, reclaim, vec![x::RECLAIM], &[]).is_err());
        // Other bytes than the receipt's digest is of.
        assert!(w.send(CROSSING, accounts.clone(), told(&count(6)), &[]).is_err());
        if direct {
            let sol = metas(&v::escape_frozen_sol_v3_accounts(*me.as_array(), *w.vault.as_array(), *rcpt.as_array(), *used.as_array(), *COUNTER.as_array(), *SYSTEM.as_array()));
            w.send(VAULT_PROGRAM, sol, vec![v::OP_ESCAPE_FROZEN], &[]).unwrap();
        }
        let units = w.send(CROSSING, accounts.clone(), told(&count(5)), &[]).unwrap();
        println!("ESCAPE, paid before {direct}: {units} units");
        assert_eq!(w.phase(), x::HOME);
        assert!(w.send(CROSSING, accounts, told(&count(5)), &[]).is_err(), "once");
        w.fetch().unwrap();
        let c = w.get(&COUNTER);
        assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(5), LAMPORTS - 2));
        assert_eq!(w.get(&shell).lamports, 0);
        w.close_ticket();
        // The vault's record that the receipt is used stays, as its reserve of tickets does.
        assert_eq!(paid(&w, began), w.rent(TOKEN_LEN) + w.rent(v::ESCAPE_NULLIFIER_V3_LEN), "direct {direct}");
    }
}

/// The receipt is the one that `escape_item.so` writes: whoever asks shows the account in the last state, its owner and its bytes, and the item is the digest that `crossing.so` asks for.
#[test]
fn the_program_of_the_vaults_way_out_brings_the_counter_home() {
    let (mut w, _) = away();
    let (mark, me, shell) = (w.mark(), w.payer.pubkey(), w.shell());
    let now = x::marked(mark, COUNTERS.as_array(), &count(5));
    let key = dg(COUNTER.as_ref());
    let rec = [key, now, [1, LAMPORTS - 2, 0, 0], ZERO, ZERO, ZERO];
    let a = chain_from(ZERO, &[lone(digit(&place(&key), 0), chain_from(ZERO, &rec)), [1; 4], [7, 2, 0, 0]]);
    let root = dg_bytes(&chain_from(ZERO, &[a, [2; 4], [LAMPORTS, 5, 9, 0]]));
    let opening: Vec<u8> = [&[[1; 4], [2; 4], [LAMPORTS, 7, 5, 9]][..], &rec].concat().as_flattened().iter().chain(&[1]).chain(EMPTY.as_flattened()).flat_map(|x| x.to_le_bytes()).collect();
    w.settle_to(root, &[]);
    w.clock(100 + WIND + 1);
    let run = w.at(&[item::ACCOUNT_SEED, me.as_ref(), &1u64.to_le_bytes()], &ESCAPER);
    let shows = [&mark.to_le_bytes()[..], COUNTERS.as_ref(), &[0], &count(5)].concat();
    let data = item::Account { by: item::GUEST, vault: w.vault.as_array(), root: &root, inbox: 2, pins: &pins(), to: COUNTER.as_array(), opening: &opening, unmade: None }.data(1, &shows);
    w.send(ESCAPER, vec![by(me), rw(run), ro(SYSTEM)], data, &[]).unwrap();
    let used = w.at(&[b"SSQESCAP", w.vault.as_ref(), &dg_bytes(&now)], &VAULT_PROGRAM);
    let accounts = vec![by(me), rw(w.vault), ro(run), rw(used), rw(COUNTER), ro(SYSTEM), rw(shell), rw(w.entry(mark - 1)), ro(VAULT_PROGRAM), ro(SPL)];
    w.send(CROSSING, accounts, [&[x::ESCAPE][..], COUNTERS.as_ref(), &[0], &count(5)].concat(), &[]).unwrap();
    w.fetch().unwrap();
    let c = w.get(&COUNTER);
    assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(5), LAMPORTS - 2));
}

/// The counter had gone on into a ledger inside the vault's, which counted to 9 and is as dead as the vault. It comes home from there: the vault's last state says where it went and whose it was, and the ledger what it is now.
#[test]
fn the_counter_comes_home_from_a_ledger_inside_the_vaults() {
    let (mut w, _) = away();
    let (mark, me, shell) = (w.mark(), w.payer.pubkey(), w.shell());
    let state = |records: &[[Dg; 6]], inbox: u64| -> ([u8; 32], Vec<Vec<u8>>) {
        let leaves: Vec<_> = records.iter().map(|r| (digit(&place(&r[0]), 0), chain_from(ZERO, r))).collect();
        let up = |r: &[Dg; 6]| among(&leaves, digit(&place(&r[0]), 0));
        let a = chain_from(ZERO, &[up(&records[0]).1, [1; 4], [7, inbox, 0, 0]]);
        let root = dg_bytes(&chain_from(ZERO, &[a, [2; 4], [LAMPORTS, 5, 9, 0]]));
        let le = |l: &[Dg]| l.as_flattened().iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        (root, records.iter().map(|r| [le(&[[1; 4], [2; 4], [LAMPORTS, 7, 5, 9]]), le(r), 1u64.to_le_bytes().to_vec(), le(up(r).0.as_slice())].concat()).collect())
    };
    let (key, at, steps) = (dg(COUNTER.as_ref()), [90, 6, 6, 6], ([51, 5, 5, 5], [52, 5, 5, 5]));
    let now = x::marked(mark, COUNTERS.as_array(), &count(9));
    let (inside, below) = state(&[[key, now, [1, LAMPORTS - 2, 0, 0], ZERO, ZERO, ZERO]], 6);
    let gone: [u8; 96] = [&dg_bytes(&at)[..], COUNTERS.as_ref(), &dg_bytes(&x::marked(mark, COUNTERS.as_array(), &count(3)))].concat().try_into().unwrap();
    let ledger = [at, child::vk(&steps.0, &steps.1), [5, 3, 0, 0], ZERO, dg(&inside), [1, LAMPORTS, 0, 0]];
    let (root, opened) = state(&[[key, x::marked(mark, &x::BELOW, &gone), [1, 0, 0, 0], ZERO, ZERO, ZERO], ledger], 2);
    w.settle_to(root, &[]);
    w.clock(100 + WIND + 1);

    let name = x::name_along(w.vault.as_array(), &[dg_bytes(&at)]);
    let id = item::below::home_id(&H, &name, &key, &now);
    let (run, vault) = (w.at(&[item::ACCOUNT_SEED, me.as_ref(), &1u64.to_le_bytes()], &ESCAPER), w.vault);
    let p = pins();
    let ask = item::Account { by: item::GUEST, vault: vault.as_array(), root: &root, inbox: 2, pins: &p, to: COUNTER.as_array(), opening: &opened[0], unmade: None };
    let way = [item::below::Went { gone: &gone, into: item::Down { opening: &opened[1], program: steps.0, tree: steps.1, inbox: 6 }, opening: &below[0] }];
    let all = ask.home(mark, &way, COUNTERS.as_array(), &count(9));
    let from = Address::new_from_array([0xBB; 32]);
    w.put(from, SYSTEM, 1 << 30, all.clone());
    let record = |seeds: &[&[u8]]| Address::find_program_address(seeds, &ESCAPER).0;
    let (share, counted) = (record(&[item::SHARE_SEED, vault.as_ref(), &root, &id]), record(&[item::COUNT_SEED, vault.as_ref(), &root, &name]));
    let units = w.send(ESCAPER, vec![by(me), rw(run), ro(SYSTEM), ro(from), rw(share), rw(counted)], ask.home_data(1, 1, Err((0, all.len() as u32))), &[]).unwrap();

    let used = w.at(&[b"SSQESCAP", vault.as_ref(), &id], &VAULT_PROGRAM);
    let accounts = vec![by(me), rw(vault), ro(run), rw(used), rw(COUNTER), ro(SYSTEM), rw(shell), rw(w.entry(mark - 1)), ro(VAULT_PROGRAM), ro(SPL)];
    let told = |op: u8, name: &[u8], n: u64| [&[op][..], name, COUNTERS.as_ref(), &[0], &count(n)].concat();
    // The receipt says which ledger it is there in, and what it is; as one of the vault's own ledger it brings nothing home.
    assert_eq!(w.send(CROSSING, accounts.clone(), told(x::ESCAPE, &[], 9), &[]), Err(Some(360)));
    assert_eq!(w.send(CROSSING, accounts.clone(), told(x::ESCAPE_BELOW, vault.as_ref(), 9), &[]), Err(Some(360)));
    assert_eq!(w.send(CROSSING, accounts.clone(), told(x::ESCAPE_BELOW, &name, 10), &[]), Err(Some(360)));
    println!("home from below: {units} units, and {}", w.send(CROSSING, accounts.clone(), told(x::ESCAPE_BELOW, &name, 9), &[]).unwrap());
    assert!(w.send(CROSSING, accounts, told(x::ESCAPE_BELOW, &name, 9), &[]).is_err(), "once");
    w.fetch().unwrap();
    let c = w.get(&COUNTER);
    assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(9), LAMPORTS - 2));
}

#[test]
fn a_receipt_that_pays_another_brings_nothing_home() {
    let (mut w, _) = away();
    w.settle(&[]);
    w.clock(100 + WIND + 1);
    let (mark, me, shell) = (w.mark(), w.payer.pubkey(), w.shell());
    let item = dg_bytes(&x::marked(mark, COUNTERS.as_array(), &count(5)));
    let stmt = v::EscapeStatementV3 { instance_id: *w.vault.as_array(), frozen_state_root: w.state().state_root, escape_item_id: item, mint: [0; 32], recipient: *me.as_array(), decimals: 0, amount: 1 };
    let rcpt = Address::new_from_array([0x6A; 32]);
    w.put(rcpt, ESCAPER, 10_000_000, stmt.to_verified_receipt(&escape_key(), &[1; 32], &[2; 32], me.as_array()).to_vec());
    let used = w.at(&[b"SSQESCAP", w.vault.as_ref(), &item], &VAULT_PROGRAM);
    let accounts = vec![by(me), rw(w.vault), ro(rcpt), rw(used), rw(COUNTER), ro(SYSTEM), rw(shell), rw(w.entry(mark - 1)), ro(VAULT_PROGRAM), ro(SPL)];
    assert!(w.send(CROSSING, accounts, [&[x::ESCAPE][..], COUNTERS.as_ref(), &[0], &count(5)].concat(), &[]).is_err());
    assert_eq!(w.phase(), x::AWAY);
}

#[test]
fn an_account_that_was_sealed_and_never_sent_goes_back() {
    let mut w = World::new();
    let began = w.get(&w.payer.pubkey()).lamports;
    w.signed = 0;
    w.leave().unwrap();
    w.fetch().unwrap();
    let c = w.get(&COUNTER);
    assert_eq!((c.owner, c.data, c.lamports), (COUNTERS, count(3), LAMPORTS));
    assert_eq!((w.get(&w.shell()).lamports, paid(&w, began)), (0, 0));
    // And leaves again.
    w.leave().unwrap();
    w.depart().unwrap();
    assert_eq!(w.phase(), x::AWAY);
}

#[test]
fn only_who_opened_the_vault_says_whose_accounts_cross() {
    let mut w = World::new();
    let other = Keypair::new_from_array([7; 32]);
    w.put(other.pubkey(), SYSTEM, 1_000_000_000, vec![]);
    // The trampoline is a program that is there for good, too: who opened the vault may let its accounts cross, and nobody else.
    let code = Address::find_program_address(&[TRAMPOLINE.as_ref()], &LOADER).0;
    let record = w.at(&[x::MOVER_SEED, w.vault.as_ref(), TRAMPOLINE.as_ref()], &CROSSING);
    let accounts = |by_whom: Address| vec![by(by_whom), ro(w.vault), rw(record), ro(TRAMPOLINE), ro(code), ro(SYSTEM)];
    let theirs = accounts(other.pubkey());
    let ours = accounts(w.payer.pubkey());
    assert_eq!(w.send(CROSSING, theirs, vec![x::MOVER], &[&other]), Err(Some(774)));
    w.send(CROSSING, ours, vec![x::MOVER], &[]).unwrap();
    assert_eq!(w.get(&record).data, x::MOVER_SEED);
    // A mint is made once for a vault.
    let me = w.payer.pubkey();
    assert!(w.send(CROSSING, vec![by(me), ro(w.vault), rw(w.mint()), ro(SYSTEM), ro(SPL)], vec![x::OPEN], &[]).is_err());
    assert_eq!(w.get(&w.mint()).data.len(), MINT_LEN);
}
