// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary balances out of a frozen seven-instruction vault, by the programs that Lean writes: `escape_item.so` opens the settled state to an account, takes what its holder shows, and writes the receipt that `vault_node.so`
//! pays (Lean `SolanaLift.Shown.EscapeItem`, `PanZk.Zkvm.FrozenVaultItems`).
//!
//! What a last proof's program says that it checked is written here as that program leaves it; everything else is what a holder sends.

#[path = "escape_accounts/rights.rs"]
mod rights;
#[path = "escape_accounts/public_shares.rs"]
mod public_shares;
#[path = "escape_accounts/program.rs"]
mod program;
#[path = "escape_accounts/browser_port.rs"]
mod browser_port;
#[path = "escape_accounts/port.rs"]
mod port;
#[path = "escape_accounts/bridged.rs"]
mod bridged;

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault as v;
use dsig_solana_wire::claim_run::{BRIDGE, book_vk, bytes, child, dg};
use dsig_solana_wire::crossing::{BELOW, marked, name_along};
use dsig_solana_wire::escape_item::{self as item, ACCOUNT_SEED, Account as Leaves, GUEST, PINS, account_id, exit_tx, pinned_name};
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle};
use dsig_solana_wire::ledger_run::{Dg, EMPTY_DATA, KEY_PATH, LAST_KEY, SHOWN, SIG_SUM, ZERO, chain_from, compress, digit_sum, salted, start_of, wide};
use dsig_solana_wire::places::{among, digit, place};
use dsig_solana_wire::semvm::last_proof;
use dsig_solana_wire::vault_floor::Circuit;
use dsig_solana_wire::wind_out::{ONE_TIME, OWNER, PROVED, RUNS, SELF, SIGNER, TREASURY, Unmade, consent, leg_named};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[path = "escape_accounts/ledgers_below.rs"]
mod ledgers_below;

const VAULT_PROGRAM: Address = Address::new_from_array([0x51; 32]);
const PROGRAM: Address = Address::new_from_array([0x5E; 32]);
const PROVER: Address = Address::new_from_array([0x1A; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const ED25519: Address = Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
const SYSVAR: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const TO: Address = Address::new_from_array([0xB0; 32]);
const EVE: Address = Address::new_from_array([0xE0; 32]);
const HELD: u64 = 5_000_000;
const RESERVE: u64 = 40_000_000;
const WIND: u64 = 1_000;
/// Entries that the settled state took in, and its slot.
const INBOX: u64 = 3;
const SLOT: u64 = 5;
const KEY: Dg = [0x0102_0304_0506_0708, 2, 3, 4];
const NOTES: Dg = [5, 6, 7, 8];

/// The number of the check that refused, or none for a refusal of the runtime's.
type Sent = Result<u64, Option<u32>>;

fn signer(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn rw(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn ro(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn holder() -> Keypair { Keypair::new_from_array([21; 32]) }
fn short(d: [u8; 50]) -> Dg { dg(&d[..32]) }
fn cell(v: u64) -> Dg { short(digest50_framed(b"solana-squared.cell/v1", &[&v.to_le_bytes()])) }
fn le(l: &[u64]) -> Vec<u8> { l.iter().flat_map(|w| w.to_le_bytes()).collect() }

fn pins() -> [u8; PINS] {
    let mut p = [31; PINS];
    p[128..136].copy_from_slice(&1u64.to_le_bytes());
    p
}

/// A state with these records and no others, and what opens each.
fn state_of(records: &[[Dg; 6]]) -> ([u8; 32], Vec<Vec<u8>>) {
    registered_state(records, [2; 4])
}

fn registered_state(records: &[[Dg; 6]], registry: Dg) -> ([u8; 32], Vec<Vec<u8>>) {
    registered_state_at(records, registry, INBOX)
}

fn registered_state_at(records: &[[Dg; 6]], registry: Dg, inbox: u64) -> ([u8; 32], Vec<Vec<u8>>) {
    let leaves: Vec<_> = records.iter().map(|r| (digit(&place(&r[0]), 0), chain_from(ZERO, r))).collect();
    let up = |r: &[Dg; 6]| among(&leaves, digit(&place(&r[0]), 0));
    let a = chain_from(ZERO, &[up(&records[0]).1, [1; 4], [7, inbox, 0, 0]]);
    let root = *bytes(&chain_from(ZERO, &[a, registry, [RESERVE, SLOT, 9, 0]]));
    let opening = |r: &[Dg; 6]| [le(&[1; 4]), le(&registry), le(&[RESERVE, 7, SLOT, 9]), le(r.as_flattened()), le(&[1]), le(up(r).0.as_flattened())].concat();
    (root, records.iter().map(opening).collect())
}

struct Net {
    svm: LiteSVM,
    payer: Keypair,
    vault: Address,
    root: [u8; 32],
    opened: Vec<Vec<u8>>,
    salt: u64,
}

impl Net {
    /// A vault past its last slot, whose settled state has `records`.
    fn frozen(records: &[[Dg; 6]]) -> Self {
        Self::at_state(state_of(records))
    }

    fn at_state(state: ([u8; 32], Vec<Vec<u8>>)) -> Self {
        Self::at_state_with_circuit(state, pinned_name(&H, &pins()))
    }

    fn at_state_with_circuit((root, opened): ([u8; 32], Vec<Vec<u8>>), circuit: [u8; 32]) -> Self {
        let mut svm = LiteSVM::new().with_feature_set(LiteSVM::mainnet_feature_set()).with_builtins().with_precompiles().with_sigverify(true);
        for (id, so) in [(VAULT_PROGRAM, "vault_node.so"), (PROGRAM, "escape_item.so")] {
            let path = format!("{}/artifacts/{so}", env!("CARGO_MANIFEST_DIR"));
            svm.add_program(id, &std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all writes it)"))).unwrap();
        }
        let payer = Keypair::new_from_array([41; 32]);
        svm.airdrop(&payer.pubkey(), 1 << 39).unwrap();
        let me = payer.pubkey();
        let vault = Address::find_program_address(&[v::VAULT_SEED, me.as_ref(), &[0x77; 32]], &VAULT_PROGRAM).0;
        let mut n = Net { svm, payer, vault, root, opened, salt: 0 };
        n.svm.warp_to_slot(100);
        let ix = v::encode_init_vault_v3(
            &[0x77; 32], &[0xD0; 32], &[0xD1; 32], &v::settle_vk_hash_v3(&H, &[0xD0; 32], &[1; 32], vault.as_array()),
            &v::escape_vk_hash_v3(&H, PROGRAM.as_array(), &circuit, vault.as_array()), &[0x55; 32], &[0xEE; 32], &root, 50, 100, WIND, 0, 0,
        );
        n.send(vec![], VAULT_PROGRAM, metas(&v::init_vault_v3_accounts(*me.as_array(), *vault.as_array(), [0; 32])), ix.to_vec(), &[]).unwrap();
        let entry = Address::find_program_address(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()], &VAULT_PROGRAM).0;
        let accounts = metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *entry.as_array(), [0; 32]));
        n.send(vec![], VAULT_PROGRAM, accounts, v::encode_enqueue_v3(&[0; 32], RESERVE, me.as_array(), &[7; 32], 0, 0, &[]).to_vec(), &[]).unwrap();
        n.svm.warp_to_slot(100 + WIND + 1);
        n
    }

    fn data(&self, k: &Address) -> Vec<u8> { self.svm.get_account(k).map_or(vec![], |a| a.data) }
    fn lamports(&self, k: &Address) -> u64 { self.svm.get_balance(k).unwrap_or(0) }

    /// What a transaction has no room for is laid over by no signature check: the runtime of a cluster takes 4,096 bytes, and this one what it is given.
    fn send(&mut self, first: Vec<Instruction>, program_id: Address, accounts: Vec<AccountMeta>, data: Vec<u8>, extra: &[&Keypair]) -> Sent {
        self.svm.expire_blockhash();
        let limit = Instruction { program_id: Address::from_str_const("ComputeBudget111111111111111111111111111111"), accounts: vec![], data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat() };
        let all: Vec<_> = first.into_iter().chain([limit, Instruction { program_id, accounts, data }]).collect();
        let who: Vec<&Keypair> = [&self.payer].into_iter().chain(extra.iter().copied()).collect();
        let tx = Transaction::new_signed_with_payer(&all, Some(&self.payer.pubkey()), &who, self.svm.latest_blockhash());
        assert!(tx.message_data().len() <= 4_096, "{} bytes", tx.message_data().len());
        self.svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| {
            let said = format!("{:?}", e.err);
            assert!(!e.meta.logs.join("\n").contains("ccess violation"), "a fault that is no check's: {:?}", e.meta.logs);
            said.split("Custom(").nth(1).and_then(|t| t.split(')').next()?.parse::<u32>().ok()).map(|n| n - 1)
        })
    }

    /// The account of record `i`, asked for by `by`.
    fn asks<'a>(&'a self, i: usize, by: u8, pins: &'a [u8; PINS], to: &'a Address, unmade: Option<&'a Unmade>) -> Leaves<'a> {
        Leaves { by, vault: self.vault.as_array(), root: &self.root, inbox: INBOX, pins, to: to.as_array(), opening: &self.opened[i], unmade }
    }

    /// The run or the receipt that `data`, of `ACCOUNT` with the salt `self.salt`, makes.
    fn open(&mut self, first: Vec<Instruction>, data: impl Fn(&Self, u64) -> Vec<u8>, fourth: Option<AccountMeta>, extra: &[&Keypair]) -> Result<Address, Option<u32>> {
        self.salt += 1;
        let me = self.payer.pubkey();
        let at = Address::find_program_address(&[ACCOUNT_SEED, me.as_ref(), &self.salt.to_le_bytes()], &PROGRAM).0;
        let accounts = [signer(me), rw(at), ro(SYSTEM)].into_iter().chain(fourth).collect();
        let data = data(self, self.salt);
        let units = self.send(first, PROGRAM, accounts, data, extra)?;
        println!("ACCOUNT: {units} units");
        Ok(at)
    }

    fn escape(&mut self, receipt: Address, id: &[u8; 32], to: &Address) -> Sent {
        let used = Address::find_program_address(&[b"SSQESCAP", self.vault.as_ref(), id], &VAULT_PROGRAM).0;
        let accounts = metas(&v::escape_frozen_sol_v3_accounts(*self.payer.pubkey().as_array(), *self.vault.as_array(), *receipt.as_array(), *used.as_array(), *to.as_array(), [0; 32]));
        self.send(vec![], VAULT_PROGRAM, accounts, v::encode_escape_frozen_v3().to_vec(), &[])
    }

    /// The receipt at `at` is of `amount` lamports of the item `id` for `to`; nobody else has them by it; and `to` has them once.
    fn pays(&mut self, at: Address, id: &[u8; 32], to: &Address, amount: u64) {
        let me = *self.payer.pubkey().as_array();
        let said = item::statement(self.vault.as_array(), &self.root, *id, to.as_array(), amount).to_verified_receipt(&pinned_name(&H, &pins()), &[0; 32], &[0; 32], &me);
        let there = self.data(&at);
        assert_eq!((&there[..said.len()], there[said.len()..].iter().any(|b| *b != 0)), (&said[..], false));
        let (had, held) = (self.lamports(to), self.lamports(&self.vault));
        assert_eq!(self.escape(at, id, &EVE), Err(Some(722)), "it pays whom the receipt says");
        println!("the vault: {} units", self.escape(at, id, to).unwrap());
        assert_eq!((self.lamports(to), self.lamports(&self.vault)), (had + amount, held - amount));
        assert_eq!(self.escape(at, id, to), Err(Some(22)), "once");
    }

    fn close(&mut self, at: Address) {
        let me = self.payer.pubkey();
        self.send(vec![], PROGRAM, vec![signer(me), rw(at), rw(me)], vec![item::CLOSE], &[]).unwrap();
        assert_eq!(self.lamports(&at), 0);
    }

    fn step(&mut self, first: Vec<Instruction>, run: Address, more: &[AccountMeta], last: bool, shows: &[u8]) -> Sent {
        let accounts = [&[signer(self.payer.pubkey()), rw(run)][..], more].concat();
        self.send(first, PROGRAM, accounts, [&[item::STEP, last as u8][..], shows].concat(), &[])
    }
}

fn metas<const N: usize>(a: &[v::V3AccountMeta; N]) -> Vec<AccountMeta> {
    a.iter().map(|m| AccountMeta { pubkey: Address::new_from_array(m.pubkey), is_signer: m.is_signer, is_writable: m.is_writable }).collect()
}

/// The instruction by which `by` signs `m`.
fn signed(by: &Keypair, m: &Dg) -> Instruction {
    let m = wide(m);
    let head: Vec<u8> = [16u16, 0xffff, 80, 0xffff, 112, m.len() as u16, 0xffff].iter().flat_map(|x| x.to_le_bytes()).collect();
    Instruction { program_id: ED25519, accounts: vec![], data: [&[1, 0][..], &head, by.sign_message(&m).as_ref(), by.pubkey().as_ref(), &m].concat() }
}

fn bare(key: Dg, n: u64) -> [Dg; 6] { [key, EMPTY_DATA, [1, n, 0, 0], ZERO, ZERO, ZERO] }
fn keyed(vk: Dg, tag: u64, cm: Dg) -> [Dg; 6] { [KEY, vk, [tag, 9, 0, 0], if tag == 6 { [6; 4] } else { ZERO }, cm, [2, HELD, 0, 0]] }
fn vk(label: &str, parts: &[&[u8]]) -> Dg { short(digest50_framed(label.as_bytes(), &[parts, &[holder().pubkey().as_ref()]].concat())) }
/// The record of an account of private notes, under the digest of a key like a shielded one's.
fn notes() -> [Dg; 6] { [NOTES, short(digest50_framed(b"solana-squared.vk.shielded/v5", &[&[7; 50]])), [5, 3, 0, 0], ZERO, [13; 4], [1, 9_000_000, 0, 0]] }

/// Lamports of a Solana key leave for where it says, and by its own signature alone.
#[test]
fn only_the_signing_token_owner_receives_the_lamports() {
    let owner = holder();
    let to = owner.pubkey();
    let mut raw = [0u8; 165];
    raw[..32].fill(7);
    raw[32..64].copy_from_slice(to.as_ref());
    raw[64..72].copy_from_slice(&11u64.to_le_bytes());
    raw[108] = 1;
    let mut normalized = raw;
    normalized[64..72].fill(0);
    let x = short(digest50_framed(b"solana-squared.account/v1", &[&dsig_solana_wire::claim_run::TOKEN, &[0], &normalized]));
    let mut n = Net::frozen(&[[KEY, x, [2, HELD, 1, 11], ZERO, ZERO, ZERO]]);
    let p = pins();
    let of = |recipient: Address, data: [u8; 165]| move |n: &Net, salt: u64| {
        let mut b = n.asks(0, SELF, &p, &recipient, None).data(salt, &item::token_opening(&data));
        b[0] = item::TOKEN_LAMPORTS;
        b
    };
    let signed = || Some(AccountMeta::new_readonly(to, true));
    assert_eq!(n.open(vec![], of(to, raw), Some(ro(to)), &[]), Err(Some(1352)));
    assert_eq!(n.open(vec![], of(EVE, raw), signed(), &[&owner]), Err(Some(1352)));
    let mut other = raw;
    other[0] ^= 1;
    assert_eq!(n.open(vec![], of(to, other), signed(), &[&owner]), Err(Some(1353)));
    other = raw;
    other[109] = 1;
    assert_eq!(n.open(vec![], of(to, other), signed(), &[&owner]), Err(Some(1351)));
    let receipt = n.open(vec![], of(to, raw), signed(), &[&owner]).unwrap();
    n.pays(receipt, &account_id(&H, &KEY), &to, HELD);
}

#[test]
fn a_solana_key_has_its_lamports_out() {
    let (ann, bob) = (Keypair::new_from_array([1; 32]), Keypair::new_from_array([2; 32]));
    let key = |k: &Keypair| dg(k.pubkey().as_ref());
    // A program's account that was made in the ledger, at an address whose key ann has; a token account of hers.
    let (cat, dan) = (Keypair::new_from_array([3; 32]), Keypair::new_from_array([4; 32]));
    let born = short(digest50_framed(b"solana-squared.account/v1", &[&[0xC0; 32], b"what others put there"]));
    let mut n = Net::frozen(&[bare(key(&ann), HELD), bare(key(&bob), 2 * HELD), [key(&cat), born, [1, HELD, 0, 0], ZERO, ZERO, ZERO], [key(&dan), born, [2, HELD, 7, 1], ZERO, ZERO, ZERO], notes()]);
    let p = pins();
    let of = |i: usize, to: Address| move |n: &Net, salt: u64| n.asks(i, SELF, &p, &to, None).data(salt, &[]);

    // Not without her, not by another's signature, and not by an address that only is there.
    assert_eq!(n.open(vec![], of(0, EVE), Some(ro(ann.pubkey())), &[]), Err(Some(1276)));
    assert_eq!(n.open(vec![], of(0, EVE), Some(AccountMeta::new_readonly(bob.pubkey(), true)), &[&bob]), Err(Some(1276)));
    assert_eq!(n.open(vec![], of(0, EVE), None, &[]), Err(Some(1270)));
    // The key of the address of a program's account is not its owner.
    assert_eq!(n.open(vec![], of(2, EVE), Some(AccountMeta::new_readonly(cat.pubkey(), true)), &[&cat]), Err(Some(1274)));
    assert_eq!(n.open(vec![], of(3, EVE), Some(AccountMeta::new_readonly(dan.pubkey(), true)), &[&dan]), Err(Some(1274)));
    // More than the state has is not to be had: the opening is of one record.
    let more = |n: &Net, salt: u64| {
        let mut d = of(0, TO)(n, salt);
        let at = 251 + 96 + 72;
        d[at..at + 8].copy_from_slice(&(HELD + 1).to_le_bytes());
        d
    };
    let signs = Some(AccountMeta::new_readonly(ann.pubkey(), true));
    assert_eq!(n.open(vec![], more, signs.clone(), &[&ann]), Err(Some(341)));

    let at = n.open(vec![], of(0, TO), signs.clone(), &[&ann]).unwrap();
    n.pays(at, &account_id(&H, &key(&ann)), &TO, HELD);
    n.close(at);
    // Again, for whomever: the account is one item.
    let again = n.open(vec![], of(0, EVE), signs, &[&ann]).unwrap();
    assert_eq!(n.escape(again, &account_id(&H, &key(&ann)), &EVE), Err(Some(22)));
    // And bob's is there as it was.
    let his = n.open(vec![], of(1, TO), Some(AccountMeta::new_readonly(bob.pubkey(), true)), &[&bob]).unwrap();
    n.pays(his, &account_id(&H, &key(&bob)), &TO, 2 * HELD);
}

/// Another vault, another state and another name are each refused by the vault.
#[test]
fn a_receipt_is_of_one_vault_one_state_and_one_name() {
    let ann = Keypair::new_from_array([1; 32]);
    let key = dg(ann.pubkey().as_ref());
    let id = account_id(&H, &key);
    let mut n = Net::frozen(&[bare(key, HELD)]);
    let signs = || Some(AccountMeta::new_readonly(ann.pubkey(), true));
    let p = pins();
    let elsewhere = n.open(vec![], |n, s| Leaves { vault: &[0x99; 32], ..n.asks(0, SELF, &p, &TO, None) }.data(s, &[]), signs(), &[&ann]).unwrap();
    assert_eq!(n.escape(elsewhere, &id, &TO), Err(Some(711)));
    // A state in which she has more, which nobody settled.
    let (root, opened) = state_of(&[bare(key, 3 * HELD)]);
    let richer = n.open(vec![], |n, s| Leaves { root: &root, opening: &opened[0], ..n.asks(0, SELF, &p, &TO, None) }.data(s, &[]), signs(), &[&ann]).unwrap();
    assert_eq!(n.escape(richer, &id, &TO), Err(Some(713)));
    assert_eq!(n.open(vec![], |n, s| Leaves { root: &root, ..n.asks(0, SELF, &p, &TO, None) }.data(s, &[]), signs(), &[&ann]), Err(Some(341)));
    let mut q = p;
    q[0] ^= 1;
    let other = n.open(vec![], |n, s| n.asks(0, SELF, &q, &TO, None).data(s, &[]), signs(), &[&ann]).unwrap();
    assert_eq!(n.escape(other, &id, &TO), Err(Some(711)));
}

fn program() -> Vec<u8> {
    // Asserts 5 <= r0, and returns r0 - 5.
    [&[4, 1][..], &5u64.to_le_bytes(), &[0, 0, 4, 0, 0, 1], &5u64.to_le_bytes()].concat()
}
const CIRCUIT: [u8; 50] = [0x32; 50];
const FLOOR: [u8; 50] = [0x33; 50];
const COUNT: u64 = 1_000;

/// What an account that signs with an Ed25519 key is under, its tag and commitment, and what is shown beside the signature.
fn kind(by: u8) -> (Dg, u64, Dg, Vec<u8>) {
    let p = digest50_framed(b"panzk.vk-refine.program", &[&program()]);
    match by {
        SIGNER => (vk("solana-squared.vk.signer/v1", &[]), 5, [8; 4], vec![]),
        OWNER => (vk("solana-squared.vk.program/v1", &[&[0x31; 50], &CIRCUIT]), 5, [8; 4], [[0x31; 50], CIRCUIT].concat()),
        _ => (vk("solana-squared.vk.program/v1", &[&p, &CIRCUIT]), 6, cell(9), [&CIRCUIT[..], &9u64.to_le_bytes(), &program()].concat()),
    }
}

/// An account of a key leaves whole by the signature that the ledger would have asked for, and what waits at the address of one that nobody made leaves as it would.
#[test]
fn an_account_of_a_key_leaves_and_so_does_what_waits_for_one() {
    let p = pins();
    for by in [SIGNER, OWNER, RUNS] {
        let (vk, tag, cm, shown) = kind(by);
        let shows = [&[0][..], &shown].concat();
        let of = Unmade { vk, floor: (tag == 6).then_some([6; 4]), commitment: cm, number: 11 };
        let mut n = Net::frozen(&[keyed(vk, tag, cm), bare(of.address(), 3 * HELD), notes()]);
        for (i, key, held, of) in [(0, KEY, HELD, None), (1, of.address(), 3 * HELD, Some(&of))] {
            let vault = *n.vault.as_array();
            let says = |by: &Keypair, key: &Dg, to: &Address| vec![signed(by, &consent(&vault, key, to.as_array()))];
            let ask = |to: Address| { let (shows, p) = (&shows, &p); move |n: &Net, salt: u64| n.asks(i, by, p, &to, of).data(salt, shows) };
            // Somebody else's signature, and the holder's for another recipient or another account.
            for bad in [says(&Keypair::new_from_array([9; 32]), &key, &EVE), says(&holder(), &key, &TO), says(&holder(), &NOTES, &EVE)] {
                assert_eq!(n.open(bad, ask(EVE), Some(ro(SYSVAR)), &[]), Err(Some(707)));
            }
            let at = n.open(says(&holder(), &key, &TO), ask(TO), Some(ro(SYSVAR)), &[]).unwrap();
            n.pays(at, &account_id(&H, &key), &TO, held);
        }
        // What waits is not the address's own to send, and is of no other key, commitment or number.
        for other in [Unmade { number: 12, ..of }, Unmade { commitment: [5; 4], ..of }, Unmade { vk: [5; 4], ..of }] {
            let m = vec![signed(&holder(), &consent(n.vault.as_array(), &of.address(), EVE.as_array()))];
            assert_eq!(n.open(m, |n, s| n.asks(1, by, &p, &EVE, Some(&other)).data(s, &shows), Some(ro(SYSVAR)), &[]), Err(Some(1278)));
        }
        // The account of private notes is none of these, whoever signs: its key has another label.
        let m = vec![signed(&holder(), &consent(n.vault.as_array(), &NOTES, EVE.as_array()))];
        let refused = n.open(m, |n, s| n.asks(2, by, &p, &EVE, None).data(s, &shows), Some(ro(SYSVAR)), &[]);
        assert!(matches!(refused, Err(Some(707 | 751))), "{refused:?}");
    }
    // The owner of a program with a floor has not the whole of it without the program.
    let (vk, _, _, _) = kind(OWNER);
    let mut n = Net::frozen(&[keyed(vk, 6, [8; 4])]);
    let m = vec![signed(&holder(), &consent(n.vault.as_array(), &KEY, TO.as_array()))];
    assert_eq!(n.open(m, |n, s| n.asks(0, OWNER, &p, &TO, None).data(s, &[&[0][..], &kind(OWNER).3].concat()), Some(ro(SYSVAR)), &[]), Err(Some(751)));
}

/// A one-time key's signature of `m`, the last of a tree with other keys beside it: the tree's root, the salt, the values shown, and the path.
fn one_time(m: &Dg, generation: u64) -> (Dg, u64, Vec<Dg>, Vec<Dg>) {
    let walk = |x: Dg, n: u64| (0..n).fold(x, |x, _| compress(&x, &ZERO));
    let salt = (0..).find(|s| digit_sum(&salted(m, *s)) == SIG_SUM).unwrap();
    let digits = salted(m, salt);
    let secret = |i: usize| [77, i as u64, 3, 4];
    let shown = (0..128).map(|i| walk(secret(i), digits[i / 32] >> (2 * (i % 32)) & 3)).collect();
    let leaf = (0..128).fold(start_of(generation << 10 | LAST_KEY), |k, i| compress(&k, &walk(secret(i), 3)));
    let path: Vec<Dg> = (0..10).map(|l| [l + 1, 8, 8, 8]).collect();
    (path.iter().fold(leaf, |v, s| compress(s, &v)), salt, shown, path)
}

/// The last one-time key of an account signs, in a run that reads the signature first.
#[test]
fn an_account_of_one_time_keys_leaves() {
    // The message names the vault, whose address a first world has.
    let vault = *Net::frozen(&[notes()]).vault.as_array();
    let m = consent(&vault, &KEY, TO.as_array());
    let (vk, salt, shown, path) = one_time(&m, 2);
    let mut n = Net::frozen(&[keyed(vk, 5, [8; 4]), notes()]);
    let me = n.payer.pubkey();
    let read = |n: &mut Net, s: u64, to: &Address| -> Result<Address, Option<u32>> {
        let run = Address::find_program_address(&[b"SSQRUN01", &vault, me.as_ref(), &s.to_le_bytes()], &PROGRAM).0;
        n.send(vec![], PROGRAM, vec![signer(me), rw(run), ro(SYSTEM)], item::consent_data(s, &vault, &KEY, &vk, to.as_array(), salt, 2), &[])?;
        for some in shown.chunks(64) {
            n.send(vec![], PROGRAM, vec![signer(me), rw(run)], [&[item::CONSENT_ITEMS, SHOWN, some.len() as u8][..], &le(some.as_flattened())].concat(), &[])?;
        }
        n.send(vec![], PROGRAM, vec![signer(me), rw(run)], [&[item::CONSENT_ITEMS, KEY_PATH][..], &le(path.as_flattened())].concat(), &[])?;
        Ok(run)
    };
    assert!(read(&mut n, 1, &EVE).is_err(), "it signed for somebody else");
    let run = read(&mut n, 2, &TO).unwrap();
    let p = pins();
    assert_eq!(n.open(vec![], |n, s| n.asks(0, ONE_TIME, &p, &EVE, None).data(s, &[]), Some(ro(run)), &[]), Err(Some(888)));
    // A run that has begun and read nothing says nothing, and the notes are not under this key.
    let begun = Address::find_program_address(&[b"SSQRUN01", &vault, me.as_ref(), &3u64.to_le_bytes()], &PROGRAM).0;
    n.send(vec![], PROGRAM, vec![signer(me), rw(begun), ro(SYSTEM)], item::consent_data(3, &vault, &KEY, &vk, TO.as_array(), salt, 2), &[]).unwrap();
    assert_eq!(n.open(vec![], |n, s| n.asks(0, ONE_TIME, &p, &TO, None).data(s, &[]), Some(ro(begun)), &[]), Err(Some(886)));
    assert_eq!(n.open(vec![], |n, s| n.asks(1, ONE_TIME, &p, &TO, None).data(s, &[]), Some(ro(run)), &[]), Err(Some(888)));
    let at = n.open(vec![], |n, s| n.asks(0, ONE_TIME, &p, &TO, None).data(s, &[]), Some(ro(run)), &[]).unwrap();
    n.pays(at, &account_id(&H, &KEY), &TO, HELD);
    n.send(vec![], PROGRAM, vec![signer(me), rw(run)], vec![item::CONSENT_CLOSE], &[]).unwrap();
    assert_eq!(n.lamports(&run), 0);
}

/// A treasury is paid what a chain of its updates releases, in one receipt, and only when its owner says which is the last.
#[test]
fn a_treasury_leaves_by_its_updates() {
    let wire = |k: u8, n: u64| [&[k][..], &n.to_le_bytes()].concat();
    // One row: 3 a = w, and in + w = out, with a no more than a wire's own.
    let code = [&1u64.to_le_bytes()[..], &[1], &wire(2, 0), &wire(3, 3), &wire(2, 1), &[0], &wire(0, 0), &wire(2, 1), &wire(1, 0)].concat();
    let c = Circuit::read(&code).unwrap().digest();
    let mut n = Net::frozen(&[keyed(vk("solana-squared.vk.vault/v1", &[&FLOOR, &c]), 6, cell(COUNT))]);
    let (p, vault) = (pins(), *n.vault.as_array());
    let shows = |from: u64, a: u64| [&[0][..], &FLOOR, &COUNT.to_le_bytes(), &(3 * a).to_le_bytes(), &(code.len() as u16).to_le_bytes(), &code, &[2], &le(&[a, 3 * a, from + 3 * a])].concat();
    let says = |from: u64, a: u64, last: bool| vec![signed(&holder(), &item::release(&vault, &KEY, TO.as_array(), from, from + 3 * a, last))];
    let begin = |n: &mut Net| n.open(vec![], |n, s| n.asks(0, TREASURY, &p, &TO, None).data(s, &[]), None, &[]).unwrap();
    let more = [ro(SYSVAR)];
    let run = begin(&mut n);
    // Nothing is a receipt yet, and there is none of nothing.
    let id = account_id(&H, &KEY);
    assert_eq!(n.escape(run, &id, &TO), Err(Some(708)));
    println!("a step: {} units", n.step(says(COUNT, 100, false), run, &more, false, &shows(COUNT, 100)).unwrap());
    assert_eq!(n.escape(run, &id, &TO), Err(Some(708)));
    // The same again: the count went on. And whoever copies the first step cannot call it the last.
    assert_eq!(n.step(says(COUNT, 100, false), run, &more, false, &shows(COUNT, 100)), Err(Some(732)));
    let copied = begin(&mut n);
    assert_eq!(n.step(says(COUNT, 100, false), copied, &more, true, &shows(COUNT, 100)), Err(Some(707)));
    // More than there is.
    assert_eq!(n.step(says(COUNT + 300, HELD / 3, true), run, &more, true, &shows(COUNT + 300, HELD / 3)), Err(Some(746)));
    n.step(says(COUNT + 300, 400_000, true), run, &more, true, &shows(COUNT + 300, 400_000)).unwrap();
    n.pays(run, &id, &TO, 1_200_300);
    // Another run, and the count of the first is not known there: the id is used, so the rest stays.
    let other = begin(&mut n);
    n.step(says(COUNT, 5, true), other, &more, true, &shows(COUNT, 5)).unwrap();
    assert_eq!(n.escape(other, &id, &TO), Err(Some(22)));
    // A receipt takes no more steps.
    assert_eq!(n.step(says(COUNT, 5, true), other, &more, true, &shows(COUNT, 5)), Err(Some(1292)));
}

const CHECKED: Address = Address::new_from_array([0xBC; 32]);
const BOOK: [u8; 32] = [0x44; 32];

/// An account under a book's key leaves by last proofs of that key, one leg after another.
#[test]
fn an_account_under_a_books_key_leaves_by_its_proofs() {
    // The words of a statement that no proof may choose, and the program and circuit, are the key.
    let words = |st: &Dg| -> [u64; 32] { core::array::from_fn(|i| match i { 4..8 => st[i - 4], 0..4 | 10 => 70 + i as u64, _ => 0 }) };
    let name = last_proof::key(&H, PROVER.as_array(), &BOOK, &words(&ZERO));
    let vk = book_vk(&name);
    let mut n = Net::frozen(&[keyed(vk, 5, [8; 4]), notes()]);
    let (p, vault) = (pins(), *n.vault.as_array());
    let now = 100 + WIND + 1;
    let settled = v::VaultV3::from_bytes(&n.data(&n.vault)).unwrap().last_settle_slot;
    let begin = |n: &mut Net| n.open(vec![], |n, s| n.asks(0, PROVED, &p, &TO, None).data(s, &[]), None, &[]).unwrap();
    // The account's nonce is 9 in the settled state.
    let st = |before: Dg, after: Dg, out: u64, legs: u64, last: bool| leg_named(&exit_tx(&vault, &KEY, TO.as_array(), last), &vault, &KEY, &vk, &before, &after, out, 9 + legs, SLOT + (now - settled));
    let checked = |n: &mut Net, owner: Address, circuit: [u8; 32], st: &Dg| {
        let mut d = vec![0u8; 500];
        d[..8].copy_from_slice(&last_proof::CHECKED.to_le_bytes());
        d[8..40].copy_from_slice(&circuit);
        d[136..392].copy_from_slice(&le(&words(st)));
        n.svm.set_account(CHECKED, Account { lamports: 1 << 30, data: d, owner, executable: false, rent_epoch: u64::MAX }).unwrap();
    };
    let more = [ro(CHECKED), ro(n.vault)];
    let shows = |after: Dg, out: u64, at: u64| [&bytes(&after)[..], &out.to_le_bytes(), &at.to_le_bytes()].concat();
    let run = begin(&mut n);
    // One that releases nothing and changes the state, as the end of a recovery does.
    checked(&mut n, PROVER, BOOK, &st([8; 4], [9; 4], 0, 0, false));
    println!("a leg: {} units", n.step(vec![], run, &more, false, &shows([9; 4], 0, now)).unwrap());
    assert_eq!(n.step(vec![], run, &more, false, &shows([9; 4], 0, now)), Err(Some(1306)), "it is not where it was");
    // The proof says that it is not the last; and says how much.
    checked(&mut n, PROVER, BOOK, &st([9; 4], [10; 4], 2_000_000, 1, false));
    assert_eq!(n.step(vec![], run, &more, true, &shows([10; 4], 2_000_000, now)), Err(Some(1306)));
    assert_eq!(n.step(vec![], run, &more, false, &shows([10; 4], 2_000_001, now)), Err(Some(1306)));
    n.step(vec![], run, &more, false, &shows([10; 4], 2_000_000, now)).unwrap();
    // More than the account has left.
    checked(&mut n, PROVER, BOOK, &st([10; 4], [11; 4], 3_000_001, 2, true));
    assert_eq!(n.step(vec![], run, &more, true, &shows([11; 4], 3_000_001, now)), Err(Some(1304)));
    let last = st([10; 4], [11; 4], 3_000_000, 2, true);
    // Another program, another circuit, one that has not checked all, a slot that is not there yet or was before the last settlement, and another vault.
    checked(&mut n, EVE, BOOK, &last);
    assert_eq!(n.step(vec![], run, &more, true, &shows([11; 4], 3_000_000, now)), Err(Some(1307)));
    checked(&mut n, PROVER, [0x45; 32], &last);
    assert_eq!(n.step(vec![], run, &more, true, &shows([11; 4], 3_000_000, now)), Err(Some(1307)));
    checked(&mut n, PROVER, BOOK, &last);
    let mut half = n.svm.get_account(&CHECKED).unwrap();
    half.data[0] = 1;
    n.svm.set_account(CHECKED, half).unwrap();
    assert_eq!(n.step(vec![], run, &more, true, &shows([11; 4], 3_000_000, now)), Err(Some(1300)));
    checked(&mut n, PROVER, BOOK, &last);
    for at in [now + 1, settled - 1] {
        assert_eq!(n.step(vec![], run, &more, true, &shows([11; 4], 3_000_000, at)), Err(Some(1303)));
    }
    assert_eq!(n.step(vec![], run, &[ro(CHECKED), ro(TO)], true, &shows([11; 4], 3_000_000, now)), Err(Some(1302)));
    n.step(vec![], run, &more, true, &shows([11; 4], 3_000_000, now)).unwrap();
    n.pays(run, &account_id(&H, &KEY), &TO, HELD);

    // The account of private notes is under no book's key, so no proof of one moves it.
    let theirs = n.open(vec![], |n, s| n.asks(1, PROVED, &p, &TO, None).data(s, &[]), None, &[]).unwrap();
    let (x, key) = (notes()[1], NOTES);
    checked(&mut n, PROVER, BOOK, &leg_named(&exit_tx(&vault, &key, TO.as_array(), true), &vault, &key, &x, &[13; 4], &ZERO, 1, 3, SLOT + (now - settled)));
    assert_eq!(n.step(vec![], theirs, &more, true, &shows(ZERO, 1, now)), Err(Some(1307)));
}

/// The account of a program that came down goes to its own address, whoever asks, under the id that `crossing.so` asks for. One that was made in the ledger does not, nor one that went on or was given to the bridge.
#[test]
fn the_account_of_a_program_that_came_down_goes_home() {
    let (own, bytes_) = ([0xC0; 32], b"a counter at five".to_vec());
    let at = |i: u8| Address::new_from_array([0x60 + i; 32]);
    let rec = |i: u8, x: Dg| [dg(at(i).as_ref()), x, [1, HELD, 0, 0], ZERO, ZERO, ZERO];
    let born = short(digest50_framed(b"solana-squared.account/v1", &[&own, &bytes_]));
    let mut n = Net::frozen(&[rec(0, marked(4, &own, &bytes_)), rec(1, born), rec(2, marked(5, &BELOW, &bytes_)), rec(3, marked(6, &BRIDGE, &bytes_)), rec(4, EMPTY_DATA)]);
    let p = pins();
    let shows = |mark: u64, owner: &[u8; 32], data: &[u8]| [&mark.to_le_bytes()[..], owner, &[0], data].concat();
    let ask = |i: u8, to: Address, s: Vec<u8>| move |n: &Net, salt: u64| n.asks(i as usize, GUEST, &p, &to, None).data(salt, &s);
    assert_eq!(n.open(vec![], ask(0, EVE, shows(4, &own, &bytes_)), None, &[]), Err(Some(1280)));
    assert_eq!(n.open(vec![], ask(0, at(0), shows(5, &own, &bytes_)), None, &[]), Err(Some(1282)));
    assert_eq!(n.open(vec![], ask(0, at(0), shows(4, &own, b"a counter at six")), None, &[]), Err(Some(1282)));
    assert_eq!(n.open(vec![], ask(1, at(1), shows(0, &own, &bytes_)), None, &[]), Err(Some(1282)));
    assert_eq!(n.open(vec![], ask(2, at(2), shows(5, &BELOW, &bytes_)), None, &[]), Err(Some(1281)));
    assert_eq!(n.open(vec![], ask(3, at(3), shows(6, &BRIDGE, &bytes_)), None, &[]), Err(Some(1281)));
    assert_eq!(n.open(vec![], ask(4, at(4), shows(0, &[0; 32], &[])), None, &[]), Err(Some(1279)));
    let r = n.open(vec![], ask(0, at(0), shows(4, &own, &bytes_)), None, &[]).unwrap();
    n.pays(r, bytes(&marked(4, &own, &bytes_)), &at(0), HELD);
    // Its bytes in an account.
    let from = Address::new_from_array([0xBB; 32]);
    n.svm.set_account(from, Account { lamports: 1 << 30, data: [&[9; 5][..], &bytes_].concat(), owner: SYSTEM, executable: false, rent_epoch: u64::MAX }).unwrap();
    let there = [&4u64.to_le_bytes()[..], &own, &[1], &5u32.to_le_bytes(), &(bytes_.len() as u32).to_le_bytes()].concat();
    n.open(vec![], ask(0, at(0), there), Some(ro(from)), &[]).unwrap();
}

/// The ids of the kinds are apart, and an account has one.
#[test]
fn ids_are_apart() {
    let k = bytes(&KEY);
    let ids = [account_id(&H, &KEY), H.keccak256_slices(&[b"SSQEPNDM", k]), *k];
    assert!(ids[0] != ids[1] && ids[0] != ids[2]);
}

/// An account of a ledger inside another, where a child's own record has so many lamports.
struct Child {
    key: Dg,
    /// What the ledger above holds for it.
    port: u64,
    root: [u8; 32],
    opened: Vec<Vec<u8>>,
}
const STEPS: (Dg, Dg) = ([51, 5, 5, 5], [52, 5, 5, 5]);

impl Child {
    fn new(n: u64, port: u64, records: &[[Dg; 6]]) -> Self {
        let (root, opened) = state_of(records);
        Child { key: [90 + n, 6, 6, 6], port, root, opened }
    }
    fn record(&self) -> [Dg; 6] {
        [self.key, child::vk(&STEPS.0, &STEPS.1), [5, 3, 0, 0], ZERO, dg(&self.root), [1, self.port, 0, 0]]
    }
    fn down<'a>(&self, opening: &'a [u8]) -> item::Down<'a> {
        item::Down { opening, program: STEPS.0, tree: STEPS.1, inbox: INBOX }
    }
}

/// Who asks, for an account that `way` leads to.
struct Asked<'a> {
    way: Vec<item::Down<'a>>,
    keys: Vec<Dg>,
    opening: &'a [u8],
    by: u8,
    to: Address,
    shows: Vec<u8>,
}

impl Net {
    fn name(&self, keys: &[Dg]) -> [u8; 32] { name_along(self.vault.as_array(), &keys.iter().map(|k| *bytes(k)).collect::<Vec<_>>()) }

    fn below(&mut self, a: &Asked<'_>, key: &Dg, first: Vec<Instruction>, shown: AccountMeta, extra: &[&Keypair]) -> Result<Address, Option<u32>> {
        self.salt += 1;
        let (me, p) = (self.payer.pubkey(), pins());
        let find = |seeds: &[&[u8]]| Address::find_program_address(seeds, &PROGRAM).0;
        let at = find(&[ACCOUNT_SEED, me.as_ref(), &self.salt.to_le_bytes()]);
        let id = item::below_id(&H, &self.name(&a.keys), key);
        let ask = Leaves { by: a.by, vault: self.vault.as_array(), root: &self.root, inbox: INBOX, pins: &p, to: a.to.as_array(), opening: a.opening, unmade: None };
        let all = ask.below(&a.way, &a.shows);
        let mut from = SYSTEM;
        let data = if a.way.len() == 1 { ask.below_data(self.salt, 1, Ok(&all)) } else {
            from = Address::new_from_array([0xBB; 32]);
            self.svm.set_account(from, Account { lamports: 1 << 30, data: [&[9; 5][..], &all].concat(), owner: SYSTEM, executable: false, rent_epoch: u64::MAX }).unwrap();
            ask.below_data(self.salt, a.way.len() as u8, Err((5, all.len() as u32)))
        };
        let mut accounts = vec![signer(me), rw(at), ro(SYSTEM), ro(from), shown, rw(find(&[item::SHARE_SEED, self.vault.as_ref(), &self.root, &id]))];
        accounts.extend((1..=a.keys.len()).map(|n| rw(find(&[item::COUNT_SEED, self.vault.as_ref(), &self.root, &self.name(&a.keys[..n])]))));
        println!("BELOW, {} deep: {} units", a.way.len(), self.send(first, PROGRAM, accounts, data, extra)?);
        Ok(at)
    }
}

/// Whoever has an account in a ledger below leaves with it, one ledger down or three, by a key that signs for that ledger. The account that holds for them is no item.
#[test]
fn an_account_of_a_ledger_below_leaves() {
    let ann = Keypair::new_from_array([1; 32]);
    let hers = dg(ann.pubkey().as_ref());
    let (vk_, tag, cm, _) = kind(SIGNER);
    let third = Child::new(3, 2 * HELD, &[keyed(vk_, tag, cm)]);
    let second = Child::new(2, 3 * HELD, &[third.record()]);
    let first = Child::new(1, 4 * HELD, &[bare(hers, HELD), second.record(), keyed(vk_, tag, cm)]);
    let mut n = Net::frozen(&[first.record(), notes(), keyed(vk_, tag, cm)]);
    let top = n.opened[0].clone();
    let signs = AccountMeta::new_readonly(ann.pubkey(), true);
    let one = |to| Asked { way: vec![first.down(&top)], keys: vec![first.key], opening: &first.opened[0], by: SELF, to, shows: vec![] };
    let at = n.below(&one(TO), &hers, vec![], signs.clone(), &[&ann]).unwrap();
    let id = item::below_id(&H, &n.name(&[first.key]), &hers);
    // A receipt that was lost can be had again, for the same recipient, and is counted once.
    n.close(at);
    assert_eq!(n.below(&one(EVE), &hers, vec![], signs.clone(), &[&ann]), Err(Some(1333)));
    let at = n.below(&one(TO), &hers, vec![], signs.clone(), &[&ann]).unwrap();
    n.pays(at, &id, &TO, HELD);

    // Two ledgers further, under a key whose account has the same address in all of them: what is signed for one is for no other.
    let keys = vec![first.key, second.key, third.key];
    let deep = Asked { way: vec![first.down(&top), second.down(&first.opened[1]), third.down(&second.opened[0])], keys: keys.clone(), opening: &third.opened[0], by: SIGNER, to: TO, shows: vec![0] };
    let name = n.name(&keys);
    for other in [*n.vault.as_array(), n.name(&keys[..1]), n.name(&keys[..2])] {
        assert_eq!(n.below(&deep, &KEY, vec![signed(&holder(), &consent(&other, &KEY, TO.as_array()))], ro(SYSVAR), &[]), Err(Some(707)));
    }
    let at = n.below(&deep, &KEY, vec![signed(&holder(), &consent(&name, &KEY, TO.as_array()))], ro(SYSVAR), &[]).unwrap();
    n.pays(at, &item::below_id(&H, &name, &KEY), &TO, HELD);

    // The ledger's own account is under a key that nobody signs for, and an account of a key is no ledger, whatever its commitment.
    let p = pins();
    let m = vec![signed(&holder(), &consent(n.vault.as_array(), &first.key, EVE.as_array()))];
    assert_eq!(n.open(m, |n, s| n.asks(0, SIGNER, &p, &EVE, None).data(s, &[0]), Some(ro(SYSVAR)), &[]), Err(Some(707)));
    let theirs = n.opened[2].clone();
    let not = Asked { way: vec![first.down(&theirs)], keys: vec![KEY], ..one(TO) };
    assert_eq!(n.below(&not, &hers, vec![], signs, &[&ann]), Err(Some(1322)));
}

/// Whoever begins a ledger says what is in it. One whose accounts have more than the ledger above holds for it pays that much out and no more: the rest of the vault is others'.
#[test]
fn a_ledger_below_pays_no_more_than_is_held_for_it() {
    let keys: Vec<Keypair> = (1..4).map(|i| Keypair::new_from_array([i; 32])).collect();
    let recs: Vec<_> = keys.iter().map(|k| bare(dg(k.pubkey().as_ref()), HELD)).collect();
    for outer in [false, true] {
        // Outside, the ledger that is too poor is the one between; inside, the one that they are in.
        let inner = Child::new(2, if outer { 9 * HELD } else { 2 * HELD + 1 }, &recs);
        let top_ = Child::new(1, if outer { 2 * HELD + 1 } else { 9 * HELD }, &[inner.record()]);
        let mut n = Net::frozen(&[top_.record()]);
        let top = n.opened[0].clone();
        let ask = |n: &mut Net, i: usize| {
            let key = dg(keys[i].pubkey().as_ref());
            let a = Asked { way: vec![top_.down(&top), inner.down(&top_.opened[0])], keys: vec![top_.key, inner.key], opening: &inner.opened[i], by: SELF, to: TO, shows: vec![] };
            n.below(&a, &key, vec![], AccountMeta::new_readonly(keys[i].pubkey(), true), &[&keys[i]]).map(|at| (at, item::below_id(&H, &n.name(&a.keys), &key)))
        };
        for i in [0, 1] {
            let (at, id) = ask(&mut n, i).unwrap();
            n.pays(at, &id, &TO, HELD);
        }
        assert_eq!(ask(&mut n, 2), Err(Some(1331)));
        // The first again is the receipt that is there, which the vault has paid.
        let (at, id) = ask(&mut n, 0).unwrap();
        assert_eq!(n.escape(at, &id, &TO), Err(Some(22)));
    }
}

#[test]
fn only_the_payer_can_write_or_reclaim_the_opening_buffer() {
    let mut n = Net::frozen(&[bare(KEY, HELD)]);
    let me = n.payer.pubkey();
    let salt = 15u64;
    let buf = Address::find_program_address(&[item::BUFFER_SEED, me.as_ref(), &salt.to_le_bytes()], &PROGRAM).0;
    let a = vec![signer(me), rw(buf), ro(SYSTEM)];
    let write = |size, off, piece: &[u8]| item::buffer_data(salt, size, off, piece);
    let bytes = n.opened[0].clone();
    let size = bytes.len() as u32;
    assert_eq!(n.send(vec![], PROGRAM, a.clone(), write(size, size, &[0]), &[]), Err(Some(1406)));
    n.send(vec![], PROGRAM, a.clone(), write(size, 0, &bytes[..800]), &[]).unwrap();
    let mut wrong = a.clone();
    wrong[0] = signer(holder().pubkey());
    assert_eq!(n.send(vec![], PROGRAM, wrong.clone(), write(size, 0, &[0]), &[&holder()]), Err(Some(1403)));
    assert_eq!(n.send(vec![], PROGRAM, wrong, write(0, 0, &[]), &[&holder()]), Err(Some(1403)));
    n.send(vec![], PROGRAM, a.clone(), write(size, 800, &bytes[800..]), &[]).unwrap();
    assert_eq!(&n.data(&buf)[item::BUFFER_HEADER as usize..], &bytes);
    n.send(vec![], PROGRAM, a, write(0, 0, &[]), &[]).unwrap();
    assert_eq!(n.lamports(&buf), 0);
}

#[path = "escape_accounts/partition.rs"]
mod partition;
