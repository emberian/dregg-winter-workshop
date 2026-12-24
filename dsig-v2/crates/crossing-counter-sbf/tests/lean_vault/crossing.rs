// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter goes down and comes home (Lean `SolanaLift.Vault.Crossing`, `Escape`). That its program's accounts cross is a record these tests write; what the instance does between is
//! the exit, or the settled state, that they write into the vault's own accounts.
use super::*;
use dsig_solana_wire::bridge_vault::{EXIT_DEPTH, exit_leaf, exit_root_of_path};
use dsig_solana_wire::claim_run::{BRIDGE, TOKEN, bytes, dg};
use dsig_solana_wire::crossing::*;
use dsig_solana_wire::wind_out::Went;
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, DEPTH, ZERO, chain_from, compress, wide};

pub const COUNTERS: Address = Address::new_from_array([0xC0; 32]);
pub const COUNTER: Address = Address::new_from_array([0xC1; 32]);
pub const LAMPORTS: u64 = 5_000_000;
pub type Sent = Result<u64, Option<u64>>;

pub fn alice() -> Keypair {
    Keypair::new_from_array([1; 32])
}
pub fn at_count(n: u64) -> Vec<u8> {
    [alice().pubkey().as_ref(), &n.to_le_bytes()].concat()
}
pub fn shell() -> Address {
    at(&[SHELL_SEED, COUNTER.as_ref()])
}
pub fn signing() -> (Address, u8) {
    Address::find_program_address(&[SIGNER_SEED], &COUNTERS)
}
pub fn deposit(b: &Both, i: u64) -> Address {
    at(&[v::DEPOSIT_SEED, b.vault.as_ref(), &i.to_le_bytes()])
}

pub fn new() -> Both {
    let mut b = Both::new();
    counters(&mut b);
    b
}

/// The counters' program, a counter, and the vault's record that this program's accounts cross.
pub fn counters(b: &mut Both) {
    let so = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/crossing_counter.so")).unwrap();
    for svm in b.each() {
        svm.add_program(COUNTERS, &so).unwrap();
    }
    b.put(alice().pubkey(), SYSTEM, 1_000_000_000, vec![]);
    b.put(COUNTER, COUNTERS, LAMPORTS, at_count(3));
    let mover = at(&[MOVER_SEED, b.vault.as_ref(), COUNTERS.as_ref()]);
    b.put(mover, PROGRAM, 10_000_000, MOVER_SEED.to_vec());
}

pub fn leave(b: &mut Both) -> Sent {
    let record = deposit(b, word(&b.get(&b.vault).data, v::V_DEPOSITS));
    let mover = at(&[MOVER_SEED, b.vault.as_ref(), COUNTERS.as_ref()]);
    let accounts = vec![
        rw(COUNTER), ro(signing().0), by(b.payer.pubkey()), rw(shell()), rw(b.vault), ro(mover), rw(record), ro(SYSTEM), ro(PROGRAM),
        AccountMeta::new_readonly(alice().pubkey(), true),
    ];
    b.send_to(COUNTERS, &[], accounts, [&b"SSQcross"[..], &[0, signing().1]].concat(), &[&alice()])
}

pub fn fetch(b: &mut Both) -> Sent {
    let payer = b.payer.pubkey();
    let accounts = vec![rw(COUNTER), ro(signing().0), rw(shell()), rw(payer), rw(payer), ro(PROGRAM)];
    b.send_to(COUNTERS, &[], accounts, [&b"SSQcross"[..], &[1, signing().1]].concat(), &[])
}

/// A settled batch whose exit number `index` is `x`, and the data of a claim of it.
pub fn settled(b: &mut Both, x: &Crossing, index: u32, left: u64) -> (Address, Vec<u8>) {
    let (seq, path) = (4u64, core::array::from_fn::<_, EXIT_DEPTH, _>(|l| [l as u8 + 7; 32]));
    let leaf = exit_leaf(&H, b.vault.as_array(), seq, index, x);
    let mut r = vec![0; v::BATCH_LEN];
    r[..8].copy_from_slice(v::BATCH_SEED);
    r[v::B_EXITS..v::B_SETTLER].copy_from_slice(&exit_root_of_path(&H, leaf, index, &path));
    r[v::B_PAYER..v::B_LEFT].copy_from_slice(b.payer.pubkey().as_ref());
    r[v::B_LEFT..v::B_LEFT + 8].copy_from_slice(&left.to_le_bytes());
    let batch = at(&[v::BATCH_SEED, b.vault.as_ref(), &seq.to_le_bytes()]);
    b.put(batch, PROGRAM, 10_000_000, r);
    b.vault_put(v::V_EXITED, &left.to_le_bytes());
    b.vault_put(v::V_CLAIMED, &[0; 8]);
    let claim = [&seq.to_le_bytes()[..], &index.to_le_bytes(), &x.n.to_le_bytes(), &x.kind.to_le_bytes(), &bytes(&x.data)[..], path.as_flattened()].concat();
    (batch, claim)
}

pub fn landing(b: &Both, batch: Address, from: Address, more: &[Address]) -> Vec<AccountMeta> {
    let payer = b.payer.pubkey();
    let mut a = vec![by(payer), rw(b.vault), rw(batch), rw(payer), rw(COUNTER), rw(shell()), ro(SYSTEM), ro(from)];
    a.extend(more.iter().map(|k| ro(*k)));
    a
}

pub fn land(b: &mut Both, x: &Crossing, rest: &[u8]) -> Sent {
    let (batch, claim) = settled(b, x, 2, x.n);
    let accounts = landing(b, batch, SYSTEM, &[]);
    b.send(&[], accounts, [&[LAND][..], &claim, rest].concat(), &[])
}

pub fn here(owner: Address, data: &[u8]) -> Vec<u8> {
    [owner.as_ref(), &[0], data].concat()
}
pub fn exit(mark: u64, owner: Address, data: &[u8], lamports: u64) -> Crossing {
    Crossing { to: dg(COUNTER.as_ref()), n: lamports, kind: ACCOUNT, data: marked(mark, owner.as_array(), data) }
}

pub fn gone() -> Both {
    let mut b = new();
    leave(&mut b).unwrap();
    b
}

#[test]
fn down_and_home_and_down_again() {
    let mut b = gone();
    let s = b.get(&shell()).data;
    assert_eq!((b.get(&COUNTER).owner, s[S_PHASE], word(&s, S_MARK), &s[S_DATA..]), (PROGRAM, AWAY, 0, &at_count(3)[..]));
    assert!(leave(&mut b).is_err() && fetch(&mut b).is_err());
    let first = exit(0, COUNTERS, &at_count(9), LAMPORTS - 1_000);
    land(&mut b, &first, &here(COUNTERS, &at_count(9))).unwrap();
    // It is home, and lands once.
    assert_eq!(land(&mut b, &first, &here(COUNTERS, &at_count(9))), Err(Some(283)));
    fetch(&mut b).unwrap();
    let home = b.get(&COUNTER);
    assert_eq!((home.owner, home.lamports, home.data), (COUNTERS, LAMPORTS - 1_000, at_count(9)));
    assert_eq!(b.get(&shell()).lamports, 0);
    // Its second departure has another number, and what was made for the first does not end it.
    leave(&mut b).unwrap();
    assert_eq!(word(&b.get(&shell()).data, S_MARK), 1);
    assert_eq!(land(&mut b, &first, &here(COUNTERS, &at_count(9))), Err(Some(285)));
    land(&mut b, &exit(1, COUNTERS, &at_count(11), LAMPORTS), &here(COUNTERS, &at_count(11))).unwrap();
    fetch(&mut b).unwrap();
}

#[test]
fn only_its_own_exit_lands_it() {
    let mut b = gone();
    let (good, nine) = (exit(0, COUNTERS, &at_count(9), LAMPORTS), here(COUNTERS, &at_count(9)));
    let unnumbered = Crossing { data: dg(&dsig_field_framed(&COUNTERS, &at_count(9))), ..good };
    for (what, x, rest, check) in [
        ("other bytes than the exit's", good, here(COUNTERS, &at_count(10)), 285),
        ("another number", exit(1, COUNTERS, &at_count(9), LAMPORTS), nine.clone(), 285),
        ("no number", unnumbered, nine.clone(), 285),
        ("another account's exit", Crossing { to: [5; 4], ..good }, nine.clone(), 274),
        ("a payment to its address", Crossing { kind: 0, ..good }, nine.clone(), 284),
        ("another program's account", exit(0, Address::new_from_array([9; 32]), &at_count(9), LAMPORTS), here(Address::new_from_array([9; 32]), &at_count(9)), 266),
        ("another entry given back", Crossing::given_back(dg(shell().as_ref()), LAMPORTS, 1), vec![], 287),
        ("this entry given back, and bytes", Crossing::given_back(dg(shell().as_ref()), LAMPORTS, 0), nine.clone(), 286),
        ("more bytes than cross", exit(0, COUNTERS, &[1; 1_500], LAMPORTS), here(COUNTERS, &[1; 1_499]), 285),
        ("no bytes", good, vec![], 265),
        ("a kind of bytes that is none", good, [COUNTERS.as_ref(), &[2], &at_count(9)].concat(), 261),
    ] {
        assert_eq!(land(&mut b, &x, &rest), Err(Some(check)), "{what}");
    }
    // Claimed already, more than the batch or the vault has left to pay, another payer's record.
    let (batch, claim) = settled(&mut b, &good, 2, LAMPORTS);
    let data = [&[LAND][..], &claim, &nine].concat();
    let accounts = landing(&b, batch, SYSTEM, &[]);
    let whole = b.get(&batch);
    let mut with = |at: usize, x: &[u8]| {
        let mut r = whole.data.clone();
        r[at..at + x.len()].copy_from_slice(x);
        b.put(batch, PROGRAM, whole.lamports, r);
        b.send(&[], accounts.clone(), data.clone(), &[])
    };
    assert_eq!(with(v::B_CLAIMED, &[4]), Err(Some(275)));
    assert_eq!(with(v::B_LEFT, &(LAMPORTS - 1).to_le_bytes()), Err(Some(277)));
    assert_eq!(with(v::B_PAYER, &[1]), Err(Some(276)));
    b.put(batch, PROGRAM, whole.lamports, whole.data);
    b.vault_put(v::V_EXITED, &(LAMPORTS - 1).to_le_bytes());
    assert_eq!(b.send(&[], accounts.clone(), data.clone(), &[]), Err(Some(279)));
    b.vault_put(v::V_EXITED, &LAMPORTS.to_le_bytes());
    let mut strangers = accounts.clone();
    strangers[0] = ro(alice().pubkey());
    assert_eq!(b.send(&[], strangers, data.clone(), &[]), Err(Some(282)));
    b.send(&[], accounts, data, &[]).unwrap();
}

/// The digest of an account that was born below: no number in it.
fn dsig_field_framed(owner: &Address, data: &[u8]) -> [u8; 32] {
    dsig_field::keccak::digest50_framed(b"solana-squared.guest/v1", &[owner.as_ref(), data])[..32].try_into().unwrap()
}

#[test]
fn it_comes_home_larger_smaller_and_from_an_account() {
    // Of its program; its size here is its own rent's.
    for n in [0usize, 1, 135, 136, 137, 272, 1_000, 6_000] {
        let mut b = gone();
        let data: Vec<u8> = (0..n).map(|i| i as u8).collect();
        let x = exit(0, COUNTERS, &data, 60_000_000);
        // As one of three exits, with lamports of the others left to claim.
        let (batch, claim) = settled(&mut b, &x, 255, 70_000_000);
        b.vault_put(v::V_CLAIMED, &1u64.to_le_bytes());
        b.put(b.vault, PROGRAM, 200_000_000, b.get(&b.vault).data);
        let from = Address::new_from_array([0xBB; 32]);
        b.put(from, SYSTEM, 100_000_000, [&[9; 5][..], &data].concat());
        let told = |at: u32, len: u32| [&[LAND][..], &claim, COUNTERS.as_ref(), &[1], &at.to_le_bytes(), &len.to_le_bytes()].concat();
        let accounts = landing(&b, batch, from, &[]);
        assert_eq!(b.send(&[], accounts.clone(), told(6, n as u32), &[]), Err(Some(263)));
        assert_eq!(b.send(&[], accounts.clone(), told(u32::MAX, 5), &[]), Err(Some(263)));
        println!("{n} bytes");
        b.send(&[], accounts, told(5, n as u32), &[]).unwrap();
        let s = b.get(&shell()).data;
        assert_eq!((&s[S_DATA..], s[S_PHASE]), (&data[..], HOME));
        // The counter's code takes any bytes of its own back.
        let _ = fetch(&mut b);
    }
}

#[test]
fn a_departure_given_back_and_one_that_ends_as_nothing() {
    let mut b = gone();
    land(&mut b, &Crossing::given_back(dg(shell().as_ref()), LAMPORTS, 0), &[]).unwrap();
    fetch(&mut b).unwrap();
    assert_eq!((b.get(&COUNTER).lamports, b.get(&COUNTER).data), (LAMPORTS, at_count(3)));
    // Its program closed it below: nobody's address, which anybody gives to the System program.
    let mut b = gone();
    land(&mut b, &exit(0, SYSTEM, &[], 77), &here(SYSTEM, &[])).unwrap();
    let payer = b.payer.pubkey();
    let back = vec![rw(COUNTER), ro(SYSTEM), rw(shell()), rw(payer), rw(payer)];
    assert_eq!(b.send(&[], [&back[..3], &[rw(alice().pubkey()), rw(payer)]].concat(), vec![BACK], &[]), Err(Some(303)));
    b.send(&[], back.clone(), vec![BACK], &[]).unwrap();
    assert_eq!((b.get(&COUNTER).owner, b.get(&shell()).lamports), (SYSTEM, 0));
    // A program's account is not anybody's to give.
    let mut b = gone();
    land(&mut b, &exit(0, COUNTERS, &at_count(4), LAMPORTS), &here(COUNTERS, &at_count(4))).unwrap();
    assert_eq!(b.send(&[], back.clone(), vec![BACK], &[]), Err(Some(302)));
    assert_eq!(b.send(&[], back, vec![BACK, signing().1], &[]), Err(Some(210)));
}

#[test]
fn an_empty_address_goes_down_by_its_own_signature() {
    let mut b = new();
    let k = Keypair::new_from_array([9; 32]);
    let (payer, vault, kk) = (b.payer.pubkey(), b.vault, k.pubkey());
    let shell = at(&[SHELL_SEED, kk.as_ref()]);
    let record = deposit(&b, 0);
    let take = |signs: bool| vec![AccountMeta::new(kk, signs), ro(kk), by(payer), rw(shell), rw(vault), rw(record), ro(SYSTEM)];
    assert_eq!(b.send(&[], take(true), vec![TAKE], &[&k]), Err(Some(241)));
    b.put(kk, SYSTEM, 1, vec![]);
    assert_eq!(b.send(&[], take(false), vec![TAKE], &[]), Err(Some(233)));
    b.vault_put(v::V_ENTRIES, &[1]);
    assert_eq!(b.send(&[], take(true), vec![TAKE], &[&k]), Err(Some(237)));
    b.vault_put(v::V_ENTRIES, &[0]);
    b.send(&[], take(true), vec![TAKE], &[&k]).unwrap();
    assert_eq!((b.get(&kk).owner, b.get(&shell).data[S_PHASE], b.get(&vault).lamports), (PROGRAM, AWAY, 50_000_001));
    // A program that does not sign for its account, and one whose accounts do not cross.
    let mut b = new();
    let mover = at(&[MOVER_SEED, vault.as_ref(), COUNTERS.as_ref()]);
    let a = |m| vec![rw(COUNTER), ro(signing().0), by(payer), rw(super::crossing::shell()), rw(vault), ro(m), ro(SYSTEM)];
    assert_eq!(b.send(&[], a(mover), vec![TAKE, signing().1], &[]), Err(Some(210)));
    b.put(mover, SYSTEM, 10_000_000, MOVER_SEED.to_vec());
    assert_eq!(leave(&mut b), Err(Some(212)));
}

#[test]
fn a_departure_no_batch_took_in() {
    let mut b = gone();
    let (payer, vault, record) = (b.payer.pubkey(), b.vault, deposit(&b, 0));
    let a = vec![rw(vault), rw(record), rw(payer), rw(COUNTER), rw(shell())];
    assert_eq!(b.send(&[], a.clone(), vec![RECLAIM], &[]), Err(Some(14)));
    b.vault_put(v::V_FROZEN, &[1]);
    // Taken in: it is below, or on its way home.
    b.vault_put(v::V_INBOX, &1u64.to_le_bytes());
    assert_eq!(b.send(&[], a.clone(), vec![RECLAIM], &[]), Err(Some(329)));
    b.vault_put(v::V_INBOX, &0u64.to_le_bytes());
    // Another departure's record, or an entry of lamports.
    let whole = b.get(&record);
    for (at, x, check) in [(v::D_KIND, 0, 327), (v::D_INDEX, 1, 328), (0, 0, 325)] {
        let mut r = whole.data.clone();
        r[at] = x;
        b.put(record, PROGRAM, whole.lamports, r);
        assert_eq!(b.send(&[], a.clone(), vec![RECLAIM], &[]), Err(Some(check)));
    }
    // Its bytes at an address where the program makes no record of it.
    let copy = Address::new_from_array([98; 32]);
    b.put(copy, PROGRAM, whole.lamports, whole.data.clone());
    let mut from_copy = a.clone();
    from_copy[1] = rw(copy);
    assert_eq!(b.send(&[], from_copy, vec![RECLAIM], &[]), Err(Some(326)));
    b.put(record, PROGRAM, whole.lamports, whole.data);
    let mut to_alice = a.clone();
    to_alice[2] = rw(alice().pubkey());
    assert_eq!(b.send(&[], to_alice, vec![RECLAIM], &[]), Err(Some(330)));
    b.send(&[], a.clone(), vec![RECLAIM], &[]).unwrap();
    assert!(b.send(&[], a, vec![RECLAIM], &[]).is_err());
    fetch(&mut b).unwrap();
    assert_eq!((b.get(&COUNTER).lamports, b.get(&COUNTER).data), (LAMPORTS, at_count(3)));
}

pub const BOTTOM: [[u64; 4]; 2] = [[1; 4], [2; 4]];

/// A state with `records` in it, at places that differ in their last bit alone, after `inbox` entries; and what opens each.
pub fn state_of(inbox: u64, records: &[[[u64; 4]; 6]]) -> ([u8; 50], Vec<Vec<u8>>) {
    let leaf = |r: &[[u64; 4]; 6]| chain_from(ZERO, r);
    let lowest = |r: &[[u64; 4]; 6]| records.iter().find(|x| x[0] != r[0]).map_or([3; 4], leaf);
    let up = |r: &[[u64; 4]; 6]| {
        let sibs: Vec<[u64; 4]> = (0..DEPTH).map(|l| if l == 0 { lowest(r) } else { [l as u64 + 3; 4] }).collect();
        let acc = sibs.iter().enumerate().fold(leaf(r), |n, (l, s)| if r[0][0] >> l & 1 == 1 { compress(s, &n) } else { compress(&n, s) });
        (acc, sibs)
    };
    let (acc, _) = up(&records[0]);
    assert!(records.iter().all(|r| up(r).0 == acc), "places that share their path");
    let counters = [LAMPORTS, 4, 5, 6];
    let top = chain_from(ZERO, &[acc, BOTTOM[0], [counters[1], inbox, 0, 0]]);
    let state = wide(&chain_from(ZERO, &[top, BOTTOM[1], [counters[0], counters[2], counters[3], 0]]));
    let opening = |r: &[[u64; 4]; 6]| [&[BOTTOM[0], BOTTOM[1], counters][..], r, &up(r).1].concat().iter().flat_map(|x| *bytes(x)).collect();
    (state, records.iter().map(opening).collect())
}

pub fn escaping(found: &[u8], given: Option<[u8; 32]>, data: &[u8]) -> Vec<u8> {
    let given = given.map_or(vec![0], |to| [&[1][..], &to].concat());
    [&[ESCAPE, 0][..], found, &given, COUNTERS.as_ref(), &[0], data].concat()
}

fn escape(b: &mut Both, mut data: Vec<u8>, ports: &[Address]) -> Sent {
    let mut from = SYSTEM;
    if data.len() > 2_000 {
        from = Address::new_from_array([0xBB; 32]);
        let held = [&[9; 5][..], &data[2..]].concat();
        data = [&[ESCAPE, 1][..], &5u32.to_le_bytes(), &(held.len() as u32 - 5).to_le_bytes()].concat();
        b.put(from, SYSTEM, 100_000_000, held);
    }
    let place = dg(COUNTER.as_ref())[0] as u32;
    let places = at(&[v::ESCAPE_SEED, b.vault.as_ref(), &(place >> v::ESCAPE_BITS).to_le_bytes()]);
    let mut accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(places), rw(COUNTER), rw(shell()), ro(SYSTEM), ro(from)];
    accounts.extend(ports.iter().map(|p| rw(*p)));
    b.send(&[], accounts, data, &[])
}

pub fn settled_at(b: &mut Both, state: &[u8; 50], taken: u64) {
    b.vault_put(v::V_STATE, state);
    b.vault_put(v::V_INBOX, &1u64.to_le_bytes());
    b.vault_put(v::V_TAKEN, &taken.to_le_bytes());
}

#[test]
fn out_of_a_dead_instance() {
    for given in [None, Some(BRIDGE)] {
        let mut b = gone();
        let twelve = at_count(12);
        let x = given.map_or(marked(0, COUNTERS.as_array(), &twelve), |to| sealed(0, &to, COUNTERS.as_array(), &twelve));
        let (state, opening) = state_of(1, &[[dg(COUNTER.as_ref()), x, [1, LAMPORTS, 0, 0], ZERO, ZERO, ZERO]]);
        settled_at(&mut b, &state, LAMPORTS);
        let data = |n: &[u8]| escaping(&[&[0][..], &opening[0]].concat(), given, n);
        assert_eq!(escape(&mut b, data(&twelve), &[]), Err(Some(14)));
        b.vault_put(v::V_FROZEN, &[1]);
        assert_eq!(escape(&mut b, data(&at_count(13)), &[]), Err(Some(371)));
        // Another path, another state, and more than the batches took in and did not pay.
        for k in [1, 33, 65, 97, 129, 200, 320, 1_300] {
            let mut d = data(&twelve);
            d[1 + k] ^= 1;
            assert!(escape(&mut b, d, &[]).is_err(), "byte {k}");
        }
        b.vault_put(v::V_EXITED, &1u64.to_le_bytes());
        assert_eq!(escape(&mut b, data(&twelve), &[]), Err(Some(311)));
        b.vault_put(v::V_EXITED, &0u64.to_le_bytes());
        escape(&mut b, data(&twelve), &[]).unwrap();
        assert_eq!(escape(&mut b, data(&twelve), &[]), Err(Some(363)));
        fetch(&mut b).unwrap();
        assert_eq!((b.get(&COUNTER).lamports, b.get(&COUNTER).data), (LAMPORTS, twelve));
    }
}

/// The account is two instances further down, with `held` lamports, and `ports` are held for the two. The vault is frozen. What finds it, what opens its own record in the vault's ledger, and the records of what left each instance.
pub fn two_down(ports: [u64; 2], held: u64) -> (Both, Vec<u8>, Vec<u8>, [Address; 2]) {
    let (k, own) = (dg(COUNTER.as_ref()), COUNTERS.as_array());
    let beside = |n: u8| -> [u8; 32] { core::array::from_fn(|i| if i == 0 { COUNTER.as_ref()[0] ^ 1 } else if i < 4 { COUNTER.as_ref()[i] } else { n }) };
    let (one, two) = (beside(1), beside(2));
    let away = |child: &[u8; 32], left: &[u8]| marked(0, &BELOW, &[&child[..], own, &bytes(&marked(0, own, left))[..]].concat());
    let sol = |x, n| [k, x, [1, n, 0, 0], ZERO, ZERO, ZERO];
    let instance = |at: &[u8; 32], state: &[u8; 50], port: u64| [dg(at), [7; 4], [5, 3, 0, 0], ZERO, dg(&state[..32]), [1, port, 0, 0]];
    let mut b = gone();
    let (three, five, twelve) = (at_count(3), at_count(5), at_count(12));
    let (s2, o2) = state_of(8, &[sol(marked(0, own, &twelve), held)]);
    let (s1, o1) = state_of(6, &[sol(away(&two, &five), 0), instance(&two, &s2, ports[1])]);
    let (s0, o0) = state_of(1, &[sol(away(&one, &three), 7), instance(&one, &s1, ports[0])]);
    settled_at(&mut b, &s0, 2 * LAMPORTS);
    b.vault_put(v::V_FROZEN, &[1]);
    let step = |child: &[u8; 32], left: &[u8], instance: &[u8], inbox: u64, there: &[u8]| [&child[..], own, bytes(&marked(0, own, left)), instance, &inbox.to_le_bytes(), there].concat();
    let found = [&[2][..], &o0[0], &step(&one, &three, &o0[1], 6, &o1[0]), &step(&two, &five, &o1[1], 8, &o2[0])].concat();
    let first = name_below(&dg(b.vault.as_ref()), &one);
    let records = [
        at(&[v::WENT_SEED, b.vault.as_ref(), &(dg(&one)[0] as u32).to_le_bytes()]),
        at(&[PORT_SEED, b.vault.as_ref(), &name_below(&dg(&first), &two)]),
    ];
    (b, found, o0[0].clone(), records)
}

#[test]
fn out_of_two_instances_further_down() {
    let (three, five, twelve) = (at_count(3), at_count(5), at_count(12));
    let cases = [([LAMPORTS, LAMPORTS], LAMPORTS, true), ([LAMPORTS, LAMPORTS - 1], LAMPORTS, false), ([LAMPORTS - 1, LAMPORTS], LAMPORTS, false), ([LAMPORTS + 9, LAMPORTS], LAMPORTS - 7, true)];
    for (ports, held, ok) in cases {
        let (mut b, found, own_opening, records) = two_down(ports, held);
        let data = escaping(&found, None, &twelve);
        if !ok {
            assert_eq!(escape(&mut b, data, &records), Err(Some(355)));
            continue;
        }
        assert_eq!(escape(&mut b, escaping(&found, None, &five), &records), Err(Some(371)));
        assert_eq!(escape(&mut b, data.clone(), &records[..1]), Err(Some(366)));
        assert!(escape(&mut b, data.clone(), &[records[1], records[0]]).is_err());
        assert_eq!(escape(&mut b, escaping(&[&[0][..], &own_opening].concat(), None, &three), &[]), Err(Some(371)));
        escape(&mut b, data, &records).unwrap();
        fetch(&mut b).unwrap();
        assert_eq!((b.get(&COUNTER).lamports, b.get(&COUNTER).data.clone()), (held + 7, twelve.clone()));
        assert_eq!(records.map(|r| word(&b.get(&r).data, 8)), [held; 2]);
    }
}

/// Proofs under its key moved the instance on since the freeze, and it was paid something. What is below it is what its state is now, not what the vault's last batch left; and what comes
/// home is out of what is left of its one port.
#[test]
fn out_of_an_instance_that_went_on() {
    let (k, own) = (dg(COUNTER.as_ref()), COUNTERS.as_array());
    let child: [u8; 32] = core::array::from_fn(|i| if i == 0 { COUNTER.as_ref()[0] ^ 1 } else if i < 4 { COUNTER.as_ref()[i] } else { 1 });
    let sol = |x, n| [k, x, [1, n, 0, 0], ZERO, ZERO, ZERO];
    for (legs, paid, now, why) in [(1, 9, 12, None), (1, 10, 12, Some(355)), (0, 9, 5, None), (0, 9, 12, Some(341)), (1, 9, 5, Some(341))] {
        let mut b = gone();
        let left = marked(0, own, &at_count(3));
        // As it was when the last batch settled, and as a leg of its own left it.
        let [(old, o5), (new, o12)] = [5, 12].map(|n| state_of(6, &[sol(marked(0, own, &at_count(n)), LAMPORTS)]));
        let away = marked(0, &BELOW, &[&child[..], own, &bytes(&left)[..]].concat());
        let (s0, o0) = state_of(1, &[sol(away, 0), [dg(&child), [7; 4], [5, 3, 0, 0], ZERO, dg(&old[..32]), [1, LAMPORTS + 9, 0, 0]]]);
        settled_at(&mut b, &s0, 3 * LAMPORTS);
        b.vault_put(v::V_FROZEN, &[1]);
        let record = at(&[v::WENT_SEED, b.vault.as_ref(), &(dg(&child)[0] as u32).to_le_bytes()]);
        let went = Went { paid, legs, commitment: dg(&new[..32]), shown: 3 };
        b.put(record, PROGRAM, 10_000_000, [&v::WENT_SEED[..], &went.bytes()].concat());
        let there = if now == 5 { &o5[0] } else { &o12[0] };
        let found = [&[1][..], &o0[0], &child[..], own, bytes(&left), &o0[1], &6u64.to_le_bytes(), there].concat();
        let data = escaping(&found, None, &at_count(now));
        // Another record than the instance's own is none of it.
        let other = Address::new_from_array([0xBC; 32]);
        b.put(other, PROGRAM, 10_000_000, [&v::WENT_SEED[..], &went.bytes()].concat());
        assert!(escape(&mut b, data.clone(), &[other]).is_err());
        let sent = escape(&mut b, data, &[record]);
        if let Some(r) = why {
            assert_eq!(sent, Err(Some(r)), "{legs} legs, {paid} paid, at {now}");
            continue;
        }
        sent.unwrap();
        assert_eq!(b.get(&record).data[8..], Went { paid: paid + LAMPORTS, shown: 4, ..went }.bytes());
        fetch(&mut b).unwrap();
        assert_eq!((b.get(&COUNTER).lamports, b.get(&COUNTER).data), (LAMPORTS, at_count(now)));
    }
}

/// The bytes that land are read from an account. Were that the batch's own record, claiming the exit would change them after they were found to be the exit's.
#[test]
fn the_bytes_are_not_in_an_account_that_landing_writes() {
    let mut b = gone();
    // What the record will be once the exit is made, from the lamports left on: the exit is of an account with those bytes.
    let (left, n) = (2 * LAMPORTS, v::BATCH_LEN - v::B_LEFT);
    let bytes_there = [&left.to_le_bytes()[..], &[0; 32]].concat();
    let x = exit(0, COUNTERS, &bytes_there, LAMPORTS);
    let (batch, claim) = settled(&mut b, &x, 2, left);
    assert_eq!(b.get(&batch).data[v::B_LEFT..], bytes_there);
    b.put(b.vault, PROGRAM, 200_000_000, b.get(&b.vault).data);
    let data = [&[LAND][..], &claim, COUNTERS.as_ref(), &[1], &(v::B_LEFT as u32).to_le_bytes(), &(n as u32).to_le_bytes()].concat();
    let accounts = landing(&b, batch, batch, &[]);
    assert_eq!(b.send(&[], accounts, data.clone(), &[]), Err(Some(289)));
    // The same bytes in an account of their own.
    let from = Address::new_from_array([0xBB; 32]);
    b.put(from, SYSTEM, 100_000_000, b.get(&batch).data);
    let accounts = landing(&b, batch, from, &[]);
    b.send(&[], accounts, data, &[]).unwrap();
    assert_eq!(b.get(&shell()).data[S_DATA..], bytes_there);
}

/// A token account's shell keeps all that came home, the lamports too: here as `SEND_TOKEN` left it.
#[test]
fn a_token_account_lands_in_its_shell() {
    let mut b = new();
    let mut t = vec![0; TOKEN_LEN];
    t[..32].fill(6);
    t[108] = 1;
    let mut s = vec![0; S_DATA + TOKEN_LEN];
    s[..8].copy_from_slice(SHELL_SEED);
    s[S_VAULT..S_KEY].copy_from_slice(b.vault.as_ref());
    s[S_KEY..S_OWNER].copy_from_slice(COUNTER.as_ref());
    s[S_OWNER..S_PAYER].copy_from_slice(&TOKEN);
    s[S_PAYER..S_LANDER].copy_from_slice(b.payer.pubkey().as_ref());
    s[S_PHASE] = AWAY;
    s[S_DATA..].copy_from_slice(&t);
    b.put(shell(), PROGRAM, 10_000_000, s);
    let token = Address::new_from_array(TOKEN);
    let mut other = t.clone();
    other[0] ^= 1;
    assert_eq!(land(&mut b, &exit(0, token, &other, LAMPORTS), &here(token, &other)), Err(Some(252)));
    assert_eq!(land(&mut b, &exit(0, token, &t[..164], LAMPORTS), &here(token, &t[..164])), Err(Some(251)));
    assert_eq!(land(&mut b, &exit(0, SYSTEM, &t, LAMPORTS), &here(SYSTEM, &t)), Err(Some(250)));
    t[64] = 99;
    land(&mut b, &exit(0, token, &t, LAMPORTS), &here(token, &t)).unwrap();
    let home = b.get(&shell());
    assert_eq!((home.lamports, word(&home.data, S_LANDER), &home.data[S_DATA..]), (10_000_000 + LAMPORTS, LAMPORTS, &t[..]));
}
