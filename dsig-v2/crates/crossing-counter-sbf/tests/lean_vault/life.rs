// SPDX-License-Identifier: AGPL-3.0-or-later
//! A vault opened, paid into, paid out of and ended (Lean `SolanaLift.Vault.Life`). Its batches are `settle`'s.
use super::*;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{ACCOUNT, BACK, CALL, Crossing, EMPTY_DATA, ZERO, carried};
use dsig_solana_wire::samasika::{V_DENSITY, V_FINAL, V_TIP};

pub const TOKEN: Address = Address::new_from_array([
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
]);
pub const MINT: [u8; 32] = [0x4D; 32];
pub const BOND: Address = Address::new_from_array([0xB0; 32]);
pub const NAME: [u8; 32] = [8; 32];
pub type Sent = Result<u64, Option<u64>>;

pub fn who(i: u8) -> Address {
    Address::new_from_array([i; 32])
}

pub fn members() -> [Keypair; 4] {
    [21, 22, 23, 24].map(|n| Keypair::new_from_array([n; 32]))
}

/// What a vault is opened with.
#[derive(Clone)]
pub struct Terms {
    pub state: [u8; 50],
    pub body: [u8; HANDOFF_BODY],
    pub lease: u64,
    pub least: u64,
    pub unbond: u64,
    pub wind: u64,
    pub execution: [u8; 32],
    pub window: u64,
    pub queue: Mempool,
    pub genesis: u64,
    pub slot_len: u64,
    pub gap: u64,
}

impl Terms {
    pub fn new() -> Self {
        let mut state = [0; 50];
        state[..32].fill(0x51);
        let c = Handoff { instance: [0; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: members_root(&H, &sealed::keys(&members())), committee_size: 4, fault_bound: 1, quorum: 3 };
        Terms { state, body: c.body(), lease: 200, least: 7, unbond: 9, wind: 300, execution: [6; 32], window: 100, queue: Mempool::default(), genesis: 0, slot_len: 2, gap: 3 }
    }
    pub fn data(&self) -> Vec<u8> {
        let n = |x: u64| x.to_le_bytes();
        [
            &[OPEN][..], &NAME, &MINT, &self.state, &self.body, &n(self.lease), &n(self.unbond), &n(self.least), &n(self.wind), &self.execution, &n(self.window), &self.queue.to_bytes(), &n(self.genesis),
            &n(self.slot_len), &n(self.gap),
        ]
        .concat()
    }
}

/// The stakers' token account of the vault of these tests.
pub fn bond_of(b: &mut Both) {
    let mut t = vec![0; 165];
    t[..32].copy_from_slice(&MINT);
    t[32..64].copy_from_slice(b.vault.as_ref());
    t[108] = 1;
    b.put(BOND, TOKEN, 2_039_280, t);
}

pub fn unopened() -> Both {
    let mut b = Both::new();
    b.vault = at(&[VAULT_SEED, b.payer.pubkey().as_ref(), &NAME]);
    bond_of(&mut b);
    b
}
pub fn opening(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), rw(b.vault), ro(BOND), ro(SYSTEM)]
}
pub fn open(b: &mut Both, t: &Terms) -> Sent {
    let a = opening(b);
    b.send(&[], a, t.data(), &[])
}
pub fn opened(t: &Terms) -> Both {
    let mut b = unopened();
    open(&mut b, t).unwrap();
    b
}
pub fn of_vault(b: &Both, at: usize) -> u64 {
    word(&b.get(&b.vault).data, at)
}

pub fn depositing(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), rw(b.vault), rw(sealed::entry(b, of_vault(b, V_DEPOSITS))), ro(SYSTEM)]
}
pub fn to(k: &Address) -> [u8; 50] {
    let mut d = [0; 50];
    d[..32].copy_from_slice(k.as_ref());
    d
}
pub fn deposit(b: &mut Both, n: u64, whose: Address, back: Option<Address>) -> Sent {
    let a = depositing(b);
    let back = back.map_or(vec![], |k| k.to_bytes().to_vec());
    b.send(&[], a, [&[DEPOSIT][..], &n.to_le_bytes(), &to(&whose), &back].concat(), &[])
}

#[test]
fn a_vault_is_opened_once_and_as_it_says() {
    let t = Terms::new();
    let mut b = opened(&t);
    let v = b.get(&b.vault).data;
    assert_eq!((v.len(), &v[V_STATE..V_LAST_BATCH], word(&v, V_SETTLED), word(&v, V_TIP), &v[V_EXECUTION..V_WINDOW]), (VAULT_SPACE, &t.state[..], 100, 1, &t.execution[..]));
    assert_eq!((v[V_BUMP], &v[V_DENSITY..V_DENSITY + 4]), (Address::find_program_address(&[VAULT_SEED, b.payer.pubkey().as_ref(), &NAME], &PROGRAM).1, &163_840u32.to_le_bytes()[..]));
    assert_ne!(v[V_FINAL + 48..V_FINAL + 80], [0; 32]);
    assert_eq!(open(&mut b, &t), Err(Some(22)));
    let ok: [(&str, fn(&mut Terms)); 6] = [
        ("with the longest window", |t| t.unbond = 2 * 63 * (1 << 14) - 1),
        ("of the stakers", |t| t.body = [0; HANDOFF_BODY]),
        ("that begins later", |t| t.genesis = 100 + MAX_WIND_SLOTS),
        ("of entries alone", |t| t.queue.entries = true),
        ("with key holders", |t| t.queue = Mempool { keys: 5, holders: [3; 32], n: 3, t: 2, entries: false }),
        ("with a single nonzero execution byte", |t| { t.execution = [0; 32]; t.execution[31] = 1; }),
    ];
    for (what, f) in ok {
        let mut t = t.clone();
        f(&mut t);
        assert!(open(&mut unopened(), &t).is_ok(), "{what}");
    }
    // Lean's vault program refuses opening a vault without a step-ledger execution identity (check 513),
    // whether or not a wind window is supplied.
    for (what, f) in [
        ("zero execution and no wind", (|t: &mut Terms| (t.wind, t.execution) = (0, [0; 32])) as fn(&mut Terms)),
        ("zero execution with wind", |t: &mut Terms| t.execution = [0; 32]),
    ] {
        let mut t = t.clone();
        f(&mut t);
        let mut b = unopened();
        let a = opening(&b);
        assert_eq!(node::send_lean(&mut b, PROGRAM, &[], a, t.data(), &[]), Err(Some(513)), "{what}");
    }
    let no: [(&str, fn(&mut Terms), u64); 21] = [
        ("a window that outlasts what accounts say", |t| t.unbond = 2 * 63 * (1 << 14), 523),
        ("a quorum larger than the committee", |t| t.body[112] = 5, 503),
        ("a quorum that two halves have", |t| t.body[112] = 2, 503),
        ("a committee of too many", |t| (t.body[104], t.body[112]) = (65, 60), 503),
        ("a committee that is not the first", |t| t.body[0] = 1, 504),
        ("no lease", |t| t.lease = 0, 505),
        ("no bond", |t| t.least = 0, 506),
        ("no window", |t| t.window = 0, 507),
        ("no gap between entries", |t| t.gap = 0, 524),
        ("a gap longer than the window", |t| t.gap = t.window + 1, 524),
        ("a window without end", |t| t.window = MAX_WIND_SLOTS + 1, 507),
        ("a ledger's name, and no end", |t| t.wind = 0, 508),
        ("an end too far", |t| t.wind = MAX_WIND_SLOTS, 509),
        ("holders without a time", |t| t.queue.holders = [1; 32], 511),
        ("more to open than there are", |t| t.queue = Mempool { keys: 5, holders: [3; 32], n: 3, t: 4, entries: false }, 512),
        ("nobody to open", |t| t.queue = Mempool { keys: 5, holders: [3; 32], n: 3, t: 0, entries: false }, 512),
        ("entries alone, of nothing", |t| (t.wind, t.execution, t.queue.entries) = (0, [0; 32], true), 513),
        ("slots of no length", |t| t.slot_len = 0, 514),
        ("slots too long", |t| t.slot_len = 1025, 514),
        ("a genesis that is over", |t| t.genesis = 99, 515),
        ("a genesis too far", |t| t.genesis = 101 + MAX_WIND_SLOTS, 515),
    ];
    for (what, f, check) in no {
        let mut t = t.clone();
        f(&mut t);
        assert_eq!(open(&mut unopened(), &t), Err(Some(check)), "{what}");
    }
    // The bonds' account is the vault's alone.
    for (byte, check) in [(0, 518), (32, 519), (72, 520), (108, 521), (129, 522)] {
        let mut b = unopened();
        let mut a = b.get(&BOND);
        a.data[byte] ^= 1;
        b.put(BOND, TOKEN, a.lamports, a.data.clone());
        assert_eq!(open(&mut b, &t), Err(Some(check)));
        a.data[byte] ^= 1;
        b.put(BOND, SYSTEM, a.lamports, a.data);
        assert_eq!(open(&mut b, &t), Err(Some(516)));
    }
}

#[test]
fn a_deposit_is_the_next_entry() {
    let mut b = opened(&Terms::new());
    let rent = b.get(&b.vault).lamports;
    deposit(&mut b, 5_000_000, who(1), None).unwrap();
    deposit(&mut b, 3_000_000, who(1), Some(who(2))).unwrap();
    assert_eq!((of_vault(&b, V_DEPOSITS), of_vault(&b, V_RESOLVED), of_vault(&b, V_DEPOSITED), b.get(&b.vault).lamports), (2, 2, 8_000_000, rent + 8_000_000));
    let r = b.get(&sealed::entry(&b, 1)).data;
    // The second entry of a slot is counted from a gap after the first, and one made after that from its own slot.
    assert_eq!((&r[D_BACK..D_PAYER], word(&r, D_SUM), word(&r, D_SLOT), of_vault(&b, V_NEXT)), (who(2).as_ref(), 8_000_000, 103, 106));
    for (now, from) in [(105, 106), (110, 110), (u64::MAX - 1, u64::MAX - 1), (7, u64::MAX)] {
        b.clock(now, 1_000);
        deposit(&mut b, 1, who(1), None).unwrap();
        let i = of_vault(&b, V_DEPOSITS) - 1;
        assert_eq!((word(&b.get(&sealed::entry(&b, i)).data, D_SLOT), of_vault(&b, V_NEXT)), (from, from.saturating_add(3)));
    }
    assert_eq!(deposit(&mut b, 0, who(1), None), Err(Some(30)));
    let a = depositing(&b);
    let mut long = to(&who(1));
    long[40] = 1;
    assert_eq!(b.send(&[], a.clone(), [&[DEPOSIT][..], &7u64.to_le_bytes(), &long].concat(), &[]), Err(Some(31)));
    assert_eq!(b.send(&[], a, [&[DEPOSIT][..], &7u64.to_le_bytes(), &long, &[0; 31]].concat(), &[]), Err(Some(531)));
}

/// A message that alice and the payer sign, and the accounts that send it.
pub fn calling(b: &Both, message: &[u8]) -> (Vec<AccountMeta>, Vec<u8>) {
    let mut a = depositing(b);
    a.extend([AccountMeta::new_readonly(sealed::alice().pubkey(), true), by(b.payer.pubkey())]);
    (a, [&[POST][..], &9u64.to_le_bytes(), &[44; 32], message].concat())
}
pub fn message(b: &Both, rest: &[u8]) -> Vec<u8> {
    [&[2, 0, 0, 3][..], sealed::alice().pubkey().as_ref(), b.payer.pubkey().as_ref(), &[9; 32], rest].concat()
}

#[test]
fn a_message_is_its_signers() {
    for n in [0, 1, 31, 32, 200, 600] {
        let mut b = opened(&Terms::new());
        b.put(sealed::alice().pubkey(), SYSTEM, 1_000_000, vec![]);
        let m = message(&b, &vec![7; n]);
        let (a, d) = calling(&b, &m);
        b.send(&[], a.clone(), d.clone(), &[&sealed::alice()]).unwrap();
        let r = b.get(&sealed::entry(&b, 0)).data;
        assert_eq!((word(&r, D_KIND), &r[DEPOSIT_LEN..], &r[D_TO..D_TO + 32]), (CALL, &m[..], sealed::alice().pubkey().as_ref()));
        let mut a = a;
        a[2] = rw(sealed::entry(&b, 1));
        a[4].is_signer = false;
        assert_eq!(b.send(&[], a.clone(), d.clone(), &[]), Err(Some(547)));
        a.swap(4, 5);
        assert_eq!(b.send(&[], a.clone(), d.clone(), &[]), Err(Some(548)));
        a.pop();
        assert_eq!(b.send(&[], a, d, &[]), Err(Some(546)));
    }
}

pub fn claiming(b: &Both, batch: Address, whom: Address) -> Vec<AccountMeta> {
    vec![rw(b.vault), rw(batch), rw(whom), rw(b.payer.pubkey())]
}

#[test]
fn an_exit_is_paid_once_and_to_whom_it_names() {
    let exit = |to: &[u8], n, kind| Crossing { to: dg(to), n, kind, data: [3, 0, 0, 0] };
    for (index, kind) in [(0, 0), (2, BACK), (255, 0)] {
        let mut b = Both::new();
        let x = exit(who(7).as_ref(), 4_000_000, kind);
        let (batch, claim) = crossing::settled(&mut b, &x, index, 5_000_000);
        let (a, d) = (claiming(&b, batch, who(7)), [&[CLAIM][..], &claim].concat());
        let elsewhere = claiming(&b, batch, who(8));
        assert_eq!(b.send(&[], elsewhere, d.clone(), &[]), Err(Some(566)));
        b.send(&[], a.clone(), d.clone(), &[]).unwrap();
        assert_eq!((b.get(&who(7)).lamports, of_vault(&b, V_CLAIMED), word(&b.get(&batch).data, B_LEFT)), (4_000_000, 4_000_000, 1_000_000));
        assert_eq!(b.send(&[], a, d, &[]), Err(Some(275)));
        // The last one closes the record.
        let (batch, claim) = crossing::settled(&mut b, &x, index, 4_000_000);
        let a = claiming(&b, batch, who(7));
        b.send(&[], a, [&[CLAIM][..], &claim].concat(), &[]).unwrap();
        assert_eq!(b.get(&batch).lamports, 0);
    }
    // To who settled the batch.
    let mut b = Both::new();
    let (batch, claim) = crossing::settled(&mut b, &exit(&SETTLER, 4_000_000, 0), 1, 5_000_000);
    let mut r = b.get(&batch);
    r.data[B_SETTLER..B_PAYER].fill(7);
    b.put(batch, PROGRAM, r.lamports, r.data);
    let d = [&[CLAIM][..], &claim].concat();
    let (a, other) = (claiming(&b, batch, who(7)), claiming(&b, batch, who(8)));
    assert_eq!(b.send(&[], other, d.clone(), &[]), Err(Some(566)));
    b.send(&[], a, d, &[]).unwrap();
    // Another kind, and a departure given back.
    for (kind, check) in [(CALL, 564), (ACCOUNT, 564)] {
        let (batch, claim) = crossing::settled(&mut b, &exit(who(7).as_ref(), 4_000_000, kind), 1, 5_000_000);
        let a = claiming(&b, batch, who(7));
        assert_eq!(b.send(&[], a, [&[CLAIM][..], &claim].concat(), &[]), Err(Some(check)));
    }
    let mut b = crossing::gone();
    let shell = crossing::shell();
    let (batch, claim) = crossing::settled(&mut b, &Crossing::given_back(dg(shell.as_ref()), crossing::LAMPORTS, 0), 1, crossing::LAMPORTS);
    let a = claiming(&b, batch, shell);
    assert_eq!(b.send(&[], a, [&[CLAIM][..], &claim].concat(), &[]), Err(Some(565)));
}

pub fn freeze(b: &mut Both) -> Sent {
    let a = vec![rw(b.vault)];
    b.send(&[], a, vec![WIND_OUT], &[])
}

/// The data of an account's escape, whose lamports are `n`, from a state that the vault is made to have.
pub fn leaving(b: &mut Both, whom: Address, tag: u64, n: u64) -> (Vec<AccountMeta>, Vec<u8>) {
    leaving_as(b, whom, [2; 4], tag, n)
}
/// The same of an account whose data have the digest `is`.
fn leaving_as(b: &mut Both, whom: Address, is: [u64; 4], tag: u64, n: u64) -> (Vec<AccountMeta>, Vec<u8>) {
    let key = dg(whom.as_ref());
    let (state, opening) = crossing::state_of(1, &[[key, is, [tag, n, 0, 0], ZERO, ZERO, ZERO]]);
    b.vault_put(V_STATE, &state);
    let paid = at(&[ESCAPE_SEED, b.vault.as_ref(), whom.as_ref()]);
    (vec![by(b.payer.pubkey()), rw(b.vault), rw(paid), rw(whom), ro(SYSTEM)], [&[ESCAPE, 0][..], &opening[0]].concat())
}

#[test]
fn an_abandoned_vault_gives_everything_back() {
    let mut b = opened(&Terms::new());
    for (whose, back) in [(1, None), (2, Some(who(3))), (4, None)] {
        deposit(&mut b, 5_000_000, who(whose), back).unwrap();
    }
    // As if a batch had taken the first.
    b.vault_put(V_INBOX, &1u64.to_le_bytes());
    b.vault_put(V_TAKEN, &5_000_000u64.to_le_bytes());
    let back = |b: &Both, i, whom| vec![rw(b.vault), rw(sealed::entry(b, i)), rw(whom), rw(b.payer.pubkey())];
    let a = back(&b, 1, who(3));
    assert_eq!(b.send(&[], a.clone(), vec![RECLAIM], &[]), Err(Some(14)));
    b.clock(600, 1_000);
    assert_eq!(freeze(&mut b), Err(Some(583)));
    b.clock(601, 1_000);
    freeze(&mut b).unwrap();
    assert_eq!(freeze(&mut b), Err(Some(13)));
    assert_eq!(deposit(&mut b, 1, who(1), None), Err(Some(13)));
    let (taken, other) = (back(&b, 0, who(1)), back(&b, 1, who(2)));
    assert_eq!(b.send(&[], taken, vec![RECLAIM], &[]), Err(Some(592)));
    assert_eq!(b.send(&[], other, vec![RECLAIM], &[]), Err(Some(593)));
    b.send(&[], a.clone(), vec![RECLAIM], &[]).unwrap();
    assert!(b.send(&[], a, vec![RECLAIM], &[]).is_err());
    assert_eq!((b.get(&who(3)).lamports, of_vault(&b, V_RECLAIMED)), (5_000_000, 5_000_000));
    // The record of the one that was taken goes too.
    let close = |b: &Both, i| vec![rw(b.vault), rw(sealed::entry(b, i)), rw(b.payer.pubkey())];
    let (first, third) = (close(&b, 0), close(&b, 2));
    assert_eq!(b.send(&[], third, vec![DEPOSIT_CLOSE], &[]), Err(Some(557)));
    b.send(&[], first, vec![DEPOSIT_CLOSE], &[]).unwrap();
    // The accounts of the last state.
    for (tag, n, check) in [(0, 5, 607), (4, 5, 607), (1, 0, 608), (1, 1 << 62, 608), (1, 5_000_001, 311)] {
        let (a, d) = leaving(&mut b, who(1), tag, n);
        assert_eq!(b.send(&[], a, d, &[]), Err(Some(check)));
    }
    let (a, d) = leaving(&mut b, who(1), 1, 4_000_000);
    let mut to_another = a.clone();
    to_another[3] = rw(who(9));
    assert_eq!(b.send(&[], to_another, d.clone(), &[]), Err(Some(610)));
    for at in [2, 40, 70, 100, 300, 1313] {
        let mut d = d.clone();
        d[at] ^= 1;
        assert!(b.send(&[], a.clone(), d, &[]).is_err());
    }
    b.send(&[], a.clone(), d.clone(), &[]).unwrap();
    assert_eq!((b.get(&who(1)).lamports, of_vault(&b, V_ESCAPED)), (4_000_000, 4_000_000));
    assert_eq!(b.send(&[], a, d, &[]), Err(Some(352)));
    // One with data went home for whoever asked. Lamports alone may wait for a key whose address nobody signs for, so the address signs for them: nobody else does, and one word of the digest off is not that one.
    let mine = Keypair::new_from_array([33; 32]);
    let mut nearly = EMPTY_DATA;
    nearly[3] ^= 1;
    let (a, d) = leaving_as(&mut b, mine.pubkey(), EMPTY_DATA, 1, 900_000);
    assert_eq!(b.send(&[], a.clone(), d.clone(), &[]), Err(Some(614)));
    assert_eq!((b.get(&mine.pubkey()).lamports, of_vault(&b, V_ESCAPED)), (0, 4_000_000));
    let mut signed = a;
    signed[3].is_signer = true;
    b.send(&[], signed.clone(), d.clone(), &[&mine]).unwrap();
    assert_eq!((b.get(&mine.pubkey()).lamports, of_vault(&b, V_ESCAPED)), (900_000, 4_900_000));
    assert_eq!(b.send(&[], signed, d, &[&mine]), Err(Some(352)));
    let (a, d) = leaving_as(&mut b, who(5), nearly, 1, 90_000);
    b.put(who(5), SYSTEM, 1_000_000, vec![]);
    b.send(&[], a, d, &[]).unwrap();
}

/// The committee's successor, signed for.
pub fn handing(b: &Both, by: &[&Keypair], f: impl FnOnce(&mut Handoff)) -> (Instruction, Vec<AccountMeta>, Vec<u8>) {
    let v = b.get(&b.vault).data;
    let was = Handoff::from_body(*b.vault.as_array(), v[V_COMMITTEE..V_STATE].try_into().unwrap());
    let mut next = Handoff { epoch: was.epoch + 1, prev_entry: was.digest(&H), prev_closing_batch: v[V_LAST_BATCH..V_SEQ].try_into().unwrap(), members_root: [5; 32], committee_size: 7, fault_bound: 2, quorum: 5, ..was };
    f(&mut next);
    let data = [&[HANDOFF][..], &next.body(), &[1], &sealed::keys(&members())].concat();
    (sealed::signed(by, &next.to_bytes()), vec![rw(b.vault), ro(sealed::INSTRUCTIONS)], data)
}

#[test]
fn a_committee_names_the_next() {
    let [p, q, r, s] = members();
    let no: [(fn(&mut Handoff), u64); 5] = [(|n| n.epoch += 1, 572), (|n| n.prev_entry[0] ^= 1, 573), (|n| n.prev_closing_batch[0] ^= 1, 574), (|n| n.quorum = 4, 575), (|n| (n.committee_size, n.quorum) = (65, 60), 575)];
    for (f, check) in no {
        let mut b = opened(&Terms::new());
        let (i, a, d) = handing(&b, &[&p, &q, &r], f);
        assert_eq!(b.send(&[i], a, d, &[]), Err(Some(check)));
    }
    let mut b = opened(&Terms::new());
    let (i, a, d) = handing(&b, &[&p, &q], |_| {});
    assert_eq!(b.send(&[i], a, d, &[]), Err(Some(131)));
    let (i, a, d) = handing(&b, &[&p, &q, &q], |_| {});
    assert_eq!(b.send(&[i], a, d, &[]), Err(Some(131)));
    let (i, a, d) = handing(&b, &[&p, &q, &sealed::alice()], |_| {});
    assert_eq!(b.send(&[i], a, d, &[]), Err(Some(130)));
    let (i, a, d) = handing(&b, &[&s, &q, &p], |_| {});
    b.send(&[i], a, d, &[]).unwrap();
    assert_eq!((of_vault(&b, V_COMMITTEE), carried(&ZERO, &ZERO) == ZERO), (1, false));
}
