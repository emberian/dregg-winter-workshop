// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches settled by a check (Lean `SolanaLift.Vault.Settle`): in a vault of a committee, of the stakers, and of entries alone.
//!
//! The checks here are laid out finished ([`finished`]), so what is told to one and settled by it is compared with the Rust program that is deployed. `TAKE`, which makes a check of what the
//! program of a last proof says, is an instruction only of the Rust program built with the feature `last-proof`: `a_last_proofs_word_*` and `lifecycle` need that build, and nothing else does.
use super::life::*;
use super::*;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::finality::certified;
use dsig_solana_wire::ledger_run::{BACK, CALL, Crossing, Dg, ZERO, bytes, carried, chain_from, push_exit, root_of_exits, wide};
use dsig_solana_wire::samasika::{Tip, V_FINAL, V_TIP, tip};
use dsig_solana_wire::semvm::last_proof::{self as last, CHECK_WORDS, CHECKED, PROOF_MAGIC, S_NAME, S_OPENER, S_STATEMENT, S_WORK, TAKE};
use dsig_solana_wire::semvm::settle::{DEPOSIT as IN, EXIT as OUT, name};

pub const CHECKER: Address = Address::new_from_array([0xA5; 32]);
pub const CIRCUIT: [u8; 32] = [0x5C; 32];
pub const SAID: Address = Address::new_from_array([0xA6; 32]);
pub const CHECK: Address = Address::new_from_array([0xA7; 32]);
const INSTANCE: Dg = [21, 22, 23, 24];

/// What a batch did.
#[derive(Clone)]
pub struct Batch {
    pub pre: Dg,
    pub post: Dg,
    pub acts: u64,
    pub claims: Dg,
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

impl Batch {
    pub fn statement(&self) -> [u64; last::WORDS] {
        let digest = |tag, l: &[Crossing]| chain_from(ZERO, &l.iter().flat_map(|c| c.blocks(tag)).collect::<Vec<_>>());
        [&[0, 0, 0, 1 << 32][..], &self.pre, &[7, 1 << 20, 0], &self.post, &INSTANCE, &[self.acts], &self.claims, &digest(1, &self.deposits), &digest(2, &self.exits), &[0; 7]].concat().try_into().unwrap()
    }
}

pub fn key(circuit: &[u8; 32]) -> [u8; 32] {
    let b = Batch { pre: ZERO, post: ZERO, acts: 0, claims: ZERO, deposits: vec![], exits: vec![] };
    last::key(&H, CHECKER.as_array(), circuit, b.statement()[..32].try_into().unwrap())
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Committee,
    Stakers,
    Entries,
}

/// A vault that settles by the checks of `circuit`, or by another key as well.
pub fn vault(kind: Kind, circuit: &[u8; 32]) -> Both {
    let mut t = Terms::new();
    t.execution = name(&H, &INSTANCE, &[[4; 32], key(circuit)].concat());
    t.state = wide(&[0x5151; 4]);
    match kind {
        Kind::Committee => {}
        Kind::Stakers => t.body = [0; HANDOFF_BODY],
        Kind::Entries => t.queue.entries = true,
    }
    opened(&t)
}

pub fn entry(n: u64, back: Address) -> Crossing {
    Crossing { to: dg(back.as_ref()), n, kind: 0, data: carried(&dg(back.as_ref()), &ZERO) }
}

/// Three deposits, and a batch of the first two that pays two exits, one to whoever carried its check.
pub fn paid_in(b: &mut Both) -> Batch {
    for (n, k) in [(5_000_000, 1), (3_000_000, 2), (2_000_000, 3)] {
        deposit(b, n, who(k), None).unwrap();
    }
    Batch {
        pre: [0x5151; 4], post: [0x6161; 4], acts: 2, claims: ZERO, deposits: vec![entry(5_000_000, who(1)), entry(3_000_000, who(2))],
        exits: vec![Crossing::value(dg(who(1).as_ref()), 1_000_000), Crossing::value(dg(&SETTLER), 500_000)],
    }
}

/// The other program's account after all its calls.
pub fn said(b: &mut Both, of: &Batch) {
    let mut s = vec![0; S_WORK + 40];
    s[..8].copy_from_slice(&CHECKED.to_le_bytes());
    s[S_NAME..S_NAME + 32].copy_from_slice(&CIRCUIT);
    s[S_OPENER..S_STATEMENT].copy_from_slice(b.payer.pubkey().as_ref());
    of.statement().iter().zip(s[S_STATEMENT..].chunks_exact_mut(8)).for_each(|(w, c)| c.copy_from_slice(&w.to_le_bytes()));
    b.put(SAID, CHECKER, 10_000_000, s);
    b.put(CHECK, PROGRAM, 10_000_000, vec![0; 8 * CHECK_WORDS]);
}

/// The check that a finished run on `SAID` leaves, in both programs' accounts.
pub fn finished(b: &mut Both) {
    let (state, mut check) = (b.get(&SAID).data, [0; CHECK_WORDS]);
    last::take(&H, CHECKER.as_array(), &state, b.payer.pubkey().as_array(), &mut check).expect("a statement that was checked");
    b.put(CHECK, PROGRAM, 10_000_000, check.iter().flat_map(|w| w.to_le_bytes()).collect());
}

pub fn take(b: &mut Both) -> Sent {
    take_of(b, SAID)
}
pub fn take_of(b: &mut Both, said: Address) -> Sent {
    let a = vec![by(b.payer.pubkey()), ro(said), rw(CHECK)];
    b.send(&[], a, vec![TAKE], &[])
}
pub fn on_check(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), ro(b.vault), rw(CHECK)]
}
pub fn flat(kind: u8, l: &[Crossing]) -> Vec<u8> {
    let words = l.iter().flat_map(|c| [&c.to[..], &[c.n, c.kind], &c.data].concat());
    [CHECK_FLOWS, kind].into_iter().chain(words.flat_map(u64::to_le_bytes)).collect()
}
pub fn keys(circuit: &[u8; 32]) -> Vec<u8> {
    [&[CHECK_SETTLE][..], &[4; 32], &key(circuit)].concat()
}
/// Told in several calls, and the vault's.
pub fn told(b: &mut Both, of: &Batch, circuit: &[u8; 32]) -> Sent {
    let a = on_check(b);
    let (first, rest) = of.deposits.split_at(1.min(of.deposits.len()));
    for d in [flat(IN, first), flat(IN, rest), flat(OUT, &of.exits)] {
        b.send(&[], a.clone(), d, &[])?;
    }
    b.send(&[], a, keys(circuit), &[])
}

pub fn header(b: &Both, of: &Batch) -> Header {
    let v = b.get(&b.vault).data;
    let (seq, inbox) = (word(&v, V_SEQ), word(&v, V_INBOX) + of.deposits.len() as u64);
    let inbox_chain = if of.deposits.is_empty() { v[V_INBOX_CHAIN..V_TAKEN].to_vec() } else { b.get(&sealed::entry(b, inbox - 1)).data[D_CHAIN..D_SUM].to_vec() };
    let (mut frontier, mut n) = ([[0; 32]; EXIT_DEPTH + 1], 0);
    for x in &of.exits {
        push_exit(&H, &mut frontier, &mut n, |i| exit_leaf(&H, b.vault.as_array(), seq, i, x)).unwrap();
    }
    let was = tip(&v);
    Header {
        instance: *b.vault.as_array(), epoch: word(&v, V_COMMITTEE), seq, prev_state: v[V_STATE..V_LAST_BATCH].try_into().unwrap(), post_state: wide(&of.post), zoda: [0; 144], inbox,
        inbox_chain: inbox_chain.try_into().unwrap(), exits_root: root_of_exits(&H, &frontier, n as usize), exits_total: of.exits.iter().map(|x| x.n).sum(),
        tip: if v[V_ENTRIES] == 1 { was } else { was.block(was.slot + 3).unwrap().block(was.slot + 9).unwrap() },
        trail: v[V_LAST_BATCH..V_SEQ].try_into().unwrap(),
    }
}

/// The record that a settlement makes is at the number that the vault has for its next batch.
pub fn settling(b: &Both, h: &Header) -> Vec<AccountMeta> {
    let batch = at(&[BATCH_SEED, b.vault.as_ref(), &of_vault(b, V_SEQ).to_le_bytes()]);
    let last = sealed::entry(b, h.inbox.saturating_sub(1));
    vec![by(b.payer.pubkey()), rw(b.vault), rw(batch), ro(last), ro(sealed::entry(b, h.inbox)), ro(sealed::INSTRUCTIONS), ro(SYSTEM), ro(CHECK)]
}

/// The settlement as the vault asks for it, with the certificate its kind has.
pub fn settlement(b: &mut Both, h: &Header) -> (Vec<Instruction>, Vec<AccountMeta>, Vec<u8>) {
    let v = b.get(&b.vault).data;
    let head = [&[SETTLE][..], &h.to_bytes()].concat();
    let a = settling(b, h);
    if v[V_ENTRIES] == 1 {
        return (vec![], a, head);
    }
    if of_stakers(&v) {
        // The stakers certified it: the vault has that where its digest will go.
        let block = [0x2B; 32];
        b.vault_put(V_FINAL, &(h.seq + 1).to_le_bytes());
        b.vault_put(settled_at(h.seq), &certified(&H, &block, &h.digest(&H)));
        return (vec![], a, [&head[..], &block].concat());
    }
    let [p, q, r, _] = members();
    (vec![sealed::signed(&[&p, &q, &r], &cert_message(&h.digest(&H)))], a, [&head[..], &[1], &sealed::keys(&members())].concat())
}
pub fn settle(b: &mut Both, h: &Header) -> Sent {
    settle_after(b, h, &[])
}
/// With the digests of the batches before the header's that have not settled.
pub fn settle_after(b: &mut Both, h: &Header, between: &[[u8; 32]]) -> Sent {
    let (before, a, d) = settlement(b, h);
    b.send(&before, a, [&d[..], between.as_flattened()].concat(), &[])
}
/// The check is of `n` batches: the digests of those before the last, and the last one's header, which says nothing true of what the check compares by itself.
pub fn together(b: &Both, of: &Batch, n: u8) -> (Header, Vec<[u8; 32]>) {
    let between: Vec<[u8; 32]> = (1..n).map(|i| [0xD0 ^ i; 32]).collect();
    let h = header(b, of);
    let named = between.iter().fold(h.trail, |t, d| trail(&H, &t, d));
    (Header { seq: h.seq + between.len() as u64, trail: named, prev_state: [0x77; 50], exits_total: 1, exits_root: [0x99; 32], ..h }, between)
}

/// A vault with its deposits, and a check of the batch that is told and the vault's.
pub fn checked(kind: Kind) -> (Both, Batch) {
    checked_from(kind, 0)
}
/// The same, where the vault's next batch has the number `seq`.
pub fn checked_from(kind: Kind, seq: u64) -> (Both, Batch) {
    let mut b = vault(kind, &CIRCUIT);
    b.clock(200, 1_000);
    b.vault_put(V_SEQ, &seq.to_le_bytes());
    let of = paid_in(&mut b);
    said(&mut b, &of);
    finished(&mut b);
    told(&mut b, &of, &CIRCUIT).unwrap();
    (b, of)
}

#[test]
fn a_batch_settles_by_its_check() {
    for kind in [Kind::Committee, Kind::Stakers, Kind::Entries] {
        println!("{kind:?}");
        let (mut b, of) = checked(kind);
        let h = header(&b, &of);
        settle(&mut b, &h).unwrap();
        let v = b.get(&b.vault).data;
        assert_eq!((&v[V_STATE..V_LAST_BATCH], word(&v, V_SEQ), word(&v, V_INBOX), word(&v, V_TAKEN), word(&v, V_EXITED), tip(&v)), (&wide(&of.post)[..], 1, 2, 8_000_000, 1_500_000, h.tip));
        assert_eq!(settled_digest(&v, 0), Some(h.digest(&H)));
        assert_eq!(v[V_LAST_BATCH..V_SEQ], trail(&H, &[0; 32], &h.digest(&H)));
        // Its exits: to whom they name, and to who carried the check.
        let batch = at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
        let r = b.get(&batch).data;
        assert_eq!((&r[B_SETTLER..B_PAYER], word(&r, B_LEFT)), (b.payer.pubkey().as_ref(), 1_500_000));
        // The same check again.
        assert_eq!(settle(&mut b, &h), Err(Some(492)));
        // The next takes nothing in and pays nothing: it leaves no record.
        if kind != Kind::Entries {
            let next = Batch { pre: of.post, post: [0x7171; 4], acts: 1, claims: ZERO, deposits: vec![], exits: vec![] };
            said(&mut b, &next);
            finished(&mut b);
            told(&mut b, &next, &CIRCUIT).unwrap();
            let h = header(&b, &next);
            settle(&mut b, &h).unwrap();
            assert_eq!(b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &1u64.to_le_bytes()])).lamports, 0);
        }
        let payer = b.payer.pubkey();
        b.send(&[], vec![by(payer), rw(CHECK)], vec![CHECK_CLOSE], &[]).unwrap();
        assert_eq!(b.get(&CHECK).lamports, 0);
    }
}

#[test]
fn a_header_is_the_checks() {
    let no: [(&str, fn(&mut Header), u64); 13] = [
        ("another vault", |h| h.instance[0] ^= 1, 490), ("another epoch", |h| h.epoch = 1, 491), ("a batch far from the next", |h| h.seq = 64, 492), ("another state before", |h| h.prev_state[0] ^= 1, 493),
        ("other batches before it", |h| h.trail[0] ^= 1, 497),
        ("more entries than were made", |h| h.inbox = 4, 495), ("another state after", |h| h.post_state[0] ^= 1, 476), ("a longer state", |h| h.post_state[40] ^= 1, 476),
        ("another number of entries", |h| h.inbox = 1, 477), ("another chain", |h| h.inbox_chain[0] ^= 1, 477), ("more lamports", |h| h.exits_total += 1, 478), ("other exits", |h| h.exits_root[0] ^= 1, 479),
        ("another tip", |h| h.tip.length += 1, 0),
    ];
    for kind in [Kind::Committee, Kind::Entries] {
        let (mut b, of) = checked(kind);
        let good = header(&b, &of);
        for (what, f, check) in no {
            let mut h = good;
            f(&mut h);
            let check = if check == 0 { if kind == Kind::Entries { 620 } else { 465 } } else { check };
            assert_eq!(settle(&mut b, &h), Err(Some(check)), "{kind:?}: {what}");
        }
        // Published data is nobody's to name in a vault of entries alone.
        if kind == Kind::Entries {
            assert_eq!(settle(&mut b, &Header { zoda: [1; 144], ..good }), Err(Some(636)));
        }
        // The entry left behind has waited too long, or not quite.
        let left = b.get(&sealed::entry(&b, good.inbox)).data;
        let last = word(&left, D_SLOT) + word(&b.get(&b.vault).data, V_WINDOW);
        b.clock(last + 1, 1_000);
        assert_eq!(settle(&mut b, &good), Err(Some(624)));
        b.clock(last, 1_000);
        settle(&mut b, &good).unwrap();
    }
}

/// The digests of the batches that a settlement of three, or of as many as there can be, leaves in the history: also where that goes round.
#[test]
fn batches_settle_together() {
    for (kind, first, n) in [(Kind::Committee, 0, 3), (Kind::Stakers, 0, 3), (Kind::Stakers, 254, 3), (Kind::Committee, 200, MOST_AT_ONCE as u8)] {
        println!("{kind:?}: {n} from {first}");
        let (mut b, of) = checked_from(kind, first);
        let (h, between) = together(&b, &of, n);
        let was = b.get(&b.vault).data;
        let batch = at(&[BATCH_SEED, b.vault.as_ref(), &first.to_le_bytes()]);
        settle_after(&mut b, &h, &between).unwrap();
        let v = b.get(&b.vault).data;
        let all: Vec<[u8; 32]> = between.iter().copied().chain([h.digest(&H)]).collect();
        assert_eq!((&v[V_STATE..V_LAST_BATCH], word(&v, V_SEQ), word(&v, V_INBOX), word(&v, V_TAKEN), word(&v, V_EXITED)), (&wide(&of.post)[..], first + n as u64, 2, 8_000_000, 1_500_000));
        assert_eq!(v[V_LAST_BATCH..V_SEQ], all.iter().fold([0; 32], |t, d| trail(&H, &t, d)));
        for i in 0..HISTORY as u64 {
            let at = settled_at(first + i);
            match all.get(i as usize) {
                Some(d) => assert_eq!((settled_digest(&v, first + i), &v[at..at + 32]), (Some(*d), &d[..]), "batch {}", first + i),
                None => assert_eq!(v[at..at + 32], was[at..at + 32]),
            }
        }
        // One record, at the first number, of what the check was told; and the exits are claimed out of it, each once, and nothing else is.
        let r = b.get(&batch).data;
        assert_eq!((&r[B_DIGEST..B_EXITS], &r[B_SETTLER..B_PAYER], word(&r, B_LEFT)), (&h.digest(&H)[..], b.payer.pubkey().as_ref(), 1_500_000));
        assert_eq!(b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &h.seq.to_le_bytes()])).lamports, 0);
        let mut more = of.exits.clone();
        more[0].n += 1;
        let untold = [&[CLAIM][..], &lifecycle::claim_of(&b, first, &more, 0)].concat();
        let a = claiming(&b, batch, who(1));
        assert!(b.send(&[], a, untold, &[]).is_err());
        for (i, whom) in [(0, who(1)), (1, b.payer.pubkey())] {
            let (a, d) = (claiming(&b, batch, whom), [&[CLAIM][..], &lifecycle::claim_of(&b, first, &of.exits, i)].concat());
            b.send(&[], a, d, &[]).unwrap();
        }
        assert_eq!((b.get(&batch).lamports, b.get(&who(1)).lamports), (0, 1_000_000));
        // Neither the same batches again, nor by this check any that come after them.
        assert_eq!(settle_after(&mut b, &h, &between), Err(Some(492)));
        let (next, between) = together(&b, &Batch { deposits: vec![], ..of }, 2);
        assert_eq!(settle_after(&mut b, &next, &between), Err(Some(474)));
    }
}

#[test]
fn which_batches_settle_together() {
    for kind in [Kind::Committee, Kind::Stakers] {
        let (mut b, of) = checked(kind);
        let (h, between) = together(&b, &of, 3);
        let whole = b.get(&b.vault);
        let vault = b.vault;
        let mut no = |h: &Header, between: &[[u8; 32]], check: u64| {
            assert_eq!(settle_after(&mut b, h, between), Err(Some(check)), "{kind:?}: {} of them", between.len());
            b.put(vault, PROGRAM, whole.lamports, whole.data.clone());
        };
        // In another order, another one, one left out; one too many is a longer certificate.
        no(&h, &[between[1], between[0]], 497);
        no(&h, &[between[0], [1; 32]], 497);
        no(&h, &between[..1], 497);
        no(&h, &[between[0], between[1], between[1]], 497);
        no(&Header { seq: 1, ..h }, &between[..1], 497);
        // The state after is the check's, and what the batches took in.
        no(&Header { post_state: [0x62; 50], ..h }, &between, 476);
        no(&Header { inbox: 1, ..h }, &between, 477);
        let (far, between) = together(&b, &of, MOST_AT_ONCE as u8 + 1);
        assert_eq!(settle_after(&mut b, &far, &between), Err(Some(492)));
    }
    // The check of a batch alone has to be of the header's exits.
    let (mut b, of) = checked(Kind::Committee);
    let (h, _) = together(&b, &of, 1);
    let h = Header { prev_state: header(&b, &of).prev_state, ..h };
    assert_eq!(settle(&mut b, &h), Err(Some(478)));

    // Entries alone settles one batch at a time; Lean's vault refuses committee/staker settlement without a step-ledger execution identity (check 638).
    let (mut b, of) = checked(Kind::Entries);
    let (h, between) = together(&b, &of, 3);
    assert_eq!(settle_after(&mut b, &h, &between), Err(Some(635)));
    let (mut b, of) = checked(Kind::Committee);
    b.vault_put(V_EXECUTION, &[0; 32]);
    let (h, between) = together(&b, &of, 3);
    let (before, a, d) = settlement(&mut b, &h);
    assert_eq!(node::send_lean(&mut b, PROGRAM, &before, a[..7].to_vec(), [&d[..], between.as_flattened()].concat(), &[]), Err(Some(638)));
    let h = header(&b, &of);
    let (before, a, d) = settlement(&mut b, &h);
    assert_eq!(node::send_lean(&mut b, PROGRAM, &before, a[..7].to_vec(), d.clone(), &[]), Err(Some(638)));
    assert_eq!(node::send_lean(&mut b, PROGRAM, &before, a, d, &[]), Err(Some(638)));
}

#[test]
fn whose_word_a_batch_has() {
    let (mut b, of) = checked(Kind::Committee);
    let h = header(&b, &of);
    let [p, q, r, s] = members();
    let (_, a, d) = settlement(&mut b, &h);
    let m = cert_message(&h.digest(&H));
    assert_eq!(b.send(&[sealed::signed(&[&p, &q], &m)], a.clone(), d.clone(), &[]), Err(Some(131)));
    assert_eq!(b.send(&[sealed::signed(&[&p, &q, &sealed::alice()], &m)], a.clone(), d.clone(), &[]), Err(Some(130)));
    assert_eq!(b.send(&[sealed::signed(&[&p, &q, &r], &cert_message(&[1; 32]))], a.clone(), d.clone(), &[]), Err(Some(129)));
    assert_eq!(b.send(&[sealed::signed(&[&p, &q, &r], &m)], a[..7].to_vec(), d.clone(), &[]), Err(Some(639)));
    b.send(&[sealed::signed(&[&s, &q, &r], &m)], a, d, &[]).unwrap();

    let (mut b, of) = checked(Kind::Stakers);
    let h = header(&b, &of);
    let (_, a, d) = settlement(&mut b, &h);
    let mut other = d.clone();
    *other.last_mut().unwrap() ^= 1;
    assert_eq!(b.send(&[], a.clone(), other, &[]), Err(Some(482)));
    b.vault_put(V_FINAL, &0u64.to_le_bytes());
    assert_eq!(b.send(&[], a.clone(), d.clone(), &[]), Err(Some(481)));
    b.vault_put(V_FINAL, &1u64.to_le_bytes());
    b.send(&[], a, d, &[]).unwrap();
}

/// The program has accounts that are no checks, and their payer writes what is in some of them.
#[test]
fn only_a_check_is_a_check() {
    for kind in [Kind::Committee, Kind::Entries] {
        let (mut b, of) = checked(kind);
        let h = header(&b, &of);
        let mut c = b.get(&CHECK);
        c.data[..8].copy_from_slice(PROOF_MAGIC);
        b.put(CHECK, PROGRAM, c.lamports, c.data.clone());
        assert_eq!(settle(&mut b, &h), Err(Some(471)));
        c.data[..8].copy_from_slice(&dsig_solana_wire::semvm::machine::CHECK_MAGIC.to_le_bytes());
        b.put(CHECK, CHECKER, c.lamports, c.data);
        assert_eq!(settle(&mut b, &h), Err(Some(470)));
    }
}

#[test]
fn a_last_proofs_word_is_taken() {
    let mut b = vault(Kind::Entries, &CIRCUIT);
    let of = paid_in(&mut b);
    said(&mut b, &of);
    let whole = b.get(&SAID);
    let mut with = |at: usize, x: u8| {
        let mut s = whole.data.clone();
        s[at] ^= x;
        b.put(SAID, CHECKER, whole.lamports, s);
        take(&mut b)
    };
    // Not all its calls, another's, a statement of more words.
    assert_eq!([with(0, 3), with(S_OPENER, 1), with(S_STATEMENT + 8 * 32, 1)], [Err(Some(415)), Err(Some(416)), Err(Some(417))]);
    for (len, first, check) in [(8 * CHECK_WORDS - 8, 0, 418), (8 * CHECK_WORDS + 8, 0, 418), (8 * CHECK_WORDS, 1, 419)] {
        said(&mut b, &of);
        let mut c = vec![0; len];
        c[len - 1] = first;
        b.put(CHECK, PROGRAM, 10_000_000, c);
        assert_eq!(take(&mut b), Err(Some(check)));
    }
    // What it leaves is what the other tests lay out.
    said(&mut b, &of);
    take(&mut b).unwrap();
    let taken = b.get(&CHECK).data;
    finished(&mut b);
    assert_eq!(taken, b.get(&CHECK).data);
}

#[test]
fn a_check_is_told_and_the_vaults() {
    let mut b = vault(Kind::Entries, &CIRCUIT);
    let of = paid_in(&mut b);
    said(&mut b, &of);
    let whole = b.get(&SAID);
    let a = on_check(&b);
    let fresh = |b: &mut Both, of: &Batch| {
        said(b, of);
        finished(b);
    };
    // Flows that are not the statement's, left out, or of too many lamports.
    fresh(&mut b, &of);
    assert_eq!(b.send(&[], a.clone(), keys(&CIRCUIT), &[]), Err(Some(442)));
    b.send(&[], a.clone(), flat(IN, &of.deposits), &[]).unwrap();
    assert_eq!(b.send(&[], a.clone(), keys(&CIRCUIT), &[]), Err(Some(444)));
    assert_eq!(b.send(&[], a.clone(), flat(OUT, &[Crossing::value([1; 4], 1 << 62)]), &[]), Err(Some(420)));
    assert_eq!(b.send(&[], a.clone(), flat(3, &[]), &[]), Err(Some(435)));
    assert_eq!(b.send(&[], a.clone(), flat(OUT, &of.exits)[..100].to_vec(), &[]), Err(Some(436)));
    b.send(&[], a.clone(), flat(OUT, &of.exits), &[]).unwrap();
    // A key the vault does not name, and the vault's keys in another order.
    assert_eq!(b.send(&[], a.clone(), [&[CHECK_SETTLE][..], &[4; 64]].concat(), &[]), Err(Some(447)));
    assert_eq!(b.send(&[], a.clone(), [&[CHECK_SETTLE][..], &key(&CIRCUIT), &[4; 32]].concat(), &[]), Err(Some(448)));
    assert_eq!(b.send(&[], a.clone(), vec![CHECK_SETTLE], &[]), Err(Some(447)));
    b.send(&[], a.clone(), keys(&CIRCUIT), &[]).unwrap();
    assert_eq!(b.send(&[], a.clone(), keys(&CIRCUIT), &[]), Err(Some(441)));
    // Claims that nobody shows, a run that ended badly, more actions than its entries come to.
    for (f, check) in [((|x| x.claims = [1; 4]) as fn(&mut Batch), 445), (|x| x.acts = 3, 0)] {
        let mut of = of.clone();
        f(&mut of);
        fresh(&mut b, &of);
        let r = told(&mut b, &of, &CIRCUIT);
        if check != 0 {
            assert_eq!(r, Err(Some(check)));
        } else {
            let h = header(&b, &of);
            assert_eq!(settle(&mut b, &h), Err(Some(637)));
        }
    }
    let mut s = whole.data.clone();
    s[S_STATEMENT + 80] = 1;
    b.put(SAID, CHECKER, whole.lamports, s);
    finished(&mut b);
    assert_eq!(told(&mut b, &of, &CIRCUIT), Err(Some(447)));
}

/// A batch that leaves claims settles beside an account of this program that has the same claims of the same vault and ledger, and beside nothing else; and one of claims that somebody chose is not of the
/// queue's entries alone.
#[test]
fn claims_that_a_batch_leaves() {
    use dsig_solana_wire::claim_run::{HEAD, MAGIC, MESSAGE, split};
    const CLAIMS: Address = Address::new_from_array([0xA8; 32]);
    let shown = |b: &Both, foreign: u64, f: &dyn Fn(&mut dsig_solana_wire::claim_run::Head)| {
        let mut w = vec![0u64; (HEAD + MESSAGE) / 8];
        // SAFETY: words are bytes.
        let h = split(unsafe { core::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }).unwrap().0;
        (h.magic, h.vault, h.inst, h.claims, h.count, h.foreign) = (MAGIC, dg(b.vault.as_ref()), INSTANCE, [1, 2, 3, 4], 2, foreign);
        f(h);
        w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()
    };
    let mut b = vault(Kind::Committee, &CIRCUIT);
    let of = Batch { claims: [1, 2, 3, 4], ..paid_in(&mut b) };
    let mut a = on_check(&b);
    a.push(ro(CLAIMS));
    let mut settles = |b: &mut Both, owner: Address, data: Vec<u8>| {
        said(b, &of);
        finished(b);
        let on = on_check(b);
        for d in [flat(IN, &of.deposits), flat(OUT, &of.exits)] {
            b.send(&[], on.clone(), d, &[]).unwrap();
        }
        b.put(CLAIMS, owner, 10_000_000, data);
        b.send(&[], a.clone(), keys(&CIRCUIT), &[])
    };
    for foreign in [0, 1] {
        let data = shown(&b, foreign, &|_| ());
        settles(&mut b, PROGRAM, data).unwrap();
        let check = b.get(&CHECK).data;
        let entries = dsig_solana_wire::semvm::settle::settled(&check.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect::<Vec<_>>()).unwrap().entries;
        assert_eq!(entries, 1 - foreign);
    }
    // Another program's, even one that the vault names among its keys; and each word that says whose claims they are, and which.
    let data = shown(&b, 0, &|_| ());
    assert_eq!(settles(&mut b, Address::new_from_array([4; 32]), data), Err(Some(454)));
    let wrong: [(&dyn Fn(&mut dsig_solana_wire::claim_run::Head), u64); 6] =
        [(&|h| h.magic += 1, 453), (&|h| h.phase = 1, 455), (&|h| h.count = 0, 456), (&|h| h.vault[3] ^= 1, 457), (&|h| h.inst[0] ^= 1, 458), (&|h| h.claims[2] ^= 1, 459)];
    for (f, check) in wrong {
        let data = shown(&b, 0, f);
        assert_eq!(settles(&mut b, PROGRAM, data), Err(Some(check)));
    }
}

/// Calls, of which some go back right after their entry, and as many exits as a batch may have.
#[test]
fn flows_of_every_kind() {
    let call = |n: u64| Crossing { kind: CALL, ..entry(n, who(1)) };
    let back = |n: u64, i: u64| Crossing::given_back(dg(who(1).as_ref()), n, i);
    let mut b = vault(Kind::Entries, &CIRCUIT);
    let a = on_check(&b);
    for order in [&[(IN, call(5)), (OUT, back(5, 0)), (IN, entry(6, who(2))), (OUT, back(6, 1))][..], &[(IN, call(5)), (IN, call(6)), (OUT, back(5, 0))], &[(OUT, back(5, 0)), (IN, call(5))],
        &[(IN, call(5)), (OUT, back(5, 0)), (OUT, back(5, 0)), (OUT, back(5, 0))]]
    {
        let of = |tag| order.iter().filter(|x| x.0 == tag).map(|x| x.1).collect::<Vec<_>>();
        for acts in 0..4 {
            said(&mut b, &Batch { pre: ZERO, post: ZERO, acts, claims: ZERO, deposits: of(IN), exits: of(OUT) });
            finished(&mut b);
            order.iter().for_each(|(tag, x)| drop(b.send(&[], a.clone(), flat(*tag, &[*x]), &[]).unwrap()));
            b.send(&[], a.clone(), keys(&CIRCUIT), &[]).unwrap();
        }
    }
    let exits: Vec<Crossing> = (0..257).map(|i| Crossing::value([i; 4], i)).collect();
    for n in [1, 2, 3, 7, 8, 255, 256] {
        let of = Batch { pre: [0x5151; 4], post: ZERO, acts: 0, claims: ZERO, deposits: vec![], exits: exits[..n].to_vec() };
        said(&mut b, &of);
        finished(&mut b);
        exits[..n].chunks(40).for_each(|l| drop(b.send(&[], a.clone(), flat(OUT, l), &[]).unwrap()));
        if n == 256 {
            assert_eq!(b.send(&[], a.clone(), flat(OUT, &exits[256..]), &[]), Err(Some(421)));
        }
        b.send(&[], a.clone(), keys(&CIRCUIT), &[]).unwrap();
        // The root is the header's: the batch is refused only after it, for it is of no entries.
        let h = header(&b, &of);
        assert_eq!(settle(&mut b, &h), Err(Some(637)));
        assert_eq!(settle(&mut b, &Header { exits_root: [1; 32], ..h }), Err(Some(479)));
    }
    let _ = (BACK, bytes(&ZERO), V_TIP);
}

/// Tips that some blocks lead to, near and far, and one block or slot too many: the two programs agree on each, and on the density that is left.
#[test]
fn tips() {
    let (mut b, of) = checked(Kind::Stakers);
    let h = header(&b, &of);
    b.clock(1 << 40, 1_000);
    b.vault_put(V_WINDOW, &(1u64 << 41).to_le_bytes());
    let whole = b.get(&b.vault);
    let batch = at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
    let mut seed = 5u64;
    let mut below = |n: u64| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % n
    };
    let (mut taken, mut refused, mut whys) = (0, 0, std::collections::BTreeMap::new());
    b.quiet = true;
    for _ in 0..300 {
        let mut from = Tip::GENESIS;
        for _ in 0..below(40) {
            let far = [3, 1 << 14, 6 << 14][below(3) as usize];
            from = from.block(from.slot + 1 + below(far)).unwrap();
        }
        let mut to = from;
        for _ in 0..1 + below(9) {
            let far = [3, 1 << 12, 1 << 14, 3 << 14][below(4) as usize];
            to = to.block(to.slot + 1 + below(far)).unwrap();
        }
        match below(6) {
            0 => to.length += 1,
            1 => to.counts[below(11) as usize] += 1,
            2 => (to.counts[below(11) as usize], to.length) = (below(4) as u16, to.length),
            3 => to.slot = below(to.slot + 1),
            _ => {}
        }
        b.put(b.vault, PROGRAM, whole.lamports, whole.data.clone());
        b.put(batch, SYSTEM, 0, vec![]);
        b.vault_put(V_TIP, &from.to_bytes());
        match settle(&mut b, &Header { tip: to, ..h }) {
            Ok(_) => taken += 1,
            Err(why) => {
                *whys.entry(why).or_insert(0) += 1;
                refused += 1
            }
        }
    }
    assert!(taken > 100 && refused > 60, "{taken} {refused}: {whys:?}");
    println!("tips: {taken} taken, refused by check {whys:?}");
}
