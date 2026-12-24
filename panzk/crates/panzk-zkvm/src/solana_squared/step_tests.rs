// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program against the kernel, item by item.
use std::collections::BTreeMap;

use super::*;
use crate::solana_squared::{Action, Backend, Deposit, Evidence, Exec, Key, Leg, LegStatement, Rules, State, SvmStatement};

/// The asset of the mint at 5.
fn usd() -> u64 {
    asset_of(&r(5))
}

/// Lamports in, which go back to where they were for, and out.
fn put_in(to: Root, n: u64) -> Crossing {
    Crossing { data: carried(&to, &ZERO), ..Crossing::value(to, n) }
}

fn out(to: Root, n: u64) -> Crossing {
    Crossing::value(to, n)
}

fn r(n: u64) -> Root {
    [n, 0, 0, 0]
}

fn keys(n: u8) -> &'static Keys {
    static K: OnceLock<[Keys; 3]> = OnceLock::new();
    &K.get_or_init(|| [1, 2, 3].map(|n| Keys::new([n; 32])))[n as usize]
}

/// Accounts 1 to 3 under three keys, 4 under the first key with a floor, a mint and two Solana accounts.
fn ledger() -> Ledger {
    let mut accounts: Vec<_> = (1..4).map(|n| (r(n), account(&keys(n as u8 - 1).vk(), &r(100)))).collect();
    let floored = VkAccount { vk: wide(&keys(0).vk()), floor: Some(wide(&r(55))), commitment: wide(&r(1)), port: Vec::new(), nonce: 0 };
    accounts.push((r(4), Account::Vk(floored)));
    let sol = |token| Account::Svm { lamports: 0, token, data: wide(&r(9)) };
    accounts.push((r(5), Account::Mint { lamports: 0, asset: usd(), supply: 0, data: wide(&r(8)) }));
    accounts.push((r(6), sol(Some((usd(), 0)))));
    Ledger::genesis(accounts, &[keys(1).vk(), r(77), mint_entry(&r(5))]).unwrap()
}

const INST: Root = [11, 22, 33, 44];

fn signed(b: &Batch, owner: u8, salt: Root, exits: &[Crossing], legs: &[(Root, Root, Moves)], i: usize) -> StepLeg {
    let tx = tx_of(&salt, exits, legs.iter().map(|g| g.0));
    let (key, commitment, moves) = legs[i];
    let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
    let m = b.leg_digest(&tx, &key, &commitment, &moves).unwrap();
    let s = keys(owner).sign(nonce, &m).unwrap();
    assert!(sig_ok(&keys(owner).vk(), nonce, &m, &s));
    StepLeg { key, commitment, moves, auth: Auth::Signed(s) }
}

/// `owner`s of `legs` sign a transaction.
fn transfer(b: &mut Batch, salt: Root, legs: &[(u8, Root, Root, Moves)], exits: Vec<Crossing>, fee: u64) -> Transaction {
    let of: Vec<_> = legs.iter().map(|g| (g.1, g.2, g.3)).collect();
    let legs = (0..legs.len()).map(|i| signed(b, legs[i].0, salt, &exits, &of, i)).collect();
    Transaction { salt, writes: Vec::new(), legs, exits, fee }
}

/// The kernel's verifiers for this test: a leg is a signature the program would read.
struct Sigs;
impl Backend<Option<Signature>> for Sigs {
    fn builtin(&self, _: &SvmStatement, _: &Option<Signature>) -> bool {
        true
    }
    fn bytecode(&self, _: &SvmStatement, _: &Option<Signature>) -> bool {
        true
    }
    fn leg(&self, vk: &Digest, st: &LegStatement, s: &Option<Signature>) -> bool {
        let n = |d: &Digest| narrow(d).unwrap();
        let other = st.deltas.get(1).map_or((0, 0), |d| (d.asset, d.delta as u64));
        let m = chain(&[n(&st.tx), n(&st.key), n(&st.after), [st.deltas[0].delta as u64, other.0, other.1, 0], n(&st.before), n(vk), INST,
            [1, st.nonce, st.slot, 0]]);
        s.as_ref().is_some_and(|s| sig_ok(&n(vk), st.nonce, &m, s))
    }
    fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &Option<Signature>) -> bool {
        true
    }
    fn floor(&self, _: &Digest, _: &Digest, _: Option<&Option<Signature>>) -> bool {
        true
    }
}

/// The book's rules as the kernel's (Lean `BookCfg`): a transaction names the accounts it touches, and a change of
/// key is done under the book's digest of it.
fn with_rules<R>(first: u64, deposits: &[Crossing], txs: &[&Transaction], f: impl FnOnce(&Rules<'_>) -> R) -> R {
    let deposits: Vec<_> = deposits.iter().map(|x| Deposit::value(x.n, wide(&x.to))).collect();
    let touches = |t: &Transaction| t.writes.iter().map(|w| wide(&w.0)).chain(t.legs.iter().map(|g| wide(&g.key))).collect();
    let named: BTreeMap<Digest, Vec<Key>> = txs.iter().map(|t| (wide(&t.digest()), touches(t))).collect();
    f(&Rules {
        bridged: &|a| a == NATIVE,
        asset_of: &|k| Some(asset_of(&narrow(k)?)),
        first,
        deposits: &deposits,
        empty: wide(&EMPTY_DATA),
        place: Some(&|k| place(&narrow(k).unwrap())),
        names: &|tx| named.get(tx).cloned(),
        handover_tx: &|k, n, vk| wide(&chain(&[narrow(k).unwrap(), narrow(vk).unwrap(), [3, n, 0, 0]])),
        home: &|vk, floor, c, n| wide(&home_of(&narrow(vk).unwrap(), floor.map(|f| narrow(f).unwrap()).as_ref(), &narrow(c).unwrap(), n)),
    })
}

fn kernel_of(l: &Ledger) -> State {
    let mut s = State { vault: vec![(NATIVE, l.vault as i128)], fees: l.fees, inbox: l.inbox, slot: l.slot, ..State::default() };
    l.accounts().for_each(|(k, a)| s.accounts.put(wide(k), a.clone()).unwrap());
    [keys(1).vk(), r(77)].iter().for_each(|k| s.registry.put(&wide(k), [1; 32]).unwrap());
    s
}

fn action(t: &Transaction) -> Action<Option<Signature>> {
    use crate::solana_squared::Delta;
    let leg = |g: &StepLeg| {
        let mut deltas = vec![Delta { asset: NATIVE, delta: g.moves.lamports }];
        if g.moves.asset != 0 {
            deltas.push(Delta { asset: g.moves.asset, delta: g.moves.amount });
        }
        let proof = if let Auth::Signed(s) = &g.auth { Some(s.clone()) } else { None };
        Leg { key: wide(&g.key), commitment: wide(&g.commitment), deltas, proof }
    };
    Action::Exec(Exec {
        tx: wide(&t.digest()),
        writes: t.writes.iter().map(|(k, a)| (wide(k), a.clone())).collect(),
        evidence: Some(Evidence::Builtin(None)),
        legs: t.legs.iter().map(leg).collect(),
        exits: t.exits.iter().map(|e| (NATIVE, e.n)).collect(),
        fee: t.fee,
    })
}

/// Run `acts` through the kernel and compare every account and counter with `l`.
fn agrees(from: &Ledger, l: &Ledger, deposits: &[Crossing], txs: &[&Transaction], acts: &[Action<Option<Signature>>]) {
    let s = with_rules(from.inbox, deposits, txs, |cfg| kernel_of(from).apply_all(cfg, &Sigs, acts)).unwrap();
    assert!(s.accounts.iter().eq(kernel_of(l).accounts.iter()), "the kernel leaves the same accounts");
    assert_eq!((s.vault, s.fees, s.inbox, s.slot), (vec![(NATIVE, l.vault as i128)], l.fees, l.inbox, l.slot));
}

/// A deposit, two transfers and an exit under signatures, and a slot.
fn batch(from: &Ledger) -> (Batch, Vec<Transaction>, Vec<Action<Option<Signature>>>) {
    let mut b = Batch::new(INST, from);
    b.deposit(r(1), 1_000).unwrap();
    let a = transfer(&mut b, r(70), &[(0, r(1), r(101), Moves::lamports(-305)), (1, r(2), r(102), Moves::lamports(300))], vec![], 5);
    b.transaction(&a).unwrap();
    b.tick();
    let c = transfer(&mut b, r(71), &[(1, r(2), r(103), Moves::lamports(-250))], vec![out(r(900), 250)], 0);
    b.transaction(&c).unwrap();
    let acts = vec![Action::Deposit, action(&a), Action::Tick, action(&c)];
    (b, vec![a, c], acts)
}

/// What the engine gives a frozen vault for an account of a ledger below is what the vault reads (Lean `Nested`): each ledger's record under the state of the one it is in, and the account's under the state that the
/// last one's account commits to.
#[test]
fn a_frozen_vault_reads_an_account_below() {
    use dsig_solana_wire::claim_run::{Reader, Refused};
    use dsig_solana_wire::crossing::name_along;
    use dsig_solana_wire::wind_out::{Instance, ONE_TIME, SELF, Way, Went};
    let below = batch(&ledger()).0.ledger().clone();
    // The ledger above has it as the account at 1, with 695 held for it.
    let mut b = Batch::new(INST, &ledger());
    b.deposit(r(1), 1_000).unwrap();
    let t = transfer(&mut b, r(70), &[(0, r(1), below.root(), Moves::lamports(-305)), (1, r(2), r(102), Moves::lamports(300))], vec![], 5);
    b.transaction(&t).unwrap();
    let above = b.ledger();
    let read = |data: &[u8], went: &Went| {
        let (mut rd, mut left) = (Reader(data), *went);
        let (mut way, mut last) = (Way::of(&[7; 32], &above.commitment(), above.inbox)?, None);
        for _ in 0..rd.u8()? {
            let inst = way.instance(&mut rd)?;
            (way, last) = (way.down(&inst, &core::mem::take(&mut left), &mut rd)?, Some(inst));
        }
        let e = way.account(&mut rd)?;
        Ok::<_, Refused>((last.unwrap(), e.key, e.vk, e.lamports, rd.0.len(), way.name))
    };
    let one = [(r(1), &below)];
    let name = |way: &[Root]| name_along(&[7; 32], &way.iter().map(|k| *dsig_solana_wire::claim_run::bytes(k)).collect::<Vec<_>>());
    let data = above.escape_below(&one, &r(2), ONE_TIME).unwrap();
    let inst = Instance { key: r(1), commitment: below.root(), port: 695 };
    assert_eq!(read(&data, &Went::default()), Ok((inst, r(2), keys(1).vk(), 50, 0, name(&[r(1)]))));
    // Not as a Solana account, not under a state that proofs moved the instance on from, and not an account of the ledger above as one below.
    assert_eq!(read(&above.escape_below(&one, &r(2), SELF).unwrap(), &Went::default()), Err(Refused::Rule));
    assert_eq!(read(&data, &Went { legs: 1, commitment: r(9), ..Went::default() }), Err(Refused::Account));
    assert_eq!(read(&above.escape_below(&[(r(1), above)], &r(2), ONE_TIME).unwrap(), &Went::default()), Err(Refused::Account));
    // An account that is no key's is no instance, and one that is not there has no data.
    assert_eq!(read(&above.escape_below(&[(r(6), &below)], &r(2), ONE_TIME).unwrap(), &Went::default()), Err(Refused::Account));
    assert!(above.escape_below(&one, &r(900), ONE_TIME).is_none() && above.escape_below(&[(r(900), &below)], &r(2), ONE_TIME).is_none() && above.escape_below(&[], &r(2), ONE_TIME).is_none());

    // One ledger further: a ledger that has `above` as its account at 1, with 100 held for it.
    let mut b = Batch::new(INST, &ledger());
    b.deposit(r(1), 1_000).unwrap();
    let t = transfer(&mut b, r(70), &[(0, r(1), above.root(), Moves::lamports(-900)), (1, r(2), r(102), Moves::lamports(900))], vec![], 0);
    b.transaction(&t).unwrap();
    let (top, two) = (b.ledger(), [(r(1), above), (r(1), &below)]);
    let data = top.escape_below(&two, &r(2), ONE_TIME).unwrap();
    let mut rd = Reader(&data);
    assert_eq!(rd.u8(), Ok(2));
    let mut way = Way::of(&[7; 32], &top.commitment(), top.inbox).unwrap();
    for (at, port) in [(above, 100), (&below, 695)] {
        let i = way.instance(&mut rd).unwrap();
        assert_eq!(i, Instance { key: r(1), commitment: at.root(), port });
        way = way.down(&i, &Went::default(), &mut rd).unwrap();
    }
    assert_eq!((way.name, way.account(&mut rd).map(|e| (e.key, e.lamports)), rd.0.len()), (name(&[r(1), r(1)]), Ok((r(2), 50)), 0));
}

/// The batch run as the L1 program runs it.
fn on_l1(from: &Ledger, b: &Batch) -> Result<dsig_solana_wire::ledger_run::Run, dsig_solana_wire::ledger_run::Refused> {
    use dsig_solana_wire::ledger_run::{Counters, RUN_LEN, Run};
    let mut c = Counters::default();
    (c.acc, c.done, c.reg) = (from.acc.root(), from.done.root(), from.registry.root());
    (c.vault, c.fees, c.inbox, c.slot, c.bond, c.inst) = (from.vault, from.fees, from.inbox, from.slot, from.bond_pool, b.inst);
    // The header's cells as the batch has them, which a test may have changed.
    c.fees = b.tape[13];
    let mut r = Run::new([1; 32], [2; 32], [0; 32], c);
    for i in b.l1_items(60).expect("a batch without claims") {
        r.items(&dsig_solana_wire::keccak::HostKeccak256, &i)?;
        // Through the account's bytes between any two items.
        let mut bytes = [0; RUN_LEN];
        r.write(&mut bytes);
        assert_eq!(Run::read(&bytes).as_ref(), Some(&r));
    }
    Ok(r)
}

/// A batch the program runs and one it refuses are run and refused on L1: one root, one count of actions.
fn both(from: &Ledger, b: &Batch) -> Result<(), StepError> {
    let (book, l1) = (b.run(), on_l1(from, b));
    match (&book, &l1) {
        (Ok(e), Ok(r)) => {
            assert!(r.c.idle() && r.c.pre == e.statement.pre_root && r.c.root() == e.statement.settled_root);
            assert_eq!((r.c.acts, r.c.exits, r.c.exits_total), (e.statement.outs[0], b.exits.len() as u64, b.exits.iter().map(|e| e.n).sum()));
        }
        // The book opens its root in the same run; on L1 the vault does before one begins.
        (Err(_), Ok(r)) => assert_ne!(r.c.pre, b.pre, "L1 runs what the program refuses"),
        (Err(_), Err(_)) => {}
        (Ok(_), Err(e)) => panic!("L1 refuses what the program runs: {e:?}"),
    }
    book.map(|_| ())
}

#[test]
fn the_program_is_leans() {
    let hex: String = step_book().book_digest().iter().map(|b| format!("{b:02x}")).collect();
    let lines = include_str!("../../artifacts/sem_vm/state_book_digests.txt");
    assert!(lines.lines().any(|l| l == format!("solana_squared_step.semstate {hex}")));
    let hex: String = super::closed::closed_book().book_digest().iter().map(|b| format!("{b:02x}")).collect();
    assert!(lines.lines().any(|l| l == format!("solana_squared_closed_step.semstate {hex}")));
}

#[test]
fn a_batch_is_the_kernels() {
    let from = ledger();
    let (b, txs, acts) = batch(&from);
    both(&from, &b).unwrap();
    let exec = b.run().unwrap();
    println!("activations {:?}, arena words {}, hashes {}", exec.activation_counts, exec.arena_words.len(), exec.hash_ops.len());
    assert_eq!(exec.statement.settled_root, b.ledger.root());
    assert_eq!(exec.statement.outs[0], 4);
    assert_eq!(exec.statement.outs[1..5], ZERO, "no claims");
    assert_eq!(exec.statement.outs[5..9], flows(1, &[put_in(r(1), 1_000)]));
    assert_eq!(exec.statement.outs[9..13], flows(2, &[out(r(900), 250)]));
    agrees(&from, &b.ledger, &b.deposits, &txs.iter().collect::<Vec<_>>(), &acts);
}

/// Writes with a mint, legs left as claims that move the ledger's own token, and an upgrade under a floor.
#[test]
fn claims_are_what_the_program_does_not_check() {
    let from = ledger();
    let mut b = Batch::new(INST, &from);
    b.deposit(r(1), 1_000).unwrap();
    let sol = |lamports, n| Account::Svm { lamports, token: Some((usd(), n)), data: wide(&r(9)) };
    let mint = |supply| Account::Mint { lamports: 0, asset: usd(), supply, data: wide(&r(8)) };
    let new = Account::Svm { lamports: 40, token: None, data: wide(&r(10)) };
    let leg = |key, lamports, amount| {
        let moves = Moves { lamports, asset: if amount == 0 { 0 } else { usd() }, amount };
        StepLeg { key, commitment: r(200), moves, auth: Auth::Claimed }
    };
    let t = Transaction {
        salt: r(80),
        writes: vec![(r(5), mint(500)), (r(6), sol(60, 300)), (r(12), new)],
        legs: vec![leg(r(1), -110, 0), leg(r(3), 0, 200)],
        exits: vec![out(r(901), 3)],
        fee: 7,
    };
    b.transaction(&t).unwrap();
    b.upgrade(r(4), keys(1).vk()).unwrap();
    let exec = b.run().unwrap();
    let mid = b.claims.iter().map(|c| c.digest(&INST).unwrap()).collect::<Vec<_>>();
    // Two legs, the evidence, the present key's consent, the floor.
    assert_eq!(mid.len(), 5);
    assert_eq!(exec.statement.outs[1..5], chain(&mid));
    assert_eq!(exec.statement.outs[0], 3);
    assert_eq!(b.ledger.get(&r(3)).unwrap().as_vk().unwrap().port, vec![(NATIVE, 0), (usd(), 200)]);
    let v = b.ledger.get(&r(4)).unwrap().as_vk().unwrap();
    assert_eq!((v.vk, v.nonce), (wide(&keys(1).vk()), 1));
    // The kernel leaves the same.
    struct Any;
    impl Backend<Option<Signature>> for Any {
        fn builtin(&self, _: &SvmStatement, _: &Option<Signature>) -> bool {
            true
        }
        fn bytecode(&self, _: &SvmStatement, _: &Option<Signature>) -> bool {
            true
        }
        fn leg(&self, _: &Digest, _: &LegStatement, _: &Option<Signature>) -> bool {
            true
        }
        fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &Option<Signature>) -> bool {
            true
        }
        fn floor(&self, _: &Digest, _: &Digest, _: Option<&Option<Signature>>) -> bool {
            true
        }
    }
    let up = Action::Upgrade { key: wide(&r(4)), vk: wide(&keys(1).vk()), auth: None, admission: None };
    let acts = [Action::Deposit, action(&t), up];
    let s = with_rules(0, &[put_in(r(1), 1_000)], &[&t], |cfg| kernel_of(&from).apply_all(cfg, &Any, &acts)).unwrap();
    // Done under one digest: the transaction's, and the book's of the upgrade.
    let u = chain(&[r(4), keys(1).vk(), [3, 0, 0, 0]]);
    for tx in [t.digest(), u] {
        assert!(b.ledger.is_done(&tx) && s.done.get(&wide(&tx)).unwrap().is_some());
    }
    assert!(s.accounts.iter().eq(kernel_of(&b.ledger).accounts.iter()));
    assert_eq!((s.vault, s.fees), (vec![(NATIVE, 997)], 7));
}

/// Lean `sig_once` on real hashes: a key that signs two messages at one nonce shows, in each signature, a value from which the other's
/// value of that chain is reached by steps of the hash. The digits of each add up to the sum, and the sum is counted as L1 counts it.
#[test]
fn a_key_that_signs_twice_shows_what_it_kept() {
    use super::keys::digit;
    use wire::{SIG_CHAINS, SIG_SUM};
    let (k, m) = (keys(0), [r(5), r(6)]);
    let s = m.map(|m| k.sign(3, &m).unwrap());
    let d = [0, 1].map(|i| wire::salted(&m[i], s[i].salt));
    for i in [0, 1] {
        assert!(sig_ok(&k.vk(), 3, &m[i], &s[i]) && !sig_ok(&k.vk(), 3, &m[1 - i], &s[i]) && !sig_ok(&k.vk(), 4, &m[i], &s[i]));
        assert_eq!((0..SIG_CHAINS).map(|j| digit(&d[i], j)).sum::<u64>(), SIG_SUM);
        // Where the other's digit is smaller, its value is before this one's, and never the other way.
        let before: Vec<usize> = (0..SIG_CHAINS).filter(|&j| digit(&d[1 - i], j) < digit(&d[i], j)).collect();
        assert!(!before.is_empty());
        for j in before {
            let steps = digit(&d[i], j) - digit(&d[1 - i], j);
            assert_eq!(wire::walk(s[1 - i].shown[j], steps), s[i].shown[j]);
            assert_ne!(wire::walk(s[i].shown[j], steps), s[1 - i].shown[j]);
        }
    }
}

/// What the program refuses, each beside the batch it was made from, which runs.
#[test]
fn the_program_refuses() {
    let from = {
        let mut b = Batch::new(INST, &ledger());
        b.deposit(r(1), 1_000).unwrap();
        b.run().unwrap();
        b.ledger
    };
    let run = |t: &Transaction| {
        let mut b = Batch::new(INST, &from);
        b.transaction(t).and_then(|()| if b.claims.is_empty() { both(&from, &b) } else { b.run().map(|_| ()) })
    };
    let make = |a: i64, c: i64, exits: Vec<Crossing>, fee| {
        let mut b = Batch::new(INST, &from);
        transfer(&mut b, r(70), &[(0, r(1), r(101), Moves::lamports(a)), (1, r(2), r(102), Moves::lamports(c))], exits, fee)
    };
    let refused = Err(StepError::Refused);
    let good = make(-305, 300, vec![], 5);
    assert_eq!(run(&good), Ok(()));
    // Lamports from nowhere, by a leg, by an exit and by the fee, though every owner signed.
    assert_eq!(run(&make(-305, 301, vec![], 5)), refused);
    assert_eq!(run(&make(-305, 300, vec![out(r(900), 6)], 0)), refused);
    assert_eq!(run(&make(-305, 300, vec![], 4)), refused);
    // More than the account holds: its owner signed, and the kernel has no such account to leave.
    assert!(run(&make(-1_001, 1_001, vec![], 0)).is_err());
    // A signature on other words; of another key; a leg nobody authorized is a claim, not a refusal.
    let mut other = good.clone();
    other.legs[0].commitment = r(5);
    assert_eq!(run(&other), refused);
    // The owner's own values at the digits of a salt whose digits do not add up to the sum: they open to the account's key, and the
    // program refuses them, as L1 does. Without that sum the values of one signature could be walked on to another's.
    let Auth::Signed(s) = &good.legs[0].auth else { unreachable!() };
    let nonce = from.get(&r(1)).unwrap().as_vk().unwrap().nonce;
    let tx = tx_of(&good.salt, &good.exits, good.legs.iter().map(|g| g.key));
    let m = Batch::new(INST, &from).leg_digest(&tx, &r(1), &good.legs[0].commitment, &good.legs[0].moves).unwrap();
    let salt = (0..).find(|salt| wire::digit_sum(&wire::salted(&m, *salt)) != wire::SIG_SUM).unwrap();
    let shown = keys(0).show(nonce, &m, salt);
    assert_eq!(shown.one_time_key(&m), s.one_time_key(&m));
    assert!(sig_ok(&keys(0).vk(), nonce, &m, s) && !sig_ok(&keys(0).vk(), nonce, &m, &shown));
    let mut loose = good.clone();
    loose.legs[0].auth = Auth::Signed(shown);
    assert_eq!(run(&loose), refused);
    let mut stolen = good.clone();
    stolen.legs[0].auth = stolen.legs[1].auth.clone();
    assert_eq!(run(&stolen), refused);
    let mut claimed = good.clone();
    claimed.legs[0].auth = Auth::Claimed;
    let mut b = Batch::new(INST, &from);
    b.transaction(&claimed).unwrap();
    assert_ne!(b.run().unwrap().statement.outs[1..5], ZERO);
    assert_eq!(b.l1_items(60), None, "L1 has nobody to check a claim");
    // The other instance of a signed transaction, and the same one twice.
    let mut b = Batch::new([1; 4], &from);
    b.transaction(&good).unwrap();
    assert!(matches!(both(&from, &b), Err(StepError::Refused)));
    let mut b = Batch::new(INST, &from);
    b.transaction(&good).unwrap();
    assert_eq!(b.transaction(&good), Err(StepError::Place));
    // A ledger that is not the root's.
    let mut b = Batch::new(INST, &from);
    b.tick();
    b.tape[13] = 1_000_000;
    assert!(matches!(both(&from, &b), Err(StepError::Refused)));
    // A mint of lamports.
    let bad = Transaction { salt: r(1), writes: vec![(r(5), Account::Mint { lamports: 5, asset: usd(), supply: 0, data: wide(&r(8)) })], ..Transaction::default() };
    assert_eq!(run(&bad), refused);
}

/// The position of the first item `tag` in the tape.
fn item_at(b: &Batch, tag: u64) -> usize {
    (20..b.tape.len()).step_by(2).find(|&i| b.tape[i..i + 4] == [tag, 0, 0, 0]).unwrap() + 4
}

/// Every deposit is taken in: to a key's account, a Solana account, a mint, an address nobody has, the same again, and one whose
/// place another address has, which is paid back. The kernel does the same, and accepts neither of its two actions for the other.
#[test]
fn no_deposit_is_in_the_way() {
    let from = ledger();
    // The low 32 bits are account 1's.
    let taken: Root = [1 | 5 << 32, 9, 9, 9];
    let to = [taken, r(1), r(6), r(5), r(50), r(50), taken];
    let deposits: Vec<_> = to.iter().zip(100..).map(|(k, n)| put_in(*k, n)).collect();
    let mut b = Batch::new(INST, &from);
    deposits.iter().for_each(|x| b.deposit(x.to, x.n).unwrap());
    both(&from, &b).unwrap();
    assert_eq!(b.exits, [(100, 0), (106, 6)].map(|(n, i)| Crossing::given_back(taken, n, from.inbox + i)));
    let e = b.run().unwrap();
    assert_eq!((&e.statement.outs[1..5], &e.statement.outs[5..9], &e.statement.outs[9..13]), (&ZERO[..], &flows(1, &deposits)[..], &flows(2, &b.exits)[..]));
    assert_eq!(b.ledger.get(&r(50)), Some(&Account::Svm { lamports: 104 + 105, token: None, data: wide(&EMPTY_DATA) }));
    assert_eq!((b.ledger.get(&taken), b.ledger.vault), (None, 101 + 102 + 103 + 104 + 105));
    let of = |x: &Crossing| Deposit::value(x.n, wide(&x.to));
    let acts: Vec<_> = deposits.iter().map(|d| if d.to == taken { Action::Refund(of(d)) } else { Action::Deposit }).collect();
    agrees(&from, &b.ledger, &deposits, &[], &acts);
    let refused = |a: Action<Option<Signature>>, n: usize| with_rules(0, &deposits[n..], &[], |cfg| kernel_of(&from).apply(cfg, &Sigs, &a).map(|_| ()));
    assert_eq!(refused(Action::Deposit, 0), Err(super::super::Refused::Deposit), "no account is made at a taken place");
    assert_eq!(refused(Action::Refund(of(&deposits[1])), 1), Err(super::super::Refused::Deposit), "what an account can take is not sent back");
    // The program does not take the one item for the other: account 1's own record is no other's, and a leaf there is not empty.
    let mut b = Batch::new(INST, &from);
    b.deposit(taken, 5).unwrap();
    let at = item_at(&b, 13);
    b.tape[at..at + 4].copy_from_slice(&r(1));
    assert_eq!(both(&from, &b), Err(StepError::Refused));
    let mut b = Batch::new(INST, &from);
    b.deposit(r(50), 5).unwrap();
    let at = item_at(&b, 12);
    b.tape[at..at + 4].copy_from_slice(&taken);
    b.far[..DEPTH].copy_from_slice(&from.acc.siblings(1));
    assert_eq!(both(&from, &b), Err(StepError::Refused));
}

/// A key is registered, an account made under it, paid and spent from, all in one batch; and an account with a floor, which is
/// a claim.
#[test]
fn accounts_and_keys_are_made_in_a_batch() {
    let from = ledger();
    let vk = keys(2).vk();
    let new = home_of(&vk, None, &r(1), 0);
    let mut b = Batch::new(INST, &from);
    b.register(vk).unwrap();
    // Lamports that come to the address before its account are the account's.
    b.deposit(new, 100).unwrap();
    assert_eq!(b.create(vk, None, r(1), 0), Ok(new));
    b.deposit(new, 400).unwrap();
    let t = transfer(&mut b, r(1), &[(2, new, r(2), Moves::lamports(-400))], vec![out(r(900), 400)], 0);
    b.transaction(&t).unwrap();
    both(&from, &b).unwrap();
    let create = |floor: Option<Root>| Action::Create {
        vk: wide(&vk),
        floor: floor.as_ref().map(wide),
        commitment: wide(&r(1)),
        number: 0,
        admission: Some(None),
    };
    let acts = [Action::Register(wide(&vk)), Action::Deposit, create(None), Action::Deposit, action(&t)];
    agrees(&from, &b.ledger, &b.deposits, &[&t], &acts);
    b.create(vk, Some(r(55)), r(1), 0).unwrap();
    assert_eq!(b.claims, [Claim::Floor { floor: r(55), vk }]);
    assert_eq!(b.run().unwrap().statement.outs[1..5], chain(&[b.claims[0].digest(&INST).unwrap()]));
    assert_eq!(b.l1_items(60), None);

    // Again, over an account, under a key nobody registered.
    assert_eq!(b.register(vk), Err(StepError::Place));
    assert_eq!(b.create(vk, None, r(1), 0), Err(StepError::Place));
    assert!(b.create(keys(0).vk(), None, r(1), 0).is_err());
    // Another key, another state, a floor or another number: another address.
    let others = [home_of(&keys(0).vk(), None, &r(1), 0), home_of(&vk, None, &r(2), 0), home_of(&vk, Some(&ZERO), &r(1), 0), home_of(&vk, None, &r(1), 1)];
    assert!(others.iter().all(|k| *k != new));
    assert!(b.register([0, 1, 2, 3]).is_err(), "the id of lamports");
    // The program's own refusals, on a tape its maker changed.
    let changed = |f: &dyn Fn(&mut Batch)| {
        let mut b = Batch::new(INST, &from);
        b.register(vk).unwrap();
        b.create(vk, None, r(1), 0).unwrap();
        f(&mut b);
        both(&from, &b)
    };
    assert_eq!(changed(&|_| ()), Ok(()));
    // Account 2's place, with its siblings; lamports that nobody sent there.
    assert_eq!(changed(&|b| b.far[DEPTH..2 * DEPTH].copy_from_slice(&from.acc.siblings(2))), Err(StepError::Refused));
    assert_eq!(changed(&|b| { let at = item_at(b, 14); b.tape[at + 16..at + 18].copy_from_slice(&[1, 5]) }), Err(StepError::Refused));
    // Another number is another address, and the account is made at that one: the ledger both leave is that of a batch with the number.
    let made = |number: u64, tape: u64| {
        let mut b = Batch::new(INST, &from);
        b.register(vk).unwrap();
        b.create(vk, None, r(1), number).unwrap();
        let at = item_at(&b, 14);
        b.tape[at + 15] = tape;
        (b.run().map(|e| e.statement.settled_root), on_l1(&from, &b).unwrap().c.root())
    };
    let one = made(1, 1);
    assert_eq!(one.0, Ok(one.1));
    assert_eq!(made(0, 1), (Err(StepError::Shape("a ledger that is not the one the program leaves")), one.1));
    assert_ne!(made(0, 0).1, one.1);
    // Another key than the one registered; the registered one over a key that is there.
    assert_eq!(changed(&|b| { let at = item_at(b, 14); b.tape[at] ^= 1 }), Err(StepError::Refused));
    assert_eq!(changed(&|b| {
        let at = item_at(b, 15);
        b.tape[at..at + 4].copy_from_slice(&r(77));
        b.far[..DEPTH].copy_from_slice(&from.registry.siblings(77));
    }), Err(StepError::Refused));
}

/// A mint is written once it is registered, with the asset of its entry and no other's.
#[test]
fn a_mint_has_the_asset_it_registered() {
    let from = ledger();
    let mint = |asset, supply| Account::Mint { lamports: 0, asset, supply, data: wide(&r(8)) };
    let holder = |asset, n| Account::Svm { lamports: 0, token: Some((asset, n)), data: wide(&r(9)) };
    let run = |registered: bool, asset: u64| {
        let mut b = Batch::new(INST, &from);
        if registered {
            b.register(mint_entry(&r(30))).unwrap();
        }
        let t = Transaction { salt: r(1), writes: vec![(r(30), mint(asset, 9)), (r(31), holder(asset, 9))], ..Transaction::default() };
        b.transaction(&t).unwrap();
        b.run().map(|e| e.statement.outs[1..5] != ZERO)
    };
    let own = asset_of(&r(30));
    assert_eq!(run(true, own), Ok(true), "the accounts written are a claim, and the mint is none");
    assert_eq!(run(false, own), Err(StepError::Refused));
    assert_eq!(run(true, usd()), Err(StepError::Refused), "another mint's asset");
    assert!(Ledger::genesis(vec![(r(30), mint(own, 0))], &[]).is_err());
}

/// Who a transaction pays is in its digest, which every leg signs.
#[test]
fn an_exit_is_the_one_that_was_signed() {
    let from = {
        let mut b = Batch::new(INST, &ledger());
        b.deposit(r(1), 1_000).unwrap();
        b.ledger
    };
    let mut b = Batch::new(INST, &from);
    let t = transfer(&mut b, r(70), &[(0, r(1), r(2), Moves::lamports(-300))], vec![out(r(900), 200), out(r(901), 100)], 0);
    b.transaction(&t).unwrap();
    both(&from, &b).unwrap();
    // The operator pays itself: with the digest of doing so nobody signed, and with the one that was signed.
    let mut theirs = Batch::new(INST, &from);
    theirs.transaction(&Transaction { exits: vec![out(r(666), 200), out(r(901), 100)], ..t.clone() }).unwrap();
    assert_eq!(both(&from, &theirs), Err(StepError::Refused));
    let at = item_at(&b, 9);
    b.tape[at] = 666;
    assert_eq!(both(&from, &b), Err(StepError::Refused));
    // One of the two left out, its lamports a fee.
    let mut short = Batch::new(INST, &from);
    short.transaction(&Transaction { exits: vec![out(r(900), 200)], fee: 100, ..t }).unwrap();
    assert_eq!(both(&from, &short), Err(StepError::Refused));
}

/// The account a deposit makes is the one a Solana account without data is read as.
#[test]
fn an_empty_account_is_the_systems() {
    use crate::solana_slot::account_proof::AccountInfoSnapshot;
    use crate::solana_squared::evidence::step_account;
    let a = AccountInfoSnapshot { pubkey: [3; 32], lamports: 7, owner: [0; 32], executable: false, data: Vec::new() };
    assert_eq!(step_account(&a).unwrap(), Account::Svm { lamports: 7, token: None, data: wide(&EMPTY_DATA) });
}

#[test]
fn a_proof_is_of_its_batch() {
    let from = ledger();
    let (b, ..) = batch(&from);
    let pre = from.root();
    let (dep, ex) = (b.deposits.clone(), b.exits.clone());
    let t = std::time::Instant::now();
    let (z, after) = b.prove(BinZkProfile::Everyday80, [5; 32]).unwrap();
    println!("proved in {:?}: {} bytes", t.elapsed(), z.proof.byte_len());
    assert_eq!(z.post, after.root());
    let ok = |pre: &Root, dep: &[Crossing], ex: &[Crossing], z: &BatchZk| verify_batch_zk(&INST, pre, dep, ex, BinZkProfile::Everyday80, z).is_ok();
    let t = std::time::Instant::now();
    assert!(ok(&pre, &dep, &ex, &z));
    println!("verified in {:?}", t.elapsed());
    assert!(!ok(&after.root(), &dep, &ex, &z));
    assert!(!ok(&pre, &[put_in(r(1), 1_001)], &ex, &z));
    assert!(!ok(&pre, &dep, &[out(r(900), 251)], &z));
    assert!(!ok(&pre, &dep, &[out(r(901), 250)], &z));
    assert!(!ok(&pre, &dep, &[], &z));
    let with = |f: &dyn Fn(&mut BatchZk)| {
        let mut z = z.clone();
        f(&mut z);
        z
    };
    assert!(!ok(&pre, &dep, &ex, &with(&|z| z.post[0] ^= 1)));
    assert!(!ok(&pre, &dep, &ex, &with(&|z| z.acts = 5)));
    assert!(!ok(&pre, &dep, &ex, &with(&|z| z.claims.push(Claim::Floor { floor: r(1), vk: r(1) }))));
    assert!(verify_batch_zk(&[1; 4], &pre, &dep, &ex, BinZkProfile::Everyday80, &z).is_err());
}

/// A message from the queue: its lamports go to the account that pays for it and it runs in the same item, or it goes back; either way its entry
/// is taken in and the next one is not held up (Lean `Step.call`, `Step.bounce`, `calls_answered`).
#[test]
fn a_call_runs_or_goes_back() {
    let l = ledger();
    let (payer, home, salt) = (r(40), r(41), r(77));
    let paid = |lamports| Account::Svm { lamports, token: None, data: wide(&EMPTY_DATA) };
    // It sends 700 of its 1,000 lamports to 42, calls above with 200, and 100 are the fee.
    let ask = Crossing { to: r(900), n: 200, kind: wire::CALL, data: r(5) };
    let t = Transaction { salt, writes: vec![(payer, paid(0)), (r(42), paid(700))], legs: vec![], exits: vec![ask], fee: 100 };
    let mut b = Batch::new(INST, &l);
    b.call(payer, 1_000, home, &t).unwrap();
    b.bounce(payer, 5, home, salt).unwrap();
    b.deposit(r(1), 9).unwrap();
    let e = b.run().unwrap();
    let entry = |n| Crossing { to: payer, n, kind: wire::CALL, data: carried(&home, &salt) };
    assert_eq!(e.statement.settled_root, b.ledger().root());
    assert_eq!(b.deposits, [entry(1_000), entry(5), put_in(r(1), 9)]);
    // The second entry went back whole.
    assert_eq!(b.exits, [ask, Crossing::given_back(home, 5, l.inbox + 1)]);
    let [Claim::Evidence { tx, items, .. }, Claim::Stuck { to, what, lamports: 5, .. }] = &b.claims[..] else { panic!("the evidence of what the message did") };
    // That the second did not run is a claim about the state it was in.
    assert_eq!((*to, *what), (payer, salt));
    assert_eq!((*tx, &items[0], items.last()), (t.digest(), &EvItem::Posted, Some(&EvItem::Exit(ask))));
    // The same transaction, signed here, leaves another claim: no evidence of the one passes for the other.
    let signed = Claim::Evidence { tx: *tx, slot: b.ledger().slot, fee: 100, items: items[1..].to_vec() };
    assert_ne!(b.claims[0].digest(&INST), signed.digest(&INST));

    // Another message under the entry's salt, one that writes nothing, a call above that nobody's evidence has, and an exit that says it gives an entry back.
    let refused = |f: &dyn Fn(&mut Batch)| {
        let mut b = Batch::new(INST, &l);
        f(&mut b);
        b.run().is_err()
    };
    let at = |b: &Batch| b.tape.len();
    assert!(refused(&|b| {
        let from = at(b);
        b.call(payer, 1_000, home, &t).unwrap();
        b.tape[from + 24] ^= 1;
    }));
    assert!(Batch::new(INST, &l).call(payer, 1_000, home, &Transaction { writes: vec![], ..t.clone() }).is_err());
    for (kind, by) in [(wire::CALL, false), (wire::BACK, true)] {
        let exits = vec![Crossing { kind, ..ask }];
        assert!(Batch::new(INST, &l).transaction(&Transaction { exits, writes: if by { t.writes.clone() } else { vec![] }, ..t.clone() }).is_err());
    }
    // The run cannot end inside the message, nor take another entry before it does.
    assert!(refused(&|b| {
        b.call(payer, 1_000, home, &t).unwrap();
        let end = (0..b.tape.len()).step_by(4).rfind(|i| b.tape[*i] == 10).unwrap();
        b.refs.retain(|i| *i < end);
        b.tape.truncate(end);
    }));

    // L1 gives one back as the program does.
    let mut b = Batch::new(INST, &l);
    b.bounce(payer, 5, home, salt).unwrap();
    b.deposit(r(1), 9).unwrap();
    both(&l, &b).unwrap();
}
