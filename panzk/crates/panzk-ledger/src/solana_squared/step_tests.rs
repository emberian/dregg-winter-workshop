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
    Ledger::genesis_with(accounts, &[keys(1).vk(), r(77)], &[r(5)]).unwrap()
}

const INST: Root = [11, 22, 33, 44];

#[test]
fn opening_length_includes_the_sibling_count() {
    let l = ledger();
    for key in [r(1), r(99)] {
        let opening = l.open(&key);
        let bytes = opening.to_bytes();
        assert_eq!(opening.byte_len(), bytes.len());
        assert_eq!(bytes.len(), settle::Opening::BYTES);
        assert_eq!(settle::Opening::from_bytes(&bytes), Some(opening));
    }
}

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

/// The entry `x` as the kernel has it: tokens are of the asset of their mint (Lean `mintAsset`), which for an entry is in what it carries.
fn entry_of(x: &Crossing, mint: &Root) -> Deposit {
    let lamports = Deposit::value(x.n, wide(&x.to));
    match decimals_of(x.kind) {
        Some(d) => Deposit { asset: l1_asset(mint, d), kind: x.kind, what: *mint, ..lamports },
        None => lamports,
    }
}

/// The book's rules as the kernel's (Lean `BookCfg`): a transaction names the accounts it touches, and a change of
/// key is done under the book's digest of it.
fn with_rules<R>(first: u64, deposits: &[Crossing], txs: &[&Transaction], f: impl FnOnce(&Rules<'_>) -> R) -> R {
    with_entries(first, &deposits.iter().map(|x| entry_of(x, &ZERO)).collect::<Vec<_>>(), txs, f)
}

fn with_entries<R>(first: u64, deposits: &[Deposit], txs: &[&Transaction], f: impl FnOnce(&Rules<'_>) -> R) -> R {
    let touches = |t: &Transaction| t.writes.iter().map(|w| wide(&w.0)).chain(t.legs.iter().map(|g| wide(&g.key))).collect();
    let named: BTreeMap<Digest, Vec<Key>> = txs.iter().map(|t| (wide(&t.digest()), touches(t))).collect();
    f(&Rules {
        bridged: &|a| a == NATIVE,
        asset_of: &|k| Some(asset_of(&narrow(k)?)),
        first,
        deposits,
        empty: wide(&EMPTY_DATA),
        place: None,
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
        Leg { skip: 0, key: wide(&g.key), commitment: wide(&g.commitment), deltas, proof }
    };
    Action::Exec(Exec {
        tx: wide(&t.digest()),
        writes: t.writes.iter().map(|(k, a)| (wide(k), a.clone())).collect(),
        evidence: Some(Evidence::Builtin(None)),
        legs: t.legs.iter().map(leg).collect(),
        exits: t.exits.iter().map(|e| (decimals_of(e.kind).map_or(NATIVE, |d| l1_asset(&e.data, d)), e.n)).collect(),
        fee: t.fee,
    })
}

/// Run `acts` through the kernel and compare every account and counter with `l`.
fn agrees(from: &Ledger, l: &Ledger, deposits: &[Crossing], txs: &[&Transaction], acts: &[Action<Option<Signature>>]) {
    agrees_on(from, l, &deposits.iter().map(|x| entry_of(x, &ZERO)).collect::<Vec<_>>(), &[], txs, acts);
}

/// The same with the entries as the kernel has them, and `known` registered beside the keys.
fn agrees_on(from: &Ledger, l: &Ledger, deposits: &[Deposit], known: &[Digest], txs: &[&Transaction], acts: &[Action<Option<Signature>>]) {
    let mut s = kernel_of(from);
    known.iter().for_each(|k| s.registry.put(k, [1; 32]).unwrap());
    let s = with_entries(from.inbox, deposits, txs, |cfg| s.apply_all(cfg, &Sigs, acts)).unwrap();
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
    let lines = include_str!("../../../panzk-zkvm/artifacts/sem_vm/state_book_digests.txt");
    assert!(lines.lines().any(|l| l == format!("solana_squared_step.semstate {hex}")));
    let hex: String = super::closed::closed_book().book_digest().iter().map(|b| format!("{b:02x}")).collect();
    assert!(lines.lines().any(|l| l == format!("solana_squared_closed_step.semstate {hex}")));
    let hex: String = super::closed::custody::custody_book().book_digest().iter().map(|b| format!("{b:02x}")).collect();
    assert!(lines.lines().any(|l| l == format!("solana_squared_custody.semstate {hex}")));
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
    b.upgrade(r(4), keys(1).vk(), Auth::Claimed).unwrap();
    let exec = b.run().unwrap();
    let mid = b.claims.iter().map(|c| c.digest(&INST).unwrap()).collect::<Vec<_>>();
    // Two legs, the evidence, the present key's consent, the floor.
    assert_eq!(mid.len(), 5);
    assert_eq!(exec.statement.outs[1..5], chain(&mid));
    assert_eq!(exec.statement.outs[0], 3);
    assert_eq!(b.ledger.get(&r(3)).unwrap().as_vk().unwrap().port, vec![(NATIVE, 0), (usd(), 200)]);
    let v = b.ledger.get(&r(4)).unwrap().as_vk().unwrap();
    assert_eq!((v.vk, v.nonce), (wide(&keys(1).vk()), 1_024));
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
    let up = Action::Upgrade { skip: 0, key: wide(&r(4)), vk: wide(&keys(1).vk()), auth: None, admission: None };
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
    use panzk_orders::solana_squared::step::test_support::digit;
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
    assert_eq!(shown.one_time_key(nonce, &m), s.one_time_key(nonce, &m));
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
    assert_eq!(b.transaction(&good), Err(StepError::Shape("a nonce that the account has gone past, or one that its key does not have")));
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

/// Every deposit is taken in, and none goes back: to a key's account, a Solana account, a mint, an address nobody has, the same again, and one that begins as another's does. So does the
/// kernel.
#[test]
fn no_deposit_is_in_the_way() {
    let from = ledger();
    // Its low 32 bits are account 1's.
    let like: Root = [1 | 5 << 32, 9, 9, 9];
    let to = [like, r(1), r(6), r(5), r(50), r(50), like];
    let deposits: Vec<_> = to.iter().zip(100..).map(|(k, n)| put_in(*k, n)).collect();
    let mut b = Batch::new(INST, &from);
    deposits.iter().for_each(|x| b.deposit(x.to, x.n).unwrap());
    both(&from, &b).unwrap();
    assert_eq!((b.exits.len(), b.ledger.vault), (0, (100..107).sum()));
    assert_eq!(b.ledger.get(&like).unwrap().holds(), [(NATIVE, 206)]);
    let acts: Vec<_> = deposits.iter().map(|_| Action::Deposit).collect();
    agrees(&from, &b.ledger, &deposits, &[], &acts);
    let of = |x: &Crossing| Deposit::value(x.n, wide(&x.to));
    let refused = with_rules(0, &deposits, &[], |cfg| kernel_of(&from).apply(cfg, &Sigs, &Action::Refund(of(&deposits[0]))).map(|_| ()));
    assert_eq!(refused, Err(super::super::Refused::Deposit), "what an account can take is not sent back");
    // An address that is there is not shown as one that is not.
    let mut b = Batch::new(INST, &from);
    b.deposit(r(50), 5).unwrap();
    let at = item_at(&b, 12);
    b.tape[at..at + 4].copy_from_slice(&r(1));
    assert_eq!(b.run().map(|_| ()), Err(StepError::Refused));
}

/// Reject a prefix after splitting a leaf. No pointers into the discarded advice may survive the retry.
#[test]
fn rejected_split_restores_the_whole_proving_tape() {
    let (first, second) = l1::SHARING;
    let from = Ledger::genesis(vec![(first, account(&keys(0).vk(), &r(1)))], &[]).unwrap();
    let mut b = Batch::new(INST, &from);
    b.deposit(first, 1).unwrap();
    let mut clean = b.clone();
    let refused = b.try_append(|b| {
        b.deposit(second, 2)?;
        b.deposit(first, 3)?;
        Err(StepError::Refused)
    });
    assert_eq!(refused, Err(StepError::Refused));
    assert_eq!(b.ways, clean.ways);
    assert_eq!(b.proving_tape(), clean.proving_tape());
    b.deposit(second, 2).unwrap();
    clean.deposit(second, 2).unwrap();
    assert_eq!(b.proving_tape(), clean.proving_tape());
    both(&from, &b).unwrap();
}

/// **Whoever shares the first digit of a place keeps nobody out.** An account is made over another's leaf, by the program and by a run on L1; both are paid, spend and are opened; and what shows one is not taken
/// for the other.
#[test]
fn an_account_is_made_where_another_shares_its_digit() {
    let (first, second) = l1::SHARING;
    let from = Ledger::genesis(vec![(first, account(&keys(0).vk(), &r(1)))], &[]).unwrap();
    let mut b = Batch::new(INST, &from);
    // Nobody is at the second: it gets its account, and the two a tree. Then each is paid again under it.
    for (to, n) in [(second, 50), (first, 600), (second, 7)] {
        b.deposit(to, n).unwrap();
    }
    let t = transfer(&mut b, r(1), &[(0, first, r(2), Moves::lamports(-400))], vec![out(r(900), 400)], 0);
    b.transaction(&t).unwrap();
    both(&from, &b).unwrap();
    // As it goes to a prover, alone and after another batch.
    let mut next = Batch::new(INST, b.ledger());
    next.deposit(second, 1).unwrap();
    let mut tape = b.proving_tape();
    tape.run().unwrap();
    let before = tape.clone();
    let mut bad = next.proving_tape();
    bad.refs.push(bad.tape.len());
    assert!(tape.push(bad).is_err());
    assert_eq!(tape, before);
    let mut bad = next.proving_tape();
    assert!(!bad.far_refs.is_empty());
    bad.far_refs.push(4 * bad.far.len());
    assert!(tape.push(bad).is_err());
    assert_eq!(tape, before);
    tape.push(next.proving_tape()).unwrap();
    let mut span = span::Span::new(b.clone());
    span.push(next).unwrap();
    assert_eq!(tape, span.whole().proving_tape());
    tape.run().unwrap();
    assert_eq!([first, second].map(|k| b.ledger.get(&k).unwrap().holds()), [vec![(NATIVE, 200)], vec![(NATIVE, 57)]]);
    for k in [first, second] {
        let (o, a) = (b.ledger.open(&k), b.ledger.get(&k).unwrap());
        assert_eq!((o.root(&k, a), settle::Opening::from_bytes(&o.to_bytes()).as_ref()), (Some(b.ledger.root()), Some(&o)));
        assert_ne!(o.root(&if k == first { second } else { first }, a), Some(b.ledger.root()));
    }
    // The tree the two get is hashed from the other's record alone: another tree, another record of theirs, or none, is refused.
    let mut one = Batch::new(INST, &from);
    one.deposit(second, 50).unwrap();
    assert_eq!(one.run().map(|_| ()), Ok(()));
    let words = one.far.len() * 4;
    // That there is a tree below; that another's record is there, and of six blocks; two of its words; a sibling in the tree below.
    for (w, flip) in [(1, 1), (5, 1), (5, 2), (8, 1), (13, 1), (4 * (8 + DEPTH + 1), 1)] {
        assert!(w < words);
        let mut bad = one.clone();
        bad.far.as_flattened_mut()[w] ^= flip;
        assert!(bad.run().is_err(), "word {w}");
    }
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
    // Lamports that nobody sent there.
    assert_eq!(changed(&|b| { let at = item_at(b, 14); b.tape[at + 16..at + 18].copy_from_slice(&[1, 5]) }), Err(StepError::Refused));
    // Another number is another address, and what shows the one shows nothing of the other.
    assert_eq!(changed(&|b| { let at = item_at(b, 14); b.tape[at + 15] = 1 }), Err(StepError::Refused));
    // Another key than the one registered; the registered one over a key that is there.
    assert_eq!(changed(&|b| { let at = item_at(b, 14); b.tape[at] ^= 1 }), Err(StepError::Refused));
    assert_eq!(changed(&|b| {
        let at = item_at(b, 15);
        b.tape[at..at + 4].copy_from_slice(&r(77));
        b.far[1..1 + DEPTH].copy_from_slice(&from.registry.way(&r(77)).trees[0]);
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
            b.register_mint(r(30)).unwrap();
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
    // Its digest as a key registers no mint: whoever wants the id has to find an address that has it.
    let mut b = Batch::new(INST, &from);
    b.register(mint_entry(&r(30))).unwrap();
    b.transaction(&Transaction { salt: r(1), writes: vec![(r(30), mint(own, 0))], ..Transaction::default() }).unwrap();
    assert_eq!(b.run().map(|_| ()), Err(StepError::Refused));
    let mut b = Batch::new(INST, &from);
    b.register_mint(r(30)).unwrap();
    assert_eq!((b.register_mint(r(30)), b.register(mint_entry(&r(30)))), (Err(StepError::Place), Ok(())));
    both(&from, &b).unwrap();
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

/// The fees that the ledger collected leave for whoever settles a batch that draws them, to the lamport: the program and the kernel agree on it, and so does whoever replays the published data. No more leaves than there is, by a
/// batch that is made or by a tape that somebody writes.
#[test]
fn fees_are_drawn_for_whoever_settles_and_no_more_than_there_are() {
    use dsig_solana_wire::bridge_vault::SETTLER;
    let from = ledger();
    let paid = |b: &mut Batch, i: u64, fee: u64| {
        let t = transfer(b, r(70 + i), &[(0, r(1), r(101 + i), Moves::lamports(-(fee as i64)))], vec![], fee);
        b.transaction(&t).unwrap();
        t
    };
    let mut b = Batch::new(INST, &from);
    b.deposit(r(1), 1_000).unwrap();
    let mine = paid(&mut b, 0, 305);
    let held = b.ledger().fees;
    assert_eq!(held, from.fees + 305);
    assert!(b.clone().draw(held + 1).is_err() && b.clone().draw(u64::MAX).is_err());
    b.draw(held - 5).unwrap();
    b.draw(5).unwrap();
    let again = paid(&mut b, 1, 7);
    let l = b.ledger();
    assert_eq!((l.fees, l.vault), (7, from.vault + 1_000 - held));
    assert_eq!(b.exits(), [held - 5, 5].map(|n| Crossing::value(settler(), n)));
    assert_eq!(*dsig_solana_wire::claim_run::bytes(&settler()), SETTLER);
    // What the fees took in is what they hold and what was drawn (Lean `fees_held_or_drawn`).
    assert_eq!(from.fees + 305 + 7, l.fees + b.exits().iter().map(|x| x.n).sum::<u64>());
    let acts = [Action::Deposit, action(&mine), Action::Draw(held - 5), Action::Draw(5), action(&again)];
    agrees(&from, l, &[put_in(r(1), 1_000)], &[&mine, &again], &acts);
    b.run().unwrap();
    let mut after = from.clone();
    after.replay(&b.published()).unwrap();
    assert_eq!((after.root(), after.fees, after.vault), (l.root(), l.fees, l.vault));
    // L1's own run has no such item.
    assert!(b.l1_items(60).is_none());
    // The same tape, but for one lamport more than there is.
    let mut more = Batch::new(INST, &from);
    more.draw(from.fees).unwrap();
    more.run().unwrap();
    let at = item_at(&more, 21);
    more.tape[at] += 1;
    assert!(more.run().is_err(), "the program pays out a lamport that nobody paid");
}

/// The last inbox entry can be taken exactly once. A rejected return must not append even part of its item.
#[test]
fn taking_the_last_entry_never_wraps_the_inbox() {
    let mut l = ledger();
    l.inbox = u64::MAX - 1;
    let (to, back, mint) = ([1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]);
    let mut b = Batch::new(INST, &l);
    assert!(!b.tokens(to, u64::MAX, back, mint, 6).unwrap());
    let e = b.run().unwrap();
    assert_eq!(crate::sem_vm::SemTileCounts::of(&e).activations[18], 1);
    let data = b.published();
    l.replay(&data).unwrap();
    assert_eq!(l.inbox, u64::MAX);
    assert_eq!(l.root(), e.statement.settled_root);
    assert!(b.tokens(to, 1, back, mint, 6).is_err());
    assert!(b.bounce(to, 1, back, mint).is_err());
    assert!(b.deposit(to, 1).is_err());
    assert!(b.arrive(to, 1, back, mint).is_err());
    assert_eq!(b.published(), data);
    assert_eq!(b.ledger().root(), l.root());
    assert_eq!((b.acts, b.deposits.len(), b.exits.len(), b.claims.len()), (1, 1, 1, 0));
    // Replay the token item against a matching header whose cursor is already at the end.
    b.tape[14] = u64::MAX;
    assert!(l.replay(&b.published()).is_err());
}

/// Tokens that came down go back whole, whether the recipient has an account or shares the first word with an existing key.
/// Only the entry count changes. No lamports move, and whoever holds the proof reads the amount, the mint and the decimals of each (Lean `Step.tokens`, `tokens_never_block`).
#[test]
fn an_entry_of_tokens_goes_back_whole() {
    let mut l = ledger();
    l.put(r(50), Account::Svm { lamports: 0, token: None, data: wide(&EMPTY_DATA) }).unwrap();
    let (back, mint) = (r(41), [0, 7, 8, 9]);
    // Another address with the first word of account 1.
    let taken = [r(1)[0], 9, 9, 9];
    let sent = [(r(1), 5, 6), (r(50), 0, 0), (r(4_000), u64::MAX, 255), (taken, LIMIT, 9)];
    let mut b = Batch::new(INST, &l);
    b.deposit(r(1), 9).unwrap();
    sent.iter().for_each(|&(to, n, decimals)| assert!(!b.tokens(to, n, back, mint, decimals).unwrap()));
    b.deposit(r(1), 11).unwrap();

    let e = b.run().unwrap();
    assert_eq!(e.statement.settled_root, b.ledger().root());
    let kind = |d: u8| 5 + 256 * u64::from(d);
    let down = sent.map(|(to, n, d)| Crossing { to, n, kind: kind(d), data: carried(&back, &mint) });
    assert_eq!(b.deposits, [&[put_in(r(1), 9)][..], &down, &[put_in(r(1), 11)]].concat());
    assert_eq!(b.exits, sent.map(|(_, n, d)| Crossing { to: back, n, kind: kind(d), data: mint }));
    assert!(b.claims.is_empty() && b.exits.iter().all(|x| x.lamports() == 0));
    let mut plain = Batch::new(INST, &l);
    [9, 11].into_iter().for_each(|n| plain.deposit(r(1), n).unwrap());
    assert!(b.ledger().accounts().eq(plain.ledger().accounts()));
    assert_eq!((b.ledger().vault, b.ledger().inbox), (plain.ledger().vault, l.inbox + 6));

    // The kernel does the same, and so does whoever goes on by the published data.
    let entries: Vec<_> = b.deposits.iter().map(|x| entry_of(x, &mint)).collect();
    let refunds = entries[1..5].iter().map(|d| Action::Refund(d.clone()));
    let acts: Vec<_> = std::iter::once(Action::Deposit).chain(refunds).chain([Action::Deposit]).collect();
    agrees_on(&l, b.ledger(), &entries, &[], &[], &acts);
    let mut next = l.clone();
    next.replay(&b.published()).unwrap();
    assert_eq!(next.root(), b.ledger().root());
    // The program that runs a batch on L1 has no such item, and says so before it is asked.
    assert!(b.l1_items(4).is_none());

    // The book itself: a kind that is no tokens', or with more than the decimals beside it, is no item. Another amount, or another address to have
    // it back, is another batch. Another mint, other decimals or another recipient is none: the item shows what the ledger has there, which is why the tokens go back.
    let at = item_at(&b, 18);
    let with = |i: usize, w: u64| {
        let mut b = b.clone();
        b.tape[at + i] = w;
        b.run()
    };
    for kind in [0, 1, 2, 3, 4, 6, 5 | 1 << 16, 5 | 1 << 40, 0x104] {
        assert!(matches!(with(33, kind), Err(StepError::Refused)), "{kind:#x}");
    }
    for (i, x) in [(0, 1), (28, 1), (33, 1 << 8)] {
        assert!(matches!(with(i, b.tape[at + i] ^ x), Err(StepError::Refused)), "word {i}");
    }
    for (i, x) in [(24, 1), (27, 1), (32, 1)] {
        assert_ne!(with(i, b.tape[at + i] ^ x).unwrap().statement.outs, e.statement.outs, "word {i}");
    }

    // One proof of it, by whose statement each amount is what it is.
    let (pre, dep, ex) = (l.root(), b.deposits.clone(), b.exits.clone());
    let (z, _) = b.prove(BinZkProfile::Everyday80, [5; 32]).unwrap();
    let ok = |dep: &[Crossing], ex: &[Crossing]| verify_batch_zk(&INST, &pre, dep, ex, BinZkProfile::Everyday80, &z).is_ok();
    assert!(ok(&dep, &ex));
    for x in [Crossing { n: 6, ..ex[0] }, Crossing { kind: kind(7), ..ex[0] }, Crossing { data: r(3), ..ex[0] }, Crossing { to: r(42), ..ex[0] }, Crossing { kind: wire::VALUE, ..ex[0] }] {
        assert!(!ok(&dep, &[&[x][..], &ex[1..]].concat()), "{x:?}");
    }
}

/// An exit that says that it is tokens pays tokens (`send`), and only of a mint that is registered here: evidence of a transaction that moved lamports does not make one, whose recipient L1
/// would pay from what others brought. The kernel here refuses it, and so does the book, on a tape that has everything else (Lean `Step.exit`, `plain`; `Step.send`, `known`).
#[test]
fn lamports_do_not_leave_as_tokens() {
    let l = ledger();
    let paid = |lamports| Account::Svm { lamports, token: None, data: wide(&EMPTY_DATA) };
    let t = |kind| Transaction { salt: r(77), writes: vec![(r(40), paid(800))], legs: vec![], exits: vec![Crossing { to: r(900), n: 200, kind, data: r(5) }], fee: 0 };
    let run = |kind| {
        let mut b = Batch::new(INST, &l);
        b.deposit(r(40), 1_000).unwrap();
        b.lay(&t(kind), false).unwrap();
        b.run().map(drop)
    };
    for kind in [wire::CALL, 4, 6, 0x604] {
        run(kind).unwrap();
        let mut b = Batch::new(INST, &l);
        b.deposit(r(40), 1_000).unwrap();
        b.transaction(&t(kind)).unwrap();
    }
    for kind in [wire::BACK, wire::TOKEN, wire::token_kind(6), wire::token_kind(255), wire::TOKEN | 1 << 20, wire::TOKEN | 1 << 63] {
        assert!(matches!(run(kind), Err(StepError::Refused)), "the book: {kind:#x}");
        let mut b = Batch::new(INST, &l);
        b.deposit(r(40), 1_000).unwrap();
        assert!(matches!(b.transaction(&t(kind)), Err(StepError::Shape(_))), "{kind:#x}");
    }
}

/// Tokens of a registered mint stay with the account of a key, move between accounts by signed legs, and leave as tokens of the mint. In between the ledger has as many as came, and nobody can
/// send more than an account gave up, nor any of a mint that is not registered. The kernel, the published data and one proof agree (Lean `Step.bring`, `Step.send`, `Reserve.tokens_covered`).
#[test]
fn tokens_of_a_registered_mint_stay_move_and_leave() {
    const MINT: Root = [70, 7, 8, 9];
    const OTHER: Root = [71, 7, 8, 9];
    let (back, usdc) = (r(41), l1_asset(&MINT, 6));
    assert!(is_l1_asset(usdc) && !is_l1_asset(usd()) && usdc != l1_asset(&MINT, 9));
    let mut l = ledger();
    // Lamports first: a port that never had any has no room (Lean `roomW`).
    let mut b = Batch::new(INST, &l);
    b.register_bridge(MINT, 6).unwrap();
    // Once: the id of its asset is then no other's, and no key and no mint of this ledger is what is registered.
    assert_eq!(b.register_bridge(MINT, 6), Err(StepError::Place));
    assert!(b.ledger().is_bridged(&MINT, 6) && !b.ledger().is_bridged(&MINT, 9) && !b.ledger().is_registered(&bridge_entry(&MINT, 6)));
    assert!(!b.tokens(r(1), 5, back, MINT, 6).unwrap());
    [1, 2].into_iter().for_each(|n| b.deposit(r(n), 1_000).unwrap());
    b.run().unwrap();
    l = b.ledger().clone();

    let has = |b: &Batch, k: u64| crate::solana_squared::net(&b.ledger().get(&r(k)).unwrap().as_vk().unwrap().port, usdc);
    let mut b = Batch::new(INST, &l);
    assert!(b.tokens(r(1), 500, back, MINT, 6).unwrap());
    // Not with other decimals, nor of another mint, nor for a wallet, nor past what a record holds, which go back.
    for (to, n, mint, d) in [(r(1), 7, MINT, 9), (r(1), 7, OTHER, 6), (r(50), 7, MINT, 6), (r(6), 7, MINT, 6), (r(1), LIMIT - 500, MINT, 6), (r(1), LIMIT, MINT, 6), (r(1), u64::MAX, MINT, 6)] {
        assert!(!b.tokens(to, n, back, mint, d).unwrap());
    }
    assert_eq!((has(&b, 1), b.exits.len(), b.ledger().vault), (500, 7, l.vault));
    let took = b.deposits.clone();

    // 200 go to the second account and 120 of those leave.
    let moves = |lamports, amount| Moves { lamports, asset: usdc, amount };
    let send = |b: &Batch, salt: u64, n: u64, legs: &[(u64, u8, Moves)], mint: Root| {
        let exits = vec![Crossing::token_back(r(900), n, 6, mint)];
        let legs: Vec<_> = legs.iter().map(|(k, o, m)| (*o, (r(*k), r(100), *m))).collect();
        let plain: Vec<_> = legs.iter().map(|g| g.1).collect();
        let legs = (0..legs.len()).map(|i| signed(b, legs[i].0, r(salt), &exits, &plain, i)).collect();
        Transaction { salt: r(salt), legs, exits, ..Transaction::default() }
    };
    let t = send(&b, 500, 120, &[(1, 0, moves(0, -200)), (2, 1, moves(0, 80))], MINT);
    b.transaction(&t).unwrap();
    assert_eq!((has(&b, 1), has(&b, 2), b.ledger().vault), (300, 80, l.vault));
    assert_eq!(b.exits.last(), Some(&Crossing { to: r(900), n: 120, kind: wire::token_kind(6), data: MINT }));
    let e = b.run().unwrap();
    assert_eq!(e.statement.settled_root, b.ledger().root());
    assert!(b.claims.is_empty());
    let mut next = l.clone();
    next.replay(&b.published()).unwrap();
    assert_eq!((next.root(), next.vault), (b.ledger().root(), l.vault));

    // The kernel takes the same entries and gives the same back, and holds what came less what left.
    let mints = [MINT, MINT, OTHER, MINT, MINT, MINT, MINT, MINT];
    let entries: Vec<_> = took.iter().zip(&mints).map(|(x, m)| entry_of(x, m)).collect();
    let acts: Vec<_> = std::iter::once(Action::Deposit).chain(entries[1..].iter().map(|d| Action::Refund(d.clone()))).chain([action(&t)]).collect();
    agrees_on(&l, b.ledger(), &entries, &[bridge_digest(&MINT, 6)], &[&t], &acts);
    // It credits what the book credits, and has no choice in it.
    let mut s = kernel_of(&l);
    s.registry.put(&bridge_digest(&MINT, 6), [1; 32]).unwrap();
    with_entries(l.inbox, &entries, &[], |cfg| assert!(s.apply(cfg, &Sigs, &Action::Refund(entries[0].clone())).is_err()));

    // More than the accounts gave up, a mint that is not registered, tokens from an account that has none: not by the engine, nor by the book on a tape that says so.
    let refused = |f: &dyn Fn(&mut Batch) -> Result<(), StepError>| {
        let mut b = Batch::new(INST, &l);
        b.tokens(r(1), 500, back, MINT, 6).unwrap();
        f(&mut b).is_err() || b.run().is_err()
    };
    assert!(!refused(&|b| b.transaction(&send(b, 501, 200, &[(1, 0, moves(0, -200))], MINT))));
    assert!(refused(&|b| b.transaction(&send(b, 501, 201, &[(1, 0, moves(0, -200))], MINT))));
    assert!(refused(&|b| b.lay(&send(b, 501, 200, &[(1, 0, moves(0, -200))], OTHER), false)));
    assert!(refused(&|b| b.lay(&send(b, 501, 200, &[(1, 0, moves(-200, 0))], MINT), false)));
    assert!(refused(&|b| b.transaction(&send(b, 501, 501, &[(1, 0, moves(0, -501))], MINT))));
    // An entry that stays cannot be given back: the item that gives it back is refused where the record and the entry shown have room, and where the item says that one of them is not there.
    let lie = |known: u64, there: u64| {
        let mut b = Batch::new(INST, &l);
        b.tokens(r(1), 500, back, MINT, 9).unwrap();
        let at = item_at(&b, 18);
        b.tape[at + 33] = wire::token_kind(6);
        b.way(l.registry.way(&l1_key(usdc)));
        // Its pointer goes where the other's was.
        b.refs.pop();
        b.tape[at + 35] = b.tape.pop().unwrap();
        b.tape.splice(at + 36..at + 40, bridge_entry(&MINT, 6));
        b.tape[at + 40..at + 42].copy_from_slice(&[there, known]);
        b.run().map(drop)
    };
    for (known, there) in [(1, 1), (0, 1), (1, 0), (0, 0)] {
        assert_eq!(lie(known, there), Err(StepError::Refused), "{known} {there}");
    }

    // One proof, whose statement has the tokens that came and those that left.
    let (pre, dep, ex) = (l.root(), b.deposits.clone(), b.exits.clone());
    let (z, _) = b.prove(BinZkProfile::Everyday80, [5; 32]).unwrap();
    let ok = |dep: &[Crossing], ex: &[Crossing]| verify_batch_zk(&INST, &pre, dep, ex, BinZkProfile::Everyday80, &z).is_ok();
    assert!(ok(&dep, &ex));
    let last = ex.len() - 1;
    for x in [Crossing { n: 121, ..ex[last] }, Crossing { data: OTHER, ..ex[last] }, Crossing { to: r(901), ..ex[last] }, Crossing { kind: wire::token_kind(5), ..ex[last] }] {
        assert!(!ok(&dep, &[&ex[..last], &[x]].concat()), "{x:?}");
    }
}

/// An account of one secret, and what its holder does: pays lamports to itself, and has another key when that is due.
struct Lived {
    ledger: Ledger,
    keys: Keys,
    /// The account's address, which stays when its key changes.
    at: Root,
}

impl Lived {
    /// It has made `nonce` updates under its first key.
    fn new(seed: u8, nonce: u64) -> Self {
        let keys = Keys::new([seed; 32]);
        let v = VkAccount { vk: wide(&keys.vk()), floor: None, commitment: wide(&r(1)), port: vec![(NATIVE, 0)], nonce };
        Lived { ledger: Ledger::genesis(vec![(r(40), Account::Vk(v))], &[]).unwrap(), keys, at: r(40) }
    }

    fn nonce(&self, b: &Batch) -> u64 {
        b.ledger().get(&self.at).unwrap().as_vk().unwrap().nonce
    }

    fn leg(&self, b: &Batch, salt: u64) -> Option<Transaction> {
        self.leg_for(b, salt, self.nonce(b))
    }

    /// The same for the nonce `nonce`, the account's or a later one.
    fn leg_for(&self, b: &Batch, salt: u64, nonce: u64) -> Option<Transaction> {
        let (salt, moves) = ([salt, 40, 0, 0], Moves::default());
        let tx = tx_of(&salt, &[], [self.at].into_iter());
        let auth = Auth::Signed(self.keys.sign(nonce, &b.leg_digest_for(&tx, &self.at, &r(2), &moves, nonce)?)?);
        Some(Transaction { salt, legs: vec![StepLeg { key: self.at, commitment: r(2), moves, auth }], ..Transaction::default() })
    }

    /// The same payment signed once, for the nonce `nonce`, by a signature that names `last`: the last slot it is good in.
    fn leg_until(&self, b: &Batch, salt: u64, nonce: u64, last: u64) -> Option<Transaction> {
        let (salt, moves) = ([salt, 40, 0, 0], Moves::default());
        let tx = tx_of(&salt, &[], [self.at].into_iter());
        let auth = Auth::SignedUntil(self.keys.sign(nonce, &b.leg_digest_until(&tx, &self.at, &r(2), &moves, nonce, last)?)?, last);
        Some(Transaction { salt, legs: vec![StepLeg { key: self.at, commitment: r(2), moves, auth }], ..Transaction::default() })
    }

    /// What a holder does before a leg, by itself.
    fn change(&mut self, b: &mut Batch) {
        let nonce = self.nonce(b);
        let next = (0..CHOICES).map(|c| self.keys.next(nonce, c).unwrap()).find(|k| b.may_change(&self.at, &k.vk(), nonce)).unwrap();
        b.change_key(self.at, next.vk(), self.keys.changes(&self.at, &next.vk(), nonce, &INST).unwrap()).unwrap();
        self.keys = next;
    }

    /// `b` is run by the book and by L1 to one root, and is what the account goes on from.
    fn settle(&mut self, b: Batch) {
        both(&self.ledger, &b).unwrap();
        assert!(b.claims().is_empty());
        self.ledger = b.ledger().clone();
    }
}

/// Whether L1 reads `s` as the consent of the key `vk`, of the generation `generation`, to `m`.
fn consents(vk: &Root, generation: u64, m: &Root, s: &Signature) -> bool {
    use dsig_solana_wire::ledger_run::{KEY_PATH, Run, SHOWN};
    let le = |l: &[Root]| l.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let mut run = Run::consent([1; 32], [2; 32], *m, *vk, s.salt, generation);
    let items = [&[SHOWN, s.shown.len() as u8][..], &le(&s.shown), &[KEY_PATH], &le(&s.path)].concat();
    run.items(&dsig_solana_wire::keccak::HostKeccak256, &items).is_ok() && run.consents(&[2; 32], m, vk)
}

/// **An account goes on past its one-time keys.** Its holder makes 1,300 updates of it in 26 batches, more than one key can sign and past where it changes keys, and changes key when one is due, in the
/// batch of the leg after. The book and L1's run take every batch without a claim. The nonce never comes back, and no one-time key signs twice. At the end the last one-time key of the key it
/// has then takes its lamports out of a frozen vault, and that of its first key does not.
#[test]
fn an_account_goes_on_past_its_one_time_keys() {
    let mut a = Lived::new(41, 0);
    let first = a.keys.clone();
    let (mut signed, mut changes) = (std::collections::BTreeSet::new(), 0);
    for i in 0..26 {
        let mut b = Batch::new(INST, &a.ledger);
        for j in 0..50 {
            if due(a.nonce(&b)) {
                assert!(signed.insert((a.keys.vk(), a.nonce(&b) % 1_024)));
                a.change(&mut b);
                changes += 1;
            }
            assert!(signed.insert((a.keys.vk(), a.nonce(&b) % 1_024)));
            b.transaction(&a.leg(&b, i * 50 + j).unwrap()).unwrap();
        }
        a.settle(b);
    }
    let v = a.ledger.get(&a.at).unwrap().as_vk().unwrap();
    // 768 legs and the change under the first key; the 532 others under the second.
    assert_eq!((changes, v.nonce, signed.len()), (1, 1_024 + 532, 1_301));
    assert_eq!((v.vk, a.keys.generation()), (wide(&a.keys.vk()), 1));
    assert_ne!(first.vk(), a.keys.vk());
    // One secret holds the account still: who has it and the record knows the key.
    let vk = narrow(&v.vk).unwrap();
    assert_eq!(Keys::held([41; 32], &vk, v.nonce).unwrap().vk(), vk);
    assert!(Keys::held([42; 32], &vk, v.nonce).is_none());
    let m = dsig_solana_wire::wind_out::consent(&[2; 32], &a.at, &[7; 32]);
    let last = a.keys.sign_last(&m);
    assert!(consents(&vk, 1, &m, &last) && !consents(&vk, 0, &m, &last));
    assert!(!consents(&vk, 1, &m, &first.sign_last(&m)) && !consents(&vk, 0, &m, &first.sign_last(&m)));
}

/// **What is left when a holder waits too long.** The last leg of a generation leaves a change of key, the change leaves the way out, and neither the book nor L1 takes a leg or a change by a
/// one-time key that is not for it. So no account is left with nothing it can sign.
#[test]
fn a_change_of_key_is_always_left() {
    // At 1,021 a leg, and then no other.
    let mut a = Lived::new(42, 1_021);
    let mut b = Batch::new(INST, &a.ledger);
    b.transaction(&a.leg(&b, 0).unwrap()).unwrap();
    a.settle(b);
    let mut b = Batch::new(INST, &a.ledger);
    assert!(a.leg(&b, 1).is_none(), "the holder's own code signs none");
    // One that is signed all the same.
    let tx = tx_of(&r(1), &[], [a.at].into_iter());
    let m = b.leg_digest(&tx, &a.at, &r(2), &Moves::default()).unwrap();
    let salt = (0..).find(|s| dsig_solana_wire::ledger_run::digit_sum(&dsig_solana_wire::ledger_run::salted(&m, *s)) == dsig_solana_wire::ledger_run::SIG_SUM).unwrap();
    let forced = a.keys.show(1_022, &m, salt);
    assert!(sig_ok(&a.keys.vk(), 1_022, &m, &forced));
    let leg = StepLeg { key: a.at, commitment: r(2), moves: Moves::default(), auth: Auth::Signed(forced) };
    b.transaction(&Transaction { salt: r(1), legs: vec![leg], ..Transaction::default() }).unwrap();
    assert!(both(&a.ledger, &b).is_err());
    // The change is taken, and the account goes on.
    let mut b = Batch::new(INST, &a.ledger);
    a.change(&mut b);
    b.transaction(&a.leg(&b, 2).unwrap()).unwrap();
    a.settle(b);
    assert_eq!(a.ledger.get(&a.at).unwrap().as_vk().unwrap().nonce, 1_025);
    // At 1,023 there is no change either: that one-time key is the way out.
    let a = Lived::new(43, 1_023);
    let next = a.keys.next(1_023, 0).unwrap().vk();
    assert!(a.keys.changes(&a.at, &next, 1_023, &INST).is_none());
    let m = dsig_solana_wire::ledger_run::change_of(&a.keys.vk(), &a.at, &next, 1_023, &INST)[1];
    let mut b = Batch::new(INST, &a.ledger);
    b.change_key(a.at, next, a.keys.sign_last(&m)).unwrap();
    assert!(both(&a.ledger, &b).is_err());
}

/// **Nobody else changes a key, and a key of before signs nothing.** The book and L1 refuse a change that another key signed, one signed for another account's instance or another next key, and a leg
/// by the key of before; and after a change back to it, its one-time keys sign nothing, for they are of its own generation.
#[test]
fn an_old_key_is_silent() {
    let mut a = Lived::new(44, 5);
    let (old, stranger) = (a.keys.clone(), Keys::new([45; 32]));
    let next = old.next(5, 0).unwrap();
    let refused = |by: Signature| {
        let mut b = Batch::new(INST, &a.ledger);
        b.change_key(a.at, next.vk(), by).unwrap();
        assert!(both(&a.ledger, &b).is_err());
    };
    refused(stranger.changes(&a.at, &next.vk(), 5, &INST).unwrap());
    refused(old.changes(&a.at, &next.vk(), 5, &r(9)).unwrap());
    refused(old.changes(&a.at, &stranger.vk(), 5, &INST).unwrap());
    assert!(Batch::new(INST, &a.ledger).change_key(a.at, next.vk(), old.changes(&a.at, &next.vk(), 4, &INST).unwrap()).is_err(), "for a nonce that is over");
    refused(Signature { nonce: 5, ..old.changes(&a.at, &next.vk(), 4, &INST).unwrap() });
    let mut b = Batch::new(INST, &a.ledger);
    a.change(&mut b);
    a.settle(b);
    // A leg for the nonce the account has, by each one-time key of the old tree that its holder could show at that place.
    let leg_by = |a: &Lived, keys: &Keys, nonce: u64| {
        let mut b = Batch::new(INST, &a.ledger);
        let tx = tx_of(&r(3), &[], [a.at].into_iter());
        let m = b.leg_digest(&tx, &a.at, &r(2), &Moves::default()).unwrap();
        let auth = Auth::Signed(Signature { nonce: a.nonce(&b), ..keys.sign(nonce, &m).unwrap() });
        let leg = StepLeg { key: a.at, commitment: r(2), moves: Moves::default(), auth };
        b.transaction(&Transaction { salt: r(3), legs: vec![leg], ..Transaction::default() }).unwrap();
        both(&a.ledger, &b)
    };
    assert!(leg_by(&a, &old, 0).is_err() && leg_by(&a, &old, 5).is_err());
    leg_by(&a, &a.keys, 1_024).unwrap();
    // Back to the first key, in the third generation: the place is that of one it has not used, and it is no key of that nonce.
    let mut b = Batch::new(INST, &a.ledger);
    b.change_key(a.at, old.vk(), a.keys.changes(&a.at, &old.vk(), 1_024, &INST).unwrap()).unwrap();
    a.settle(b);
    assert_eq!(a.ledger.get(&a.at).unwrap().as_vk().unwrap().nonce, 2_048);
    assert!(leg_by(&a, &old, 0).is_err());
}

/// **What was signed and lost is void, and is signed again with the next one-time key.** The same payment is signed for three batches, each time for a later nonce. The last is taken, by the book and by L1,
/// and the account goes on after it; the tries before it are for nonces that are over, and the one after it is a transaction that was done. So is a change of key that leaves nonces out.
#[test]
fn a_payment_is_signed_again_with_the_next_one_time_key() {
    let mut a = Lived::new(46, 5);
    // For slots that go by without it.
    let lost: Vec<Transaction> = (5..8)
        .map(|n| {
            let mut b = Batch::new(INST, &a.ledger);
            let t = a.leg_for(&b, 1, n).unwrap();
            b.tick();
            a.settle(b);
            t
        })
        .collect();
    let mut b = Batch::new(INST, &a.ledger);
    let t = a.leg_for(&b, 1, 8).unwrap();
    b.transaction(&t).unwrap();
    // Another payment signed for a nonce left out, in this very batch, and the first one again for a later nonce.
    assert!(b.clone().transaction(&a.leg_for(&b, 2, 7).unwrap()).is_err() && b.clone().transaction(&a.leg_for(&b, 1, 9).unwrap()).is_err());
    assert!(lost.iter().all(|t| b.clone().transaction(t).is_err()));
    a.settle(b);
    assert_eq!(a.ledger.get(&a.at).unwrap().as_vk().unwrap().nonce, 9);
    // One signed for a slot that is over is no signature, though its nonce is still to come.
    let mut b = Batch::new(INST, &a.ledger);
    let late = a.leg_for(&b, 3, 12).unwrap();
    b.tick();
    b.transaction(&late).unwrap();
    assert!(both(&a.ledger, &b).is_err());
    // A signature for one nonce that says another.
    let mut b = Batch::new(INST, &a.ledger);
    let mut t = a.leg_for(&b, 3, 12).unwrap();
    let Auth::Signed(s) = &mut t.legs[0].auth else { unreachable!() };
    s.nonce = 11;
    b.transaction(&t).unwrap();
    assert!(both(&a.ledger, &b).is_err());
    // The nonce of a generation that signs changes alone, from where the account stands.
    let mut b = Batch::new(INST, &a.ledger);
    let next = a.keys.next(9, 0).unwrap();
    b.change_key(a.at, next.vk(), a.keys.changes(&a.at, &next.vk(), 1_022, &INST).unwrap()).unwrap();
    a.keys = next;
    b.transaction(&a.leg_for(&b, 4, 1_100).unwrap()).unwrap();
    a.settle(b);
    assert_eq!(a.ledger.get(&a.at).unwrap().as_vk().unwrap().nonce, 1_101);
}

/// **Whoever signs once is taken at the first try, while the ledger goes on.** A payment's signature names the last slot that it is good in. Four batches go by before one takes it, and the book and
/// L1 take it there, in the last slot it names: one one-time key was used, and the account is at the next nonce. Nobody takes it twice, in that batch or in a later one within the slots it names,
/// under its own nonce or under the one the account has come to. It is no signature in a slot after the one it names: its maker refuses it, and the program refuses a tape that gives it a later
/// slot. Neither takes it for a slot that it does not name.
#[test]
fn a_signature_names_the_last_slot_it_is_good_in() {
    let mut a = Lived::new(47, 5);
    let from = a.ledger.slot;
    let wait = |a: &mut Lived, batches: u64| {
        for _ in 0..batches {
            let mut b = Batch::new(INST, &a.ledger);
            b.tick();
            a.settle(b);
        }
    };
    // Signed once, before any of these batches, for the account's nonce; and a second for the nonce after it, of the account as the first leaves it.
    let mut then = Batch::new(INST, &a.ledger);
    let once = a.leg_until(&then, 1, 5, from + 5).unwrap();
    then.transaction(&once).unwrap();
    let far = a.leg_until(&then, 2, 6, from + 9).unwrap();
    wait(&mut a, 4);
    // The fifth batch is of the last slot that the first names.
    let mut b = Batch::new(INST, &a.ledger);
    b.tick();
    assert_eq!(b.ledger().slot, from + 5);
    b.transaction(&once).unwrap();
    assert!(b.clone().transaction(&once).is_err(), "twice in one batch");
    // The second, signed for the nonce after it, goes in behind it though four slots are left to it.
    b.transaction(&far).unwrap();
    a.settle(b);
    assert_eq!(a.ledger.get(&a.at).unwrap().as_vk().unwrap().nonce, 7);
    // Again, in a slot that the second still names: its nonce is over and its transaction is done. A tape that says it is for the nonce the account has come to is no signature of that one.
    let mut b = Batch::new(INST, &a.ledger);
    b.tick();
    assert_eq!(b.clone().transaction(&far), Err(StepError::Shape("a nonce that the account has gone past, or one that its key does not have")));
    let mut again = far.clone();
    let Auth::SignedUntil(s, _) = &mut again.legs[0].auth else { unreachable!() };
    s.nonce = 7;
    again.salt = [3, 40, 0, 0];
    b.transaction(&again).unwrap();
    assert!(both(&a.ledger, &b).is_err(), "a signature that was taken, under the next nonce");
    // One slot after the last that a signature names it is none. The slot is from + 6 here.
    let late = a.leg_until(&Batch::new(INST, &a.ledger), 4, 7, from + 6).unwrap();
    wait(&mut a, 1);
    let mut b = Batch::new(INST, &a.ledger);
    b.tick();
    assert_eq!(b.ledger().slot, from + 7);
    assert_eq!(b.clone().transaction(&late), Err(StepError::Shape("a signature of a slot that is over")));
    // Whoever makes the batch says that it names this slot, or a later one: the program reads the signature, which is of neither.
    for named in [from + 7, from + 8] {
        let mut forged = late.clone();
        let Auth::SignedUntil(_, last) = &mut forged.legs[0].auth else { unreachable!() };
        *last = named;
        let mut c = b.clone();
        c.transaction(&forged).unwrap();
        assert!(both(&a.ledger, &c).is_err(), "a signature of slot {} taken as of slot {named}", from + 6);
    }
    // And one that names a slot is not taken as of the batch's own, which it would be without the slot it names.
    let ahead = a.leg_until(&b, 5, 7, from + 9).unwrap();
    let mut bare = ahead.clone();
    bare.legs[0].auth = Auth::Signed(ahead.legs[0].auth.signature().unwrap().clone());
    let mut c = b.clone();
    c.transaction(&bare).unwrap();
    assert!(both(&a.ledger, &c).is_err());
    // As it was signed, it is taken.
    b.transaction(&ahead).unwrap();
    a.settle(b);
    assert_eq!(a.ledger.get(&a.at).unwrap().as_vk().unwrap().nonce, 8);
    // No change of key names a slot.
    let mut b = Batch::new(INST, &a.ledger);
    let next = a.keys.next(8, 0).unwrap();
    let by = a.keys.changes(&a.at, &next.vk(), 8, &INST).unwrap();
    assert_eq!(b.upgrade(a.at, next.vk(), Auth::SignedUntil(by, from + 20)), Err(StepError::Shape("a change of key names no slot")));
}

/// Whether the program itself takes the tape, whatever ledger its maker says it ends in.
fn program_takes(b: &Batch) -> bool {
    let t = b.proving_tape();
    step_book().execute_with_args(0, 0, 0, &t.inst, FUEL, t.pre, t.arena()).is_ok_and(|e| e.statement.outcome == SemOutcome::Ok)
}

/// **Nobody uses up the nonces of an account that they do not hold.** A leg that is left as a claim, as a pool's is, has the nonce that the batch's maker writes. It may leave out what the generation of the
/// account's key has, and the account goes on; one that leaves out all to the end, or a single one more than the generation has, is refused, by the kernel, by the batch and by the program on a tape that says so.
/// So is a change of key. Before, two such legs left an account that nothing could be done with.
#[test]
fn the_last_nonce_is_nobodys_to_name() {
    let v = VkAccount { vk: wide(&r(77)), floor: None, commitment: wide(&r(1)), port: vec![(NATIVE, 0)], nonce: 7 };
    let next = keys(1).vk();
    let from = Ledger::genesis(vec![(r(40), Account::Vk(v))], &[next]).unwrap();
    let leg = |salt, auth| Transaction { salt: r(salt), legs: vec![StepLeg { key: r(40), commitment: r(2), moves: Moves::default(), auth }], ..Transaction::default() };
    for n in [u64::MAX - 1, u64::MAX, 1_024, 6] {
        let mut b = Batch::new(INST, &from);
        assert!(b.clone().transaction(&leg(1, Auth::ClaimedFor(n))).is_err() && b.upgrade(r(40), next, Auth::ClaimedFor(n)).is_err(), "{n}");
    }
    // The word of the tape, whoever wrote it. The leg is the last item but the transaction's end; the change of key is alone.
    let mut one = Batch::new(INST, &from);
    one.transaction(&leg(1, Auth::Claimed)).unwrap();
    let mut change = Batch::new(INST, &from);
    change.upgrade(r(40), next, Auth::Claimed).unwrap();
    for (b, at) in [(&one, 20 + 4 + 12 + 4), (&change, 20 + 4)] {
        assert_eq!((b.tape[at + 9], b.tape[at + 31]), (7, 0), "the account's nonce, and none left out");
        let with = |skip: u64| {
            let mut b = b.clone();
            b.tape[at + 31] = skip << 1;
            program_takes(&b)
        };
        assert!(with(0) && with(1_016));
        for skip in [1_017, 1_018, 1 << 20, (1 << 63) - 8, (1 << 63) - 1] {
            assert!(!with(skip), "{skip}");
        }
    }
    // The account goes on from the last of its generation, by a leg and by a change of key.
    let mut b = Batch::new(INST, &from);
    b.transaction(&leg(1, Auth::ClaimedFor(1_023))).unwrap();
    b.transaction(&leg(2, Auth::Claimed)).unwrap();
    b.upgrade(r(40), next, Auth::Claimed).unwrap();
    b.run().unwrap();
    assert_eq!(b.ledger().get(&r(40)).unwrap().as_vk().unwrap().nonce, 2_048);
}

/// **A signature for another generation is none, though the key is of that generation.** An account at the nonce 5 has a key whose one-time keys are of the next generation. The program and L1 refuse its
/// leg for the nonce 1,030; with the same items, an account that has come to 1,026 goes on.
#[test]
fn a_signature_stays_in_the_accounts_generation() {
    let mut a = Lived::new(47, 1_024);
    a.keys = Keys::new([47; 32]).next(0, 0).unwrap();
    let at = |nonce| {
        let v = VkAccount { vk: wide(&a.keys.vk()), floor: None, commitment: wide(&r(1)), port: vec![(NATIVE, 0)], nonce };
        Ledger::genesis(vec![(a.at, Account::Vk(v))], &[]).unwrap()
    };
    let signed = Lived { ledger: at(1_024), keys: a.keys.clone(), at: a.at };
    let mut b = Batch::new(INST, &signed.ledger);
    b.transaction(&signed.leg_for(&b, 1, 1_030).unwrap()).unwrap();
    both(&signed.ledger, &b).unwrap();
    // The items of that batch on another ledger, whose tree has the same siblings.
    let on = |nonce: u64| {
        let from = at(nonce);
        let mut c = Batch::new(INST, &from);
        let leg = 20 + 4 + 12 + 4;
        assert_eq!((b.tape[leg + 9], b.tape[leg + 31]), (1_024, 6 << 1 | 1));
        c.tape.truncate(20);
        c.tape.extend(&b.tape[20..]);
        (c.far, c.refs, c.far_refs, c.ways) = (b.far.clone(), b.refs.clone(), b.far_refs.clone(), b.ways.clone());
        (c.tape[leg + 9], c.tape[leg + 31]) = (nonce, (1_030 - nonce) << 1 | 1);
        (program_takes(&c), on_l1(&from, &c).is_ok_and(|r| r.c.idle()))
    };
    assert_eq!(on(1_026), (true, true));
    assert_eq!((on(5), on(1_023)), ((false, false), (false, false)));
}

/// What a holder signs for next ([`plan`]), over whatever it signed and nobody took: no nonce twice for a leg, a change for one of its own, and always something.
#[test]
fn a_holder_has_a_next() {
    use super::{CHANGE_PLACES, JUMP, Plan, plan, plan_shared};
    let leg = |leg| Some(Plan { change: None, leg });
    assert_eq!((plan(0, Some(&[]), 0, 9), plan(0, Some(&[0, 1]), 0, 9), plan(2, Some(&[0, 1]), 0, 9)), (leg(0), leg(2), leg(2)));
    // Who has no list does not know that nothing was signed, though the ledger has seen nothing: its first message is a change of key.
    assert_eq!(plan(0, None, 0, 5), Some(Plan { change: Some(1_022), leg: 1_029 }));
    // Somebody else has signed; the draw says where the next key begins.
    assert_eq!(plan(3, Some(&[0, 1]), 0, JUMP + 9), Some(Plan { change: Some(1_022), leg: 1_033 }));
    // The change was lost: it is the same one, and the leg after it another.
    assert_eq!(plan(3, Some(&[0, 1, 1_022, 1_033]), 0, 77), Some(Plan { change: Some(1_022), leg: 1_034 }));
    assert_eq!(plan(3, Some(&[0, 1, 1_022, 1_033]), 1, 77), Some(Plan { change: Some(1_021), leg: 1_034 }));
    assert_eq!(plan(1_035, Some(&[0, 1, 1_022, 1_033, 1_034]), 0, 77), leg(1_035));
    // By many tries that were lost the change comes sooner.
    let tries: Vec<u64> = (0..768).collect();
    assert_eq!(plan(0, Some(&tries), 0, 0), Some(Plan { change: Some(1_022), leg: 1_024 }));
    assert_eq!((plan(1_010, Some(&[1_009]), 0, 0).unwrap().change, plan(1_023, Some(&[1_022]), 0, 0)), (Some(1_022), None));
    // Any account, whatever is lost: what is signed is new, or a change.
    let (mut now, mut signed) = (0, vec![]);
    for i in 0..5_000u64 {
        let p = plan(now, Some(&signed), 0, i * 7).unwrap();
        assert!(!signed.contains(&p.leg) && p.leg >= now && p.leg % 1_024 < CHANGE_PLACES && p.change.is_none_or(|c| c % 1_024 == 1_022 && c >= now));
        signed.extend(p.change);
        signed.push(p.leg);
        if i % 5 == 0 {
            now = p.leg + 1;
        }
    }
    assert!(now > 4 * 1_024);
    assert_eq!((plan_shared(1, &[], 5), plan_shared(1, &[70], 5), plan_shared(1, &[0], 5)), (70, 71, 70));
}

/// A transaction's digest is of its accounts and exits. What the other accounts gain and the fee are in no leg's claim: only that all of it sums to nothing. So a proof of a payout that names its
/// transaction ([`closing::Place`]) says who is in it, and not that they are paid, unless they sign for their own gain, or it is an exit.
#[test]
fn a_leg_names_who_is_beside_it_and_not_what_they_gain() {
    let mut from = Batch::new(INST, &ledger());
    from.deposit(r(1), 1_000).unwrap();
    let from = from.ledger().clone();
    let leg = |key, commitment, n, auth| StepLeg { key, commitment, moves: Moves::lamports(n), auth };
    let after = |gets, fee| {
        let mut b = Batch::new(INST, &from);
        let legs = vec![leg(r(1), r(101), -100, Auth::Claimed), leg(r(2), r(102), gets, Auth::Claimed)];
        b.transaction(&Transaction { salt: r(70), legs, fee, ..Transaction::default() }).unwrap();
        (program_takes(&b), b.claims()[0].digest(&INST), b.ledger().fees - from.fees)
    };
    let paid = after(100, 0);
    assert!(paid.0 && paid.1.is_some());
    assert_eq!(after(0, 100), (true, paid.1, 100));
    assert!(!after(0, 0).0);
    // Nor does who pays sign what state the other goes to. Where that matters it has to be in the salt, and whoever takes the other's leg has to open it.
    let signature = {
        let b = Batch::new(INST, &from);
        let tx = tx_of(&r(71), &[], [r(1), r(2)].into_iter());
        keys(0).sign(0, &b.leg_digest(&tx, &r(1), &r(101), &Moves::lamports(-100)).unwrap()).unwrap()
    };
    for state in [r(102), r(103)] {
        let mut b = Batch::new(INST, &from);
        let legs = vec![leg(r(1), r(101), -100, Auth::Signed(signature.clone())), leg(r(2), state, 100, Auth::Claimed)];
        b.transaction(&Transaction { salt: r(71), legs, ..Transaction::default() }).unwrap();
        assert!(program_takes(&b));
    }
}

use panzk_orders::solana_squared::step::test_support::{TestKey, TestSignature};


/// Kills N31 (`State::apply` `n > net(vault)`), N32 (`State::apply` `fees.checked_sub`),
/// N33 (`Batch::draw` `MAX_EXITS`), N34 (`Batch::draw` vault underflow), and N35 (`Ledger::replay` tag 21 underflow).
#[test]
fn draw_rejects_kernel_overdraw_vault_underflow_max_exits_and_corrupt_replay() {
    use crate::solana_squared::Refused;

    let mut from = ledger();
    from.vault = 1_000;
    from.fees = 500;

    // Positive control: kernel accepts valid draw <= fees <= vault.
    let s_ok = with_entries(from.inbox, &[], &[], |cfg| kernel_of(&from).apply(cfg, &Sigs, &Action::Draw(200))).unwrap();
    assert_eq!((s_ok.fees, s_ok.vault), (300, vec![(NATIVE, 800)]));

    // Kills N32: kernel Action::Draw with n > fees (but n <= vault) MUST fail with Refused::Amount!
    let err_n32 = with_entries(from.inbox, &[], &[], |cfg| kernel_of(&from).apply(cfg, &Sigs, &Action::Draw(501)));
    assert_eq!(err_n32.unwrap_err(), Refused::Amount, "kernel Action::Draw MUST reject n > fees (N32)");

    // Kills N31: kernel Action::Draw with n <= fees but n > vault MUST fail with Refused::Vault!
    let mut low_vault = from.clone();
    low_vault.vault = 100;
    low_vault.fees = 500;
    let err_n31 = with_entries(low_vault.inbox, &[], &[], |cfg| kernel_of(&low_vault).apply(cfg, &Sigs, &Action::Draw(200)));
    assert_eq!(err_n31.unwrap_err(), Refused::Vault, "kernel Action::Draw MUST reject n > vault (N31)");

    // Kills N34: Batch::draw with n <= fees but n > vault MUST return Err!
    let mut b_low = Batch::new(INST, &low_vault);
    assert!(b_low.draw(200).is_err(), "Batch::draw MUST reject n > vault even when n <= fees (N34)");

    // Kills N33: Batch::draw exceeding MAX_EXITS MUST return Err!
    let mut rich = from.clone();
    rich.fees = (MAX_EXITS as u64) + 10;
    rich.vault = rich.fees + 10;
    let mut b_cap = Batch::new(INST, &rich);
    for _ in 0..MAX_EXITS {
        b_cap.draw(1).unwrap();
    }
    assert!(b_cap.draw(1).is_err(), "Batch::draw MUST reject draw beyond MAX_EXITS (N33)");

    // Kills N35: Ledger::replay tag 21 MUST reject an overdrawn amount (not saturate fees/vault to 0)!
    let mut b_good = Batch::new(INST, &from);
    b_good.draw(from.fees).unwrap();
    let mut bad_pub = b_good.published();
    // Bump the single tag-21 item's drawn amount by +1 in published batch bytes:
    // Each published item is (tag: u8, words: [u64; 32]); locate tag 21 with word[0] == from.fees.
    let needle = [&[21u8][..], &from.fees.to_le_bytes()].concat();
    let pos = bad_pub
        .windows(needle.len())
        .position(|w| w == needle.as_slice())
        .expect("published batch must contain tag-21 draw item");
    bad_pub[pos + 1..pos + 9].copy_from_slice(&(from.fees + 1).to_le_bytes());
    assert!(
        from.clone().replay(&bad_pub).is_err(),
        "Ledger::replay tag 21 MUST reject draw > fees/vault instead of saturating (N35)"
    );
}
