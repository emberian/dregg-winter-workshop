// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program against the kernel, item by item.
use super::*;
use crate::solana_squared::{Action, Backend, Deposit, Evidence, Exec, Key, Leg, LegStatement, Rules, State, SvmStatement};

const USD: u64 = 7;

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
    accounts.push((r(5), Account::Mint { lamports: 0, asset: USD, supply: 0, data: wide(&r(8)) }));
    accounts.push((r(6), sol(Some((USD, 0)))));
    Ledger::genesis(accounts, &[keys(1).vk(), r(77)]).unwrap()
}

const INST: Root = [11, 22, 33, 44];

fn signed(b: &Batch, owner: u8, salt: Root, legs: &[(Root, Root, Moves)], i: usize) -> StepLeg {
    let tx = tx_of(&salt, legs.iter().map(|g| g.0));
    let (key, commitment, moves) = legs[i];
    let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
    let m = b.leg_digest(&tx, &key, &commitment, &moves).unwrap();
    let s = keys(owner).sign(nonce, &m).unwrap();
    assert!(sig_ok(&keys(owner).vk(), nonce, &m, &s));
    StepLeg { key, commitment, moves, auth: Auth::Signed(s) }
}

/// `owner`s of `legs` sign a transaction.
fn transfer(b: &mut Batch, salt: Root, legs: &[(u8, Root, Root, Moves)], exits: Vec<(Root, u64)>, fee: u64) -> Transaction {
    let of: Vec<_> = legs.iter().map(|g| (g.1, g.2, g.3)).collect();
    let legs = (0..legs.len()).map(|i| signed(b, legs[i].0, salt, &of, i)).collect();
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
fn with_rules<R>(first: u64, deposits: &[(Root, u64)], txs: &[&Transaction], f: impl FnOnce(&Rules<'_>) -> R) -> R {
    let deposits: Vec<_> = deposits.iter().map(|(k, n)| Deposit { asset: NATIVE, amount: *n, to: wide(k) }).collect();
    let touches = |t: &Transaction| t.writes.iter().map(|w| wide(&w.0)).chain(t.legs.iter().map(|g| wide(&g.key))).collect();
    let named: BTreeMap<Digest, Vec<Key>> = txs.iter().map(|t| (wide(&t.digest()), touches(t))).collect();
    f(&Rules {
        bridged: &|a| a == NATIVE,
        asset_of: &|k| (*k == wide(&r(5))).then_some(USD),
        first,
        deposits: &deposits,
        empty: [0; 50],
        names: &|tx| named.get(tx).cloned(),
        handover_tx: &|k, n, vk| wide(&chain(&[narrow(k).unwrap(), narrow(vk).unwrap(), [3, n, 0, 0]])),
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
        exits: t.exits.iter().map(|e| (NATIVE, e.1)).collect(),
        fee: t.fee,
    })
}

/// Run `acts` through the kernel and compare every account and counter with `l`.
fn agrees(from: &Ledger, l: &Ledger, deposits: &[(Root, u64)], txs: &[&Transaction], acts: &[Action<Option<Signature>>]) {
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
    let c = transfer(&mut b, r(71), &[(1, r(2), r(103), Moves::lamports(-250))], vec![(r(900), 250)], 0);
    b.transaction(&c).unwrap();
    let acts = vec![Action::Deposit, action(&a), Action::Tick, action(&c)];
    (b, vec![a, c], acts)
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
            assert_eq!((r.c.acts, r.c.exits, r.c.exits_total), (e.statement.outs[0], b.exits.len() as u64, b.exits.iter().map(|e| e.1).sum()));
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
    assert_eq!(exec.statement.outs[5..9], flows(1, &[(r(1), 1_000)]));
    assert_eq!(exec.statement.outs[9..13], flows(2, &[(r(900), 250)]));
    agrees(&from, &b.ledger, &b.deposits, &txs.iter().collect::<Vec<_>>(), &acts);
}

/// Writes with a mint, legs left as claims that move the ledger's own token, and an upgrade under a floor.
#[test]
fn claims_are_what_the_program_does_not_check() {
    let from = ledger();
    let mut b = Batch::new(INST, &from);
    b.deposit(r(1), 1_000).unwrap();
    let sol = |lamports, n| Account::Svm { lamports, token: Some((USD, n)), data: wide(&r(9)) };
    let mint = |supply| Account::Mint { lamports: 0, asset: USD, supply, data: wide(&r(8)) };
    let new = Account::Svm { lamports: 40, token: None, data: wide(&r(10)) };
    let leg = |key, lamports, amount| {
        let moves = Moves { lamports, asset: if amount == 0 { 0 } else { USD }, amount };
        StepLeg { key, commitment: r(200), moves, auth: Auth::Claimed }
    };
    let t = Transaction {
        salt: r(80),
        writes: vec![(r(5), mint(500)), (r(6), sol(60, 300)), (r(12), new)],
        legs: vec![leg(r(1), -110, 0), leg(r(3), 0, 200)],
        exits: vec![(r(901), 3)],
        fee: 7,
    };
    b.transaction(&t).unwrap();
    b.upgrade(r(4), keys(1).vk()).unwrap();
    let exec = b.run().unwrap();
    let mid = b.claims.iter().map(|c| chain(c)).collect::<Vec<_>>();
    // The mint's asset, two legs, the evidence, the present key's consent, the floor.
    assert_eq!(mid.len(), 6);
    assert_eq!(exec.statement.outs[1..5], chain(&mid));
    assert_eq!(exec.statement.outs[0], 3);
    assert_eq!(b.ledger.get(&r(3)).unwrap().as_vk().unwrap().port, vec![(NATIVE, 0), (USD, 200)]);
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
    let s = with_rules(0, &[(r(1), 1_000)], &[&t], |cfg| kernel_of(&from).apply_all(cfg, &Any, &acts)).unwrap();
    // Done under one digest: the transaction's, and the book's of the upgrade.
    let u = chain(&[r(4), keys(1).vk(), [3, 0, 0, 0]]);
    for tx in [t.digest(), u] {
        assert!(b.ledger.is_done(&tx) && s.done.get(&wide(&tx)).unwrap().is_some());
    }
    assert!(s.accounts.iter().eq(kernel_of(&b.ledger).accounts.iter()));
    assert_eq!((s.vault, s.fees), (vec![(NATIVE, 997)], 7));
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
    let make = |a: i64, c: i64, exits: Vec<(Root, u64)>, fee| {
        let mut b = Batch::new(INST, &from);
        transfer(&mut b, r(70), &[(0, r(1), r(101), Moves::lamports(a)), (1, r(2), r(102), Moves::lamports(c))], exits, fee)
    };
    let refused = Err(StepError::Refused);
    let good = make(-305, 300, vec![], 5);
    assert_eq!(run(&good), Ok(()));
    // Lamports from nowhere, by a leg, by an exit and by the fee, though every owner signed.
    assert_eq!(run(&make(-305, 301, vec![], 5)), refused);
    assert_eq!(run(&make(-305, 300, vec![(r(900), 6)], 0)), refused);
    assert_eq!(run(&make(-305, 300, vec![], 4)), refused);
    // More than the account holds: its owner signed, and the kernel has no such account to leave.
    assert!(run(&make(-1_001, 1_001, vec![], 0)).is_err());
    // A signature on other words; of another key; a leg nobody authorized is a claim, not a refusal.
    let mut other = good.clone();
    other.legs[0].commitment = r(5);
    assert_eq!(run(&other), refused);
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
    let bad = Transaction { salt: r(1), writes: vec![(r(5), Account::Mint { lamports: 5, asset: USD, supply: 0, data: wide(&r(8)) })], ..Transaction::default() };
    assert_eq!(run(&bad), refused);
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
    let ok = |pre: &Root, dep: &[(Root, u64)], ex: &[(Root, u64)], z: &BatchZk| verify_batch_zk(&INST, pre, dep, ex, BinZkProfile::Everyday80, z).is_ok();
    let t = std::time::Instant::now();
    assert!(ok(&pre, &dep, &ex, &z));
    println!("verified in {:?}", t.elapsed());
    assert!(!ok(&after.root(), &dep, &ex, &z));
    assert!(!ok(&pre, &[(r(1), 1_001)], &ex, &z));
    assert!(!ok(&pre, &dep, &[(r(900), 251)], &z));
    assert!(!ok(&pre, &dep, &[(r(901), 250)], &z));
    assert!(!ok(&pre, &dep, &[], &z));
    let with = |f: &dyn Fn(&mut BatchZk)| {
        let mut z = z.clone();
        f(&mut z);
        z
    };
    assert!(!ok(&pre, &dep, &ex, &with(&|z| z.post[0] ^= 1)));
    assert!(!ok(&pre, &dep, &ex, &with(&|z| z.acts = 5)));
    assert!(!ok(&pre, &dep, &ex, &with(&|z| z.claims.push(vec![r(1)]))));
    assert!(verify_batch_zk(&[1; 4], &pre, &dep, &ex, BinZkProfile::Everyday80, &z).is_err());
}
