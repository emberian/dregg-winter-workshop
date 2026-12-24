// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ledgers in ledgers, settled by L1's own code. The batches run the program; the proofs are checked where one is made (`solana-squared-node`), and here a finished check is written down as L1 leaves it.

use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer as _, SigningKey};

use super::super::l1_claims::{digest, rehearse, script};
use super::super::{Batch, Keys, Ledger, account, claims::stripped};
use super::*;
use crate::solana_squared::evidence::VkDesc;
use crate::solana_squared::{Account, NATIVE, net};

const KEY: [u8; 32] = [0xA1; 32];

fn code() -> Code {
    Code { keys: vec![[9; 32], KEY] }
}

fn parent() -> StepChain {
    StepChain { id: wide(&[0x55; 4]), profile: BinZkProfile::Standard128, solana: None, floors: None }
}

/// A receiver that has checked what [`proved`] made.
fn world() -> World {
    let w = World::default();
    w.l1_keys.keys.lock().unwrap().insert(KEY, L1Key { key: vec![], book: vec![] }.into());
    w
}

/// A proof of `batch` that `w` finished the check of: its words are of what it says.
fn proved(w: &World, batch: &Batch) -> Vec<u64> {
    let s = batch.run().unwrap().statement;
    let st = [&[s.entry_region as u64, s.arg0, s.arg1, s.fuel_limit][..], &s.pre_root, &[s.ret0, s.fuel_out, 0], &s.settled_root, &s.args, &s.outs].concat();
    let check = l1::finished(&KEY, &st.clone().try_into().unwrap());
    let name = HostKeccak256.keccak256_slices(&[&KEY, machine::bytes(&st)]);
    w.l1_keys.checked.lock().unwrap().push((name, check.into()));
    st
}

/// A ledger, its children by their accounts, and whoever makes its batches.
struct Desk {
    of: StepChain,
    ledger: Ledger,
}

struct Payer {
    key: SigningKey,
    at: Root,
}

fn holds(l: &Ledger, k: &Root) -> i128 {
    l.get(k).map_or(0, |a| net(&a.holds(), NATIVE))
}

impl Payer {
    fn new(n: u8) -> (Self, Root) {
        let key = SigningKey::from_bytes(&[n; 32]);
        let vk = narrow_vk(&VkDesc::Signer(key.verifying_key().to_bytes()));
        (Payer { at: super::super::home_of(&vk, None, &ZERO, 0), key }, vk)
    }

    /// Its leg of `tx`, which its holder signs, and what shows that.
    fn leg(&self, b: &Batch, tx: &Root, lamports: i64) -> (StepLeg, Proof) {
        let moves = Moves::lamports(lamports);
        let m = wide(&b.leg_digest(tx, &self.at, &ZERO, &moves).unwrap());
        let desc = VkDesc::Signer(self.key.verifying_key().to_bytes());
        (StepLeg { key: self.at, commitment: ZERO, moves, auth: Auth::Claimed }, Proof::Signed { desc, signature: self.key.sign(&m).to_bytes() })
    }
}

fn narrow_vk(d: &VkDesc) -> Root {
    short(&d.digest())
}

/// Open the account of `who` and the child's in `b`.
fn opened(b: &mut Batch, who: Root, child: bool) -> Option<Root> {
    b.register(who).unwrap();
    b.create(who, None, ZERO, 0).unwrap();
    child.then(|| {
        b.register(code().vk()).unwrap();
        b.create(code().vk(), None, Ledger::default().root(), 0).unwrap()
    })
}

/// `payer` sends `n` down to `to` in the child at `key`, whose batch from `below` has `more` after that.
#[allow(clippy::too_many_arguments)]
fn down(w: &World, of: &StepChain, b: &mut Batch, below: &Ledger, key: Root, payer: &Payer, to: Root, n: u64, more: impl FnOnce(&mut Batch) -> Vec<Proof>) -> (Vec<Proof>, Ledger) {
    let child = super::below(of, &key);
    let mut c = Batch::new(child.instance(), below);
    c.deposit_back(to, n, payer.at).unwrap();
    let shown = more(&mut c);
    let s = Settles { key, number: 1, touched: vec![payer.at, key], deposits: vec![entry(to, n, &payer.at)], exits: c.exits().to_vec() };
    let (leg, signed) = payer.leg(b, &s.tx(), -(n as i64));
    let proof = proved(w, &c);
    let shows = ChildLeg { code: code(), settles: s.clone(), under: KEY, proof, claims: c.claims().to_vec(), shown };
    b.transaction(&s.transaction(c.ledger().root(), vec![leg], 0).unwrap()).unwrap();
    (vec![signed, Proof::Child(Box::new(shows))], c.ledger().clone())
}

/// Receive a batch as a node does, and as L1 does: the claims L1 establishes are the ones the proof names.
fn received(w: &World, of: &StepChain, b: &Batch, shown: &[Proof]) -> Result<(), String> {
    b.runs().map_err(|e| format!("{e:?}"))?;
    assert!(stripped(w, of, b.claims(), shown)?.is_empty());
    let s = script(w, of, b.claims(), shown, &Default::default())?;
    assert_eq!(rehearse(w, of, &s, &Default::default())?, digest(of, b.claims()).unwrap());
    Ok(())
}

/// Alice puts lamports into a ledger, through it into one inside it, and through that into a third, in one batch at the top; and has them out again in the next, as an account of the first and on Solana.
#[test]
fn lamports_go_three_ledgers_down_and_come_up() {
    let (w, top) = (world(), Desk { of: parent(), ledger: Ledger::genesis(vec![], &[]).unwrap() });
    let (alice, vk) = Payer::new(7);
    let mut b = Batch::new(top.of.instance(), &top.ledger);
    let l2 = opened(&mut b, vk, true).unwrap();
    b.deposit(alice.at, 1_000).unwrap();
    let one = super::below(&top.of, &l2);
    let (mut l3, mut grand) = ([0; 4], Ledger::default());
    let (shown, child) = down(&w, &top.of, &mut b, &Ledger::default(), l2, &alice, alice.at, 900, |c| {
        // The first entry made a plain account there: hers is opened in its place, with what came.
        l3 = opened(c, vk, true).unwrap();
        let (shown, g) = down(&w, &one, c, &Ledger::default(), l3, &alice, alice.at, 700, |g| {
            opened(g, vk, false);
            vec![]
        });
        grand = g;
        shown
    });
    received(&w, &top.of, &b, &shown).unwrap();
    let top = Desk { ledger: b.ledger().clone(), ..top };
    assert_eq!([holds(&top.ledger, &alice.at), holds(&top.ledger, &l2), holds(&child, &alice.at), holds(&child, &l3), holds(&grand, &alice.at)], [100, 900, 200, 700, 700]);
    assert_eq!((child.vault, grand.vault), (900, 700));

    // Up: 300 land in the ledger above hers, and 50 go all the way.
    let two = super::below(&one, &l3);
    let sol = [0x50; 4];
    let mut g = Batch::new(two.instance(), &grand);
    let exits = vec![Crossing::value(sol, 50)];
    let t = |exits: Vec<Crossing>, b: &Batch, who: &Payer, n: i64| {
        let tx = tx_of(&[4; 4], &exits, [who.at].into_iter());
        let (leg, p) = who.leg(b, &tx, -n);
        (Transaction { salt: [4; 4], legs: vec![leg], exits, ..Default::default() }, p)
    };
    let (out, g_shown) = t(exits.clone(), &g, &alice, 50);
    g.transaction(&out).unwrap();
    // It is passed on by the middle ledger, whose batch has an exit of the same lamports for the same address.
    let mut c = Batch::new(one.instance(), &child);
    let s = Settles { key: l3, number: 2, touched: vec![l3], deposits: vec![], exits: exits.clone() };
    let proof = proved(&w, &g);
    let shows = ChildLeg { code: code(), settles: s.clone(), under: KEY, proof, claims: g.claims().to_vec(), shown: vec![g_shown] };
    c.transaction(&s.transaction(g.ledger().root(), vec![], 0).unwrap()).unwrap();
    assert_eq!(c.exits(), exits);
    let c_shown = vec![Proof::Child(Box::new(shows))];
    let mut b = Batch::new(top.of.instance(), &top.ledger);
    let s = Settles { key: l2, number: 2, touched: vec![l2], deposits: vec![], exits: exits.clone() };
    let proof = proved(&w, &c);
    let shows = ChildLeg { code: code(), settles: s.clone(), under: KEY, proof, claims: c.claims().to_vec(), shown: c_shown };
    b.transaction(&s.transaction(c.ledger().root(), vec![], 0).unwrap()).unwrap();
    assert_eq!(b.exits(), exits);
    received(&w, &top.of, &b, &[Proof::Child(Box::new(shows.clone()))]).unwrap();
    // Without what shows the grandchild's leg, or with another proof in its place, nobody takes it.
    let bare = ChildLeg { shown: vec![], ..shows.clone() };
    assert!(received(&w, &top.of, &b, &[Proof::Child(Box::new(bare))]).unwrap_err().contains("0 proofs of 1 claims"));
    let hidden = ChildLeg { claims: vec![], shown: vec![], ..shows };
    assert!(received(&w, &top.of, &b, &[Proof::Child(Box::new(hidden))]).unwrap_err().contains("Program"));

    // Landing: 300 of the middle ledger's for her account at the top.
    let mut d = Batch::new(one.instance(), c.ledger());
    let (out, p) = t(vec![landing(alice.at, 100)], &d, &alice, 100);
    d.transaction(&out).unwrap();
    let mut e = Batch::new(top.of.instance(), b.ledger());
    let s = Settles { key: l2, number: 3, touched: vec![l2, alice.at], deposits: vec![], exits: d.exits().to_vec() };
    let (home, signed) = alice.leg(&e, &s.tx(), 95);
    e.transaction(&s.transaction(d.ledger().root(), vec![home], 5).unwrap()).unwrap();
    let shows = ChildLeg { code: code(), settles: s, under: KEY, proof: proved(&w, &d), claims: d.claims().to_vec(), shown: vec![p] };
    received(&w, &top.of, &e, &[Proof::Child(Box::new(shows)), signed]).unwrap();
    assert_eq!([holds(e.ledger(), &alice.at), holds(e.ledger(), &l2), i128::from(d.ledger().vault)], [195, 750, 750]);
}

/// What an operator can try with a batch that is good: the lamports for somebody else, more than came out, another child's proof.
#[test]
fn a_childs_exits_are_paid_to_whom_they_name() {
    let w = world();
    let (of, (alice, vk), (mallory, vm)) = (parent(), Payer::new(7), Payer::new(8));
    let key = [6, 6, 6, 6];
    let has = |at: &Payer, vk: &Root| (at.at, account(vk, &ZERO));
    let ledger = Ledger::genesis(vec![has(&alice, &vk), has(&mallory, &vm), (key, account(&code().vk(), &Ledger::default().root()))], &[]).unwrap();
    let mut b = Batch::new(of.instance(), &ledger);
    b.deposit(alice.at, 1_000).unwrap();
    let (shown, child) = down(&w, &of, &mut b, &Ledger::default(), key, &alice, alice.at, 900, |c| {
        opened(c, vk, false);
        vec![]
    });
    received(&w, &of, &b, &shown).unwrap();
    let ledger = b.ledger().clone();
    // In the child she sends 400 to her account above.
    let mut c = Batch::new(super::below(&of, &key).instance(), &child);
    let tx = tx_of(&[4; 4], &[landing(alice.at, 400)], [alice.at].into_iter());
    let (leg, p) = alice.leg(&c, &tx, -400);
    c.transaction(&Transaction { salt: [4; 4], legs: vec![leg], exits: vec![landing(alice.at, 400)], ..Default::default() }).unwrap();
    let proof = proved(&w, &c);
    let good = Settles { key, number: 2, touched: vec![key, alice.at], deposits: vec![], exits: c.exits().to_vec() };
    let shows = |s: &Settles| ChildLeg { code: code(), settles: s.clone(), under: KEY, proof: proof.clone(), claims: c.claims().to_vec(), shown: vec![p.clone()] };
    let settle = |s: &Settles, to: &Payer, n: i64| {
        let mut b = Batch::new(of.instance(), &ledger);
        let (leg, signed) = to.leg(&b, &s.tx(), n);
        b.transaction(&s.transaction(c.ledger().root(), vec![leg], 0)?).map_err(|e| format!("{e:?}"))?;
        received(&w, &of, &b, &[Proof::Child(Box::new(shows(s))), signed])
    };
    settle(&good, &alice, 400).unwrap();
    // Less than she sent, which the ledger's program refuses.
    assert!(settle(&good, &alice, 399).unwrap_err().contains("Refused"));
    // For mallory: not as the exit's, nor as another exit.
    assert!(settle(&Settles { touched: vec![key, mallory.at], ..good.clone() }, &mallory, 400).unwrap_err().contains("lands"));
    let turned = Settles { touched: vec![key, mallory.at], exits: vec![landing(mallory.at, 400)], ..good.clone() };
    assert!(settle(&turned, &mallory, 400).unwrap_err().contains("Account"));
    // The same batch of the same code, as if it were of another child.
    let other = [61, 6, 6, 6];
    let elsewhere = Settles { key: other, touched: vec![other, alice.at], ..good.clone() };
    let st = LegStatement { tx: wide(&elsewhere.tx()), key: wide(&other), nonce: 0, slot: 0, before: wide(&child.root()), after: wide(&c.ledger().root()), deltas: vec![] };
    assert!(shows(&elsewhere).verify(&w, &of, &code().digest(), &st).unwrap_err().contains("Chain"));
    // And an account that is not the code's.
    assert!(matches!(ledger.get(&key), Some(Account::Vk(v)) if v.vk == code().digest()));
}
