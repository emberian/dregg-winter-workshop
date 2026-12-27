// SPDX-License-Identifier: AGPL-3.0-or-later
//! Steps whose parties have what they give in accounts that a proof lets go: arbiters seal what their books have, and the receiver of a batch runs what the closed step book runs.

use super::super::panel::{Certificate, DONE as PAID, OPEN, PanelLeg, PanelMove, PanelTerms, Seal, Sealers, seal};
use super::*;
use crate::solana_squared::step::{Keys, narrow};

/// A step whose accounts are of this kind: with it the trees of Alice and Bo, and of the arbiters.
struct Sealed {
    w: Scene,
    people: [Keys; 2],
    trees: Vec<Keys>,
}

fn keys_of(n: u8) -> Keys {
    Keys::new([n; 32])
}

fn sealed_scene(m: u8, answers: u32) -> Sealed {
    let mut w = scene(m, answers, false);
    let people = [keys_of(61), keys_of(62)];
    let trees: Vec<Keys> = (0..m).map(|i| keys_of(70 + i)).collect();
    let t = &mut w.agreed.terms;
    // The payee's, then the payer's: Alice gives in the first, Bo in the second.
    t.parties[0].trees = Some([people[1].vk(), people[0].vk()]);
    t.parties[1].trees = Some([people[0].vk(), people[1].vk()]);
    t.panel.arbiters.iter_mut().zip(&trees).for_each(|(a, k)| a.seals = k.vk());
    w.agreed = agree(t.clone());
    w.id = w.agreed.terms.id();
    Sealed { w, people, trees }
}

impl Sealed {
    fn terms(&self, i: usize) -> PanelTerms {
        self.w.agreed.terms.proven(i).expect("a party whose account a proof lets go")
    }

    fn net(&mut self, i: usize) -> &mut Net {
        if i == 0 { &mut self.w.deed } else { &mut self.w.money }
    }

    /// Party `i` makes the account and moves what it gives into it.
    fn lock(&mut self, i: usize) -> Root {
        let (t, p) = (self.terms(i), self.w.agreed.terms.parties[i]);
        let (vk, payer, mut made) = (t.vk(), [ALICE, BO][i], None);
        self.net(i)
            .batch(true, |net, b| {
                b.register(vk).unwrap();
                let key = b.create(vk, None, OPEN, 0).unwrap();
                made = Some(key);
                let leg = PanelLeg { terms: t, action: PanelMove::Fund };
                goes_and_comes(&leg);
                net.act(b, vec![
                    (at(payer), PLAIN, moves(p.asset, -(p.amount as i64)), signed(payer)),
                    (key, OPEN, moves(p.asset, p.amount as i64), shows(move |_| Proof::Panel(Box::new(leg.clone())))),
                ])
            })
            .unwrap();
        made.unwrap()
    }

    fn both(&mut self) -> [Root; 2] {
        [0, 1].map(|i| self.lock(i))
    }

    /// What those of `who` accepted in `view`, by their books.
    fn seals(&self, who: &[usize], view: u32) -> Vec<Seal> {
        who.iter().map(|&i| seal(&self.w.agreed.terms, &self.w.arbiters[i].book, &self.trees[i], i as u32, view).unwrap()).collect()
    }

    fn sealers(&self) -> Sealers {
        self.w.agreed.terms.sealers().unwrap()
    }

    fn certificate(&self, who: &[usize], view: u32, outcome: Outcome) -> Certificate {
        Certificate::of(self.sealers(), view, outcome, &self.seals(who, view))
    }

    /// The account of party `i` pays `n` to `to` by the certificate, whose tree `by` signs.
    fn pays_to(&mut self, i: usize, key: Root, certificate: &Certificate, to: u8, by: usize, n: u64) -> Result<(), String> {
        let (terms, asset, certificate, signer) = (self.terms(i), self.w.agreed.terms.parties[i].asset, certificate.clone(), self.people[by].clone());
        self.net(i).batch(true, |net, b| {
            let leg = move |d: &Digest| {
                let signature = signer.sign(0, &narrow(d).unwrap()).unwrap();
                let leg = PanelLeg { terms, action: PanelMove::Take { certificate: certificate.clone(), signature } };
                goes_and_comes(&leg);
                Proof::Panel(Box::new(leg))
            };
            net.act(b, vec![(key, PAID, moves(asset, -(n as i64)), shows(leg)), (at(to), PLAIN, moves(asset, n as i64), signed(to))])
        })
    }

    /// As it should be.
    fn pays(&mut self, i: usize, key: Root, certificate: &Certificate) -> Result<(), String> {
        let who = if certificate.outcome == Outcome::Commit { 1 - i } else { i };
        let n = self.w.agreed.terms.parties[i].amount;
        self.pays_to(i, key, certificate, [ALICE, BO][who], who, n)
    }
}

/// Three of four arbiters end a step, in the first view by a commit; and when only two accepted it there, in the next view, by the lock that they came with. Either way both accounts pay by the seals.
#[test]
fn a_step_ends_by_seals_in_the_first_view_and_in_the_next() {
    use Outcome::*;
    let all = [0, 1, 2, 3];
    for late in [false, true] {
        let mut s = sealed_scene(4, 3);
        let keys = s.both();
        s.w.commits(&[0, 1, 2], keys);
        let view = if late {
            s.w.accept(&[0, 1], &[0, 1, 2], 0, Commit);
            assert!(why(seal(&s.w.agreed.terms, &s.w.arbiters[2].book, &s.trees[2], 2, 0)).contains("has not accepted"));
            assert!(why(s.pays(0, keys[0], &s.certificate(&[0, 1], 0, Commit))).contains("2 arbiters of the 3"));
            s.w.ticks(&all, DEADLINE);
            s.w.enter(&all, 1);
            for i in all {
                s.w.acts(i, s.w.prepare(i, &all, 1, Commit, Some((0, &[0, 1, 2])))).unwrap();
            }
            s.w.accept(&[1, 2, 3], &all, 1, Commit);
            1
        } else {
            s.w.accept(&[1, 2, 0], &[0, 1, 2], 0, Commit);
            0
        };
        let who = if late { [1, 2, 3] } else { [0, 1, 2] };
        let c = s.certificate(&who, view, Commit);
        s.pays(0, keys[0], &c).unwrap();
        s.pays(1, keys[1], &c).unwrap();
        assert_eq!(s.w.has(), DONE, "late: {late}");
        // What comes there later the same certificate does not pay out: that is the payer's, who signs for it alone.
        let (terms, asset) = (s.terms(1), s.w.agreed.terms.parties[1].asset);
        let leg = PanelLeg { terms, action: PanelMove::Fund };
        s.w.money
            .batch(true, |net, b| {
                net.act(b, vec![(at(ALICE), PLAIN, moves(asset, -(PRICE as i64)), signed(ALICE)), (keys[1], PAID, moves(asset, PRICE as i64), shows(move |_| Proof::Panel(Box::new(leg.clone()))))])
            })
            .unwrap();
        assert!(s.pays(1, keys[1], &c).is_err(), "it has paid");
        let payer = s.people[1].clone();
        let rest = move |d: &Digest| Proof::Panel(Box::new(PanelLeg { terms, action: PanelMove::Rest { signature: payer.sign(1, &narrow(d).unwrap()).unwrap() } }));
        s.w.money.batch(true, |net, b| net.act(b, vec![(keys[1], PAID, moves(asset, -(PRICE as i64)), shows(rest)), (at(BO), PLAIN, moves(asset, PRICE as i64), signed(BO))])).unwrap();
    }
}

/// A step that Bo leaves ends by a fail, and Alice has back what she locked. With that certificate and with the seals of the first view nothing goes to Bo.
#[test]
fn a_step_that_fails_gives_back() {
    use Outcome::*;
    let mut s = sealed_scene(2, 2);
    let deed = s.lock(0);
    s.w.ticks(&[0, 1], DEADLINE);
    s.w.enter(&[0, 1], 1);
    for i in [0, 1] {
        s.w.acts(i, s.w.prepare(i, &[0, 1], 1, Fail, None)).unwrap();
    }
    s.w.accept(&[0, 1], &[0, 1], 1, Fail);
    let c = s.certificate(&[0, 1], 1, Fail);
    assert!(s.pays_to(0, deed, &c, BO, 1, 1).is_err(), "the payee signs for a fail");
    let turned = Certificate { outcome: Commit, ..c.clone() };
    assert!(why(s.pays(0, deed, &turned)).contains("not its seal"));
    s.pays(0, deed, &c).unwrap();
    assert_eq!(s.w.deed.holds(ALICE, DEED), 1);
}

/// What no receiver takes, though whoever made the batch signs for all it can.
#[test]
fn a_forged_certificate_pays_nobody() {
    use Outcome::*;
    let mut s = sealed_scene(4, 3);
    let keys = s.both();
    s.w.commits(&[0, 1, 2], keys);
    s.w.accept(&[0, 1, 2], &[0, 1, 2], 0, Commit);
    let good = s.certificate(&[0, 1, 2], 0, Commit);
    let refused = |s: &mut Sealed, c: &Certificate, what: &str| {
        let r = why(s.pays(0, keys[0], c));
        assert!(r.contains(what), "{r}, and not {what}");
    };
    let with = |seals: Vec<(u32, _)>| Certificate { seals, ..good.clone() };
    let [a, b, c] = [0, 1, 2].map(|i| good.seals[i].clone());
    refused(&mut s, &with(vec![a.clone(), b.clone()]), "2 arbiters of the 3");
    refused(&mut s, &with(vec![a.clone(), b.clone(), b.clone()]), "twice");
    refused(&mut s, &with(vec![a.clone(), b.clone(), (2, b.1.clone())]), "arbiter 2: not its seal");
    refused(&mut s, &with(vec![a.clone(), b.clone(), (3, c.1.clone())]), "arbiter 3: not its seal");
    refused(&mut s, &with(vec![a.clone(), b.clone(), (4, c.1.clone())]), "no such arbiter");
    refused(&mut s, &Certificate { view: 1, ..good.clone() }, "arbiter 0: not its seal");
    refused(&mut s, &Certificate { outcome: Fail, ..good.clone() }, "arbiter 0: not its seal");

    // A panel of the prover's own, whose arbiters do seal; and the same arbiters with fewer that decide.
    let own: Vec<Keys> = (0..3).map(|i| keys_of(90 + i)).collect();
    let mine = Sealers { answers: 3, trees: own.iter().map(Keys::vk).collect() };
    let seals = own.iter().enumerate().map(|(i, k)| (i as u32, k.sign(0, &super::super::panel::sealed(&s.w.id, 0, Commit, i as u32)).unwrap())).collect();
    refused(&mut s, &Certificate { sealers: mine, seals, ..good.clone() }, "another panel");
    refused(&mut s, &Certificate { sealers: Sealers { answers: 2, ..good.sealers.clone() }, ..with(vec![a.clone(), b.clone()]) }, "need not agree");

    // One arbiter said a fail in another view: neither outcome has three.
    let said = |i: u32, view: u32, o: Outcome| (i, s.trees[i as usize].sign(view.into(), &super::super::panel::sealed(&s.w.id, view, o, i)).unwrap());
    let (torn, other) = (with(vec![a.clone(), b.clone(), said(2, 1, Fail)]), Certificate { view: 1, outcome: Fail, ..with(vec![said(2, 1, Fail), said(3, 1, Fail)]) });
    refused(&mut s, &torn, "arbiter 2: not its seal");
    refused(&mut s, &other, "2 arbiters of the 3");

    // The good one, for less than the key says and for the payer.
    assert!(s.pays_to(1, keys[1], &good, ALICE, 0, PRICE - 1).is_err());
    assert!(s.pays_to(0, keys[0], &good, ALICE, 0, 1).is_err());
    // And of another step of the same arbiters: a seal names the step.
    let mut again = s.w.agreed.terms.clone();
    again.panel.patience += 1;
    assert!(good.check(&s.sealers().root(), &again.id()).is_err());
    s.pays(0, keys[0], &good).unwrap();
    s.pays(1, keys[1], &good).unwrap();
    assert_eq!(s.w.has(), DONE);
}

/// Terms name such an account only with a panel that its key can have.
#[test]
fn the_terms_of_accounts_that_a_proof_lets_go() {
    let s = sealed_scene(3, 2);
    let t = &s.w.agreed.terms;
    assert!(t.sound() && t.proven(0) != t.proven(1) && t.proven(2).is_none());
    let but = |f: &dyn Fn(&mut Terms)| {
        let mut u = t.clone();
        f(&mut u);
        u.sound()
    };
    assert!(!but(&|t| t.panel.arbiters[1].seals = t.panel.arbiters[0].seals), "one tree at two places");
    assert!(!but(&|t| t.panel.arbiters[1].seals = [0; 4]), "an arbiter without a tree");
    assert!(but(&|t| {
        t.panel.arbiters[1].seals = [0; 4];
        t.parties.iter_mut().for_each(|p| p.trees = None);
    }));
}
