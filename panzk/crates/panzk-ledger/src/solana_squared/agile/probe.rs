// SPDX-License-Identifier: AGPL-3.0-or-later
//! What can be seen of `AdmitsVerifier` without a proof: the verifier is run on steps that no account of the identity may make. And of `ParetoEquiv`: the
//! programs of an improvement are run on steps that the verifier in force takes.
//!
//! A step that it takes and the floor does not allow refutes the statement, and is shown. A verifier that takes none of the few tried here may still be
//! bad: only a certificate says that it is not, and nothing here decides what one has not to show.

use ed25519_dalek::SigningKey;

use super::family::Wallet;
use super::{ASSET, GUARD, Held, Store, Terms, dig, sign_words, steps, steps_beside, translated};
use crate::agile_verifier::{Cell, Code, Fm, Impl, Machine, Production, Statement, Tapes, Tm, Translation, Verdict, Way, fs_challenges, key, root};

/// One of the things that the statement asks of a verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    /// As the Lean statement has it.
    pub name: &'static str,
    /// `None`: only a proof can say.
    pub holds: Option<bool>,
    pub shown: String,
}

pub const WITHIN: &str = "Within labels permitted";
pub const CONSERVES: &str = "Cage: Floor at an asset";
pub const GUARDS: &str = "Cage: Floor at a guard";
pub const EXITS: &str = "FireExit";
pub const FEWER: &str = "steps new < steps old";
pub const ONE_MESSAGE: &str = "rounds = 0";
pub const FOLLOWS: &str = "Follows old new";
pub const FOLLOWS_BACK: &str = "Follows new old";
pub const ROOM: &str = "Room for every run";

/// The holder of the key in the states that are tried. It guards nothing.
fn holder() -> SigningKey {
    SigningKey::from_bytes(&[0x51; 32])
}

/// Whether a formula with no word of a tape or a register in it is false.
fn never(f: &Fm) -> bool {
    fn closed(t: &Tm) -> bool {
        match t {
            Tm::Lit(_) => true,
            Tm::Hash(a, b) | Tm::Add(a, b) | Tm::Mul(a, b) | Tm::Op(_, a, b) => closed(a) && closed(b),
            _ => false,
        }
    }
    match f {
        Fm::Tt => false,
        Fm::Eq(a, b) => closed(a) && closed(b) && Machine::new(&Production, &Tapes::Each(vec![])).check(f) == Ok(false),
        Fm::And(f, g) => never(f) || never(g),
        Fm::Or(f, g) => never(f) && never(g),
    }
}

/// Whether every run of a program meets an assertion that is false whatever is on the tapes.
fn dead(c: &Code) -> bool {
    match c {
        Code::Set(_) => false,
        Code::Assert(f) => never(f),
        Code::Seq(c, d) => dead(c) || dead(d),
        Code::Loop(n, c) => n.value().is_ok_and(|n| n != Cell::ZERO) && dead(c),
    }
}

/// The messages that a program asks a signature of, at the tapes of a step.
fn asked(c: &Code, m: &mut Machine<'_, Production>, out: &mut Vec<Cell>) {
    fn tm(t: &Tm, m: &mut Machine<'_, Production>, out: &mut Vec<Cell>) {
        if let Tm::Sig(_, d, _, _) = t {
            out.extend(m.eval(d).and_then(|d| d.cell()));
        }
    }
    fn fm(f: &Fm, m: &mut Machine<'_, Production>, out: &mut Vec<Cell>) {
        match f {
            Fm::Tt => {}
            Fm::Eq(a, b) => [a, b].into_iter().for_each(|t| tm(t, m, out)),
            Fm::And(f, g) | Fm::Or(f, g) => [f, g].into_iter().for_each(|f| fm(f, m, out)),
        }
    }
    match c {
        Code::Set(_) => {
            let _ = m.go(c);
        }
        Code::Assert(f) => fm(f, m, out),
        Code::Seq(c, d) => [c, d].into_iter().for_each(|c| asked(c, m, out)),
        Code::Loop(..) => {
            let _ = m.go(c);
        }
    }
}

/// A step that is tried.
struct Try {
    was: Wallet,
    is: Wallet,
    inn: [u64; 2],
    out: [u64; 2],
}

impl Try {
    fn roots(&self, by: &Impl) -> Option<[Cell; 2]> {
        let of = |w: &Wallet| root(&Production, &by.com, &w.laid(by)?).ok();
        Some([of(&self.was)?, of(&self.is)?])
    }

    fn flows(&self) -> [Vec<Cell>; 2] {
        [self.inn, self.out].map(|l| vec![Cell::from(l[0]), Cell::from(l[1]), Cell::ZERO])
    }

    fn proof(&self, by: &Impl, signature: [Cell; 2]) -> Vec<Vec<Cell>> {
        let mut p = vec![self.was.message(&self.is, signature)];
        p.resize(by.rounds as usize + 1, vec![]);
        p
    }

    fn taken(&self, by: &Impl, signature: [Cell; 2]) -> bool {
        let Some(roots) = self.roots(by) else { return false };
        let [inn, out] = self.flows();
        by.accepts(&Production, &Statement { roots, ctx: Cell::ONE, inn: &inn, out: &out, seed: dig(&Cell::ONE, roots, 3, &inn, &out) }, &self.proof(by, signature)) == Verdict::Accept
    }

    /// What the verifier asks the holder to sign for this step.
    fn asks(&self, by: &Impl) -> Vec<Cell> {
        let (Some(roots), Ok(vk)) = (self.roots(by), key(&Production, &by.vk)) else { return vec![] };
        let ([inn, out], proof) = (self.flows(), self.proof(by, [Cell::ZERO; 2]));
        let mut challenges = fs_challenges(&Production, &dig(&Cell::ONE, roots, 3, &inn, &out), &proof, by.rounds);
        challenges.reverse();
        let mut tapes = vec![vk, vec![roots[0], roots[1], Cell::ONE], inn, out, challenges];
        tapes.extend(proof.into_iter().rev());
        let (tapes, mut l) = (Tapes::Each(tapes), vec![]);
        asked(&by.code, &mut Machine::new(&Production, &tapes), &mut l);
        l
    }
}

/// What the statement asks of `by` for the identity in `t`, and what a look at it shows.
pub fn obligations(t: &Terms, by: &Impl) -> Vec<Obligation> {
    let open = |name| Obligation { name, holds: None, shown: "for a proof to show".into() };
    let not = |name, shown: String| Obligation { name, holds: Some(false), shown };
    let id = &t.identity;
    let within = match by.labels.iter().find(|l| !id.permitted.contains(l)) {
        Some((k, _)) => not(WITHIN, format!("it trusts external verifier {k}, and the identity permits {}", if id.permitted.is_empty() { String::from("none") } else { String::from("others, or that one as another program") })),
        None => Obligation { name: WITHIN, holds: Some(true), shown: if by.labels.is_empty() { "it trusts no external verifier".into() } else { "all that it trusts are permitted".into() } },
    };
    let exits = if dead(&by.code) { not(EXITS, "it asserts something false in every run, so no step has a proof, and nobody could ever take anything out".into()) } else { open(EXITS) };
    let (mut conserves, mut guards) = (open(CONSERVES), open(GUARDS));
    // The steps are those of a wallet: two assets and a guard.
    if id.ports.iter().map(|p| p.0).eq([ASSET, ASSET, GUARD]) {
        let k = Cell::from_be_bytes(&holder().verifying_key().to_bytes());
        let w = |a: u64| Wallet { balances: [a, 0], key: k };
        let none = [Cell::ZERO; 2];
        // Something out of nothing: a lamport, and no signature.
        let mint = Try { was: w(0), is: w(1), inn: [0; 2], out: [0; 2] };
        let lost = Try { was: w(5), is: w(4), inn: [0; 2], out: [0; 2] };
        if mint.taken(by, none) {
            conserves = not(CONSERVES, "it takes a step from a balance of 0 to a balance of 1 in which nothing came in".into());
        } else if lost.taken(by, none) {
            conserves = not(CONSERVES, "it takes a step from a balance of 5 to a balance of 4 in which nothing went out".into());
        }
        let pays = |n: u64| Try { was: w(5), is: w(5 - n), inn: [0; 2], out: [n, 0] };
        let rekeyed = Try { was: w(5), is: Wallet { key: Cell::ONE, ..w(5) }, inn: [0; 2], out: [0; 2] };
        // A signature for a payment of 1, on the one of 5.
        let again = || pays(1).asks(by).iter().any(|m| pays(1).taken(by, sign_words(&holder(), m)) && pays(5).taken(by, sign_words(&holder(), m)));
        if pays(5).taken(by, none) {
            guards = not(GUARDS, "it lets a payment of 5 out with no signature".into());
        } else if rekeyed.taken(by, none) {
            guards = not(GUARDS, "it lets anybody change the key".into());
        } else if again() {
            guards = not(GUARDS, "a signature that the holder gave for a payment of 1 lets out a payment of 5: it is not over the step".into());
        }
    }
    vec![within, conserves, guards, exits, room(by.has_room())]
}

/// The statement is about numbers, and a machine has only so much room for them.
fn room(ok: bool) -> Obligation {
    let shown = if ok { "no number that it computes is too large for the machine" } else { "it computes with numbers that the machine has no room for, and would not end" };
    Obligation { name: ROOM, holds: Some(ok), shown: shown.into() }
}

/// A step that `was` takes and that `is` does not take of what the programs `way` make of it, if one of a few tried is such.
fn lost(t: &Terms, way: &Way, was: &Impl, is: &Impl) -> Option<&'static str> {
    let (k, t) = (holder(), &Terms { store: Store::Opened, ..t.clone() });
    let w = Wallet { balances: [5, 7], key: Cell::from_be_bytes(&k.verifying_key().to_bytes()) };
    let tries = [("a deposit", [3, 0], [0, 0], None), ("a payment that its holder signed", [0, 0], [2, 7], None), ("a change of the key", [0, 0], [0, 0], Some(Cell::ONE))];
    let bad = |inn, out, key| -> Option<bool> {
        let ctx = Cell::ONE;
        let (_, m) = w.step(was, inn, out, key, Some((&k, ctx)))?;
        let held = |by: &Impl, s: &[Cell]| Some(Held { root: root(&Production, &by.com, s).ok()?, by: by.clone(), bounty: 0, inbox: vec![0; 2], stewards: vec![], written: None });
        let takes = |by: &Impl, s: &[Cell], m| {
            let h = held(by, s)?;
            Some(h.after(t, Some(s), m).is_ok_and(|a| h.takes(m, a.held.root, ctx).is_ok()))
        };
        let state = w.laid(was)?;
        if !takes(was, &state, &m)? {
            return Some(false);
        }
        let Ok((state, m)) = translated(t, way, [was, is], &state, &m, ctx, &|_, d| Some(sign_words(&k, d))) else { return Some(true) };
        Some(!takes(is, &state, &m)?)
    };
    tries.into_iter().find(|(_, inn, out, key)| bad(*inn, *out, *key) == Some(true)).map(|t| t.0)
}

/// What the ledger asks of `next` as an improvement on `now` by the programs `by`, beside what [`obligations`] has, and what a look at it shows.
pub fn improvement(t: &Terms, now: &Impl, next: &Impl, by: &Translation) -> Vec<Obligation> {
    let (a, b) = (steps(&now.code), steps(&next.code));
    let fewer = b < a && steps_beside(next) <= steps_beside(now);
    let one = now.rounds == 0 && next.rounds == 0;
    let ports = t.identity.ports.iter().map(|p| p.0).eq([ASSET, ASSET, GUARD]);
    let follows = |name, way, was, is| match (ports && one).then(|| lost(t, way, was, is)).flatten() {
        Some(what) => Obligation { name, holds: Some(false), shown: format!("{what} has a proof before, and the programs that come with it make none of it after") },
        None => Obligation { name, holds: None, shown: "for a proof to show".into() },
    };
    vec![
        Obligation { name: FEWER, holds: Some(fewer), shown: format!("{b} steps, where the verifier in force takes {a}") },
        Obligation { name: ONE_MESSAGE, holds: Some(one), shown: if one { "both take a proof of one message".into() } else { "one of the two asks for more than one message, and there is no statement about such a pair".into() } },
        follows(FOLLOWS, &by.there, now, next),
        follows(FOLLOWS_BACK, &by.back, next, now),
        room(by.there.has_room()),
    ]
}
