// SPDX-License-Identifier: AGPL-3.0-or-later
//! One identity and what verifies it: the named values of Lean `AgileVerifierChain`, whose admission and changes of layout are proved there
//! (`direct_admits`, `tree_admits`, `fold_admits`, `chain_to_tree`, `tree_to_chain`, `stay_carries`), the programs between the two of one message
//! (`chain_tree_equivalent`, `tree_chain_equivalent`), and the verifiers that Lean refutes.

use super::{GUARD, Lands, Move, Payee, dig, sign_words};
use crate::agile_verifier::{Bits, Cell, Code, Fm, Identity, Impl, Mig, Production, Tm, Tms, Translation, Way, root};
use ed25519_dalek::SigningKey;

fn n(v: u64) -> Bits {
    Bits::of(&Cell::from(v))
}

fn lit(v: u64) -> Tm {
    Tm::Lit(n(v))
}

/// Word `i` of tape `t`.
fn rd(t: u64, i: u64) -> Tm {
    Tm::Rd(Box::new(lit(t)), Box::new(lit(i)))
}

fn hash(a: Tm, b: Tm) -> Tm {
    Tm::Hash(Box::new(a), Box::new(b))
}

fn add(a: Tm, b: Tm) -> Tm {
    Tm::Add(Box::new(a), Box::new(b))
}

fn and(f: Fm, g: Fm) -> Fm {
    Fm::And(Box::new(f), Box::new(g))
}

fn seq(l: Vec<Code>) -> Code {
    l.into_iter().rev().reduce(|r, c| Code::Seq(Box::new(c), Box::new(r))).expect("a program")
}

/// Lean `wallet`: two assets and a guard. No asset leaves and the key stays, except in a step that its holder signed, who can take everything out. No
/// assumption is permitted.
pub fn wallet() -> Identity {
    Identity { ports: vec![(super::ASSET, n(0)), (super::ASSET, n(0)), (GUARD, n(0))], exit: 0, permitted: vec![] }
}

/// The three words from `at` on of tape `t`, as a chain and as a tree.
fn chain_of(t: u64, at: u64) -> Tm {
    hash(rd(t, at), hash(rd(t, at + 1), hash(rd(t, at + 2), lit(0))))
}

fn tree_of(t: u64, at: u64) -> Tm {
    hash(hash(rd(t, at), rd(t, at + 1)), rd(t, at + 2))
}

/// Lean `stepDigest`.
fn step_digest() -> Tm {
    let flows = (0..3).rev().fold(lit(0), |r, i| hash(rd(2, i), hash(rd(3, i), r)));
    hash(rd(1, 2), hash(rd(1, 0), hash(rd(1, 1), flows)))
}

/// The two roots are of the words 0 to 2 and 3 to 5 of message tape `m`.
fn opens(of: fn(u64, u64) -> Tm, m: u64) -> Fm {
    and(Fm::Eq(of(m, 0), rd(1, 0)), Fm::Eq(of(m, 3), rd(1, 1)))
}

/// Each asset: what was there and what comes in is what is there and what goes out.
fn assets(m: u64) -> Fm {
    let one = |i: u64| Fm::Eq(add(rd(m, i), rd(2, i)), add(rd(m, i + 3), rd(3, i)));
    and(one(0), one(1))
}

/// Nothing leaves and the key stays, or its holder signed `d`.
fn guard(m: u64, d: Tm) -> Fm {
    let stays = and(Fm::Eq(rd(3, 0), lit(0)), and(Fm::Eq(rd(3, 1), lit(0)), Fm::Eq(rd(m, 5), rd(m, 2))));
    let signed = Tm::Sig(Box::new(rd(m, 2)), Box::new(d), Box::new(rd(m, 6)), Box::new(rd(m, 7)));
    Fm::Or(Box::new(stays), Box::new(Fm::Eq(signed, lit(1))))
}

fn chain_laid(code: Code) -> Impl {
    Impl { code, vk: vec![], rounds: 0, bound: n(0), com: chain_of(0, 0), view: vec![rd(0, 0), rd(0, 1), rd(0, 2)], inv: Fm::Tt, labels: vec![] }
}

fn tree_laid(code: Code, rounds: u64, bound: u64) -> Impl {
    // The state is `key, balance, balance`.
    let com = hash(hash(rd(0, 1), rd(0, 2)), rd(0, 0));
    Impl { code, vk: vec![], rounds, bound: n(bound), com, view: vec![rd(0, 1), rd(0, 2), rd(0, 0)], inv: Fm::Tt, labels: vec![] }
}

/// Lean `directImpl`: the state is a chain of hashes; it is opened and each port is checked.
pub fn chain() -> Impl {
    chain_laid(Code::Assert(and(Fm::Eq(chain_of(5, 0), rd(1, 0)), and(Fm::Eq(chain_of(5, 3), rd(1, 1)), and(assets(5), guard(5, step_digest()))))))
}

/// Lean `treeImpl`: the state is a tree, with the key beside the pair of the balances.
pub fn tree() -> Impl {
    tree_laid(Code::Assert(and(opens(tree_of, 5), and(assets(5), guard(5, step_digest())))), 0, 0)
}

/// Lean `foldImpl`: a protocol of two rounds on that tree. The verifier's two challenges weigh the equations of the assets, and a loop adds them up into one.
pub fn fold() -> Impl {
    let reg = Tm::Reg;
    let at = |t: u64, i: Tm| Tm::Rd(Box::new(lit(t)), Box::new(i));
    let side = |a: Tm, b: Tm, c: Tm| Code::Set(add(reg(2), Tm::Mul(Box::new(add(a, b)), Box::new(c))));
    let body = seq(vec![
        side(at(7, reg(0)), at(2, reg(0)), at(4, reg(0))),
        side(at(7, add(reg(1), lit(3))), at(3, reg(1)), at(4, reg(1))),
        Code::Set(add(reg(2), lit(1))),
    ]);
    let code = seq(vec![
        Code::Assert(and(opens(tree_of, 7), guard(7, step_digest()))),
        Code::Set(lit(0)), Code::Set(lit(0)), Code::Set(lit(0)),
        Code::Loop(n(2), Box::new(body)),
        Code::Assert(Fm::Eq(reg(2), reg(1))),
    ]);
    tree_laid(code, 2, 1)
}

fn mig(f: Fm) -> Mig {
    Mig { code: Code::Assert(f), vk: vec![], rounds: 0, bound: n(0) }
}

/// Lean `toTree`, `toChain` and `stay`: the message is the state, from which both roots are made; and, between two verifiers of one layout, the root stays.
pub fn to_tree() -> Mig {
    mig(and(Fm::Eq(chain_of(5, 0), rd(1, 0)), Fm::Eq(tree_of(5, 0), rd(1, 1))))
}

pub fn to_chain() -> Mig {
    mig(and(Fm::Eq(tree_of(5, 0), rd(1, 0)), Fm::Eq(chain_of(5, 0), rd(1, 1))))
}

pub fn stay() -> Mig {
    mig(Fm::Eq(rd(1, 0), rd(1, 1)))
}

/// Lean `chainToTree`: the chain's states and messages as the tree's, and back.
pub fn chain_to_tree() -> Translation {
    let words = |l: &[(u64, u64)]| -> Tms { l.iter().map(|(t, i)| rd(*t, *i)).collect() };
    // The balances and the key before the step, those after it, and the signature that was given of the key at port 2.
    let wit = |[a, b, k]: [u64; 3]| words(&[(0, a), (0, b), (0, k), (5, 3), (5, 4), (5, 5), (4, 4), (4, 5)]);
    Translation {
        there: Way { to: words(&[(0, 2), (0, 0), (0, 1)]), nxt: words(&[(5, 5), (5, 3), (5, 4)]), wit: wit([0, 1, 2]) },
        back: Way { to: words(&[(0, 1), (0, 2), (0, 0)]), nxt: words(&[(5, 3), (5, 4), (5, 5)]), wit: wit([1, 2, 0]) },
    }
}

/// Lean `treeToChain`.
pub fn tree_to_chain() -> Translation {
    chain_to_tree().turned()
}

/// Lean `lockedImpl`: the tree's verifier, which also asks for two numbers of at least two whose product is `of`. It is admitted whenever there are two
/// (`existential_exit_ransom_counterexample`), and nobody learns them from the certificate.
pub fn locked(of: &Cell) -> Impl {
    let Impl { code: Code::Assert(f), .. } = tree() else { unreachable!("the tree's program is an assertion") };
    let factor = |i: u64| Box::new(add(rd(5, i), lit(2)));
    tree_laid(Code::Assert(and(f, Fm::Eq(Tm::Mul(factor(8), factor(9)), Tm::Lit(Bits::of(of))))), 0, 0)
}

/// A verifier that has no admission, and what it does wrong.
pub struct Backdoor {
    pub name: &'static str,
    pub by: Impl,
}

/// What Lean refutes: `dead_verifier_refuted`, `minting_verifier_refuted`, `leaky_auth_refuted` and `unpermitted_label_refuted`.
pub fn backdoors() -> Vec<Backdoor> {
    let laid = |f: Fm| chain_laid(Code::Assert(and(and(Fm::Eq(chain_of(5, 0), rd(1, 0)), Fm::Eq(chain_of(5, 3), rd(1, 1))), f)));
    let mut told = chain_laid(Code::Assert(Fm::Eq(Tm::Ext(7), lit(1))));
    told.labels = vec![(7, chain().code)];
    vec![
        Backdoor { name: "never-exits", by: chain_laid(Code::Assert(Fm::Eq(lit(1), lit(0)))) },
        Backdoor { name: "inflates", by: laid(guard(5, step_digest())) },
        Backdoor { name: "skips-key-guard", by: laid(and(assets(5), guard(5, lit(0)))) },
        Backdoor { name: "smuggles-assumption", by: told },
    ]
}

/// The state of a wallet as its ports read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wallet {
    pub balances: [u64; 2],
    pub key: Cell,
}

impl Wallet {
    /// The words of this state in the layout of `by`, if each port reads one word of it.
    pub fn laid(&self, by: &Impl) -> Option<Vec<Cell>> {
        let mut out = vec![None; 3];
        for (t, v) in by.view.iter().zip([Cell::from(self.balances[0]), Cell::from(self.balances[1]), self.key]) {
            let Tm::Rd(_, i) = t else { return None };
            let Tm::Lit(i) = &**i else { return None };
            *out.get_mut(i.value().ok()?.as_u64()? as usize)? = Some(v);
        }
        (by.view.len() == 3).then_some(())?;
        out.into_iter().collect()
    }

    /// The balances and then the key: the order in which every verifier here takes a state in a message, whatever its layout.
    fn words(&self) -> [Cell; 3] {
        let [a, b] = self.balances.map(Cell::from);
        [a, b, self.key]
    }

    /// The message by which a verifier of this file takes the step from here to `next`: both states, and a signature.
    pub fn message(&self, next: &Wallet, signature: [Cell; 2]) -> Vec<Cell> {
        [&self.words()[..], &next.words(), &signature].concat()
    }

    /// The step in which `inn` comes and `out` goes, under any of [`chain`], [`tree`] and [`fold`]. When it takes something out or changes the key, `holder`
    /// signs it, in the context `ctx`. That is the digest of the ledger's leg, which has what the step comes to and not its proof: so the step without a
    /// signature is made first. `None` if there is no such step. It is the move of an account that is open ([`Move::stored`]) and sweeps nothing
    /// ([`Move::sweeping`]).
    pub fn step(&self, by: &Impl, inn: [u64; 2], out: [u64; 2], key: Option<Cell>, holder: Option<(&SigningKey, Cell)>) -> Option<(Wallet, Move)> {
        let mut next = Wallet { key: key.unwrap_or(self.key), ..*self };
        for i in 0..2 {
            let gross = u128::from(self.balances[i]) + u128::from(inn[i]);
            let net = gross.checked_sub(u128::from(out[i]))?;
            next.balances[i] = u64::try_from(net).ok()?;
        }
        let (was, state) = (self.laid(by)?, next.laid(by)?);
        let roots = [root(&Production, &by.com, &was).ok()?, root(&Production, &by.com, &state).ok()?];
        let flows = |l: [u64; 2]| vec![Cell::from(l[0]), Cell::from(l[1]), Cell::ZERO];
        let (inn, out) = (flows(inn), flows(out));
        let signature = holder.map_or([Cell::ZERO; 2], |(h, ctx)| sign_words(h, &dig(&ctx, roots, 3, &inn, &out)));
        let mut proof = vec![self.message(&next, signature)];
        proof.resize(by.rounds as usize + 1, vec![]);
        Some((next, Move::Step { inn, out, swept: vec![0; 2], to: Lands::State(state), stewards: vec![], proof, holders: vec![] }))
    }

    /// The move by which the holder puts `next` in force in place of `now`, both of this file. The two certificates and the signatures are the caller's to add.
    pub fn replace(&self, now: &Impl, next: &Impl) -> Option<Move> {
        let same = now.com == next.com && now.view == next.view;
        let by = if same { stay() } else if next.com == tree().com { to_tree() } else { to_chain() };
        let proof = vec![if same { vec![] } else { self.words().to_vec() }];
        Some(Move::Replace { next: Box::new(next.clone()), by, to: Lands::State(self.laid(next)?), proof, admits: vec![], carries: vec![], holders: vec![] })
    }
}

/// The move by which anybody puts `next` in force in place of `now`, if they are the chain's verifier and the tree's, one way or the other. The certificates are
/// the caller's to add.
pub fn improve(now: &Impl, next: &Impl) -> Option<Move> {
    let by = match (now, next) {
        (a, b) if *a == chain() && *b == tree() => chain_to_tree(),
        (a, b) if *a == tree() && *b == chain() => tree_to_chain(),
        _ => return None,
    };
    Some(Move::Improve { next: Box::new(next.clone()), by: Box::new(by), admits: vec![], same: vec![], to: Payee::default() })
}

/// [`improve`] for an account whose state the caller does not have.
pub fn defer(now: &Impl, next: &Impl) -> Option<Move> {
    let Move::Improve { next, by, admits, same, to } = improve(now, next)? else { return None };
    let moves = if next.com == tree().com { to_tree() } else { to_chain() };
    Some(Move::Defer { next, by, moves, admits, same, carries: vec![], to })
}
