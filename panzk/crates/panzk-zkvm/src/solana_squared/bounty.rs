// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts that pay whoever makes their circuit cheaper (Lean `PanZk.ZkLean.ParetoBountyAccount`, `PanZk.Zkvm.SolanaSquaredBounty`).
//!
//! The key of such an account is its [`Terms`] and never changes. Its commitment is of a [`Contract`]: the circuit in force, the lamports it has
//! released, its principal and its bounty. A leg is one [`Move`]:
//!
//! * [`Move::Fund`]: anybody adds to the principal or the bounty;
//! * [`Move::Pay`]: the owner releases what the circuit in force accepts, out of the principal. The leg has the circuit's wires and
//!   every receiver evaluates its gates on them, so a circuit with fewer rows is less work for all of them;
//! * [`Move::Improve`]: anybody puts another circuit in force, on a `.zolean` proof of `Ratchets (Step.mk old new)` ([`crate::ratchet_floor`]):
//!   the two accept the same updates and the new one costs fewer constraint rows, and no more gates or private wires. It takes
//!   [`Terms::prize`] out of the bounty, and the transaction it is in has the leg of whoever is paid. The kernel does both or neither.
//!
//! The first circuit is admitted for the floor in the terms by a proof of `VaultAdmits` when the account is made ([`Proof::Floor`](super::evidence::Proof)).
//! No other circuit needs one: what `VaultAdmits` asks it asks of the updates a circuit accepts, and those stay (Lean `keeps_floor`).
//!
//! **What a circuit in force has.** Its owner finds the wires of every payment it accepts: they follow from the two counts by the gates
//! ([`CircuitDesc::is_direct`]). A certificate says that there are wires. It is there also for a circuit that asks for two factors of a number, which
//! nobody finds in it, and for one that asks for a number past `2^64`, which no wire holds; with one of them in force the principal could not leave (Lean
//! `DirectCircuit.locked_ratchets`, `ParetoBountyAccount.owner_finds_the_way_out`). So the
//! ledger takes neither as the first circuit nor as an improvement, whatever comes with it.
//!
//! **What a certificate does not say.** Who found the circuit. Whoever sees a certificate before it is in a batch, the sequencer for one, can hand it
//! in for themselves.

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Duration;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::claim_run::Reader;
use dsig_solana_wire::vault_floor::{Circuit, floor_digest, satisfied};

use super::evidence::Address;
use super::operator::signed_by;
use super::self_upgrade::{Candidate, certificate, interface, read};
use super::vault::FloorSpec;
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::floor_checker::FLOOR_PROFILE;
use crate::ratchet_floor::{Measure, RatchetInterface};
use crate::vk_refine::{CircuitDesc, Gate, VkError, Wire};
use crate::vk_registry::{VkAdmitError, check_certificate};
use crate::zklean::parse_zlpub;

/// What an account of this kind is, for good.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// Who may release the principal.
    pub owner: Address,
    /// What a payment may come to, at most.
    pub floor: FloorSpec,
    /// Lamports for each constraint row that an improvement saves.
    pub reward: u64,
    /// The first circuit.
    pub genesis: Digest,
    /// What the statements `VaultAdmits` and `Ratchets` are here: [`super::vault::FloorInterface::digest`] and [`Ratchets::digest`].
    pub admits: Digest,
    pub ratchets: Digest,
    /// Contracts with the same terms are told apart by it.
    pub number: u64,
}

impl Terms {
    fn digest_as(&self, what: &[u8]) -> Digest {
        let n = [self.floor.unit, self.floor.count, self.reward, self.number].map(u64::to_le_bytes).concat();
        digest50(what, &[&self.owner, &n, &self.genesis, &self.admits, &self.ratchets])
    }

    pub fn digest(&self) -> Digest {
        self.digest_as(b"solana-squared.vk.bounty/v1")
    }

    /// The floor the account is under in the ledger (Lean `contractFloor`): it says what every update does, the improvements too.
    pub fn floor_digest(&self) -> Digest {
        self.digest_as(b"solana-squared.bounty-floor/v1")
    }

    /// The commitment that a contract with these terms begins with: the first circuit, and nothing paid in. Its address has this in it.
    pub fn first(&self) -> Digest {
        commitment(&self.genesis, 0, 0, 0)
    }

    /// The digest by which [`super::vault::FloorRegistry`] has the cap on a payment.
    pub fn cap_digest(&self) -> Digest {
        floor_digest(&self.admits, self.floor.unit, self.floor.count)
    }

    /// What an improvement of `c` to a circuit with this measure earns (Lean `prize`).
    pub fn prize(&self, c: &Contract, next: &Measure) -> u64 {
        let saved = Measure::of(&c.circuit).cost.saturating_sub(next.cost);
        (self.reward as u128).saturating_mul(saved).min(c.bounty as u128) as u64
    }
}

/// What the commitment is of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub circuit: CircuitDesc,
    pub released: u64,
    pub principal: u64,
    pub bounty: u64,
}

fn commitment(circuit: &Digest, released: u64, principal: u64, bounty: u64) -> Digest {
    digest50(b"solana-squared.bounty/v1", &[circuit, &[released, principal, bounty].map(u64::to_le_bytes).concat()])
}

impl Contract {
    /// One that nobody has paid into.
    pub fn new(circuit: CircuitDesc) -> Self {
        Contract { circuit, released: 0, principal: 0, bounty: 0 }
    }

    pub fn commitment(&self) -> Digest {
        commitment(&self.circuit.digest(), self.released, self.principal, self.bounty)
    }

    /// The contract after `m`, and the lamports the account gains by it (Lean `Step`, `Move.gain`). What needs a proof or a
    /// signature is not looked at.
    pub fn after(&self, terms: &Terms, m: &Move) -> Result<(Contract, i128), String> {
        let c = self.clone();
        Ok(match m {
            Move::Fund { principal, bounty } => {
                let sum = |a: u64, b: u64| a.checked_add(b).ok_or("more lamports than there are");
                let next = Contract { principal: sum(self.principal, *principal)?, bounty: sum(self.bounty, *bounty)?, ..c };
                (next, *principal as i128 + *bounty as i128)
            }
            Move::Pay { lamports, .. } => {
                let principal = self.principal.checked_sub(*lamports).ok_or("more than the principal")?;
                let released = self.released.checked_add(*lamports).ok_or("more lamports than there are")?;
                (Contract { released, principal, ..c }, -(*lamports as i128))
            }
            Move::Improve { next, .. } => {
                direct(next)?;
                let prize = terms.prize(self, &Measure::of(next));
                (Contract { circuit: next.clone(), bounty: self.bounty - prize, ..c }, -(prize as i128))
            }
        })
    }

    /// The wires of a payment of `lamports`, where the circuit leaves no choice of them.
    pub fn wires(&self, lamports: u64) -> Result<Vec<u8>, String> {
        let after = self.released.checked_add(lamports).ok_or("more lamports than there are")?;
        let w = self.circuit.solve(self.released, after).map_err(|_| format!("the circuit in force has no payment of {lamports} lamports"))?;
        self.circuit.wires_of(&w).map_err(|e| e.to_string())
    }
}

/// An error if there may be payments that `c` accepts and whose wires nobody can work out.
pub fn direct(c: &CircuitDesc) -> Result<(), String> {
    if c.is_direct() { Ok(()) } else { Err(format!("{DIRECT}: {UNKNOWN}")) }
}

/// What [`direct`] asks, by the name that [`obligations`] has for it.
const DIRECT: &str = "Wires from the counts";
const UNKNOWN: &str = "a payment can need a private wire that the counts before and after do not give";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    Fund { principal: u64, bounty: u64 },
    Pay { lamports: u64, wires: Vec<u8>, signature: [u8; 64] },
    Improve { next: CircuitDesc, cert: Vec<u8> },
}

/// A leg of such an account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BountyLeg {
    pub terms: Terms,
    pub before: Contract,
    pub action: Move,
}

impl BountyLeg {
    /// Whether the leg `st` of an account with these terms is this move; `signed` is what the owner signs of it, and `name` how the ledger
    /// names a digest.
    pub fn check(&self, ratchets: Option<&mut Ratchets>, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        if name(&self.before.commitment()) != st.before {
            return Err("not the contract as it is now".into());
        }
        let (after, gain) = self.before.after(&self.terms, &self.action)?;
        if name(&after.commitment()) != st.after {
            return Err("the contract after it is another".into());
        }
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || st.deltas.iter().map(|d| d.delta as i128).sum::<i128>() != gain {
            return Err("the leg does not move what the contract does".into());
        }
        match &self.action {
            Move::Fund { .. } => Ok(()),
            Move::Pay { wires, signature, .. } => {
                if !signed_by(&self.terms.owner, signed, signature) {
                    return Err("the owner's signature".into());
                }
                let (code, mut r) = (self.before.circuit.code(), Reader(wires));
                let c = Circuit::read(&code).map_err(|e| format!("the circuit: {e:?}"))?;
                satisfied(&c, self.before.released, after.released, &mut r).map_err(|_| "the circuit in force does not accept the payment")?;
                if r.0.is_empty() { Ok(()) } else { Err("more wires than the circuit has".into()) }
            }
            Move::Improve { next, cert } => {
                let r = ratchets.ok_or("no interface of improvements")?;
                if r.digest() != self.terms.ratchets {
                    return Err("another statement than the contract's terms name".into());
                }
                r.check(&self.before.circuit, next, cert)
            }
        }
    }
}

/// The interface of `Ratchets` as a receiver holds it, and the certificates it has checked.
pub struct Ratchets {
    iface: RatchetInterface,
    digest: Digest,
    /// Of a statement and the bytes of a certificate of it. Of both, so that a certificate is taken here if and only if it is taken by a receiver
    /// that has not seen it.
    checked: BTreeSet<Digest>,
}

impl Ratchets {
    /// Of the `ZLFACE` text `face` and the `ZLNAMES` text `names`.
    pub fn new(face: &str, names: &str) -> Result<Self, VkAdmitError> {
        let digest = digest50(b"solana-squared.bounty.ratchets/v1", &[face.as_bytes(), names.as_bytes()]);
        Ok(Ratchets { iface: RatchetInterface::new(face, names)?, digest, checked: BTreeSet::new() })
    }

    /// The one that `scripts/emit-all panzk/zklean-vaultfloor` leaves in `dir`.
    pub fn read(dir: &Path) -> Result<Self, String> {
        Self::new(&read(dir, "zklean_ratchet.zlface")?, &read(dir, "zklean_ratchet.zlnames")?).map_err(|e| format!("{e:?}"))
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }

    pub fn interface(&self) -> &RatchetInterface {
        &self.iface
    }

    pub fn profile(&self) -> BinZkProfile {
        FLOOR_PROFILE
    }

    /// Whether `cert` is a proof that `new` does what `old` does for less. An error names what the statement asks and the two do not have, if a
    /// look at them shows it.
    pub fn check(&mut self, old: &CircuitDesc, new: &CircuitDesc, cert: &[u8]) -> Result<(), String> {
        let goal = self.iface.goal(old, new).map_err(|e| format!("{e:?}"))?;
        let this = digest50(b"solana-squared.bounty.checked/v1", &[&goal, cert]);
        if self.checked.contains(&this) {
            return Ok(());
        }
        if let Some(o) = obligations(old, new).into_iter().find(|o| o.holds == Some(false)) {
            return Err(format!("{}: {}", o.name, o.shown));
        }
        if check_certificate(&self.iface.env().env_root, &goal, cert, true, self.profile()).map_err(|e| format!("the certificate is no proof of this improvement: {e:?}"))? {
            self.checked.insert(this);
        }
        Ok(())
    }
}

/// One of the things that `Ratchets` asks of a circuit and its successor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    /// As the Lean statement has it.
    pub name: &'static str,
    /// `None`: only a proof can say.
    pub holds: Option<bool>,
    pub shown: String,
}

/// What the ledger asks of the wires of `new`, and what can be seen of `Ratchets (Step.mk old new)` without a proof: the costs, and a payment that one of the two takes and the other
/// does not if one of the few tried is such. It decides nothing that a proof has not to show.
pub fn obligations(old: &CircuitDesc, new: &CircuitDesc) -> Vec<Obligation> {
    let (a, b) = (Measure::of(old), Measure::of(new));
    let cost = |name, new: u128, old: u128, ok: bool, of: &str| Obligation { name, holds: Some(ok), shown: format!("{new} {of}, where the circuit in force has {old}") };
    let takes = |c: &CircuitDesc, n: u64| match c.solve(0, n) {
        Ok(_) => Some(true),
        Err(VkError::Violated(_)) => Some(false),
        Err(_) => None,
    };
    let tried = [amounts(old), amounts(new)].concat();
    let within = |name, one: &CircuitDesc, other: &CircuitDesc, says: &str| {
        // The largest says most: it is what goes over a limit.
        let bad = tried.iter().filter(|n| takes(one, **n) == Some(true) && takes(other, **n) == Some(false)).max();
        match bad {
            Some(n) => Obligation { name, holds: Some(false), shown: format!("a payment of {n} lamports: {says}") },
            None => Obligation { name, holds: None, shown: "for a proof to show".into() },
        }
    };
    let known = new.is_direct();
    vec![
        Obligation { name: DIRECT, holds: Some(known), shown: if known { "every private wire follows from the counts".into() } else { UNKNOWN.into() } },
        within("Within old new", old, new, "the circuit in force makes it, and the new one cannot"),
        within("Within new old", new, old, "the new circuit makes it, and the one in force does not"),
        cost("cost new < cost old", b.cost, a.cost, b.cost < a.cost, "constraint rows"),
        cost("steps new ≤ steps old", b.steps, a.steps, b.steps <= a.steps, "gates evaluated"),
        cost("reads new ≤ reads old", b.reads, a.reads, b.reads <= a.reads, "private wires read"),
    ]
}

/// Amounts at which circuits of payments differ, if they do: what the constants of a row multiply to, in every row and in one, and a lamport beside.
fn amounts(c: &CircuitDesc) -> Vec<u64> {
    let lit = |w: &Wire| if let Wire::Lit(n) = w { Some(*n) } else { None };
    let a_row = c.gates.iter().filter_map(|g| if let Gate::Mul(a, b, _) = g { lit(a)?.checked_mul(lit(b)?) } else { None });
    a_row.flat_map(|n| [Some(n), n.checked_mul(c.rows)]).flatten().flat_map(|n| [n.checked_sub(1), Some(n), n.checked_add(1)]).flatten().collect()
}

/// A circuit offered in place of another, and a certificate about the two.
#[derive(Clone)]
pub struct Improvement {
    pub old: CircuitDesc,
    pub new: CircuitDesc,
    pub cert: Vec<u8>,
    /// How long the proof took, when it was made here.
    pub proving: Option<Duration>,
}

/// The contract that pays 20 units of a million lamports at a time, first in four rows, and what is offered to it.
pub struct Offers {
    /// The first circuit, with the certificate that it is admitted for the floor of 20 units.
    pub genesis: Candidate,
    /// The same payment in two rows, and then in one.
    pub first: Improvement,
    pub second: Improvement,
    /// From the one row to the four: a proof that they do the same, of the statement without the costs.
    pub back: Improvement,
    /// The circuit that pays up to a lamport more, with its certificate for the floor of 21 units, offered in place of the first circuit.
    pub over: Improvement,
}

impl Offers {
    /// Read the statements in `dir` and prove those with no certificate in `kept`.
    pub fn load(dir: &Path, kept: Option<&Path>) -> Result<Self, String> {
        let (face, ratchets) = (interface(dir)?, Ratchets::read(dir)?);
        let statement = |stem: &str| parse_zlpub(&read(dir, &format!("zklean_bounty_{stem}.zlpub"))?).map_err(|e| format!("{e:?}"));
        let admitted = |stem: &str| -> Result<Candidate, String> {
            let statement = statement(stem)?;
            let (floor, circuit) = face.claim_of_statement(&statement).map_err(|e| format!("{stem}: {e:?}"))?;
            let (cert, proving) = certificate(dir, kept, face.env(), &format!("zklean_bounty_{stem}"))?;
            Ok(Candidate { floor, circuit, statement, cert, proving })
        };
        let improves = |stem: &str| -> Result<Improvement, String> {
            let (old, new) = ratchets.interface().step_of_statement(&statement(stem)?).map_err(|e| format!("{stem}: {e:?}"))?;
            let (cert, proving) = certificate(dir, kept, ratchets.interface().env(), &format!("zklean_bounty_{stem}"))?;
            Ok(Improvement { old, new, cert, proving })
        };
        let (genesis, first, second, over) = (admitted("genesis")?, improves("first")?, improves("second")?, admitted("over")?);
        let weak = crate::floor_checker::ZkLeanFace::parse(&read(dir, "zklean_ratchet_weak.zlface")?).map_err(|e| format!("{e:?}"))?;
        let env = weak.holographic_env(&Default::default()).map_err(|e| format!("{e:?}"))?;
        let (cert, proving) = certificate(dir, kept, &env, "zklean_bounty_back_weak")?;
        let back = Improvement { old: second.new.clone(), new: genesis.circuit.clone(), cert, proving };
        let over = Improvement { old: genesis.circuit.clone(), new: over.circuit, cert: over.cert, proving: over.proving };
        Ok(Offers { genesis, first, second, back, over })
    }

    /// The terms of a contract that starts from [`Offers::genesis`].
    pub fn terms(&self, dir: &Path, owner: Address, reward: u64, number: u64) -> Result<Terms, String> {
        Ok(Terms {
            owner,
            floor: self.genesis.floor,
            reward,
            genesis: self.genesis.circuit.digest(),
            admits: interface(dir)?.digest(),
            ratchets: Ratchets::read(dir)?.digest(),
            number,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Delta, solana_key};
    use super::*;
    use ed25519_dalek::{Signer as _, SigningKey};

    const UNIT: u64 = 1_000_000;
    const PAYS: u64 = 20 * UNIT;

    /// `rows` payments of `s` units each.
    fn pay(s: u64, rows: u64) -> CircuitDesc {
        let gates = vec![Gate::Mul(Wire::Lit(UNIT), Wire::Lit(s), Wire::Wit(0)), Gate::Add(Wire::Inp, Wire::Wit(0), Wire::Out)];
        CircuitDesc { rows, gates }
    }

    /// Up to a lamport more than 20 units.
    fn over() -> CircuitDesc {
        let gates = vec![
            Gate::Mul(Wire::Lit(UNIT), Wire::Lit(20), Wire::Wit(0)),
            Gate::Add(Wire::Wit(0), Wire::Lit(1), Wire::Wit(3)),
            Gate::Add(Wire::Wit(1), Wire::Wit(2), Wire::Wit(3)),
            Gate::Add(Wire::Inp, Wire::Wit(1), Wire::Out),
        ];
        CircuitDesc { rows: 1, gates }
    }

    fn dead() -> CircuitDesc {
        CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Lit(1), Wire::Lit(0), Wire::Lit(0))] }
    }

    fn owner() -> SigningKey {
        SigningKey::from_bytes(&[7; 32])
    }

    fn terms(reward: u64) -> Terms {
        let owner = owner().verifying_key().to_bytes();
        Terms { owner, floor: FloorSpec { unit: UNIT, count: 20 }, reward, genesis: pay(5, 4).digest(), admits: [1; 50], ratchets: [2; 50], number: 0 }
    }

    fn full(circuit: CircuitDesc) -> Contract {
        Contract { circuit, released: 40, principal: 3 * PAYS, bounty: 1_000 }
    }

    fn improve(next: CircuitDesc) -> Move {
        Move::Improve { next, cert: vec![] }
    }

    #[test]
    fn a_circuit_is_its_code() {
        for c in [pay(5, 4), over(), dead(), CircuitDesc { rows: 0, gates: vec![] }] {
            let code = c.code();
            assert_eq!(CircuitDesc::from_code(&code), Some(c));
            assert_eq!(CircuitDesc::from_code(&code[..code.len() - 1]), None);
        }
        let mut code = pay(5, 4).code();
        code[8] = 2;
        assert_eq!(CircuitDesc::from_code(&code), None, "a gate of no kind");
    }

    /// The address of a contract names its first circuit, and terms with another have another.
    #[test]
    fn terms_say_how_a_contract_begins() {
        let t = terms(100);
        assert_eq!(t.first(), Contract::new(pay(5, 4)).commitment());
        assert_ne!(t.first(), Contract::new(over()).commitment());
        assert_ne!(t.digest(), Terms { number: 1, ..t }.digest());
    }

    /// Rows saved are paid once, however they are cut, and the principal is not what pays.
    #[test]
    fn a_prize_is_for_rows_and_out_of_the_bounty() {
        let (t, c) = (terms(100), full(pay(5, 4)));
        let (two, a) = c.after(&t, &improve(pay(10, 2))).unwrap();
        let (one, b) = two.after(&t, &improve(pay(20, 1))).unwrap();
        let (at_once, all) = c.after(&t, &improve(pay(20, 1))).unwrap();
        assert_eq!((a, b, all), (-600, -300, -900));
        assert_eq!(one, at_once);
        assert_eq!((one.principal, one.released, one.bounty), (c.principal, c.released, 100));
        // A bounty that does not reach pays what it has, and an empty one nothing.
        let (left, gain) = c.after(&terms(1_000), &improve(pay(10, 2))).unwrap();
        assert_eq!((gain, left.bounty, left.principal), (-1_000, 0, c.principal));
        assert_eq!(left.after(&terms(1_000), &improve(pay(20, 1))).unwrap().1, 0);
        // The way back earns nothing.
        assert_eq!(one.after(&t, &improve(pay(5, 4))).unwrap().1, 0);
    }

    /// `pay(20, 1)`, and two numbers of at least two whose product is `n`.
    fn asks_for_factors(n: u64) -> CircuitDesc {
        let mut c = pay(20, 1);
        c.gates.extend([
            Gate::Add(Wire::Wit(1), Wire::Lit(2), Wire::Wit(3)),
            Gate::Add(Wire::Wit(2), Wire::Lit(2), Wire::Wit(4)),
            Gate::Mul(Wire::Wit(3), Wire::Wit(4), Wire::Lit(n)),
        ]);
        c
    }

    /// `pay(20, 1)`, and a private wire that is `2^65`.
    fn asks_for_no_word() -> CircuitDesc {
        let mut c = pay(20, 1);
        c.gates.push(Gate::Mul(Wire::Lit(1 << 63), Wire::Lit(4), Wire::Wit(1)));
        c
    }

    /// Both accept the payments of the circuit in force for fewer rows, and Lean's `Ratchets` holds of them. One has wires that its author knows, and the other
    /// has wires among the numbers and none among the words.
    #[test]
    fn a_circuit_whose_payments_nobody_can_make_is_no_improvement() {
        let (p, q) = (4_294_967_291_u64, 4_294_967_279_u64);
        let (t, c) = (terms(100), full(pay(5, 4)));
        for next in [asks_for_factors(p * q), asks_for_no_word()] {
            let (a, b) = (Measure::of(&c.circuit), Measure::of(&next));
            assert!(b.cost < a.cost && b.steps <= a.steps && b.reads <= a.reads);
            let bad: Vec<_> = obligations(&c.circuit, &next).into_iter().filter(|o| o.holds == Some(false)).map(|o| o.name).collect();
            assert_eq!(bad, [DIRECT], "what a look at the statement shows is all in order");
            assert!(full(next.clone()).wires(PAYS).is_err(), "the owner has no payment");
            assert!(c.after(&t, &improve(next)).unwrap_err().contains("do not give"));
        }
        // The author has one.
        let c = asks_for_factors(p * q);
        let w = c.assign(vec![40, 40 + PAYS], |_, i| [PAYS, p - 2, q - 2, p, q][i as usize]).unwrap();
        c.check(40, 40 + PAYS, &w).unwrap();
        let (code, wires) = (c.code(), c.wires_of(&w).unwrap());
        satisfied(&Circuit::read(&code).unwrap(), 40, 40 + PAYS, &mut Reader(&wires)).map_err(|_| "satisfied").unwrap();
    }

    #[test]
    fn what_an_improvement_lacks_is_named() {
        let why = |old: &CircuitDesc, new: &CircuitDesc| {
            let bad: Vec<_> = obligations(old, new).into_iter().filter(|o| o.holds == Some(false)).map(|o| (o.name, o.shown)).collect();
            bad
        };
        assert_eq!(why(&pay(5, 4), &pay(10, 2)), []);
        assert_eq!(why(&pay(10, 2), &pay(20, 1)), []);
        let names = |l: Vec<(&'static str, String)>| l.into_iter().map(|x| x.0).collect::<Vec<_>>();
        assert_eq!(names(why(&pay(20, 1), &pay(5, 4))), ["cost new < cost old", "steps new ≤ steps old", "reads new ≤ reads old"]);
        assert_eq!(why(&pay(20, 1), &pay(20, 1)), [("cost new < cost old", "3 constraint rows, where the circuit in force has 3".into())]);
        let more = why(&pay(5, 4), &over());
        assert_eq!(more[0].0, "Within new old");
        assert_eq!(more[0].1, "a payment of 20000001 lamports: the new circuit makes it, and the one in force does not");
        assert_eq!(names(why(&pay(5, 4), &dead())), ["Within old new"], "it has no private wire to find");
        assert_eq!(names(why(&pay(5, 4), &pay(5, 1))), ["Within old new", "Within new old"]);
    }

    fn statement(before: &Contract, after: &Contract, delta: i64) -> LegStatement {
        LegStatement {
            tx: [9; 50], key: solana_key(&[3; 32]), nonce: 4, slot: 8, before: before.commitment(), after: after.commitment(),
            deltas: vec![Delta { asset: NATIVE, delta }],
        }
    }

    fn check(c: &Contract, action: Move, st: &LegStatement) -> Result<(), String> {
        BountyLeg { terms: terms(100), before: c.clone(), action }.check(None, &|d| *d, st, &st.digest())
    }

    #[test]
    fn a_payment_is_the_owners_and_the_circuits() {
        let c = full(pay(5, 4));
        let paid = |n: u64| Contract { released: c.released + n, principal: c.principal - n, ..c.clone() };
        let st = statement(&c, &paid(PAYS), -(PAYS as i64));
        let by = |k: &SigningKey, n: u64, st: &LegStatement, wires| Move::Pay { lamports: n, wires, signature: k.sign(&st.digest()).to_bytes() };
        let wires = c.wires(PAYS).unwrap();
        check(&c, by(&owner(), PAYS, &st, wires.clone()), &st).unwrap();
        assert_eq!(check(&c, by(&SigningKey::from_bytes(&[8; 32]), PAYS, &st, wires.clone()), &st).unwrap_err(), "the owner's signature");
        // Another amount has no wires, and those of this one do not do for it.
        assert!(c.wires(PAYS - 1).is_err());
        let less = statement(&c, &paid(PAYS - 1), -(PAYS as i64 - 1));
        assert!(check(&c, by(&owner(), PAYS - 1, &less, wires.clone()), &less).unwrap_err().contains("does not accept"));
        // What the leg moves is what the count does, and the count is the state's.
        let lie = statement(&c, &paid(PAYS), 1 - PAYS as i64);
        assert!(check(&c, by(&owner(), PAYS, &lie, wires.clone()), &lie).unwrap_err().contains("does not move"));
        let other = full(pay(20, 1));
        assert!(check(&other, by(&owner(), PAYS, &st, wires.clone()), &st).unwrap_err().contains("not the contract"));
        // The bounty is not for the owner to take.
        let low = Contract { principal: PAYS - 1, bounty: PAYS, ..c.clone() };
        assert_eq!(low.after(&terms(100), &by(&owner(), PAYS, &st, wires)).unwrap_err(), "more than the principal");
    }

    #[test]
    fn an_improvement_without_the_statement_is_refused() {
        let c = full(pay(5, 4));
        let (after, gain) = c.after(&terms(100), &improve(pay(10, 2))).unwrap();
        let st = statement(&c, &after, gain as i64);
        assert_eq!(check(&c, improve(pay(10, 2)), &st).unwrap_err(), "no interface of improvements");
        // Funding is anybody's.
        let fund = Move::Fund { principal: 5, bounty: 6 };
        let (after, gain) = c.after(&terms(100), &fund).unwrap();
        assert_eq!((after.principal, after.bounty, gain), (c.principal + 5, 1_006, 11));
        check(&c, fund, &statement(&c, &after, 11)).unwrap();
    }
}
