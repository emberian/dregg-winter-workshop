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
use dsig_solana_wire::ledger_run::{Crossing, compress};
use dsig_solana_wire::vault_floor::{Circuit, floor_digest, satisfied};

use super::bounty_hunter::{self, KernelInput, Order, Weights};
use super::evidence::{Address, VkDesc};
use super::operator::signed_by;
use super::self_upgrade::{Candidate, certificate, interface, read};
use super::step::claims::{key_of, vk_of};
use super::step::{Root, home_of, short, tx_of, wide};
use super::vault::FloorSpec;
use super::word_ratchet;
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::floor_checker::FLOOR_PROFILE;
use crate::ratchet_floor::{Measure, RatchetInterface};
use crate::vk_refine::{CircuitDesc, Gate, VkError, Wire};
use crate::vk_registry::{VkAdmitError, check_certificate};
use crate::zklean::parse_zlpub;

#[path = "kernel_bounty_port.rs"]
pub mod port;

/// What an account of this kind is, for good.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// Who may release the principal.
    pub owner: Address,
    /// What a payment may come to, at most.
    pub floor: FloorSpec,
    /// Lamports for each constraint row that an improvement saves.
    pub reward: u64,
    /// The first circuit, as [`circuit_name`] has it.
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

/// What a contract calls a circuit: its digest beside a block with the rows that it costs, so that whoever has the contract's commitment can be shown the rows alone ([`Contract::COST`]).
pub fn circuit_name(c: &CircuitDesc) -> Digest {
    wide(&compress(&short(&c.digest()), &rows_of(c)))
}

/// The rows that a circuit costs, or the most there is.
fn rows_of(c: &CircuitDesc) -> Root {
    [u64::try_from(Measure::of(c).cost).unwrap_or(u64::MAX), 0, 0, 0]
}

fn commitment(circuit: &Digest, released: u64, principal: u64, bounty: u64) -> Digest {
    wide(&compress(&short(circuit), &[released, principal, bounty, 0]))
}

impl Contract {
    /// One that nobody has paid into.
    pub fn new(circuit: CircuitDesc) -> Self {
        Contract { circuit, released: 0, principal: 0, bounty: 0 }
    }

    pub fn commitment(&self) -> Digest {
        commitment(&circuit_name(&self.circuit), self.released, self.principal, self.bounty)
    }

    /// The way from the commitment down to the block that begins with the rows that the circuit in force costs: `true` is the right side.
    pub const COST: [bool; 2] = [false, true];

    /// The two sides of a digest that is on that way, for whoever shows the rows under a root of the ledger ([`super::market_evidence::show_ledger`]).
    pub fn sides(&self, x: &Root) -> Option<[Root; 2]> {
        let name = short(&circuit_name(&self.circuit));
        let there = [[name, [self.released, self.principal, self.bounty, 0]], [short(&self.circuit.digest()), rows_of(&self.circuit)]];
        there.into_iter().find(|[l, r]| compress(l, r) == *x)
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
            genesis: circuit_name(&self.genesis.circuit),
            admits: interface(dir)?.digest(),
            ratchets: Ratchets::read(dir)?.digest(),
            number,
        })
    }
}

// --- Kernels ---

/// What an account with a kernel is, for good (Lean `PanZk.ZkLean.SkewRatchetBounty`). A kernel is a circuit of 64-bit words (`SLBC`) with the order in which its
/// words are computed (`SLRN`). The account pays whoever puts a lighter kernel in force that takes the same public words and that anybody runs from the given ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelTerms {
    /// Who may release the principal.
    pub owner: Address,
    /// Who takes back what of the bounty no prize can reach.
    pub sponsor: Address,
    /// Lamports for each unit of weight that an improvement saves.
    pub reward: u64,
    /// How many of a kernel's public words are given from outside. The kernel computes the others, and no word of it comes from elsewhere (Lean `Kernel.direct`).
    pub given: u64,
    pub weights: Weights,
    /// The most definitions of an order, and the most nodes of a kernel (Lean `Budgets`).
    pub max_steps: u64,
    pub max_nodes: u64,
    /// Contracts with the same terms are told apart by it.
    pub number: u64,
}

impl KernelTerms {
    fn digest_as(&self, what: &[u8]) -> Digest {
        let w = self.weights;
        let n = [self.reward, self.given, w.mul, w.and, w.shifted, w.shout, self.max_steps, self.max_nodes, self.number].map(u64::to_le_bytes).concat();
        digest50(what, &[&self.owner, &self.sponsor, &n])
    }

    pub fn digest(&self) -> Digest {
        self.digest_as(b"solana-squared.vk.kernel-bounty/v1")
    }

    /// The floor the kernel bounty account is under in the ledger.
    pub fn floor_digest(&self) -> Digest {
        self.digest_as(b"solana-squared.kernel-bounty-floor/v1")
    }

    /// Whether the terms have positive row weights and non-zero run budgets.
    pub fn fits(&self) -> bool {
        let w = self.weights;
        (w.mul | w.and | w.shifted | w.shout) != 0 && self.max_steps > 0 && self.max_nodes > 0
    }
}

/// The kernel in force, a principal and a bounty (Lean `Contract`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelContract {
    pub slbc: Vec<u8>,
    pub slrn: Vec<u8>,
    pub principal: u64,
    pub bounty: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelMove {
    Fund { principal: u64, bounty: u64 },
    Pay { lamports: u64 },
    /// Put another kernel in force. `certificate` is of the two kernels and of `finder`, by a list of passes or a `.zolean` proof ([`super::word_ratchet`]), and `finder` has the prize.
    Improve { slbc: Vec<u8>, slrn: Vec<u8>, certificate: Vec<u8>, finder: [u8; 32] },
    /// The sponsor takes back what no prize can reach.
    Refund { lamports: u64 },
}

/// Whom a move pays out of the account, and how much (Lean `Move.credit`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Paid {
    Nobody,
    Owner(u64),
    Finder([u8; 32], u64),
    Sponsor(u64),
}

/// Where the prize of a [`KernelMove::Improve`] is credited.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum KernelPayout {
    #[default]
    /// Paid via an L1 exit (`Crossing::value(key_of(&finder), prize)`), needing no signature from `finder`.
    Above,
    /// Paid to an L2 account belonging to `finder` in the same transaction.
    Here(Root),
}

/// A leg of a kernel bounty account (Lean `PanZk.ZkLean.SkewRatchetBounty.Leg`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelLeg {
    pub terms: KernelTerms,
    pub before: KernelContract,
    pub action: KernelMove,
    /// Transaction salt (binds `exits` / `to` in `Improve` so the prize cannot be redirected away from `finder`).
    pub salt: Root,
    /// Where an improvement prize is credited (`Above` for sealed GGM openings, `Here(to)` for signed L2 claims).
    pub payout: KernelPayout,
    /// Owner signature for `Pay`, sponsor signature for `Refund`; `None` for `Fund` / `Improve`.
    pub signature: Option<[u8; 64]>,
}

struct KernelTransition {
    after: KernelContract,
    gain: i128,
    paid: Paid,
    /// None when the circuit stayed the same.
    new_weight: Option<u128>,
}

impl KernelTransition {
    fn commitment(&self, old: &KernelInput<'_>, t: &KernelTerms) -> Result<Digest, String> {
        let weight = match self.new_weight {
            Some(w) => w,
            None => old.weight(&t.weights)?,
        };
        Ok(self.after.commitment_at_weight(weight))
    }
}

impl KernelContract {
    /// One that nobody has paid into yet.
    pub fn new(slbc: Vec<u8>, slrn: Vec<u8>) -> Self {
        KernelContract { slbc, slrn, principal: 0, bounty: 0 }
    }

    /// Whether the kernel is direct from the `given` prompt public words and fits `t`'s budgets (Lean `Kernel.direct`, `Budgets`).
    pub fn direct(&self, t: &KernelTerms) -> Result<(), String> {
        let given = usize::try_from(t.given).map_err(|_| "more given words than a kernel has")?;
        let c = bounty_hunter::Circuit::decode(&self.slbc).map_err(|e| format!("the kernel in force: {e:?}"))?;
        let o = Order::decode(&self.slrn).map_err(|e| format!("the kernel order: {e:?}"))?;
        if !bounty_hunter::run_ok(&c, &o) {
            return Err("the kernel order does not reach every word".into());
        }
        if !o.inputs.iter().all(|(w, at)| (*at as usize) < given && c.public.get(*at as usize) == Some(w)) {
            return Err("the kernel order takes an input that is not of the prompt".into());
        }
        if o.defs.len() as u64 > t.max_steps {
            return Err("the kernel order has more definitions than the terms allow".into());
        }
        if c.nodes(&o) > t.max_nodes {
            return Err("the kernel has more nodes than the terms allow".into());
        }
        Ok(())
    }

    /// What the kernel in force weighs (Lean `Kernel.cost`).
    pub fn weight(&self, t: &KernelTerms) -> Result<u128, String> {
        self.input().weight(&t.weights)
    }

    fn input(&self) -> KernelInput<'_> {
        KernelInput::new(&self.slbc, &self.slrn)
    }

    fn name_parts(&self, weight: u128) -> [Root; 2] {
        let inner = short(&digest50(b"solana-squared.kernel/v1", &[&self.slbc, &self.slrn]));
        [inner, [u64::try_from(weight).unwrap_or(u64::MAX), 0, 0, 0]]
    }

    fn name_at_weight(&self, weight: u128) -> Root {
        let [inner, cost] = self.name_parts(weight);
        compress(&inner, &cost)
    }

    fn commitment_at_weight(&self, weight: u128) -> Digest {
        wide(&compress(&self.name_at_weight(weight), &[0, self.principal, self.bounty, 0]))
    }

    /// What the account calls its kernel: the digest of its circuit and of its order beside a block that begins with what it weighs, where [`circuit_name`] has a
    /// circuit's rows.
    pub fn kernel_name(&self, t: &KernelTerms) -> Result<Digest, String> {
        Ok(wide(&self.name_at_weight(self.weight(t)?)))
    }

    pub fn commitment(&self, t: &KernelTerms) -> Result<Digest, String> {
        Ok(self.commitment_at_weight(self.weight(t)?))
    }

    /// The two sides of a digest on the way down to the kernel's weight (`Contract::COST`), for whoever shows it under a root of the ledger.
    pub fn sides(&self, t: &KernelTerms, x: &Root) -> Option<[Root; 2]> {
        let [inner, cost] = self.name_parts(self.weight(t).ok()?);
        let name = compress(&inner, &cost);
        let there = [[name, [0, self.principal, self.bounty, 0]], [inner, cost]];
        there.into_iter().find(|[l, r]| compress(l, r) == *x)
    }

    /// The contract after `m`, the lamports that the account gains by it, and whom it pays (Lean `Leg`). That the owner or the sponsor signed is not looked at.
    ///
    /// An improvement is taken when its certificate is of the kernel in force, of the new one and of the finder, its passes lead from the one circuit to the other,
    /// the new order reaches every word from given public words alone, in no more definitions than the old one and within the terms' budgets, and the new kernel
    /// weighs less. The finder has `reward` for each unit of weight saved, or what is left of the bounty. A refund leaves `reward` for each unit of the weight of the
    /// kernel in force, which is all that improvements of it can ever earn (Lean `prizes_bounded`, `refund_leaves_prizes`).
    pub fn after(&self, t: &KernelTerms, m: &KernelMove) -> Result<(KernelContract, i128, Paid), String> {
        let change = self.transition(t, m, &self.input())?;
        Ok((change.after, change.gain, change.paid))
    }

    /// The same move with its resulting commitment for the ledger.
    pub fn after_with_commitment(&self, t: &KernelTerms, m: &KernelMove) -> Result<(KernelContract, i128, Paid, Digest), String> {
        let current = self.input();
        let change = self.transition(t, m, &current)?;
        let commitment = change.commitment(&current, t)?;
        Ok((change.after, change.gain, change.paid, commitment))
    }

    fn transition(&self, t: &KernelTerms, m: &KernelMove, current: &KernelInput<'_>) -> Result<KernelTransition, String> {
        let mut new_weight = None;
        let (after, gain, paid) = match m {
            KernelMove::Fund { principal, bounty } => {
                let sum = |a: u64, b: u64| a.checked_add(b).ok_or("more lamports than there are");
                (KernelContract { principal: sum(self.principal, *principal)?, bounty: sum(self.bounty, *bounty)?, ..self.clone() }, i128::from(*principal) + i128::from(*bounty), Paid::Nobody)
            }
            KernelMove::Pay { lamports } => {
                let principal = self.principal.checked_sub(*lamports).ok_or("more than the principal")?;
                (KernelContract { principal, ..self.clone() }, -i128::from(*lamports), Paid::Owner(*lamports))
            }
            KernelMove::Improve { slbc, slrn, certificate, finder } => {
                let given = usize::try_from(t.given).map_err(|_| "more given words than a kernel has")?;
                let report = word_ratchet::measured(current, (&self.slbc, &self.slrn), (slbc, slrn), certificate, finder, &t.weights, given)?;
                let [was, is] = report.weights;
                let [old, new] = report.definitions;
                if new > old || new as u64 > t.max_steps {
                    return Err("an order of more definitions than the kernel in force has, or than the terms allow".into());
                }
                if report.new_nodes > t.max_nodes {
                    return Err("a kernel of more nodes than the terms allow".into());
                }
                let prize = (u128::from(t.reward).saturating_mul(was - is)).min(u128::from(self.bounty)) as u64;
                new_weight = Some(is);
                (KernelContract { slbc: slbc.clone(), slrn: slrn.clone(), bounty: self.bounty - prize, principal: self.principal }, -i128::from(prize), Paid::Finder(*finder, prize))
            }
            KernelMove::Refund { lamports } => {
                let kept = u128::from(t.reward).saturating_mul(current.weight(&t.weights)?).saturating_add(u128::from(*lamports));
                if kept > u128::from(self.bounty) {
                    return Err("a prize could still reach it".into());
                }
                (KernelContract { bounty: self.bounty - lamports, ..self.clone() }, -i128::from(*lamports), Paid::Sponsor(*lamports))
            }
        };
        Ok(KernelTransition { after, gain, paid, new_weight })
    }
}

/// Whether the transaction of the leg `st` gives `prize` to `finder` and to nobody else: it touches the account that pays and, unless the prize leaves the ledger, an account
/// of the finder's.
pub(super) fn pays_finder(salt: &Root, payout: KernelPayout, st: &LegStatement, finder: &[u8; 32], prize: u64) -> Result<(), String> {
    let expected_tx = match payout {
        KernelPayout::Above => {
            let exits = if prize > 0 { vec![Crossing::value(key_of(finder), prize)] } else { vec![] };
            wide(&tx_of(salt, &exits, std::iter::once(short(&st.key))))
        }
        KernelPayout::Here(to) => {
            let allowed = to == key_of(finder) || to == home_of(&vk_of(&VkDesc::Signer(*finder)), None, &[0; 4], 0);
            if !allowed {
                return Err("the improvement payout account is not the finder's".into());
            }
            wide(&tx_of(salt, &[], [short(&st.key), to].into_iter()))
        }
    };
    if expected_tx == st.tx { Ok(()) } else { Err("the improvement transaction does not credit the finder".into()) }
}

impl KernelLeg {
    /// Whether the leg `st` of a kernel bounty account with these terms is this move.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        if !self.terms.fits() {
            return Err("invalid kernel bounty terms".into());
        }
        let current = self.before.input();
        if name(&self.before.commitment_at_weight(current.weight(&self.terms.weights)?)) != st.before {
            return Err("not the kernel contract as it is now".into());
        }
        let change = self.before.transition(&self.terms, &self.action, &current)?;
        let (gain, paid) = (change.gain, change.paid);
        if name(&change.commitment(&current, &self.terms)?) != st.after {
            return Err("the kernel contract after it is another".into());
        }
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || st.deltas.iter().map(|d| d.delta as i128).sum::<i128>() != gain {
            return Err("the leg does not move what the kernel contract does".into());
        }
        match (&self.action, paid) {
            (KernelMove::Fund { .. }, Paid::Nobody) => Ok(()),
            (KernelMove::Pay { .. }, Paid::Owner(_)) => {
                let sig = self.signature.as_ref().ok_or("the owner's signature")?;
                if signed_by(&self.terms.owner, signed, sig) { Ok(()) } else { Err("the owner's signature".into()) }
            }
            (KernelMove::Refund { .. }, Paid::Sponsor(_)) => {
                let sig = self.signature.as_ref().ok_or("the sponsor's signature")?;
                if signed_by(&self.terms.sponsor, signed, sig) { Ok(()) } else { Err("the sponsor's signature".into()) }
            }
            (KernelMove::Improve { .. }, Paid::Finder(finder, prize)) => pays_finder(&self.salt, self.payout, st, &finder, prize),
            _ => Err("unexpected kernel bounty payout".into()),
        }
    }
}

#[cfg(test)]
mod kernel_tests {
    use dsig_slab::word_ops::ShiftOp;

    use super::bounty_hunter::{Circuit, Def, Form, Kind, Row, supercompile_slbc_slrn};
    use super::*;

    /// `c = a + b` without carries, by way of a word of its own: public `a`, `b`, `c`, of which the first two are given.
    fn twice() -> (Vec<u8>, Vec<u8>) {
        let mut empty = b"SLBC".to_vec();
        empty.extend([1u32, 0, 0, 0, 0, 0, 0].iter().flat_map(|n| n.to_le_bytes()));
        let is = |x: u32, of: &[u32]| {
            let terms = std::iter::once(x).chain(of.iter().copied()).map(|w| (w, ShiftOp::Id)).collect();
            Row([Form::default(), Form::default(), Form { k: 0, terms }])
        };
        let mut c = Circuit::decode(&empty).unwrap();
        (c.words, c.public, c.rows) = (4, vec![0, 1, 2], vec![is(3, &[0, 1]), is(2, &[3])]);
        let word = |x, row| Def::Word { kind: Kind::Row, x, row };
        let order = Order { inputs: vec![(0, 0), (1, 1)], defs: vec![word(3, 0), word(2, 1)] };
        (c.encode(), order.encode(&c))
    }

    fn terms() -> KernelTerms {
        KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 2, weights: Weights::default(), max_steps: 8, max_nodes: 64, number: 0 }
    }

    /// The four buffers and both cost vectors are checked in Lean by the guards in this same source.
    #[test]
    fn slab_supercompile_codec_replay_parity() {
        use bounty_hunter::{Cost, HuntError, check_measured, decode_passes, encode_passes, replay, run_ok};

        // Restrict the comparison to the common decoder, replay and execution-order checks.
        fn shared([old, new, ord, passes]: &[Vec<u8>; 4]) -> Option<(Vec<u8>, Vec<u64>)> {
            let a = Circuit::decode(old).ok()?;
            let b = Circuit::decode(new).ok()?;
            let d = replay(&a, &decode_passes(passes).ok()?)?;
            if d != b || !run_ok(&b, &Order::decode(ord).ok()?) {
                return None;
            }
            let coordinates = |c: Cost| [c.mul_rows, c.and_rows, c.shifted_terms, c.shout_lookups];
            Some((d.encode(), [a.cost(), b.cost()].into_iter().flat_map(coordinates).collect()))
        }

        const KAT: &str = include_str!("../../../../../dsig-v2/lean/Dsig/Compiler/SlabSupercompileKat.lean");
        let samples = KAT.split_once("private def samples").unwrap().1.split_once("private def coordinates").unwrap().0;
        let arrays: Vec<Vec<u8>> = samples.split("#[").skip(1).map(|array| {
            let (values, _) = array.split_once(']').unwrap();
            values.split(',').map(|value| value.trim().parse().unwrap()).collect()
        }).collect();
        assert_eq!(arrays.len(), 3 * 6);
        for sample in arrays.chunks_exact(6) {
            let [costs, old, was, new, ord, passes] = sample else { unreachable!() };
            let input = [old.clone(), new.clone(), ord.clone(), passes.clone()];
            let expected = (new.clone(), costs.iter().copied().map(u64::from).collect::<Vec<_>>());
            assert_eq!(shared(&input).unwrap(), expected);

            // Check the actual search output and the receiver used for a bounty, including the two weights.
            let weights = Weights::default();
            let finder = [9; 32];
            let up = supercompile_slbc_slrn(old, was, &weights).unwrap().unwrap();
            assert_eq!((&up.slbc, &up.slrn, &encode_passes(&up.passes)), (new, ord, passes));
            let before = KernelInput::new(old, was);
            let certificate = up.certificate(old, was, &finder);
            let measured = check_measured(&before, (new, ord), &certificate, &finder, &weights, 2).unwrap();
            assert_eq!(measured.weights, [up.before.weigh(&weights), up.after.weigh(&weights)]);

            // The first prompt position is outside the common check. Rebind the certificate so the
            // refusal tests the prompt rule itself, independently of the certificate digest.
            let mut other = input.clone();
            other[2][16] = 1;
            assert_eq!(shared(&other).unwrap(), expected);
            let changed = bounty_hunter::Upgrade { slrn: other[2].clone(), ..up };
            let cert = changed.certificate(old, was, &finder);
            let refused = check_measured(&before, (new, &changed.slrn), &cert, &finder, &weights, 2);
            assert!(matches!(refused, Err(HuntError::Refused("an input that is not of the prompt"))));

            // Mutations in SlabSupercompileKat.rejects. First change one decoded value in each
            // buffer, then check complete consumption and truncation independently of replay.
            for (i, at, value) in [(0, 32, 1), (1, 32, 1), (2, ord.len() - 8, 0), (3, 12, 2)] {
                let mut bad = input.clone();
                bad[i][at] = value;
                assert!(shared(&bad).is_none(), "field in buffer {i}");
                bad[i] = input[i].clone();
                bad[i].push(0);
                assert!(shared(&bad).is_none(), "trailing byte in buffer {i}");
                bad[i].truncate(input[i].len() - 1);
                assert!(shared(&bad).is_none(), "truncated buffer {i}");
            }
            other = input;
            other[3] = encode_passes(&[]);
            assert!(shared(&other).is_none());
        }
    }

    /// Lean `Leg`: an improvement pays the finder that its certificate names and nobody else, out of the bounty; a refund takes what no prize can reach; and neither
    /// touches the principal.
    #[test]
    fn a_lighter_kernel_pays_its_finder_and_the_sponsor_takes_back_the_rest() {
        let (t, (slbc, slrn), finder) = (terms(), twice(), [9; 32]);
        let up = supercompile_slbc_slrn(&slbc, &slrn, &t.weights).unwrap().expect("a lighter kernel");
        let certificate = up.certificate(&slbc, &slrn, &finder);
        let c = KernelContract { slbc, slrn, principal: 1_000, bounty: 10_000 };
        let improve = |finder: [u8; 32]| KernelMove::Improve { slbc: up.slbc.clone(), slrn: up.slrn.clone(), certificate: certificate.clone(), finder };

        use bounty_hunter::{CIRCUIT_DECODES, ORDER_DECODES};
        CIRCUIT_DECODES.set(0);
        ORDER_DECODES.set(0);
        let (next, gain, paid) = c.after(&t, &improve(finder)).unwrap();
        assert_eq!((CIRCUIT_DECODES.get(), ORDER_DECODES.get()), (2, 2));
        CIRCUIT_DECODES.set(0);
        ORDER_DECODES.set(0);
        let committed = c.after_with_commitment(&t, &improve(finder)).unwrap();
        assert_eq!((CIRCUIT_DECODES.get(), ORDER_DECODES.get()), (2, 2));
        assert_eq!(committed, (next.clone(), gain, paid, next.commitment(&t).unwrap()));
        let saved = u64::try_from(c.weight(&t).unwrap() - next.weight(&t).unwrap()).unwrap();
        assert!(saved > 0);
        assert_eq!((gain, paid), (-i128::from(100 * saved), Paid::Finder(finder, 100 * saved)));
        assert_eq!((next.principal, next.bounty, &next.slbc), (1_000, 10_000 - 100 * saved, &up.slbc));
        assert_ne!(c.commitment(&t).unwrap(), next.commitment(&t).unwrap());

        // Whoever sees the certificate cannot hand it in for themselves.
        assert!(c.after(&t, &improve([8; 32])).unwrap_err().contains("another finder"));
        // Nor is it of another kernel, or taken past the budgets.
        assert!(next.after(&t, &improve(finder)).is_err());
        assert!(c.after(&KernelTerms { max_steps: 0, ..t }, &improve(finder)).unwrap_err().contains("definitions"));
        assert!(c.after(&KernelTerms { max_nodes: 1, ..t }, &improve(finder)).unwrap_err().contains("nodes"));
        // A bounty that does not reach pays what it has.
        let poor = KernelContract { bounty: 7, ..c.clone() };
        assert_eq!(poor.after(&t, &improve(finder)).unwrap().2, Paid::Finder(finder, 7));

        // The sponsor takes back what is over `reward` for each unit of the kernel's weight, and no more.
        let spare = next.bounty - 100 * u64::try_from(next.weight(&t).unwrap()).unwrap();
        let (back, gain, paid) = next.after(&t, &KernelMove::Refund { lamports: spare }).unwrap();
        assert_eq!((gain, paid, back.principal, back.bounty), (-i128::from(spare), Paid::Sponsor(spare), 1_000, next.bounty - spare));
        assert!(next.after(&t, &KernelMove::Refund { lamports: spare + 1 }).unwrap_err().contains("prize"));
        // The principal is the owner's, and the bounty is not.
        let (paid_out, gain, paid) = back.after(&t, &KernelMove::Pay { lamports: 1_000 }).unwrap();
        assert_eq!((gain, paid, paid_out.principal, paid_out.bounty), (-1_000, Paid::Owner(1_000), 0, back.bounty));
        assert_eq!(back.after(&t, &KernelMove::Pay { lamports: 1_001 }).unwrap_err(), "more than the principal");
    }

    #[test]
    fn kernel_leg_binds_finder_payout_and_signatures() {
        use super::super::Delta;
        use ed25519_dalek::{Signer as _, SigningKey};

        let owner_sk = SigningKey::from_bytes(&[11; 32]);
        let sponsor_sk = SigningKey::from_bytes(&[12; 32]);
        let t = KernelTerms { owner: owner_sk.verifying_key().to_bytes(), sponsor: sponsor_sk.verifying_key().to_bytes(), ..terms() };
        let (slbc, slrn) = twice();
        let c = KernelContract { slbc: slbc.clone(), slrn: slrn.clone(), principal: 1_000, bounty: 10_000 };
        c.direct(&t).unwrap();
        let finder = [9; 32];
        let up = supercompile_slbc_slrn(&slbc, &slrn, &t.weights).unwrap().unwrap();
        let cert = up.certificate(&slbc, &slrn, &finder);
        let action = KernelMove::Improve { slbc: up.slbc.clone(), slrn: up.slrn.clone(), certificate: cert, finder };
        let (after, gain, Paid::Finder(_, prize)) = c.after(&t, &action).unwrap() else { unreachable!() };
        let key = key_of(&[0x55; 32]);
        let salt = [7, 8, 9, 10];

        // Above exit payout bound strictly to `finder`.
        let exits = vec![Crossing::value(key_of(&finder), prize)];
        let tx = wide(&tx_of(&salt, &exits, std::iter::once(key)));
        let st = LegStatement { tx, key: wide(&key), nonce: 0, slot: 1, before: c.commitment(&t).unwrap(), after: after.commitment(&t).unwrap(), deltas: vec![Delta { asset: NATIVE, delta: gain as i64 }] };
        let leg = KernelLeg { terms: t, before: c.clone(), action: action.clone(), salt, payout: KernelPayout::Above, signature: None };
        use bounty_hunter::{CIRCUIT_DECODES, ORDER_DECODES};
        CIRCUIT_DECODES.set(0);
        ORDER_DECODES.set(0);
        leg.check(&|d| *d, &st, &st.digest()).unwrap();
        assert_eq!((CIRCUIT_DECODES.get(), ORDER_DECODES.get()), (2, 2));

        // Redirecting the exit to another pubkey is refused because `st.tx` mismatches.
        let stolen = LegStatement { tx: wide(&tx_of(&salt, &[Crossing::value(key_of(&[0xaa; 32]), prize)], std::iter::once(key))), ..st.clone() };
        assert!(leg.check(&|d| *d, &stolen, &stolen.digest()).unwrap_err().contains("credit the finder"));

        // Pay requires owner signature; Refund requires sponsor signature.
        let (paid_c, pay_gain, _) = c.after(&t, &KernelMove::Pay { lamports: 500 }).unwrap();
        let pay_st = LegStatement { before: c.commitment(&t).unwrap(), after: paid_c.commitment(&t).unwrap(), deltas: vec![Delta { asset: NATIVE, delta: pay_gain as i64 }], ..st.clone() };
        let mut pay_leg = KernelLeg { terms: t, before: c.clone(), action: KernelMove::Pay { lamports: 500 }, salt, payout: KernelPayout::Above, signature: Some(owner_sk.sign(&pay_st.digest()).to_bytes()) };
        pay_leg.check(&|d| *d, &pay_st, &pay_st.digest()).unwrap();
        pay_leg.signature = Some(sponsor_sk.sign(&pay_st.digest()).to_bytes());
        assert_eq!(pay_leg.check(&|d| *d, &pay_st, &pay_st.digest()).unwrap_err(), "the owner's signature");

        let spare = after.bounty - t.reward * u64::try_from(after.weight(&t).unwrap()).unwrap();
        let (ref_c, ref_gain, _) = after.after(&t, &KernelMove::Refund { lamports: spare }).unwrap();
        let ref_st = LegStatement { before: after.commitment(&t).unwrap(), after: ref_c.commitment(&t).unwrap(), deltas: vec![Delta { asset: NATIVE, delta: ref_gain as i64 }], ..st };
        let mut ref_leg = KernelLeg { terms: t, before: after, action: KernelMove::Refund { lamports: spare }, salt, payout: KernelPayout::Above, signature: Some(sponsor_sk.sign(&ref_st.digest()).to_bytes()) };
        ref_leg.check(&|d| *d, &ref_st, &ref_st.digest()).unwrap();
        ref_leg.signature = None;
        assert_eq!(ref_leg.check(&|d| *d, &ref_st, &ref_st.digest()).unwrap_err(), "the sponsor's signature");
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
        Terms { owner, floor: FloorSpec { unit: UNIT, count: 20 }, reward, genesis: circuit_name(&pay(5, 4)), admits: [1; 50], ratchets: [2; 50], number: 0 }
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

    /// The rows of the circuit in force are down the way that a market reads, before and after an improvement.
    #[test]
    fn the_rows_are_under_the_commitment() {
        let t = terms(100);
        let c = full(pay(5, 4));
        let next = c.after(&t, &improve(pay(20, 1))).unwrap().0;
        for c in [c, next] {
            let end = Contract::COST.iter().fold(short(&c.commitment()), |x, right| c.sides(&x).unwrap()[usize::from(*right)]);
            assert_eq!(u128::from(end[0]), Measure::of(&c.circuit).cost);
            assert_eq!(c.sides(&end), None);
        }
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
