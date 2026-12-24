// SPDX-License-Identifier: AGPL-3.0-or-later
//! A verifier key that may be replaced only by a cheaper one that does the same.
//!
//! The statement is Lean `PanZk.ZkLean.ParetoRatchetFloor`:
//!
//! ```text
//! Ratchets (Step.mk old new) := Same old new ∧ cost new < cost old ∧ steps new ≤ steps old ∧ reads new ≤ reads old
//! ```
//!
//! `Same`: the two circuits accept the same updates. [`Measure`] is `cost`, `steps` and `reads`, each a sum over the circuit's own
//! gates. [`RatchetGate`] holds the circuit in force and takes a statement about it and a successor with a hiding `.zolean`
//! proof. Lean `ratchet_chain_preserves_floor_and_drops_cost` is what follows for the last circuit of any run of upgrades: it
//! is admitted for every floor the first one was, pays whatever the first one could, and costs a row less for each upgrade at least.

use std::collections::BTreeSet;

use dsig_binfield::{BinDigest, BinZkProfile};

use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
use crate::zolean_statement::goal_hash;
use crate::vk_refine::{CircuitDesc, Gate, VkError, VkNames, Wire};
use crate::vk_registry::{VkAdmitError, check_certificate, id_of};
use crate::zolean::HolographicEnv;

/// The statement former at the head of every goal over the interface.
pub const RATCHETS: &str = "PanZk.ZkLean.ParetoRatchetFloor.Ratchets";
const STEP_MK: &str = "PanZk.ZkLean.ParetoRatchetFloor.Step.mk";

/// What a circuit costs, as the statement counts it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Measure {
    /// Constraint rows of all gates: one for a product, two for a sum.
    pub cost: u128,
    /// Gates evaluated.
    pub steps: u128,
    /// Private wires read.
    pub reads: u128,
}

impl Measure {
    pub fn of(c: &CircuitDesc) -> Self {
        let sum = |f: fn(&Gate) -> u128| c.rows as u128 * c.gates.iter().map(f).sum::<u128>();
        Measure {
            cost: sum(|g| if matches!(g, Gate::Mul(..)) { 1 } else { 2 }),
            steps: sum(|_| 1),
            reads: sum(|g| {
                let (Gate::Mul(a, b, c) | Gate::Add(a, b, c)) = g;
                [a, b, c].iter().filter(|w| matches!(w, Wire::Wit(_))).count() as u128
            }),
        }
    }

    /// Strictly cheaper than `old`, with no more steps and no more reads.
    pub fn ratchets(&self, old: &Measure) -> bool {
        self.cost < old.cost && self.steps <= old.steps && self.reads <= old.reads
    }
}

#[derive(Debug)]
pub enum RatchetError {
    /// The interface, the statement or its proof.
    Admit(VkAdmitError),
    /// The statement is about another circuit than the one in force.
    AnotherBase,
    /// The successor is not cheaper, or takes more steps or reads: no proof of the statement exists.
    Regresses { old: Measure, new: Measure },
}

impl From<VkAdmitError> for RatchetError {
    fn from(e: VkAdmitError) -> Self {
        RatchetError::Admit(e)
    }
}

/// The interface of `Ratchets` as a receiver holds it.
pub struct RatchetInterface {
    face: ZkLeanFace,
    env: HolographicEnv,
    names: VkNames,
    step_mk: u64,
}

impl RatchetInterface {
    /// The interface of the `ZLFACE` text `face` and the `ZLNAMES` text `names`, whose goals must be `Ratchets` of a step.
    pub fn new(face: &str, names: &str) -> Result<Self, VkAdmitError> {
        let parsed = ZkLeanFace::parse(face).map_err(VkAdmitError::Statement)?;
        if id_of(names, RATCHETS) != Some(parsed.head) {
            return Err(VkAdmitError::Interface("the head of the interface is not Ratchets"));
        }
        let env = parsed
            .genesis_env("ratchet", &BTreeSet::new())
            .map_err(|_| VkAdmitError::Interface("the interface is not the environment whose root Lean computed"))?;
        let step_mk = id_of(names, STEP_MK).ok_or(VkAdmitError::Interface("no Step.mk"))?;
        Ok(RatchetInterface { face: parsed, env, names: VkNames::parse_circuits(names).map_err(VkAdmitError::Claim)?, step_mk })
    }

    /// The environment a prover builds its witness in.
    pub fn env(&self) -> &HolographicEnv {
        &self.env
    }

    /// The circuit and its successor a statement's public words are about.
    pub fn step_of_statement(&self, pub_io: &[u64]) -> Result<(CircuitDesc, CircuitDesc), VkAdmitError> {
        let t = self.face.statement_code_pub(pub_io).map_err(VkAdmitError::Statement)?;
        match t.spine() {
            (CodeTerm::Const(id, us), args) if *id == self.step_mk && us.is_empty() && args.len() == 2 => {
                let circuit = |i: usize| self.names.circuit(args[i]).map_err(VkAdmitError::Claim);
                Ok((circuit(0)?, circuit(1)?))
            }
            _ => Err(VkAdmitError::Claim(VkError::Term("a step"))),
        }
    }

    /// The digest of the statement `Ratchets (Step.mk old new)`.
    pub fn goal(&self, old: &CircuitDesc, new: &CircuitDesc) -> Result<BinDigest, VkAdmitError> {
        let app = |f, a| CodeTerm::App(Box::new(f), Box::new(a));
        let step = app(app(CodeTerm::Const(self.step_mk, Vec::new()), self.names.encode_circuit(old)), self.names.encode_circuit(new));
        Ok(goal_hash(self.face.head, &step, &BTreeSet::new()))
    }
}

/// The circuit in force and how it got there.
pub struct RatchetGate {
    iface: RatchetInterface,
    profile: BinZkProfile,
    padded: bool,
    current: CircuitDesc,
    upgrades: u64,
}

impl RatchetGate {
    /// A gate that starts from `genesis` and checks every proof at [`FLOOR_PROFILE`], padded to its bucket.
    pub fn new(iface: RatchetInterface, genesis: CircuitDesc) -> Self {
        RatchetGate { iface, profile: FLOOR_PROFILE, padded: true, current: genesis, upgrades: 0 }
    }

    /// The same at the reduced profile `Everyday80` and for proofs without padding: small, fast proofs for tests.
    #[doc(hidden)]
    pub fn reduced_for_testing(iface: RatchetInterface, genesis: CircuitDesc) -> Self {
        RatchetGate { profile: BinZkProfile::Everyday80, padded: false, ..Self::new(iface, genesis) }
    }

    pub fn interface(&self) -> &RatchetInterface {
        &self.iface
    }

    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    pub fn current(&self) -> &CircuitDesc {
        &self.current
    }

    pub fn upgrades(&self) -> u64 {
        self.upgrades
    }

    /// Put in force the successor of the statement with the public words `pub_io`, on the proof `cert`.
    pub fn admit_statement(&mut self, pub_io: &[u64], cert: &[u8]) -> Result<&CircuitDesc, RatchetError> {
        let (old, new) = self.iface.step_of_statement(pub_io)?;
        if old != self.current {
            return Err(RatchetError::AnotherBase);
        }
        self.admit(new, cert)
    }

    /// Put `new` in force, on the proof `cert` of the statement about the circuit in force and it.
    pub fn admit(&mut self, new: CircuitDesc, cert: &[u8]) -> Result<&CircuitDesc, RatchetError> {
        let (was, is) = (Measure::of(&self.current), Measure::of(&new));
        if !is.ratchets(&was) {
            return Err(RatchetError::Regresses { old: was, new: is });
        }
        let goal = self.iface.goal(&self.current, &new)?;
        check_certificate(&self.iface.env.env_root, &goal, cert, self.padded, self.profile)?;
        (self.current, self.upgrades) = (new, self.upgrades + 1);
        Ok(&self.current)
    }
}
