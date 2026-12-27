// SPDX-License-Identifier: AGPL-3.0-or-later
//! Treasuries that may replace their own verifier key, under a floor no key of theirs goes below.
//!
//! A treasury's commitment is the count of lamports it has released ([`commitment`]). Its key names a floor, a circuit
//! admitted for that floor and an owner's signature key ([`VkDesc::Vault`]). A leg is a proof that the circuit takes the count
//! before to the count after, signed by the owner, and moves out of the account what the count gained and nothing else.
//!
//! A floor ([`FloorSpec`]) is Lean `PanZk.ZkLean.VaultFloor.FloorSpec`: one update releases no more than `unit * count`
//! lamports. A circuit is admitted for it ([`FloorRegistry::admit_statement`]) on a hiding `.zolean` proof of
//!
//! ```text
//! VaultAdmits (Claim.mk floor vk) := VaultSafe floor vk ∧ VaultLive vk
//! ```
//!
//! every update the circuit accepts is one the floor allows, and from every count some update releases a lamport or more.
//! The floor and the circuit are read off the statement's public words. Lean
//! `PanZk.Zkvm.SolanaSquared.Vault.treasury_conserves` is what follows for the account, through any number of changes of key.
//!
//! **L1 takes nobody's word for it.** An instance names a [`Checker`]: the key under which L1 checks proofs of the `.zolean` book, and
//! what the statement is written with. L1 writes the statement about a floor and a circuit itself and accepts them on a finished check of
//! a certificate of that statement ([`super::step::l1_floor`]); an update of the account it runs, on the circuit's wires. Lean
//! `SolanaSquaredBook/L1Vault`.
//!
//! The Lean circuit is over the naturals and the proved one over 64-bit words (`vk_refine`), so an admitted circuit is live up
//! to counts near `2^64` lamports.

use std::collections::BTreeSet;

use dsig_binfield::{BinDigest, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::SlabCircuitProof;
pub use dsig_solana_wire::vault_floor::Checker;
use dsig_solana_wire::vault_floor::{floor_digest, id};
use ed25519_dalek::{Signer as _, SigningKey};

use super::Digest;
use super::evidence::{Address, Proof, VkDesc, cell_commitment};
use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
use crate::zolean_statement::goal_hash;
use crate::vk_refine::{CircuitDesc, CompiledVk, VkError, VkNames, Witness, compile_circuit};
use crate::vk_registry::{VkAdmitError, check_certificate, id_of};
use crate::zolean::{HolographicEnv, digest48_to_words};

/// The statement former at the head of every goal over the interface.
pub const VAULT_ADMITS: &str = "PanZk.ZkLean.VaultFloor.VaultAdmits";
const CLAIM_MK: &str = "PanZk.ZkLean.VaultFloor.Claim.mk";
const SPEC_MK: &str = "PanZk.ZkLean.VaultFloor.FloorSpec.mk";

/// The commitment of a treasury that has released `released` lamports.
pub fn commitment(released: u64) -> Digest {
    cell_commitment(released)
}

/// One update releases at most `unit * count` lamports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloorSpec {
    pub unit: u64,
    pub count: u64,
}

impl FloorSpec {
    pub fn cap(&self) -> u128 {
        self.unit as u128 * self.count as u128
    }
}

/// The interface of `VaultAdmits` as a receiver holds it: every statement's public prefix under one environment root, and
/// the ids of the constructors a claim is built from.
pub struct FloorInterface {
    face: ZkLeanFace,
    env: HolographicEnv,
    names: VkNames,
    claim_mk: u64,
    spec_mk: u64,
    /// What L1 is told of the interface, without a key.
    checker: Checker,
}

fn binary(f: u64, a: CodeTerm, b: CodeTerm) -> CodeTerm {
    CodeTerm::App(Box::new(CodeTerm::App(Box::new(CodeTerm::Const(f, Vec::new())), Box::new(a))), Box::new(b))
}

impl FloorInterface {
    /// The interface of the `ZLFACE` text `face` and the `ZLNAMES` text `names`, whose goals must be `VaultAdmits` of a claim.
    pub fn new(face: &str, names: &str) -> Result<Self, VkAdmitError> {
        let parsed = ZkLeanFace::parse(face).map_err(VkAdmitError::Statement)?;
        if id_of(names, VAULT_ADMITS) != Some(parsed.head) {
            return Err(VkAdmitError::Interface("the head of the interface is not VaultAdmits"));
        }
        let env = parsed
            .genesis_env("vaultfloor", &BTreeSet::new())
            .map_err(|_| VkAdmitError::Interface("the interface is not the environment whose root Lean computed"))?;
        let claim_mk = id_of(names, CLAIM_MK).ok_or(VkAdmitError::Interface("no Claim.mk"))?;
        let spec_mk = id_of(names, SPEC_MK).ok_or(VkAdmitError::Interface("no FloorSpec.mk"))?;
        let names = VkNames::parse_circuits(names).map_err(VkAdmitError::Claim)?;
        let mut ids = [0; id::COUNT];
        ids[..3].copy_from_slice(&[parsed.head, claim_mk, spec_mk]);
        ids[id::NUM..].copy_from_slice(&names.bit_ids().ok_or(VkAdmitError::Interface("no numbers by their bits"))?);
        ids[3..id::NUM].copy_from_slice(&names.circuit_ids().ok_or(VkAdmitError::Interface("no constructors of circuits"))?);
        let checker = Checker { key: [0; 4], env: digest48_to_words(&env.env_root), ids };
        Ok(FloorInterface { face: parsed, env, names, claim_mk, spec_mk, checker })
    }

    /// The environment a prover builds its witness in.
    pub fn env(&self) -> &HolographicEnv {
        &self.env
    }

    /// The digest of what the numbers of a floor mean: the environment's root and the ids the statement is written with.
    pub fn digest(&self) -> Digest {
        self.checker.interface()
    }

    /// The digest an account's floor goes by. It names the interface, so that no other reading of the numbers has it.
    pub fn floor_digest(&self, f: &FloorSpec) -> Digest {
        floor_digest(&self.digest(), f.unit, f.count)
    }

    /// The checker of an instance whose L1 checks certificates under the key with the digest `key`.
    pub fn checker(&self, key: &[u8; 32]) -> Checker {
        Checker { key: std::array::from_fn(|i| u64::from_le_bytes(key[8 * i..8 * i + 8].try_into().expect("8 bytes"))), ..self.checker }
    }

    /// The term `Claim.mk floor vk`.
    fn encode(&self, f: &FloorSpec, vk: &CircuitDesc) -> CodeTerm {
        let floor = binary(self.spec_mk, self.names.encode_nat(f.unit), self.names.encode_nat(f.count));
        binary(self.claim_mk, floor, self.names.encode_circuit(vk))
    }

    fn decode(&self, t: &CodeTerm) -> Result<(FloorSpec, CircuitDesc), VkError> {
        let two = |t: &CodeTerm, f: u64, what| match t.spine() {
            (CodeTerm::Const(id, us), args) if *id == f && us.is_empty() && args.len() == 2 => Ok((args[0].clone(), args[1].clone())),
            _ => Err(VkError::Term(what)),
        };
        let (floor, vk) = two(t, self.claim_mk, "a claim")?;
        let (unit, count) = two(&floor, self.spec_mk, "a floor")?;
        Ok((FloorSpec { unit: self.names.nat(&unit)?, count: self.names.nat(&count)? }, self.names.circuit(&vk)?))
    }

    /// The floor and the circuit a statement's public words are about.
    pub fn claim_of_statement(&self, pub_io: &[u64]) -> Result<(FloorSpec, CircuitDesc), VkAdmitError> {
        let t = self.face.statement_code_pub(pub_io).map_err(VkAdmitError::Statement)?;
        self.decode(&t).map_err(VkAdmitError::Claim)
    }

    /// The digest of the statement `VaultAdmits (Claim.mk floor vk)`.
    pub fn goal(&self, f: &FloorSpec, vk: &CircuitDesc) -> Result<BinDigest, VkAdmitError> {
        self.goal_hash(&self.encode(f, vk))
    }

    fn goal_hash(&self, claim: &CodeTerm) -> Result<BinDigest, VkAdmitError> {
        Ok(goal_hash(self.face.head, claim, &BTreeSet::new()))
    }
}

/// A circuit admitted for a floor.
pub struct AdmittedCircuit {
    pub spec: FloorSpec,
    pub floor: Digest,
    pub circuit: Digest,
    pub desc: CircuitDesc,
    key: CompiledVk,
}

/// Circuits admitted for floors by proof, all at one security profile.
pub struct FloorRegistry {
    iface: FloorInterface,
    profile: BinZkProfile,
    admitted: Vec<AdmittedCircuit>,
}

impl FloorRegistry {
    /// A registry that checks every proof at [`FLOOR_PROFILE`]. An admission proof must be padded to its bucket, so that it does
    /// not show how often each kernel rule ran.
    pub fn new(iface: FloorInterface) -> Self {
        FloorRegistry { iface, profile: FLOOR_PROFILE, admitted: Vec::new() }
    }

    pub fn interface(&self) -> &FloorInterface {
        &self.iface
    }

    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    /// Admit the circuit of the statement with public words `pub_io` for its floor, on the proof `cert`.
    pub fn admit_statement(&mut self, pub_io: &[u64], cert: &[u8]) -> Result<&AdmittedCircuit, VkAdmitError> {
        let (spec, vk) = self.iface.claim_of_statement(pub_io)?;
        self.admit(&spec, &vk, cert)
    }

    /// Admit `vk` for the floor `spec`, on the proof `cert`.
    pub fn admit(&mut self, spec: &FloorSpec, vk: &CircuitDesc, cert: &[u8]) -> Result<&AdmittedCircuit, VkAdmitError> {
        let goal = self.iface.goal(spec, vk)?;
        if !check_certificate(&self.iface.env.env_root, &goal, cert, true, self.profile)? {
            return Err(VkAdmitError::Checked(crate::checked::WAITS.into()));
        }
        let (floor, circuit) = (self.iface.floor_digest(spec), vk.digest());
        if let Some(i) = self.admitted.iter().position(|a| a.floor == floor && a.circuit == circuit) {
            return Ok(&self.admitted[i]);
        }
        let key = compile_circuit(&floor, vk).map_err(VkAdmitError::Claim)?;
        self.admitted.push(AdmittedCircuit { spec: *spec, floor, circuit, desc: vk.clone(), key });
        Ok(self.admitted.last().expect("just pushed"))
    }

    /// The circuit with digest `circuit`, admitted for the floor with digest `floor`.
    pub fn key(&self, floor: &Digest, circuit: &Digest) -> Option<&AdmittedCircuit> {
        self.admitted.iter().find(|a| a.floor == *floor && a.circuit == *circuit)
    }

    /// Whether `p` shows an update of its circuit for the one use `usage`.
    pub fn verify(&self, p: &VaultProof, usage: &Digest) -> Result<(), String> {
        let a = self.key(&p.floor, &p.circuit).ok_or("a circuit not admitted for the floor")?;
        a.key.verify_for(usage, p.before, p.after, self.profile, &p.proof).map_err(|e| format!("{e:?}"))
    }
}

/// A leg of a treasury.
#[derive(Clone, Debug)]
pub struct VaultProof {
    pub floor: Digest,
    pub circuit: Digest,
    pub owner: Address,
    /// The counts of released lamports.
    pub before: u64,
    pub after: u64,
    pub proof: SlabCircuitProof,
    pub signature: [u8; 64],
}

impl VaultProof {
    pub fn desc(&self) -> VkDesc {
        VkDesc::Vault { floor: self.floor, circuit: self.circuit, owner: self.owner }
    }

    /// The owner's proof that `vk`, admitted for `floor`, takes `before` to `after` by the assignment `w`, for the statement
    /// whose digest is `usage`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove(
        floor: &Digest, vk: &CircuitDesc, owner: &SigningKey, before: u64, after: u64, w: &Witness, usage: &Digest, seed: [u8; 32],
    ) -> Result<Proof, VkError> {
        let proof = compile_circuit(floor, vk)?.prove_for(usage, before, after, w, FLOOR_PROFILE, &mut XofRng::from_seed(seed))?;
        let (circuit, signature) = (vk.digest(), owner.sign(usage).to_bytes());
        let owner = owner.verifying_key().to_bytes();
        Ok(Proof::Vault(Box::new(VaultProof { floor: *floor, circuit, owner, before, after, proof, signature })))
    }
}
