// SPDX-License-Identifier: AGPL-3.0-or-later
//! A registry of verifier keys admitted by proof.
//!
//! Lean `PanZk.ZkLean.VkRefinement` fixes two semantics, canonical loop programs (`ExecCanon`) and
//! uniform constraint circuits (`CircuitSat`), and one statement about a pair of them:
//!
//! ```text
//! VkAdmits (Claim.mk prog vk) := VkSound prog vk ∧ VkComplete prog vk
//! ```
//!
//! A [`VkInterface`] is that interface as a receiver holds it: the `ZLFACE` public prefix every
//! statement over it starts with, compiled to one 48-byte environment root, and the ZkLean ids of
//! its constructors. It holds no program, no circuit, no compiler and no proof.
//!
//! [`AdmittedVkRegistry::admit_statement`] takes the public words of a statement and a hiding
//! `.zolean` proof (`ZKU1`, smooth-bucket padded, on `zklean_semvm.sembook`). It reads the claim
//! `Claim.mk prog vk` off the public words, computes the goal digest of `VkAdmits claim` itself,
//! checks the proof against the interface's root and that digest alone, decodes the program and
//! the circuit, compiles the circuit ([`compile_vk`]) and records the pair with the circuit's cost.
//! Whoever found the circuit, and how, plays no part: the Lean proof that it refines the program
//! stays with the prover.
//!
//! After that an execution `(input, output)` of `prog` is accepted on a proof under any circuit
//! admitted for `prog` ([`AdmittedVkRegistry::verify_execution`]). A circuit admitted for another
//! program, or admitted nowhere, is refused before any proof is looked at. Several circuits may be
//! admitted for one program ([`AdmittedVkRegistry::keys_for`]).

use std::collections::{BTreeSet, HashMap};

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::SlabCircuitProof;

use crate::bushel_host::{Digest50, digest50};
use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
use crate::zolean_statement::goal_hash;
use crate::vk_refine::{CanonProg, CircuitDesc, CompiledVk, VkCost, VkError, VkNames, compile_vk};
use crate::zklean::ZkLeanError;
use crate::zolean::{
    HolographicEnv, ZOLEAN_DAG_WIRE_MAGIC, ZoleanCert, ZoleanCertDag, ZoleanDomain,
    ZoleanEntryMode, ZoleanError, ZoleanProof,
};

/// The statement former at the head of every goal over the interface.
pub const VK_ADMITS: &str = "PanZk.ZkLean.VkRefinement.VkAdmits";
const CLAIM_MK: &str = "PanZk.ZkLean.VkRefinement.Claim.mk";

#[derive(Debug)]
pub enum VkAdmitError {
    /// The `ZLFACE` / `ZLNAMES` texts are not the interface of `VkAdmits`.
    Interface(&'static str),
    /// The public words are not a statement `VkAdmits claim` over the interface.
    Statement(ZkLeanError),
    /// The claim is not `Claim.mk prog vk` of constructor terms, or its circuit does not compile.
    Claim(VkError),
    /// The certificate is not a hiding, padded proof of a plain ZkLean theorem.
    Certificate(&'static str),
    /// The proof does not verify against the interface's root and the claim's goal.
    Proof(ZoleanError),
    /// No circuit with this digest is admitted for this program.
    NotAdmitted,
    /// The execution proof does not verify under the admitted circuit.
    Execution(VkError),
    /// What a check said that was made before, or that it waits for one ([`crate::checked`]).
    Checked(String),
}

impl VkAdmitError {
    /// The certificate was checked and does not prove the claim: neither is it malformed, nor does it wait for its check.
    pub fn is_no_proof(&self) -> bool {
        match self {
            VkAdmitError::Proof(_) => true,
            // The text is the error that the check ended with (`check_certificate`).
            VkAdmitError::Checked(why) => why.starts_with("Proof("),
            _ => false,
        }
    }

    /// It is not a hiding, padded proof of a plain theorem, whatever it proves.
    pub fn is_no_certificate(&self) -> bool {
        match self {
            VkAdmitError::Certificate(_) => true,
            VkAdmitError::Checked(why) => why.starts_with("Certificate("),
            _ => false,
        }
    }
}

/// Check that `cert` is a hiding proof of the closed ZkLean theorem with the goal digest `goal_hash` in the environment
/// under `env_root`, padded to its bucket when `padded`. `false`: that is still to be checked, and nothing is admitted by it yet.
pub(crate) fn check_certificate(
    env_root: &BinDigest, goal_hash: &BinDigest, cert: &[u8], padded: bool, profile: BinZkProfile,
) -> Result<bool, VkAdmitError> {
    let of = crate::checked::key("certificate", &[env_root, goal_hash, &[u8::from(padded), profile.id()], cert]);
    let check = move |root: &BinDigest, goal: &BinDigest, cert: &[u8]| check_certificate_here(root, goal, cert, padded, profile).map_err(|e| format!("{e:?}"));
    crate::checked::once_to_keep(of, || check(env_root, goal_hash, cert), || {
        let (root, goal, cert) = (*env_root, *goal_hash, cert.to_vec());
        Box::new(move || check(&root, &goal, &cert))
    })
    .map_err(VkAdmitError::Checked)
}

fn verify_shard_cached(bytes: &[u8], cert: &ZoleanCert, profile: BinZkProfile, target: BinTarget) -> Result<(), ZoleanError> {
    let of = crate::checked::key("certificate_shard", &[&[profile.id(), target.transcript_tag()], bytes]);
    let mut err: Option<ZoleanError> = None;
    let res = crate::checked::here(|| {
        crate::checked::once(
            of,
            || match cert.verify_with_open_imports(profile, target) {
                Ok(()) => Ok(()),
                Err(e) => {
                    let msg = format!("{e:?}");
                    err = Some(e);
                    Err(msg)
                }
            },
            || unreachable!("checked::here never defers"),
        )
    });
    match res {
        Ok(()) => Ok(()),
        Err(msg) => Err(err.unwrap_or(ZoleanError::InvalidWitness(msg))),
    }
}

fn check_theorem_form(cert: &ZoleanCert, padded: bool) -> Result<(), VkAdmitError> {
    if cert.domain != ZoleanDomain::ZkLean || !matches!(cert.entry_mode, ZoleanEntryMode::Theorem) {
        return Err(VkAdmitError::Certificate("not a ZkLean theorem"));
    }
    if !matches!(cert.proof, ZoleanProof::Zk(_)) {
        return Err(VkAdmitError::Certificate("not a hiding proof"));
    }
    if padded && cert.smooth_bucket.is_none() {
        return Err(VkAdmitError::Certificate("not a padded proof"));
    }
    Ok(())
}

fn check_certificate_here(env_root: &BinDigest, goal_hash: &BinDigest, cert: &[u8], padded: bool, profile: BinZkProfile) -> Result<(), VkAdmitError> {
    let malformed = || VkAdmitError::Certificate("malformed");
    let mut dag = crate::dag_pcd::TheoremDag::hiding(*env_root, profile);
    if padded {
        dag = dag.require_padded();
    }
    if cert.starts_with(ZOLEAN_DAG_WIRE_MAGIC) {
        let parts = ZoleanCertDag::shard_bytes(cert).ok_or_else(malformed)?;
        // Preserve the receiver's error order: decoding, then certificate form,
        // then proof. After a proof fails only the cheaper checks need continue.
        let mut form = Ok(());
        let mut proof = Ok(());
        let last = parts.len() - 1;
        for (i, bytes) in parts.into_iter().enumerate() {
            let shard = ZoleanCert::from_bytes(bytes).ok_or_else(malformed)?;
            form = form.and_then(|()| check_theorem_form(&shard, padded));
            if form.is_ok() && proof.is_ok() {
                proof = dag.verify_shard_with(&shard, (i == last).then_some(goal_hash), |c, prof, target| {
                    verify_shard_cached(bytes, c, prof, target)
                });
            }
        }
        form?;
        return proof.map_err(VkAdmitError::Proof);
    }
    let cert = ZoleanCert::from_bytes(cert).ok_or_else(malformed)?;
    check_theorem_form(&cert, padded)?;
    // A single certificate can have exports too. Apply the same schema,
    // uniqueness and predecessor rules as for a one-shard DAG. No earlier
    // shard exists here, so every import is unresolved.
    dag.verify(goal_hash, &cert).map_err(VkAdmitError::Proof)
}

/// The ZkLean id of `name` in a `ZLNAMES` text.
pub(crate) fn id_of(names: &str, name: &str) -> Option<u64> {
    names.lines().find_map(|l| l.rsplit_once(' ').filter(|(n, _)| *n == name)?.1.parse().ok())
}

/// The interface a receiver holds: the public prefix of every `VkAdmits` statement, its 48-byte
/// environment root, and the ids of the constructors a claim is built from.
pub struct VkInterface {
    face: ZkLeanFace,
    env: HolographicEnv,
    names: VkNames,
    claim_mk: u64,
    digest: Digest50,
}

impl VkInterface {
    /// The interface of the `ZLFACE` text `face` and the `ZLNAMES` text `names`. The head of the
    /// interface's goals must be the constant `names` calls `VkAdmits`.
    pub fn new(face: &str, names: &str) -> Result<Self, VkAdmitError> {
        let parsed = ZkLeanFace::parse(face).map_err(VkAdmitError::Statement)?;
        if id_of(names, VK_ADMITS) != Some(parsed.head) {
            return Err(VkAdmitError::Interface("the head of the interface is not VkAdmits"));
        }
        let claim_mk = id_of(names, CLAIM_MK).ok_or(VkAdmitError::Interface("no Claim.mk"))?;
        let env = parsed
            .genesis_env("vkrefine", &BTreeSet::new())
            .map_err(|_| VkAdmitError::Interface("the interface is not the environment whose root Lean computed"))?;
        Ok(VkInterface {
            face: parsed,
            env,
            names: VkNames::parse(names).map_err(VkAdmitError::Claim)?,
            claim_mk,
            digest: digest50(b"panzk.vk-registry.interface", &[&sha256(face.as_bytes()), &sha256(names.as_bytes())]),
        })
    }

    /// The 48-byte root every admission proof is checked against.
    pub fn env_root(&self) -> &BinDigest {
        &self.env.env_root
    }

    /// The environment a prover builds its witness in.
    pub fn env(&self) -> &HolographicEnv {
        &self.env
    }

    /// A digest of the two texts the interface was built from.
    pub fn digest(&self) -> Digest50 {
        self.digest
    }

    pub fn names(&self) -> &VkNames {
        &self.names
    }

    /// The claim a statement's public words are about: they must extend the interface and their
    /// goal must be `VkAdmits claim`.
    pub fn claim_of_statement(&self, pub_io: &[u64]) -> Result<CodeTerm, VkAdmitError> {
        self.face.statement_code_pub(pub_io).map_err(VkAdmitError::Statement)
    }

    /// `Claim.mk prog vk`.
    pub fn claim(&self, prog: &CodeTerm, vk: &CodeTerm) -> CodeTerm {
        let mk = CodeTerm::Const(self.claim_mk, Vec::new());
        CodeTerm::App(Box::new(CodeTerm::App(Box::new(mk), Box::new(prog.clone()))), Box::new(vk.clone()))
    }

    /// The goal digest of `VkAdmits claim`, as every `.zolean` proof of it carries.
    pub fn goal_hash(&self, claim: &CodeTerm) -> Result<BinDigest, VkAdmitError> {
        Ok(goal_hash(self.face.head, claim, &BTreeSet::new()))
    }
}

/// A circuit admitted for a program.
pub struct AdmittedVk {
    pub prog: CanonProg,
    pub vk: CircuitDesc,
    pub prog_digest: Digest50,
    pub vk_digest: Digest50,
    pub cost: VkCost,
    /// The goal digest of the statement its admission proof was checked against.
    pub goal_hash: BinDigest,
    key: CompiledVk,
}

impl AdmittedVk {
    /// The compiled circuit: what a prover of executions needs, and what the registry verifies with.
    pub fn key(&self) -> &CompiledVk {
        &self.key
    }
}

/// Verifier keys admitted by proof over one [`VkInterface`], at one security profile.
pub struct AdmittedVkRegistry {
    iface: VkInterface,
    profile: BinZkProfile,
    /// Whether an admission proof must be smooth-bucket padded.
    padded: bool,
    admitted: Vec<AdmittedVk>,
    by_pair: HashMap<(Digest50, Digest50), usize>,
    by_program: HashMap<Digest50, Vec<usize>>,
}

impl AdmittedVkRegistry {
    /// A registry that checks every proof at [`FLOOR_PROFILE`].
    pub fn new(iface: VkInterface) -> Self {
        Self {
            iface,
            profile: FLOOR_PROFILE,
            padded: true,
            admitted: Vec::new(),
            by_pair: HashMap::new(),
            by_program: HashMap::new(),
        }
    }

    /// An explicitly reduced-profile registry for tests that need small, fast proofs.
    ///
    /// # Panics
    ///
    /// Panics unless `profile` is `Everyday80`; production construction uses [`Self::new`].
    #[doc(hidden)]
    pub fn with_profile_for_testing(iface: VkInterface, profile: BinZkProfile) -> Self {
        assert_eq!(profile, BinZkProfile::Everyday80, "the testing registry is deliberately reduced-profile");
        Self { profile, ..Self::new(iface) }
    }

    /// Take hiding proofs without smooth-bucket padding too. Such a proof shows how often each
    /// kernel rule ran, which says something about the private refinement proof; padding a proof of
    /// 40,000 facts to its bucket makes it four times as many words. For runs on small machines.
    #[doc(hidden)]
    pub fn without_padding_for_testing(mut self) -> Self {
        self.padded = false;
        self
    }

    pub fn interface(&self) -> &VkInterface {
        &self.iface
    }

    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    /// Admit the circuit of the statement with public words `pub_io` on the proof `cert`.
    pub fn admit_statement(&mut self, pub_io: &[u64], cert: &[u8]) -> Result<&AdmittedVk, VkAdmitError> {
        let claim = self.iface.claim_of_statement(pub_io)?;
        self.admit_claim(claim, cert)
    }

    /// Admit the circuit term `vk` for the program term `prog` on the proof `cert`.
    pub fn admit_vk(&mut self, prog: &CodeTerm, vk: &CodeTerm, cert: &[u8]) -> Result<&AdmittedVk, VkAdmitError> {
        self.admit_claim(self.iface.claim(prog, vk), cert)
    }

    fn admit_claim(&mut self, claim: CodeTerm, cert: &[u8]) -> Result<&AdmittedVk, VkAdmitError> {
        let (prog, vk) = self.iface.names.decode_claim(&claim).map_err(VkAdmitError::Claim)?;
        let goal_hash = self.iface.goal_hash(&claim)?;
        if !check_certificate(self.iface.env_root(), &goal_hash, cert, self.padded, self.profile)? {
            return Err(VkAdmitError::Checked(crate::checked::WAITS.into()));
        }
        let (prog_digest, vk_digest) = (prog.digest(), vk.digest());
        if let Some(&i) = self.by_pair.get(&(prog_digest, vk_digest)) {
            return Ok(&self.admitted[i]);
        }
        let key = compile_vk(&prog, &vk).map_err(VkAdmitError::Claim)?;
        let i = self.admitted.len();
        self.by_pair.insert((prog_digest, vk_digest), i);
        self.by_program.entry(prog_digest).or_default().push(i);
        self.admitted.push(AdmittedVk { cost: vk.cost(), prog, vk, prog_digest, vk_digest, goal_hash, key });
        Ok(self.admitted.last().expect("just pushed"))
    }

    /// Every circuit admitted for the program with digest `prog`.
    pub fn keys_for<'a>(&'a self, prog: &Digest50) -> impl Iterator<Item = &'a AdmittedVk> + use<'a> {
        self.by_program.get(prog).into_iter().flatten().map(|&i| &self.admitted[i])
    }

    /// The admitted circuit with digest `vk` for the program with digest `prog`.
    pub fn key(&self, prog: &Digest50, vk: &Digest50) -> Option<&AdmittedVk> {
        self.by_pair.get(&(*prog, *vk)).map(|&i| &self.admitted[i])
    }

    /// The circuit admitted for `prog` with the fewest constraints. That is not the cheapest to
    /// prove at small sizes: at 1,024 steps the unrolled debit loop (2,049 constraints) proves as
    /// fast as the one-row circuit (6 constraints, one of them a multiplication).
    pub fn fewest_constraints(&self, prog: &Digest50) -> Option<&AdmittedVk> {
        self.keys_for(prog).min_by_key(|a| a.cost.constraints())
    }

    /// Accept the execution `(input, output)` of the program `prog` on a proof under its admitted
    /// circuit `vk`.
    pub fn verify_execution(
        &self,
        prog: &Digest50,
        vk: &Digest50,
        input: u64,
        output: u64,
        proof: &SlabCircuitProof,
    ) -> Result<(), VkAdmitError> {
        let a = self.key(prog, vk).ok_or(VkAdmitError::NotAdmitted)?;
        a.key.verify(input, output, self.profile, proof).map_err(VkAdmitError::Execution)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zolean::{
        BusPortDir, DOM_EXPR_NODE, DOM_LVL_NODE, EMPTY_CTX_SENTINEL, ZOLEAN_PROP_BUS_SCHEMA,
        ZoleanBusPort, ZoleanBusWitness, ZoleanDeclKind, ZoleanEnvEntry, ZoleanExprKind,
        ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind, ZoleanWitness,
    };

    #[test]
    fn standalone_and_single_shard_certificates_share_export_and_import_rules() {
        let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::ListNil];
        let base_exprs = vec![
            ZoleanExprKind::Sort(0),
            ZoleanExprKind::Const { const_id: 10, ulst: 1, is_ctor_nf: false, ctor_env_idx: None },
        ];
        let list_nil = crate::ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]);
        let prop_hash = crate::ts12([DOM_EXPR_NODE, 3, 10, 0, list_nil[0], list_nil[1], list_nil[2], list_nil[3]]);
        let env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
            const_id: 21,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: prop_hash,
        }]);
        let mut exprs = base_exprs;
        let pf_idx = exprs.len() as u32;
        exprs.push(ZoleanExprKind::Const { const_id: 21, ulst: 1, is_ctor_nf: false, ctor_env_idx: None });
        let wit = ZoleanWitness {
            levels,
            exprs,
            facts: vec![
                ZoleanFactStep {
                    rank: 1,
                    cls: 8,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: pf_idx,
                    b_expr: 1,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CiteEnv {
                        sub: 0,
                        decl_kind: ZoleanDeclKind::Axiom,
                        env_idx: 0,
                        raw_hash: prop_hash,
                        poly_prem: None,
                    },
                },
                ZoleanFactStep {
                    rank: 2,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: pf_idx,
                    b_expr: 1,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
                },
            ],
            goal_fact_idx: 1,
            goal_expr_idx: 1,
            bus_ports: vec![ZoleanBusWitness {
                direction: BusPortDir::Export,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: prop_hash,
                salt: [0xC0DE_0001, 0xC0DE_0002, 0xC0DE_0003, 0xC0DE_0004],
            }],
            nat_env_idx: None,
            reflect: None,
        };
        let profile = BinZkProfile::Everyday80;
        let cert = ZoleanCert::prove_zklean_zk(&env, &wit, profile, [0x71; 32]).unwrap();
        let goal = cert.goal_expr_hash;

        // Positive case: a valid unique proposition export is accepted in both wire formats.
        check_certificate_here(&env.env_root, &goal, &cert.to_bytes(), false, profile).unwrap();
        check_certificate_here(&env.env_root, &goal, &ZoleanCertDag { shards: vec![cert.clone()] }.to_bytes(), false, profile).unwrap();

        // Negative cases: schema, duplicate export, and self-predecessor import must be rejected before proof verification.
        let export = cert.bus_port_commits[0].clone();
        let self_import = ZoleanBusPort { direction: BusPortDir::ImportHyp, ..export.clone() };
        for (ports, reason) in [
            (vec![ZoleanBusPort { schema: ZOLEAN_PROP_BUS_SCHEMA ^ 1, ..export.clone() }], "expected a proposition port"),
            (vec![export.clone(), export.clone()], "duplicate theorem export"),
            (vec![self_import.clone()], "unresolved theorem import"),
            (vec![export, self_import], "unresolved theorem import"),
        ] {
            let mut changed = cert.clone();
            changed.bus_port_commits = ports;
            for wire in [changed.to_bytes(), ZoleanCertDag { shards: vec![changed] }.to_bytes()] {
                let err = check_certificate_here(&env.env_root, &goal, &wire, false, profile).unwrap_err();
                assert!(err.is_no_proof() && format!("{err:?}").contains(reason), "{err:?}");
            }
        }
    }
}
