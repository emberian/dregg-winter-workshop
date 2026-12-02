// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Each assigned node runs a private custody engine, signs agreed response commitments,
//! and posts individual liveness evidence or relays a complete erasure receipt.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dreggference_sdk::{
    build_erasure_receipt_upload_ixs, build_proof_upload_ixs,
    build_submit_erasure_receipt_precompile_ixs, compute_budget_ixs, ix_challenge_erasure,
    ix_close_proof_buffer, ix_dispute_winning_tile, ix_post_response, ix_slash_erasure_timeout,
    ix_submit_erasure_receipt,
};
use dreggference_wire::erasure::{settled_commits_root, ErasureReceipt};
use dreggference_wire::keccak::TurboShake256;
use dreggference_wire::pouw::{
    check_block_inadmissible_fast, decode_ptq1_block_mod_p, merkle_verify, ptq1_block_leaf_hash,
    Prime, TileDisputeBundle, TileOpeningKind, PRIMES18, TILE,
};
use dreggference_wire::protocol::{
    disc, JobMode, JobStatus, PostResponseArgs, PromptJob, ProofKind,
};
use ed25519_dalek::{Signature, Signer as EdSigner, VerifyingKey};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::admissibility::ModelAdmissibilityGate;
use crate::chain::{ChainClient, TxReceipt};
use crate::crypto::keypair_to_signing_key;
use crate::custody_mesh::{realm_state, serve_with_head, LocalHead, OperatorRealm, Placement};
use crate::NodeError;
use std::net::{IpAddr, Ipv4Addr, TcpListener};

/// Public messages from one member. No decryption material is serializable here.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PublicShare {
    Endpoint(std::net::SocketAddr),
    /// Authenticated owner relay of a real three-engine retirement certificate.
    ErasureCertificate(Vec<u8>),
    SettlementCertificate(Vec<u8>),
    WorkerAssignment([u8; 32]),
    StateHead([u8; 32]),
    ResponseVote {
        digest: [u8; 32],
        signature: Vec<u8>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CustodyNotice {
    pub program: [u8; 32],
    pub job_id: u64,
    pub committee_idx: u8,
    pub custodian_pk: [u8; 32],
    pub value: PublicShare,
    pub signature: Vec<u8>,
}
impl CustodyNotice {
    pub(crate) fn kind(&self) -> u8 {
        match self.value {
            PublicShare::Endpoint(_) => 0,
            PublicShare::ErasureCertificate(_) => 3,
            PublicShare::SettlementCertificate(_) => 5,
            PublicShare::WorkerAssignment(_) => 4,
            PublicShare::StateHead(_) => 1,
            PublicShare::ResponseVote { .. } => 2,
        }
    }
    pub(crate) fn tracks_rolling_heads(&self) -> bool {
        matches!(
            self.value,
            PublicShare::SettlementCertificate(_) | PublicShare::ResponseVote { .. }
        )
    }

    fn digest(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(0x43);
        h.absorb(b"dreggference/custody-notice/v1")
            .absorb(&self.program)
            .absorb_u64(self.job_id)
            .absorb(&[self.committee_idx, self.kind()])
            .absorb(&self.custodian_pk);
        match &self.value {
            PublicShare::WorkerAssignment(key) => {
                h.absorb(key);
            }
            PublicShare::ErasureCertificate(bytes) | PublicShare::SettlementCertificate(bytes) => {
                h.absorb(bytes);
            }
            PublicShare::Endpoint(a) => {
                h.absorb(a.to_string().as_bytes());
            }
            PublicShare::StateHead(head) => {
                h.absorb(head);
            }
            PublicShare::ResponseVote { digest, signature } => {
                h.absorb(digest).absorb(signature);
            }
        }
        h.digest32()
    }
    pub fn sign(
        key: &Keypair,
        program: [u8; 32],
        job_id: u64,
        committee_idx: u8,
        value: PublicShare,
    ) -> Self {
        let mut notice = Self {
            program,
            job_id,
            committee_idx,
            custodian_pk: key.pubkey().to_bytes(),
            value,
            signature: Vec::new(),
        };
        notice.signature = key.sign_message(&notice.digest()).as_ref().to_vec();
        notice
    }
    pub fn verify(&self) -> Result<(), NodeError> {
        if (self.committee_idx == 3)
            != matches!(
                self.value,
                PublicShare::ErasureCertificate(_) | PublicShare::WorkerAssignment(_)
            )
            || self.committee_idx > 3
        {
            return Err(NodeError::InvalidSignature("invalid member index".into()));
        }
        verify_signature(&self.custodian_pk, &self.digest(), &self.signature)?;
        if let PublicShare::ResponseVote { digest, signature } = &self.value {
            verify_signature(&self.custodian_pk, digest, signature)?;
        }
        Ok(())
    }
    pub fn belongs_to(&self, program: &Address, job: &PromptJob) -> bool {
        self.program == program.to_bytes()
            && self.job_id == job.job_id
            && if self.committee_idx == 3 {
                self.custodian_pk == job.user
            } else {
                job.committee.get(usize::from(self.committee_idx)) == Some(&self.custodian_pk)
            }
            && self.verify().is_ok()
    }
}
fn verify_signature(pk: &[u8; 32], message: &[u8], sig: &[u8]) -> Result<(), NodeError> {
    let key =
        VerifyingKey::from_bytes(pk).map_err(|e| NodeError::InvalidSignature(e.to_string()))?;
    let signature =
        Signature::from_slice(sig).map_err(|e| NodeError::InvalidSignature(e.to_string()))?;
    key.verify_strict(message, &signature)
        .map_err(|e| NodeError::InvalidSignature(e.to_string()))
}

/// Public job context obtained locally from the configured chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeerJob {
    pub user: [u8; 32],
    pub program: [u8; 32],
    pub job_id: u64,
    pub model_id: u64,
    pub input_hash: [u8; 32],
    pub committee: [[u8; 32]; 3],
}
impl PeerJob {
    pub fn from_job(program: &Address, job: &PromptJob) -> Self {
        let mut h = TurboShake256::new(0x47);
        h.absorb(b"dreggference/work-input/v1")
            .absorb(&job.user)
            .absorb(&[job.mode, job.prompt_is_cid])
            .absorb(&job.prompt_data[..usize::from(job.prompt_len)]);
        Self {
            program: program.to_bytes(),
            job_id: job.job_id,
            model_id: job.model_id,
            input_hash: h.digest32(),
            user: job.user,
            committee: job.committee,
        }
    }
}
/// Ed25519-signed worker inference output handed off to the assigned custodian committee
/// so a permissionless GPU worker (holding zero `$DREGG` bond) can have its encrypted completion
/// posted on-chain by the bonded committee and receive the 70% GPU payout upon settlement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkerResultPacket {
    pub program: [u8; 32],
    pub input_hash: [u8; 32],
    pub job_id: u64,
    pub model_id: u64,
    pub gpu_worker: [u8; 32],
    pub settled_root: [u8; 32],
    pub response_payload: Vec<u8>,
    pub worker_signature: Vec<u8>,
}

fn worker_result_digest(
    program: &[u8; 32],
    input_hash: &[u8; 32],
    job_id: u64,
    model_id: u64,
    gpu_worker: &[u8; 32],
    settled_root: &[u8; 32],
    response_payload: &[u8],
) -> [u8; 32] {
    let mut h = TurboShake256::new(0x47);
    h.absorb(b"dreggference/worker-result/v2")
        .absorb(program)
        .absorb(input_hash)
        .absorb_u64(job_id)
        .absorb_u64(model_id)
        .absorb(gpu_worker)
        .absorb(settled_root)
        .absorb_u64(response_payload.len() as u64)
        .absorb(response_payload);
    h.digest32()
}

impl WorkerResultPacket {
    pub fn sign(
        worker_kp: &Keypair,
        job: &PeerJob,
        settled_root: [u8; 32],
        response_payload: Vec<u8>,
    ) -> Self {
        let (job_id, model_id) = (job.job_id, job.model_id);
        let gpu_worker: [u8; 32] = worker_kp.to_bytes()[32..64].try_into().unwrap();
        let digest = worker_result_digest(
            &job.program,
            &job.input_hash,
            job_id,
            model_id,
            &gpu_worker,
            &settled_root,
            &response_payload,
        );
        let sig = keypair_to_signing_key(worker_kp).sign(&digest);
        Self {
            program: job.program,
            input_hash: job.input_hash,
            job_id,
            model_id,
            gpu_worker,
            settled_root,
            response_payload,
            worker_signature: sig.to_bytes().to_vec(),
        }
    }

    pub fn matches(&self, job: &PeerJob) -> bool {
        self.job_id == job.job_id
            && self.model_id == job.model_id
            && self.program == job.program
            && self.input_hash == job.input_hash
    }
    pub fn verify(&self) -> Result<(), NodeError> {
        let vk = VerifyingKey::from_bytes(&self.gpu_worker)
            .map_err(|_| NodeError::InvalidSignature("invalid worker pubkey".into()))?;
        let sig_bytes: [u8; 64] = self
            .worker_signature
            .as_slice()
            .try_into()
            .map_err(|_| NodeError::InvalidSignature("worker signature length != 64".into()))?;
        let sig = Signature::from_bytes(&sig_bytes);
        let digest = worker_result_digest(
            &self.program,
            &self.input_hash,
            self.job_id,
            self.model_id,
            &self.gpu_worker,
            &self.settled_root,
            &self.response_payload,
        );
        vk.verify_strict(&digest, &sig)
            .map_err(|_| NodeError::InvalidSignature("worker result signature mismatch".into()))
    }
}

/// One custodian's strict Ed25519 attestation over `ErasureReceipt::attestation_digest()`
/// exchanged over the untrusted peer bus so the 3-custodian committee can assemble a
/// `1,072 B` custodian-attested [`ErasureReceipt`] without sharing private keys.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ErasureAttestationShare {
    pub program: [u8; 32],
    pub job_id: u64,
    pub realm: u64,
    pub target_episode: u64,
    pub committee_idx: u8,
    pub custodian_pk: [u8; 32],
    pub attestation_digest: [u8; 32],
    pub signature: Vec<u8>,
    pub route_signature: Vec<u8>,
}

/// Off-chain peer exchange bus for signed [`CustodyNotice`]s, [`WorkerResultPacket`]s,
/// and [`ErasureAttestationShare`]s. Every artifact carries an Ed25519 signature verified
/// against on-chain pubkeys, so the bus itself is completely untrusted.
pub trait PeerShareBus: Send + Sync {
    fn observe_job(&self, _job: &PeerJob) {}
    fn publish_share(&self, share: &CustodyNotice) -> Result<(), NodeError>;
    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyNotice>, NodeError>;
    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError>;
    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError>;
    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError>;
    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError>;
}

/// Thread-safe in-memory peer bus for `LiteSVM` tests and embedded single-process demos.
#[derive(Clone, Default)]
pub struct InMemoryShareBus {
    inner: Arc<Mutex<InMemoryBusState>>,
}

#[derive(Default)]
struct InMemoryBusState {
    jobs: BTreeMap<u64, PeerJob>,
    shares: BTreeMap<(u64, [u8; 32], u8), CustodyNotice>,
    results: BTreeMap<u64, WorkerResultPacket>,
    erasure_sigs: BTreeMap<(u64, [u8; 32]), ErasureAttestationShare>,
}

impl InMemoryShareBus {
    pub fn new() -> Self {
        Self::default()
    }
}

fn insert_once<K: Ord, T: Clone + PartialEq>(
    map: &mut BTreeMap<K, T>,
    key: K,
    packet: &T,
) -> Result<(), NodeError> {
    use std::collections::btree_map::Entry;
    match map.entry(key) {
        Entry::Vacant(slot) => {
            slot.insert(packet.clone());
            Ok(())
        }
        Entry::Occupied(slot) if slot.get() == packet => Ok(()),
        Entry::Occupied(_) => Err(NodeError::ConflictingPacket),
    }
}

impl ErasureAttestationShare {
    pub(crate) fn verify(&self) -> Result<(), NodeError> {
        verify_signature(
            &self.custodian_pk,
            &self.attestation_digest,
            &self.signature,
        )?;
        verify_signature(
            &self.custodian_pk,
            &self.route_digest(),
            &self.route_signature,
        )
    }

    fn route_digest(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(0x43);
        h.absorb(b"dreggference/erasure-route/v1")
            .absorb(&self.program)
            .absorb_u64(self.job_id)
            .absorb_u64(self.realm)
            .absorb_u64(self.target_episode)
            .absorb(&[self.committee_idx])
            .absorb(&self.attestation_digest);
        h.digest32()
    }
}

impl InMemoryShareBus {
    pub(crate) fn permits(
        &self,
        id: u64,
        check: impl FnOnce(&PeerJob) -> bool,
    ) -> Result<(), NodeError> {
        if !self.inner.lock().unwrap().jobs.get(&id).is_some_and(check) {
            return Err(NodeError::InvalidSignature(
                "packet does not match an assigned job".into(),
            ));
        }
        Ok(())
    }
}
impl PeerShareBus for InMemoryShareBus {
    fn observe_job(&self, job: &PeerJob) {
        self.inner
            .lock()
            .unwrap()
            .jobs
            .insert(job.job_id, job.clone());
    }
    fn publish_share(&self, share: &CustodyNotice) -> Result<(), NodeError> {
        let mut st = self.inner.lock().unwrap();
        share.verify()?;
        let key = (share.job_id, share.custodian_pk, share.kind());
        if share.tracks_rolling_heads() {
            st.shares.insert(key, share.clone());
            Ok(())
        } else {
            insert_once(&mut st.shares, key, share)
        }
    }

    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyNotice>, NodeError> {
        let st = self.inner.lock().unwrap();
        Ok(st
            .shares
            .iter()
            .filter(|(key, _)| key.0 == job_id)
            .map(|(_, s)| s.clone())
            .collect())
    }

    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError> {
        let mut st = self.inner.lock().unwrap();
        packet.verify()?;
        let authorized = st.jobs.get(&packet.job_id).is_some_and(|job| {
            let lease = st.shares.get(&(job.job_id, job.user, 4));
            packet.matches(job) && lease.is_some_and(|n| {
                n.program == job.program
                    && matches!(n.value,PublicShare::WorkerAssignment(pk) if pk==packet.gpu_worker)
            })
        });
        if !authorized {
            return Err(NodeError::InvalidSignature(
                "worker lacks the job owner assignment".into(),
            ));
        }
        insert_once(&mut st.results, packet.job_id, packet)
    }

    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError> {
        let st = self.inner.lock().unwrap();
        Ok(st.results.get(&job_id).cloned())
    }

    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError> {
        let mut st = self.inner.lock().unwrap();
        share.verify()?;
        st.erasure_sigs
            .insert((share.job_id, share.custodian_pk), share.clone());
        Ok(())
    }

    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError> {
        let st = self.inner.lock().unwrap();
        Ok(st
            .erasure_sigs
            .iter()
            .filter(|(key, _)| key.0 == job_id)
            .map(|(_, s)| s.clone())
            .collect())
    }
}

/// Atomic filesystem-backed peer rendezvous directory for independent OS daemon processes
/// (`dreggference-node custodian` + `dreggference-node worker`) on localnet or devnet.
#[derive(Clone, Debug)]
pub struct DirShareBus {
    dir: PathBuf,
    jobs: Arc<Mutex<BTreeMap<u64, PeerJob>>>,
}

impl DirShareBus {
    pub fn new(dir: impl AsRef<Path>) -> Result<Self, NodeError> {
        let dir = dir.as_ref().to_path_buf();
        std::fs::create_dir_all(&dir)?;
        Ok(Self {
            dir,
            jobs: Default::default(),
        })
    }

    fn write_atomic(&self, filename: &str, bytes: &[u8]) -> Result<(), NodeError> {
        let dst = self.dir.join(filename);
        use std::io::Write;
        let mut tmp = tempfile::NamedTempFile::new_in(&self.dir)?;
        tmp.write_all(bytes)?;
        tmp.as_file().sync_data()?;
        if let Err(e) = tmp.persist_noclobber(&dst) {
            if e.error.kind() != std::io::ErrorKind::AlreadyExists {
                return Err(e.error.into());
            }
            if std::fs::read(&dst)? != bytes {
                return Err(NodeError::ConflictingPacket);
            }
        }
        Ok(())
    }
}

impl PeerShareBus for DirShareBus {
    fn observe_job(&self, job: &PeerJob) {
        self.jobs.lock().unwrap().insert(job.job_id, job.clone());
    }
    fn publish_share(&self, share: &CustodyNotice) -> Result<(), NodeError> {
        share.verify()?;
        let bytes = serde_json::to_vec_pretty(share)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        self.write_atomic(
            &format!(
                "job_{}_share_{}_{}{}.json",
                share.job_id,
                bs58::encode(share.custodian_pk).into_string(),
                share.kind(),
                if share.tracks_rolling_heads() { bs58::encode(share.digest()).into_string() } else { String::new() }
            ),
            &bytes,
        )
    }

    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyNotice>, NodeError> {
        let mut out = Vec::new();
        for entry in std::fs::read_dir(&self.dir)? {
            let entry = entry?;
            if !entry
                .file_name()
                .to_string_lossy()
                .starts_with(&format!("job_{job_id}_share_"))
            {
                continue;
            }
            let packet: CustodyNotice = serde_json::from_slice(&std::fs::read(entry.path())?)
                .map_err(|e| NodeError::Serialization(e.to_string()))?;
            if packet.job_id == job_id && packet.verify().is_ok() {
                out.push(packet);
            }
        }
        Ok(out)
    }

    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError> {
        packet.verify()?;
        let bytes = serde_json::to_vec_pretty(packet)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        self.write_atomic(
            &format!(
                "job_{}_worker_{}.json",
                packet.job_id,
                bs58::encode(packet.gpu_worker).into_string()
            ),
            &bytes,
        )
    }

    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError> {
        let Some(job) = self.jobs.lock().unwrap().get(&job_id).cloned() else {
            return Ok(None);
        };
        let Some(worker) = assigned_worker(&job, &self.load_shares(job_id)?) else {
            return Ok(None);
        };
        let p = self.dir.join(format!(
            "job_{job_id}_worker_{}.json",
            bs58::encode(worker).into_string()
        ));
        if !p.exists() {
            return Ok(None);
        }
        let raw = std::fs::read(&p)?;
        let pkt: WorkerResultPacket =
            serde_json::from_slice(&raw).map_err(|e| NodeError::Serialization(e.to_string()))?;
        pkt.verify()?;
        Ok((pkt.matches(&job) && pkt.gpu_worker == worker).then_some(pkt))
    }

    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError> {
        share.verify()?;
        let bytes = serde_json::to_vec_pretty(share)
            .map_err(|e| NodeError::Serialization(e.to_string()))?;
        self.write_atomic(
            &format!(
                "job_{}_erasure_sig_{}_{}.json",
                share.job_id,
                bs58::encode(share.custodian_pk).into_string(),
                bs58::encode(share.attestation_digest).into_string()
            ),
            &bytes,
        )
    }

    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError> {
        let mut out = Vec::new();
        for entry in std::fs::read_dir(&self.dir)? {
            let entry = entry?;
            if !entry
                .file_name()
                .to_string_lossy()
                .starts_with(&format!("job_{job_id}_erasure_sig_"))
            {
                continue;
            }
            let packet: ErasureAttestationShare =
                serde_json::from_slice(&std::fs::read(entry.path())?)
                    .map_err(|e| NodeError::Serialization(e.to_string()))?;
            if packet.job_id == job_id && packet.verify().is_ok() {
                out.push(packet);
            }
        }
        Ok(out)
    }
}

/// Summary of actions taken during one polling tick of a [`CustodianNode`].
#[derive(Clone, Debug, Default)]
pub struct CustodianTickReport {
    pub shares_published: Vec<u64>,
    pub responses_posted: Vec<(u64, TxReceipt)>,
    pub erasure_sigs_published: Vec<u64>,
    pub erasures_answered: Vec<(u64, Vec<TxReceipt>)>,
    pub disputes_slashed: Vec<(u64, Vec<TxReceipt>)>,
    pub models_rejected: Vec<(u64, u64)>,
}

fn journal_name(program: &Address, member: &Address, job: u64, root: &[u8; 32]) -> String {
    format!(
        "{program}-{member}-{job}-{}.json",
        bs58::encode(root).into_string()
    )
}
#[derive(Serialize, Deserialize)]
struct VoteRecord {
    certificate: Vec<u8>,
}
struct LocalSession {
    state: OperatorRealm,
    listener: Option<TcpListener>,
    endpoint: std::net::SocketAddr,
    head: LocalHead,
    certificate: Option<ErasureReceipt>,
}

pub fn assigned_worker(job: &PeerJob, notices: &[CustodyNotice]) -> Option<[u8; 32]> {
    notices.iter().find_map(|n| match n.value {
        PublicShare::WorkerAssignment(worker)
            if n.program == job.program
                && n.job_id == job.job_id
                && n.custodian_pk == job.user
                && n.verify().is_ok() =>
        {
            Some(worker)
        }
        _ => None,
    })
}
pub fn assigned_placement(
    program: &Address,
    job: &PromptJob,
    notices: &[CustodyNotice],
) -> Option<Placement> {
    let mut endpoints = [None; 3];
    for n in notices.iter().filter(|n| n.belongs_to(program, job)) {
        if let PublicShare::Endpoint(addr) = n.value {
            endpoints[n.committee_idx as usize] = Some(addr);
        }
    }
    let [Some(a), Some(b), Some(c)] = endpoints else {
        return None;
    };
    Some(Placement {
        program: program.to_bytes(),
        job_id: job.job_id,
        committee: job.committee,
        owner: job.user,
        endpoints: [a, b, c],
    })
}
fn assigned_heads(
    program: &Address,
    job: &PromptJob,
    notices: &[CustodyNotice],
) -> Option<[[u8; 32]; 3]> {
    let mut heads = [None; 3];
    for n in notices.iter().filter(|n| n.belongs_to(program, job)) {
        if let PublicShare::StateHead(head) = n.value {
            heads[n.committee_idx as usize] = Some(head);
        }
    }
    let [Some(a), Some(b), Some(c)] = heads else {
        return None;
    };
    Some([a, b, c])
}
/// Reproduce the signed worker's public diagnostic from the on-chain commitment.
pub(crate) fn diagnostic_response(
    job: &PromptJob,
    model_root: [u8; 32],
) -> Result<Vec<u8>, NodeError> {
    use crate::inference::{InferenceBackend, InferenceRequest, MockEchoWorker};
    if job.prompt_is_cid != 0 || job.prompt_len < 36 || &job.prompt_data[..4] != b"DFC2" {
        return Err(NodeError::Dispute(
            "expected sealed prompt commitment".into(),
        ));
    }
    let req = InferenceRequest {
        job_id: job.job_id,
        model_id: job.model_id,
        mode: JobMode::Optimistic,
        prompt: bs58::encode(&job.prompt_data[4..36])
            .into_string()
            .into_bytes(),
        model_ptq1_root: model_root,
    };
    let public = MockEchoWorker::new("public-commitment").infer(&req)?;
    Ok([b"DFD1".as_slice(), &public.completion].concat())
}

fn verifies_worker_output(
    job: &PromptJob,
    model: &dreggference_wire::protocol::ModelRecord,
    packet: &WorkerResultPacket,
    verifier: Option<&(crate::inference::CustodianProbeVerifier, PathBuf)>,
) -> bool {
    if job.prompt_is_cid == 0 {
        return diagnostic_response(job, model.ptq1_merkle_root)
            .is_ok_and(|expected| expected == packet.response_payload);
    }
    if job.mode == JobMode::EagerPqVfhe as u8 {
        // Paid batch jobs are not checked by recomputation here: escrow is released only by
        // `SETTLE_FROM_BATCH_SUMCHECK`, which requires a verified `BPS2` whose `batch_y_root`
        // equals this response. A wrong root leaves the job unpaid until the expiry refund.
        return job.prompt_len == 32 && packet.response_payload.len() == 32;
    }
    let Some((probe, dir)) = verifier else {
        return false;
    };
    if job.prompt_len != 32
        || packet.response_payload.len() != 32
        || probe.m_rows != model.dim_m
        || probe.n_cols != model.dim_n
    {
        return false;
    }
    let input_root: [u8; 32] = job.prompt_data[..32].try_into().unwrap();
    let output_root: [u8; 32] = packet.response_payload[..32].try_into().unwrap();
    let Ok(prompt) = std::fs::read(dir.join(bs58::encode(input_root).into_string())) else {
        return false;
    };
    let Ok(values_raw) = std::fs::read(dir.join(bs58::encode(output_root).into_string())) else {
        return false;
    };
    if values_raw.len() % 8 != 0 {
        return false;
    }
    let values: Vec<u64> = values_raw
        .chunks_exact(8)
        .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
        .collect();
    probe.verify_worker_output(
        model.ptq1_merkle_root,
        input_root,
        output_root,
        &prompt,
        &values,
    )
}
/// Bonded `$DREGG` custodian daemon participant.
pub struct CustodianNode<B: PeerShareBus> {
    pub keypair: Keypair,
    pub program_id: Address,
    pub peer_bus: B,
    pub custody_ip: IpAddr,
    /// Zero-weight Freivalds right-projection verifier (`CPV1`, `TAU = 17`) replacing full matmul recomputation.
    pub matrix_verifier: Option<(crate::inference::CustodianProbeVerifier, PathBuf)>,
    pub state_dir: Option<PathBuf>,
    sessions: BTreeMap<u64, LocalSession>,
    /// Pre-response model admissibility gate (refuses unverified / inadmissible models).
    pub admissibility: ModelAdmissibilityGate,
    /// If `true`, this custodian refuses to sign or submit erasure attestations (for adversarial timeout tests).
    pub simulate_unresponsive_erasure: bool,
}

impl<B: PeerShareBus> CustodianNode<B> {
    pub fn new(keypair: Keypair, program_id: Address, peer_bus: B) -> Self {
        Self {
            keypair,
            program_id,
            peer_bus,
            matrix_verifier: None,
            custody_ip: IpAddr::V4(Ipv4Addr::LOCALHOST),
            state_dir: None,
            sessions: BTreeMap::new(),
            admissibility: ModelAdmissibilityGate::strict(),
            simulate_unresponsive_erasure: false,
        }
    }

    pub fn pubkey(&self) -> Address {
        self.keypair.pubkey()
    }

    pub fn pubkey_bytes(&self) -> [u8; 32] {
        *self.keypair.pubkey().as_array()
    }

    /// Advertise the private custody endpoint, sign the agreed response after local
    /// ingestion, and post this member's independent liveness receipt when challenged.
    pub fn poll_once<C: ChainClient>(
        &mut self,
        chain: &mut C,
    ) -> Result<CustodianTickReport, NodeError> {
        let mut report = CustodianTickReport::default();
        let my_pk = self.pubkey_bytes();
        let accounts = chain.get_program_accounts(&self.program_id, &disc::JOB)?;

        let mut live_jobs = std::collections::BTreeSet::new();
        for acc in accounts {
            let Some(job) = PromptJob::unpack(&acc.data) else {
                continue;
            };
            if job.prompt_len == 0 || job.committee == [[0; 32]; 3] {
                continue;
            }
            let context = PeerJob::from_job(&self.program_id, &job);
            self.peer_bus.observe_job(&context);
            let Some(my_committee_idx) = job.committee.iter().position(|pk| pk == &my_pk) else {
                continue;
            };
            let status = JobStatus::from_u8(job.status).unwrap_or(JobStatus::Open);
            let mode = JobMode::from_u8(job.mode).unwrap_or(JobMode::Optimistic);

            if matches!(
                status,
                JobStatus::Open | JobStatus::Challenged | JobStatus::Responded
            ) {
                live_jobs.insert(job.job_id);
            }
            match status {
                JobStatus::Open => {
                    // Enforce pre-response model admissibility BEFORE decrypting or posting!
                    let Ok(model) = chain.fetch_model(&self.program_id, job.model_id) else {
                        report.models_rejected.push((job.job_id, job.model_id));
                        continue;
                    };
                    if self.admissibility.check_model(&model).is_err() {
                        report.models_rejected.push((job.job_id, job.model_id));
                        continue;
                    }

                    if job.prompt_len == 0 {
                        continue;
                    }
                    let session = match self.sessions.entry(job.job_id) {
                        std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                        std::collections::btree_map::Entry::Vacant(e) => {
                            let checkpoint = chain.fetch_operator_bond(&self.program_id, &self.keypair.pubkey())?.last_custody_commit;
                            if let Some(dir) = &self.state_dir {
                                // A daemon restart loses live shares. Never initialize a second
                                // engine for a realm whose first private session has already begun.
                                std::fs::create_dir_all(dir)?;
                                let marker = dir.join(format!("{}-{}-{}.realm", self.program_id, self.keypair.pubkey(), job.job_id));
                                match std::fs::File::create_new(marker) {
                                    Ok(mut file) => {
                                        use std::io::Write;
                                        file.write_all(&checkpoint)?;
                                        file.sync_all()?;
                                        std::fs::File::open(dir)?.sync_all()?;
                                    }
                                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                                    Err(e) => return Err(e.into()),
                                }
                            }
                            let state = realm_state(self.program_id.as_array(), job.job_id, &job.user, &job.committee, my_committee_idx, checkpoint)?;
                            let listener = TcpListener::bind((self.custody_ip, 0))?;
                            let endpoint = listener.local_addr()?;
                            e.insert(LocalSession {
                                state,
                                listener: Some(listener),
                                endpoint,
                                head: LocalHead::default(),
                                certificate: None,
                            })
                        }
                    };
                    let announce = |value| {
                        CustodyNotice::sign(
                            &self.keypair,
                            self.program_id.to_bytes(),
                            job.job_id,
                            my_committee_idx as u8,
                            value,
                        )
                    };
                    let notices = self.peer_bus.load_shares(job.job_id)?;
                    if !notices.iter().any(|n| {
                        n.belongs_to(&self.program_id, &job)
                            && n.custodian_pk == my_pk
                            && matches!(n.value, PublicShare::Endpoint(_))
                    }) {
                        self.peer_bus
                            .publish_share(&announce(PublicShare::Endpoint(session.endpoint)))?;
                        report.shares_published.push(job.job_id);
                    }
                    if session.listener.is_some() {
                        if let Some(layout) = assigned_placement(&self.program_id, &job, &notices) {
                            let listener = session.listener.take().unwrap();
                            let key = self.keypair.insecure_clone();
                            let head = session.head.clone();
                            let state = session.state.clone();
                            std::thread::spawn(move || {
                                if let Err(error) =
                                    serve_with_head(layout, my_committee_idx, key, listener, head, state)
                                {
                                    eprintln!("custody session ended: {error}");
                                }
                            });
                        }
                    }
                    let Some(head) = *session.head.lock().unwrap() else {
                        continue;
                    };
                    self.peer_bus
                        .publish_share(&announce(PublicShare::StateHead(head)))?;
                    let Some(heads) = assigned_heads(&self.program_id, &job, &notices) else {
                        continue;
                    };
                    if heads[my_committee_idx] != head {
                        continue;
                    }
                    let Some(mut receipt) = notices
                        .iter()
                        .filter(|n| n.belongs_to(&self.program_id, &job))
                        .find_map(|n| match &n.value {
                            PublicShare::ErasureCertificate(bytes) => {
                                ErasureReceipt::from_bytes(bytes).ok()
                            }
                            _ => None,
                        })
                    else {
                        continue;
                    };
                    if receipt.realm != job.job_id
                        || receipt.target != job.job_id
                        || !dark_pcg_custody::verifiable_unlearn::ErasureReceipt::from_bytes(&receipt.to_bytes())
                            .is_some_and(|engine| engine.verify(&job.committee, &heads).is_ok())
                    {
                        continue;
                    }
                    let mut checkpoints = [[0; 32]; 3];
                    for (i, pk) in job.committee.iter().enumerate() {
                        checkpoints[i] = chain.fetch_operator_bond(
                            &self.program_id, &Address::new_from_array(*pk),
                        )?.last_custody_commit;
                    }
                    let digest = receipt.attestation_digest(self.program_id.as_array(), job.job_id);
                    let mut vote = ErasureAttestationShare {
                        program: self.program_id.to_bytes(), job_id: job.job_id, realm: receipt.realm,
                        target_episode: receipt.target, committee_idx: my_committee_idx as u8,
                        custodian_pk: my_pk, attestation_digest: digest,
                        signature: self.keypair.sign_message(&digest).as_ref().to_vec(),
                        route_signature: Vec::new(),
                    };
                    vote.route_signature = self.keypair.sign_message(&vote.route_digest()).as_ref().to_vec();
                    self.peer_bus.publish_erasure_sig(&vote)?;
                    let mut signed = [false; 3];
                    for vote in self.peer_bus.load_erasure_sigs(job.job_id)? {
                        let i = usize::from(vote.committee_idx);
                        if job.committee.get(i) == Some(&vote.custodian_pk) && vote.program == self.program_id.to_bytes()
                            && vote.job_id == job.job_id && vote.attestation_digest == digest && vote.verify().is_ok() {
                            receipt.signatures[i].copy_from_slice(&vote.signature);
                            signed[i] = true;
                        }
                    }
                    if !signed.iter().all(|s| *s) { continue; }
                    self.peer_bus.publish_share(&announce(PublicShare::SettlementCertificate(receipt.to_bytes())))?;
                    session.certificate = Some(receipt.clone());
                    let Some(pkt) = self.peer_bus.load_worker_result(job.job_id)? else {
                        continue;
                    };
                    if assigned_worker(&context, &notices) != Some(pkt.gpu_worker)
                        || !pkt.matches(&context)
                        || pkt.verify().is_err()
                        || !verifies_worker_output(
                            &job,
                            &model,
                            &pkt,
                            self.matrix_verifier.as_ref(),
                        )
                    {
                        continue;
                    }
                    let args = PostResponseArgs {
                        job_id: job.job_id,
                        gpu_worker: pkt.gpu_worker,
                        response_is_cid: job.prompt_is_cid,
                        response_payload: pkt.response_payload,
                        settled_root: match mode {
                            JobMode::Optimistic => {
                                receipt.attestation_digest(self.program_id.as_array(), job.job_id)
                            }
                            JobMode::EagerPqVfhe | JobMode::ZeroCustodian => pkt.settled_root,
                        },
                        custody_heads: match mode {
                            JobMode::Optimistic => heads,
                            JobMode::EagerPqVfhe | JobMode::ZeroCustodian => [[0; 32]; 3],
                        },
                        realm: job.job_id,
                        target_episode: job.job_id,
                    };
                    let digest = dreggference_wire::protocol::response_digest(
                        self.program_id.as_array(),
                        &job,
                        &args,
                        &checkpoints,
                    );
                    if let Some(dir) = &self.state_dir {
                        let journal = DirShareBus::new(dir)?;
                        // Pin the result and engine transition before signing. A changed
                        // rolling parent can renew the signature over this same result.
                        let mut intent = args.clone();
                        if mode == JobMode::Optimistic {
                            intent.settled_root = dreggference_wire::erasure::erasure_core_commit(&receipt.to_core_bytes());
                        }
                        let invariant = dreggference_wire::protocol::response_digest(self.program_id.as_array(), &job, &intent, &[[0; 32]; 3]);
                        journal.write_atomic(&format!("{}-{}-{}.intent", self.program_id, self.keypair.pubkey(), job.job_id), &invariant)?;
                        let record = serde_json::to_vec(&VoteRecord {
                            certificate: receipt.to_bytes(),
                        })
                        .map_err(|e| NodeError::Serialization(e.to_string()))?;
                        journal.write_atomic(
                            &journal_name(&self.program_id, &self.keypair.pubkey(), job.job_id, &args.settled_root),
                            &record,
                        )?;
                    }
                    self.peer_bus
                        .publish_share(&announce(PublicShare::ResponseVote {
                            digest,
                            signature: self.keypair.sign_message(&digest).as_ref().to_vec(),
                        }))?;
                    if my_committee_idx != 0 {
                        continue;
                    }
                    let mut votes = [None; 3];
                    for n in self
                        .peer_bus
                        .load_shares(job.job_id)?
                        .into_iter()
                        .filter(|n| n.belongs_to(&self.program_id, &job))
                    {
                        if let PublicShare::ResponseVote {
                            digest: d,
                            signature,
                        } = n.value
                        {
                            if d == digest {
                                votes[n.committee_idx as usize] = signature.try_into().ok();
                            }
                        }
                    }
                    if let [Some(a), Some(b), Some(c)] = votes {
                        let ixs = [
                            dreggference_sdk::ix_response_attestation(
                                &self.program_id,
                                &job,
                                &args,
                                &checkpoints,
                                &[a, b, c],
                            ),
                            ix_post_response(
                                &self.program_id,
                                &self.keypair.pubkey(),
                                &args,
                                &job.committee,
                            ),
                        ];
                        report.responses_posted.push((
                            job.job_id,
                            chain.send_and_confirm(&ixs, &self.keypair, &[&self.keypair])?,
                        ));
                    }
                }
                JobStatus::Challenged
                    if !self.simulate_unresponsive_erasure
                        && job.erasure_resolved == 0
                        && job.liveness_commitments[my_committee_idx] == [0; 32] =>
                {
                    let mut receipt = self
                        .sessions
                        .get(&job.job_id)
                        .and_then(|s| s.certificate.clone()).filter(|r| r.attestation_digest(self.program_id.as_array(), job.job_id) == job.settled_root);
                    if receipt.is_none() {
                        if let Some(dir) = &self.state_dir {
                            let path = dir.join(journal_name(
                                &self.program_id,
                                &self.keypair.pubkey(),
                                job.job_id,
                                &job.settled_root,
                            ));
                            if path.exists() {
                                let record: VoteRecord =
                                    serde_json::from_slice(&std::fs::read(path)?)
                                        .map_err(|e| NodeError::Serialization(e.to_string()))?;
                                receipt = ErasureReceipt::from_bytes(&record.certificate).ok();
                            }
                        }
                    }
                    if let Some(r) = receipt.filter(|r| r.attestation_digest(self.program_id.as_array(), job.job_id) == job.settled_root)
                    {
                        let ix = dreggference_sdk::build_post_liveness(
                            &self.program_id,
                            &self.keypair.pubkey(),
                            job.job_id,
                            &r,
                            my_committee_idx,
                        );
                        chain.send_and_confirm(&ix, &self.keypair, &[&self.keypair])?;
                        report.erasure_sigs_published.push(job.job_id);
                    }
                }
                _ => {}
            }
        }
        self.sessions.retain(|job, _| live_jobs.contains(job));
        Ok(report)
    }

    /// Upload a full `1,072 B` custodian-attested [`ErasureReceipt`] into `ProofBuffer`
    /// (`<= 960 B` chunks), invoke `SubmitErasureReceipt` (using Solana's native `Ed25519SigVerify`
    /// precompile + `Instructions` sysvar on live RPC clusters, or standalone in-SBF strict Ed25519
    /// verification on `LiteSVM`), and reclaim temporary `ProofBuffer` rent via `CloseProofBuffer`.
    pub fn submit_attested_erasure_receipt<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        receipt: &ErasureReceipt,
    ) -> Result<Vec<TxReceipt>, NodeError> {
        let bytes = receipt.to_bytes();
        let mut txs = Vec::new();
        for ix in build_erasure_receipt_upload_ixs(&self.program_id, &self.pubkey(), job_id, &bytes)
        {
            txs.push(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?);
        }
        let attempt = if chain.supports_ed25519_precompile() {
            let mut verify_ixs = vec![
                solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_limit(
                    400_000,
                ),
            ];
            verify_ixs.extend(build_submit_erasure_receipt_precompile_ixs(
                &self.program_id,
                &self.pubkey(),
                job_id,
                receipt,
            ));
            chain.send_and_confirm(&verify_ixs, &self.keypair, &[&self.keypair])
        } else {
            let mut verify_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
            verify_ixs.push(ix_submit_erasure_receipt(
                &self.program_id,
                &self.pubkey(),
                job_id,
                &receipt.custodian_pks,
            ));
            chain.send_and_confirm(&verify_ixs, &self.keypair, &[&self.keypair])
        };
        match attempt {
            Ok(tx) => txs.push(tx),
            Err(error) => {
                let completed = chain.fetch_job(&self.program_id, job_id)?.is_some_and(|j| {
                    j.erasure_resolved == 1
                        && j.settled_root == settled_commits_root(&receipt.commits)
                });
                if !completed {
                    return Err(error.into());
                }
            }
        }
        let close_ix = ix_close_proof_buffer(&self.program_id, &self.pubkey(), job_id);
        txs.push(chain.send_and_confirm(&[close_ix], &self.keypair, &[&self.keypair])?);
        Ok(txs)
    }

    /// Watchdog helper: verify a candidate [`TileDisputeBundle`] locally and, if it proves an
    /// inadmissible `PTQ1_0` block (e.g., forged stacked Walsh-Hadamard `H_128` tile) committed
    /// under `model.ptq1_merkle_root`, upload the bundle into `ProofBuffer` and submit
    /// `DisputeWinningTile` to objectively slash `offender`'s `$DREGG` bond `50/50` to challenger
    /// & Builder Treasury, then reclaim proof-buffer rent.
    #[allow(clippy::too_many_arguments)]
    pub fn auto_dispute_inadmissible_tile<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        offender: &Address,
        bundle_bytes: &[u8],
        challenger_dregg_ata: &Address,
        treasury_dregg_ata: &Address,
        dregg_mint: &Address,
    ) -> Result<Vec<TxReceipt>, NodeError> {
        let job = chain
            .fetch_job(&self.program_id, job_id)?
            .ok_or(NodeError::JobNotFound(job_id))?;
        let model = chain.fetch_model(&self.program_id, job.model_id)?;

        // Locally verify fraud proof BEFORE paying tx fees!
        let bundle = TileDisputeBundle::from_bytes(bundle_bytes)
            .ok_or_else(|| NodeError::Dispute("invalid TileDisputeBundle encoding".into()))?;
        match &bundle.opening {
            TileOpeningKind::InadmissiblePtq1Block {
                prime_idx,
                bl,
                bj,
                off_diag_idx,
                opening,
            } => {
                let leaf =
                    ptq1_block_leaf_hash(*bl as usize, *bj as usize, &opening.blocks, &opening.q);
                let idx = (*bl as usize) * (bundle.dims.n / TILE) + (*bj as usize);
                if !merkle_verify(&model.ptq1_merkle_root, leaf, idx, &opening.path) {
                    return Err(NodeError::Dispute(
                        "block opening does not match registered model Merkle root".into(),
                    ));
                }
                let prime = Prime::new(
                    *PRIMES18
                        .get(*prime_idx as usize)
                        .ok_or_else(|| NodeError::Dispute("invalid prime index".into()))?,
                );
                let mat = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &prime);
                if !check_block_inadmissible_fast(&mat, TILE, &prime, *off_diag_idx) {
                    return Err(NodeError::Dispute(
                        "block is admissible; refusing to submit frivolous fraud dispute".into(),
                    ));
                }
            }
            _ => {
                return Err(NodeError::Dispute(
                    "expected InadmissiblePtq1Block fraud bundle".into(),
                ));
            }
        }

        let mut receipts = Vec::new();
        for ix in build_proof_upload_ixs(
            &self.program_id,
            &self.pubkey(),
            job_id,
            ProofKind::WinningTileDispute,
            bundle_bytes,
        ) {
            receipts.push(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?);
        }

        let mut dispute_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
        dispute_ixs.push(ix_dispute_winning_tile(
            &self.program_id,
            &self.pubkey(),
            job.model_id,
            job_id,
            offender,
            Some((challenger_dregg_ata, treasury_dregg_ata, dregg_mint)),
        ));
        receipts.push(chain.send_and_confirm(&dispute_ixs, &self.keypair, &[&self.keypair])?);

        // Reclaim temporary ProofBuffer rent cleanly.
        let close_ix = ix_close_proof_buffer(&self.program_id, &self.pubkey(), job_id);
        receipts.push(chain.send_and_confirm(&[close_ix], &self.keypair, &[&self.keypair])?);

        Ok(receipts)
    }

    /// Watchdog helper: open an erasure challenge against a suspect custodian on `job_id`.
    pub fn open_erasure_challenge<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
    ) -> Result<TxReceipt, NodeError> {
        let ix = ix_challenge_erasure(
            &self.program_id,
            &self.pubkey(),
            job_id,
            &chain
                .fetch_job(&self.program_id, job_id)?
                .ok_or(NodeError::JobNotFound(job_id))?
                .committee,
        );
        Ok(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?)
    }

    /// Watchdog helper: slash a non-responsive custodian after `erasure_window_slots` expires.
    pub fn slash_expired_erasure<C: ChainClient>(
        &self,
        chain: &mut C,
        job_id: u64,
        challenger_dregg_ata: &Address,
        treasury_dregg_ata: &Address,
        dregg_mint: &Address,
    ) -> Result<TxReceipt, NodeError> {
        let ix = ix_slash_erasure_timeout(
            &self.program_id,
            &self.pubkey(),
            job_id,
            &chain
                .fetch_job(&self.program_id, job_id)?
                .ok_or(NodeError::JobNotFound(job_id))?
                .committee,
            challenger_dregg_ata,
            treasury_dregg_ata,
            dregg_mint,
        );
        Ok(chain.send_and_confirm(&[ix], &self.keypair, &[&self.keypair])?)
    }
}
