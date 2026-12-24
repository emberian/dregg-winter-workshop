//! Hiding zero-knowledge cumulative state-chain prover and verifier (`S_{e-1} -> S_e`).
//!
//! Proves and verifies the Lean word circuit `Aikwua.StateChainSlab.stateChainCircuit`
//! (theorem `stateChain_sound`) with `dsig-slab`'s hiding prover:
//!
//! * **Zero raw telemetry disclosure**: all 128 private samples (`power_i`, `link_i`), previous
//!   and next cumulative energy and high-link totals, blinding salts, and the preimage of the
//!   meter's leaf (`tr, Com(A), t_1, sk`) are private words of the trace.
//! * **Attestation**: each epoch's tag is a keyed hash that binds the private batch commitment to the
//!   host boundary diode's `host_nonce_commit` and the secret under `enrolled_pk_leaf`. There is one tag
//!   for these inputs (`Aikwua.AntiKleptoPq.subliminal_channel_capacity_zero`); the salt of the next
//!   state's commitment is the meter's to choose.
//! * **Two tiers** ([`SecurityTier`]): `Everyday80` by default, `Standard128` as the reference
//!   (`Aikwua.SecurityTiers`).

use std::collections::HashSet;
use std::time::{Duration, Instant};

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_slab::turboshake_block::{self as block, SLOT_WORDS};

use crate::artifacts;
use crate::batch::{DEMO_PARAMS, MAX_SAMPLES, Sample, batch_energy, batch_high_links, batch_words, encode, within};
use crate::pq_meter::{
    ATTEST_TAG, BATCH_TAG, Digest4, ENROLLED_PK_TAG, EnrolledStaticPk, NULLIFIER_TAG, STATE_TAG, Salt, attest_words,
    batch_blocks, batch_commit, co_committed_attest, epoch_nullifier, nullifier_words,
};

const PROTOCOL: &[u8] = b"aikwua-state-chain/v3";

/// Epochs a chain admits: a ledger keeps one nullifier for each.
pub(crate) const MAX_EPOCH: u64 = 1 << 24;

/// The security level of an epoch's proof.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SecurityTier {
    /// `2^-80` against `2^40` quantum queries.
    #[default]
    Everyday80,
    /// `2^-128` against `2^64` quantum queries.
    Standard128,
}

impl SecurityTier {
    pub fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "Everyday80",
            Self::Standard128 => "Standard128",
        }
    }

    fn profile(self) -> BinZkProfile {
        match self {
            Self::Everyday80 => BinZkProfile::Everyday80,
            Self::Standard128 => BinZkProfile::Standard128,
        }
    }
}

/// Private cumulative meter state at the end of an epoch (`Aikwua.StateChain.MeterState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MeterState {
    pub meter_id: u32,
    pub epoch: u64,
    pub total_energy: u64,
    pub total_high_links: u64,
    pub enrolled_pk_leaf: Digest4,
    pub salt: Salt,
}

impl MeterState {
    /// Genesis state at epoch 0 (`total_energy = 0`, `total_high_links = 0`).
    pub fn genesis(meter_id: u32, enrolled_pk_leaf: Digest4, salt: Salt) -> Self {
        Self { meter_id, epoch: 0, total_energy: 0, total_high_links: 0, enrolled_pk_leaf, salt }
    }

    /// The state commitment `S_e` (`Aikwua.StateChain.stateCommit`).
    pub fn commit(&self) -> Digest4 {
        block::hash(STATE_TAG, &self.words())
    }

    fn words(&self) -> Vec<u64> {
        let counters = [u64::from(self.meter_id), self.epoch, self.total_energy, self.total_high_links];
        [counters, self.enrolled_pk_leaf, self.salt].concat()
    }
}

/// Public statement of one hiding cumulative state-chain transition `S_{e-1} -> S_e`
/// (`Aikwua.StateChain.StateChainPublic`). Carries zero raw sample bytes or subtotals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateChainPublic {
    pub meter_id: u32,
    pub epoch: u64,
    pub max_total_energy: u64,
    pub max_total_high_links: u64,
    pub enrolled_pk_leaf: Digest4,
    pub host_nonce_commit: Digest4,
    pub prev_state_commit: Digest4,
    pub next_state_commit: Digest4,
    pub nullifier: Digest4,
    pub attestation_commit: Digest4,
}

impl StateChainPublic {
    /// The circuit's public words (`Aikwua.StateChainSlab.publicOf`).
    pub fn words(&self) -> Vec<u64> {
        let scalars = [u64::from(self.meter_id), self.epoch, self.max_total_energy, self.max_total_high_links];
        [
            scalars,
            self.enrolled_pk_leaf,
            self.host_nonce_commit,
            self.prev_state_commit,
            self.next_state_commit,
            self.nullifier,
            self.attestation_commit,
        ]
        .concat()
    }
}

/// Private witness for one cumulative epoch transition.
#[derive(Clone, Debug)]
pub struct TransitionWitness {
    pub samples: Vec<Sample>,
    pub prev_state: MeterState,
    pub next_salt: Salt,
    pub meter_key: EnrolledStaticPk,
    pub host_nonce_commit: Digest4,
    pub max_total_energy: u64,
    pub max_total_high_links: u64,
}

/// Errors returned by the hiding state-chain prover and verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateChainError {
    InvalidBatch(&'static str),
    BudgetExceeded(&'static str),
    /// The circuit refuses the trace.
    Witness(SlabCircuitError),
    Verify(SlabCircuitError),
    ChainMismatch(&'static str),
    ReplayedNullifier,
}

/// Wall-clock breakdown for one epoch transition proof.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    pub witness: Duration,
    pub prove: Duration,
}

impl Timings {
    pub fn total(&self) -> Duration {
        self.witness + self.prove
    }
}

/// Hiding ZK proof of one state transition `S_{e-1} -> S_e`, tagged with its [`SecurityTier`].
#[derive(Clone, Debug)]
pub struct StateChainProof {
    pub tier: SecurityTier,
    pub proof: SlabCircuitProof,
}

impl StateChainProof {
    pub fn byte_len(&self) -> usize {
        self.proof.to_bytes().len()
    }
}

const PUBLIC_WORDS: usize = 28;
const HASHES: usize = 9;

/// The trace of `Aikwua.StateChainSlab.stateChainCircuit`, in the order Lean's builder sets its words
/// aside. Nothing is checked here: a claim that is not a valid transition gives a trace the circuit
/// refuses.
pub fn epoch_trace(
    public: &StateChainPublic,
    samples: &[Sample],
    prev: &MeterState,
    next: &MeterState,
    key: &EnrolledStaticPk,
) -> Vec<u64> {
    let mut w = public.words();
    let words = batch_words(samples);
    let (blocks, batch) = batch_blocks(public.meter_id, public.epoch, &words);
    let attest = attest_words(key.sk, public.host_nonce_commit, batch, public.epoch, public.meter_id);
    let nullifier = nullifier_words(public.meter_id, public.epoch, key.sk, prev.salt);
    w.resize(PUBLIC_WORDS + HASHES * SLOT_WORDS, 0);
    let mut slots = w[PUBLIC_WORDS..].chunks_exact_mut(SLOT_WORDS);
    let mut hash = |tag: &[u8], words: &[u64]| block::fill(slots.next().unwrap(), tag, words);
    hash(STATE_TAG, &prev.words());
    hash(STATE_TAG, &next.words());
    hash(NULLIFIER_TAG, &nullifier);
    hash(ENROLLED_PK_TAG, &key.leaf_words());
    hash(ATTEST_TAG, &attest);
    for input in &blocks {
        hash(BATCH_TAG, input);
    }

    w.extend(words);
    w.extend([prev.epoch, prev.total_energy, prev.total_high_links]);
    for part in [&prev.salt[..], &next.salt, &key.tr, &key.com_a, &key.t1_hash, &key.sk] {
        w.extend(part);
    }
    let (cap, cut) = (u64::from(DEMO_PARAMS.power_cap), u64::from(DEMO_PARAMS.link_high) + 1);
    w.extend([0, 1, cap, cut]);
    let (mut energy, mut high, mut run) = (prev.total_energy, prev.total_high_links, 0u64);
    let mut bytes = encode(samples);
    bytes.resize(2 * MAX_SAMPLES, 0);
    for sample in bytes.chunks_exact(2) {
        let (power, link) = (u64::from(sample[0]), u64::from(sample[1]));
        let flag = u64::from(link >= cut);
        energy = energy.wrapping_add(power);
        high = high.wrapping_add(flag);
        run = (flag * 0x1f) & (run << 1 ^ 1);
        w.extend([power, link, at_most(power, cap), flag, at_most(cut, link), energy, high, run]);
    }
    w.extend([at_most(energy, public.max_total_energy), at_most(high, public.max_total_high_links)]);
    w
}

/// The carries of `b + !a + 1`, whose last is one exactly when `a <= b` (`SlabDsl.assertLeW`).
fn at_most(a: u64, b: u64) -> u64 {
    let into = !a ^ b ^ b.wrapping_sub(a);
    (!a & b) | ((!a ^ b) & into)
}

/// The public statement, successor private state and trace of one epoch.
pub fn build_epoch_witness(tw: &TransitionWitness) -> Result<(StateChainPublic, MeterState, Vec<u64>), StateChainError> {
    if tw.samples.is_empty() || tw.samples.len() > MAX_SAMPLES {
        return Err(StateChainError::InvalidBatch("sample count must be in 1..=128"));
    }
    if !within(&DEMO_PARAMS, &tw.samples) {
        return Err(StateChainError::InvalidBatch("samples violate Aikwua.Envelope.Within"));
    }
    let (prev, key) = (&tw.prev_state, &tw.meter_key);
    if key.meter_id != prev.meter_id {
        return Err(StateChainError::InvalidBatch("meter_id mismatch between key and state"));
    }
    if key.pk_leaf() != prev.enrolled_pk_leaf {
        return Err(StateChainError::InvalidBatch("enrolled_pk_leaf mismatch"));
    }
    if prev.epoch >= MAX_EPOCH {
        return Err(StateChainError::BudgetExceeded("epoch chain exhausted"));
    }
    let within_budget = |total: u64, more: u64, cap: u64| total.checked_add(more).filter(|&sum| sum <= cap);
    let next = MeterState {
        epoch: prev.epoch + 1,
        total_energy: within_budget(prev.total_energy, batch_energy(&tw.samples), tw.max_total_energy)
            .ok_or(StateChainError::BudgetExceeded("cumulative energy cap exceeded"))?,
        total_high_links: within_budget(prev.total_high_links, batch_high_links(&tw.samples), tw.max_total_high_links)
            .ok_or(StateChainError::BudgetExceeded("cumulative high-link cap exceeded"))?,
        salt: tw.next_salt,
        ..prev.clone()
    };
    let batch = batch_commit(prev.meter_id, next.epoch, &tw.samples);
    let public = StateChainPublic {
        meter_id: prev.meter_id,
        epoch: next.epoch,
        max_total_energy: tw.max_total_energy,
        max_total_high_links: tw.max_total_high_links,
        enrolled_pk_leaf: prev.enrolled_pk_leaf,
        host_nonce_commit: tw.host_nonce_commit,
        prev_state_commit: prev.commit(),
        next_state_commit: next.commit(),
        nullifier: epoch_nullifier(prev.meter_id, next.epoch, key.sk, prev.salt),
        attestation_commit: co_committed_attest(key.sk, tw.host_nonce_commit, batch, next.epoch, prev.meter_id),
    };
    let trace = epoch_trace(&public, &tw.samples, prev, &next, key);
    Ok((public, next, trace))
}

/// Prove one hiding cumulative state-chain transition at `tier`.
pub fn prove_epoch(
    tw: &TransitionWitness,
    tier: SecurityTier,
    rng_seed: [u8; 32],
) -> Result<(StateChainPublic, MeterState, StateChainProof, Timings), StateChainError> {
    let circuit = artifacts::state_chain();
    let start = Instant::now();
    let (public, next, trace) = build_epoch_witness(tw)?;
    let witness = start.elapsed();

    let start = Instant::now();
    let mut rng = XofRng::from_seed(rng_seed);
    let proof =
        prove_slab_circuit(circuit, &public.words(), &trace, PROTOCOL, tier.profile(), Destination::Offchain, &mut rng)
            .map_err(StateChainError::Witness)?;
    Ok((public, next, StateChainProof { tier, proof }, Timings { witness, prove: start.elapsed() }))
}

/// Verify one hiding cumulative state-chain transition proof at `expected_tier`.
pub fn verify_epoch(
    public: &StateChainPublic,
    proof: &StateChainProof,
    expected_tier: SecurityTier,
) -> Result<(), StateChainError> {
    let circuit = artifacts::state_chain();
    verify_slab_circuit(circuit, &public.words(), PROTOCOL, expected_tier.profile(), Destination::Offchain, &proof.proof)
        .map_err(StateChainError::Verify)
}

/// Verifier-side stateful ledger tracking an enrolled meter's cumulative state commitment chain
/// `S_0 -> S_1 -> ... -> S_e` and rejecting replayed epoch nullifiers or mismatched predecessor
/// commitments.
#[derive(Clone, Debug)]
pub struct EpochLedger {
    pub meter_id: u32,
    pub enrolled_pk_leaf: Digest4,
    pub expected_tier: SecurityTier,
    pub current_epoch: u64,
    pub current_state_commit: Digest4,
    // Keep exact set membership. The epoch is one input of a digest with
    // private key and salt. Monotone epoch numbers do not imply distinct
    // digests. At most MAX_EPOCH entries can be admitted from genesis.
    seen_nullifiers: HashSet<Digest4>,
}

impl EpochLedger {
    pub fn new(
        meter_id: u32,
        enrolled_pk_leaf: Digest4,
        genesis_state_commit: Digest4,
        expected_tier: SecurityTier,
    ) -> Self {
        Self {
            meter_id,
            enrolled_pk_leaf,
            expected_tier,
            current_epoch: 0,
            current_state_commit: genesis_state_commit,
            seen_nullifiers: HashSet::new(),
        }
    }

    /// Verify and apply one epoch transition proof, advancing `S_{e-1} -> S_e` atomically.
    pub fn verify_and_advance(
        &mut self,
        public: &StateChainPublic,
        proof: &StateChainProof,
        expected_host_nonce_commit: Digest4,
    ) -> Result<(), StateChainError> {
        self.validate(public, proof, expected_host_nonce_commit)?;
        self.record_verified(public);
        Ok(())
    }

    // The durable verifier must first verify, then sync the evidence, then move the head.
    pub(crate) fn validate(
        &self,
        public: &StateChainPublic,
        proof: &StateChainProof,
        expected_host_nonce_commit: Digest4,
    ) -> Result<(), StateChainError> {
        if proof.tier != self.expected_tier {
            return Err(StateChainError::ChainMismatch("tier mismatch"));
        }
        if public.meter_id != self.meter_id {
            return Err(StateChainError::ChainMismatch("meter_id mismatch"));
        }
        if public.enrolled_pk_leaf != self.enrolled_pk_leaf {
            return Err(StateChainError::ChainMismatch("enrolled_pk_leaf mismatch"));
        }
        if self.current_epoch >= MAX_EPOCH {
            return Err(StateChainError::BudgetExceeded("epoch chain exhausted"));
        }
        if public.epoch != self.current_epoch + 1 {
            return Err(StateChainError::ChainMismatch("non-monotonic epoch"));
        }
        if public.prev_state_commit != self.current_state_commit {
            return Err(StateChainError::ChainMismatch("prev_state_commit does not match ledger head"));
        }
        if public.host_nonce_commit != expected_host_nonce_commit {
            return Err(StateChainError::ChainMismatch("host_nonce_commit mismatch"));
        }
        if self.seen_nullifiers.contains(&public.nullifier) {
            return Err(StateChainError::ReplayedNullifier);
        }
        verify_epoch(public, proof, self.expected_tier)
    }

    pub(crate) fn record_verified(&mut self, public: &StateChainPublic) {
        self.seen_nullifiers.insert(public.nullifier);
        self.current_epoch = public.epoch;
        self.current_state_commit = public.next_state_commit;
    }
}
