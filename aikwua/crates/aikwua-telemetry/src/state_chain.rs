//! Hiding zero-knowledge cumulative state-chain prover and verifier (`S_{e-1} -> S_e`).
//!
//! Proves and verifies the Lean-verified `stateChainDescriptor` (`Aikwua.StateChainDescriptor`,
//! theorem `stateChainDescriptor_sound`) via `dsig-piop`'s hiding mode (`Libra` + column blinding
//! + hiding WHIR):
//!
//! * **Zero raw telemetry disclosure**: all 128 private samples (`power_i`, `link_i`), previous
//!   and next cumulative energy and high-link totals, blinding salts, and pre-enrolled PQ key
//!   preimages (`tr, Com(A), t_1, sk`) live strictly in committed witness columns.
//! * **Anti-kleptographic 2-of-2 PQ binding**: binds every epoch's private batch commitment to the
//!   host boundary diode's `host_nonce_commit` and the meter's pre-enrolled `enrolled_pk_leaf`
//!   with zero unilateral meter randomness (`Aikwua.AntiKleptoPq.subliminal_channel_capacity_zero`).
//! * **Deployed two-tier security (`Everyday80` default + `Standard128` reference)**: selects
//!   WHIR parameters via [`dsig_piop::SecurityTier`], matching
//!   `Dsig.ConcreteSecurity.SecurityTier` (`aikwua_everyday80_sound` / `aikwua_standard128_sound`).

use std::collections::HashSet;
use std::time::{Duration, Instant};

use dsig_field::poseidon2::{RATE, sbox_columns, trace_sbox_columns};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
pub use dsig_piop::SecurityTier;
use dsig_piop::{
    PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError,
    prove_zk_with_tier, verify_zk_closed_with_tier,
};

use crate::artifacts;
use crate::batch::{
    BATCH_BYTES, DEMO_PARAMS, MAX_SAMPLES, Sample, batch_energy, batch_high_links,
    encode_padded_256, pack_batch_limbs, within,
};
use crate::pq_meter::{
    DOM_ATTEST, DOM_ENROLLED_PK, DOM_NULLIFIER, DOM_STATE, Digest4, EnrolledStaticPk,
    batch_commit_from_bytes, co_committed_attest, epoch_nullifier, fp, poseidon2_hash,
};

const PROTOCOL: &[u8] = b"aikwua-state-chain/v2";

/// The circuit decomposes the predecessor epoch into three bytes.
pub(crate) const MAX_EPOCH: u64 = 1 << 24;

/// Private cumulative meter state at the end of an epoch (`Aikwua.StateChain.MeterState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MeterState {
    pub meter_id: u32,
    pub epoch: u64,
    pub total_energy: u64,
    pub total_high_links: u64,
    pub enrolled_pk_leaf: Digest4,
    pub salt: [Fp; 2],
}

impl MeterState {
    /// Genesis state at epoch 0 (`total_energy = 0`, `total_high_links = 0`).
    pub fn genesis(meter_id: u32, enrolled_pk_leaf: Digest4, salt: [Fp; 2]) -> Self {
        Self { meter_id, epoch: 0, total_energy: 0, total_high_links: 0, enrolled_pk_leaf, salt }
    }

    /// Poseidon2 state commitment `S_e` (`Aikwua.StateChain.stateCommit`).
    pub fn commit(&self) -> Digest4 {
        poseidon2_hash(&self.commit_rate_inputs())
    }

    pub(crate) fn commit_rate_inputs(&self) -> [Fp; RATE] {
        [
            fp(DOM_STATE),
            fp(self.meter_id as u64),
            fp(self.epoch),
            fp(self.total_energy),
            fp(self.total_high_links),
            self.enrolled_pk_leaf[0],
            self.enrolled_pk_leaf[1],
            self.enrolled_pk_leaf[2],
            self.enrolled_pk_leaf[3],
            self.salt[0],
            self.salt[1],
            Fp::ZERO,
        ]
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
    /// Bind the 24 public statement columns on row 0 of `"epoch"` (row 1 is inactive padding `0`).
    pub fn to_public_inputs<'d>(&self, desc: &'d PiopDescriptor) -> Result<PublicInputs<'d>, WitnessError> {
        let mut p = PublicInputs::new(desc);
        let mut set1 = |col: &str, v: Fp| -> Result<(), WitnessError> {
            p.set("epoch", col, vec![v, Fp::ZERO])
        };
        set1("meter_id", fp(self.meter_id as u64))?;
        set1("epoch", fp(self.epoch))?;
        set1("max_energy", fp(self.max_total_energy))?;
        set1("max_high", fp(self.max_total_high_links))?;
        for i in 0..4 {
            set1(&format!("pk_leaf_{i}"), self.enrolled_pk_leaf[i])?;
            set1(&format!("hnonce_{i}"), self.host_nonce_commit[i])?;
            set1(&format!("prev_st_{i}"), self.prev_state_commit[i])?;
            set1(&format!("next_st_{i}"), self.next_state_commit[i])?;
            set1(&format!("nul_{i}"), self.nullifier[i])?;
            set1(&format!("attest_{i}"), self.attestation_commit[i])?;
        }
        Ok(p)
    }
}

/// Private witness for one cumulative epoch transition.
#[derive(Clone, Debug)]
pub struct TransitionWitness {
    pub samples: Vec<Sample>,
    pub prev_state: MeterState,
    pub next_salt: [Fp; 2],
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
    Witness(WitnessError),
    Verify(ZkVerifyError),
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
    pub piop: ZkPiopProof,
}

impl StateChainProof {
    pub fn byte_len(&self) -> usize {
        self.piop.to_bytes().len()
    }
}

/// Construct the public statement, successor private state, and full PIOP witness for one epoch.
pub fn build_epoch_witness<'d>(
    desc: &'d PiopDescriptor,
    tw: &TransitionWitness,
) -> Result<(StateChainPublic, MeterState, Witness<'d>), StateChainError> {
    if tw.samples.is_empty() || tw.samples.len() > MAX_SAMPLES {
        return Err(StateChainError::InvalidBatch("sample count must be in 1..=128"));
    }
    if !within(&DEMO_PARAMS, &tw.samples) {
        return Err(StateChainError::InvalidBatch("samples violate Aikwua.Envelope.Within"));
    }
    if tw.meter_key.meter_id != tw.prev_state.meter_id {
        return Err(StateChainError::InvalidBatch("meter_id mismatch between key and state"));
    }
    let pk_leaf = tw.meter_key.pk_leaf();
    if pk_leaf != tw.prev_state.enrolled_pk_leaf {
        return Err(StateChainError::InvalidBatch("enrolled_pk_leaf mismatch"));
    }

    if tw.prev_state.epoch >= MAX_EPOCH {
        return Err(StateChainError::BudgetExceeded("previous epoch must fit in 24 bits"));
    }
    let epoch = tw.prev_state.epoch + 1;
    let b_energy = batch_energy(&tw.samples);
    let b_high = batch_high_links(&tw.samples);
    let next_energy = tw.prev_state.total_energy + b_energy;
    let next_high = tw.prev_state.total_high_links + b_high;
    if next_energy > tw.max_total_energy || tw.prev_state.total_energy >= (1 << 24) {
        return Err(StateChainError::BudgetExceeded("cumulative energy cap exceeded"));
    }
    if next_high > tw.max_total_high_links || tw.prev_state.total_high_links >= (1 << 16) {
        return Err(StateChainError::BudgetExceeded("cumulative high-link cap exceeded"));
    }
    let energy_slack = tw.max_total_energy - next_energy;
    let high_slack = tw.max_total_high_links - next_high;
    if energy_slack >= (1 << 24) || high_slack >= (1 << 16) {
        return Err(StateChainError::BudgetExceeded("slack exceeds byte-decomposition bound"));
    }

    let next_state = MeterState {
        meter_id: tw.prev_state.meter_id,
        epoch,
        total_energy: next_energy,
        total_high_links: next_high,
        enrolled_pk_leaf: pk_leaf,
        salt: tw.next_salt,
    };

    let bytes: [u8; BATCH_BYTES] = encode_padded_256(&tw.samples);
    let limbs = pack_batch_limbs(&bytes);
    let (bcommit, sponge_inputs, sponge_outputs) =
        batch_commit_from_bytes(tw.prev_state.meter_id, epoch, &bytes);
    let prev_commit = tw.prev_state.commit();
    let next_commit = next_state.commit();
    let nul = epoch_nullifier(tw.prev_state.meter_id, epoch, tw.meter_key.sk, tw.prev_state.salt);
    let attest = co_committed_attest(
        tw.meter_key.sk,
        tw.host_nonce_commit,
        bcommit,
        epoch,
        tw.prev_state.meter_id,
    );

    let public = StateChainPublic {
        meter_id: tw.prev_state.meter_id,
        epoch,
        max_total_energy: tw.max_total_energy,
        max_total_high_links: tw.max_total_high_links,
        enrolled_pk_leaf: pk_leaf,
        host_nonce_commit: tw.host_nonce_commit,
        prev_state_commit: prev_commit,
        next_state_commit: next_commit,
        nullifier: nul,
        attestation_commit: attest,
    };

    let witness = synthesize_piop_witness(
        desc,
        &public,
        &tw.prev_state,
        &next_state,
        &tw.meter_key,
        &bytes,
        &limbs,
        b_energy,
        b_high,
        energy_slack,
        high_slack,
        bcommit,
        &sponge_inputs,
        &sponge_outputs,
    )
    .map_err(StateChainError::Witness)?;

    Ok((public, next_state, witness))
}

#[allow(clippy::too_many_arguments)]
fn synthesize_piop_witness<'d>(
    desc: &'d PiopDescriptor,
    public: &StateChainPublic,
    prev_state: &MeterState,
    next_state: &MeterState,
    meter_key: &EnrolledStaticPk,
    bytes: &[u8; BATCH_BYTES],
    limbs: &[u64; 64],
    b_energy: u64,
    b_high: u64,
    energy_slack: u64,
    high_slack: u64,
    bcommit: Digest4,
    sponge_inputs: &[[Fp; RATE]],
    sponge_outputs: &[Digest4],
) -> Result<Witness<'d>, WitnessError> {
    let mut w = Witness::new(desc);

    // 1. Read the preprocessed DFA delta table directly from the Lean-emitted descriptor.
    let (_, delta_t) = desc.table("delta").expect("delta table");
    let get_pre = |name: &str| -> Vec<u64> {
        let (ci, _) = delta_t.column(name).expect("delta col");
        delta_t.preprocessed_values(ci).expect("preprocessed").iter().map(|v| v.value()).collect()
    };
    let d_src = get_pre("src");
    let d_sym = get_pre("sym");
    let d_dst = get_pre("dst");
    let d_acc = get_pre("acc");
    let mut delta_mult = vec![0u64; 4096];
    let mut byte_mult = vec![0u64; 256];

    // 2. Populate `"steps"` (256 rows).
    let mut sym_col = Vec::with_capacity(256);
    let mut state_col = Vec::with_capacity(256);
    let mut next_state_col = Vec::with_capacity(256);
    let mut is_acc_col = Vec::with_capacity(256);
    let mut is_high_col = Vec::with_capacity(256);
    let mut high_slack_col = Vec::with_capacity(256);
    let mut cum_energy_col = Vec::with_capacity(256);
    let mut next_energy_col = Vec::with_capacity(256);
    let mut cum_high_col = Vec::with_capacity(256);
    let mut next_high_col = Vec::with_capacity(256);
    let mut pack_acc_col = Vec::with_capacity(256);
    let mut next_pack_col = Vec::with_capacity(256);

    let mut cur_state = 0usize;
    let mut cur_energy = 0u64;
    let mut cur_high = 0u64;
    let mut cur_pack = 0u64;
    for r in 0..256usize {
        let sym = bytes[r] as usize;
        let idx = cur_state * 256 + sym;
        debug_assert_eq!(d_src[idx] as usize, cur_state);
        debug_assert_eq!(d_sym[idx] as usize, sym);
        let nxt_state = d_dst[idx] as usize;
        let acc = d_acc[idx];
        delta_mult[idx] += 1;

        let is_power = r % 2 == 0;
        let is_link = r % 2 == 1;
        let is_high = u64::from(is_link && sym > DEMO_PARAMS.link_high as usize);
        let h_slack = if is_link {
            if is_high == 1 { (sym - 65) as u64 } else { (64 - sym) as u64 }
        } else {
            0
        };
        byte_mult[h_slack as usize] += 1;

        let nxt_energy = cur_energy + if is_power { sym as u64 } else { 0 };
        let nxt_high = cur_high + is_high;
        let scale = match r % 4 {
            0 => 1u64,
            1 => 256,
            2 => 65_536,
            _ => 16_777_216,
        };
        let nxt_pack = if r % 4 == 0 { 0 } else { cur_pack } + scale * (sym as u64);

        sym_col.push(fp(sym as u64));
        state_col.push(fp(cur_state as u64));
        next_state_col.push(fp(nxt_state as u64));
        is_acc_col.push(fp(acc));
        is_high_col.push(fp(is_high));
        high_slack_col.push(fp(h_slack));
        cum_energy_col.push(fp(cur_energy));
        next_energy_col.push(fp(nxt_energy));
        cum_high_col.push(fp(cur_high));
        next_high_col.push(fp(nxt_high));
        pack_acc_col.push(fp(cur_pack));
        next_pack_col.push(fp(nxt_pack));

        cur_state = nxt_state;
        cur_energy = nxt_energy;
        cur_high = nxt_high;
        cur_pack = nxt_pack;
    }

    w.set("steps", "sym", sym_col)?;
    w.set("steps", "state", state_col)?;
    w.set("steps", "next_state", next_state_col)?;
    w.set("steps", "is_acc_dst", is_acc_col)?;
    w.set("steps", "is_high", is_high_col)?;
    w.set("steps", "high_slack", high_slack_col)?;
    w.set("steps", "cum_energy", cum_energy_col)?;
    w.set("steps", "next_energy", next_energy_col)?;
    w.set("steps", "cum_high", cum_high_col)?;
    w.set("steps", "next_high", next_high_col)?;
    w.set("steps", "pack_acc", pack_acc_col)?;
    w.set("steps", "next_pack", next_pack_col)?;
    w.set("delta", "mult", delta_mult.into_iter().map(fp).collect())?;

    // 3. Populate `"epoch"` (2 rows: row 0 active, row 1 zero).
    let mut set_ep = |col: &str, v: Fp| -> Result<(), WitnessError> {
        w.set("epoch", col, vec![v, Fp::ZERO])
    };
    set_ep("meter_id", fp(public.meter_id as u64))?;
    set_ep("epoch", fp(public.epoch))?;
    set_ep("max_energy", fp(public.max_total_energy))?;
    set_ep("max_high", fp(public.max_total_high_links))?;
    for i in 0..4 {
        set_ep(&format!("pk_leaf_{i}"), public.enrolled_pk_leaf[i])?;
        set_ep(&format!("hnonce_{i}"), public.host_nonce_commit[i])?;
        set_ep(&format!("prev_st_{i}"), public.prev_state_commit[i])?;
        set_ep(&format!("next_st_{i}"), public.next_state_commit[i])?;
        set_ep(&format!("nul_{i}"), public.nullifier[i])?;
        set_ep(&format!("attest_{i}"), public.attestation_commit[i])?;
        set_ep(&format!("bcommit_{i}"), bcommit[i])?;
    }
    set_ep("prev_epoch", fp(prev_state.epoch))?;
    set_ep("prev_energy", fp(prev_state.total_energy))?;
    set_ep("prev_high", fp(prev_state.total_high_links))?;
    set_ep("batch_energy", fp(b_energy))?;
    set_ep("batch_high", fp(b_high))?;
    set_ep("next_energy", fp(next_state.total_energy))?;
    set_ep("next_high", fp(next_state.total_high_links))?;
    set_ep("energy_slack", fp(energy_slack))?;
    set_ep("high_slack", fp(high_slack))?;
    set_ep("prev_salt_0", prev_state.salt[0])?;
    set_ep("prev_salt_1", prev_state.salt[1])?;
    set_ep("next_salt_0", next_state.salt[0])?;
    set_ep("next_salt_1", next_state.salt[1])?;
    set_ep("tr_0", meter_key.tr[0])?;
    set_ep("tr_1", meter_key.tr[1])?;
    set_ep("com_a_0", meter_key.com_a[0])?;
    set_ep("com_a_1", meter_key.com_a[1])?;
    set_ep("t1_0", meter_key.t1_hash[0])?;
    set_ep("t1_1", meter_key.t1_hash[1])?;
    set_ep("sk_0", meter_key.sk[0])?;
    set_ep("sk_1", meter_key.sk[1])?;

    let mut push_byte = |col: &str, b: u64| -> Result<(), WitnessError> {
        byte_mult[b as usize] += 1;
        w.set("epoch", col, vec![fp(b), Fp::ZERO])
    };
    for i in 0..3 {
        push_byte(&format!("pe_{i}"), (prev_state.total_energy >> (8 * i)) & 0xff)?;
        push_byte(&format!("es_{i}"), (energy_slack >> (8 * i)) & 0xff)?;
        push_byte(&format!("ep_{i}"), (prev_state.epoch >> (8 * i)) & 0xff)?;
    }
    for i in 0..2 {
        push_byte(&format!("ph_{i}"), (prev_state.total_high_links >> (8 * i)) & 0xff)?;
        push_byte(&format!("hs_{i}"), (high_slack >> (8 * i)) & 0xff)?;
    }
    w.set("byte_range", "mult", byte_mult.into_iter().map(fp).collect())?;

    // 4. Populate `"sponge"` (8 rows).
    for i in 0..4 {
        let hin: Vec<Fp> = (0..8).map(|k| sponge_inputs[k][i]).collect();
        let hout: Vec<Fp> = (0..8).map(|k| sponge_outputs[k][i]).collect();
        w.set("sponge", &format!("h_in_{i}"), hin)?;
        w.set("sponge", &format!("h_out_{i}"), hout)?;
    }
    for j in 0..8 {
        let col: Vec<Fp> = (0..8).map(|k| fp(limbs[8 * k + j])).collect();
        w.set("sponge", &format!("limb_{j}"), col)?;
    }

    // 5. Populate `"perm"` (16 rows: 13 active Poseidon2 permutations + 3 zero padding rows).
    let mut perm_inputs = vec![[Fp::ZERO; RATE]; 16];
    perm_inputs[0] = prev_state.commit_rate_inputs();
    perm_inputs[1] = next_state.commit_rate_inputs();
    perm_inputs[2] = [
        fp(DOM_NULLIFIER),
        fp(public.meter_id as u64),
        fp(public.epoch),
        meter_key.sk[0],
        meter_key.sk[1],
        prev_state.salt[0],
        prev_state.salt[1],
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
        Fp::ZERO,
    ];
    perm_inputs[3] = [
        fp(DOM_ENROLLED_PK),
        fp(public.meter_id as u64),
        meter_key.tr[0],
        meter_key.tr[1],
        meter_key.com_a[0],
        meter_key.com_a[1],
        meter_key.t1_hash[0],
        meter_key.t1_hash[1],
        meter_key.sk[0],
        meter_key.sk[1],
        Fp::ZERO,
        Fp::ZERO,
    ];
    for k in 0..8 {
        perm_inputs[4 + k] = sponge_inputs[k];
    }
    let lane11 = fp(public.epoch) + fp(16_777_216) * fp(public.meter_id as u64);
    perm_inputs[12] = [
        fp(DOM_ATTEST),
        meter_key.sk[0],
        meter_key.sk[1],
        public.host_nonce_commit[0],
        public.host_nonce_commit[1],
        public.host_nonce_commit[2],
        public.host_nonce_commit[3],
        bcommit[0],
        bcommit[1],
        bcommit[2],
        bcommit[3],
        lane11,
    ];

    for i in 0..RATE {
        let col: Vec<Fp> = perm_inputs.iter().map(|row| row[i]).collect();
        w.set("perm", &format!("in_{i}"), col)?;
    }
    let sbox_vals = trace_sbox_columns(&perm_inputs);
    for (name, col) in sbox_columns().iter().zip(sbox_vals) {
        w.set("perm", name, col)?;
    }

    Ok(w)
}

/// Prove one hiding cumulative state-chain transition at `tier` (`SecurityTier::Everyday80` default
/// or `SecurityTier::Standard128` reference).
pub fn prove_epoch(
    tw: &TransitionWitness,
    tier: SecurityTier,
    rng_seed: [u8; 32],
) -> Result<(StateChainPublic, MeterState, StateChainProof, Timings), StateChainError> {
    let desc = artifacts::state_chain();
    let t0 = Instant::now();
    let (public, next_state, witness) = build_epoch_witness(desc, tw)?;
    let t_witness = t0.elapsed();

    let t1 = Instant::now();
    let mut rng = XofRng::from_seed(rng_seed);
    let mut transcript = Transcript::new(PROTOCOL);
    let (piop, obligations) =
        prove_zk_with_tier(&witness, tier, &mut rng, &mut transcript).map_err(StateChainError::Witness)?;
    debug_assert!(obligations.is_empty(), "stateChainDescriptor has zero Keccak obligations");
    let t_prove = t1.elapsed();

    Ok((public, next_state, StateChainProof { tier, piop }, Timings { witness: t_witness, prove: t_prove }))
}

/// Verify one hiding cumulative state-chain transition proof at `expected_tier`.
pub fn verify_epoch(
    public: &StateChainPublic,
    proof: &StateChainProof,
    expected_tier: SecurityTier,
) -> Result<(), StateChainError> {
    let desc = artifacts::state_chain();
    let pub_inputs = public.to_public_inputs(desc).map_err(StateChainError::Witness)?;
    let mut transcript = Transcript::new(PROTOCOL);
    verify_zk_closed_with_tier(&pub_inputs, &proof.piop, expected_tier, &mut transcript)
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
    seen_nullifiers: HashSet<[u64; 4]>,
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
        let nul_key = public.nullifier.map(Fp::value);
        if self.seen_nullifiers.contains(&nul_key) {
            return Err(StateChainError::ReplayedNullifier);
        }
        verify_epoch(public, proof, self.expected_tier)
    }

    pub(crate) fn record_verified(&mut self, public: &StateChainPublic) {
        self.seen_nullifiers.insert(public.nullifier.map(Fp::value));
        self.current_epoch = public.epoch;
        self.current_state_commit = public.next_state_commit;
    }
}
