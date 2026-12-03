//! Post-quantum stateful capability and risk envelopes.
//!
//! An agent carries a private state `(epoch, spend_total, ewma_fast_q16, ewma_slow_q16, cap_mask,
//! slash_secret_base, salt)`. The provider never sees it: it sees a salted `Poseidon2` commitment
//! per state, kept as a leaf of an append-only Merkle accumulator whose roots a stateful
//! hash-based notary ([`crate::xmss`]) signs.
//!
//! **Issuer token.** For any commitment it has admitted the provider hands out an
//! [`IssuerToken`]: the notary's signature on `(root, leaves)` together with the commitment's
//! authentication path. It states that the commitment is leaf `leaf` of the accumulator at issuer
//! epoch `leaves`. One signature serves every leaf under that root, so a token costs a one-time
//! key only when the accumulator has grown since the last signature. The agent's own epoch is
//! inside the commitment and is not part of the signed message.
//!
//! **Turn.** For a tool call the provider names a risk score and a cost. The agent answers with
//! a [`TurnProof`]: an honest-verifier zero-knowledge proof ([`dsig_piop::prove_zk`]) of the
//! Lean-emitted `guardrail_turn_ext5` descriptor, stating that some leaf under a public root opens to a
//! state whose successor (a) has both risk averages
//! `ewma' = ((2^16 - alpha) * ewma + alpha * score) >> 16` below their thresholds, (b) has
//! `spend_total + cost <= spend_cap`, (c) holds the requested capability bit, (d) has an epoch
//! below [`EPOCH_BOUND`], and (e) commits to the public `next_commitment` under a fresh salt. The provider learns the epoch nullifier, the
//! successor commitment, one tier bit, and a slash tag; no leaf index and no state field.
//!
//! **Rollback.** A state's nullifier `Poseidon2(dom, epoch, base)` is fixed, so using one state
//! for two different calls shows the same nullifier twice. Each use also publishes
//! `tag = base + slope * x` with `slope = Poseidon2(dom', epoch, base)` and `x` the call
//! challenge: two uses are two points on one line and [`extract_slash_secret`] returns `base`,
//! which opens the deposit registered under `Poseidon2(dom'', base)`. One use is one point on a
//! line with a pseudorandom slope. A slash refuses every state of that secret from then on: a
//! state at epoch `e` has `e + 1` leaves of history, so the nullifiers of the epochs below the
//! accumulator's length cover every state of the secret that exists, and none can be added.
//!
//! **What is and is not proved here.** The proof system is the HVZK PIOP of `dsig-piop` over
//! `dsig-whir`; its soundness and zero-knowledge are that crate's. Unlinkability is within the
//! set of leaves under the root the agent proves against, and against a provider that follows the
//! protocol. The provider scores each call it answers, so it sees that call; it cannot tie calls
//! to each other or to an account.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use dsig_field::keccak::keccak256;
use dsig_field::poseidon2::{compress as poseidon2_compress, permute_fp as poseidon2_permute, trace_sbox_columns};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

use crate::sphincs::SecretKey;
use crate::xmss::{self, XMSS_LEAVES, XmssKey, XmssPublicKey, XmssSignature};

pub const TURN_CBOR: &[u8] = include_bytes!("../descriptors/guardrail_turn_ext5.dsig.cbor");
const TURN_PIN: &str = "e895dbc3dbabb90d3c02dc020034398a8e74d7ad345d3d9775c11e49d7a30ae1";

pub const GENESIS_CBOR: &[u8] = include_bytes!("../descriptors/guardrail_genesis.dsig.cbor");
const GENESIS_PIN: &str = "de54307ccd9286b3cf6736ac1a2941ccb2f76eb256509ee32e5a9773c5082adf";

/// Depth of the commitment accumulator.
pub const TREE_DEPTH: usize = 20;
/// Capability bits in a state.
pub const CAP_BITS: usize = 32;
/// Scores and risk averages are `q16` fixed-point numbers below this bound.
pub const SCORE_BOUND: u64 = 1 << 16;
/// Spend totals, costs and caps are below this bound.
pub const SPEND_BOUND: u64 = 1 << 40;
/// Epochs are below this bound; a state at `EPOCH_BOUND - 1` has no successor.
pub const EPOCH_BOUND: u64 = 1 << 40;

const DOM_STATE: u64 = 1;
const DOM_NULLIFIER: u64 = 2;
const DOM_SLOPE: u64 = 3;
const DOM_NODE: u64 = 4;
const DOM_DEPOSIT_KEY: u64 = 5;

const EWMA_BITS: usize = 16;
const SPEND_BITS: usize = 40;
const EPOCH_BITS: usize = 40;
const TURN_IO_ROWS: usize = 4;
const TURN_PERM_ROWS: usize = 32;

/// Four field limbs: a commitment, nullifier, Merkle node or deposit key.
pub type Digest4 = [Fp; 4];
/// The slashable secret a deposit is registered under.
pub type SlashSecret = [Fp; 4];

fn parse_pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}

/// The pinned turn descriptor.
pub fn turn_descriptor() -> &'static PiopDescriptor {
    static D: OnceLock<PiopDescriptor> = OnceLock::new();
    D.get_or_init(|| PiopDescriptor::from_canonical_dcbor(TURN_CBOR, &parse_pin(TURN_PIN)).expect("pinned turn descriptor"))
}

/// The pinned genesis descriptor.
pub fn genesis_descriptor() -> &'static PiopDescriptor {
    static D: OnceLock<PiopDescriptor> = OnceLock::new();
    D.get_or_init(|| {
        PiopDescriptor::from_canonical_dcbor(GENESIS_CBOR, &parse_pin(GENESIS_PIN)).expect("pinned genesis descriptor")
    })
}

/// `Poseidon2` of twelve rate elements over a zero capacity, truncated to four limbs.
pub fn hash12(input: [Fp; 12]) -> Digest4 {
    poseidon2_compress(&input)
}

fn node_input(left: &Digest4, right: &Digest4) -> [Fp; 12] {
    let mut input = [Fp::ZERO; 12];
    input[0] = Fp::new(DOM_NODE);
    input[1..5].copy_from_slice(left);
    input[5..9].copy_from_slice(right);
    input
}

/// Parent of two accumulator nodes.
pub fn merkle_node(left: &Digest4, right: &Digest4) -> Digest4 {
    hash12(node_input(left, right))
}

fn keyed_input(dom: u64, epoch: u64, base: &SlashSecret) -> [Fp; 12] {
    let mut input = [Fp::ZERO; 12];
    input[0] = Fp::new(dom);
    input[1] = Fp::new(epoch);
    input[2..6].copy_from_slice(base);
    input
}

fn deposit_key_input(base: &SlashSecret) -> [Fp; 12] {
    let mut input = [Fp::ZERO; 12];
    input[0] = Fp::new(DOM_DEPOSIT_KEY);
    input[1..5].copy_from_slice(base);
    input
}

/// The public key a deposit is registered under: `Poseidon2(dom, base)`.
pub fn deposit_key(base: &SlashSecret) -> Digest4 {
    hash12(deposit_key_input(base))
}

/// The nullifier a state with this secret shows at `epoch`.
pub fn nullifier_at(base: &SlashSecret, epoch: u64) -> Digest4 {
    hash12(keyed_input(DOM_NULLIFIER, epoch, base))
}

/// The provider's guardrail parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    /// Fast average weight of the new score, `q16`, in `1..2^16`.
    pub alpha_fast: u32,
    /// Slow average weight of the new score, `q16`, in `1..2^16`.
    pub alpha_slow: u32,
    /// A turn is refused unless the new fast average is below this (`<= 2^16`).
    pub tau_fast: u32,
    /// A turn is refused unless the new slow average is below this (`<= 2^16`).
    pub tau_slow: u32,
    /// The revealed tier bit is `1` exactly when the new fast average is at least this.
    pub tier_cut: u32,
    /// Largest admissible `spend_total` (`< 2^40`).
    pub spend_cap: u64,
}

impl Policy {
    pub fn is_well_formed(&self) -> bool {
        let alpha = |a: u32| a >= 1 && u64::from(a) < SCORE_BOUND;
        alpha(self.alpha_fast)
            && alpha(self.alpha_slow)
            && u64::from(self.tau_fast) <= SCORE_BOUND
            && u64::from(self.tau_slow) <= SCORE_BOUND
            && u64::from(self.tier_cut) <= SCORE_BOUND
            && self.spend_cap < SPEND_BOUND
    }
}

/// What the provider fixes for one tool call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallTerms {
    /// Risk score of this call, `q16`, below [`SCORE_BOUND`].
    pub score_q16: u32,
    /// Cost of this call, below [`SPEND_BOUND`].
    pub cost: u64,
    /// Index of the capability the call needs, below [`CAP_BITS`].
    pub tool: u8,
}

impl CallTerms {
    fn in_range(&self) -> bool {
        u64::from(self.score_q16) < SCORE_BOUND && self.cost < SPEND_BOUND && usize::from(self.tool) < CAP_BITS
    }
}

/// Why a state has no successor under a policy and call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepError {
    Policy,
    CallRange,
    /// The successor's epoch would reach [`EPOCH_BOUND`].
    EpochExhausted,
    FastThreshold,
    SlowThreshold,
    SpendCap,
    Capability,
}

/// An agent's private state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentState {
    pub epoch: u64,
    pub spend_total: u64,
    pub ewma_fast_q16: u32,
    pub ewma_slow_q16: u32,
    pub cap_mask: u32,
    pub slash_secret_base: SlashSecret,
    pub salt: [Fp; 2],
}

/// `((2^16 - alpha) * ewma + alpha * score) >> 16` and the discarded low 16 bits.
fn ewma_step(alpha: u32, ewma: u32, score: u32) -> (u64, u64) {
    let acc = (SCORE_BOUND - u64::from(alpha)) * u64::from(ewma) + u64::from(alpha) * u64::from(score);
    (acc >> 16, acc & (SCORE_BOUND - 1))
}

impl AgentState {
    /// A fresh state: zero counters, the granted capabilities, a random secret and salt.
    pub fn genesis(cap_mask: u32, rng: &mut XofRng) -> Self {
        Self {
            epoch: 0,
            spend_total: 0,
            ewma_fast_q16: 0,
            ewma_slow_q16: 0,
            cap_mask,
            slash_secret_base: core::array::from_fn(|_| rng.fp()),
            salt: core::array::from_fn(|_| rng.fp()),
        }
    }

    fn commitment_input(&self) -> [Fp; 12] {
        let mut input = [Fp::ZERO; 12];
        input[0] = Fp::new(DOM_STATE);
        input[1] = Fp::new(self.epoch);
        input[2] = Fp::new(self.spend_total);
        input[3] = Fp::new(u64::from(self.ewma_fast_q16));
        input[4] = Fp::new(u64::from(self.ewma_slow_q16));
        input[5] = Fp::new(u64::from(self.cap_mask));
        input[6..10].copy_from_slice(&self.slash_secret_base);
        input[10..12].copy_from_slice(&self.salt);
        input
    }

    /// The salted commitment the accumulator stores.
    pub fn commitment(&self) -> Digest4 {
        hash12(self.commitment_input())
    }

    /// The nullifier this state shows when it is used.
    pub fn nullifier(&self) -> Digest4 {
        nullifier_at(&self.slash_secret_base, self.epoch)
    }

    fn slope(&self) -> Ext5 {
        let mut state = [Fp::ZERO; 16];
        state[..12].copy_from_slice(&keyed_input(DOM_SLOPE, self.epoch, &self.slash_secret_base));
        poseidon2_permute(&mut state);
        Ext5(core::array::from_fn(|i| state[i]))
    }

    /// One point on the slash line over the full extension field.
    pub fn slash_tag(&self, x: Ext5) -> Ext5 {
        let [a, b, c, d] = self.slash_secret_base;
        Ext5([a, b, c, d, Fp::ZERO]) + self.slope() * x
    }

    pub fn deposit_key(&self) -> Digest4 {
        deposit_key(&self.slash_secret_base)
    }

    /// The successor state under `policy` and `terms`, re-blinded with `salt`.
    pub fn step(&self, policy: &Policy, terms: &CallTerms, salt: [Fp; 2]) -> Result<Self, StepError> {
        if !policy.is_well_formed() {
            return Err(StepError::Policy);
        }
        if !terms.in_range() {
            return Err(StepError::CallRange);
        }
        if self.epoch + 1 >= EPOCH_BOUND {
            return Err(StepError::EpochExhausted);
        }
        let (fast, _) = ewma_step(policy.alpha_fast, self.ewma_fast_q16, terms.score_q16);
        let (slow, _) = ewma_step(policy.alpha_slow, self.ewma_slow_q16, terms.score_q16);
        if fast >= u64::from(policy.tau_fast) {
            return Err(StepError::FastThreshold);
        }
        if slow >= u64::from(policy.tau_slow) {
            return Err(StepError::SlowThreshold);
        }
        let spend_total = self.spend_total + terms.cost;
        if spend_total > policy.spend_cap {
            return Err(StepError::SpendCap);
        }
        if self.cap_mask >> terms.tool & 1 == 0 {
            return Err(StepError::Capability);
        }
        Ok(Self {
            epoch: self.epoch + 1,
            spend_total,
            ewma_fast_q16: fast as u32,
            ewma_slow_q16: slow as u32,
            cap_mask: self.cap_mask,
            slash_secret_base: self.slash_secret_base,
            salt,
        })
    }
}

/// The tier bit a successor reveals.
pub fn tier_of(policy: &Policy, ewma_fast_q16: u32) -> u8 {
    u8::from(ewma_fast_q16 >= policy.tier_cut)
}

/// The secret behind two slash tags of one state: the intercept of the line through
/// `(x1, tag1)` and `(x2, tag2)`. `None` when the challenges coincide.
pub fn extract_slash_secret(x1: Ext5, tag1: &Ext5, x2: Ext5, tag2: &Ext5) -> Option<SlashSecret> {
    if x1 == x2 {
        return None;
    }
    let inv = (x2 - x1).inverse();
    let [a, b, c, d, pad] = ((*tag1 * x2 - *tag2 * x1) * inv).0;
    (pad == Fp::ZERO).then_some([a, b, c, d])
}

/// Authentication path of an accumulator leaf.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath {
    pub index: u64,
    pub siblings: [Digest4; TREE_DEPTH],
}

impl MerklePath {
    /// The root this path gives `leaf`.
    pub fn root(&self, leaf: &Digest4) -> Digest4 {
        let mut cur = *leaf;
        for (z, sib) in self.siblings.iter().enumerate() {
            cur = if self.index >> z & 1 == 0 { merkle_node(&cur, sib) } else { merkle_node(sib, &cur) };
        }
        cur
    }
}

/// Append-only Merkle tree of state commitments, depth [`TREE_DEPTH`], empty leaves all zero.
pub struct Accumulator {
    levels: Vec<Vec<Digest4>>,
    empty: [Digest4; TREE_DEPTH + 1],
}

impl Default for Accumulator {
    fn default() -> Self {
        Self::new()
    }
}

impl Accumulator {
    pub fn new() -> Self {
        let mut empty = [[Fp::ZERO; 4]; TREE_DEPTH + 1];
        for z in 0..TREE_DEPTH {
            empty[z + 1] = merkle_node(&empty[z], &empty[z]);
        }
        Self { levels: vec![Vec::new(); TREE_DEPTH + 1], empty }
    }

    pub fn len(&self) -> u64 {
        self.levels[0].len() as u64
    }

    pub fn is_empty(&self) -> bool {
        self.levels[0].is_empty()
    }

    fn at(&self, level: usize, index: usize) -> Digest4 {
        self.levels[level].get(index).copied().unwrap_or(self.empty[level])
    }

    /// Append a commitment and return its leaf index, or `None` when the tree is full.
    pub fn append(&mut self, leaf: Digest4) -> Option<u64> {
        let index = self.levels[0].len();
        if index >> TREE_DEPTH != 0 {
            return None;
        }
        self.levels[0].push(leaf);
        let mut i = index;
        for z in 0..TREE_DEPTH {
            let parent = merkle_node(&self.at(z, i & !1), &self.at(z, i | 1));
            i >>= 1;
            if i < self.levels[z + 1].len() {
                self.levels[z + 1][i] = parent;
            } else {
                self.levels[z + 1].push(parent);
            }
        }
        Some(index as u64)
    }

    pub fn root(&self) -> Digest4 {
        self.at(TREE_DEPTH, 0)
    }

    pub fn path(&self, index: u64) -> Option<MerklePath> {
        if index >= self.len() {
            return None;
        }
        let siblings = core::array::from_fn(|z| self.at(z, (index as usize >> z) ^ 1));
        Some(MerklePath { index, siblings })
    }
}

/// An accumulator root the notary signed, with the number of leaves under it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRoot {
    pub root: Digest4,
    pub leaves: u64,
    pub signature: XmssSignature,
}

fn root_message(root: &Digest4, leaves: u64) -> [u8; 32] {
    let mut data = Vec::with_capacity(32 + 4 * Fp::BYTES + 8);
    data.extend_from_slice(b"dsig-agg/guardrail/root/v1");
    for limb in root {
        data.extend_from_slice(&limb.to_bytes());
    }
    data.extend_from_slice(&leaves.to_le_bytes());
    keccak256(&data)
}

impl SignedRoot {
    pub fn verify(&self, notary: &XmssPublicKey) -> bool {
        xmss::verify(notary, &root_message(&self.root, self.leaves), &self.signature)
    }
}

/// The issuer's statement that a commitment is leaf `leaf` of the accumulator at issuer epoch
/// `signed.leaves`: a signed root and the commitment's authentication path under it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssuerToken {
    pub leaf: u64,
    pub signed: SignedRoot,
    pub path: MerklePath,
}

impl IssuerToken {
    /// Whether `notary` signed a root of `signed.leaves` leaves under which `commitment` is
    /// leaf `leaf`.
    pub fn verify(&self, notary: &XmssPublicKey, commitment: &Digest4) -> bool {
        self.path.index == self.leaf
            && self.leaf >> TREE_DEPTH == 0
            && self.leaf < self.signed.leaves
            && self.path.root(commitment) == self.signed.root
            && self.signed.verify(notary)
    }
}

/// The stateful hash-based key that signs accumulator roots, one leaf per signature.
pub struct Notary {
    key: XmssKey,
    next_leaf: u32,
}

impl Notary {
    pub fn new(seed: &SecretKey, tree: u64) -> Self {
        Self { key: XmssKey::generate(seed, tree), next_leaf: 0 }
    }

    pub fn public_key(&self) -> XmssPublicKey {
        self.key.public_key()
    }

    /// Signatures left before the key is exhausted.
    pub fn remaining(&self) -> usize {
        XMSS_LEAVES - self.next_leaf as usize
    }

    /// Sign a root with the next unused one-time key; `None` once all are spent.
    pub fn sign_root(&mut self, root: Digest4, leaves: u64) -> Option<SignedRoot> {
        if self.remaining() == 0 {
            return None;
        }
        let signature = self.key.sign(self.next_leaf, &root_message(&root, leaves));
        self.next_leaf += 1;
        Some(SignedRoot { root, leaves, signature })
    }
}

/// Everything the provider sees of one turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnPublic {
    pub root: Digest4,
    pub nullifier: Digest4,
    pub next_commitment: Digest4,
    pub slash_tag: Ext5,
    pub tier: u8,
    pub terms: CallTerms,
}

/// A turn: its public part and the zero-knowledge proof.
#[derive(Clone, Debug)]
pub struct TurnProof {
    pub public: TurnPublic,
    pub proof: ZkPiopProof,
}

/// A registration: the first commitment, the deposit key and the granted capabilities.
#[derive(Clone, Debug)]
pub struct GenesisProof {
    pub commitment: Digest4,
    pub deposit_key: Digest4,
    pub cap_mask: u32,
    pub proof: ZkPiopProof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    Step(StepError),
    /// The path does not take the state's commitment to the stated root.
    NotInTree,
    /// The state is not a genesis state.
    NotGenesis,
    Witness(WitnessError),
}

#[derive(Debug, PartialEq, Eq)]
pub enum VerifyError {
    Policy,
    PublicRange,
    Proof(ZkVerifyError),
}

/// The nonzero challenge of a call: binds the caller's context bytes and every public value of
/// the turn except the slash tag it parametrizes.
pub fn call_challenge(
    context: &[u8],
    root: &Digest4,
    nullifier: &Digest4,
    next_commitment: &Digest4,
    terms: &CallTerms,
) -> Ext5 {
    let mut t = Transcript::new(b"dsig-agg/guardrail/call/v2");
    t.absorb(b"context", context);
    t.absorb_fp(b"root", root);
    t.absorb_fp(b"nullifier", nullifier);
    t.absorb_fp(b"next", next_commitment);
    t.absorb(b"score", &terms.score_q16.to_le_bytes());
    t.absorb(b"cost", &terms.cost.to_le_bytes());
    t.absorb(b"tool", &[terms.tool]);
    loop {
        let x = t.challenge_ext();
        if x != Ext5::ZERO {
            return x;
        }
    }
}

fn proof_transcript(label: &'static [u8], context: &[u8]) -> Transcript {
    let mut t = Transcript::new(label);
    t.absorb(b"context", context);
    t
}

fn indexed(prefix: &str, i: usize) -> String {
    let mut s = String::with_capacity(prefix.len() + 4);
    s.push_str(prefix);
    s.push('_');
    s.push_str(&i.to_string());
    s
}

use dsig_field::poseidon2::sbox_columns;

/// One row of the permutation table.
#[derive(Clone, Copy, Default)]
struct PermRow {
    input: [Fp; 12],
    cur: Digest4,
    sib: Digest4,
    dir: bool,
}

/// Assign the permutation table: rate inputs, S-box outputs, and (with `merkle`) the path columns.
fn set_perm_table(w: &mut Witness, rows: &[PermRow], merkle: bool) -> Result<(), WitnessError> {
    let names = sbox_columns();
    let inputs: Vec<[Fp; 12]> = rows.iter().map(|r| r.input).collect();
    for (name, col) in names.iter().zip(trace_sbox_columns(&inputs)) {
        w.set("perm", name, col)?;
    }
    for i in 0..12 {
        w.set("perm", &indexed("in", i), rows.iter().map(|r| r.input[i]).collect())?;
    }
    if merkle {
        for j in 0..4 {
            w.set("perm", &indexed("cur", j), rows.iter().map(|r| r.cur[j]).collect())?;
            w.set("perm", &indexed("sib", j), rows.iter().map(|r| r.sib[j]).collect())?;
        }
        w.set("perm", "dir", rows.iter().map(|r| Fp::from(r.dir)).collect())?;
    }
    Ok(())
}

/// A column assignment for a two-row table whose rows are equal.
struct Row<'w, 'd> {
    table: &'static str,
    witness: &'w mut Witness<'d>,
}

impl Row<'_, '_> {
    fn put(&mut self, column: &str, value: Fp) -> Result<(), WitnessError> {
        self.witness.set(self.table, column, vec![value; 2])
    }

    fn limbs(&mut self, prefix: &str, values: &[Fp]) -> Result<(), WitnessError> {
        values.iter().enumerate().try_for_each(|(i, &v)| self.put(&indexed(prefix, i), v))
    }

    /// The low `n` bits of `value`, little-endian.
    fn bits(&mut self, prefix: &str, value: u64, n: usize) -> Result<(), WitnessError> {
        (0..n).try_for_each(|i| self.put(&indexed(prefix, i), Fp::new(value >> i & 1)))
    }
}

fn set_turn_public<'d>(
    policy: &Policy,
    public: &TurnPublic,
    x: Ext5,
    mut put: impl FnMut(&str, Fp) -> Result<(), WitnessError> + 'd,
) -> Result<(), WitnessError> {
    for j in 0..4 {
        put(&indexed("nul", j), public.nullifier[j])?;
        put(&indexed("cnew", j), public.next_commitment[j])?;
        put(&indexed("root", j), public.root[j])?;
    }
    for j in 0..5 {
        put(&indexed("tag", j), public.slash_tag.0[j])?;
        put(&indexed("x", j), x.0[j])?;
    }
    put("score", Fp::new(u64::from(public.terms.score_q16)))?;
    put("cost", Fp::new(public.terms.cost))?;
    put("alpha_f", Fp::new(u64::from(policy.alpha_fast)))?;
    put("alpha_s", Fp::new(u64::from(policy.alpha_slow)))?;
    put("tau_f", Fp::new(u64::from(policy.tau_fast)))?;
    put("tau_s", Fp::new(u64::from(policy.tau_slow)))?;
    put("tier_cut", Fp::new(u64::from(policy.tier_cut)))?;
    put("tier", Fp::new(u64::from(public.tier)))?;
    put("spend_cap", Fp::new(policy.spend_cap))?;
    for k in 0..CAP_BITS {
        put(&indexed("tool", k), Fp::from(k == usize::from(public.terms.tool)))?;
    }
    Ok(())
}

/// Assign every column of the turn descriptor from a state, its claimed successor, a path and
/// the public values. Nothing is checked here: an inconsistent claim gives an assignment the
/// descriptor rejects.
pub fn turn_witness(
    policy: &Policy,
    state: &AgentState,
    next: &AgentState,
    path: &MerklePath,
    public: &TurnPublic,
    x: Ext5,
) -> Result<Witness<'static>, WitnessError> {
    let mut witness = Witness::new(turn_descriptor());
    set_turn_public(policy, public, x, |c, v| witness.set("turn", c, vec![v; 2]))?;
    let commitment = state.commitment();
    let mut row = Row { table: "turn", witness: &mut witness };
    row.put("epoch", Fp::new(state.epoch))?;
    row.put("spend", Fp::new(state.spend_total))?;
    row.put("ef", Fp::new(u64::from(state.ewma_fast_q16)))?;
    row.put("es", Fp::new(u64::from(state.ewma_slow_q16)))?;
    row.put("cap", Fp::new(u64::from(state.cap_mask)))?;
    row.limbs("base", &state.slash_secret_base)?;
    row.limbs("salt", &state.salt)?;
    row.limbs("nsalt", &next.salt)?;
    row.put("ef_n", Fp::new(u64::from(next.ewma_fast_q16)))?;
    row.put("es_n", Fp::new(u64::from(next.ewma_slow_q16)))?;
    row.limbs("cold", &commitment)?;
    row.limbs("slope", &state.slope().0)?;

    let terms = &public.terms;
    let (_, fast_rem) = ewma_step(policy.alpha_fast, state.ewma_fast_q16, terms.score_q16);
    let (_, slow_rem) = ewma_step(policy.alpha_slow, state.ewma_slow_q16, terms.score_q16);
    let (fast, slow) = (u64::from(next.ewma_fast_q16), u64::from(next.ewma_slow_q16));
    row.bits("efb", fast, EWMA_BITS)?;
    row.bits("rfb", fast_rem, EWMA_BITS)?;
    row.bits("gfb", u64::from(policy.tau_fast).wrapping_sub(1 + fast), EWMA_BITS)?;
    row.bits("esb", slow, EWMA_BITS)?;
    row.bits("rsb", slow_rem, EWMA_BITS)?;
    row.bits("gsb", u64::from(policy.tau_slow).wrapping_sub(1 + slow), EWMA_BITS)?;
    row.bits("spb", next.spend_total, SPEND_BITS)?;
    row.bits("slb", policy.spend_cap.wrapping_sub(next.spend_total), SPEND_BITS)?;
    row.bits("cpb", u64::from(state.cap_mask), CAP_BITS)?;
    let cut = u64::from(policy.tier_cut);
    let tier_gap = if public.tier == 1 { fast.wrapping_sub(cut) } else { cut.wrapping_sub(1 + fast) };
    row.bits("trb", tier_gap, EWMA_BITS)?;
    row.bits("epb", next.epoch, EPOCH_BITS)?;

    let mut rows = [PermRow::default(); TURN_PERM_ROWS];
    rows[0].input = state.commitment_input();
    rows[1].input = keyed_input(DOM_NULLIFIER, state.epoch, &state.slash_secret_base);
    rows[2].input = keyed_input(DOM_SLOPE, state.epoch, &state.slash_secret_base);
    rows[3].input = next.commitment_input();
    let mut cur = commitment;
    for (z, sib) in path.siblings.iter().enumerate() {
        let dir = path.index >> z & 1 == 1;
        let (left, right) = if dir { (sib, &cur) } else { (&cur, sib) };
        rows[TURN_IO_ROWS + z] = PermRow { input: node_input(left, right), cur, sib: *sib, dir };
        cur = merkle_node(left, right);
    }
    set_perm_table(&mut witness, &rows, true)?;
    Ok(witness)
}

/// Prove one turn of `state`, whose commitment `path` places under `root`, for the call
/// `(context, terms)`. Returns the proof and the successor state the agent keeps.
///
/// `rng` supplies the successor's salt and the proof's blinding.
pub fn prove_turn(
    policy: &Policy,
    state: &AgentState,
    path: &MerklePath,
    root: &Digest4,
    context: &[u8],
    terms: &CallTerms,
    rng: &mut XofRng,
) -> Result<(TurnProof, AgentState), ProveError> {
    let next = state.step(policy, terms, [rng.fp(), rng.fp()]).map_err(ProveError::Step)?;
    if path.index >> TREE_DEPTH != 0 || path.root(&state.commitment()) != *root {
        return Err(ProveError::NotInTree);
    }
    let nullifier = state.nullifier();
    let next_commitment = next.commitment();
    let x = call_challenge(context, root, &nullifier, &next_commitment, terms);
    let public = TurnPublic {
        root: *root,
        nullifier,
        next_commitment,
        slash_tag: state.slash_tag(x),
        tier: tier_of(policy, next.ewma_fast_q16),
        terms: *terms,
    };
    let witness = turn_witness(policy, state, &next, path, &public, x).map_err(ProveError::Witness)?;
    let mut t = proof_transcript(b"dsig-agg/guardrail/turn/v2", context);
    let (proof, _) = prove_zk(&witness, rng, &mut t).map_err(ProveError::Witness)?;
    Ok((TurnProof { public, proof }, next))
}

/// Check a turn against the policy and the call's context. This does not look at any nullifier
/// set or root history; [`Provider::accept_turn`] does.
pub fn verify_turn(policy: &Policy, turn: &TurnProof, context: &[u8]) -> Result<(), VerifyError> {
    if !policy.is_well_formed() {
        return Err(VerifyError::Policy);
    }
    let public = &turn.public;
    if !public.terms.in_range() || public.tier > 1 {
        return Err(VerifyError::PublicRange);
    }
    let x = call_challenge(context, &public.root, &public.nullifier, &public.next_commitment, &public.terms);
    let mut inputs = PublicInputs::new(turn_descriptor());
    set_turn_public(policy, public, x, |c, v| inputs.set("turn", c, vec![v; 2]))
        .expect("the turn descriptor has every public column");
    let mut t = proof_transcript(b"dsig-agg/guardrail/turn/v2", context);
    verify_zk_closed(&inputs, &turn.proof, &mut t).map_err(VerifyError::Proof)
}

fn set_genesis_public(
    commitment: &Digest4,
    key: &Digest4,
    cap_mask: u32,
    mut put: impl FnMut(&str, Fp) -> Result<(), WitnessError>,
) -> Result<(), WitnessError> {
    for j in 0..4 {
        put(&indexed("c0", j), commitment[j])?;
        put(&indexed("pk", j), key[j])?;
    }
    put("cap", Fp::new(u64::from(cap_mask)))
}

/// Assign every column of the genesis descriptor from `state`. Nothing is checked here.
pub fn genesis_witness(state: &AgentState) -> Result<Witness<'static>, WitnessError> {
    let mut witness = Witness::new(genesis_descriptor());
    set_genesis_public(&state.commitment(), &state.deposit_key(), state.cap_mask, |c, v| witness.set("gen", c, vec![v; 2]))?;
    let mut row = Row { table: "gen", witness: &mut witness };
    row.limbs("base", &state.slash_secret_base)?;
    row.limbs("salt", &state.salt)?;
    let mut rows = [PermRow::default(); 2];
    rows[0].input = state.commitment_input();
    rows[1].input = deposit_key_input(&state.slash_secret_base);
    set_perm_table(&mut witness, &rows, false)?;
    Ok(witness)
}

/// Prove that `state` is a genesis state: zero counters, its capability mask public, and its
/// secret the preimage of its deposit key.
pub fn prove_genesis(state: &AgentState, rng: &mut XofRng) -> Result<GenesisProof, ProveError> {
    if state.epoch != 0 || state.spend_total != 0 || state.ewma_fast_q16 != 0 || state.ewma_slow_q16 != 0 {
        return Err(ProveError::NotGenesis);
    }
    let commitment = state.commitment();
    let key = state.deposit_key();
    let witness = genesis_witness(state).map_err(ProveError::Witness)?;
    let mut t = proof_transcript(b"dsig-agg/guardrail/genesis/v1", b"");
    let (proof, _) = prove_zk(&witness, rng, &mut t).map_err(ProveError::Witness)?;
    Ok(GenesisProof { commitment, deposit_key: key, cap_mask: state.cap_mask, proof })
}

pub fn verify_genesis(genesis: &GenesisProof) -> Result<(), VerifyError> {
    let mut inputs = PublicInputs::new(genesis_descriptor());
    set_genesis_public(&genesis.commitment, &genesis.deposit_key, genesis.cap_mask, |c, v| {
        inputs.set("gen", c, vec![v; 2])
    })
    .expect("the genesis descriptor has every public column");
    let mut t = proof_transcript(b"dsig-agg/guardrail/genesis/v1", b"");
    verify_zk_closed(&inputs, &genesis.proof, &mut t).map_err(VerifyError::Proof)
}

/// A registered deposit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deposit {
    pub amount: u64,
    pub slashed: bool,
}

/// What a double use yields: the extracted secret, the deposit key it opens, and the amount
/// taken (`None` if no live deposit was registered under that key).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlashEvidence {
    pub nullifier: Digest4,
    pub secret: SlashSecret,
    pub deposit_key: Digest4,
    pub slashed: Option<u64>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Reject {
    Verify(VerifyError),
    /// The capability mask is not the one the provider grants.
    Capabilities,
    DepositKeyTaken,
    TreeFull,
    /// The root is not one this provider produced.
    UnknownRoot,
    /// The same turn was submitted again.
    Replay,
    /// Two verified points with the same nullifier gave an invalid secret encoding.
    InconsistentSlashTags,
    /// The state was already used for a different call; its deposit is slashed.
    DoubleSpend(SlashEvidence),
    /// The nullifier belongs to a secret that was slashed.
    Revoked,
}

/// What the agent gets back for an accepted turn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    /// Accumulator index of the successor commitment.
    pub leaf: u64,
    pub tier: u8,
}

struct Spend {
    x: Ext5,
    tag: Ext5,
}

/// The provider: policy, accumulator, notary, nullifier set and deposits.
pub struct Provider {
    policy: Policy,
    accumulator: Accumulator,
    notary: Notary,
    roots: HashMap<Digest4, u64>,
    spent: HashMap<Digest4, Spend>,
    revoked: HashSet<Digest4>,
    deposits: HashMap<Digest4, Deposit>,
    /// The signature on the current root, if one was made since the last append.
    signed: Option<SignedRoot>,
}

impl Provider {
    /// # Panics
    /// If `policy` is not well formed.
    pub fn new(policy: Policy, notary_seed: &SecretKey) -> Self {
        assert!(policy.is_well_formed());
        let accumulator = Accumulator::new();
        let roots = HashMap::from([(accumulator.root(), 0)]);
        Self {
            policy,
            accumulator,
            notary: Notary::new(notary_seed, 0),
            roots,
            spent: HashMap::new(),
            revoked: HashSet::new(),
            deposits: HashMap::new(),
            signed: None,
        }
    }

    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    pub fn notary_key(&self) -> XmssPublicKey {
        self.notary.public_key()
    }

    pub fn root(&self) -> Digest4 {
        self.accumulator.root()
    }

    pub fn path(&self, leaf: u64) -> Option<MerklePath> {
        self.accumulator.path(leaf)
    }

    pub fn deposit(&self, key: &Digest4) -> Option<Deposit> {
        self.deposits.get(key).copied()
    }

    /// Whether turns showing this nullifier are refused because its secret was slashed.
    pub fn is_revoked(&self, nullifier: &Digest4) -> bool {
        self.revoked.contains(nullifier)
    }

    /// One-time notary signatures left.
    pub fn notary_remaining(&self) -> usize {
        self.notary.remaining()
    }

    /// The signed current root. Signs only if the accumulator changed since the last signature;
    /// `None` once the notary key is exhausted.
    pub fn checkpoint(&mut self) -> Option<SignedRoot> {
        if self.signed.is_none() {
            self.signed = self.notary.sign_root(self.accumulator.root(), self.accumulator.len());
        }
        self.signed.clone()
    }

    /// A token for the commitment at `leaf` under the current root. `None` if there is no such
    /// leaf or the notary key is exhausted.
    pub fn issue_token(&mut self, leaf: u64) -> Option<IssuerToken> {
        let path = self.accumulator.path(leaf)?;
        let signed = self.checkpoint()?;
        Some(IssuerToken { leaf, signed, path })
    }

    fn insert(&mut self, commitment: Digest4) -> Result<u64, Reject> {
        let leaf = self.accumulator.append(commitment).ok_or(Reject::TreeFull)?;
        self.signed = None;
        self.roots.insert(self.accumulator.root(), self.accumulator.len());
        Ok(leaf)
    }

    /// Admit a fresh state with capabilities `granted` against a deposit of `amount`.
    pub fn register(&mut self, genesis: &GenesisProof, granted: u32, amount: u64) -> Result<u64, Reject> {
        if genesis.cap_mask != granted {
            return Err(Reject::Capabilities);
        }
        verify_genesis(genesis).map_err(Reject::Verify)?;
        if self.deposits.contains_key(&genesis.deposit_key) {
            return Err(Reject::DepositKeyTaken);
        }
        let leaf = self.insert(genesis.commitment)?;
        self.deposits.insert(genesis.deposit_key, Deposit { amount, slashed: false });
        Ok(leaf)
    }

    fn slash(&mut self, nullifier: Digest4, secret: SlashSecret) -> SlashEvidence {
        let key = deposit_key(&secret);
        let slashed = match self.deposits.get_mut(&key) {
            Some(d) if !d.slashed => {
                d.slashed = true;
                Some(d.amount)
            }
            _ => None,
        };
        if slashed.is_some() {
            // Every reachable state of `secret` comes from genesis (epoch 0) followed by a
            // contiguous chain of accepted turns (`epoch -> epoch + 1`), each recorded in `spent`.
            // Walk only this agent's epochs (`O(agent_epochs)` instead of `O(accumulator.len())`),
            // revoking through the first unspent frontier epoch so `secret` can never advance.
            let max_epochs = self.accumulator.len();
            let mut epoch = 0u64;
            loop {
                let nul = nullifier_at(&secret, epoch);
                self.revoked.insert(nul);
                if !self.spent.contains_key(&nul) || epoch >= max_epochs {
                    break;
                }
                epoch += 1;
            }
        }
        SlashEvidence { nullifier, secret, deposit_key: key, slashed }
    }

    /// Verify a turn for the call `(context, terms)` the provider issued, record its nullifier
    /// and append the successor commitment. A second, different use of a state is refused and
    /// its deposit slashed.
    pub fn accept_turn(&mut self, turn: &TurnProof, context: &[u8], terms: &CallTerms) -> Result<Receipt, Reject> {
        let public = &turn.public;
        if public.terms != *terms {
            return Err(Reject::Verify(VerifyError::PublicRange));
        }
        if !self.roots.contains_key(&public.root) {
            return Err(Reject::UnknownRoot);
        }
        verify_turn(&self.policy, turn, context).map_err(Reject::Verify)?;
        let x = call_challenge(context, &public.root, &public.nullifier, &public.next_commitment, &public.terms);
        if let Some(first) = self.spent.get(&public.nullifier) {
            if first.x == x {
                return Err(Reject::Replay);
            }
            let secret = extract_slash_secret(first.x, &first.tag, x, &public.slash_tag)
                .ok_or(Reject::InconsistentSlashTags)?;
            return Err(Reject::DoubleSpend(self.slash(public.nullifier, secret)));
        }
        if self.revoked.contains(&public.nullifier) {
            return Err(Reject::Revoked);
        }
        let leaf = self.insert(public.next_commitment)?;
        self.spent.insert(public.nullifier, Spend { x, tag: public.slash_tag });
        Ok(Receipt { leaf, tier: public.tier })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_policy() -> Policy {
        Policy { alpha_fast: 26214, alpha_slow: 3277, tau_fast: 39322, tau_slow: 19661, tier_cut: 16384, spend_cap: 500 }
    }

    /// A state at leaf 2 of a five-leaf accumulator, mid-history.
    struct Fixture {
        policy: Policy,
        state: AgentState,
        next: AgentState,
        path: MerklePath,
        public: TurnPublic,
        rng: XofRng,
    }

    const CONTEXT: &[u8] = b"cheat";

    fn fixture() -> Fixture {
        let mut rng = XofRng::from_seed([42; 32]);
        let policy = test_policy();
        let mut state = AgentState::genesis(0b0101, &mut rng);
        (state.epoch, state.spend_total, state.ewma_fast_q16, state.ewma_slow_q16) = (7, 300, 30_000, 12_000);
        let mut acc = Accumulator::new();
        for i in 0..5u64 {
            let leaf = if i == 2 { state.commitment() } else { [Fp::new(i + 1); 4] };
            acc.append(leaf).unwrap();
        }
        let path = acc.path(2).unwrap();
        let terms = CallTerms { score_q16: 40_000, cost: 150, tool: 2 };
        let next = state.step(&policy, &terms, [rng.fp(), rng.fp()]).unwrap();
        let public = TurnPublic {
            root: acc.root(),
            nullifier: state.nullifier(),
            next_commitment: next.commitment(),
            slash_tag: Ext5::ZERO,
            tier: tier_of(&policy, next.ewma_fast_q16),
            terms,
        };
        Fixture { policy, state, next, path, public, rng }
    }

    /// Prove the fixture's claim as a prover that skips every honest check, with the public
    /// values a verifier would recompute, and report whether the verifier accepts.
    fn accepted(mut f: Fixture) -> bool {
        f.public.next_commitment = f.next.commitment();
        let p = &f.public;
        let x = call_challenge(CONTEXT, &p.root, &p.nullifier, &p.next_commitment, &p.terms);
        if f.public.slash_tag == Ext5::ZERO {
            f.public.slash_tag = f.state.slash_tag(x);
        }
        let witness = turn_witness(&f.policy, &f.state, &f.next, &f.path, &f.public, x).unwrap();
        let mut t = proof_transcript(b"dsig-agg/guardrail/turn/v2", CONTEXT);
        let (proof, _) = prove_zk(&witness, &mut f.rng, &mut t).unwrap();
        verify_turn(&f.policy, &TurnProof { public: f.public, proof }, CONTEXT).is_ok()
    }

    #[test]
    fn the_unchecked_prover_is_accepted_on_an_honest_claim() {
        assert!(accepted(fixture()));
    }

    #[test]
    fn overspending_is_rejected() {
        // 300 + 150 = 450 is fine under a cap of 500; a cap of 449 is one short.
        let mut f = fixture();
        f.policy.spend_cap = 449;
        assert!(!accepted(f));
        // Under-reporting the new total to stay under the cap breaks the update.
        let mut f = fixture();
        f.policy.spend_cap = 449;
        f.next.spend_total = 449;
        assert!(!accepted(f));
    }

    #[test]
    fn a_shaved_risk_average_is_rejected() {
        let mut f = fixture();
        f.next.ewma_fast_q16 -= 1;
        assert!(!accepted(f));
        let mut f = fixture();
        f.next.ewma_slow_q16 -= 1;
        assert!(!accepted(f));
        // Thresholds exactly at the honest averages refuse; one above admits.
        let (fast, slow) = (fixture().next.ewma_fast_q16, fixture().next.ewma_slow_q16);
        let mut f = fixture();
        f.policy.tau_fast = fast;
        assert!(!accepted(f));
        let mut f = fixture();
        f.policy.tau_slow = slow;
        assert!(!accepted(f));
        let mut f = fixture();
        (f.policy.tau_fast, f.policy.tau_slow) = (fast + 1, slow + 1);
        assert!(accepted(f));
    }

    #[test]
    fn a_missing_capability_is_rejected() {
        let mut f = fixture();
        f.public.terms.tool = 1;
        assert!(!accepted(f));
        // Claiming a wider mask in the successor changes the committed state.
        let mut f = fixture();
        f.next.cap_mask |= 0b10;
        assert!(!accepted(f));
    }

    #[test]
    fn a_wrong_tier_bit_is_rejected() {
        let mut f = fixture();
        f.public.tier ^= 1;
        assert!(!accepted(f));
    }

    #[test]
    fn a_stalled_or_skipped_epoch_is_rejected() {
        let mut f = fixture();
        f.next.epoch = f.state.epoch;
        assert!(!accepted(f));
        let mut f = fixture();
        f.next.epoch = f.state.epoch + 2;
        assert!(!accepted(f));
    }

    #[test]
    fn an_epoch_at_the_bound_is_rejected() {
        let terms = fixture().public.terms;
        let at = |epoch: u64| {
            let mut f = fixture();
            f.state.epoch = epoch;
            f.next.epoch = epoch + 1;
            f.public.nullifier = f.state.nullifier();
            let mut acc = Accumulator::new();
            acc.append(f.state.commitment()).unwrap();
            f.path = acc.path(0).unwrap();
            f.public.root = acc.root();
            f
        };
        // The successor epoch 2^40 - 1 is the last one; 2^40 has no 40-bit decomposition.
        assert!(accepted(at(EPOCH_BOUND - 2)));
        assert!(!accepted(at(EPOCH_BOUND - 1)));
        let f = at(EPOCH_BOUND - 1);
        assert_eq!(f.state.step(&f.policy, &terms, f.next.salt).map(|_| ()), Err(StepError::EpochExhausted));
        let f = at(EPOCH_BOUND - 2);
        assert_eq!(f.state.step(&f.policy, &terms, f.next.salt).map(|s| s.epoch), Ok(EPOCH_BOUND - 1));
    }

    #[test]
    fn a_swapped_secret_in_the_successor_is_rejected() {
        let mut f = fixture();
        f.next.slash_secret_base[0] += Fp::ONE;
        assert!(!accepted(f));
    }

    #[test]
    fn a_state_outside_the_accumulator_is_rejected() {
        // The state's own path, but a root it does not lead to.
        let mut f = fixture();
        f.public.root[0] += Fp::ONE;
        assert!(!accepted(f));
        // A state that was never appended, with a real leaf's path.
        let mut f = fixture();
        f.state.spend_total = 0;
        f.next.spend_total = 150;
        f.public.nullifier = f.state.nullifier();
        assert!(!accepted(f));
        // A flipped direction bit.
        let mut f = fixture();
        f.path.index ^= 1 << 4;
        assert!(!accepted(f));
    }

    #[test]
    fn a_foreign_nullifier_or_slash_tag_is_rejected() {
        let mut f = fixture();
        f.public.nullifier = nullifier_at(&f.state.slash_secret_base, f.state.epoch + 1);
        assert!(!accepted(f));
        // A tag on a line through a different intercept.
        let mut f = fixture();
        let mut other = f.state.clone();
        other.slash_secret_base[1] += Fp::ONE;
        f.public.slash_tag = other.slash_tag(Ext5::from_u64(3));
        assert!(!accepted(f));
    }

    #[test]
    fn ewma_step_is_the_floor_of_the_weighted_mean() {
        assert_eq!(ewma_step(32768, 0, 65535), (32767, 32768));
        assert_eq!(ewma_step(1, 65535, 0), (65534, 1));
        assert_eq!(ewma_step(65535, 12345, 54321).0, (12345 + 65535 * 54321) >> 16);
    }

    #[test]
    fn accumulator_paths_open_to_the_root() {
        let mut acc = Accumulator::new();
        let leaves: Vec<Digest4> = (1..=5u64).map(|i| [Fp::new(i), Fp::new(i * i), Fp::ONE, Fp::ZERO]).collect();
        for leaf in &leaves {
            acc.append(*leaf).unwrap();
        }
        for (i, leaf) in leaves.iter().enumerate() {
            let path = acc.path(i as u64).unwrap();
            assert_eq!(path.root(leaf), acc.root());
            assert_ne!(path.root(&leaves[(i + 1) % 5]), acc.root());
        }
        assert!(acc.path(5).is_none());
    }

    #[test]
    fn two_tags_give_the_secret_and_one_does_not_determine_it() {
        let mut rng = XofRng::from_seed([7; 32]);
        let state = AgentState::genesis(1, &mut rng);
        let x1 = rng.ext5();
        let mut x2 = x1;
        x2.0[4] += Fp::ONE;
        let (t1, t2) = (state.slash_tag(x1), state.slash_tag(x2));
        assert_eq!(extract_slash_secret(x1, &t1, x2, &t2), Some(state.slash_secret_base));
        assert_eq!(extract_slash_secret(x1, &t1, x1, &t1), None);
        // One point lies on a line through every candidate intercept.
        let other = Ext5([rng.fp(), rng.fp(), rng.fp(), rng.fp(), Fp::ZERO]);
        let slope = (t1 - other) * x1.inverse();
        assert_eq!(other + slope * x1, t1);
    }

    #[test]
    fn slash_work_scales_with_agent_epochs_not_global_accumulator() {
        let mut rng = XofRng::from_seed([88; 32]);
        let mut provider = Provider::new(test_policy(), &[9; 32]);
        let secret = [rng.fp(), rng.fp(), rng.fp(), rng.fp()];
        let key = deposit_key(&secret);
        provider.deposits.insert(key, Deposit { amount: 100, slashed: false });
        // Simulate 4,096 bystander leaves in the global accumulator while this agent only spent epoch 0.
        for i in 0..4096u64 {
            provider.accumulator.append([Fp::new(i + 1), Fp::ONE, Fp::ZERO, Fp::ZERO]).unwrap();
        }
        let nul0 = nullifier_at(&secret, 0);
        provider.spent.insert(nul0, Spend { x: Ext5::ONE, tag: Ext5::ONE });

        let ev = provider.slash(nul0, secret);
        assert_eq!(ev.slashed, Some(100));
        // Only epochs 0 (spent) and 1 (unspent frontier) are revoked — O(agent_epochs), not 4,096.
        assert_eq!(provider.revoked.len(), 2);
        assert!(provider.is_revoked(&nullifier_at(&secret, 0)));
        assert!(provider.is_revoked(&nullifier_at(&secret, 1)));
        assert!(!provider.is_revoked(&nullifier_at(&secret, 2)));
    }
}
