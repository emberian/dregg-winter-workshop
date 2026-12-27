//! A presentation of a credential: the circuit, its witness, the proof its holder makes, and what a receiver checks of it.
//!
//! The browser wallet's prover (`dreggference/web/wallet-ext/prover-wasm`) includes this file beside `holder.rs`. A proof's
//! randomness is `crate::fresh_zk_seed`'s, which each includes its own of: the operating system's here, the job's in the browser.

use std::sync::OnceLock;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{RC12, State, round, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use zeroize::Zeroizing;

use super::holder::{
    BUS_PORT_TAG, HASH_DOMAIN, IssuerRootAttestation, QUAD_NODE_TAG, QuadAuthStep, UNIFORM_CAP_HOPS, UNIFORM_CRED_DEPTH,
    UNIFORM_REG_DEPTH, UNIFORM_VC_ATTRS, UniformBlindVcError, UniformCapRecord, UniformCapRegistry, VC_CAP_TAG, VC_HELD_TAG, VC_HOLD_TAG,
    VC_REG_LEAF_TAG, VC_SCOPE_TAG, bytes32_to_words, held_words, issuer_pk_digest, quad_node_hash, vc_bus_port_commit, vc_held_leaf, vc_hold,
    vc_scope_nullifier, words_to_bytes32,
};
use crate::tab::{PartyId, PqSignature, PqVerifierKey, TabSigner};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};

/// Lean-emitted `SLBC` v2 bytes for `PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2`
/// (`words = 8,268`, `pubIo = 47`, `andRows = 8,337`).
pub const UNIFORM_BLIND_VC_SLBC: &[u8] = include_bytes!("../../../panzk-zkvm/descriptors/uniform_blind_vc_c5_r5_h2.slbc");
/// Number of public `u64` words in [`UniformBlindVcStatement::pub_io`].
pub const UNIFORM_VC_PUB_WORDS: usize = 47;
/// Total 1-block `Keccak-p[1600,12]` slots in the contiguous `SLBC` v2 `UniformRowBlock` bank.
pub const UNIFORM_VC_KECCAK_SLOTS: usize = 5 + UNIFORM_CRED_DEPTH + UNIFORM_CAP_HOPS * (2 + UNIFORM_REG_DEPTH);
/// Exact witness trace length of `uniformBlindVcCircuit 5 5 2`.
pub const UNIFORM_VC_NUM_WORDS: usize = 8_268;
/// Exact total AND-row count (`1,137` flat + `24 * 300` in 1 `UniformRowBlock`) of `uniformBlindVcCircuit 5 5 2`.
pub const UNIFORM_VC_AND_ROWS: usize = 8_337;

const DOM_PRESENT: &[u8] = b"DRGVC/PRESENT/v1";
const CONTEXT_TAG: &[u8] = b"panzk-zkvm/uniform-blind-vc/v1";

/// Absorb `tag || LE(words)` (`<= 135 B`) into one padded `TurboSHAKE256` (`0x1F`) block, write
/// all `13 * 25 = 325` `Keccak-p[1600,12]` state words into `trace[slot_base..slot_base + 325]`,
/// and return the 32-byte digest.
fn fill_keccak_slot(trace: &mut [u64], slot_base: usize, tag: &[u8], words: &[u64]) -> [u64; 4] {
    let mut block = [0u8; 136];
    let mut pos = tag.len();
    block[..pos].copy_from_slice(tag);
    for &w in words {
        block[pos..pos + 8].copy_from_slice(&w.to_le_bytes());
        pos += 8;
    }
    assert!(pos <= 135, "1-block TurboSHAKE256 message exceeded 135 B ({pos})");
    block[pos] ^= HASH_DOMAIN;
    block[135] ^= 0x80;
    let mut st: State = [0u64; 25];
    for i in 0..17 {
        st[i] = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    trace[slot_base..slot_base + 25].copy_from_slice(&st);
    for (r_idx, &rc) in RC12.iter().enumerate() {
        round(&mut st, rc);
        let off = slot_base + (r_idx + 1) * 25;
        trace[off..off + 25].copy_from_slice(&st);
    }
    [st[0], st[1], st[2], st[3]]
}

/// Exact 64-bit carry word `c` of `a + b + cin` matching `Dsig.Compiler.SlabDsl.carryRow`.
fn carry_word(a: u64, b: u64, cin: bool) -> u64 {
    let mut c = 0u64;
    let mut carry = u64::from(cin);
    for i in 0..64 {
        let ai = (a >> i) & 1;
        let bi = (b >> i) & 1;
        let out = (ai & bi) | (carry & (ai ^ bi));
        c |= out << i;
        carry = out;
    }
    c
}

/// Optional salted `DRGLINK/BUS/v1` multi-ZKP bus-port link witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformBusLink {
    pub bus_schema: u64,
    pub bus_salt: [u8; 32],
}

/// Complete holder witness for [`UniformBlindVcCircuit`] (redacted `Debug` omits private attributes & blinds).
#[derive(Clone)]
pub struct UniformBlindVcWitness {
    pub schema_id: u64,
    pub issuer_epoch: u64,
    pub issuer_pk_digest: [u8; 32],
    pub attrs: [u64; UNIFORM_VC_ATTRS],
    pub holder_blind: [u64; 3],
    pub cred_leaf_idx: u64,
    pub cred_path: Vec<QuadAuthStep>,
    pub cred_root: [u8; 32],
    pub disclose_mask: u64,
    pub range_lo: u64,
    pub range_hi: u64,
    /// `Some(scope)` for deterministic scope pseudonym; `None` for unlinkable fresh mode.
    pub scope: Option<[u8; 32]>,
    pub root_cap: UniformCapRecord,
    pub cap_hops: Vec<UniformCapRecord>,
    pub bus_link: Option<UniformBusLink>,
}

impl core::fmt::Debug for UniformBlindVcWitness {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("UniformBlindVcWitness")
            .field("schema_id", &self.schema_id)
            .field("issuer_epoch", &self.issuer_epoch)
            .field("disclose_mask", &self.disclose_mask)
            .field("range_lo", &self.range_lo)
            .field("range_hi", &self.range_hi)
            .field("attrs", &"<redacted>")
            .field("holder_blind", &"<redacted>")
            .field("bus_link", &self.bus_link.as_ref().map(|_| "<redacted>"))
            .finish()
    }
}

/// Canonical `47`-word public statement matching Lean `UniformBlindVcPubWires`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformBlindVcStatement {
    pub cred_root: [u8; 32],
    pub issuer_pk_digest: [u8; 32],
    pub schema_id: u64,
    pub issuer_epoch: u64,
    pub disclose_mask: u64,
    pub disclosed_attrs: [u64; UNIFORM_VC_ATTRS],
    pub range_lo: u64,
    pub range_hi: u64,
    pub scope: [u8; 32],
    pub scope_tag: [u8; 32],
    pub cap_root_digest: [u8; 32],
    pub reg_root: [u8; 32],
    pub leaf_holder: PartyId,
    pub eff_offset: u64,
    pub eff_budget: u64,
    pub eff_expiry: u64,
    pub eff_ops: u64,
    pub bus_port_commit: [u8; 32],
}

impl UniformBlindVcStatement {
    /// Exact 47 `u64` words in `UniformBlindVcPubWires.toPubIo` order.
    pub fn pub_io(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(UNIFORM_VC_PUB_WORDS);
        out.extend_from_slice(&bytes32_to_words(&self.cred_root));
        out.extend_from_slice(&bytes32_to_words(&self.issuer_pk_digest));
        out.push(self.schema_id);
        out.push(self.issuer_epoch);
        out.push(self.disclose_mask);
        out.extend_from_slice(&self.disclosed_attrs);
        out.push(self.range_lo);
        out.push(self.range_hi);
        out.extend_from_slice(&bytes32_to_words(&self.scope));
        out.extend_from_slice(&bytes32_to_words(&self.scope_tag));
        out.extend_from_slice(&bytes32_to_words(&self.cap_root_digest));
        out.extend_from_slice(&bytes32_to_words(&self.reg_root));
        out.extend_from_slice(&bytes32_to_words(&self.leaf_holder));
        out.push(self.eff_offset);
        out.push(self.eff_budget);
        out.push(self.eff_expiry);
        out.push(self.eff_ops);
        out.extend_from_slice(&bytes32_to_words(&self.bus_port_commit));
        debug_assert_eq!(out.len(), UNIFORM_VC_PUB_WORDS);
        out
    }

    fn signing_digest(&self, context: &[u8]) -> [u8; 32] {
        let io = self.pub_io();
        let mut msg = Vec::with_capacity(DOM_PRESENT.len() + 8 + context.len() + 8 * io.len());
        msg.extend_from_slice(DOM_PRESENT);
        msg.extend_from_slice(&(context.len() as u64).to_le_bytes());
        msg.extend_from_slice(context);
        for w in io {
            msg.extend_from_slice(&w.to_le_bytes());
        }
        let mut out = [0u8; 32];
        turboshake256(&msg, HASH_DOMAIN, &mut out);
        out
    }
}

/// Complete post-quantum zero-knowledge `UniformBlindVC` + `CapFold` presentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniformBlindVcPresentation {
    pub profile: BinZkProfile,
    pub statement: UniformBlindVcStatement,
    pub proof: SlabCircuitProof,
    pub issuer_attestation: IssuerRootAttestation,
    pub holder_vk: PqVerifierKey,
    pub holder_signature: PqSignature,
}

impl UniformBlindVcPresentation {
    /// Exact zero-knowledge proof byte length (`UniformPlan` `run_hidden` opening + coprocessors).
    pub fn zk_proof_bytes(&self) -> usize {
        self.proof.byte_len()
    }
}

/// Post-quantum zero-knowledge `UniformBlindVC` presentation whose slab proof is over
/// `BinExt192` (`Common128`, `CanopyPaths`), matching the `TransparentMachine` hiding child
/// `sem_vm/verifier/credential/verifier.desc` (`SolanaSquaredCredentialLeg`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniformBlindVcMachinePresentation {
    pub statement: UniformBlindVcStatement,
    pub proof: SlabCircuitProof<dsig_binfield::BinExt192>,
    pub issuer_attestation: IssuerRootAttestation,
    pub holder_vk: PqVerifierKey,
    pub holder_signature: PqSignature,
}

impl UniformBlindVcMachinePresentation {
    pub fn zk_proof_bytes(&self) -> usize {
        self.proof.to_wire_bytes().len()
    }
}

fn proof_context(context: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(CONTEXT_TAG.len() + context.len());
    out.extend_from_slice(CONTEXT_TAG);
    out.extend_from_slice(context);
    out
}

/// Verifier-owned credential accumulator freshness requirement (`H1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IssuerFreshnessPolicy {
    /// Pin the exact expected credential accumulator root and minimum accepted issuer epoch.
    ExactCredRoot {
        expected_cred_root: [u8; 32],
        min_issuer_epoch: u64,
    },
    /// Accept any issuer-signed credential root with `issuer_epoch >= min_issuer_epoch`.
    MinIssuerEpoch(u64),
}

/// Verifier-owned security & freshness policy for [`UniformBlindVcCircuit::verify_at_context`] (`H1`, `H2`).
///
/// Expiry semantics (`H2`): a presentation is valid at `current_slot` iff
/// `current_slot <= statement.eff_expiry` (`eff_expiry == 0` expires immediately after slot `0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerificationPolicy<'a> {
    pub expected_issuer_vk: &'a PqVerifierKey,
    pub freshness: IssuerFreshnessPolicy,
    pub expected_cap_root_digest: &'a [u8; 32],
    pub expected_reg_root: &'a [u8; 32],
    pub current_slot: u64,
    pub context: &'a [u8],
    pub expected_profile: BinZkProfile,
}

static PARSED_UNIFORM_BLIND_VC_SLBC: OnceLock<Result<LoadedSlabCircuit, SlabCircuitError>> = OnceLock::new();

/// Prover and verifier for Lean's `PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2`.
#[derive(Clone)]
pub struct UniformBlindVcCircuit {
    circuit: LoadedSlabCircuit,
}

impl UniformBlindVcCircuit {
    /// Load and validate the pinned Lean-emitted `SLBC` v2 circuit (cached across instances).
    pub fn load() -> Result<Self, UniformBlindVcError> {
        let circuit = PARSED_UNIFORM_BLIND_VC_SLBC
            .get_or_init(|| LoadedSlabCircuit::from_slbc_bytes(UNIFORM_BLIND_VC_SLBC))
            .clone()
            .map_err(UniformBlindVcError::Circuit)?;
        if circuit.num_words() != UNIFORM_VC_NUM_WORDS {
            return Err(UniformBlindVcError::Descriptor("unexpected word count in uniform_blind_vc SLBC"));
        }
        if circuit.pub_io_len() != UNIFORM_VC_PUB_WORDS {
            return Err(UniformBlindVcError::Descriptor("unexpected pubIo length in uniform_blind_vc SLBC"));
        }
        Ok(Self { circuit })
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    /// Assemble the canonical 47-word public statement and sequential 8,268-word `SlabM` witness
    /// trace (zero hardcoded offsets!).
    pub fn witness(
        &self,
        wit: &UniformBlindVcWitness,
        registry: &UniformCapRegistry,
    ) -> Result<(Vec<u64>, UniformBlindVcStatement), UniformBlindVcError> {
        if wit.cred_path.len() != UNIFORM_CRED_DEPTH || wit.cred_leaf_idx >= (1u64 << (2 * UNIFORM_CRED_DEPTH)) {
            return Err(UniformBlindVcError::InvalidLeafIndex);
        }
        if wit.attrs[0] < wit.range_lo || wit.attrs[0] > wit.range_hi {
            return Err(UniformBlindVcError::RangeViolated);
        }
        if wit.cap_hops.len() > UNIFORM_CAP_HOPS {
            return Err(UniformBlindVcError::ChainTooLong);
        }
        if !wit.root_cap.is_valid_interval() {
            return Err(UniformBlindVcError::IntervalOverflow);
        }

        // Validate delegation chain + registry admission.
        let mut hop_slots: Vec<(usize, Vec<QuadAuthStep>)> = Vec::with_capacity(wit.cap_hops.len());
        let mut cur_cap = wit.root_cap;
        for (i, hop) in wit.cap_hops.iter().enumerate() {
            if !hop.is_valid_interval() {
                return Err(UniformBlindVcError::IntervalOverflow);
            }
            if hop.parent != cur_cap.cap_id() {
                return Err(UniformBlindVcError::BrokenLink(i));
            }
            if !hop.attenuates(&cur_cap) {
                return Err(UniformBlindVcError::NotAttenuation(i));
            }
            let (slot, revoked) = registry.slot_of(hop).ok_or(UniformBlindVcError::NotRegistered(i))?;
            if revoked {
                return Err(UniformBlindVcError::Revoked(i));
            }
            hop_slots.push((slot, registry.path(slot)?));
            cur_cap = *hop;
        }
        let leaf_cap = cur_cap;

        let hold = vc_hold(&wit.holder_blind);
        let attr_leaf = vc_held_leaf(wit.schema_id, wit.issuer_epoch, &wit.issuer_pk_digest, &wit.attrs, &hold);
        let disclosed_attrs: [u64; UNIFORM_VC_ATTRS] = core::array::from_fn(|i| {
            if ((wit.disclose_mask >> i) & 1) == 1 { wit.attrs[i] } else { 0 }
        });
        let (has_scope, scope, scope_tag) = match wit.scope {
            Some(sc) => (true, sc, vc_scope_nullifier(wit.schema_id, &wit.holder_blind, &sc)),
            None => (false, [0u8; 32], [0u8; 32]),
        };
        let (has_bus, bus_schema, bus_salt, bus_port_commit) = match wit.bus_link {
            Some(bl) => (
                true,
                bl.bus_schema,
                bl.bus_salt,
                vc_bus_port_commit(
                    bl.bus_schema,
                    &attr_leaf,
                    &leaf_cap.holder,
                    leaf_cap.budget,
                    leaf_cap.ops,
                    &bl.bus_salt,
                ),
            ),
            None => (false, 0u64, [0u8; 32], [0u8; 32]),
        };

        let statement = UniformBlindVcStatement {
            cred_root: wit.cred_root,
            issuer_pk_digest: wit.issuer_pk_digest,
            schema_id: wit.schema_id,
            issuer_epoch: wit.issuer_epoch,
            disclose_mask: wit.disclose_mask,
            disclosed_attrs,
            range_lo: wit.range_lo,
            range_hi: wit.range_hi,
            scope,
            scope_tag,
            cap_root_digest: wit.root_cap.cap_id(),
            reg_root: registry.root(),
            leaf_holder: leaf_cap.holder,
            eff_offset: leaf_cap.offset,
            eff_budget: leaf_cap.budget,
            eff_expiry: leaf_cap.expiry,
            eff_ops: leaf_cap.ops,
            bus_port_commit,
        };

        // Sequential SlabM cursor matching `PanZk.Authmesh.UniformBlindVc.uniformBlindVcM` (`SLBC` v2):
        //   [0..47]                              47 public IO words
        //   [47 .. 47 + 24 * 325]                contiguous UniformRowBlock Keccak bank (24 slots, the last of them what the issuer has of the blinding factor)
        //   [47 + 24 * 325 .. 8268]              private witness, Merkle selectors/siblings, CapFold state
        let mut w = Vec::with_capacity(UNIFORM_VC_NUM_WORDS);
        let pub_io = statement.pub_io();
        w.extend_from_slice(&pub_io);
        let keccak_base = w.len();
        w.resize(keccak_base + UNIFORM_VC_KECCAK_SLOTS * 325, 0u64);

        // 1. Blinded attribute leaf (slot 0) + 4-ary credential accumulator climb (slots 1..1+dCred).
        w.extend_from_slice(&wit.attrs);
        w.extend_from_slice(&wit.holder_blind);
        w.push(wit.cred_leaf_idx);
        let _ = fill_keccak_slot(&mut w, keccak_base + (UNIFORM_VC_KECCAK_SLOTS - 1) * 325, VC_HOLD_TAG, &wit.holder_blind);
        let attr_msg = held_words(wit.schema_id, wit.issuer_epoch, &wit.issuer_pk_digest, &wit.attrs, &hold);
        let attr_leaf_w = fill_keccak_slot(&mut w, keccak_base, VC_HELD_TAG, &attr_msg);
        debug_assert_eq!(words_to_bytes32(&attr_leaf_w), attr_leaf);

        let push_quad_steps = |trace: &mut Vec<u64>, start_slot: usize, steps: &[QuadAuthStep]| {
            for (t, st) in steps.iter().enumerate() {
                for m in 0..4u8 {
                    trace.push(if m == st.pos { u64::MAX } else { 0 });
                }
                let mut node_words = [0u64; 16];
                for c in 0..4 {
                    let cw = bytes32_to_words(&st.children[c]);
                    trace.extend_from_slice(&cw);
                    node_words[4 * c..4 * c + 4].copy_from_slice(&cw);
                }
                let _ = fill_keccak_slot(trace, keccak_base + (start_slot + t) * 325, QUAD_NODE_TAG, &node_words);
            }
        };
        push_quad_steps(&mut w, 1, &wit.cred_path);

        // 2. Selective attribute disclosure masks (6 words) + range-check carry words (2 words).
        for i in 0..UNIFORM_VC_ATTRS {
            w.push(if ((wit.disclose_mask >> i) & 1) == 1 { u64::MAX } else { 0 });
        }
        w.push(carry_word(wit.attrs[0], !wit.range_lo, true));
        w.push(carry_word(wit.range_hi, !wit.attrs[0], true));

        // 3. Optional scope pseudonym (slot 1 + dCred).
        w.push(if has_scope { u64::MAX } else { 0 });
        let sc_w = bytes32_to_words(&scope);
        let mut sc_msg = [0u64; 8];
        sc_msg[0] = wit.schema_id;
        sc_msg[1..4].copy_from_slice(&wit.holder_blind);
        sc_msg[4..8].copy_from_slice(&sc_w);
        let _ = fill_keccak_slot(&mut w, keccak_base + (1 + UNIFORM_CRED_DEPTH) * 325, VC_SCOPE_TAG, &sc_msg);

        // 4. Root capability (slot 2 + dCred) + `UNIFORM_CAP_HOPS` masked zero-hop-leak CapFold hops.
        let root_words = wit.root_cap.words();
        w.extend_from_slice(&root_words);
        let mut cur_id_w = fill_keccak_slot(
            &mut w,
            keccak_base + (2 + UNIFORM_CRED_DEPTH) * 325,
            VC_CAP_TAG,
            &root_words,
        );
        let mut cur_rec = wit.root_cap;
        let mut cur_rec_w = root_words;

        for hop_i in 0..UNIFORM_CAP_HOPS {
            let hop_slot = 3 + UNIFORM_CRED_DEPTH + hop_i * (2 + UNIFORM_REG_DEPTH);
            let active = hop_i < wit.cap_hops.len();
            w.push(if active { u64::MAX } else { 0 });
            let g = if active {
                wit.cap_hops[hop_i]
            } else {
                UniformCapRecord {
                    parent: words_to_bytes32(&cur_id_w),
                    holder: cur_rec.holder,
                    offset: cur_rec.offset,
                    budget: cur_rec.budget,
                    expiry: cur_rec.expiry,
                    ops: cur_rec.ops,
                    salt: [0, 0],
                }
            };
            let g_w = g.words();
            w.extend_from_slice(&g_w);
            let sb = cur_rec.budget.checked_sub(g.budget).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            let so = g.offset.checked_sub(cur_rec.offset).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            let c_end = g.offset.checked_add(g.budget).ok_or(UniformBlindVcError::IntervalOverflow)?;
            let p_end = cur_rec.offset.checked_add(cur_rec.budget).ok_or(UniformBlindVcError::IntervalOverflow)?;
            let sl = p_end.checked_sub(c_end).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            let sx = cur_rec.expiry.checked_sub(g.expiry).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            w.extend_from_slice(&[sb, so, c_end, p_end, sl, sx]);

            let g_id_w = fill_keccak_slot(&mut w, keccak_base + hop_slot * 325, VC_CAP_TAG, &g_w);
            let slot_u64 = if active { hop_slots[hop_i].0 as u64 } else { 0 };
            w.push(slot_u64);
            w.push(0); // flag = 0 (unrevoked)
            let reg_leaf_w = fill_keccak_slot(
                &mut w,
                keccak_base + (hop_slot + 1) * 325,
                VC_REG_LEAF_TAG,
                &[slot_u64, g_id_w[0], g_id_w[1], g_id_w[2], g_id_w[3], 0],
            );
            if active {
                push_quad_steps(&mut w, hop_slot + 2, &hop_slots[hop_i].1);
            } else {
                let mut cur_node = words_to_bytes32(&reg_leaf_w);
                let mut dummy = Vec::with_capacity(UNIFORM_REG_DEPTH);
                for _ in 0..UNIFORM_REG_DEPTH {
                    let children = [cur_node, [0u8; 32], [0u8; 32], [0u8; 32]];
                    cur_node = quad_node_hash(&children[0], &children[1], &children[2], &children[3]);
                    dummy.push(QuadAuthStep { pos: 0, children });
                }
                push_quad_steps(&mut w, hop_slot + 2, &dummy);
            }
            if active {
                cur_rec = g;
                cur_rec_w = g_w;
                cur_id_w = g_id_w;
            }
            w.extend_from_slice(&cur_rec_w);
            w.extend_from_slice(&cur_id_w);
        }

        // 5. Optional salted `DRGLINK/BUS/v1` multi-ZKP bus port (the last slot but one).
        let bus_slot = 3 + UNIFORM_CRED_DEPTH + UNIFORM_CAP_HOPS * (2 + UNIFORM_REG_DEPTH);
        w.push(if has_bus { u64::MAX } else { 0 });
        w.push(bus_schema);
        let bus_salt_w = bytes32_to_words(&bus_salt);
        w.extend_from_slice(&bus_salt_w);
        let mut bus_msg = [0u64; 15];
        bus_msg[0] = bus_schema;
        bus_msg[1..5].copy_from_slice(&attr_leaf_w);
        bus_msg[5..9].copy_from_slice(&bytes32_to_words(&statement.leaf_holder));
        bus_msg[9] = statement.eff_budget;
        bus_msg[10] = statement.eff_ops;
        bus_msg[11..15].copy_from_slice(&bus_salt_w);
        let _ = fill_keccak_slot(&mut w, keccak_base + bus_slot * 325, BUS_PORT_TAG, &bus_msg);

        debug_assert_eq!(w.len(), UNIFORM_VC_NUM_WORDS);
        Ok((w, statement))
    }

    /// Check all Lean-emitted AND constraints and public I/O directly without building a proof.
    pub fn check(&self, statement: &UniformBlindVcStatement, witness: &[u64]) -> Result<(), UniformBlindVcError> {
        self.circuit.check_witness(&statement.pub_io(), witness).map_err(UniformBlindVcError::Circuit)
    }

    /// Context bytes for the registered credential child of TransparentMachine.
    pub fn machine_context(binding: &[u8; 32]) -> Vec<u8> {
        proof_context(binding)
    }

    /// Prove the credential circuit for the recursive verifier. This is the
    /// slab alone. A receiver of a presentation must also authenticate the
    /// holder, issuer and current roots under its own verification policy.
    pub fn prove_machine_slab(
        &self,
        wit: &UniformBlindVcWitness,
        registry: &UniformCapRegistry,
        binding: &[u8; 32],
        seed: [u8; 32],
    ) -> Result<(UniformBlindVcStatement, SlabCircuitProof<dsig_binfield::BinExt192>), UniformBlindVcError> {
        let (witness, statement) = self.witness(wit, registry)?;
        let witness = Zeroizing::new(witness);
        let fresh = crate::fresh_zk_seed(b"panzk-zkvm/uniform_blind_vc/machine/v1", seed)
            .map_err(|_| UniformBlindVcError::Descriptor("credential proof entropy unavailable"))?;
        let context = Self::machine_context(binding);
        let mut rng = XofRng::bound(fresh, b"uniform-blind-vc/machine/v1", &[&context], &[&witness]);
        let proof = dsig_slab::slab_circuit::machine::prove(&self.circuit, &statement.pub_io(), &witness, &context, &mut rng)
            .map_err(UniformBlindVcError::Circuit)?;
        Ok((statement, proof))
    }

    /// Prove in zero knowledge under `Common128` (`CanopyPaths`, `BinExt192`) for recursive
    /// `TransparentMachine` verification (`verifier/credential/verifier.desc`), binding the slab
    /// proof to `Self::machine_context(binding)` and signing `(context, statement)` with `holder`.
    #[allow(clippy::too_many_arguments)]
    pub fn present_machine(
        &self,
        wit: &UniformBlindVcWitness,
        registry: &UniformCapRegistry,
        issuer_attestation: IssuerRootAttestation,
        holder: &mut TabSigner,
        context: &[u8],
        binding: &[u8; 32],
        seed: [u8; 32],
    ) -> Result<UniformBlindVcMachinePresentation, UniformBlindVcError> {
        let (statement, proof) = self.prove_machine_slab(wit, registry, binding, seed)?;
        let holder_vk = holder.verifier_key();
        if holder_vk.party_id() != statement.leaf_holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        let holder_signature =
            holder.sign(DOM_PRESENT, &statement.signing_digest(context)).map_err(UniformBlindVcError::Signing)?;
        Ok(UniformBlindVcMachinePresentation {
            statement,
            proof,
            issuer_attestation,
            holder_vk,
            holder_signature,
        })
    }

    /// Verify a [`UniformBlindVcMachinePresentation`] against a verifier-owned [`VerificationPolicy`]
    /// and 32-byte machine context `binding` (`Common128` `CanopyPaths`).
    pub fn verify_machine_at_context(
        &self,
        pres: &UniformBlindVcMachinePresentation,
        policy: &VerificationPolicy<'_>,
        binding: &[u8; 32],
    ) -> Result<UniformBlindVcStatement, UniformBlindVcError> {
        if policy.expected_profile != BinZkProfile::Common128 {
            return Err(UniformBlindVcError::SnapshotMismatch);
        }
        pres.issuer_attestation.verify(policy.expected_issuer_vk)?;
        let st = &pres.statement;
        if st.issuer_pk_digest != issuer_pk_digest(policy.expected_issuer_vk)
            || st.issuer_epoch != pres.issuer_attestation.issuer_epoch
            || st.cred_root != pres.issuer_attestation.cred_root
        {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        match policy.freshness {
            IssuerFreshnessPolicy::ExactCredRoot {
                expected_cred_root,
                min_issuer_epoch,
            } => {
                if st.issuer_epoch < min_issuer_epoch {
                    return Err(UniformBlindVcError::StaleIssuerEpoch {
                        got: st.issuer_epoch,
                        min_expected: min_issuer_epoch,
                    });
                }
                if st.cred_root != expected_cred_root {
                    return Err(UniformBlindVcError::CredRootMismatch);
                }
            }
            IssuerFreshnessPolicy::MinIssuerEpoch(min_issuer_epoch) => {
                if st.issuer_epoch < min_issuer_epoch {
                    return Err(UniformBlindVcError::StaleIssuerEpoch {
                        got: st.issuer_epoch,
                        min_expected: min_issuer_epoch,
                    });
                }
            }
        }
        if policy.current_slot > st.eff_expiry {
            return Err(UniformBlindVcError::CapabilityExpired {
                current_slot: policy.current_slot,
                eff_expiry: st.eff_expiry,
            });
        }
        if st.cap_root_digest != *policy.expected_cap_root_digest || st.reg_root != *policy.expected_reg_root {
            return Err(UniformBlindVcError::SnapshotMismatch);
        }
        if pres.holder_vk.party_id() != st.leaf_holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        if !pres.holder_vk.verify(DOM_PRESENT, &st.signing_digest(policy.context), &pres.holder_signature) {
            return Err(UniformBlindVcError::BadHolderSignature);
        }
        dsig_slab::slab_circuit::machine::record(
            &self.circuit,
            &st.pub_io(),
            &Self::machine_context(binding),
            &pres.proof,
        )
        .map_err(UniformBlindVcError::Circuit)?;
        Ok(*st)
    }

    /// Prove in zero knowledge under `run_hidden` + `ZKU1` (`profile` = `Standard128`
    /// or `Everyday80`) and bind the presentation with the leaf holder's `ML-DSA-44` signature.
    /// The proof's randomness is `crate::fresh_zk_seed` of `seed`, bound to the statement and to
    /// the credential's attributes and blinding factor.
    pub fn present(
        &self,
        wit: &UniformBlindVcWitness,
        registry: &UniformCapRegistry,
        issuer_attestation: IssuerRootAttestation,
        holder: &mut TabSigner,
        context: &[u8],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<UniformBlindVcPresentation, UniformBlindVcError> {
        let (witness, statement) = self.witness(wit, registry)?;
        let witness = Zeroizing::new(witness);
        let holder_vk = holder.verifier_key();
        if holder_vk.party_id() != statement.leaf_holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        let fresh = crate::fresh_zk_seed(b"panzk-zkvm/uniform_blind_vc/fresh-seed/v1", seed)
            .map_err(|_| UniformBlindVcError::Descriptor("operating-system entropy unavailable"))?;
        let public: Vec<u8> = statement.pub_io().iter().flat_map(|w| w.to_le_bytes()).collect();
        let mut rng = XofRng::bound(
            fresh,
            b"panzk-zkvm/uniform_blind_vc/proof/v1",
            &[context, &public],
            &[&wit.attrs, &wit.holder_blind],
        );
        let proof = prove_slab_circuit(
            &self.circuit,
            &statement.pub_io(),
            &witness,
            &proof_context(context),
            profile,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .map_err(UniformBlindVcError::Circuit)?;
        let holder_signature =
            holder.sign(DOM_PRESENT, &statement.signing_digest(context)).map_err(UniformBlindVcError::Signing)?;
        Ok(UniformBlindVcPresentation {
            profile,
            statement,
            proof,
            issuer_attestation,
            holder_vk,
            holder_signature,
        })
    }

    /// Verify a [`UniformBlindVcPresentation`] against a verifier-owned [`VerificationPolicy`]:
    /// 1. Issuer `ML-DSA-44` root attestation matches `expected_issuer_vk` and `(issuer_epoch, cred_root)`,
    /// 2. Credential freshness (`H1`): `expected_cred_root` / `min_issuer_epoch` enforced from verifier state,
    /// 3. Capability expiry (`H2`): `policy.current_slot <= statement.eff_expiry`,
    /// 4. Pinned `cap_root_digest` and `reg_root` match verifier state,
    /// 5. Leaf holder `ML-DSA-44` signature over `(context, statement)` is valid,
    /// 6. Zero-knowledge `UniformPlan` (`ZKU1`) `SlabCircuitProof` verifies at `expected_profile`.
    pub fn verify_at_context(
        &self,
        pres: &UniformBlindVcPresentation,
        policy: &VerificationPolicy<'_>,
    ) -> Result<UniformBlindVcStatement, UniformBlindVcError> {
        if pres.profile != policy.expected_profile {
            return Err(UniformBlindVcError::SnapshotMismatch);
        }
        pres.issuer_attestation.verify(policy.expected_issuer_vk)?;
        let st = &pres.statement;
        if st.issuer_pk_digest != issuer_pk_digest(policy.expected_issuer_vk)
            || st.issuer_epoch != pres.issuer_attestation.issuer_epoch
            || st.cred_root != pres.issuer_attestation.cred_root
        {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        match policy.freshness {
            IssuerFreshnessPolicy::ExactCredRoot {
                expected_cred_root,
                min_issuer_epoch,
            } => {
                if st.issuer_epoch < min_issuer_epoch {
                    return Err(UniformBlindVcError::StaleIssuerEpoch {
                        got: st.issuer_epoch,
                        min_expected: min_issuer_epoch,
                    });
                }
                if st.cred_root != expected_cred_root {
                    return Err(UniformBlindVcError::CredRootMismatch);
                }
            }
            IssuerFreshnessPolicy::MinIssuerEpoch(min_issuer_epoch) => {
                if st.issuer_epoch < min_issuer_epoch {
                    return Err(UniformBlindVcError::StaleIssuerEpoch {
                        got: st.issuer_epoch,
                        min_expected: min_issuer_epoch,
                    });
                }
            }
        }
        if policy.current_slot > st.eff_expiry {
            return Err(UniformBlindVcError::CapabilityExpired {
                current_slot: policy.current_slot,
                eff_expiry: st.eff_expiry,
            });
        }
        if st.cap_root_digest != *policy.expected_cap_root_digest || st.reg_root != *policy.expected_reg_root {
            return Err(UniformBlindVcError::SnapshotMismatch);
        }
        if pres.holder_vk.party_id() != st.leaf_holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        if !pres.holder_vk.verify(DOM_PRESENT, &st.signing_digest(policy.context), &pres.holder_signature) {
            return Err(UniformBlindVcError::BadHolderSignature);
        }
        verify_slab_circuit(
            &self.circuit,
            &st.pub_io(),
            &proof_context(policy.context),
            policy.expected_profile,
            dsig_binfield::Destination::Offchain,
            &pres.proof,
        )
        .map_err(UniformBlindVcError::Circuit)?;
        Ok(*st)
    }

    /// Verify a [`UniformBlindVcPresentation`] with explicit verifier-pinned `expected_cred_root`,
    /// `min_issuer_epoch`, and `current_slot` (delegating to [`Self::verify_at_context`]).
    #[allow(clippy::too_many_arguments)]
    pub fn verify(
        &self,
        pres: &UniformBlindVcPresentation,
        expected_issuer_vk: &PqVerifierKey,
        expected_cred_root: &[u8; 32],
        min_issuer_epoch: u64,
        expected_cap_root_digest: &[u8; 32],
        expected_reg_root: &[u8; 32],
        current_slot: u64,
        context: &[u8],
        expected_profile: BinZkProfile,
    ) -> Result<UniformBlindVcStatement, UniformBlindVcError> {
        self.verify_at_context(
            pres,
            &VerificationPolicy {
                expected_issuer_vk,
                freshness: IssuerFreshnessPolicy::ExactCredRoot {
                    expected_cred_root: *expected_cred_root,
                    min_issuer_epoch,
                },
                expected_cap_root_digest,
                expected_reg_root,
                current_slot,
                context,
                expected_profile,
            },
        )
    }
}

const MAGIC: &[u8; 4] = b"UVP1";

fn put_signature(w: &mut WireWriter, vk: &PqVerifierKey, sig: &PqSignature) -> Result<(), WireError> {
    let (PqVerifierKey::MlDsa44 { public_key }, PqSignature::MlDsa44(signature)) = (vk, sig) else {
        return Err(WireError::Invalid("UVP1 requires ML-DSA-44"));
    };
    if public_key.len() != MLDSA44_PK_LEN || signature.len() != MLDSA44_SIG_LEN {
        return Err(WireError::Invalid("ML-DSA-44 key or signature length"));
    }
    w.raw(public_key);
    w.raw(signature);
    Ok(())
}

fn get_signature(r: &mut WireReader<'_>) -> Result<(PqVerifierKey, PqSignature), WireError> {
    let vk = PqVerifierKey::MlDsa44 { public_key: r.take(MLDSA44_PK_LEN)?.to_vec() };
    let sig = PqSignature::MlDsa44(r.take(MLDSA44_SIG_LEN)?.to_vec());
    Ok((vk, sig))
}

// Inverse of UniformBlindVcStatement::pub_io in the Lean circuit's public wire order.
fn get_statement(r: &mut WireReader<'_>) -> Result<UniformBlindVcStatement, WireError> {
    Ok(UniformBlindVcStatement {
        cred_root: r.arr()?,
        issuer_pk_digest: r.arr()?,
        schema_id: r.u64()?,
        issuer_epoch: r.u64()?,
        disclose_mask: r.u64()?,
        disclosed_attrs: r.words(UNIFORM_VC_ATTRS)?.try_into().expect("fixed attribute count"),
        range_lo: r.u64()?,
        range_hi: r.u64()?,
        scope: r.arr()?,
        scope_tag: r.arr()?,
        cap_root_digest: r.arr()?,
        reg_root: r.arr()?,
        leaf_holder: r.arr()?,
        eff_offset: r.u64()?,
        eff_budget: r.u64()?,
        eff_expiry: r.u64()?,
        eff_ops: r.u64()?,
        bus_port_commit: r.arr()?,
    })
}

pub(super) fn finish(w: WireWriter) -> Result<Vec<u8>, WireError> {
    if w.bytes.len() > MAX_WIRE_BYTES {
        return Err(WireError::Limit("object bytes"));
    }
    Ok(w.finish())
}

impl UniformBlindVcPresentation {
    /// `UVP1` carries the profile id, 47 public words, issuer and holder key/signature
    /// pairs and a length-prefixed canonical `SLP1` proof. Epoch and root occur once.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, WireError> {
        let att = &self.issuer_attestation;
        if att.issuer_epoch != self.statement.issuer_epoch || att.cred_root != self.statement.cred_root {
            return Err(WireError::Invalid("attestation and statement disagree"));
        }
        let mut w = WireWriter::new();
        w.raw(MAGIC);
        w.u8(self.profile.id());
        w.words(&self.statement.pub_io());
        put_signature(&mut w, &att.issuer_vk, &att.signature)?;
        put_signature(&mut w, &self.holder_vk, &self.holder_signature)?;
        let proof = self.proof.to_wire_bytes();
        if proof.len() > SlabCircuitProof::MAX_WIRE_BYTES {
            return Err(WireError::Limit("SLP1 proof"));
        }
        w.blob(&proof);
        finish(w)
    }

    /// Decode one untrusted presentation. Verify it with the recipient's own
    /// [policy](VerificationPolicy) before acting on any public field.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(MAGIC.len())? != MAGIC {
            return Err(WireError::Invalid("UVP1 magic"));
        }
        let profile = BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("proof profile"))?;
        let statement = get_statement(&mut r)?;
        let (issuer_vk, signature) = get_signature(&mut r)?;
        let (holder_vk, holder_signature) = get_signature(&mut r)?;
        let proof_bytes = r.blob(SlabCircuitProof::MAX_WIRE_BYTES)?;
        r.end()?;
        let proof = SlabCircuitProof::from_wire_bytes(proof_bytes).map_err(WireError::nested)?;
        let issuer_attestation = IssuerRootAttestation {
            issuer_vk,
            issuer_epoch: statement.issuer_epoch,
            cred_root: statement.cred_root,
            signature,
        };
        Ok(Self { profile, statement, proof, issuer_attestation, holder_vk, holder_signature })
    }
}

impl UniformBlindVcMachinePresentation {
    /// `UVP1` with `profile = BinZkProfile::Common128.id()` and a canonical `BinExt192` `SLP1` proof.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, WireError> {
        let att = &self.issuer_attestation;
        if att.issuer_epoch != self.statement.issuer_epoch || att.cred_root != self.statement.cred_root {
            return Err(WireError::Invalid("attestation and statement disagree"));
        }
        let mut w = WireWriter::new();
        w.raw(MAGIC);
        w.u8(BinZkProfile::Common128.id());
        w.words(&self.statement.pub_io());
        put_signature(&mut w, &att.issuer_vk, &att.signature)?;
        put_signature(&mut w, &self.holder_vk, &self.holder_signature)?;
        let proof = self.proof.to_wire_bytes();
        if proof.len() > SlabCircuitProof::MAX_WIRE_BYTES {
            return Err(WireError::Limit("SLP1 proof"));
        }
        w.blob(&proof);
        finish(w)
    }

    /// Decode one untrusted `Common128` machine presentation (`UVP1` with `Common128` profile id).
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(MAGIC.len())? != MAGIC {
            return Err(WireError::Invalid("UVP1 magic"));
        }
        if BinZkProfile::from_id(r.u8()?) != Some(BinZkProfile::Common128) {
            return Err(WireError::Invalid("UVP1 machine presentation requires Common128 profile"));
        }
        let statement = get_statement(&mut r)?;
        let (issuer_vk, signature) = get_signature(&mut r)?;
        let (holder_vk, holder_signature) = get_signature(&mut r)?;
        let proof_bytes = r.blob(SlabCircuitProof::MAX_WIRE_BYTES)?;
        r.end()?;
        let proof = SlabCircuitProof::<dsig_binfield::BinExt192>::decode(proof_bytes)
            .ok_or(WireError::Invalid("invalid BinExt192 SLP1 proof"))?;
        if proof.to_wire_bytes() != proof_bytes {
            return Err(WireError::Invalid("non-canonical BinExt192 SLP1 proof"));
        }
        let issuer_attestation = IssuerRootAttestation {
            issuer_vk,
            issuer_epoch: statement.issuer_epoch,
            cred_root: statement.cred_root,
            signature,
        };
        Ok(Self { statement, proof, issuer_attestation, holder_vk, holder_signature })
    }
}

