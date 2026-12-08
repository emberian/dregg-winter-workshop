//! `PrivLeg` blind frames: a zero-knowledge proof that one hidden region of a
//! [`PrefixRadixUmem`] changed and nothing else did, showing only the two roots.
//!
//! **Circuit.** `PanZk.Bushel.PrefixSpine.prefixSpineSlabCircuit` (Lean,
//! `panzk/lean/PanZk/Bushel/PrefixSpineSlabEmit.lean`) climbs a pre-region digest and a
//! post-region digest through the SAME [`MAX_PRIV_PREFIX_DEPTH`] hidden levels, each an active
//! mask, a direction mask and a sibling digest, hashing every branch in-circuit with one-block
//! `TurboSHAKE256` (`Keccak-p[1600, 12]`, `emitTurboShake12Commit`) exactly as
//! [`crate::prefix_umem::umem_node_digest`] does on the host. Inactive levels pass the digest
//! through, so a prefix of any length `<= MAX_PRIV_PREFIX_DEPTH` uses the one circuit.
//! `prefixSpineSlabCircuit_sound` proves that every satisfying trace exhibits one path of
//! (active, direction, sibling) triples climbing the pre-region to the public pre-root and the
//! post-region to the public post-root, and that the public binding tag is
//! [`binding_tag`]`(salt, pre_region, post_region)`. Its `SLBC` bytes are checked in as
//! [`PREFIX_SPINE_D4_SLBC`]; [`dsig_slab::slab_circuit`] proves and verifies them. This file
//! builds no constraint: it fills the witness and assembles the public statement.
//!
//! **Public:** `pre_tree_root`, `post_tree_root`, `binding` (7 words each). **Hidden:** the
//! prefix bits and their number, every sibling, both region digests and the salt. Compare
//! [`crate::prefix_umem::BlindFrameSpine`], the `PubLeg` form, which shows all of them.
//!
//! **Binding.** `binding` lets a caller tie the hidden transition to the proof of what happened
//! inside the region (for an `RwTwistPage`, the Twist turn from `init_root` to `final_root`)
//! without the verifier of this proof learning the regions: whoever holds the opening
//! `(salt, pre_region, post_region)` recomputes it.

use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::keccak::{digest50_to_words, words_to_digest50};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{TURBOSHAKE12_COMMIT_WORDS, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::zk::ZkPcsMode;

use crate::bushel_host::Digest50;
use crate::prefix_umem::{
    BitPrefix, PrefixRadixUmem, PrefixUmemError, UMEM_HASH_DOMAIN, UMEM_NODE_TAG, climb_spine, word_hash50,
    words_le,
};

/// `SLBC` v1 bytes Lean emits for `prefixSpineSlabCircuit 4`
/// (SHA-256 `83303c13c518a9ad56b55290074637554fc96def6ebeced6f8b6410f0eee5535`).
pub const PREFIX_SPINE_D4_SLBC: &[u8] = include_bytes!("../descriptors/prefix_spine_d4.slbc");

/// Levels of [`PREFIX_SPINE_D4_SLBC`] (Lean `prefixSpineDepth`): the longest hidden prefix.
pub const MAX_PRIV_PREFIX_DEPTH: usize = 4;

/// Prefix of the salted pre-region commitment (Lean `saltTag`).
pub const UMEM_SALT_TAG: &[u8] = b"PZK.UMEM.SALT/v1";
/// Prefix of the binding tag preimage (Lean `bindTag`).
pub const UMEM_BIND_TAG: &[u8] = b"PZK.UMEM.BIND/v1";

const CONTEXT_TAG: &[u8] = b"panzk-zkvm/prefix-spine/v1";
/// The default proof parameters of a `PrivLeg` frame.
pub const PRIV_SPINE_PROFILE: BinZkProfile = BinZkProfile::Standard128;
pub const PRIV_SPINE_PCS_MODE: ZkPcsMode = ZkPcsMode::CosetBaseFold;

// Word layout of `prefixSpineSlabCircuit` (Lean `leafW`, `saltW`, `sC`, `bC`, `lvBase`, `lvlW`,
// `sdB` and the per-side offsets).
const COMMIT_WORDS: usize = TURBOSHAKE12_COMMIT_WORDS;
const SALT_W: usize = 14;
const S_C: usize = 18;
const B_C: usize = S_C + COMMIT_WORDS;
const LV_BASE: usize = B_C + COMMIT_WORDS;
const SIDE_W: usize = 14 + COMMIT_WORDS + 7;
const LVL_W: usize = 9 + 2 * SIDE_W;
const NUM_WORDS: usize = LV_BASE + LVL_W * MAX_PRIV_PREFIX_DEPTH;
const PUB_IO_LEN: usize = 21;

type Words7 = [u64; 7];

/// Why a `PrivLeg` frame could not be built, proved or verified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrivSpineError {
    /// The prefix is longer than [`MAX_PRIV_PREFIX_DEPTH`].
    TooDeep { depth: usize },
    Umem(PrefixUmemError),
    /// The pinned descriptor does not have the layout this file fills.
    Descriptor(&'static str),
    Circuit(SlabCircuitError),
}

impl From<PrefixUmemError> for PrivSpineError {
    fn from(e: PrefixUmemError) -> Self {
        Self::Umem(e)
    }
}

impl core::fmt::Display for PrivSpineError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for PrivSpineError {}

/// The binding tag of a hidden transition: Lean `bindingTag salt pre post`,
/// `wordHash bindTag (wordHash saltTag (salt ++ pre) ++ post)`.
pub fn binding_tag(salt: &[u64; 4], pre_region: &Digest50, post_region: &Digest50) -> Digest50 {
    let s = word_hash50(UMEM_SALT_TAG, &[salt, &digest50_to_words(pre_region)]);
    word_hash50(UMEM_BIND_TAG, &[&digest50_to_words(&s), &digest50_to_words(post_region)])
}

/// What a `PrivLeg` frame shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrivSpineStatement {
    pub pre_tree_root: Digest50,
    pub post_tree_root: Digest50,
    pub binding: Digest50,
}

impl PrivSpineStatement {
    /// The circuit's 21 public words, in Lean `pubIoWords` order.
    pub fn pub_io(&self) -> Vec<u64> {
        [self.pre_tree_root, self.post_tree_root, self.binding]
            .iter()
            .flat_map(digest50_to_words)
            .collect()
    }
}

/// What a `PrivLeg` frame hides: the step's prefix, the siblings on its path (top level first),
/// the region digests before and after, and the binding salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivSpineOpening {
    pub active_prefix: BitPrefix,
    pub siblings: Vec<Digest50>,
    pub pre_region: Digest50,
    pub post_region: Digest50,
    pub salt: [u64; 4],
}

impl PrivSpineOpening {
    /// The opening of replacing the subtree of `pre` at `active` by `post_region`, and the tree
    /// after it.
    pub fn of_step(
        pre: &PrefixRadixUmem,
        active: &BitPrefix,
        post_region: PrefixRadixUmem,
        salt: [u64; 4],
    ) -> Result<(Self, PrefixRadixUmem), PrivSpineError> {
        if active.len() > MAX_PRIV_PREFIX_DEPTH {
            return Err(PrivSpineError::TooDeep { depth: active.len() });
        }
        let pre_region = pre.get_at(active).ok_or(PrefixUmemError::PrefixNotResolvable)?.root();
        let post_region_root = post_region.root();
        let post = pre.set_at(active, post_region)?;
        let opening = Self {
            active_prefix: active.clone(),
            siblings: pre.spine_siblings(active)?,
            pre_region,
            post_region: post_region_root,
            salt,
        };
        Ok((opening, post))
    }

    /// The statement the opening proves, computed in the clear.
    pub fn statement(&self) -> Result<PrivSpineStatement, PrivSpineError> {
        let climb = |region: &Digest50| {
            climb_spine(&self.active_prefix, &self.siblings, region)
                .ok_or(PrivSpineError::Umem(PrefixUmemError::RootMismatch("one sibling per prefix bit")))
        };
        Ok(PrivSpineStatement {
            pre_tree_root: climb(&self.pre_region)?,
            post_tree_root: climb(&self.post_region)?,
            binding: binding_tag(&self.salt, &self.pre_region, &self.post_region),
        })
    }
}

fn mask(b: bool) -> u64 {
    if b { u64::MAX } else { 0 }
}

/// Write the commitment gadget trace of `tag ++ LE bytes of parts` at `base`; returns its digest
/// words (Lean `commitPubWords base`).
fn put_commit(w: &mut [u64], base: usize, tag: &[u8], parts: &[&[u64]]) -> Result<Words7, PrivSpineError> {
    let mut msg = tag.to_vec();
    for p in parts {
        msg.extend_from_slice(&words_le(p));
    }
    let trace = turboshake12_commit_trace(&msg, UMEM_HASH_DOMAIN).ok_or(PrivSpineError::Descriptor("one-block message"))?;
    w[base..base + COMMIT_WORDS].copy_from_slice(&trace);
    Ok(core::array::from_fn(|k| if k < 6 { trace[300 + k] } else { trace[325] }))
}

/// [`PREFIX_SPINE_D4_SLBC`], loaded and checked against this file's layout.
#[derive(Clone, Debug)]
pub struct PrivSpineCircuit {
    circuit: LoadedSlabCircuit,
}

impl PrivSpineCircuit {
    pub fn load() -> Result<Self, PrivSpineError> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(PREFIX_SPINE_D4_SLBC).map_err(PrivSpineError::Circuit)?;
        if circuit.num_words() != NUM_WORDS {
            return Err(PrivSpineError::Descriptor("word count"));
        }
        if circuit.pub_io_len() != PUB_IO_LEN {
            return Err(PrivSpineError::Descriptor("public word count"));
        }
        Ok(Self { circuit })
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    /// The witness and statement of `opening`. The prefix's levels come first, from the region
    /// up; the levels above it pass the root through.
    pub fn witness(&self, opening: &PrivSpineOpening) -> Result<(Vec<u64>, PrivSpineStatement), PrivSpineError> {
        let d = opening.active_prefix.len();
        if d > MAX_PRIV_PREFIX_DEPTH {
            return Err(PrivSpineError::TooDeep { depth: d });
        }
        if opening.siblings.len() != d {
            return Err(PrefixUmemError::RootMismatch("one sibling per prefix bit").into());
        }
        let pre = digest50_to_words(&opening.pre_region);
        let post = digest50_to_words(&opening.post_region);
        let mut w = vec![0u64; NUM_WORDS];
        w[..7].copy_from_slice(&pre);
        w[7..14].copy_from_slice(&post);
        w[SALT_W..SALT_W + 4].copy_from_slice(&opening.salt);
        let s = put_commit(&mut w, S_C, UMEM_SALT_TAG, &[&opening.salt, &pre])?;
        let bind = put_commit(&mut w, B_C, UMEM_BIND_TAG, &[&s, &post])?;

        let bits = opening.active_prefix.bits();
        let mut cur = [pre, post];
        for t in 0..MAX_PRIV_PREFIX_DEPTH {
            let lv = LV_BASE + LVL_W * t;
            let active = t < d;
            let (bit, sib) =
                if active { (bits[d - 1 - t], digest50_to_words(&opening.siblings[d - 1 - t])) } else { (false, [0; 7]) };
            w[lv] = mask(active);
            w[lv + 1] = mask(bit);
            w[lv + 2..lv + 9].copy_from_slice(&sib);
            for (side, c) in cur.iter_mut().enumerate() {
                let sd = lv + 9 + SIDE_W * side;
                let (l, r) = if bit { (sib, *c) } else { (*c, sib) };
                w[sd..sd + 7].copy_from_slice(&l);
                w[sd + 7..sd + 14].copy_from_slice(&r);
                let node = put_commit(&mut w, sd + 14, UMEM_NODE_TAG, &[&l, &r])?;
                if active {
                    *c = node;
                }
                w[sd + 14 + COMMIT_WORDS..sd + SIDE_W].copy_from_slice(c);
            }
        }
        let statement = PrivSpineStatement {
            pre_tree_root: words_to_digest50(&cur[0]),
            post_tree_root: words_to_digest50(&cur[1]),
            binding: words_to_digest50(&bind),
        };
        Ok((w, statement))
    }

    /// Prove `opening` hidden under `context`. Refuses an opening whose witness does not satisfy
    /// the circuit.
    pub fn prove(
        &self,
        opening: &PrivSpineOpening,
        context: &[u8],
        profile: BinZkProfile,
        mode: ZkPcsMode,
        rng: &mut XofRng,
    ) -> Result<(PrivSpineStatement, SlabCircuitProof), PrivSpineError> {
        let (w, statement) = self.witness(opening)?;
        let proof = prove_slab_circuit(&self.circuit, &statement.pub_io(), &w, &proof_context(context), profile, mode, rng)
            .map_err(PrivSpineError::Circuit)?;
        Ok((statement, proof))
    }

    /// Accept iff `proof` shows a hidden one-region step from `statement.pre_tree_root` to
    /// `statement.post_tree_root` bound by `statement.binding`, under `context`.
    pub fn verify(
        &self,
        statement: &PrivSpineStatement,
        context: &[u8],
        profile: BinZkProfile,
        mode: ZkPcsMode,
        proof: &SlabCircuitProof,
    ) -> Result<(), PrivSpineError> {
        verify_slab_circuit(&self.circuit, &statement.pub_io(), &proof_context(context), profile, mode, proof)
            .map_err(PrivSpineError::Circuit)
    }
}

fn proof_context(context: &[u8]) -> Vec<u8> {
    [CONTEXT_TAG, context].concat()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prefix_umem::UmemRegionSlot;
    use dsig_twist::UmemRoot;

    /// A depth-3 tree: an `RwTwistPage` at `[0, 1, 1]` among ROM pages, a confluent inbox and an
    /// empty slot.
    fn tree() -> PrefixRadixUmem {
        let rw = |b: u8| PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(6, UmemRoot::D32([b; 32])));
        let ro = |b: u8| PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage { log_words: 4, table_commit: [b; 50] });
        let join = PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0x5C; 50] });
        PrefixRadixUmem::branch(
            PrefixRadixUmem::branch(ro(1), PrefixRadixUmem::branch(ro(2), rw(3))),
            PrefixRadixUmem::branch(join, PrefixRadixUmem::Empty),
        )
    }

    fn step(prefix: &[bool]) -> (PrivSpineOpening, PrefixRadixUmem, PrefixRadixUmem) {
        let pre = tree();
        let post_region = PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(6, UmemRoot::D32([0xEE; 32])));
        let (opening, post) =
            PrivSpineOpening::of_step(&pre, &BitPrefix::from_bits(prefix), post_region, [9, 8, 7, 6]).unwrap();
        (opening, pre, post)
    }

    /// The `ZkSpineVault` outbox rail (`dreggference_wire::spine_outbox`) fills this circuit
    /// from a layout of its own: its trace, its public word indices and its statement must be
    /// this file's for the same opening, satisfy the Lean circuit, and stop satisfying it for a
    /// payout that is not under the root.
    #[test]
    fn the_spine_outbox_rail_fills_this_circuit_and_proves_inclusion() {
        use dreggference_wire::spine_outbox::{
            SPINE_OUTBOX_DEPTH, SPINE_OUTBOX_PUB_WORD_INDEX, SPINE_OUTBOX_WORDS, SpineOutboxClaim, SpineOutboxTree, climb,
            payout_leaf, spine_outbox_witness, witness_public_words,
        };
        assert_eq!((SPINE_OUTBOX_DEPTH, SPINE_OUTBOX_WORDS), (MAX_PRIV_PREFIX_DEPTH, NUM_WORDS));
        let c = PrivSpineCircuit::load().unwrap();
        let (program, vault) = ([7u8; 32], [1u8; 32]);
        let mut tree = SpineOutboxTree::new();
        for n in 0..11u8 {
            tree.push(payout_leaf(&vault, &[n; 32], 1000 + n as u64, &[0x40 + n; 32])).unwrap();
        }
        // The outbox tree is a `PrefixRadixUmem` spine: same node hash, same root.
        assert_eq!(dreggference_wire::spine_outbox::node_digest(&[3; 50], &[4; 50]), crate::prefix_umem::umem_node_digest(&[3; 50], &[4; 50]));
        for index in [0usize, 5, 10] {
            let n = index as u8;
            let claim = SpineOutboxClaim { vault, outbox_root: tree.root(), recipient: [n; 32], amount_lamports: 1000 + n as u64, payout_nonce: [0x40 + n; 32] };
            let sib = tree.siblings(index).unwrap();
            let salt = claim.salt(&program);
            let opening = PrivSpineOpening {
                active_prefix: BitPrefix::from_bits((0..4).map(|j| (index >> (3 - j)) & 1 == 1).collect::<Vec<_>>()),
                siblings: (0..4).map(|j| sib[3 - j]).collect(),
                pre_region: claim.leaf(),
                post_region: claim.leaf(),
                salt,
            };
            let (w, statement) = c.witness(&opening).unwrap();
            let wire = spine_outbox_witness(&claim.leaf(), index, &sib, &salt);
            assert_eq!(wire, w);
            assert_eq!(statement.pub_io(), claim.public_words(&program));
            assert_eq!(witness_public_words(&wire).unwrap().to_vec(), statement.pub_io());
            assert_eq!(statement.binding, claim.binding(&program));
            c.circuit().check_witness(&claim.public_words(&program), &wire).unwrap();
            // The claim's statement is refused for a trace of another payout's leaf, of this
            // leaf at another slot, or under another program's salt.
            let other = payout_leaf(&vault, &[0x77; 32], 5, &[0x55; 32]);
            assert_ne!(climb(&other, index, &sib), tree.root());
            let wrong_slot = (index + 1) % 11;
            let traces = [
                spine_outbox_witness(&other, index, &sib, &salt),
                spine_outbox_witness(&claim.leaf(), wrong_slot, &tree.siblings(wrong_slot).unwrap(), &salt),
                spine_outbox_witness(&claim.leaf(), index, &sib, &claim.salt(&[8; 32])),
            ];
            for bad in traces {
                assert!(c.circuit().check_witness(&claim.public_words(&program), &bad).is_err());
            }
        }
        // The public word indices are where the descriptor fixes its public words: moving any
        // one of them in a satisfying trace breaks the circuit against the unchanged statement.
        let claim = SpineOutboxClaim { vault, outbox_root: tree.root(), recipient: [0; 32], amount_lamports: 1000, payout_nonce: [0x40; 32] };
        let w = spine_outbox_witness(&claim.leaf(), 0, &tree.siblings(0).unwrap(), &claim.salt(&program));
        for i in SPINE_OUTBOX_PUB_WORD_INDEX {
            let mut bad = w.clone();
            bad[i as usize] ^= 1;
            assert!(c.circuit().check_witness(&claim.public_words(&program), &bad).is_err());
        }
        // A real zero-knowledge proof of one payout, and its refusal for another statement.
        let mut rng = XofRng::from_seed([4; 32]);
        let proof = prove_slab_circuit(c.circuit(), &claim.public_words(&program), &w, b"outbox", PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &mut rng).unwrap();
        verify_slab_circuit(c.circuit(), &claim.public_words(&program), b"outbox", PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).unwrap();
        let richer = SpineOutboxClaim { amount_lamports: 1_000_000, ..claim };
        assert!(verify_slab_circuit(c.circuit(), &richer.public_words(&program), b"outbox", PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).is_err());
    }

    #[test]
    fn the_witness_satisfies_the_lean_circuit_at_every_depth_and_states_the_tree_roots() {
        let c = PrivSpineCircuit::load().unwrap();
        for prefix in [&[false, true, true][..], &[true, false], &[], &[true]] {
            let (opening, pre, post) = step(prefix);
            let (w, statement) = c.witness(&opening).unwrap();
            assert_eq!(statement, opening.statement().unwrap());
            assert_eq!(statement.pre_tree_root, pre.root());
            assert_eq!(statement.post_tree_root, post.root());
            assert_eq!(statement.binding, binding_tag(&opening.salt, &opening.pre_region, &opening.post_region));
            c.circuit().check_witness(&statement.pub_io(), &w).unwrap();
        }
    }

    #[test]
    fn a_tampered_sibling_path_bit_or_unshared_sibling_does_not_satisfy_the_circuit() {
        let c = PrivSpineCircuit::load().unwrap();
        let (opening, ..) = step(&[false, true, true]);
        let (w, statement) = c.witness(&opening).unwrap();
        let pub_io = statement.pub_io();
        // Level 0 is the bottom level; its sibling, direction mask, and one side's copy of the
        // sibling (the post climb reading a different frame than the pre climb).
        let lv0 = LV_BASE;
        for (idx, flip) in [(lv0 + 2, 1u64), (lv0 + 1, u64::MAX), (lv0 + 9 + SIDE_W, 1), (lv0, u64::MAX)] {
            let mut bad = w.clone();
            bad[idx] ^= flip;
            assert!(c.circuit().check_witness(&pub_io, &bad).is_err(), "word {idx} tampered");
        }
        // A sibling changed in the opening climbs to other roots.
        let mut forged = opening.clone();
        forged.siblings[1][0] ^= 1;
        let (_, other) = c.witness(&forged).unwrap();
        assert_ne!(other.pre_tree_root, statement.pre_tree_root);
        // A flipped path bit climbs to other roots.
        let mut flipped = opening.clone();
        flipped.active_prefix.0[2] ^= true;
        let (_, other) = c.witness(&flipped).unwrap();
        assert_ne!(other.pre_tree_root, statement.pre_tree_root);
        // Too deep a prefix has no witness.
        let mut deep = opening;
        deep.active_prefix.0.extend([false, false]);
        deep.siblings.extend([[0; 50], [0; 50]]);
        assert_eq!(c.witness(&deep).unwrap_err(), PrivSpineError::TooDeep { depth: 5 });
    }

    /// The `ZkSlab` proof: accepted for its statement and context, refused for any other root,
    /// binding or context. Heavy: one Standard128 proof of the 3,442-row circuit.
    #[test]
    fn a_hidden_prefix_step_proves_and_verifies_only_for_its_roots_binding_and_context() {
        let c = PrivSpineCircuit::load().unwrap();
        let (opening, pre, post) = step(&[false, true, true]);
        let ctx = b"bushel(9,1) epoch 4";
        let mut rng = XofRng::from_seed([0x51; 32]);
        let (statement, proof) = c.prove(&opening, ctx, PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &mut rng).unwrap();
        assert_eq!((statement.pre_tree_root, statement.post_tree_root), (pre.root(), post.root()));
        c.verify(&statement, ctx, PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).unwrap();

        let mut wrong = statement;
        wrong.pre_tree_root[3] ^= 1;
        assert!(c.verify(&wrong, ctx, PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).is_err());
        let mut wrong = statement;
        wrong.post_tree_root = pre.root();
        assert!(c.verify(&wrong, ctx, PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).is_err());
        let mut wrong = statement;
        wrong.binding[0] ^= 1;
        assert!(c.verify(&wrong, ctx, PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).is_err());
        assert!(c.verify(&statement, b"another context", PRIV_SPINE_PROFILE, PRIV_SPINE_PCS_MODE, &proof).is_err());

        // A prover holding a tampered witness gets no proof at all.
        let (mut w, st) = c.witness(&opening).unwrap();
        w[LV_BASE + 2] ^= 1;
        let refused = prove_slab_circuit(
            c.circuit(),
            &st.pub_io(),
            &w,
            &proof_context(ctx),
            PRIV_SPINE_PROFILE,
            PRIV_SPINE_PCS_MODE,
            &mut rng,
        );
        assert!(refused.is_err());
    }
}
