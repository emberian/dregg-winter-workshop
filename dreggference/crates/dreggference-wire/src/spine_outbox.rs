//! `ZkSpineVault` outbox payouts proved with the Lean prefix-spine `SLBC` circuit.
//!
//! [`crate::spine_vault::OutboxPayoutClaim`] proves a payout with the pool-spend `WPRG` circuit
//! over a 4-ary note tree. This module is a second rail for the same vault instruction: the
//! outbox is a binary `TurboSHAKE256` tree of [`SPINE_OUTBOX_DEPTH`] levels with `50 B` nodes
//! (`PanZk.Bushel.PrefixSpine.nodeHash`), and a payout is proved with
//! `PanZk.Bushel.PrefixSpine.prefixSpineSlabCircuit 4`, the Lean-emitted `SLBC` circuit
//! `panzk/crates/panzk-zkvm/descriptors/prefix_spine_d4.slbc`. A vault takes this rail by pinning
//! that circuit's frozen verifying-key digest as its `outbox_vk_digest`.
//!
//! **Statement.** The circuit's public words are `(pre_root, post_root, binding)`, seven words
//! each, and `prefixSpineSlabCircuit_sound` gives a path of (active, direction, sibling) levels
//! that climbs a hidden pre-region to `pre_root` and a hidden post-region to `post_root`, with
//! `binding = wordHash bindTag (wordHash saltTag (salt ++ pre) ++ post)`. A payout statement
//! sets both roots to the outbox root and `binding` to [`SpineOutboxClaim::binding`], computed
//! from the payout's leaf as both regions and a salt that names the program and every claim
//! field. `TurboSHAKE256` collision resistance then makes both hidden regions the payout's
//! leaf, so the proof shows that leaf under the outbox root. A leaf's digest is domain-separated
//! from a node's, so it is not an inner node of an honest tree.
//!
//! **On the chain.** A `SpineTip` carries a `32 B` `outbox_root`. On this rail it is
//! [`outbox_root32`] of the `50 B` tree root, and the claim carries the `50 B` root.
//!
//! This file writes no constraint. [`spine_outbox_witness`] fills the circuit's word trace and
//! [`SPINE_OUTBOX_PUB_WORD_INDEX`] names its public words; both are checked against the Lean
//! descriptor by tests next to it (`panzk-zkvm`, `dreggference-sdk`).

use dsig_field::keccak::{digest50_to_words, turboshake256, DOMAIN_IDEAL_ORACLE};

use crate::anon_pool::keccak256_hash;

/// Levels of the outbox tree: `prefixSpineDepth` of the pinned circuit. `2^4` payouts per root.
pub const SPINE_OUTBOX_DEPTH: usize = 4;
/// Payouts one outbox root holds.
pub const SPINE_OUTBOX_LEAVES: usize = 1 << SPINE_OUTBOX_DEPTH;
/// The verifier's frozen verifying-key digest of `prefixSpineSlabCircuit 4`
/// (`dsig_solana_wire::prover::encode_slbc_vk_payload_for_sbf` of
/// `panzk/crates/panzk-zkvm/descriptors/prefix_spine_d4.slbc`, a `1,487,244 B` payload): what a
/// vault on this rail pins as `SpineVaultRules::outbox_vk_digest`. A test in `dreggference-sdk`
/// recomputes it from the Lean bytes.
pub const SPINE_OUTBOX_SLBC_VK_DIGEST: [u8; 32] = [
    107, 151, 89, 123, 105, 113, 238, 165, 2, 81, 50, 34, 35, 73, 198, 237, 220, 150, 252, 242, 156, 102, 235, 35,
    248, 245, 246, 37, 100, 36, 147, 125,
];
/// Public words of the circuit: two roots and the binding, seven words each.
pub const SPINE_OUTBOX_PUB_WORDS: usize = 21;
/// Bytes of the verifier's public-I/O block for [`SPINE_OUTBOX_PUB_WORDS`] words.
pub const SPINE_OUTBOX_PUB_IO_BYTES: usize = 2 + 10 * SPINE_OUTBOX_PUB_WORDS;

/// Lean `nodeTag`, `saltTag`, `bindTag`.
pub const NODE_TAG: &[u8] = b"PZK.UMEM.NODE/v1";
pub const SALT_TAG: &[u8] = b"PZK.UMEM.SALT/v1";
pub const BIND_TAG: &[u8] = b"PZK.UMEM.BIND/v1";
/// The tag of a payout leaf. It is not a prefix of [`NODE_TAG`] nor [`NODE_TAG`] of it.
pub const LEAF_TAG: &[u8] = b"DRG.SPINE.OUTBOX.LEAF/v1";
const SALT_DOMAIN: &[u8] = b"dregg.spine.outbox.slbc.salt.v1";
const ROOT32_DOMAIN: &[u8] = b"dregg.spine.outbox.slbc.root.v1";

// Word layout of `prefixSpineSlabCircuit 4` (Lean `leafW`, `saltW`, `sC`, `bC`, `lvBase`, `lvlW`).
const COMMIT_WORDS: usize = 25 * 13 + 1;
const S_C: usize = 18;
const B_C: usize = S_C + COMMIT_WORDS;
const LV_BASE: usize = B_C + COMMIT_WORDS;
const SIDE_W: usize = 14 + COMMIT_WORDS + 7;
const LVL_W: usize = 9 + 2 * SIDE_W;
/// Words of the circuit's trace.
pub const SPINE_OUTBOX_WORDS: usize = LV_BASE + LVL_W * SPINE_OUTBOX_DEPTH;

const fn pub_word_index(k: usize) -> u16 {
    let last = LV_BASE + LVL_W * (SPINE_OUTBOX_DEPTH - 1) + 9;
    let out = 14 + COMMIT_WORDS;
    let at = if k < 7 {
        last + out + k
    } else if k < 14 {
        last + SIDE_W + out + (k - 7)
    } else if k < 20 {
        B_C + 300 + (k - 14)
    } else {
        B_C + 325
    };
    at as u16
}

/// The trace word each public word is (Lean `pubIoWords`): the pre-root and the post-root after
/// the last level, then the digest words of the binding commitment.
pub const SPINE_OUTBOX_PUB_WORD_INDEX: [u16; SPINE_OUTBOX_PUB_WORDS] = {
    let mut out = [0u16; SPINE_OUTBOX_PUB_WORDS];
    let mut k = 0;
    while k < SPINE_OUTBOX_PUB_WORDS {
        out[k] = pub_word_index(k);
        k += 1;
    }
    out
};

/// A `50 B` digest.
pub type Digest50 = [u8; 50];

fn words_le<const N: usize>(words: &[u64; N], out: &mut [u8]) {
    for (w, chunk) in words.iter().zip(out.chunks_exact_mut(8)) {
        chunk.copy_from_slice(&w.to_le_bytes());
    }
}

/// One-block `TurboSHAKE256(msg, 0x1F)`, 50 bytes.
fn hash50(msg: &[u8]) -> Digest50 {
    let mut out = [0u8; 50];
    turboshake256(msg, DOMAIN_IDEAL_ORACLE, &mut out);
    out
}

/// Lean `nodeHash`: `wordHash nodeTag (left ++ right)`.
pub fn node_digest(left: &Digest50, right: &Digest50) -> Digest50 {
    let mut msg = [0u8; 16 + 112];
    msg[..16].copy_from_slice(NODE_TAG);
    words_le(&digest50_to_words(left), &mut msg[16..72]);
    words_le(&digest50_to_words(right), &mut msg[72..]);
    hash50(&msg)
}

/// Lean `bindingTag salt pre post`.
pub fn binding_tag(salt: &[u64; 4], pre_region: &Digest50, post_region: &Digest50) -> Digest50 {
    let mut m = [0u8; 16 + 32 + 56];
    m[..16].copy_from_slice(SALT_TAG);
    words_le(salt, &mut m[16..48]);
    words_le(&digest50_to_words(pre_region), &mut m[48..]);
    let s = hash50(&m);
    let mut m = [0u8; 16 + 112];
    m[..16].copy_from_slice(BIND_TAG);
    words_le(&digest50_to_words(&s), &mut m[16..72]);
    words_le(&digest50_to_words(post_region), &mut m[72..]);
    hash50(&m)
}

/// What a `SpineTip` carries as `outbox_root` for the tree root `root50`.
pub fn outbox_root32(root50: &Digest50) -> [u8; 32] {
    let mut m = [0u8; 31 + 50];
    m[..31].copy_from_slice(ROOT32_DOMAIN);
    m[31..].copy_from_slice(root50);
    keccak256_hash(&m)
}

/// The digest of an empty outbox slot.
pub const EMPTY_LEAF: Digest50 = [0u8; 50];

/// One outbox payout on the prefix-spine rail, as claimed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineOutboxClaim {
    /// The vault address.
    pub vault: [u8; 32],
    /// The `50 B` root of the outbox tree; [`outbox_root32`] of it is a finalized outbox root.
    pub outbox_root: Digest50,
    pub recipient: [u8; 32],
    pub amount_lamports: u64,
    pub payout_nonce: [u8; 32],
}

impl SpineOutboxClaim {
    /// The payout's leaf: `TurboSHAKE256(LEAF_TAG || vault || recipient || amount || nonce)`. It
    /// does not depend on the outbox root.
    pub fn leaf(&self) -> Digest50 {
        payout_leaf(&self.vault, &self.recipient, self.amount_lamports, &self.payout_nonce)
    }

    /// The salt of the statement: `keccak(domain || program_id || root || leaf)` as four words.
    /// It is public; its role is to make the binding name the program and the root.
    pub fn salt(&self, program_id: &[u8; 32]) -> [u64; 4] {
        let mut m = [0u8; 31 + 32 + 50 + 50];
        m[..31].copy_from_slice(SALT_DOMAIN);
        m[31..63].copy_from_slice(program_id);
        m[63..113].copy_from_slice(&self.outbox_root);
        m[113..].copy_from_slice(&self.leaf());
        let h = keccak256_hash(&m);
        core::array::from_fn(|j| u64::from_le_bytes(h[8 * j..8 * j + 8].try_into().expect("8")))
    }

    /// The public binding of the statement: [`binding_tag`] of the salt and the leaf as both
    /// the pre-region and the post-region.
    pub fn binding(&self, program_id: &[u8; 32]) -> Digest50 {
        let leaf = self.leaf();
        binding_tag(&self.salt(program_id), &leaf, &leaf)
    }

    /// The circuit's public words: the outbox root twice (nothing changes), then the binding.
    pub fn public_words(&self, program_id: &[u8; 32]) -> [u64; SPINE_OUTBOX_PUB_WORDS] {
        let root = digest50_to_words(&self.outbox_root);
        let binding = digest50_to_words(&self.binding(program_id));
        let mut out = [0u64; SPINE_OUTBOX_PUB_WORDS];
        out[..7].copy_from_slice(&root);
        out[7..14].copy_from_slice(&root);
        out[14..].copy_from_slice(&binding);
        out
    }

    /// The verifier's public-I/O block: `count_le16 || (word_index_le16 || value_le64) * 21`.
    pub fn public_io(&self, program_id: &[u8; 32]) -> [u8; SPINE_OUTBOX_PUB_IO_BYTES] {
        let mut out = [0u8; SPINE_OUTBOX_PUB_IO_BYTES];
        out[..2].copy_from_slice(&(SPINE_OUTBOX_PUB_WORDS as u16).to_le_bytes());
        for (i, w) in self.public_words(program_id).iter().enumerate() {
            let at = 2 + 10 * i;
            out[at..at + 2].copy_from_slice(&SPINE_OUTBOX_PUB_WORD_INDEX[i].to_le_bytes());
            out[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// The statements root a verified proof of this payout carries:
    /// `keccak256(1_le16 || keccak256(public_io))`.
    pub fn statements_root(&self, program_id: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 2 + 32];
        buf[..2].copy_from_slice(&1u16.to_le_bytes());
        buf[2..].copy_from_slice(&keccak256_hash(&self.public_io(program_id)));
        keccak256_hash(&buf)
    }
}

/// [`SpineOutboxClaim::leaf`].
pub fn payout_leaf(vault: &[u8; 32], recipient: &[u8; 32], amount_lamports: u64, payout_nonce: &[u8; 32]) -> Digest50 {
    let mut m = [0u8; 24 + 32 + 32 + 8 + 32];
    m[..24].copy_from_slice(LEAF_TAG);
    m[24..56].copy_from_slice(vault);
    m[56..88].copy_from_slice(recipient);
    m[88..96].copy_from_slice(&amount_lamports.to_le_bytes());
    m[96..].copy_from_slice(payout_nonce);
    hash50(&m)
}

/// Bytes the prefix-spine rail appends to the `CLAIM_ZK_SPINE_OUTBOX` body: the `50 B` root.
pub const SPINE_CLAIM_EXTRA_BYTES: usize = 50;

/// `CLAIM_ZK_SPINE_OUTBOX` body on this rail (after the opcode):
/// `outbox_root32 || amount_le8 || payout_nonce || outbox_root50`.
pub fn encode_spine_claim_body(claim: &SpineOutboxClaim) -> [u8; 72 + SPINE_CLAIM_EXTRA_BYTES] {
    let mut o = [0u8; 72 + SPINE_CLAIM_EXTRA_BYTES];
    o[..32].copy_from_slice(&outbox_root32(&claim.outbox_root));
    o[32..40].copy_from_slice(&claim.amount_lamports.to_le_bytes());
    o[40..72].copy_from_slice(&claim.payout_nonce);
    o[72..].copy_from_slice(&claim.outbox_root);
    o
}

/// Inverse of [`encode_spine_claim_body`]: `(outbox_root32, amount, payout_nonce, outbox_root50)`,
/// `None` unless the `50 B` root is the one the `32 B` root names.
pub fn decode_spine_claim_body(body: &[u8]) -> Option<([u8; 32], u64, [u8; 32], Digest50)> {
    if body.len() != 72 + SPINE_CLAIM_EXTRA_BYTES {
        return None;
    }
    let root32: [u8; 32] = body[..32].try_into().ok()?;
    let amount = u64::from_le_bytes(body[32..40].try_into().ok()?);
    let nonce: [u8; 32] = body[40..72].try_into().ok()?;
    let root50: Digest50 = body[72..].try_into().ok()?;
    (outbox_root32(&root50) == root32).then_some((root32, amount, nonce, root50))
}

#[cfg(feature = "alloc")]
pub use host::*;

#[cfg(feature = "alloc")]
mod host {
    use alloc::vec::Vec;

    use dsig_field::keccak::{round, RATE, RC};

    use super::*;

    const SALT_W: usize = 14;

    /// Host mirror of one outbox tree: [`SPINE_OUTBOX_LEAVES`] slots, empty ones [`EMPTY_LEAF`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct SpineOutboxTree {
        leaves: Vec<Digest50>,
    }

    impl Default for SpineOutboxTree {
        fn default() -> Self {
            Self::new()
        }
    }

    impl SpineOutboxTree {
        pub fn new() -> Self {
            Self { leaves: Vec::new() }
        }

        /// Append a payout leaf; `None` when the tree is full.
        pub fn push(&mut self, leaf: Digest50) -> Option<usize> {
            (self.leaves.len() < SPINE_OUTBOX_LEAVES).then(|| {
                self.leaves.push(leaf);
                self.leaves.len() - 1
            })
        }

        pub fn len(&self) -> usize {
            self.leaves.len()
        }

        pub fn is_empty(&self) -> bool {
            self.leaves.is_empty()
        }

        fn levels(&self) -> Vec<Vec<Digest50>> {
            let mut level = self.leaves.clone();
            level.resize(SPINE_OUTBOX_LEAVES, EMPTY_LEAF);
            let mut levels = alloc::vec![level];
            for _ in 0..SPINE_OUTBOX_DEPTH {
                let below = levels.last().expect("a level");
                let above = below.chunks_exact(2).map(|p| node_digest(&p[0], &p[1])).collect();
                levels.push(above);
            }
            levels
        }

        pub fn root(&self) -> Digest50 {
            self.levels()[SPINE_OUTBOX_DEPTH][0]
        }

        /// The siblings of slot `index`, lowest level first.
        pub fn siblings(&self, index: usize) -> Option<[Digest50; SPINE_OUTBOX_DEPTH]> {
            (index < self.leaves.len()).then(|| {
                let levels = self.levels();
                core::array::from_fn(|t| levels[t][(index >> t) ^ 1])
            })
        }
    }

    /// The root slot `index` reaches from `leaf` through `siblings` (lowest level first).
    pub fn climb(leaf: &Digest50, index: usize, siblings: &[Digest50; SPINE_OUTBOX_DEPTH]) -> Digest50 {
        let mut cur = *leaf;
        for (t, sib) in siblings.iter().enumerate() {
            cur = if (index >> t) & 1 == 1 { node_digest(sib, &cur) } else { node_digest(&cur, sib) };
        }
        cur
    }

    /// Fill the Lean `emitTurboShake12Commit` words of the one-block message `msg` at `base`
    /// (the padded state, the state after each of 12 rounds, the 16-bit tail) and return the
    /// seven digest words.
    fn put_commit(w: &mut [u64], base: usize, msg: &[u8]) -> [u64; 7] {
        debug_assert!(msg.len() < RATE);
        let mut block = [0u8; 200];
        block[..msg.len()].copy_from_slice(msg);
        block[msg.len()] ^= DOMAIN_IDEAL_ORACLE;
        block[RATE - 1] ^= 0x80;
        let mut st = [0u64; 25];
        for (limb, chunk) in st.iter_mut().zip(block.chunks_exact(8)) {
            *limb = u64::from_le_bytes(chunk.try_into().expect("8"));
        }
        w[base..base + 25].copy_from_slice(&st);
        for (r, rc) in RC[RC.len() - 12..].iter().enumerate() {
            round(&mut st, *rc);
            w[base + 25 * (r + 1)..base + 25 * (r + 2)].copy_from_slice(&st);
        }
        w[base + 325] = st[6] & 0xFFFF;
        core::array::from_fn(|k| if k < 6 { st[k] } else { st[6] & 0xFFFF })
    }

    fn msg2<const A: usize, const B: usize>(tag: &[u8], a: &[u64; A], b: &[u64; B]) -> Vec<u8> {
        let mut m = tag.to_vec();
        m.extend(a.iter().chain(b.iter()).flat_map(|w| w.to_le_bytes()));
        m
    }

    /// The word trace of `prefixSpineSlabCircuit 4` for the statement "the region `leaf` sits at
    /// slot `index` under `siblings`, unchanged": both sides climb the same leaf, every level is
    /// active, and the binding commits `salt` and the leaf twice. Its public words
    /// ([`SPINE_OUTBOX_PUB_WORD_INDEX`]) are the reached root twice and
    /// [`binding_tag`]`(salt, leaf, leaf)`.
    pub fn spine_outbox_witness(leaf: &Digest50, index: usize, siblings: &[Digest50; SPINE_OUTBOX_DEPTH], salt: &[u64; 4]) -> Vec<u64> {
        let region = digest50_to_words(leaf);
        let mut w = alloc::vec![0u64; SPINE_OUTBOX_WORDS];
        w[..7].copy_from_slice(&region);
        w[7..14].copy_from_slice(&region);
        w[SALT_W..SALT_W + 4].copy_from_slice(salt);
        let s = put_commit(&mut w, S_C, &msg2(SALT_TAG, salt, &region));
        put_commit(&mut w, B_C, &msg2(BIND_TAG, &s, &region));
        let mut cur = region;
        for (t, sib) in siblings.iter().enumerate() {
            let lv = LV_BASE + LVL_W * t;
            let bit = (index >> t) & 1 == 1;
            let sib = digest50_to_words(sib);
            w[lv] = u64::MAX;
            w[lv + 1] = if bit { u64::MAX } else { 0 };
            w[lv + 2..lv + 9].copy_from_slice(&sib);
            let (l, r) = if bit { (sib, cur) } else { (cur, sib) };
            let mut node = cur;
            for side in 0..2 {
                let sd = lv + 9 + SIDE_W * side;
                w[sd..sd + 7].copy_from_slice(&l);
                w[sd + 7..sd + 14].copy_from_slice(&r);
                node = put_commit(&mut w, sd + 14, &msg2(NODE_TAG, &l, &r));
                w[sd + 14 + COMMIT_WORDS..sd + SIDE_W].copy_from_slice(&node);
            }
            cur = node;
        }
        w
    }

    /// The public words of a trace, in the circuit's order.
    pub fn witness_public_words(w: &[u64]) -> Option<[u64; SPINE_OUTBOX_PUB_WORDS]> {
        if w.len() != SPINE_OUTBOX_WORDS {
            return None;
        }
        Some(SPINE_OUTBOX_PUB_WORD_INDEX.map(|i| w[i as usize]))
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;

    fn claim(tree: &SpineOutboxTree, n: u8) -> SpineOutboxClaim {
        SpineOutboxClaim { vault: [1; 32], outbox_root: tree.root(), recipient: [n; 32], amount_lamports: 1000 + n as u64, payout_nonce: [0x40 + n; 32] }
    }

    #[test]
    fn a_payout_statement_is_its_leaf_under_the_root_bound_to_the_program() {
        let program = [7u8; 32];
        let mut tree = SpineOutboxTree::new();
        let leaves: [Digest50; 5] = core::array::from_fn(|n| payout_leaf(&[1; 32], &[n as u8; 32], 1000 + n as u64, &[0x40 + n as u8; 32]));
        for leaf in &leaves {
            tree.push(*leaf).unwrap();
        }
        for (i, leaf) in leaves.iter().enumerate() {
            let c = claim(&tree, i as u8);
            assert_eq!(c.leaf(), *leaf);
            let sib = tree.siblings(i).unwrap();
            assert_eq!(climb(leaf, i, &sib), tree.root());
            // The trace's public words are the statement's.
            let w = spine_outbox_witness(leaf, i, &sib, &c.salt(&program));
            assert_eq!(witness_public_words(&w).unwrap(), c.public_words(&program));
            // The body round-trips, and a `50 B` root the `32 B` root does not name is refused.
            let body = encode_spine_claim_body(&c);
            assert_eq!(decode_spine_claim_body(&body), Some((outbox_root32(&c.outbox_root), c.amount_lamports, c.payout_nonce, c.outbox_root)));
            let mut bad = body;
            bad[72] ^= 1;
            assert_eq!(decode_spine_claim_body(&bad), None);
            assert_eq!(decode_spine_claim_body(&body[..72]), None);
        }
        assert_eq!(tree.siblings(5), None);

        // Every field, the root and the program move the statement.
        let c = claim(&tree, 2);
        let base = c.statements_root(&program);
        let variants = [
            SpineOutboxClaim { vault: [2; 32], ..c },
            SpineOutboxClaim { recipient: [9; 32], ..c },
            SpineOutboxClaim { amount_lamports: c.amount_lamports + 1, ..c },
            SpineOutboxClaim { payout_nonce: [9; 32], ..c },
            SpineOutboxClaim { outbox_root: [9; 50], ..c },
        ];
        for v in variants {
            assert_ne!(v.statements_root(&program), base);
        }
        assert_ne!(c.statements_root(&[8; 32]), base);

        // A leaf that is not in the tree does not climb to its root from any slot.
        let stranger = payout_leaf(&[1; 32], &[0x77; 32], 5, &[0x55; 32]);
        for i in 0..5 {
            assert_ne!(climb(&stranger, i, &tree.siblings(i).unwrap()), tree.root());
        }
        // The public word indices are distinct words of the trace.
        let mut idx = SPINE_OUTBOX_PUB_WORD_INDEX;
        idx.sort_unstable();
        assert!(idx.windows(2).all(|p| p[0] < p[1]) && (idx[20] as usize) < SPINE_OUTBOX_WORDS);
        // A full tree takes no more.
        let mut full = SpineOutboxTree::new();
        for n in 0..SPINE_OUTBOX_LEAVES {
            assert_eq!(full.push([n as u8 + 1; 50]), Some(n));
        }
        assert_eq!(full.push([0xFF; 50]), None);
    }
}
