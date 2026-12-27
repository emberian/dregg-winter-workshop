// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGPOOL5` JoinSplit for the EVM vault (`DreggFiVault`): `KECCAK256` note commitments and
//! 4-ary tree, three output notes (the relayer is paid with the shielded `cm_out[2]`), 128-bit
//! amounts, and the `SpendParams` statement of `spendPrivate`.
//!
//! The circuit is `PanZk.Pool.Pool5JoinSplitEvm.pool5JoinSplitEvmCircuit d` (Lean, emitted as
//! `artifacts/pool5_joinsplit_evm_keccak256_d{d}.wprg.gz`); this module computes its statement and
//! the exact witness trace in the Lean allocation order. The hashes the vault recomputes on chain
//! are byte for byte those of `Dreggference.Evm.DreggFiVaultHelpers`:
//!
//! * note `keccak256("DRGPN5K" || asset || uint128 amount || owner_root || app_tag || bytes24 salt)`
//!   ([`evm_note_commitment`], `143 B`, two rate blocks);
//! * node `keccak256("DRGQN5K" || c0 || c1 || c2 || c3)` ([`evm_quad_node`], `135 B`, one block).
//!
//! Key, owner and nullifier derivations are those of [`crate::pool5`] (one-block `TurboSHAKE256`);
//! the vault never recomputes them.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::anon_pool::keccak256_hash as keccak256;
use crate::statement::{encode_public_io_words, single_statement_root};
#[cfg(feature = "alloc")]
use dsig_field::keccak::{round, RC, RC12};

#[cfg(feature = "alloc")]
use crate::pool5::{
    absorb_one_block, pool5_input_index, pool5_nullifier, pool5_owner_root, pool5_pk_prf, Pool5Error,
    POOL5_NULLIFIER_TAG, POOL5_OWNER_TAG, POOL5_PK_TAG,
};
#[cfg(feature = "alloc")]
use crate::pool5_joinsplit::carry_word;
#[cfg(feature = "alloc")]
use crate::pool_spend::QuadStep;

/// `DreggFiVaultHelpers.eNoteCommitment` tag.
pub const EVM_NOTE_TAG: &[u8; 7] = b"DRGPN5K";
/// `DreggFiVaultHelpers.eQuadNodeHash` tag.
pub const EVM_NODE_TAG: &[u8; 7] = b"DRGQN5K";
/// `DreggFiVaultHelpers.eEvmPoolScope` tag.
pub const EVM_SCOPE_TAG: &[u8; 21] = b"DRGPOOL5/EVM/SCOPE/v1";
/// `DreggFiVault.eSpendStatementsRootAt4` tag.
pub const EVM_SPEND_TAG: &[u8; 21] = b"DRGPOOL5/EVM/SPEND/v1";

/// Public words: the 11 `bytes32` statement fields, 4 words each.
pub const POOL5_JS_EVM_PUB_WORDS: usize = 44;
/// Public I/O bytes: `count_le16 || (idx_le16 || val_le64) * 44`.
pub const POOL5_JS_EVM_PUB_IO_BYTES: usize = 2 + 10 * POOL5_JS_EVM_PUB_WORDS;
/// Byte length of a vault note preimage.
pub const EVM_NOTE_PREIMAGE_LEN: usize = 7 + 32 + 16 + 32 + 32 + 24;

/// Words of one `Keccak-f[1600]` slot (25 states of 25 limbs).
pub const KECCAK_F_SLOT_WORDS: usize = 625;
/// Words of one one-block `TurboSHAKE256` slot (13 states of 25 limbs).
pub const TSHAKE_SLOT_WORDS: usize = 325;

/// `KECCAK256` permutations of the circuit at depth `d`: `2 + d` per input, `2` per output.
pub const fn pool5_js_evm_k256_slots(depth: usize) -> usize {
    2 * (2 + depth) + 6
}

/// Witness words of `pool5JoinSplitEvmCircuit d`: `8,419 + 1,290 d`.
pub const fn pool5_js_evm_words(depth: usize) -> usize {
    8_419 + 1_290 * depth
}

/// Depths whose circuit fits the `2^14`-word EVM tier limit of the slab prover and verifier
/// (`dsig_solana_wire::pcs::BaseFoldParams::evm`): `d <= 6`.
pub const POOL5_JS_EVM_MAX_DEPTH: usize = 6;

const _: () = assert!(pool5_js_evm_words(POOL5_JS_EVM_MAX_DEPTH) <= 1 << 14);
const _: () = assert!(pool5_js_evm_words(POOL5_JS_EVM_MAX_DEPTH + 1) > 1 << 14);

/// Hash family of a `DRGPOOL5` note tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pool5HashMode {
    /// One-block `TurboSHAKE256` (`Keccak-p[1600, 12]`): the Solana pool and
    /// `pool5JoinSplitCircuit` (`crate::pool_spend::quad_node_hash`, `"DRGPQN1"`).
    TurboShake12,
    /// `KECCAK256` (`Keccak-f[1600]`, 24 rounds): the EVM vault and `pool5JoinSplitEvmCircuit`
    /// ([`evm_quad_node`], `"DRGQN5K"`).
    Keccak256Evm,
}

impl Pool5HashMode {
    /// Parent of four children in this tree.
    pub fn quad_node(self, children: &[[u8; 32]; 4]) -> [u8; 32] {
        match self {
            Self::TurboShake12 => crate::pool_spend::quad_node_hash(children),
            Self::Keccak256Evm => evm_quad_node(children),
        }
    }

    /// Root of the empty depth-`depth` tree (empty leaf: 32 zero bytes).
    pub fn empty_root(self, depth: usize) -> [u8; 32] {
        let mut z = [0u8; 32];
        for _ in 0..depth {
            z = self.quad_node(&[z; 4]);
        }
        z
    }
}

/// `DreggFiVaultHelpers.eNoteCommitment(asset, amount, owner_root, app_tag, salt24)`.
pub fn evm_note_commitment(
    asset: &[u8; 32],
    amount: u128,
    owner_root: &[u8; 32],
    app_tag: &[u8; 32],
    salt: &[u8; 24],
) -> [u8; 32] {
    keccak256(&evm_note_preimage(asset, amount, owner_root, app_tag, salt))
}

/// The `143 B` packed preimage of [`evm_note_commitment`].
pub fn evm_note_preimage(
    asset: &[u8; 32],
    amount: u128,
    owner_root: &[u8; 32],
    app_tag: &[u8; 32],
    salt: &[u8; 24],
) -> [u8; EVM_NOTE_PREIMAGE_LEN] {
    let mut m = [0u8; EVM_NOTE_PREIMAGE_LEN];
    m[0..7].copy_from_slice(EVM_NOTE_TAG);
    m[7..39].copy_from_slice(asset);
    m[39..55].copy_from_slice(&amount.to_be_bytes());
    m[55..87].copy_from_slice(owner_root);
    m[87..119].copy_from_slice(app_tag);
    m[119..143].copy_from_slice(salt);
    m
}

/// `DreggFiVaultHelpers.eQuadNodeHash(c0, c1, c2, c3)`.
pub fn evm_quad_node(children: &[[u8; 32]; 4]) -> [u8; 32] {
    let mut m = [0u8; 7 + 128];
    m[0..7].copy_from_slice(EVM_NODE_TAG);
    for (i, c) in children.iter().enumerate() {
        m[7 + 32 * i..7 + 32 * (i + 1)].copy_from_slice(c);
    }
    keccak256(&m)
}

/// `DreggFiVaultHelpers.eEvmPoolScope(chainId, vault, poolId)`.
pub fn evm_pool_scope(chain_id: u64, vault: &[u8; 20], pool_id: &[u8; 32]) -> [u8; 32] {
    let mut m = [0u8; 21 + 8 + 20 + 32];
    m[0..21].copy_from_slice(EVM_SCOPE_TAG);
    m[21..29].copy_from_slice(&chain_id.to_be_bytes());
    m[29..49].copy_from_slice(vault);
    m[49..81].copy_from_slice(pool_id);
    keccak256(&m)
}

/// `bytes32(uint256(uint160(a)))`.
pub fn address_word(a: &[u8; 20]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[12..].copy_from_slice(a);
    out
}

/// A vault note (`uint128` amount).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvmNote {
    pub asset: [u8; 32],
    pub amount: u128,
    pub owner_root: [u8; 32],
    pub app_tag: [u8; 32],
    pub salt: [u8; 24],
}

impl EvmNote {
    /// A standard note (`app_tag = 0`).
    pub const fn standard(asset: [u8; 32], amount: u128, owner_root: [u8; 32], salt: [u8; 24]) -> Self {
        Self { asset, amount, owner_root, app_tag: [0u8; 32], salt }
    }

    pub fn commitment(&self) -> [u8; 32] {
        evm_note_commitment(&self.asset, self.amount, &self.owner_root, &self.app_tag, &self.salt)
    }

    pub fn is_standard(&self) -> bool {
        self.app_tag == [0u8; 32]
    }
}

/// Public statement of `pool5JoinSplitEvmCircuit`: `spendPrivate`'s `SpendParams` and the vault's
/// `poolScope`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5JoinSplitEvmPublic {
    pub pool_scope: [u8; 32],
    pub pool_root: [u8; 32],
    pub nf0: [u8; 32],
    pub nf1: [u8; 32],
    pub cm_out: [[u8; 32]; 3],
    pub pub_asset: [u8; 32],
    pub pub_out: u128,
    pub recipient: [u8; 20],
    pub memo_hash: [u8; 32],
}

impl Pool5JoinSplitEvmPublic {
    /// The 11 statement fields as `bytes32` memory words, `EvmJsPubWires` order.
    pub fn fields(&self) -> [[u8; 32]; 11] {
        let mut pub_out = [0u8; 32];
        pub_out[16..].copy_from_slice(&self.pub_out.to_be_bytes());
        [
            self.pool_scope,
            self.pool_root,
            self.nf0,
            self.nf1,
            self.cm_out[0],
            self.cm_out[1],
            self.cm_out[2],
            self.pub_asset,
            pub_out,
            address_word(&self.recipient),
            self.memo_hash,
        ]
    }

    /// The `44` public words: word `4 k + i` is bytes `8 i ..< 8 i + 8` of field `k`, little-endian.
    pub fn public_words(&self) -> [u64; POOL5_JS_EVM_PUB_WORDS] {
        let f = self.fields();
        core::array::from_fn(|j| {
            let (k, i) = (j / 4, j % 4);
            u64::from_le_bytes(f[k][8 * i..8 * i + 8].try_into().unwrap())
        })
    }

    /// Verifier public-I/O block `count_le16 || (idx_le16 || val_le64) * 44`.
    pub fn public_io(&self) -> [u8; POOL5_JS_EVM_PUB_IO_BYTES] {
        encode_public_io_words(&self.public_words())
    }

    /// Slab verifier statements root `keccak256(1_le16 || keccak256(public_io))`.
    pub fn statements_root(&self) -> [u8; 32] {
        single_statement_root(&self.public_io())
    }

    /// `DreggFiVault.eSpendStatementsRootAt4`: the digest the vault passes to its verifier.
    pub fn vault_spend_digest(&self) -> [u8; 32] {
        let mut m = [0u8; EVM_SPEND_TAG.len() + 8 * 32 + 16 + 20 + 32];
        let mut at = 0usize;
        let mut put = |b: &[u8]| {
            m[at..at + b.len()].copy_from_slice(b);
            at += b.len();
        };
        put(EVM_SPEND_TAG);
        put(&self.pool_scope);
        put(&self.pool_root);
        put(&self.nf0);
        put(&self.nf1);
        put(&self.cm_out[0]);
        put(&self.cm_out[1]);
        put(&self.cm_out[2]);
        put(&self.pub_asset);
        put(&self.pub_out.to_be_bytes());
        put(&self.recipient);
        put(&self.memo_hash);
        debug_assert_eq!(at, m.len());
        keccak256(&m)
    }
}

/// One input slot: a real vault note at `leaf_idx` (opened by `path`) or a zero-value dummy.
#[cfg(feature = "alloc")]
#[derive(Clone)]
pub struct Pool5JoinSplitEvmInput {
    pub is_dummy: bool,
    pub sk_spend: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub note: EvmNote,
    /// Tree position (`< 4^depth`), whose base-4 digits are the path positions. The trace's
    /// leaf-index word and the nullifier use [`Self::index_word`].
    pub leaf_idx: u64,
    /// Merkle path, bottom level first (`path[t]` climbs from level `t` to `t + 1`).
    pub path: Vec<QuadStep>,
}

#[cfg(feature = "alloc")]
impl Pool5JoinSplitEvmInput {
    /// The leaf-index word the circuit holds: the position, with bit `63` set for a dummy.
    pub const fn index_word(&self) -> u64 {
        pool5_input_index(self.leaf_idx, self.is_dummy)
    }
}

#[cfg(feature = "alloc")]
impl core::fmt::Debug for Pool5JoinSplitEvmInput {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Pool5JoinSplitEvmInput")
            .field("is_dummy", &self.is_dummy)
            .field("note", &self.note)
            .field("leaf_idx", &self.leaf_idx)
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "alloc")]
impl Drop for Pool5JoinSplitEvmInput {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.sk_spend.zeroize();
    }
}

/// Witness of a vault spend: two inputs, three outputs, the public withdrawal.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct Pool5JoinSplitEvmWitness {
    pub depth: usize,
    pub pool_scope: [u8; 32],
    pub pool_root: [u8; 32],
    pub tx_asset: [u8; 32],
    pub inputs: [Pool5JoinSplitEvmInput; 2],
    /// `out[0]`: any `app_tag`. `out[1]`, `out[2]`: standard notes; `out[2]` pays the relayer.
    pub outputs: [EvmNote; 3],
    /// Public withdrawal to `recipient` (`0` for a private transfer).
    pub pub_out: u128,
    pub recipient: [u8; 20],
    pub memo_hash: [u8; 32],
}

/// Statement, the three output notes, and the zeroizing witness trace.
#[cfg(feature = "alloc")]
pub type Pool5JoinSplitEvmStatementAndTrace =
    (Pool5JoinSplitEvmPublic, [EvmNote; 3], zeroize::Zeroizing<Vec<u64>>);

// Matches Pool5JoinSplitEvm.Ports.physical. Each initial capacity is
// shared with the constrained zero or the preceding output.
const FULL: usize = pool5_js_evm_k256_slots(16);
const SHORT: usize = 6;
const ZERO: usize = pool5_js_evm_words(16) - FULL * KECCAK_F_SLOT_WORDS - SHORT * TSHAKE_SLOT_WORDS;
const K_START: usize = ZERO + 1;
const T_START: usize = K_START + FULL * 67;
/// Actual depth-16 table length, before padding to 4096 words.
pub const POOL5_JS_EVM_PORT_WORDS: usize = T_START + SHORT * 42;

/// JSP2 appends the odd six-round checkpoints without relocating any JSP1 words.
pub const POOL5_JS_EVM_QUARTER_WORDS: usize = POOL5_JS_EVM_PORT_WORDS + (2 * FULL + SHORT) * 25;

/// Ordered permutation ports and ordinary constraints emitted together by Lean.
#[cfg(feature = "std")]
pub fn pool5_js_evm_ports() -> &'static [u8] {
    static RAW: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    RAW.get_or_init(|| decode_ports(include_bytes!("../artifacts/pool5_joinsplit_evm_d16.jsp.gz")))
}

#[cfg(feature = "std")]
pub fn pool5_js_evm_quarter_ports() -> &'static [u8] {
    static RAW: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    RAW.get_or_init(|| decode_ports(include_bytes!("../artifacts/pool5_joinsplit_evm_d16_q.jsp.gz")))
}

#[cfg(feature = "std")]
fn decode_ports(gz: &[u8]) -> Vec<u8> {
    use std::io::Read;
    let mut raw = Vec::new();
    flate2::read::GzDecoder::new(gz).read_to_end(&mut raw).expect("embedded Lean JoinSplit ports");
    raw
}

#[cfg(feature = "alloc")]
#[derive(Default, Clone, Copy, PartialEq, Eq)]
enum TraceLayout {
    #[default]
    Flat,
    Halves,
    Quarters,
}

#[derive(Default)]
#[cfg(feature = "alloc")]
struct EvmTrace {
    w: zeroize::Zeroizing<Vec<u64>>,
    layout: TraceLayout,
    cursor: usize,
    full: usize,
    short: usize,
}

#[cfg(feature = "alloc")]
fn words_of_32(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

#[cfg(feature = "alloc")]
fn limbs_to_32(st: &[u64; 25]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    out
}

#[cfg(feature = "alloc")]
impl EvmTrace {
    fn push(&mut self, x: u64) {
        self.extend(&[x]);
    }
    fn extend(&mut self, words: &[u64]) {
        if self.layout != TraceLayout::Flat {
            let end = self.cursor + words.len();
            self.w[self.cursor..end].copy_from_slice(words);
            self.cursor = end;
        } else {
            self.w.extend_from_slice(words);
        }
    }
    fn push32(&mut self, v: &[u8; 32]) {
        self.extend(&words_of_32(v));
    }
    fn push24(&mut self, v: &[u8; 24]) {
        for i in 0..3 {
            self.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
        }
    }

    /// Stream states directly into the flat, JSP1 or JSP2 witness.
    fn permute(&mut self, st: &mut [u64; 25], full: bool) {
        let rounds = if full { &RC[..] } else { &RC12[..] };
        if self.layout == TraceLayout::Flat {
            self.extend(st);
            for &rc in rounds {
                round(st, rc);
                self.extend(st);
            }
            return;
        }
        let mut offset = if full {
            self.full += 1;
            K_START + (self.full - 1) * 67
        } else {
            self.short += 1;
            T_START + (self.short - 1) * 42
        };
        self.w[offset..offset + 17].copy_from_slice(&st[..17]);
        offset += 17;
        for (i, quarter) in rounds.chunks_exact(6).enumerate() {
            for &rc in quarter {
                round(st, rc);
            }
            if i % 2 == 1 {
                self.w[offset..offset + 25].copy_from_slice(st);
                offset += 25;
            } else if self.layout == TraceLayout::Quarters {
                let slot = if full { 2 * (self.full - 1) + i / 2 } else { 2 * FULL + self.short - 1 };
                let start = POOL5_JS_EVM_PORT_WORDS + 25 * slot;
                self.w[start..start + 25].copy_from_slice(st);
            }
        }
    }

    fn tshake(&mut self, tag: &[u8], body: &[u8]) -> [u8; 32] {
        let mut st = absorb_one_block(tag, body);
        self.permute(&mut st, false);
        limbs_to_32(&st)
    }

    fn keccak256(&mut self, msg: &[u8]) -> [u8; 32] {
        let blocks = msg.chunks_exact(136);
        let rest = blocks.remainder();
        // Always append a block, even for an empty remainder. At 135 bytes the flags share a byte.
        let mut last = [0u8; 136];
        last[..rest.len()].copy_from_slice(rest);
        last[rest.len()] ^= 0x01;
        last[135] ^= 0x80;
        let mut st = [0u64; 25];
        for blk in blocks.chain(core::iter::once(&last[..])) {
            for (j, limb) in blk.chunks_exact(8).enumerate() {
                st[j] ^= u64::from_le_bytes(limb.try_into().unwrap());
            }
            self.permute(&mut st, true);
        }
        let out = limbs_to_32(&st);
        debug_assert_eq!(out, keccak256(msg));
        out
    }

    /// `bswap64W`: `p56, p40, p24, v`.
    fn bswap(&mut self, x: u64) -> u64 {
        let r8 = x.rotate_right(8);
        let p56 = (x.rotate_right(56) ^ r8) & 0x0000_00FF_0000_00FF;
        let p40 = (x.rotate_right(40) ^ r8) & 0x0000_FF00_0000_FF00;
        let p24 = (x.rotate_right(24) ^ r8) & 0x00FF_0000_00FF_0000;
        let v = r8 ^ p56 ^ p40 ^ p24;
        debug_assert_eq!(v, x.swap_bytes());
        self.extend(&[p56, p40, p24, v]);
        v
    }

    /// `u128BeW`: the two big-endian message words of `(hi, lo)`.
    fn u128_be(&mut self, v: u128) -> [u64; 2] {
        [self.bswap((v >> 64) as u64), self.bswap(v as u64)]
    }

    /// `add128W`: `c1, sLo, c2, sHi` (wrapping; the circuit refuses a carry out).
    fn add128(&mut self, a: u128, b: u128) -> u128 {
        let (a_hi, a_lo) = ((a >> 64) as u64, a as u64);
        let (b_hi, b_lo) = ((b >> 64) as u64, b as u64);
        let c1 = carry_word(a_lo, b_lo, false);
        let s_lo = a_lo.wrapping_add(b_lo);
        let k = (c1 >> 63) != 0;
        let c2 = carry_word(a_hi, b_hi, k);
        let s_hi = a_hi.wrapping_add(b_hi).wrapping_add(u64::from(k));
        self.extend(&[c1, s_lo, c2, s_hi]);
        (u128::from(s_hi) << 64) | u128::from(s_lo)
    }

    /// `isNonZeroMaskW`: `c, m`.
    fn nonzero_mask(&mut self, x: u64) -> u64 {
        let c = carry_word(x, u64::MAX, false);
        let m = ((c as i64) >> 63) as u64;
        self.extend(&[c, m]);
        m
    }

    /// `nonZero128MaskW`: `u, t`, then `isNonZeroMaskW t`.
    fn nonzero128_mask(&mut self, v: u128) -> u64 {
        let (hi, lo) = ((v >> 64) as u64, v as u64);
        self.extend(&[hi & lo, hi | lo]);
        self.nonzero_mask(hi | lo)
    }
}

#[cfg(feature = "alloc")]
impl Pool5JoinSplitEvmWitness {
    /// Check every statement invariant the circuit enforces, then build the statement, the output
    /// notes and the witness trace.
    pub fn build_statement_and_trace(&self) -> Result<Pool5JoinSplitEvmStatementAndTrace, Pool5Error> {
        self.build_with_layout(TraceLayout::Flat)
    }

    /// Depth-16 checkpointed witness for the mixed Keccak coprocessor.
    pub fn build_port_trace(&self) -> Result<Pool5JoinSplitEvmStatementAndTrace, Pool5Error> {
        self.build_with_layout(TraceLayout::Halves)
    }

    /// Depth-16 JSP2 witness with checkpoints every six rounds.
    pub fn build_quarter_trace(&self) -> Result<Pool5JoinSplitEvmStatementAndTrace, Pool5Error> {
        self.build_with_layout(TraceLayout::Quarters)
    }

    fn build_with_layout(&self, layout: TraceLayout) -> Result<Pool5JoinSplitEvmStatementAndTrace, Pool5Error> {
        if self.depth == 0 || self.depth > 31 || (layout != TraceLayout::Flat && self.depth != 16) {
            return Err(Pool5Error::InvalidDepth);
        }
        let max_idx = 1u64 << (2 * self.depth);
        for inp in &self.inputs {
            if inp.path.len() != self.depth {
                return Err(Pool5Error::MerklePathMismatch);
            }
            if inp.leaf_idx >= max_idx {
                return Err(Pool5Error::LeafIndexOutOfRange);
            }
            for (t, step) in inp.path.iter().enumerate() {
                if u64::from(step.position) != (inp.leaf_idx >> (2 * t)) & 3 {
                    return Err(Pool5Error::MerklePathMismatch);
                }
            }
            let owner = pool5_owner_root(&pool5_pk_prf(&inp.sk_spend), &inp.guardian_policy_root);
            if inp.is_dummy {
                if inp.note.amount != 0 {
                    return Err(Pool5Error::ConservationViolation);
                }
            } else {
                if inp.note.asset != self.tx_asset {
                    return Err(Pool5Error::AssetMismatch);
                }
                if !inp.note.is_standard() {
                    return Err(Pool5Error::NonStandardNoteInSpend);
                }
                if inp.note.owner_root != owner {
                    return Err(Pool5Error::OwnerRootMismatch);
                }
                let cm = EvmNote { owner_root: owner, ..inp.note }.commitment();
                if evm_path_root(&cm, &inp.path) != self.pool_root {
                    return Err(Pool5Error::MerklePathMismatch);
                }
            }
        }
        for (j, out) in self.outputs.iter().enumerate() {
            if out.asset != self.tx_asset {
                return Err(Pool5Error::AssetMismatch);
            }
            if j > 0 && !out.is_standard() {
                return Err(Pool5Error::NonStandardNoteInSpend);
            }
        }
        let in_sum = self.inputs[0]
            .note
            .amount
            .checked_add(self.inputs[1].note.amount)
            .ok_or(Pool5Error::Overflow)?;
        let out_sum = self.outputs[0]
            .amount
            .checked_add(self.outputs[1].amount)
            .and_then(|s| s.checked_add(self.outputs[2].amount))
            .and_then(|s| s.checked_add(self.pub_out))
            .ok_or(Pool5Error::Overflow)?;
        if in_sum != out_sum {
            return Err(Pool5Error::ConservationViolation);
        }
        let (stmt, trace) = self.trace_with_layout(layout);
        if stmt.nf0 == stmt.nf1 {
            return Err(Pool5Error::DuplicateNullifier);
        }
        Ok((stmt, self.outputs, trace))
    }

    /// The statement and trace computed from this witness as given, with no validity check: a
    /// witness that breaks an invariant yields a trace that violates the circuit's rows.
    pub fn trace_unchecked(&self) -> (Pool5JoinSplitEvmPublic, zeroize::Zeroizing<Vec<u64>>) {
        self.trace_with_layout(TraceLayout::Flat)
    }

    fn trace_with_layout(&self, layout: TraceLayout) -> (Pool5JoinSplitEvmPublic, zeroize::Zeroizing<Vec<u64>>) {
        let mut tr = EvmTrace {
            w: zeroize::Zeroizing::new(match layout {
                TraceLayout::Flat => Vec::with_capacity(pool5_js_evm_words(self.depth)),
                TraceLayout::Halves => alloc::vec![0; POOL5_JS_EVM_PORT_WORDS],
                TraceLayout::Quarters => alloc::vec![0; POOL5_JS_EVM_QUARTER_WORDS],
            }),
            layout,
            ..Default::default()
        };
        // Reserve `allocEvmJsPub` in place. The trace yields its nullifiers and
        // output commitments, so we can fill these words without hashing twice.
        tr.extend(&[0; POOL5_JS_EVM_PUB_WORDS]);
        tr.push32(&self.tx_asset);

        // `evmJsInputW` for inputs 0 and 1:
        let mut in_vals = [0u128; 2];
        let mut nfs = [[0u8; 32]; 2];
        for (i, inp) in self.inputs.iter().enumerate() {
            let dummy = if inp.is_dummy { u64::MAX } else { 0 };
            tr.push(dummy);
            tr.push(!dummy);
            tr.push32(&inp.sk_spend);
            tr.push32(&inp.guardian_policy_root);
            tr.push32(&inp.note.asset);
            tr.push((inp.note.amount >> 64) as u64);
            tr.push(inp.note.amount as u64);
            tr.push32(&inp.note.app_tag);
            tr.push24(&inp.note.salt);
            tr.push(inp.index_word());

            let pk = tr.tshake(POOL5_PK_TAG, &inp.sk_spend);
            let mut own_body = [0u8; 64];
            own_body[..32].copy_from_slice(&pk);
            own_body[32..].copy_from_slice(&inp.guardian_policy_root);
            let owner = tr.tshake(POOL5_OWNER_TAG, &own_body);
            tr.u128_be(inp.note.amount);
            let cm = tr.keccak256(&evm_note_preimage(
                &inp.note.asset,
                inp.note.amount,
                &owner,
                &inp.note.app_tag,
                &inp.note.salt,
            ));
            let mut nf_body = [0u8; 104];
            nf_body[0..32].copy_from_slice(&inp.sk_spend);
            nf_body[32..64].copy_from_slice(&cm);
            nf_body[64..72].copy_from_slice(&inp.index_word().to_le_bytes());
            nf_body[72..104].copy_from_slice(&self.pool_scope);
            nfs[i] = tr.tshake(POOL5_NULLIFIER_TAG, &nf_body);
            debug_assert_eq!(nfs[i], pool5_nullifier(&inp.sk_spend, &cm, inp.index_word(), &self.pool_scope));

            let mut cur = cm;
            for (t, step) in inp.path.iter().enumerate() {
                let pos = ((inp.leaf_idx >> (2 * t)) & 3) as u8;
                for p in 0..4u8 {
                    tr.push(if p == pos { u64::MAX } else { 0 });
                }
                let children = QuadStep { position: pos, siblings: step.siblings }.children(&cur);
                let mut body = [0u8; 7 + 128];
                body[..7].copy_from_slice(EVM_NODE_TAG);
                for (p, c) in children.iter().enumerate() {
                    tr.push32(c);
                    body[7 + 32 * p..7 + 32 * (p + 1)].copy_from_slice(c);
                }
                cur = tr.keccak256(&body);
            }
            in_vals[i] = inp.note.amount;
        }

        // `assertNeqVec4 nf0 nf1`: `diff(4) + 4 * (carry, mask) + z01 + z23`.
        let (a, b) = (words_of_32(&nfs[0]), words_of_32(&nfs[1]));
        let diffs: [u64; 4] = core::array::from_fn(|k| a[k] ^ b[k]);
        tr.extend(&diffs);
        let mut masks = [0u64; 4];
        for k in 0..4 {
            masks[k] = tr.nonzero_mask(diffs[k]);
        }
        tr.push(!masks[0] & !masks[1]);
        tr.push(!masks[2] & !masks[3]);

        // `evmJsOutputW` for outputs 0, 1, 2:
        let mut cm_out = [[0u8; 32]; 3];
        for (j, out) in self.outputs.iter().enumerate() {
            tr.push((out.amount >> 64) as u64);
            tr.push(out.amount as u64);
            tr.push32(&out.owner_root);
            tr.push32(&out.app_tag);
            tr.push24(&out.salt);
            tr.u128_be(out.amount);
            let cm = tr.keccak256(&evm_note_preimage(
                &self.tx_asset,
                out.amount,
                &out.owner_root,
                &out.app_tag,
                &out.salt,
            ));
            // trace_unchecked must still expose a mismatched note's commitment
            // in the statement while the circuit hashes the transaction asset.
            cm_out[j] = if out.asset == self.tx_asset { cm } else { out.commitment() };
        }

        // Public withdrawal, conservation, public asset gate:
        tr.push((self.pub_out >> 64) as u64);
        tr.push(self.pub_out as u64);
        tr.u128_be(self.pub_out);
        tr.add128(in_vals[0], in_vals[1]);
        let o01 = tr.add128(self.outputs[0].amount, self.outputs[1].amount);
        let o012 = tr.add128(o01, self.outputs[2].amount);
        tr.add128(o012, self.pub_out);
        tr.nonzero128_mask(self.pub_out);

        if layout != TraceLayout::Flat {
            assert_eq!((tr.cursor, tr.full, tr.short), (ZERO, FULL, SHORT));
        } else {
            debug_assert_eq!(tr.w.len(), pool5_js_evm_words(self.depth));
        }
        let stmt = Pool5JoinSplitEvmPublic {
            pool_scope: self.pool_scope,
            pool_root: self.pool_root,
            nf0: nfs[0],
            nf1: nfs[1],
            cm_out,
            pub_asset: if self.pub_out != 0 { self.tx_asset } else { [0; 32] },
            pub_out: self.pub_out,
            recipient: self.recipient,
            memo_hash: self.memo_hash,
        };
        tr.w[..POOL5_JS_EVM_PUB_WORDS].copy_from_slice(&stmt.public_words());
        (stmt, tr.w)
    }
}

/// Root reached from leaf `cm` along `path` (bottom level first) in the vault tree.
#[cfg(feature = "alloc")]
pub fn evm_path_root(cm: &[u8; 32], path: &[QuadStep]) -> [u8; 32] {
    let mut cur = *cm;
    for step in path {
        cur = evm_quad_node(&step.children(&cur));
    }
    cur
}

/// Build a full path set after checking depth and capacity, before allocation.
/// A depth-zero block is a single leaf in the note frontier. Larger depths
/// follow the flat witness's 31-level bound. Use `evm_paths_at` for a subset.
#[cfg(feature = "alloc")]
pub fn try_evm_tree_paths(
    depth: usize,
    leaves: &[[u8; 32]],
) -> Option<([u8; 32], Vec<Vec<QuadStep>>)> {
    if depth > 31 || (leaves.len() as u64) > (1u64 << (2 * depth)) {
        return None;
    }
    Some(tree_paths(depth, leaves, leaves.len(), |i| i))
}

/// Build a tree for a statically sized fixture or a checked frontier block.
///
/// # Panics
/// Panics for depths above 31 or more than `4^depth` leaves. For variable
/// input call [`try_evm_tree_paths`] to handle invalid dimensions explicitly.
#[cfg(feature = "alloc")]
pub fn evm_tree_paths(depth: usize, leaves: &[[u8; 32]]) -> ([u8; 32], Vec<Vec<QuadStep>>) {
    try_evm_tree_paths(depth, leaves).expect("invalid EVM tree depth or capacity")
}

/// Rebuild only the requested paths from a committed prefix of NoteInserted logs.
/// The caller compares the resulting root to the vault before proving.
#[cfg(feature = "alloc")]
pub fn evm_paths_at(leaves: &[[u8; 32]], indices: &[u32]) -> Option<([u8; 32], Vec<Vec<QuadStep>>)> {
    if leaves.len() as u64 > 1 << 32 || indices.iter().any(|&i| i as usize >= leaves.len()) {
        return None;
    }
    Some(tree_paths(16, leaves, indices.len(), |i| indices[i] as usize))
}

#[cfg(feature = "alloc")]
fn tree_paths(depth: usize, leaves: &[[u8; 32]], count: usize, index: impl Fn(usize) -> usize) -> ([u8; 32], Vec<Vec<QuadStep>>) {
    if leaves.is_empty() {
        return (Pool5HashMode::Keccak256Evm.empty_root(depth), Vec::new());
    }
    let mut paths: Vec<_> = (0..count).map(|_| Vec::with_capacity(depth)).collect();
    if depth == 0 {
        return (leaves[0], paths);
    }
    let mut level = Vec::new();
    let mut zero = [0u8; 32];
    for height in 0..depth {
        let nodes = if height == 0 { leaves } else { level.as_slice() };
        for (i, path) in paths.iter_mut().enumerate() {
            let idx = ((index(i) as u64) >> (2 * height)) as usize;
            let base = idx & !3;
            let pos = (idx & 3) as u8;
            let mut siblings = [[0u8; 32]; 3];
            let mut s = 0usize;
            for p in 0..4 {
                if p != usize::from(pos) {
                    siblings[s] = nodes.get(base + p).copied().unwrap_or(zero);
                    s += 1;
                }
            }
            path.push(QuadStep { position: pos, siblings });
        }
        let parent = |group: &[[u8; 32]]| {
            let mut children = [zero; 4];
            children[..group.len()].copy_from_slice(group);
            evm_quad_node(&children)
        };
        if height == 0 {
            // Borrow the leaves. Only the first parent level needs an allocation.
            level = leaves.chunks(4).map(parent).collect();
        } else {
            // All siblings were recorded above. Writing parent i cannot
            // overwrite an unread group, which starts at 4 * (i + 1).
            let n = level.len().div_ceil(4);
            for i in 0..n {
                let end = (4 * i + 4).min(level.len());
                level[i] = parent(&level[4 * i..end]);
            }
            level.truncate(n);
        }
        if height + 1 < depth {
            zero = evm_quad_node(&[zero; 4]);
        }
    }
    (level[0], paths)
}

/// Lean-emitted `pool5JoinSplitEvmCircuit 2` (`WPRG` v1, `10,999` words, `10,967` AND rows,
/// `44` public words), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_JS_EVM_D2_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_evm_keccak256_d2.wprg.gz");

/// Lean-emitted `pool5JoinSplitEvmCircuit 6` (`WPRG` v1, `16,159` words, `16,175` AND rows,
/// `44` public words), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_JS_EVM_D6_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_evm_keccak256_d6.wprg.gz");

/// SHA-256 of the raw `WPRG` bytes emitted by Lean `emitPool5JoinSplitEvmWprg d`.
pub const POOL5_JS_EVM_WPRG_SHA256: [(usize, &str); 2] = [
    (2, "1866fbc9f427151d92aafe81804ed4488ea07d5d9c24182e655b5a176687c6bd"),
    (6, "c4b65d1cb17961fcbd4362de7572aa0587d423226c5ad21d419d958988b049bb"),
];

#[cfg(feature = "std")]
static POOL5_JS_EVM_VK: [std::sync::OnceLock<(Vec<u8>, [u8; 32])>; 2] =
    [std::sync::OnceLock::new(), std::sync::OnceLock::new()];

/// Raw Lean `WPRG` bytes of the embedded depth-`depth` circuit (`2` or `6`).
#[cfg(feature = "std")]
pub fn pool5_js_evm_wprg(depth: usize) -> Option<Vec<u8>> {
    use std::io::Read;
    let gz = match depth {
        2 => POOL5_JS_EVM_D2_WPRG_GZ,
        6 => POOL5_JS_EVM_D6_WPRG_GZ,
        _ => return None,
    };
    let mut raw = Vec::new();
    flate2::read::GzDecoder::new(gz)
        .read_to_end(&mut raw)
        .expect("embedded Lean pool5_joinsplit_evm artifact must decompress");
    Some(raw)
}

/// Verifying-key payload and its Keccak-256 digest for the embedded depth-`depth` circuit.
#[cfg(feature = "std")]
pub fn pool5_js_evm_vk(depth: usize) -> Option<&'static (Vec<u8>, [u8; 32])> {
    let cell = match depth {
        2 => &POOL5_JS_EVM_VK[0],
        6 => &POOL5_JS_EVM_VK[1],
        _ => return None,
    };
    Some(cell.get_or_init(|| {
        dsig_solana_wire::prover::encode_vk_payload(&pool5_js_evm_wprg(depth).unwrap(), &[], &[])
    }))
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use sha3::Digest as _;

    fn oracle(m: &[u8]) -> [u8; 32] {
        sha3::Keccak256::digest(m).into()
    }

    #[test]
    fn vault_hashes_match_an_independent_keccak256() {
        let asset = address_word(&[0xA0; 20]);
        let owner = [0x5Au8; 32];
        let salt = [0x3Cu8; 24];
        for amount in [0u128, 1, 1_000_000, u128::from(u64::MAX) + 7, u128::MAX] {
            let pre = evm_note_preimage(&asset, amount, &owner, &[0u8; 32], &salt);
            assert_eq!(pre.len(), 143);
            assert_eq!(&pre[39..55], &amount.to_be_bytes());
            assert_eq!(evm_note_commitment(&asset, amount, &owner, &[0u8; 32], &salt), oracle(&pre));
        }
        let kids = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let mut m = b"DRGQN5K".to_vec();
        for k in &kids {
            m.extend_from_slice(k);
        }
        assert_eq!(m.len(), 135);
        assert_eq!(evm_quad_node(&kids), oracle(&m));
        let scope = evm_pool_scope(1, &[0x11; 20], &[0x22; 32]);
        let mut s = b"DRGPOOL5/EVM/SCOPE/v1".to_vec();
        s.extend_from_slice(&1u64.to_be_bytes());
        s.extend_from_slice(&[0x11; 20]);
        s.extend_from_slice(&[0x22; 32]);
        assert_eq!(scope, oracle(&s));
    }

    /// The trace's sponge (absorb, pad `0x01 .. 0x80`, 24 rounds per block) is `KECCAK256` at the
    /// block boundaries: lengths 0, 135, 136, 143, 271 and 272.
    #[test]
    fn trace_sponge_is_keccak256_across_block_boundaries() {
        for len in [0usize, 1, 135, 136, 143, 271, 272] {
            let msg: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
            let mut tr = EvmTrace::default();
            assert_eq!(tr.keccak256(&msg), oracle(&msg), "len {len}");
            assert_eq!(tr.w.len(), KECCAK_F_SLOT_WORDS * (len / 136 + 1));
        }
    }

    use dsig_solana_wire::pcs::SolanaSecurityTier;
    use dsig_solana_wire::prover::{host_rows, host_rows_hold, prove_solana_slab_with_tier, verify_solana_slab_host};
    use dsig_solana_wire::wprg::VkView;

    const SK: [u8; 32] = [0x41; 32];
    const GUARD: [u8; 32] = [0x52; 32];

    fn owner() -> [u8; 32] {
        pool5_owner_root(&pool5_pk_prf(&SK), &GUARD)
    }

    fn asset() -> [u8; 32] {
        address_word(&[0xA0; 20])
    }

    /// Two real notes (`7e20 + 5e20`, above `2^64`) in a depth-`d` vault tree, spent into a
    /// recipient note, change, and a shielded relayer fee note, plus `pub_out`.
    fn witness(depth: usize, pub_out: u128) -> Pool5JoinSplitEvmWitness {
        let n0 = EvmNote::standard(asset(), 700_000_000_000_000_000_000, owner(), [0x11; 24]);
        let n1 = EvmNote::standard(asset(), 500_000_000_000_000_000_000, owner(), [0x22; 24]);
        let (root, paths) = evm_tree_paths(depth, &[[0x99; 32], n0.commitment(), n1.commitment()]);
        let input = |note: EvmNote, idx: u64, path: Vec<QuadStep>| Pool5JoinSplitEvmInput {
            is_dummy: false,
            sk_spend: SK,
            guardian_policy_root: GUARD,
            note,
            leaf_idx: idx,
            path,
        };
        let fee = 3_000_000_000_000_000;
        let total = n0.amount + n1.amount;
        let change = 150_000_000_000_000_000_000;
        Pool5JoinSplitEvmWitness {
            depth,
            pool_scope: evm_pool_scope(1, &[0x77; 20], &[0x01; 32]),
            pool_root: root,
            tx_asset: asset(),
            inputs: [input(n0, 1, paths[1].clone()), input(n1, 2, paths[2].clone())],
            outputs: [
                EvmNote::standard(asset(), total - change - fee - pub_out, [0xB0; 32], [0x33; 24]),
                EvmNote::standard(asset(), change, owner(), [0x44; 24]),
                EvmNote::standard(asset(), fee, [0xC0; 32], [0x55; 24]),
            ],
            pub_out,
            recipient: [0xDD; 20],
            memo_hash: [0xEE; 32],
        }
    }

    #[test]
    fn vault_spend_digest_matches_packed_abi() {
        for amount in [0, (1u128 << 65) + 1] {
            let (stmt, _, _) = witness(16, amount).build_port_trace().unwrap();
            let fields = stmt.fields();
            let mut packed = b"DRGPOOL5/EVM/SPEND/v1".to_vec();
            packed.extend_from_slice(&fields[..8].concat());
            packed.extend_from_slice(&fields[8][16..]);
            packed.extend_from_slice(&fields[9][12..]);
            packed.extend_from_slice(&fields[10]);
            assert_eq!(packed.len(), 345);
            assert_eq!(stmt.vault_spend_digest(), oracle(&packed));
        }
    }

    #[test]
    fn market_pool_evm_path_capacity_and_canonical_positions() {
        let leaves = [[1; 32], [2; 32], [3; 32], [4; 32], [5; 32]];
        let (root, paths) = try_evm_tree_paths(1, &leaves[..4]).unwrap();
        assert_eq!(paths.len(), 4);
        for (leaf, path) in leaves.iter().zip(paths) {
            assert_eq!(evm_path_root(leaf, &path), root);
        }
        assert!(try_evm_tree_paths(1, &leaves).is_none());
        assert!(try_evm_tree_paths(usize::MAX, &leaves).is_none());
        assert_eq!(try_evm_tree_paths(0, &[]).unwrap().0, [0; 32]);
        assert_eq!(try_evm_tree_paths(0, &leaves[..1]).unwrap().0, leaves[0]);
        assert!(try_evm_tree_paths(0, &leaves[..2]).is_none());
        let mut w = witness(16, 0);
        w.inputs[1].path[2].position |= 4;
        assert!(w.build_statement_and_trace().is_err());
    }

    #[test]
    fn selected_paths_match_committed_prefix() {
        let leaves: Vec<_> = (0..70).map(|i| [i; 32]).collect();
        let (root, paths) = evm_tree_paths(16, &leaves[..65]);
        let (got, selected) = evm_paths_at(&leaves[..65], &[64, 1]).unwrap();
        assert_eq!(got, root);
        assert_eq!(selected, [paths[64].clone(), paths[1].clone()]);
        assert!(evm_paths_at(&leaves[..65], &[65]).is_none());
        assert_ne!(evm_paths_at(&leaves, &[]).unwrap().0, root);
        let (got, repeated) = evm_paths_at(&leaves[..65], &[64, 0, 64]).unwrap();
        assert_eq!(got, root);
        assert_eq!(repeated, [paths[64].clone(), paths[0].clone(), paths[64].clone()]);
        assert_eq!(evm_paths_at(&[], &[]).unwrap().0, Pool5HashMode::Keccak256Evm.empty_root(16));

        // Independent dense depth-four tree with explicit zero leaves.
        for n in [0, 1, 2, 3, 4, 5, 15, 16, 17, 63, 64, 65, 70] {
            let (root, paths) = evm_tree_paths(4, &leaves[..n]);
            assert_eq!(paths.len(), n);
            let mut dense = vec![[0u8; 32]; 256];
            dense[..n].copy_from_slice(&leaves[..n]);
            for h in 0..4 {
                for (i, path) in paths.iter().enumerate() {
                    let node = i >> (2 * h);
                    let base = node & !3;
                    assert_eq!(path[h].position as usize, node % 4);
                    assert_eq!(path[h].children(&dense[node]), dense[base..base + 4]);
                }
                dense = dense.chunks_exact(4).map(|c| evm_quad_node(c.try_into().unwrap())).collect();
            }
            assert_eq!(root, dense[0], "prefix length {n}");
        }
    }

    #[test]
    fn port_trace_matches_flat_statement() {
        assert!(witness(6, 0).build_port_trace().is_err());
        assert!(witness(6, 0).build_quarter_trace().is_err());
        for amount in [0, 1u128 << 65] {
            let w = witness(16, amount);
            let (flat, _, dense) = w.build_statement_and_trace().unwrap();
            let (stmt, _, table) = w.build_port_trace().unwrap();
            assert_eq!(flat, stmt);
            assert_eq!(dense.len(), 29059);
            assert_eq!(table.len(), 3926);
            let (quarter, _, appended) = w.build_quarter_trace().unwrap();
            assert_eq!(quarter, stmt);
            assert_eq!(appended.len(), 6176);
            assert_eq!(appended[..3926], table[..]);
            assert_eq!(table[ZERO], 0);
            assert_eq!(&table[..44], &flat.public_words());
            assert_eq!(&dense[..44], &flat.public_words());
            assert_eq!(flat.cm_out, w.outputs.map(|out| out.commitment()));
            let nfs = w.inputs.each_ref().map(|inp| {
                pool5_nullifier(&inp.sk_spend, &inp.note.commitment(), inp.index_word(), &w.pool_scope)
            });
            assert_eq!([flat.nf0, flat.nf1], nfs);
        }

        // A dummy's nullifier uses the derived owner and the marked index
        // even when the supplied note owner differs.
        let mut w = witness(16, 0);
        w.outputs[0].amount -= w.inputs[1].note.amount;
        w.inputs[1].is_dummy = true;
        w.inputs[1].note.amount = 0;
        w.inputs[1].note.owner_root = [0; 32];
        let (stmt, _, _) = w.build_quarter_trace().unwrap();
        let inp = &w.inputs[1];
        let cm = EvmNote { owner_root: owner(), ..inp.note }.commitment();
        assert_eq!(stmt.nf1, pool5_nullifier(&SK, &cm, inp.leaf_idx | (1 << 63), &w.pool_scope));
    }

    fn rows_hold(depth: usize, trace: &[u64]) -> bool {
        let (vk, _) = pool5_js_evm_vk(depth).unwrap();
        host_rows_hold(&host_rows(&VkView::parse(vk).unwrap()), trace)
    }

    #[test]
    fn lean_artifacts_match_pinned_hashes_and_sizes() {
        use sha2::Digest as _;
        for (d, want) in POOL5_JS_EVM_WPRG_SHA256 {
            let raw = pool5_js_evm_wprg(d).unwrap();
            let got: [u8; 32] = sha2::Sha256::digest(&raw).into();
            let hex: alloc::string::String = got.iter().map(|b| alloc::format!("{b:02x}")).collect();
            assert_eq!(hex, want, "depth {d}");
            let vk = VkView::parse(&pool5_js_evm_vk(d).unwrap().0).unwrap();
            assert_eq!(vk.wprg.num_words, pool5_js_evm_words(d));
        }
    }

    #[test]
    fn private_transfer_with_shielded_fee_satisfies_the_lean_circuit() {
        let wit = witness(2, 0);
        let (stmt, outs, trace) = wit.build_statement_and_trace().unwrap();
        assert_eq!(trace.len(), pool5_js_evm_words(2));
        assert_eq!(&trace[..44], &stmt.public_words());
        // Nothing public about the asset or the fee: the fee is the shielded note `cm_out[2]`.
        assert_eq!(stmt.pub_out, 0);
        assert_eq!(stmt.pub_asset, [0u8; 32]);
        assert_eq!(stmt.cm_out[2], outs[2].commitment());
        assert!(rows_hold(2, &trace));
        // Conservation over 128-bit amounts above `2^64`.
        let ins: u128 = wit.inputs.iter().map(|i| i.note.amount).sum();
        let outs_sum: u128 = outs.iter().map(|o| o.amount).sum();
        assert!(ins > u128::from(u64::MAX));
        assert_eq!(ins, outs_sum + stmt.pub_out);
    }

    #[test]
    fn inflating_the_fee_note_by_one_is_unsatisfiable() {
        let mut wit = witness(2, 0);
        wit.outputs[2].amount += 1;
        assert_eq!(wit.build_statement_and_trace().err(), Some(Pool5Error::ConservationViolation));
        let (_, trace) = wit.trace_unchecked();
        assert!(!rows_hold(2, &trace));
        // Taking the extra unit from the recipient note instead balances again.
        wit.outputs[0].amount -= 1;
        let (_, _, trace) = wit.build_statement_and_trace().unwrap();
        assert!(rows_hold(2, &trace));
    }

    #[test]
    fn public_withdrawal_binds_the_note_asset() {
        let wit = witness(2, 40_000_000_000_000_000_000);
        let (stmt, _, trace) = wit.build_statement_and_trace().unwrap();
        assert_eq!(stmt.pub_asset, asset());
        assert!(rows_hold(2, &trace));
        // Claiming another asset, or no asset, for the withdrawal violates the circuit.
        for forged in [address_word(&[0xBB; 20]), [0u8; 32]] {
            let mut bad = trace.to_vec();
            let words = Pool5JoinSplitEvmPublic { pub_asset: forged, ..stmt }.public_words();
            bad[28..32].copy_from_slice(&words[28..32]);
            assert!(!rows_hold(2, &bad));
        }
        let mut mismatch = wit.clone();
        mismatch.outputs[1].asset = address_word(&[0xBB; 20]);
        assert_eq!(mismatch.build_statement_and_trace().err(), Some(Pool5Error::AssetMismatch));
        let (bad_stmt, bad_trace) = mismatch.trace_unchecked();
        assert_eq!(bad_stmt.cm_out[1], mismatch.outputs[1].commitment());
        assert_eq!(&bad_trace[..44], &bad_stmt.public_words());
        assert_eq!(&bad_trace[44..], &trace[44..]);
        assert!(!rows_hold(2, &bad_trace));
        // A private transfer cannot name an asset either.
        let wit0 = witness(2, 0);
        let (stmt0, _, trace0) = wit0.build_statement_and_trace().unwrap();
        let mut bad = trace0.to_vec();
        bad[28..32].copy_from_slice(&Pool5JoinSplitEvmPublic { pub_asset: asset(), ..stmt0 }.public_words()[28..32]);
        assert!(!rows_hold(2, &bad));
    }

    #[test]
    fn wrong_leaf_sibling_or_amount_is_unsatisfiable() {
        let base = witness(2, 0);
        let (_, _, ok) = base.build_statement_and_trace().unwrap();
        assert!(rows_hold(2, &ok));
        // Wrong leaf index (the path opens leaf 1, the witness claims leaf 0).
        let mut w1 = base.clone();
        w1.inputs[0].leaf_idx = 0;
        assert!(w1.build_statement_and_trace().is_err());
        assert!(!rows_hold(2, &w1.trace_unchecked().1));
        // Wrong sibling at the top level.
        let mut w2 = base.clone();
        w2.inputs[1].path[1].siblings[2][0] ^= 1;
        assert_eq!(w2.build_statement_and_trace().err(), Some(Pool5Error::MerklePathMismatch));
        assert!(!rows_hold(2, &w2.trace_unchecked().1));
        // Wrong input amount (a note that is not in the tree), rebalanced so only membership fails.
        let mut w3 = base.clone();
        w3.inputs[0].note.amount += 5;
        w3.outputs[0].amount += 5;
        assert_eq!(w3.build_statement_and_trace().err(), Some(Pool5Error::MerklePathMismatch));
        assert!(!rows_hold(2, &w3.trace_unchecked().1));
    }

    #[test]
    fn honest_spend_proves_and_verifies_and_a_forged_fee_does_not() {
        let wit = witness(2, 0);
        let (stmt, _, trace) = wit.build_statement_and_trace().unwrap();
        let (vk, vk_digest) = pool5_js_evm_vk(2).unwrap();
        let pub_words: Vec<(u16, u64)> =
            stmt.public_words().iter().enumerate().map(|(i, &w)| (i as u16, w)).collect();
        let tier = SolanaSecurityTier::EvmJohnson128;
        let proved = prove_solana_slab_with_tier(vk, &trace, &pub_words, tier, &[7u8; 32]);
        assert_eq!(&proved.vk_digest, vk_digest);
        assert_eq!(proved.statements_root, stmt.statements_root());
        assert_eq!(verify_solana_slab_host(vk, &proved), Ok(()));

        // Prover runs on a fee note inflated by one: no accepted proof comes out.
        let mut bad = wit.clone();
        bad.outputs[2].amount += 1;
        let (bad_stmt, bad_trace) = bad.trace_unchecked();
        let bad_pub: Vec<(u16, u64)> =
            bad_stmt.public_words().iter().enumerate().map(|(i, &w)| (i as u16, w)).collect();
        let forged = std::panic::catch_unwind(|| {
            prove_solana_slab_with_tier(vk, &bad_trace, &bad_pub, tier, &[7u8; 32])
        });
        if let Ok(p) = forged {
            assert!(verify_solana_slab_host(vk, &p).is_err());
        }
    }
}
