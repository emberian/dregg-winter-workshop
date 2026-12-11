//! Semantic zkVM v2: dynamic multi-region 64-bit word execution on `dsig-slab` with zero CPU
//! fetch/decode/register Twist tax.
//!
//! # Architecture
//!
//! * **Program book ([`SemVmProgram`] / [`SemRegion`]):** a static book of straight-line 64-bit
//!   word regions `R_0 .. R_{K-1}`, each compiled into a flat CSR [`WordSystem`] plus a 1-pass
//!   SIMD witness schedule ([`CompiledWordWitness`]) and optional 64x64->128 [`WordMulBinding`]s.
//! * **Untaken regions cost zero (`n_k == 0`):** any region executed `0` times in a trace
//!   allocates zero segment bits and zero prover/verifier work.
//! * **Active regions (`n_k > 0`):** all `n_k` activations of region `R_k` (padded to
//!   `2^lane_vars` with `en = 0` inactive lanes) are evaluated in 1 pass via
//!   [`CompiledWordWitness::eval_batch`], and in transparent / Akita modes all active regions
//!   are proved together by a **single** [`RaggedSimdWordAndCo`] (`max_k w_k` outer sumcheck
//!   rounds across heterogeneous region widths in `O(sum_k 2^{w_k})` work, zero padding to `2^W`),
//!   followed by rank-1 collapsed inner sumchecks so the verifier checks each active static region
//!   once in `O(|R_k| + log n_k)` independent of recursion depth or loop trip count.
//! * **Calls and returns (pointer link):** every call port (the entry's root call and each subcall
//!   of each lane) reads, through a committed one-hot pointer, the 9-word record
//!   `(en, region, call_id, arg0, arg1, fuel_in, ret0, fuel_out, status)` of the activation it
//!   calls, in a target made of every active region's lanes (one part per region; dynamic dispatch
//!   picks the part). Every region has fuel cost `cost >= 1` and enforces `c_fuel_out <= c_fuel_in`
//!   on enabled child calls, a strict well-founded descent on `fuel_in`; with the lookups that
//!   gives every enabled lane's and the entry's return as the big-step semantics', which is
//!   `ActivationChannel.proc_activation_trace_sound` with one combined record in place of its
//!   call/return balances and unique call ids (`dsig-v2/notes/pointer-link.md`, section 5).
//!   Forged, swapped and dropped returns are rejected; a valid lane nobody calls is harmless.
//! * **Immutable ADT arena:** `(fst, snd)` cons cells and 256-bit hash records live in one
//!   committed arena segment, so within a proof every pointer names one record and every read of
//!   it agrees. The circuit does not make allocation fresh (an allocation pointer is an oracle
//!   whose cells must hold the allocated words; the native interpreter's bump allocator is one
//!   prover strategy) nor bind cells no allocation constrains (the `initial_arena` input) or
//!   `pre_root` to anything: a statement is about *some* heap consistent with every read. Options
//!   to bind the input heap and `pre_root` are in `panzk/docs/DRIFT_LEDGER.md` (V2-8). Every arena port
//!   `(en, addr, val)` of the entry and of each active region is a lookup through a committed
//!   one-hot pointer beside its lane (the lookup link of Hotwire, ePrint 2026/3226:
//!   [`PointerLinkCo`] in the transparent and Akita modes, [`PointerLinkZkCo`] in the hiding mode):
//!   no query channel, no bridge segment, no query table. Hash ports `(en, in[0..8], out[0..4])`
//!   are lookups the same way into the sponge's instance table, one pointer per port selecting an
//!   instance record of 12 words.
//! * **Lazy Merkle state DAG (`KeccakSponge1BlockCo` + pointer link):** only the `O(visited)`
//!   hash compressions actually executed are committed and verified (transparent / Akita use
//!   `KeccakSponge1BlockCo`; hiding ZK mode verifies the identical Keccak-p sponge in a
//!   [`WordSystem`] via [`WordAndZkCo`]).
//! * **Total fuel & atomic revert ([`SemOutcome`]):** when `fuel_in < cost`, an activation takes
//!   the `OutOfFuel` branch cleanly and the `"entry"` settlement boundary enforces
//!   `settled_root = if outcome == Ok { post_root } else { pre_root }`.
//! * **Three opening backends:** transparent `BinPcs` (`SPO1` [`SlabOpening`]), compressed
//!   [`SlabAkitaProof`] (`dsig_compress::wrap`), and hiding [`ZkSlabProver`] (`WordAndZkCo` +
//!   `PointerLinkZkCo` for calls, arena and hash ports).

use std::sync::OnceLock;

use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_compress::{SlabAkitaParams, SlabAkitaProof, SlabAkitaProver, SlabAkitaVerifier};
use dsig_field::keccak::{RC, keccak_p, round as keccak_round};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::intmul::{
    IntMulCo, IntMulInstance, IntMulMode, IntMulProof, IntMulZkCo, IntMulZkProof, mul_u64_to_u128,
};
use dsig_slab::keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeProof, State as KeccakState, Variant as KeccakVariant};
use dsig_slab::pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, PointerLinkProof, TargetPart};
use dsig_slab::pointer_link_zk::{PointerLinkZkCo, PointerLinkZkProof};
use dsig_slab::wiring::{Wiring, WiringProof, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{
    RaggedRegionSpec, RaggedSimdWordAndCo, RaggedSimdWordAndProof, ShiftOp,
    SimdWordAndCo, WordAndCo, WordAndProof, WordAndZkCo, WordAndZkProof,
    WordCircuitBundle, WordSystem,
};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::{CoProver, CoVerifier, Layout, SegId, SlabOpening, SlabProver, SlabVerifier};

use crate::bundle::{INTMUL_OFF_A, INTMUL_OFF_B, INTMUL_OFF_C, WordMulBinding};
use crate::simd_jit::CompiledWordWitness;

const PROTOCOL_BINPCS: &[u8] = b"panzk-zkvm/sem-vm/binpcs/v4";
const PROTOCOL_AKITA: &[u8] = b"panzk-zkvm/sem-vm/akita/v4";
const PROTOCOL_ZK: &[u8] = b"panzk-zkvm/sem-vm/zk/v6";
const PROTOCOL_ZK_OBLIVIOUS: &[u8] = b"panzk-zkvm/sem-vm/zk-oblivious/v6";

/// Canonical magic for serialized transparent `BinPcs` [`SemVmBinPcsProof`].
pub const SEM_BINPCS_PROOF_MAGIC: [u8; 4] = *b"SVM4";
/// Canonical magic for serialized compressed [`SemVmAkitaProof`].
pub const SEM_AKITA_PROOF_MAGIC: [u8; 4] = *b"SVA4";

const AKITA_MIN_BIT_VARS: usize = 12;

/// Execution outcome of a [`SemVmProgram`] activation or top-level run.
#[repr(u64)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemOutcome {
    Ok = 0,
    OutOfFuel = 1,
    Trap = 2,
}

impl SemOutcome {
    pub const fn from_u64(v: u64) -> Option<Self> {
        match v {
            0 => Some(SemOutcome::Ok),
            1 => Some(SemOutcome::OutOfFuel),
            2 => Some(SemOutcome::Trap),
            _ => None,
        }
    }
}

/// How the top-level `"entry"` settlement boundary derives `post_root` when `outcome == Ok`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateRootMode {
    /// `post_root = [ret0, 0, 0, 0]`.
    RetWord,
    /// When `outcome == Ok`, `ret0` is an arena pair pointer whose 4 consecutive arena words
    /// `arena[2*ret0 .. 2*ret0 + 4]` hold the 256-bit `post_root`.
    ArenaHashPtr,
}

/// 1-block 64-byte sponge hash primitive used for lazy Merkle DAG operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashSpongeKind {
    /// Standard Keccak-256 (`Keccak-p[1600, 24]`, domain `0x01`).
    Keccak256,
    /// 12-round TurboSHAKE256 (`Keccak-p[1600, 12]`, domain `0x1F`).
    TurboShake12,
}

impl HashSpongeKind {
    pub const fn variant(self) -> KeccakVariant {
        match self {
            HashSpongeKind::Keccak256 => KeccakVariant::Keccak24,
            HashSpongeKind::TurboShake12 => KeccakVariant::TurboShake12,
        }
    }

    pub const fn domain_byte(self) -> u8 {
        match self {
            HashSpongeKind::Keccak256 => 0x01,
            HashSpongeKind::TurboShake12 => 0x1F,
        }
    }

    pub const fn rounds(self) -> usize {
        match self {
            HashSpongeKind::Keccak256 => 24,
            HashSpongeKind::TurboShake12 => 12,
        }
    }

    /// Compute the 256-bit (4x`u64` LE) digest of 8 little-endian 64-bit input words (64 bytes).
    pub fn hash64(self, inputs: [u64; 8]) -> [u64; 4] {
        let mut st: KeccakState = [0u64; 25];
        st[..8].copy_from_slice(&inputs);
        st[8] = self.domain_byte() as u64;
        st[16] = 1u64 << 63;
        keccak_p(&mut st, self.rounds());
        [st[0], st[1], st[2], st[3]]
    }

    /// Pack 8 input words into 64 little-endian bytes for [`KeccakSponge1BlockCo::fill`].
    pub fn pack_msg_bytes(inputs: [u64; 8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        for w in inputs {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }
}

/// Errors produced by constructing, executing, proving, or verifying a [`SemVmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemVmError {
    InvalidProgram(String),
    InvalidStatement(String),
    Execution(String),
    Layout(String),
    Prove(String),
    Rejected { coprocessor: String, reason: String },
    Opening(String),
    Codec,
}

// ------------------------------------------------------------------------------------------------
// Pinned Lean-emitted `WPRG` v1 infrastructure circuits (`PanZk.Zkvm.SemVmRegionsEmit`)
// ------------------------------------------------------------------------------------------------

/// Canonical magic for Lean-emitted `SemVm` region books (`SVB1`).
pub const SEM_BOOK_MAGIC: [u8; 4] = *b"SVB1";

/// Lean-emitted 64-byte 1-block Keccak-256 sponge `WPRG` (`PanZk.Zkvm.SemVmRegionsEmit.keccak256Sponge64Circuit`).
pub const KECCAK256_64B_WPROG: &[u8] = include_bytes!("../artifacts/sem_vm/keccak256_64b.wprog");
pub const KECCAK256_64B_SHA256: &str = "676955f0e712b2f0b08bd3b957481155ac98664addd00e2813d0e5905725a1d1";

/// Lean-emitted 64-byte 1-block TurboSHAKE12 sponge `WPRG` (`PanZk.Zkvm.SemVmRegionsEmit.turboShake12Sponge64Circuit`).
pub const TURBOSHAKE12_64B_WPROG: &[u8] = include_bytes!("../artifacts/sem_vm/turboshake12_64b.wprog");
pub const TURBOSHAKE12_64B_SHA256: &str = "86ba564e238cb37c06dacb6c65068de0cdc43295b0f7a9244873162f3a6dbd6d";

/// Lean-emitted entry settlement boundary `WPRG`s (`PanZk.Zkvm.SemVmRegionsEmit.entryCircuit`).
pub const ENTRY_RETWORD_PLAIN_WPROG: &[u8] = include_bytes!("../artifacts/sem_vm/entry_retword_plain.wprog");
pub const ENTRY_RETWORD_PLAIN_SHA256: &str = "dc056feb3da16162d4bf76ba21a8c9fddd2ed9501fe8f4627f05dcb392da396c";

pub const ENTRY_RETWORD_OBLIVIOUS_WPROG: &[u8] = include_bytes!("../artifacts/sem_vm/entry_retword_oblivious.wprog");
pub const ENTRY_RETWORD_OBLIVIOUS_SHA256: &str = "1952eac37ad36e5eb1e8314032a4c4fe512898c9b6fd9d4a0c6bde139b06d80e";

pub const ENTRY_ARENAHASH_PLAIN_WPROG: &[u8] = include_bytes!("../artifacts/sem_vm/entry_arenahash_plain.wprog");
pub const ENTRY_ARENAHASH_PLAIN_SHA256: &str = "a5207acb8ddc0dcf2caa140448c3a8345360f53a481b2ee1965ab90e67748971";

pub const ENTRY_ARENAHASH_OBLIVIOUS_WPROG: &[u8] = include_bytes!("../artifacts/sem_vm/entry_arenahash_oblivious.wprog");
pub const ENTRY_ARENAHASH_OBLIVIOUS_SHA256: &str = "e329b03632b6c03ac8f3fdc8b576966aaaf90efb14ff43594e3cc7d09858b4a0";

/// Lean-emitted `SVB1` region books (`PanZk.Zkvm.SemVmRegionsEmit.allSemBookArtifacts`).
pub const RECURSIVE_TREE_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/recursive_tree.sembook");
pub const RECURSIVE_TREE_SEMBOOK_SHA256: &str = "5599603018bda93a45cca1bac683b8e37bb8fc27177dd649f9f78cc00179a8e0";

pub const LAZY_MERKLE_LOOP_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/lazy_merkle_loop.sembook");
pub const LAZY_MERKLE_LOOP_SEMBOOK_SHA256: &str = "9ccb8112cad70188d4954f79758c4598b2423c50678f0c7d66500438c624b214";

pub const DYNAMIC_DISPATCH_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/dynamic_dispatch.sembook");
pub const DYNAMIC_DISPATCH_SEMBOOK_SHA256: &str = "ae90f983dd4241c0a47d4d927195df59b88bd190b592e55ab45e7a35af5ac5b5";

pub const GUARDED_TRAP_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/guarded_trap.sembook");
pub const GUARDED_TRAP_SEMBOOK_SHA256: &str = "1a083e79054c5991298976579b9176f383c0c3fc12dfe9a76532c44cfac8f168";

pub const SKEWED_MULTI_REGION_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/skewed_multi_region.sembook");
pub const SKEWED_MULTI_REGION_SEMBOOK_SHA256: &str = "3ced81b339680428f256a4d2e7f46916d089e52339a4ebea159f1efe065e8bdf";

pub const OBLIVIOUS_BRANCH_LOOP_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/oblivious_branch_loop.sembook");
pub const OBLIVIOUS_BRANCH_LOOP_SEMBOOK_SHA256: &str = "6bdc9e583767186144105f067cdb080405fe237fa4d755bcadf197949d1e868c";

pub const SECRET_TRIP_COUNT_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/secret_trip_count.sembook");
pub const SECRET_TRIP_COUNT_SEMBOOK_SHA256: &str = "1c71b41eae565c8f18d0004ab5de9bd4963712b4231f4a430eff4f30feec7adf";

fn sha256_hex(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn load_pinned_lean_wprg(bytes: &[u8], expected_sha256: &str, label: &str) -> WordSystem {
    assert_eq!(
        sha256_hex(bytes),
        expected_sha256,
        "pinned Lean WPRG artifact '{label}' SHA-256 mismatch"
    );
    WordSystem::from_lean_wprg_bytes(bytes)
        .unwrap_or_else(|e| panic!("pinned Lean WPRG artifact '{label}' failed decode: {e:?}"))
}

/// Words of one instance of the ZK sponge system, and the `log2` of its power-of-two stride.
fn keccak_zk_instance(kind: HashSpongeKind) -> (usize, usize) {
    let words = 25 * (kind.rounds() + 1);
    (words, words.next_power_of_two().trailing_zeros() as usize)
}

/// Offsets inside an instance slot of the ZK sponge system of the 8 message words (the first
/// state's lanes `0..8`) and the 4 digest words (the last state's lanes `0..4`).
fn keccak_zk_record_words(kind: HashSpongeKind) -> ([usize; 8], [usize; 4]) {
    let out = 25 * kind.rounds();
    (core::array::from_fn(|k| k), core::array::from_fn(|j| out + j))
}

/// Load the pinned Lean-authored single-instance 64-byte Keccak-p sponge [`WordSystem`]
/// (`keccak256_64b.wprog` / `turboshake12_64b.wprog`) and tile it over `instances` (a power of
/// two) slots at power-of-two stride ([`WordSystem::tile_lanes`]) for hiding [`ZkSlabProver`]
/// proofs, so instance `i`'s input and output words sit at fixed offsets of a record slot and the
/// hash pointer link can read them ([`SemVmProgram::link_parts`]). The segment has the size the
/// packed replication had (`25 (rounds + 1) 2^lh` rounds up to the same power of two).
fn load_keccak_zk_system(kind: HashSpongeKind, instances: usize) -> WordSystem {
    static KECCAK256_SINGLE: OnceLock<WordSystem> = OnceLock::new();
    static TURBOSHAKE12_SINGLE: OnceLock<WordSystem> = OnceLock::new();
    let base = match kind {
        HashSpongeKind::Keccak256 => KECCAK256_SINGLE.get_or_init(|| {
            load_pinned_lean_wprg(KECCAK256_64B_WPROG, KECCAK256_64B_SHA256, "keccak256_64b")
        }),
        HashSpongeKind::TurboShake12 => TURBOSHAKE12_SINGLE.get_or_init(|| {
            load_pinned_lean_wprg(TURBOSHAKE12_64B_WPROG, TURBOSHAKE12_64B_SHA256, "turboshake12_64b")
        }),
    };
    let (words_per_inst, stride_vars) = keccak_zk_instance(kind);
    debug_assert_eq!(base.word_count, words_per_inst);
    assert!(instances.is_power_of_two(), "sponge instances are a power of two");
    debug_assert_eq!(base.transparent_word_vars(), stride_vars);
    base.tile_lanes(instances.trailing_zeros() as usize)
}

fn fill_keccak_zk_witness(kind: HashSpongeKind, msgs: &[[u64; 8]]) -> Vec<u64> {
    let rounds = kind.rounds();
    let (_, stride_vars) = keccak_zk_instance(kind);
    let mut words = vec![0u64; msgs.len() << stride_vars];
    for (inst, &msg) in msgs.iter().enumerate() {
        let base = inst << stride_vars;
        let mut st: KeccakState = [0u64; 25];
        st[..8].copy_from_slice(&msg);
        st[8] = kind.domain_byte() as u64;
        st[16] = 1u64 << 63;
        words[base..base + 25].copy_from_slice(&st);
        for r_idx in 0..rounds {
            keccak_round(&mut st, RC[24 - rounds + r_idx]);
            let off = base + (r_idx + 1) * 25;
            words[off..off + 25].copy_from_slice(&st);
        }
    }
    words
}

// ------------------------------------------------------------------------------------------------
// Lean-emitted Region Metadata & `SVB1` Book Loader (`SemRegion` / `SemVmProgram`)
// ------------------------------------------------------------------------------------------------

/// Channel endpoint for one conditional child subcall inside a region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubcallPort {
    pub en_word: usize,
    pub callee_word: usize,
    pub call_id_word: usize,
    pub arg0_word: usize,
    pub arg1_word: usize,
    pub fuel_in_word: usize,
    pub ret0_word: usize,
    pub fuel_out_word: usize,
    pub status_word: usize,
}

/// Channel endpoint for one conditional write-once arena word query `(en, addr, val)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaQueryPort {
    pub en_word: usize,
    pub addr_word: usize,
    pub val_word: usize,
}

/// Channel endpoint for one conditional 64-byte 1-block sponge hash `(en, in[0..8], out[0..4])`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HashOpPort {
    pub en_word: usize,
    pub in_words: [usize; 8],
    pub out_words: [usize; 4],
}

#[derive(Clone, Debug)]
enum BodyOp {
    Const { dst: usize, val: u64 },
    Xor { dst: usize, a: usize, b: usize },
    And { dst: usize, a: usize, b: usize },
    Or { dst: usize, a: usize, b: usize },
    Not { dst: usize, a: usize },
    Shift { dst: usize, a: usize, op: ShiftOp },
    Add64 { dst: usize, a: usize, b: usize },
    Add64Const { dst: usize, a: usize, k: u64 },
    Sub64 { dst: usize, a: usize, b: usize },
    Sub64Const { dst: usize, a: usize, k: u64 },
    LtMask { dst: usize, a: usize, b: usize },
    LtBit { dst: usize, a: usize, b: usize },
    EqMask { dst: usize, a: usize, b: usize },
    EqBit { dst: usize, a: usize, b: usize },
    Bit0ToMask { dst: usize, bit: usize },
    Mux { dst: usize, mask: usize, t: usize, f: usize },
    Mul64 { lo: usize, hi: usize, a: usize, b: usize },
    TrapIf {
        cond_bit: usize,
        prev_ok_bit: usize,
        prev_status: usize,
        trap_en: usize,
        trap_mask: usize,
        next_status: usize,
        next_ok_bit: usize,
        next_ok_mask: usize,
    },
    ConsAlloc {
        cond_bit: usize,
        ok_bit: usize,
        op_en: usize,
        op_en_mask: usize,
        fst: usize,
        snd: usize,
        ptr: usize,
        addr_fst: usize,
        addr_snd: usize,
    },
    ConsRead {
        cond_bit: usize,
        ok_bit: usize,
        op_en: usize,
        op_en_mask: usize,
        ptr: usize,
        addr_fst: usize,
        addr_snd: usize,
        fst: usize,
        snd: usize,
    },
    HashAlloc {
        cond_bit: usize,
        ok_bit: usize,
        op_en: usize,
        op_en_mask: usize,
        vals: [usize; 4],
        ptr: usize,
        addrs: [usize; 4],
    },
    HashRead {
        cond_bit: usize,
        ok_bit: usize,
        op_en: usize,
        op_en_mask: usize,
        ptr: usize,
        addrs: [usize; 4],
        vals: [usize; 4],
    },
    ArenaReadWord {
        cond_bit: usize,
        ok_bit: usize,
        op_en: usize,
        addr: usize,
        val: usize,
    },
    Hash64 {
        cond_bit: usize,
        ok_bit: usize,
        op_en: usize,
        inputs: [usize; 8],
        outputs: [usize; 4],
    },
    Subcall {
        cond_bit: usize,
        prev_ok_bit: usize,
        prev_fuel: usize,
        prev_status: usize,
        call_en: usize,
        call_en_mask: usize,
        callee: usize,
        child_call_id: usize,
        arg0: usize,
        arg1: usize,
        ret0: usize,
        fuel_out: usize,
        status: usize,
        next_fuel: usize,
        next_status: usize,
        next_ok_bit: usize,
        next_ok_mask: usize,
    },
}

/// One compiled straight-line 64-bit word region inside a [`SemVmProgram`] book.
#[derive(Clone, Debug)]
pub struct SemRegion {
    pub region_id: u64,
    pub name: String,
    pub cost: u64,
    pub system: WordSystem,
    pub jit: CompiledWordWitness,
    pub en_word: usize,
    pub region_id_word: usize,
    pub call_id_word: usize,
    pub arg0_word: usize,
    pub arg1_word: usize,
    pub fuel_in_word: usize,
    pub ret0_word: usize,
    pub fuel_out_word: usize,
    pub status_word: usize,
    pub subcalls: Vec<SubcallPort>,
    pub arena_reads: Vec<ArenaQueryPort>,
    pub hash_ops: Vec<HashOpPort>,
    pub muls: Vec<WordMulBinding>,
    /// Word indices fed as inputs to `jit.eval_batch` (`[en, call_id, arg0, arg1, fuel_in, ...oracles]`).
    jit_inputs: Vec<usize>,
    /// Executable straight-line body matching `system` word-for-word.
    body: Vec<BodyOp>,
    /// Cached `en = 0` inactive padding lane input vector.
    pad_jit_inputs: Vec<u64>,
    /// Pre-epilogue words (`cur_fuel`, `cur_status`, `oof_self_mask`, `raw_ret0`).
    epilogue_raw_ret0: usize,
    epilogue_cur_fuel: usize,
    epilogue_cur_status: usize,
    epilogue_oof_mask: usize,
}

impl SemRegion {
    /// Serialized `b"WPRG"` binary bytes of this region's flat CSR [`WordSystem`].
    pub fn to_wprg_bytes(&self) -> Vec<u8> {
        self.system.to_bytes()
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_padding_lane_inputs(
    system: &WordSystem,
    jit: &CompiledWordWitness,
    jit_inputs: &[usize],
    body: &[BodyOp],
    region_id: u64,
    cost: u64,
    w_en: usize,
    w_region_id: usize,
    w_call_id: usize,
    w_arg0: usize,
    w_arg1: usize,
    w_fuel_in: usize,
) -> Result<Vec<u64>, SemVmError> {
    let mut words = vec![0u64; system.word_count];
    words[w_en] = 0;
    words[w_region_id] = region_id;
    words[w_call_id] = 0;
    words[w_arg0] = 0;
    words[w_arg1] = 0;
    words[w_fuel_in] = 0;
    // Execute preamble + body with `en = 0` so any `Mul64` oracle gets exact `a * b` values.
    words[6] = 0; // en_mask
    words[7] = 0u64.wrapping_sub(cost); // fuel_after_self
    words[8] = !0u64; // oof_self_mask (`0 < cost`)
    words[9] = 0; // exec_mask
    words[10] = 0; // exec_en
    words[11] = 1; // init_status = OutOfFuel
    for op in body {
        match *op {
            BodyOp::Const { dst, val } => words[dst] = val,
            BodyOp::Xor { dst, a, b } => words[dst] = words[a] ^ words[b],
            BodyOp::And { dst, a, b } => words[dst] = words[a] & words[b],
            BodyOp::Or { dst, a, b } => words[dst] = words[a] | words[b],
            BodyOp::Not { dst, a } => words[dst] = !words[a],
            BodyOp::Shift { dst, a, op } => words[dst] = op.apply(words[a]),
            BodyOp::Add64 { dst, a, b } => words[dst] = words[a].wrapping_add(words[b]),
            BodyOp::Add64Const { dst, a, k } => words[dst] = words[a].wrapping_add(k),
            BodyOp::Sub64 { dst, a, b } => words[dst] = words[a].wrapping_sub(words[b]),
            BodyOp::Sub64Const { dst, a, k } => words[dst] = words[a].wrapping_sub(k),
            BodyOp::LtMask { dst, a, b } => words[dst] = if words[a] < words[b] { !0u64 } else { 0 },
            BodyOp::LtBit { dst, a, b } => words[dst] = u64::from(words[a] < words[b]),
            BodyOp::EqMask { dst, a, b } => words[dst] = if words[a] == words[b] { !0u64 } else { 0 },
            BodyOp::EqBit { dst, a, b } => words[dst] = u64::from(words[a] == words[b]),
            BodyOp::Bit0ToMask { dst, bit } => words[dst] = 0u64.wrapping_sub(words[bit] & 1),
            BodyOp::Mux { dst, mask, t, f } => words[dst] = (words[mask] & (words[t] ^ words[f])) ^ words[f],
            BodyOp::Mul64 { lo, hi, a, b } => {
                let p = mul_u64_to_u128(words[a], words[b]);
                words[lo] = p as u64;
                words[hi] = (p >> 64) as u64;
            }
            BodyOp::TrapIf { trap_en, trap_mask, next_status, next_ok_bit, next_ok_mask, .. } => {
                words[trap_en] = 0;
                words[trap_mask] = 0;
                words[next_status] = 1;
                words[next_ok_bit] = 0;
                words[next_ok_mask] = 0;
            }
            BodyOp::ConsAlloc { op_en, op_en_mask, ptr, addr_fst, addr_snd, .. } => {
                words[op_en] = 0;
                words[op_en_mask] = 0;
                words[ptr] = 0;
                words[addr_fst] = 0;
                words[addr_snd] = 1;
            }
            BodyOp::ConsRead { op_en, op_en_mask, addr_fst, addr_snd, fst, snd, ptr, .. } => {
                words[op_en] = 0;
                words[op_en_mask] = 0;
                words[addr_fst] = words[ptr] << 1;
                words[addr_snd] = words[addr_fst] ^ 1;
                words[fst] = 0;
                words[snd] = 0;
            }
            BodyOp::HashAlloc { op_en, op_en_mask, ptr, addrs, .. } => {
                words[op_en] = 0;
                words[op_en_mask] = 0;
                words[ptr] = 0;
                words[addrs[0]] = 0;
                words[addrs[1]] = 1;
                words[addrs[2]] = 2;
                words[addrs[3]] = 3;
            }
            BodyOp::HashRead { op_en, op_en_mask, ptr, addrs, vals, .. } => {
                words[op_en] = 0;
                words[op_en_mask] = 0;
                let a0 = words[ptr] << 1;
                words[addrs[0]] = a0;
                words[addrs[1]] = a0 ^ 1;
                words[addrs[2]] = a0.wrapping_add(2);
                words[addrs[3]] = words[addrs[2]] ^ 1;
                for v in vals {
                    words[v] = 0;
                }
            }
            BodyOp::ArenaReadWord { op_en, val, .. } => {
                words[op_en] = 0;
                words[val] = 0;
            }
            BodyOp::Hash64 { op_en, outputs, .. } => {
                words[op_en] = 0;
                for o in outputs {
                    words[o] = 0;
                }
            }
            BodyOp::Subcall {
                call_en,
                call_en_mask,
                child_call_id,
                ret0,
                fuel_out,
                status,
                next_fuel,
                next_status,
                next_ok_bit,
                next_ok_mask,
                ..
            } => {
                words[call_en] = 0;
                words[call_en_mask] = 0;
                words[child_call_id] = 0;
                words[ret0] = 0;
                words[fuel_out] = 0;
                words[status] = 0;
                words[next_fuel] = 0;
                words[next_status] = 1;
                words[next_ok_bit] = 0;
                words[next_ok_mask] = 0;
            }
        }
    }
    let pad_in: Vec<u64> = jit_inputs.iter().map(|&w| words[w]).collect();
    let check = jit.eval_1_vec(&pad_in);
    if !system.eval_check(&check) {
        return Err(SemVmError::InvalidProgram("padding lane failed WordSystem check".into()));
    }
    Ok(pad_in)
}

// ------------------------------------------------------------------------------------------------
// Top-level `"entry"` settlement boundary `WordSystem`
// ------------------------------------------------------------------------------------------------

struct EntrySystem {
    sys: WordSystem,
    w_en: usize,
    w_region: usize,
    w_call_id: usize,
    w_arg0: usize,
    w_arg1: usize,
    w_fuel_in: usize,
    w_ret0: usize,
    w_fuel_out: usize,
    w_status: usize,
    w_pre_root: [usize; 4],
    w_post_root: [usize; 4],
    w_settled_root: [usize; 4],
    /// Present only in oblivious ZK mode: public `EnvelopeBucket::fuel_envelope` bound verified in
    /// ZK via `actual_fuel_spent = w_fuel_in - w_fuel_out <= w_fuel_envelope` without pinning
    /// cleartext `w_fuel_out`.
    w_fuel_envelope: Option<usize>,
    arena_reads: Vec<ArenaQueryPort>,
}

/// Load the pinned Lean-authored top-level `"entry"` settlement boundary [`WordSystem`]
/// (`PanZk.Zkvm.SemVmRegionsEmit.entryCircuit`) for `(root_mode, oblivious)`.
fn load_entry_system(root_mode: StateRootMode, oblivious: bool) -> EntrySystem {
    static RETWORD_PLAIN: OnceLock<WordSystem> = OnceLock::new();
    static RETWORD_OBL: OnceLock<WordSystem> = OnceLock::new();
    static ARENAHASH_PLAIN: OnceLock<WordSystem> = OnceLock::new();
    static ARENAHASH_OBL: OnceLock<WordSystem> = OnceLock::new();
    let sys = match (root_mode, oblivious) {
        (StateRootMode::RetWord, false) => RETWORD_PLAIN.get_or_init(|| {
            load_pinned_lean_wprg(
                ENTRY_RETWORD_PLAIN_WPROG,
                ENTRY_RETWORD_PLAIN_SHA256,
                "entry_retword_plain",
            )
        }),
        (StateRootMode::RetWord, true) => RETWORD_OBL.get_or_init(|| {
            load_pinned_lean_wprg(
                ENTRY_RETWORD_OBLIVIOUS_WPROG,
                ENTRY_RETWORD_OBLIVIOUS_SHA256,
                "entry_retword_oblivious",
            )
        }),
        (StateRootMode::ArenaHashPtr, false) => ARENAHASH_PLAIN.get_or_init(|| {
            load_pinned_lean_wprg(
                ENTRY_ARENAHASH_PLAIN_WPROG,
                ENTRY_ARENAHASH_PLAIN_SHA256,
                "entry_arenahash_plain",
            )
        }),
        (StateRootMode::ArenaHashPtr, true) => ARENAHASH_OBL.get_or_init(|| {
            load_pinned_lean_wprg(
                ENTRY_ARENAHASH_OBLIVIOUS_WPROG,
                ENTRY_ARENAHASH_OBLIVIOUS_SHA256,
                "entry_arenahash_oblivious",
            )
        }),
    }
    .clone();

    let w_en = 0usize;
    let w_region = 1usize;
    let w_call_id = 2usize;
    let w_arg0 = 3usize;
    let w_arg1 = 4usize;
    let w_fuel_in = 5usize;
    let w_ret0 = 6usize;
    let w_fuel_out = 7usize;
    let w_status = 8usize;
    let w_pre_root = [9, 10, 11, 12];
    let w_post_root = [13, 14, 15, 16];
    let w_settled_root = [17, 18, 19, 20];
    let w_fuel_envelope = if oblivious { Some(21) } else { None };
    let base_next = if oblivious { 22 } else { 21 };
    let is_ok_bit = base_next + 2;
    let arena_reads = match root_mode {
        StateRootMode::RetWord => Vec::new(),
        StateRootMode::ArenaHashPtr => [base_next + 5, base_next + 6, base_next + 7, base_next + 8]
            .into_iter()
            .zip(w_post_root)
            .map(|(addr_word, val_word)| ArenaQueryPort { en_word: is_ok_bit, addr_word, val_word })
            .collect(),
    };
    EntrySystem {
        sys,
        w_en,
        w_region,
        w_call_id,
        w_arg0,
        w_arg1,
        w_fuel_in,
        w_ret0,
        w_fuel_out,
        w_status,
        w_pre_root,
        w_post_root,
        w_settled_root,
        w_fuel_envelope,
        arena_reads,
    }
}

fn fill_entry_witness(
    entry: &EntrySystem,
    stmt: &SemVmStatement,
    post_root: [u64; 4],
    fuel_envelope: Option<u64>,
) -> Vec<u64> {
    let mut w = vec![0u64; entry.sys.word_count];
    w[entry.w_en] = 1;
    w[entry.w_region] = stmt.entry_region;
    w[entry.w_call_id] = 1;
    w[entry.w_arg0] = stmt.arg0;
    w[entry.w_arg1] = stmt.arg1;
    w[entry.w_fuel_in] = stmt.fuel_limit;
    w[entry.w_ret0] = stmt.ret0;
    w[entry.w_fuel_out] = stmt.fuel_out;
    w[entry.w_status] = stmt.outcome as u64;
    for j in 0..4 {
        w[entry.w_pre_root[j]] = stmt.pre_root[j];
        w[entry.w_post_root[j]] = post_root[j];
        w[entry.w_settled_root[j]] = stmt.settled_root[j];
    }
    // Fill derived words cleanly in-place.
    let mut base_inputs = vec![
        entry.w_en,
        entry.w_region,
        entry.w_call_id,
        entry.w_arg0,
        entry.w_arg1,
        entry.w_fuel_in,
        entry.w_ret0,
        entry.w_fuel_out,
        entry.w_status,
    ];
    if let Some(w_env) = entry.w_fuel_envelope {
        w[w_env] = fuel_envelope.expect("oblivious entry witness requires fuel_envelope");
        base_inputs.push(w_env);
    }
    base_inputs.extend_from_slice(&entry.w_pre_root);
    if matches!(entry.arena_reads.len(), 4) {
        base_inputs.extend_from_slice(&entry.w_post_root);
    }
    let jit = CompiledWordWitness::compile(&entry.sys, &base_inputs).expect("entry WordSystem compiles");
    let in_vals: Vec<u64> = base_inputs.iter().map(|&idx| w[idx]).collect();
    let out = jit.eval_1_vec(&in_vals);
    // Keep caller's `settled_root` in witness so tamper tests can commit forged `settled_root`!
    let mut final_w = out;
    for j in 0..4 {
        final_w[entry.w_settled_root[j]] = stmt.settled_root[j];
    }
    final_w
}

// ------------------------------------------------------------------------------------------------
// Program Book, Public Statement, Dynamic Trace Shape, and Native Execution
// ------------------------------------------------------------------------------------------------

/// Public statement of a Semantic zkVM v2 execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmStatement {
    pub entry_region: u64,
    pub arg0: u64,
    pub arg1: u64,
    pub fuel_limit: u64,
    pub pre_root: [u64; 4],
    pub ret0: u64,
    pub fuel_out: u64,
    pub outcome: SemOutcome,
    pub settled_root: [u64; 4],
}

impl SemVmStatement {
    fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(14 * 8);
        for v in [
            self.entry_region,
            self.arg0,
            self.arg1,
            self.fuel_limit,
            self.pre_root[0],
            self.pre_root[1],
            self.pre_root[2],
            self.pre_root[3],
            self.ret0,
            self.fuel_out,
            self.outcome as u64,
            self.settled_root[0],
            self.settled_root[1],
            self.settled_root[2],
            self.settled_root[3],
        ] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }
}

/// Write-once arena geometry for a dynamic trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaShape {
    /// `2^log_k` committed 64-bit arena words (`log_k >= 2`, even).
    pub log_k: usize,
    /// `2^log_n` verified arena read queries (`log_n >= 1`).
    pub log_n: usize,
}

/// Public fuel quantization bucket ceiling for control-flow-oblivious ZK proofs.
///
/// In oblivious mode ([`SemVmProgram::prove_zk_oblivious`] / [`SemVmProgram::verify_zk_oblivious`]),
/// exact remaining fuel (`exec.statement.fuel_out`) is NEVER exposed in the public statement,
/// because `fuel_limit - fuel_out` leaks private loop trip counts and branch costs. Instead, the
/// entry `WordSystem` proves `actual_fuel_spent = fuel_limit - actual_fuel_out <= fuel_envelope`
/// in zero knowledge, and the public statement carries the quantized ceiling
/// `fuel_out = fuel_limit.saturating_sub(fuel_envelope)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnvelopeBucket {
    /// Public ceiling on fuel spent (`actual_fuel_spent <= fuel_envelope`).
    pub fuel_envelope: u64,
}

impl EnvelopeBucket {
    /// Construct a fuel quantization bucket ceiling.
    #[inline]
    pub const fn new(fuel_envelope: u64) -> Self {
        Self { fuel_envelope }
    }
}

/// Public control-flow-oblivious `CondSClk` execution envelope for hiding ZK proofs.
///
/// Every static region `R_k` is fixed to `1 << region_lane_vars[k]` lanes regardless of whether
/// `0`, `1`, or up to `1 << region_lane_vars[k]` activations occurred in the private trace.
/// Untaken branch arms and unused loop iterations pad with `en = 0` (`pad_jit_inputs`): no call
/// reads those lanes, and the pointer links' transcripts have a shape fixed by the envelope, so
/// branch choices and loop trip counts are not revealed.
///
/// Remaining fuel `fuel_out` is quantized to [`EnvelopeBucket::fuel_envelope`] (defaulting to the
/// deterministic envelope ceiling `sum_k (1 << region_lane_vars[k]) * region[k].cost` when
/// `fuel_bucket` is `None`) so two executions with different secret loop counts inside the same
/// bucket have bit-identical public statements and proof silhouettes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CondSClkEnvelope {
    /// Fixed public `log2` lane count (`row_vars_envelope`) for every region `R_0 .. R_{K-1}`.
    pub region_lane_vars: Vec<usize>,
    /// Fixed public arena envelope (must be `Some` whenever any region uses the arena).
    pub arena: Option<ArenaShape>,
    /// Fixed public hash-instance envelope `log2(instances)` (must be `Some` whenever any region hashes).
    pub hash_log_instances: Option<usize>,
    /// Optional explicit public fuel bucket ceiling; `None` uses the tight envelope ceiling
    /// `sum_k (1 << region_lane_vars[k]) * program.regions[k].cost`.
    pub fuel_bucket: Option<EnvelopeBucket>,
}

impl CondSClkEnvelope {
    /// Construct a `CondSClkEnvelope` directly from per-region `row_vars_envelope` bounds and
    /// optional arena/hash envelopes (using the deterministic envelope fuel ceiling by default).
    pub fn new(
        region_lane_vars: Vec<usize>,
        arena: Option<ArenaShape>,
        hash_log_instances: Option<usize>,
    ) -> Self {
        Self { region_lane_vars, arena, hash_log_instances, fuel_bucket: None }
    }

    /// Pin an explicit public [`EnvelopeBucket`] fuel ceiling on this envelope.
    pub fn with_fuel_bucket(mut self, bucket: EnvelopeBucket) -> Self {
        self.fuel_bucket = Some(bucket);
        self
    }

    /// Pin an explicit public `fuel_envelope` ceiling on this envelope.
    pub fn with_fuel_envelope(self, fuel_envelope: u64) -> Self {
        self.with_fuel_bucket(EnvelopeBucket::new(fuel_envelope))
    }

    /// Resolve the public [`EnvelopeBucket`] ceiling for `program`: returns the explicit
    /// `self.fuel_bucket` if set, otherwise `sum_k (1 << region_lane_vars[k]) * regions[k].cost`.
    pub fn resolved_fuel_bucket(&self, program: &SemVmProgram) -> EnvelopeBucket {
        if let Some(bucket) = self.fuel_bucket {
            return bucket;
        }
        let max_fuel = program
            .regions
            .iter()
            .zip(&self.region_lane_vars)
            .fold(0u64, |acc, (r, &lv)| {
                let cap = 1u64.checked_shl(lv as u32).unwrap_or(u64::MAX);
                acc.saturating_add(cap.saturating_mul(r.cost))
            });
        EnvelopeBucket::new(max_fuel)
    }

    /// Return the quantized public [`SemVmStatement`] for oblivious ZK verification:
    /// replaces cleartext `stmt.fuel_out` with `stmt.fuel_limit.saturating_sub(bucket.fuel_envelope)`
    /// so private fuel expenditure never leaks through the public statement.
    pub fn quantize_statement(&self, program: &SemVmProgram, stmt: &SemVmStatement) -> SemVmStatement {
        let bucket = self.resolved_fuel_bucket(program);
        let mut q = stmt.clone();
        q.fuel_out = stmt.fuel_limit.saturating_sub(bucket.fuel_envelope);
        q
    }

    /// Derive the unique deterministic [`SemTraceShape`] pinned by this public `CondSClk` envelope.
    pub fn to_trace_shape(&self, program: &SemVmProgram) -> Result<SemTraceShape, SemVmError> {
        if self.region_lane_vars.len() != program.regions.len() {
            return Err(SemVmError::InvalidStatement("CondSClkEnvelope region count mismatch".into()));
        }
        if self.region_lane_vars.is_empty() {
            return Err(SemVmError::InvalidStatement("CondSClkEnvelope requires at least one region".into()));
        }
        for &lv in &self.region_lane_vars {
            if lv > 24 {
                return Err(SemVmError::InvalidStatement("CondSClkEnvelope region_lane_vars exceeds 24".into()));
            }
        }
        let needs_arena = program.root_mode == StateRootMode::ArenaHashPtr
            || program.regions.iter().any(|r| !r.arena_reads.is_empty());
        if needs_arena && self.arena.is_none() {
            return Err(SemVmError::InvalidStatement(
                "CondSClkEnvelope missing arena envelope for program with arena operations".into(),
            ));
        }
        let needs_hash = program.regions.iter().any(|r| !r.hash_ops.is_empty());
        if needs_hash && self.hash_log_instances.is_none() {
            return Err(SemVmError::InvalidStatement(
                "CondSClkEnvelope missing hash_log_instances envelope for program with hash operations".into(),
            ));
        }
        let total_muls: usize = program
            .regions
            .iter()
            .zip(&self.region_lane_vars)
            .map(|(r, &lv)| r.muls.len().saturating_mul(1usize << lv))
            .sum();
        let intmul_log_n = if total_muls == 0 {
            None
        } else {
            Some((total_muls.next_power_of_two().trailing_zeros() as usize).max(2))
        };
        let shape = SemTraceShape {
            region_lane_vars: self.region_lane_vars.iter().map(|&lv| Some(lv)).collect(),
            arena: self.arena,
            hash_log_instances: self.hash_log_instances,
            intmul_log_n,
            akita_pad: false,
        };
        program.validate_shape(&shape, true)?;
        Ok(shape)
    }

    /// Verify that a private [`SemExecution`] fits inside this public `CondSClkEnvelope`.
    pub fn check_execution_fits(&self, exec: &SemExecution) -> Result<(), SemVmError> {
        if exec.activation_counts.len() != self.region_lane_vars.len() {
            return Err(SemVmError::InvalidStatement("execution region count mismatch for CondSClkEnvelope".into()));
        }
        for (k, (&count, &lv)) in exec.activation_counts.iter().zip(&self.region_lane_vars).enumerate() {
            let cap = 1usize << lv;
            if count > cap {
                return Err(SemVmError::InvalidStatement(format!(
                    "region {k} activations ({count}) exceed CondSClkEnvelope capacity ({cap})"
                )));
            }
        }
        match self.arena {
            None => {
                if !exec.arena_queries.is_empty() {
                    return Err(SemVmError::InvalidStatement(
                        "execution has arena queries but CondSClkEnvelope.arena is None".into(),
                    ));
                }
            }
            Some(a) => {
                if exec.arena_words.len() > (1usize << a.log_k) {
                    return Err(SemVmError::InvalidStatement("execution arena_words exceed CondSClkEnvelope".into()));
                }
                if exec.arena_queries.len() > (1usize << a.log_n) {
                    return Err(SemVmError::InvalidStatement("execution arena_queries exceed CondSClkEnvelope".into()));
                }
            }
        }
        match self.hash_log_instances {
            None => {
                if !exec.hash_ops.is_empty() {
                    return Err(SemVmError::InvalidStatement(
                        "execution has hash ops but CondSClkEnvelope.hash_log_instances is None".into(),
                    ));
                }
            }
            Some(lh) => {
                if exec.hash_ops.len() > (1usize << lh) {
                    return Err(SemVmError::InvalidStatement("execution hash_ops exceed CondSClkEnvelope".into()));
                }
            }
        }
        Ok(())
    }
}

/// Dynamic trace geometry committed in a proof. Untaken regions (`None`) allocate `0` segment bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemTraceShape {
    /// For each region `R_k`: `None` if `n_k == 0` (untaken!), else `Some(lane_vars)`.
    pub region_lane_vars: Vec<Option<usize>>,
    /// `None` if zero arena queries occurred in the trace.
    pub arena: Option<ArenaShape>,
    /// `None` if zero Merkle sponge hashes occurred in the trace.
    pub hash_log_instances: Option<usize>,
    /// `None` if zero `IntMul` ops occurred in active regions.
    pub intmul_log_n: Option<usize>,
    /// Whether a minimal `12`-var zero pad segment was added to meet Akita's `bit_vars >= 12` floor.
    pub akita_pad: bool,
}

impl SemTraceShape {
    fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.region_lane_vars.len() as u32).to_le_bytes());
        for opt in &self.region_lane_vars {
            match opt {
                None => out.push(0xFF),
                Some(lv) => out.push(u8::try_from(*lv).expect("lane_vars fits u8")),
            }
        }
        match self.arena {
            None => out.push(0),
            Some(a) => {
                out.push(1);
                out.push(u8::try_from(a.log_k).expect("log_k fits u8"));
                out.push(u8::try_from(a.log_n).expect("log_n fits u8"));
            }
        }
        match self.hash_log_instances {
            None => out.push(0xFF),
            Some(lh) => out.push(u8::try_from(lh).expect("log_h fits u8")),
        }
        match self.intmul_log_n {
            None => out.push(0xFF),
            Some(lm) => out.push(u8::try_from(lm).expect("log_m fits u8")),
        }
        out.push(u8::from(self.akita_pad));
    }

    fn read_from<'a>(bytes: &'a [u8]) -> Option<(Self, &'a [u8])> {
        let (n_b, mut rest) = bytes.split_at_checked(4)?;
        let n = u32::from_le_bytes(n_b.try_into().ok()?) as usize;
        if n > rest.len() {
            return None;
        }
        let (lv_b, rem) = rest.split_at_checked(n)?;
        rest = rem;
        let mut region_lane_vars = Vec::with_capacity(n);
        for &b in lv_b {
            if b == 0xFF {
                region_lane_vars.push(None);
            } else if b <= 24 {
                region_lane_vars.push(Some(b as usize));
            } else {
                return None;
            }
        }
        if region_lane_vars.iter().all(Option::is_none) {
            return None;
        }
        let (&has_arena, rem) = rest.split_first()?;
        rest = rem;
        let arena = match has_arena {
            0 => None,
            1 => {
                let (ab, rem2) = rest.split_at_checked(2)?;
                rest = rem2;
                let (log_k, log_n) = (ab[0] as usize, ab[1] as usize);
                if log_k < 2 || !log_k.is_multiple_of(2) || log_k > 32 || log_n < 1 || log_n > 24 {
                    return None;
                }
                Some(ArenaShape { log_k, log_n })
            }
            _ => return None,
        };
        let (&hb, rem) = rest.split_first()?;
        rest = rem;
        let hash_log_instances = if hb == 0xFF {
            None
        } else if hb <= 20 {
            Some(hb as usize)
        } else {
            return None;
        };
        let (&mb, rem) = rest.split_first()?;
        rest = rem;
        let intmul_log_n = if mb == 0xFF {
            None
        } else if mb <= 20 {
            Some(mb as usize)
        } else {
            return None;
        };
        let (&pad_b, rem) = rest.split_first()?;
        if pad_b > 1 {
            return None;
        }
        Some((
            Self {
                region_lane_vars,
                arena,
                hash_log_instances,
                intmul_log_n,
                akita_pad: pad_b != 0,
            },
            rem,
        ))
    }

    fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_to(&mut out);
        out
    }
}

/// Complete native execution trace of a [`SemVmProgram`], ready for 1-pass SIMD table assembly.
#[derive(Clone, Debug)]
pub struct SemExecution {
    pub statement: SemVmStatement,
    pub post_root: [u64; 4],
    /// Activation counts `n_k` per region `R_k` (`0` for untaken regions!).
    pub activation_counts: Vec<usize>,
    /// Per-region list of `jit_inputs` vectors for each real activation.
    pub region_lane_inputs: Vec<Vec<Vec<u64>>>,
    /// Write-once ADT arena words (pairs at `2*cell`, `2*cell+1`).
    pub arena_words: Vec<u64>,
    /// Verified write-once arena queries `(addr, val)` emitted across all regions + entry.
    pub arena_queries: Vec<(usize, u64)>,
    /// Verified 64-byte 1-block sponge hashes `(in_words, out_words)`.
    pub hash_ops: Vec<([u64; 8], [u64; 4])>,
}

/// Book of Semantic zkVM v2 regions together with hash and state-root configuration.
#[derive(Clone, Debug)]
pub struct SemVmProgram {
    pub name: String,
    pub regions: Vec<SemRegion>,
    pub hash_kind: HashSpongeKind,
    pub root_mode: StateRootMode,
}

impl SemVmProgram {
    pub fn new(
        name: impl Into<String>,
        regions: Vec<SemRegion>,
        hash_kind: HashSpongeKind,
        root_mode: StateRootMode,
    ) -> Result<Self, SemVmError> {
        if regions.is_empty() {
            return Err(SemVmError::InvalidProgram("program book must contain at least one region".into()));
        }
        for (idx, r) in regions.iter().enumerate() {
            if r.region_id != idx as u64 {
                return Err(SemVmError::InvalidProgram(format!(
                    "region '{}' has region_id {} != index {idx}",
                    r.name, r.region_id
                )));
            }
            if r.cost == 0 {
                return Err(SemVmError::InvalidProgram(format!(
                    "region '{}' must have fuel cost >= 1",
                    r.name
                )));
            }
        }
        Ok(Self { name: name.into(), regions, hash_kind, root_mode })
    }

    /// Override the 64-byte sponge hash primitive (e.g. `Keccak256` vs `TurboShake12`) for a
    /// loaded region book whose regions invoke `hash_64` over the hash coprocessor channel.
    pub fn with_hash_kind(mut self, hash_kind: HashSpongeKind) -> Self {
        self.hash_kind = hash_kind;
        self
    }

    /// Decode a canonical Lean-emitted `SVB1` region book (`PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook`),
    /// loading every region's constraint system strictly through [`WordCircuitBundle::from_lean_wprg_bytes`].
    pub fn from_lean_book_bytes(bytes: &[u8]) -> Result<Self, SemVmError> {
        struct Rd<'a> {
            b: &'a [u8],
            pos: usize,
        }
        impl<'a> Rd<'a> {
            fn take(&mut self, n: usize) -> Result<&'a [u8], SemVmError> {
                let end = self.pos.checked_add(n).ok_or(SemVmError::Codec)?;
                if end > self.b.len() {
                    return Err(SemVmError::Codec);
                }
                let slice = &self.b[self.pos..end];
                self.pos = end;
                Ok(slice)
            }
            fn u8(&mut self) -> Result<u8, SemVmError> {
                Ok(self.take(1)?[0])
            }
            fn u32(&mut self) -> Result<usize, SemVmError> {
                Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
            }
            fn u64(&mut self) -> Result<u64, SemVmError> {
                Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
            }
            fn word(&mut self, wc: usize) -> Result<usize, SemVmError> {
                let w = self.u32()?;
                if w >= wc {
                    return Err(SemVmError::Codec);
                }
                Ok(w)
            }
            fn bytes(&mut self) -> Result<&'a [u8], SemVmError> {
                let len = self.u32()?;
                self.take(len)
            }
            fn string(&mut self) -> Result<String, SemVmError> {
                let raw = self.bytes()?;
                String::from_utf8(raw.to_vec()).map_err(|_| SemVmError::Codec)
            }
        }

        let mut rd = Rd { b: bytes, pos: 0 };
        if rd.take(4)? != SEM_BOOK_MAGIC {
            return Err(SemVmError::Codec);
        }
        if rd.u32()? != 1 {
            return Err(SemVmError::Codec);
        }
        let book_name = rd.string()?;
        let hash_kind = match rd.u8()? {
            0 => HashSpongeKind::Keccak256,
            1 => HashSpongeKind::TurboShake12,
            _ => return Err(SemVmError::Codec),
        };
        let root_mode = match rd.u8()? {
            0 => StateRootMode::RetWord,
            1 => StateRootMode::ArenaHashPtr,
            _ => return Err(SemVmError::Codec),
        };
        let num_regions = rd.u32()?;
        let mut regions = Vec::with_capacity(num_regions);

        let extract_bare_word = |lin: &dsig_slab::word_ops::WordLin| -> Result<usize, SemVmError> {
            if lin.constant == 0 && lin.terms.len() == 1 && lin.terms[0].1 == ShiftOp::Id {
                Ok(lin.terms[0].0)
            } else {
                Err(SemVmError::InvalidProgram("mul row operand must be a single unshifted word".into()))
            }
        };

        for _ in 0..num_regions {
            let region_id = rd.u64()?;
            let name = rd.string()?;
            let cost = rd.u64()?;
            if cost == 0 {
                return Err(SemVmError::InvalidProgram(format!("region '{name}' fuel cost must be >= 1")));
            }
            let wprg = rd.bytes()?;
            let bundle = WordCircuitBundle::from_lean_wprg_bytes(wprg)
                .map_err(|e| SemVmError::InvalidProgram(format!("region '{name}' invalid Lean WPRG: {e:?}")))?;
            bundle
                .validate()
                .map_err(|e| SemVmError::InvalidProgram(format!("region '{name}' invalid WPRG bundle: {e:?}")))?;
            let mut muls = Vec::with_capacity(bundle.mul_rows.len());
            for row in &bundle.mul_rows {
                muls.push(WordMulBinding {
                    a_word: extract_bare_word(&row.lhs)?,
                    b_word: extract_bare_word(&row.rhs)?,
                    lo_word: extract_bare_word(&row.lo)?,
                    hi_word: extract_bare_word(&row.hi)?,
                });
            }
            let system = bundle.and_system;
            let wc = system.word_count;
            if wc < 12 {
                return Err(SemVmError::Codec);
            }

            let en_word = rd.word(wc)?;
            let region_id_word = rd.word(wc)?;
            let call_id_word = rd.word(wc)?;
            let arg0_word = rd.word(wc)?;
            let arg1_word = rd.word(wc)?;
            let fuel_in_word = rd.word(wc)?;
            let ret0_word = rd.word(wc)?;
            let fuel_out_word = rd.word(wc)?;
            let status_word = rd.word(wc)?;
            let epilogue_raw_ret0 = rd.word(wc)?;
            let epilogue_cur_fuel = rd.word(wc)?;
            let epilogue_cur_status = rd.word(wc)?;
            let epilogue_oof_mask = rd.word(wc)?;

            let n_oracles = rd.u32()?;
            let mut oracle_words = Vec::with_capacity(n_oracles);
            for _ in 0..n_oracles {
                oracle_words.push(rd.word(wc)?);
            }

            let n_subcalls = rd.u32()?;
            let mut subcalls = Vec::with_capacity(n_subcalls);
            for _ in 0..n_subcalls {
                subcalls.push(SubcallPort {
                    en_word: rd.word(wc)?,
                    callee_word: rd.word(wc)?,
                    call_id_word: rd.word(wc)?,
                    arg0_word: rd.word(wc)?,
                    arg1_word: rd.word(wc)?,
                    fuel_in_word: rd.word(wc)?,
                    ret0_word: rd.word(wc)?,
                    fuel_out_word: rd.word(wc)?,
                    status_word: rd.word(wc)?,
                });
            }

            let n_arena = rd.u32()?;
            let mut arena_reads = Vec::with_capacity(n_arena);
            for _ in 0..n_arena {
                arena_reads.push(ArenaQueryPort {
                    en_word: rd.word(wc)?,
                    addr_word: rd.word(wc)?,
                    val_word: rd.word(wc)?,
                });
            }

            let n_hash = rd.u32()?;
            let mut hash_ops = Vec::with_capacity(n_hash);
            for _ in 0..n_hash {
                let ho_en = rd.word(wc)?;
                let mut in_words = [0usize; 8];
                for slot in &mut in_words {
                    *slot = rd.word(wc)?;
                }
                let mut out_words = [0usize; 4];
                for slot in &mut out_words {
                    *slot = rd.word(wc)?;
                }
                hash_ops.push(HashOpPort { en_word: ho_en, in_words, out_words });
            }

            let n_body = rd.u32()?;
            let mut body = Vec::with_capacity(n_body);
            for _ in 0..n_body {
                let op = match rd.u8()? {
                    0 => BodyOp::Const { dst: rd.word(wc)?, val: rd.u64()? },
                    1 => BodyOp::Xor { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    2 => BodyOp::And { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    3 => BodyOp::Or { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    4 => BodyOp::Not { dst: rd.word(wc)?, a: rd.word(wc)? },
                    5 => {
                        let dst = rd.word(wc)?;
                        let a = rd.word(wc)?;
                        let tag = rd.u8()?;
                        let arg = rd.u8()?;
                        let op = ShiftOp::decode_lean_tag(tag, arg).ok_or(SemVmError::Codec)?;
                        BodyOp::Shift { dst, a, op }
                    }
                    6 => BodyOp::Add64 { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    7 => BodyOp::Add64Const { dst: rd.word(wc)?, a: rd.word(wc)?, k: rd.u64()? },
                    8 => BodyOp::Sub64 { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    9 => BodyOp::Sub64Const { dst: rd.word(wc)?, a: rd.word(wc)?, k: rd.u64()? },
                    10 => BodyOp::LtMask { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    11 => BodyOp::LtBit { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    12 => BodyOp::EqMask { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    13 => BodyOp::EqBit { dst: rd.word(wc)?, a: rd.word(wc)?, b: rd.word(wc)? },
                    14 => BodyOp::Bit0ToMask { dst: rd.word(wc)?, bit: rd.word(wc)? },
                    15 => BodyOp::Mux {
                        dst: rd.word(wc)?,
                        mask: rd.word(wc)?,
                        t: rd.word(wc)?,
                        f: rd.word(wc)?,
                    },
                    16 => BodyOp::Mul64 {
                        lo: rd.word(wc)?,
                        hi: rd.word(wc)?,
                        a: rd.word(wc)?,
                        b: rd.word(wc)?,
                    },
                    17 => BodyOp::TrapIf {
                        cond_bit: rd.word(wc)?,
                        prev_ok_bit: rd.word(wc)?,
                        prev_status: rd.word(wc)?,
                        trap_en: rd.word(wc)?,
                        trap_mask: rd.word(wc)?,
                        next_status: rd.word(wc)?,
                        next_ok_bit: rd.word(wc)?,
                        next_ok_mask: rd.word(wc)?,
                    },
                    18 => BodyOp::ConsAlloc {
                        cond_bit: rd.word(wc)?,
                        ok_bit: rd.word(wc)?,
                        op_en: rd.word(wc)?,
                        op_en_mask: rd.word(wc)?,
                        fst: rd.word(wc)?,
                        snd: rd.word(wc)?,
                        ptr: rd.word(wc)?,
                        addr_fst: rd.word(wc)?,
                        addr_snd: rd.word(wc)?,
                    },
                    19 => BodyOp::ConsRead {
                        cond_bit: rd.word(wc)?,
                        ok_bit: rd.word(wc)?,
                        op_en: rd.word(wc)?,
                        op_en_mask: rd.word(wc)?,
                        ptr: rd.word(wc)?,
                        addr_fst: rd.word(wc)?,
                        addr_snd: rd.word(wc)?,
                        fst: rd.word(wc)?,
                        snd: rd.word(wc)?,
                    },
                    20 => BodyOp::HashAlloc {
                        cond_bit: rd.word(wc)?,
                        ok_bit: rd.word(wc)?,
                        op_en: rd.word(wc)?,
                        op_en_mask: rd.word(wc)?,
                        vals: [rd.word(wc)?, rd.word(wc)?, rd.word(wc)?, rd.word(wc)?],
                        ptr: rd.word(wc)?,
                        addrs: [rd.word(wc)?, rd.word(wc)?, rd.word(wc)?, rd.word(wc)?],
                    },
                    21 => BodyOp::HashRead {
                        cond_bit: rd.word(wc)?,
                        ok_bit: rd.word(wc)?,
                        op_en: rd.word(wc)?,
                        op_en_mask: rd.word(wc)?,
                        ptr: rd.word(wc)?,
                        addrs: [rd.word(wc)?, rd.word(wc)?, rd.word(wc)?, rd.word(wc)?],
                        vals: [rd.word(wc)?, rd.word(wc)?, rd.word(wc)?, rd.word(wc)?],
                    },
                    22 => BodyOp::ArenaReadWord {
                        cond_bit: rd.word(wc)?,
                        ok_bit: rd.word(wc)?,
                        op_en: rd.word(wc)?,
                        addr: rd.word(wc)?,
                        val: rd.word(wc)?,
                    },
                    23 => {
                        let cond_bit = rd.word(wc)?;
                        let ok_bit = rd.word(wc)?;
                        let op_en = rd.word(wc)?;
                        let mut inputs = [0usize; 8];
                        for slot in &mut inputs {
                            *slot = rd.word(wc)?;
                        }
                        let mut outputs = [0usize; 4];
                        for slot in &mut outputs {
                            *slot = rd.word(wc)?;
                        }
                        BodyOp::Hash64 { cond_bit, ok_bit, op_en, inputs, outputs }
                    }
                    24 => BodyOp::Subcall {
                        cond_bit: rd.word(wc)?,
                        prev_ok_bit: rd.word(wc)?,
                        prev_fuel: rd.word(wc)?,
                        prev_status: rd.word(wc)?,
                        call_en: rd.word(wc)?,
                        call_en_mask: rd.word(wc)?,
                        callee: rd.word(wc)?,
                        child_call_id: rd.word(wc)?,
                        arg0: rd.word(wc)?,
                        arg1: rd.word(wc)?,
                        ret0: rd.word(wc)?,
                        fuel_out: rd.word(wc)?,
                        status: rd.word(wc)?,
                        next_fuel: rd.word(wc)?,
                        next_status: rd.word(wc)?,
                        next_ok_bit: rd.word(wc)?,
                        next_ok_mask: rd.word(wc)?,
                    },
                    _ => return Err(SemVmError::Codec),
                };
                body.push(op);
            }

            let mut jit_inputs = vec![en_word, call_id_word, arg0_word, arg1_word, fuel_in_word];
            jit_inputs.extend_from_slice(&oracle_words);
            let jit = CompiledWordWitness::compile(&system, &jit_inputs)
                .map_err(|e| SemVmError::InvalidProgram(format!("region '{name}' SIMD JIT compile failed: {e:?}")))?;
            let pad_jit_inputs = compute_padding_lane_inputs(
                &system,
                &jit,
                &jit_inputs,
                &body,
                region_id,
                cost,
                en_word,
                region_id_word,
                call_id_word,
                arg0_word,
                arg1_word,
                fuel_in_word,
            )?;

            regions.push(SemRegion {
                region_id,
                name,
                cost,
                system,
                jit,
                en_word,
                region_id_word,
                call_id_word,
                arg0_word,
                arg1_word,
                fuel_in_word,
                ret0_word,
                fuel_out_word,
                status_word,
                subcalls,
                arena_reads,
                hash_ops,
                muls,
                jit_inputs,
                body,
                pad_jit_inputs,
                epilogue_raw_ret0,
                epilogue_cur_fuel,
                epilogue_cur_status,
                epilogue_oof_mask,
            });
        }

        if rd.pos != bytes.len() {
            return Err(SemVmError::Codec);
        }
        Self::new(book_name, regions, hash_kind, root_mode)
    }

    fn from_pinned_sembook(bytes: &[u8], expected_sha256: &str, label: &str) -> Result<Self, SemVmError> {
        if sha256_hex(bytes) != expected_sha256 {
            return Err(SemVmError::InvalidProgram(format!(
                "pinned Lean SVB1 book '{label}' SHA-256 mismatch"
            )));
        }
        Self::from_lean_book_bytes(bytes)
    }

    /// Embedded Lean-emitted `nanobend_adt_tree` 3-region recursive ADT evaluator book.
    pub fn embedded_recursive_tree() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(RECURSIVE_TREE_SEMBOOK, RECURSIVE_TREE_SEMBOOK_SHA256, "recursive_tree")
    }

    /// Embedded Lean-emitted `lazy_merkle_dag_while` Merkle-path walker book under `hash_kind`.
    pub fn embedded_lazy_merkle_loop(hash_kind: HashSpongeKind) -> Result<Self, SemVmError> {
        Ok(Self::from_pinned_sembook(
            LAZY_MERKLE_LOOP_SEMBOOK,
            LAZY_MERKLE_LOOP_SEMBOOK_SHA256,
            "lazy_merkle_loop",
        )?
        .with_hash_kind(hash_kind))
    }

    /// Embedded Lean-emitted `dynamic_contract_book` 4-region dynamic-dispatch book (incl. `IntMul`).
    pub fn embedded_dynamic_dispatch_book() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(
            DYNAMIC_DISPATCH_SEMBOOK,
            DYNAMIC_DISPATCH_SEMBOOK_SHA256,
            "dynamic_dispatch",
        )
    }

    /// Embedded Lean-emitted `guarded_trap` single-region atomic-revert trap book.
    pub fn embedded_guarded_trap() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(GUARDED_TRAP_SEMBOOK, GUARDED_TRAP_SEMBOOK_SHA256, "guarded_trap")
    }

    /// Embedded Lean-emitted `skewed_multi_region_book` 6-region fan-out benchmark book.
    pub fn embedded_skewed_multi_region() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(
            SKEWED_MULTI_REGION_SEMBOOK,
            SKEWED_MULTI_REGION_SEMBOOK_SHA256,
            "skewed_multi_region",
        )
    }

    /// Embedded Lean-emitted `oblivious_branch_and_loop` 4-region `CondSClk` oblivious book.
    pub fn embedded_oblivious_branch_and_loop() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(
            OBLIVIOUS_BRANCH_LOOP_SEMBOOK,
            OBLIVIOUS_BRANCH_LOOP_SEMBOOK_SHA256,
            "oblivious_branch_loop",
        )
    }

    /// Embedded Lean-emitted `secret_trip_count_oblivious` 2-region fuel-quantization oblivious book.
    pub fn embedded_secret_trip_count_oblivious() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(
            SECRET_TRIP_COUNT_SEMBOOK,
            SECRET_TRIP_COUNT_SEMBOOK_SHA256,
            "secret_trip_count",
        )
    }

    /// Execute the program book natively starting at `(entry_region, arg0, arg1, fuel_limit)` with
    /// optional pre-populated write-once `initial_arena` (e.g. persistent Merkle DAG nodes / ADT input).
    pub fn execute(
        &self,
        entry_region: u64,
        arg0: u64,
        arg1: u64,
        fuel_limit: u64,
        pre_root: [u64; 4],
        initial_arena: Vec<u64>,
    ) -> Result<SemExecution, SemVmError> {
        if !initial_arena.len().is_multiple_of(2) {
            return Err(SemVmError::Execution("initial_arena word length must be even (cons pairs)".into()));
        }
        let mut arena_words = initial_arena;
        let mut arena_queries: Vec<(usize, u64)> = Vec::new();
        let mut hash_ops: Vec<([u64; 8], [u64; 4])> = Vec::new();
        let mut region_lane_inputs: Vec<Vec<Vec<u64>>> = vec![Vec::new(); self.regions.len()];
        let mut next_call_id = 2u64;

        let (ret0, fuel_out, outcome) = self.exec_region(
            entry_region,
            1,
            arg0,
            arg1,
            fuel_limit,
            &mut next_call_id,
            &mut arena_words,
            &mut arena_queries,
            &mut hash_ops,
            &mut region_lane_inputs,
        )?;

        let post_root = match self.root_mode {
            StateRootMode::RetWord => [ret0, 0, 0, 0],
            StateRootMode::ArenaHashPtr => {
                if outcome == SemOutcome::Ok {
                    let base = (ret0 as usize).checked_mul(2).ok_or_else(|| {
                        SemVmError::Execution("ArenaHashPtr ret0 overflow".into())
                    })?;
                    if base + 4 > arena_words.len() {
                        return Err(SemVmError::Execution(format!(
                            "ArenaHashPtr ret0={ret0} out of arena bounds ({})",
                            arena_words.len()
                        )));
                    }
                    let mut root = [0u64; 4];
                    for j in 0..4 {
                        root[j] = arena_words[base + j];
                        arena_queries.push((base + j, root[j]));
                    }
                    root
                } else {
                    [0u64; 4]
                }
            }
        };

        let settled_root = if outcome == SemOutcome::Ok { post_root } else { pre_root };
        let activation_counts = region_lane_inputs.iter().map(Vec::len).collect();
        let statement = SemVmStatement {
            entry_region,
            arg0,
            arg1,
            fuel_limit,
            pre_root,
            ret0,
            fuel_out,
            outcome,
            settled_root,
        };
        Ok(SemExecution {
            statement,
            post_root,
            activation_counts,
            region_lane_inputs,
            arena_words,
            arena_queries,
            hash_ops,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_region(
        &self,
        region_id: u64,
        call_id: u64,
        arg0: u64,
        arg1: u64,
        fuel_in: u64,
        next_call_id: &mut u64,
        arena_words: &mut Vec<u64>,
        arena_queries: &mut Vec<(usize, u64)>,
        hash_ops: &mut Vec<([u64; 8], [u64; 4])>,
        region_lane_inputs: &mut [Vec<Vec<u64>>],
    ) -> Result<(u64, u64, SemOutcome), SemVmError> {
        let Some(region) = self.regions.get(region_id as usize) else {
            return Err(SemVmError::Execution(format!("unknown target region_id {region_id}")));
        };
        let mut words = vec![0u64; region.system.word_count];
        words[region.en_word] = 1;
        words[region.region_id_word] = region.region_id;
        words[region.call_id_word] = call_id;
        words[region.arg0_word] = arg0;
        words[region.arg1_word] = arg1;
        words[region.fuel_in_word] = fuel_in;

        // Preamble words (matches `PanZk.Zkvm.SemVmRegionsEmit.SemReg.initState` word-for-word).
        let oof_self = fuel_in < region.cost;
        let oof_mask = if oof_self { !0u64 } else { 0u64 };
        let fuel_after_self = fuel_in.wrapping_sub(region.cost);
        let init_ok_mask = !oof_mask;
        let init_ok_bit = u64::from(!oof_self);
        let init_status = u64::from(oof_self);

        // Set preamble derived slots used by `BodyOp`s.
        words[region.epilogue_oof_mask] = oof_mask;
        // Locate initial `cur_fuel`, `cur_ok_bit`, `cur_ok_mask`, `cur_status` (words 6..12 of `initState`).
        words[6] = !0u64; // en_mask
        words[7] = fuel_after_self;
        words[8] = oof_mask;
        words[9] = init_ok_mask;
        words[10] = init_ok_bit;
        words[11] = init_status;

        for op in &region.body {
            match *op {
                BodyOp::Const { dst, val } => words[dst] = val,
                BodyOp::Xor { dst, a, b } => words[dst] = words[a] ^ words[b],
                BodyOp::And { dst, a, b } => words[dst] = words[a] & words[b],
                BodyOp::Or { dst, a, b } => words[dst] = words[a] | words[b],
                BodyOp::Not { dst, a } => words[dst] = !words[a],
                BodyOp::Shift { dst, a, op } => words[dst] = op.apply(words[a]),
                BodyOp::Add64 { dst, a, b } => words[dst] = words[a].wrapping_add(words[b]),
                BodyOp::Add64Const { dst, a, k } => words[dst] = words[a].wrapping_add(k),
                BodyOp::Sub64 { dst, a, b } => words[dst] = words[a].wrapping_sub(words[b]),
                BodyOp::Sub64Const { dst, a, k } => words[dst] = words[a].wrapping_sub(k),
                BodyOp::LtMask { dst, a, b } => words[dst] = if words[a] < words[b] { !0u64 } else { 0 },
                BodyOp::LtBit { dst, a, b } => words[dst] = u64::from(words[a] < words[b]),
                BodyOp::EqMask { dst, a, b } => words[dst] = if words[a] == words[b] { !0u64 } else { 0 },
                BodyOp::EqBit { dst, a, b } => words[dst] = u64::from(words[a] == words[b]),
                BodyOp::Bit0ToMask { dst, bit } => words[dst] = 0u64.wrapping_sub(words[bit] & 1),
                BodyOp::Mux { dst, mask, t, f } => words[dst] = (words[mask] & (words[t] ^ words[f])) ^ words[f],
                BodyOp::Mul64 { lo, hi, a, b } => {
                    let p = mul_u64_to_u128(words[a], words[b]);
                    words[lo] = p as u64;
                    words[hi] = (p >> 64) as u64;
                }
                BodyOp::TrapIf {
                    cond_bit,
                    prev_ok_bit,
                    prev_status,
                    trap_en,
                    trap_mask,
                    next_status,
                    next_ok_bit,
                    next_ok_mask,
                } => {
                    let te = (words[prev_ok_bit] & words[cond_bit]) & 1;
                    let tm = 0u64.wrapping_sub(te);
                    words[trap_en] = te;
                    words[trap_mask] = tm;
                    words[next_status] = (tm & ((SemOutcome::Trap as u64) ^ words[prev_status])) ^ words[prev_status];
                    words[next_ok_bit] = words[prev_ok_bit] & (te ^ 1);
                    words[next_ok_mask] = 0u64.wrapping_sub(words[next_ok_bit]);
                }
                BodyOp::ConsAlloc {
                    cond_bit,
                    ok_bit,
                    op_en,
                    op_en_mask,
                    fst,
                    snd,
                    ptr,
                    addr_fst,
                    addr_snd,
                } => {
                    let en = (words[ok_bit] & words[cond_bit]) & 1;
                    words[op_en] = en;
                    words[op_en_mask] = 0u64.wrapping_sub(en);
                    if en == 1 {
                        let cell_id = (arena_words.len() / 2) as u64;
                        let a0 = arena_words.len();
                        let fv = words[fst];
                        let sv = words[snd];
                        arena_words.push(fv);
                        arena_words.push(sv);
                        arena_queries.push((a0, fv));
                        arena_queries.push((a0 + 1, sv));
                        words[ptr] = cell_id;
                        words[addr_fst] = a0 as u64;
                        words[addr_snd] = (a0 + 1) as u64;
                    } else {
                        words[ptr] = 0;
                        words[addr_fst] = 0;
                        words[addr_snd] = 1;
                    }
                }
                BodyOp::ConsRead {
                    cond_bit,
                    ok_bit,
                    op_en,
                    op_en_mask,
                    ptr,
                    addr_fst,
                    addr_snd,
                    fst,
                    snd,
                } => {
                    let en = (words[ok_bit] & words[cond_bit]) & 1;
                    words[op_en] = en;
                    words[op_en_mask] = 0u64.wrapping_sub(en);
                    let p = words[ptr];
                    words[addr_fst] = p << 1;
                    words[addr_snd] = words[addr_fst] ^ 1;
                    if en == 1 {
                        let a0 = (p as usize).checked_mul(2).ok_or_else(|| {
                            SemVmError::Execution("cons_read ptr overflow".into())
                        })?;
                        if a0 + 2 > arena_words.len() {
                            return Err(SemVmError::Execution(format!(
                                "cons_read ptr {p} out of arena bounds ({})",
                                arena_words.len() / 2
                            )));
                        }
                        let fv = arena_words[a0];
                        let sv = arena_words[a0 + 1];
                        arena_queries.push((a0, fv));
                        arena_queries.push((a0 + 1, sv));
                        words[fst] = fv;
                        words[snd] = sv;
                    } else {
                        words[fst] = 0;
                        words[snd] = 0;
                    }
                }
                BodyOp::HashAlloc {
                    cond_bit,
                    ok_bit,
                    op_en,
                    op_en_mask,
                    vals,
                    ptr,
                    addrs,
                } => {
                    let en = (words[ok_bit] & words[cond_bit]) & 1;
                    words[op_en] = en;
                    words[op_en_mask] = 0u64.wrapping_sub(en);
                    if en == 1 {
                        let cell_id = (arena_words.len() / 2) as u64;
                        let a0 = arena_words.len();
                        for j in 0..4 {
                            let v = words[vals[j]];
                            arena_words.push(v);
                            arena_queries.push((a0 + j, v));
                            words[addrs[j]] = (a0 + j) as u64;
                        }
                        words[ptr] = cell_id;
                    } else {
                        words[ptr] = 0;
                        for j in 0..4 {
                            words[addrs[j]] = j as u64;
                        }
                    }
                }
                BodyOp::HashRead {
                    cond_bit,
                    ok_bit,
                    op_en,
                    op_en_mask,
                    ptr,
                    addrs,
                    vals,
                } => {
                    let en = (words[ok_bit] & words[cond_bit]) & 1;
                    words[op_en] = en;
                    words[op_en_mask] = 0u64.wrapping_sub(en);
                    let p = words[ptr];
                    let a0 = p << 1;
                    words[addrs[0]] = a0;
                    words[addrs[1]] = a0 ^ 1;
                    words[addrs[2]] = a0.wrapping_add(2);
                    words[addrs[3]] = words[addrs[2]] ^ 1;
                    if en == 1 {
                        let idx = (p as usize).checked_mul(2).ok_or_else(|| {
                            SemVmError::Execution("hash_read ptr overflow".into())
                        })?;
                        if idx + 4 > arena_words.len() {
                            return Err(SemVmError::Execution(format!(
                                "hash_read ptr {p} out of arena bounds ({})",
                                arena_words.len()
                            )));
                        }
                        for j in 0..4 {
                            let v = arena_words[idx + j];
                            arena_queries.push((idx + j, v));
                            words[vals[j]] = v;
                        }
                    } else {
                        for j in 0..4 {
                            words[vals[j]] = 0;
                        }
                    }
                }
                BodyOp::ArenaReadWord { cond_bit, ok_bit, op_en, addr, val } => {
                    let en = (words[ok_bit] & words[cond_bit]) & 1;
                    words[op_en] = en;
                    if en == 1 {
                        let a = words[addr] as usize;
                        if a >= arena_words.len() {
                            return Err(SemVmError::Execution(format!(
                                "arena_read_word addr {a} >= arena len {}",
                                arena_words.len()
                            )));
                        }
                        let v = arena_words[a];
                        arena_queries.push((a, v));
                        words[val] = v;
                    } else {
                        words[val] = 0;
                    }
                }
                BodyOp::Hash64 { cond_bit, ok_bit, op_en, inputs, outputs } => {
                    let en = (words[ok_bit] & words[cond_bit]) & 1;
                    words[op_en] = en;
                    if en == 1 {
                        let in_vals: [u64; 8] = core::array::from_fn(|i| words[inputs[i]]);
                        let out_vals = self.hash_kind.hash64(in_vals);
                        hash_ops.push((in_vals, out_vals));
                        for i in 0..4 {
                            words[outputs[i]] = out_vals[i];
                        }
                    } else {
                        for o in outputs {
                            words[o] = 0;
                        }
                    }
                }
                BodyOp::Subcall {
                    cond_bit,
                    prev_ok_bit,
                    prev_fuel,
                    prev_status,
                    call_en,
                    call_en_mask,
                    callee,
                    child_call_id,
                    arg0,
                    arg1,
                    ret0,
                    fuel_out,
                    status,
                    next_fuel,
                    next_status,
                    next_ok_bit,
                    next_ok_mask,
                } => {
                    let en = (words[prev_ok_bit] & words[cond_bit]) & 1;
                    let mask = 0u64.wrapping_sub(en);
                    words[call_en] = en;
                    words[call_en_mask] = mask;
                    if en == 1 {
                        let cid = *next_call_id;
                        *next_call_id = next_call_id.wrapping_add(1);
                        let (cr, cf, cs) = self.exec_region(
                            words[callee],
                            cid,
                            words[arg0],
                            words[arg1],
                            words[prev_fuel],
                            next_call_id,
                            arena_words,
                            arena_queries,
                            hash_ops,
                            region_lane_inputs,
                        )?;
                        words[child_call_id] = cid;
                        words[ret0] = cr;
                        words[fuel_out] = cf;
                        words[status] = cs as u64;
                        words[next_fuel] = cf;
                        if cs != SemOutcome::Ok {
                            words[next_status] = cs as u64;
                            words[next_ok_bit] = 0;
                            words[next_ok_mask] = 0;
                        } else {
                            words[next_status] = words[prev_status];
                            words[next_ok_bit] = words[prev_ok_bit];
                            words[next_ok_mask] = 0u64.wrapping_sub(words[prev_ok_bit]);
                        }
                    } else {
                        words[child_call_id] = 0;
                        words[ret0] = 0;
                        words[fuel_out] = 0;
                        words[status] = 0;
                        words[next_fuel] = words[prev_fuel];
                        words[next_status] = words[prev_status];
                        words[next_ok_bit] = words[prev_ok_bit];
                        words[next_ok_mask] = 0u64.wrapping_sub(words[prev_ok_bit]);
                    }
                }
            }
        }

        // Compute epilogue outputs & capture compact `jit_inputs` for SIMD batch witness evaluation!
        let final_status_u64 = words[region.epilogue_cur_status];
        let final_outcome = SemOutcome::from_u64(final_status_u64)
            .ok_or_else(|| SemVmError::Execution(format!("invalid status {final_status_u64}")))?;
        let final_fuel_out = if oof_self { fuel_in } else { words[region.epilogue_cur_fuel] };
        let final_ret0 = if final_outcome == SemOutcome::Ok { words[region.epilogue_raw_ret0] } else { 0 };

        let lane_in: Vec<u64> = region.jit_inputs.iter().map(|&w| words[w]).collect();
        region_lane_inputs[region_id as usize].push(lane_in);
        Ok((final_ret0, final_fuel_out, final_outcome))
    }

    /// Compute the canonical dynamic [`SemTraceShape`] for an execution under `zk` / `akita` flags.
    fn compute_shape(&self, exec: &SemExecution, zk: bool, akita: bool) -> SemTraceShape {
        let region_lane_vars: Vec<Option<usize>> = exec
            .activation_counts
            .iter()
            .map(|&n| {
                if n == 0 {
                    None
                } else {
                    Some(n.next_power_of_two().trailing_zeros() as usize)
                }
            })
            .collect();

        let plain_entry = load_entry_system(self.root_mode, false);
        let arena_hosts = !self.link_hosts(LinkKind::Arena, &plain_entry, &region_lane_vars, false).is_empty();
        let hash_hosts = !self.link_hosts(LinkKind::Hash, &plain_entry, &region_lane_vars, false).is_empty();
        let arena = if exec.arena_queries.is_empty() && !arena_hosts {
            None
        } else {
            let mut log_k = exec.arena_words.len().max(4).next_power_of_two().trailing_zeros() as usize;
            if !log_k.is_multiple_of(2) {
                log_k += 1;
            }
            let log_n = exec.arena_queries.len().max(2).next_power_of_two().trailing_zeros() as usize;
            Some(ArenaShape { log_k, log_n })
        };

        // Every mode keeps a sponge table (of at least two instances, so a pointer has a bit)
        // whenever an active region has hash ports, as it keeps an arena for arena ports.
        let hash_log_instances = if exec.hash_ops.is_empty() && !hash_hosts {
            None
        } else {
            Some((exec.hash_ops.len().max(1).next_power_of_two().trailing_zeros() as usize).max(1))
        };

        let total_muls: usize = self
            .regions
            .iter()
            .zip(&region_lane_vars)
            .map(|(r, opt_lv)| opt_lv.map_or(0, |lv| r.muls.len() * (1usize << lv)))
            .sum();
        let intmul_log_n = if total_muls == 0 {
            None
        } else {
            let min_log = if zk { 2 } else { 0 };
            Some((total_muls.next_power_of_two().trailing_zeros() as usize).max(min_log))
        };

        let mut shape = SemTraceShape {
            region_lane_vars,
            arena,
            hash_log_instances,
            intmul_log_n,
            akita_pad: false,
        };
        if akita {
            let trial_layout = self.build_plain_layout(&shape).expect("trial layout");
            if trial_layout.bit_vars() < AKITA_MIN_BIT_VARS {
                shape.akita_pad = true;
            }
        }
        shape
    }

    fn validate_shape(&self, shape: &SemTraceShape, zk: bool) -> Result<(), SemVmError> {
        if shape.region_lane_vars.len() != self.regions.len() {
            return Err(SemVmError::InvalidStatement("trace_shape region count mismatch".into()));
        }
        if shape.region_lane_vars.iter().all(Option::is_none) {
            return Err(SemVmError::InvalidStatement("at least one region must be active".into()));
        }
        let total_muls: usize = self
            .regions
            .iter()
            .zip(&shape.region_lane_vars)
            .map(|(r, opt_lv)| opt_lv.map_or(0, |lv| r.muls.len() * (1usize << lv)))
            .sum();
        if total_muls == 0 {
            if shape.intmul_log_n.is_some() {
                return Err(SemVmError::InvalidStatement("unexpected intmul_log_n when active muls == 0".into()));
            }
        } else {
            let Some(lm) = shape.intmul_log_n else {
                return Err(SemVmError::InvalidStatement("missing intmul_log_n for active mul regions".into()));
            };
            let min_log = if zk { 2 } else { 0 };
            if lm < min_log || (1usize << lm) < total_muls {
                return Err(SemVmError::InvalidStatement("intmul_log_n too small for active mul slots".into()));
            }
        }
        if let Some(a) = shape.arena {
            if a.log_k < 2 || !a.log_k.is_multiple_of(2) || a.log_k > 32 || a.log_n < 1 {
                return Err(SemVmError::InvalidStatement("invalid arena shape".into()));
            }
        } else if !self.link_hosts(LinkKind::Arena, &load_entry_system(self.root_mode, false), &shape.region_lane_vars, false).is_empty() {
            // Without an arena there is no pointer link to hold an enabled arena port to a cell.
            return Err(SemVmError::InvalidStatement("active arena ports need an arena".into()));
        }
        if !self.link_hosts(LinkKind::Hash, &load_entry_system(self.root_mode, false), &shape.region_lane_vars, false).is_empty() {
            // Likewise a hash port needs a sponge table of at least two instances to point into.
            if shape.hash_log_instances.is_none_or(|lh| lh < 1) {
                return Err(SemVmError::InvalidStatement("active hash ports need a sponge table".into()));
            }
        }
        Ok(())
    }

    fn statement_bytes(&self, stmt: &SemVmStatement, shape: &SemTraceShape) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.name.len() as u64).to_le_bytes());
        out.extend_from_slice(self.name.as_bytes());
        out.push(self.hash_kind.domain_byte());
        out.push(self.hash_kind.rounds() as u8);
        out.push(match self.root_mode {
            StateRootMode::RetWord => 0,
            StateRootMode::ArenaHashPtr => 1,
        });
        for r in &self.regions {
            out.extend_from_slice(&r.cost.to_le_bytes());
            let wprg = r.to_wprg_bytes();
            out.extend_from_slice(&(wprg.len() as u64).to_le_bytes());
            out.extend_from_slice(&wprg);
        }
        out.extend_from_slice(&stmt.to_bytes());
        shape.write_to(&mut out);
        out
    }

    fn build_plain_layout(&self, shape: &SemTraceShape) -> Result<Layout, SemVmError> {
        let entry = load_entry_system(self.root_mode, false);
        let mut specs: Vec<(String, usize)> = vec![("entry".into(), WordAndCo::segment_vars(&entry.sys))];
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                specs.push((format!("r{k}"), SimdWordAndCo::segment_vars(&self.regions[k].system, lv)));
            }
        }
        if let Some(a) = shape.arena {
            specs.push(("arena".into(), 6 + a.log_k));
            for host in self.link_hosts(LinkKind::Arena, &entry, &shape.region_lane_vars, false) {
                specs.push((host.ptr_seg.clone(), host.ptr_seg_vars()));
            }
        }
        if let Some(lh) = shape.hash_log_instances {
            specs.push(("keccak".into(), KeccakCo::vars(1usize << lh)));
            for host in self.link_hosts(LinkKind::Hash, &entry, &shape.region_lane_vars, false) {
                specs.push((host.ptr_seg.clone(), host.ptr_seg_vars()));
            }
        }
        for host in self.link_hosts(LinkKind::Exec, &entry, &shape.region_lane_vars, false) {
            specs.push((host.ptr_seg.clone(), host.ptr_seg_vars()));
        }
        if let Some(lm) = shape.intmul_log_n {
            specs.push(("intmul".into(), IntMulCo::segment_vars(IntMulMode::General { log_n: lm })));
        }
        if shape.akita_pad {
            specs.push(("akita_pad".into(), AKITA_MIN_BIT_VARS));
        }
        let refs: Vec<(&str, usize)> = specs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        Layout::new(&refs).map_err(|e| SemVmError::Layout(format!("{e:?}")))
    }

    /// The hosts of a pointer link: the entry and every active region with ports of that kind.
    /// Arena ports are `(en, addr, val)`; hash ports `(en, in[0..8], out[0..4])`, which only regions
    /// have; call ports (the entry's root call and every subcall) read the 9-word activation record
    /// of [`Self::exec_parts`] with `en` as its first value. In the hiding mode (`zk`) a host is a [`WordAndZkCo`] segment: its data half holds the
    /// lanes (`2^max(lv + wv, 6)` words, so a region host may have lanes past its `2^lv` that no
    /// circuit constrains: their ports only read, and no target part includes them) and its
    /// blinding half, which the link never reads, is the segment's top variable.
    fn link_hosts(&self, kind: LinkKind, entry: &EntrySystem, region_lane_vars: &[Option<usize>], zk: bool) -> Vec<LinkHostSpec> {
        let arena = |reads: &[ArenaQueryPort]| -> Vec<LinkPort> {
            reads.iter().map(|p| LinkPort::indexed(p.en_word, p.addr_word, p.val_word)).collect()
        };
        let hash = |ops: &[HashOpPort]| -> Vec<LinkPort> {
            ops.iter()
                .map(|h| LinkPort {
                    en_word: h.en_word,
                    addr_word: None,
                    val_words: h.in_words.iter().chain(&h.out_words).copied().collect(),
                })
                .collect()
        };
        let call = |ports: &[SubcallPort]| -> Vec<LinkPort> {
            ports
                .iter()
                .map(|c| LinkPort {
                    en_word: c.en_word,
                    addr_word: None,
                    val_words: vec![
                        c.en_word,
                        c.callee_word,
                        c.call_id_word,
                        c.arg0_word,
                        c.arg1_word,
                        c.fuel_in_word,
                        c.ret0_word,
                        c.fuel_out_word,
                        c.status_word,
                    ],
                })
                .collect()
        };
        let prefix = match kind {
            LinkKind::Arena => "p",
            LinkKind::Hash => "q",
            LinkKind::Exec => "c",
        };
        let entry_ports = match kind {
            LinkKind::Arena => arena(&entry.arena_reads),
            LinkKind::Hash => Vec::new(),
            // The root call: the entry's call tuple, read from the activation it starts.
            LinkKind::Exec => call(&[SubcallPort {
                en_word: entry.w_en,
                callee_word: entry.w_region,
                call_id_word: entry.w_call_id,
                arg0_word: entry.w_arg0,
                arg1_word: entry.w_arg1,
                fuel_in_word: entry.w_fuel_in,
                ret0_word: entry.w_ret0,
                fuel_out_word: entry.w_fuel_out,
                status_word: entry.w_status,
            }]),
        };
        let mut hosts = Vec::new();
        if !entry_ports.is_empty() {
            hosts.push(LinkHostSpec {
                seg: "entry".into(),
                ptr_seg: format!("{prefix}_entry"),
                lane_vars: 0,
                stride_vars: if zk { 6 + entry.sys.word_vars() } else { WordAndCo::segment_vars(&entry.sys) },
                ports: entry_ports,
            });
        }
        for (k, (r, opt_lv)) in self.regions.iter().zip(region_lane_vars).enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let ports = match kind {
                LinkKind::Arena => arena(&r.arena_reads),
                LinkKind::Hash => hash(&r.hash_ops),
                LinkKind::Exec => call(&r.subcalls),
            };
            if !ports.is_empty() {
                let wv = r.system.transparent_word_vars();
                hosts.push(LinkHostSpec {
                    seg: format!("r{k}"),
                    ptr_seg: format!("{prefix}{k}"),
                    lane_vars: if zk { (lv + wv).max(6) - wv } else { lv },
                    stride_vars: 6 + wv,
                    ports,
                });
            }
        }
        hosts
    }

    /// The exec link's target: one part per active region, whose records are its lanes
    /// `(en, region_id, call_id, arg0, arg1, fuel_in, ret0, fuel_out, status)` as
    /// `(segment, entry_vars, slot_vars, column bit offsets)`. A call port reads the activation it
    /// calls through its pointer (see `notes/pointer-link.md`, section 5).
    ///
    /// A part is exactly the `2^lv` lanes the region's circuit constrains, in every mode. A hiding
    /// segment's data half can be larger (`2^max(lv + wv, 6)` words); the words past the lanes
    /// are constrained by nothing, so a part that reached them would let a call read a record the
    /// prover wrote freely (`notes/pointer-link.md`, section 8; Lean
    /// `PanZk.Zkvm.ExecLookup.tooth_unconstrained_lane_forges`).
    fn exec_parts(&self, region_lane_vars: &[Option<usize>]) -> Vec<(String, usize, usize, Vec<usize>)> {
        self.regions
            .iter()
            .zip(region_lane_vars)
            .enumerate()
            .filter_map(|(k, (r, opt_lv))| {
                let lv = (*opt_lv)?;
                let wv = r.system.transparent_word_vars();
                let words = [
                    r.en_word,
                    r.region_id_word,
                    r.call_id_word,
                    r.arg0_word,
                    r.arg1_word,
                    r.fuel_in_word,
                    r.ret0_word,
                    r.fuel_out_word,
                    r.status_word,
                ];
                Some((format!("r{k}"), lv, 6 + wv, words.iter().map(|&w| w << 6).collect()))
            })
            .collect()
    }

    /// The target and hosts of the lookups of one kind of port: arena ports into the `"arena"`
    /// segment's words, hash ports into the `"keccak"` segment's instance records (8 input words,
    /// then 4 output words). Transparently the records are those of [`KeccakCo`] (the outputs in
    /// the segment's upper half); in the hiding mode (`zk`) they are the tiled sponge
    /// [`WordSystem`]'s instance slots ([`load_keccak_zk_system`]). `None` when no host has such ports.
    fn link_parts(
        &self,
        kind: LinkKind,
        layout: &Layout,
        entry: &EntrySystem,
        shape: &SemTraceShape,
        zk: bool,
    ) -> Result<Option<(LinkTarget, Vec<LinkHost>)>, SemVmError> {
        let id = |n: &str| layout.id(n).ok_or_else(|| SemVmError::Layout(format!("missing {n} seg")));
        let target = match kind {
            LinkKind::Arena => {
                let Some(a) = shape.arena else { return Ok(None) };
                LinkTarget::words(id("arena")?, a.log_k)
            }
            LinkKind::Hash => {
                let Some(lh) = shape.hash_log_instances else { return Ok(None) };
                let (slot_vars, columns) = if zk {
                    let (_, stride_vars) = keccak_zk_instance(self.hash_kind);
                    let (ins, outs) = keccak_zk_record_words(self.hash_kind);
                    (6 + stride_vars, ins.iter().chain(&outs).map(|&w| w << 6).collect())
                } else {
                    let slot_vars = KeccakCo::vars(1) - 1;
                    let upper = 1usize << (slot_vars + lh);
                    (slot_vars, (0..8).map(|j| j << 6).chain((0..4).map(|j| upper + (j << 6))).collect())
                };
                LinkTarget::records(vec![TargetPart { seg: id("keccak")?, entry_vars: lh, slot_vars, columns }])
            }
            LinkKind::Exec => LinkTarget::records(
                self.exec_parts(&shape.region_lane_vars)
                    .into_iter()
                    .map(|(seg, entry_vars, slot_vars, columns)| Ok(TargetPart { seg: id(&seg)?, entry_vars, slot_vars, columns }))
                    .collect::<Result<Vec<_>, SemVmError>>()?,
            ),
        };
        let hosts = self
            .link_hosts(kind, entry, &shape.region_lane_vars, zk)
            .into_iter()
            .map(|h| {
                Ok(LinkHost { seg: id(&h.seg)?, lane_vars: h.lane_vars, stride_vars: h.stride_vars, ptr_seg: id(&h.ptr_seg)?, ports: h.ports })
            })
            .collect::<Result<Vec<_>, SemVmError>>()?;
        Ok((!hosts.is_empty()).then_some((target, hosts)))
    }

    /// The transparent lookups of one kind of port ([`Self::link_parts`]).
    fn build_link(
        &self,
        kind: LinkKind,
        layout: &Layout,
        entry: &EntrySystem,
        shape: &SemTraceShape,
    ) -> Result<Option<PointerLinkCo>, SemVmError> {
        let Some((target, hosts)) = self.link_parts(kind, layout, entry, shape, false)? else { return Ok(None) };
        PointerLinkCo::new(layout, target, hosts).map(Some).map_err(|e| SemVmError::Layout(format!("{kind:?} link: {e:?}")))
    }

    /// The transparent call/return link. Every trace has one: the entry's root call is a port.
    fn exec_link(&self, layout: &Layout, entry: &EntrySystem, shape: &SemTraceShape) -> Result<PointerLinkCo, SemVmError> {
        self.build_link(LinkKind::Exec, layout, entry, shape)?.ok_or_else(|| SemVmError::Layout("no exec link".into()))
    }

    /// The hiding call/return link ([`Self::exec_link`]).
    fn exec_zk_link(&self, layout: &Layout, entry: &EntrySystem, shape: &SemTraceShape) -> Result<PointerLinkZkCo, SemVmError> {
        self.build_zk_link(LinkKind::Exec, layout, entry, shape)?.ok_or_else(|| SemVmError::Layout("no exec link".into()))
    }

    /// The hiding lookups of one kind of port ([`Self::link_parts`]), blinded by the
    /// `"{arena,hash}_blind"` segment.
    fn build_zk_link(
        &self,
        kind: LinkKind,
        layout: &Layout,
        entry: &EntrySystem,
        shape: &SemTraceShape,
    ) -> Result<Option<PointerLinkZkCo>, SemVmError> {
        let Some((target, hosts)) = self.link_parts(kind, layout, entry, shape, true)? else { return Ok(None) };
        let blind = layout.id(kind.blind_seg()).ok_or_else(|| SemVmError::Layout(format!("missing {} seg", kind.blind_seg())))?;
        PointerLinkZkCo::new(layout, target, hosts, blind).map(Some).map_err(|e| SemVmError::Layout(format!("{kind:?} zk link: {e:?}")))
    }

    /// Layout segments of the hiding link of one kind: the pointer segments and the blinding
    /// segment, sized from the same hosts [`Self::build_zk_link`] uses.
    fn zk_link_specs(&self, kind: LinkKind, entry: &EntrySystem, shape: &SemTraceShape) -> Vec<(String, usize)> {
        let specs = self.link_hosts(kind, entry, &shape.region_lane_vars, true);
        if specs.is_empty() {
            return Vec::new();
        }
        let probe: Vec<LinkHost> = specs
            .iter()
            .map(|h| LinkHost { seg: SegId(0), lane_vars: h.lane_vars, stride_vars: h.stride_vars, ptr_seg: SegId(0), ports: h.ports.clone() })
            .collect();
        // Only the target's entry counts and coordinate count size the blinding segment.
        let target = match (kind, shape.arena, shape.hash_log_instances) {
            (LinkKind::Arena, Some(a), _) => LinkTarget::words(SegId(0), a.log_k),
            (LinkKind::Hash, _, Some(lh)) => {
                LinkTarget::records(vec![TargetPart { seg: SegId(0), entry_vars: lh, slot_vars: 6, columns: vec![0; 12] }])
            }
            (LinkKind::Exec, _, _) => LinkTarget::records(
                self.exec_parts(&shape.region_lane_vars)
                    .into_iter()
                    .map(|(_, entry_vars, slot_vars, columns)| TargetPart { seg: SegId(0), entry_vars, slot_vars, columns })
                    .collect(),
            ),
            _ => return Vec::new(),
        };
        let mut out: Vec<(String, usize)> = specs.iter().map(|h| (h.ptr_seg.clone(), h.ptr_seg_vars())).collect();
        if let Some(v) = PointerLinkZkCo::blind_seg_vars(&target, &probe) {
            out.push((kind.blind_seg().into(), v));
        }
        out
    }

    /// The Keccak sponge coprocessor of `2^lh` hash instances.
    fn sponge_co(&self, layout: &Layout, lh: usize) -> Result<KeccakSponge1BlockCo, SemVmError> {
        let kseg = layout.id("keccak").ok_or_else(|| SemVmError::Layout("missing keccak seg".into()))?;
        KeccakSponge1BlockCo::new(self.hash_kind.variant(), kseg, 1usize << lh, 64, self.hash_kind.domain_byte())
            .map_err(|e| SemVmError::Layout(format!("keccak: {e:?}")))
    }

    fn build_ragged_regions_co<'a>(
        &'a self,
        layout: &Layout,
        shape: &SemTraceShape,
    ) -> Result<RaggedSimdWordAndCo<'a>, SemVmError> {
        let mut specs = Vec::new();
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                let seg = layout
                    .id(&format!("r{k}"))
                    .ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
                specs.push(RaggedRegionSpec::new(seg, lv, &self.regions[k].system));
            }
        }
        RaggedSimdWordAndCo::new(layout, &specs)
            .map_err(|e| SemVmError::Layout(format!("ragged regions: {e:?}")))
    }

    fn build_zk_systems_and_layout(&self, shape: &SemTraceShape, oblivious: bool) -> Result<ZkPlan, SemVmError> {
        let entry = load_entry_system(self.root_mode, oblivious);
        let mut specs: Vec<(String, usize)> = vec![("entry".into(), entry.sys.segment_vars())];
        let mut tiled_regions: Vec<Option<WordSystem>> = Vec::with_capacity(self.regions.len());
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                let tiled = self.regions[k].system.tile_lanes(lv);
                specs.push((format!("r{k}"), tiled.segment_vars()));
                tiled_regions.push(Some(tiled));
            } else {
                tiled_regions.push(None);
            }
        }
        if let Some(a) = shape.arena {
            specs.push(("arena".into(), 6 + a.log_k));
            specs.extend(self.zk_link_specs(LinkKind::Arena, &entry, shape));
        }
        let keccak_zk = shape.hash_log_instances.map(|lh| {
            let kz = load_keccak_zk_system(self.hash_kind, 1usize << lh);
            specs.push(("keccak".into(), kz.segment_vars()));
            specs.extend(self.zk_link_specs(LinkKind::Hash, &entry, shape));
            kz
        });
        specs.extend(self.zk_link_specs(LinkKind::Exec, &entry, shape));
        if let Some(lm) = shape.intmul_log_n {
            specs.push(("intmul".into(), IntMulMode::General { log_n: lm }.segment_vars()));
        }
        let refs: Vec<(&str, usize)> = specs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&refs).map_err(|e| SemVmError::Layout(format!("{e:?}")))?;
        Ok(ZkPlan { entry, tiled_regions, keccak_zk, layout })
    }

    /// Build public statement pins and cross-segment bridge [`Wiring`] (plain/Akita mode).
    fn build_plain_wiring(
        &self,
        layout: &Layout,
        entry: &EntrySystem,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
    ) -> Result<Wiring, SemVmError> {
        let mut w = Wiring::default();
        let entry_co = WordAndCo::new(layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry co: {e:?}")))?;
        pin_entry_statement(&mut w, |word_idx| entry_co.bit_position(layout, word_idx, 0), entry, stmt, None);

        if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Layout(format!("intmul: {e:?}")))?;
            let mut slot = 0usize;
            for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
                let Some(lv) = *opt_lv else { continue };
                let r = &self.regions[k];
                if r.muls.is_empty() {
                    continue;
                }
                let rco = SimdWordAndCo::new(layout, &format!("r{k}"), &r.system, lv)
                    .map_err(|e| SemVmError::Layout(format!("r{k}: {e:?}")))?;
                for l in 0..(1usize << lv) {
                    for m in &r.muls {
                        wire_intmul_slot(
                            &mut w,
                            |word_idx| rco.bit_position(layout, l, word_idx, 0),
                            |off, bit| mul_co.bit_position(layout, slot, off, bit),
                            m,
                        );
                        slot += 1;
                    }
                }
            }
        }

        Ok(w)
    }

    fn build_zk_wiring(
        &self,
        plan: &ZkPlan,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        fuel_envelope: Option<u64>,
    ) -> Result<Wiring, SemVmError> {
        let layout = &plan.layout;
        let mut w = Wiring::default();
        let entry_co = WordAndZkCo::new(layout, "entry", &plan.entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry zk: {e:?}")))?;
        pin_entry_statement(
            &mut w,
            |word_idx| entry_co.bit_position(layout, word_idx, 0),
            &plan.entry,
            stmt,
            fuel_envelope,
        );

        if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulZkCo::new(layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Layout(format!("intmul zk: {e:?}")))?;
            let mut slot = 0usize;
            for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
                let Some(lv) = *opt_lv else { continue };
                let r = &self.regions[k];
                if r.muls.is_empty() {
                    continue;
                }
                let tiled = plan.tiled_regions[k].as_ref().expect("tiled region");
                let rco = WordAndZkCo::new(layout, &format!("r{k}"), tiled)
                    .map_err(|e| SemVmError::Layout(format!("r{k} zk: {e:?}")))?;
                let wv = r.system.transparent_word_vars();
                for l in 0..(1usize << lv) {
                    let lane_base = l << wv;
                    for m in &r.muls {
                        wire_intmul_slot(
                            &mut w,
                            |word_idx| rco.bit_position(layout, lane_base + word_idx, 0),
                            |off, bit| mul_co.bit_position(layout, slot, off, bit),
                            m,
                        );
                        slot += 1;
                    }
                }
            }
        }

        Ok(w)
    }

    /// Assemble the transparent spine table for `exec` using 1-pass SIMD witness evaluation
    /// ([`CompiledWordWitness::eval_batch`]). Returned [`SemPlainTable`] can be passed to
    /// [`Self::prove_plain_table_binpcs`] / [`Self::prove_plain_table_akita`] (or mutated in
    /// adversarial falsifier tests).
    pub fn assemble_plain_table(&self, exec: &SemExecution, akita: bool) -> Result<SemPlainTable, SemVmError> {
        let shape = self.compute_shape(exec, false, akita);
        let entry = load_entry_system(self.root_mode, false);
        let layout = self.build_plain_layout(&shape)?;
        let mut words = vec![0u64; layout.words()];

        // 1. Entry segment.
        let entry_w = fill_entry_witness(&entry, &exec.statement, exec.post_root, None);
        let entry_co = WordAndCo::new(&layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Prove(format!("entry co: {e:?}")))?;
        entry_co.fill(&layout, &entry_w, &mut words);

        // 2. Active regions via 1-pass SIMD `CompiledWordWitness::eval_batch`!
        let mut mul_instances: Vec<IntMulInstance> = Vec::new();
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let r = &self.regions[k];
            let num_lanes = 1usize << lv;
            let seg = layout.id(&format!("r{k}")).expect("r seg");
            let mut lane_refs: Vec<&[u64]> = Vec::with_capacity(num_lanes);
            for act in &exec.region_lane_inputs[k] {
                lane_refs.push(act.as_slice());
            }
            while lane_refs.len() < num_lanes {
                lane_refs.push(r.pad_jit_inputs.as_slice());
            }
            let seg_slice = &mut words[layout.word_range(seg)];
            r.jit.eval_batch(&lane_refs, seg_slice);

            if !r.muls.is_empty() {
                let stride = r.jit.lane_stride();
                for l in 0..num_lanes {
                    let lane_w = &seg_slice[l * stride..l * stride + r.system.word_count];
                    for m in &r.muls {
                        mul_instances.push(IntMulInstance::from_u64(lane_w[m.a_word], lane_w[m.b_word]));
                    }
                }
            }
        }

        // 3. Write-once ADT arena, and the pointer of every arena port (after the hosts are filled).
        if let Some(a) = shape.arena {
            if exec.arena_words.len() > 1usize << a.log_k {
                return Err(SemVmError::Prove("arena larger than its shape".into()));
            }
            let seg = layout.id("arena").ok_or_else(|| SemVmError::Layout("missing arena seg".into()))?;
            words[layout.word_range(seg)][..exec.arena_words.len()].copy_from_slice(&exec.arena_words);
            if let Some(link) = self.build_link(LinkKind::Arena, &layout, &entry, &shape)? {
                link.fill_pointers(&layout, &mut words);
            }
        }

        // 4. Lazy Merkle sponge (`KeccakSponge1BlockCo`), one instance per hash op (zero messages
        //    pad the rest), and the pointer of every hash port (after the regions are filled).
        if let Some(lh) = shape.hash_log_instances {
            let instances = 1usize << lh;
            if exec.hash_ops.len() > instances {
                return Err(SemVmError::Prove("more hash ops than the sponge's instances".into()));
            }
            let keccak = self.sponge_co(&layout, lh)?;
            let msgs: Vec<Vec<u8>> = (0..instances)
                .map(|i| HashSpongeKind::pack_msg_bytes(exec.hash_ops.get(i).map_or([0u64; 8], |op| op.0)))
                .collect();
            keccak.fill(&layout, &msgs, &mut words);
            if let Some(link) = self.build_link(LinkKind::Hash, &layout, &entry, &shape)? {
                link.fill_pointers(&layout, &mut words);
            }
        }

        // 5. The pointer of every call port (the entry and the regions are filled).
        if let Some(link) = self.build_link(LinkKind::Exec, &layout, &entry, &shape)? {
            link.fill_pointers(&layout, &mut words);
        }

        // 6. Optional `IntMulCo`.
        if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Prove(format!("intmul: {e:?}")))?;
            mul_instances.resize(1usize << lm, IntMulInstance::from_u64(0, 0));
            mul_co.fill(&layout, &mul_instances, &mut words);
        }

        Ok(SemPlainTable { shape, layout, words })
    }

    /// Run the transparent coprocessors on a committed table, in the one order the `BinPcs` and
    /// Akita openings share.
    fn prove_transparent<P: TransparentProver>(
        &self,
        sp: &mut P,
        layout: &Layout,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<SemTransparentInner, SemVmError> {
        let entry = load_entry_system(self.root_mode, false);
        let entry_co = WordAndCo::new(layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry: {e:?}")))?;
        let entry_proof = sp.run_co("entry", &entry_co, rng, t)?;
        let regions_co = self.build_ragged_regions_co(layout, shape)?;
        let regions = sp.run_co("regions", &regions_co, rng, t)?;
        let arena_link = match self.build_link(LinkKind::Arena, layout, &entry, shape)? {
            Some(co) => Some(sp.run_co("arena_link", &co, rng, t)?),
            None => None,
        };
        let keccak = match shape.hash_log_instances {
            Some(lh) => Some(sp.run_co("keccak", &self.sponge_co(layout, lh)?, rng, t)?),
            None => None,
        };
        let hash_link = match self.build_link(LinkKind::Hash, layout, &entry, shape)? {
            Some(co) => Some(sp.run_co("hash_link", &co, rng, t)?),
            None => None,
        };
        let intmul = match shape.intmul_log_n {
            Some(lm) => {
                let mul_co = IntMulCo::new(layout, "intmul", IntMulMode::General { log_n: lm })
                    .map_err(|e| SemVmError::Layout(format!("intmul: {e:?}")))?;
                Some(sp.run_co("intmul", &mul_co, rng, t)?)
            }
            None => None,
        };
        let exec_co = self.exec_link(layout, &entry, shape)?;
        let exec_link = sp.run_co("exec_link", &exec_co, rng, t)?;
        let wiring_co = self.build_plain_wiring(layout, &entry, stmt, shape)?;
        let wiring = sp.run_co("wiring", &wiring_co, rng, t)?;
        Ok(SemTransparentInner { entry: entry_proof, regions, arena_link, keccak, hash_link, intmul, exec_link, wiring })
    }

    /// Replay [`Self::prove_transparent`]: the same coprocessors, in the same order.
    fn verify_transparent<V: TransparentVerifier>(
        &self,
        sv: &mut V,
        layout: &Layout,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        inner: &SemTransparentInner,
        t: &mut BinTranscript,
    ) -> Result<(), SemVmError> {
        let entry = load_entry_system(self.root_mode, false);
        let entry_co = WordAndCo::new(layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry: {e:?}")))?;
        let regions_co = self.build_ragged_regions_co(layout, shape)?;
        let arena_link = self.build_link(LinkKind::Arena, layout, &entry, shape)?;
        let hash_link = self.build_link(LinkKind::Hash, layout, &entry, shape)?;
        let exec_co = self.exec_link(layout, &entry, shape)?;
        let wiring_co = self.build_plain_wiring(layout, &entry, stmt, shape)?;

        let active_regions = shape.region_lane_vars.iter().filter(|x| x.is_some()).count();
        if inner.regions.num_regions() != active_regions
            || inner.arena_link.is_some() != arena_link.is_some()
            || inner.keccak.is_some() != shape.hash_log_instances.is_some()
            || inner.hash_link.is_some() != hash_link.is_some()
            || inner.intmul.is_some() != shape.intmul_log_n.is_some()
        {
            return Err(SemVmError::Rejected {
                coprocessor: "shape".into(),
                reason: "proof component presence mismatch".into(),
            });
        }

        sv.run_co("entry", &entry_co, &inner.entry, t)?;
        sv.run_co("regions", &regions_co, &inner.regions, t)?;
        if let (Some(co), Some(p)) = (&arena_link, &inner.arena_link) {
            sv.run_co("arena_link", co, p, t)?;
        }
        if let (Some(lh), Some(kp)) = (shape.hash_log_instances, &inner.keccak) {
            sv.run_co("keccak", &self.sponge_co(layout, lh)?, kp, t)?;
        }
        if let (Some(co), Some(p)) = (&hash_link, &inner.hash_link) {
            sv.run_co("hash_link", co, p, t)?;
        }
        if let (Some(lm), Some(p)) = (shape.intmul_log_n, &inner.intmul) {
            let mul_co = IntMulCo::new(layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Layout(format!("intmul: {e:?}")))?;
            sv.run_co("intmul", &mul_co, p, t)?;
        }
        sv.run_co("exec_link", &exec_co, &inner.exec_link, t)?;
        sv.run_co("wiring", &wiring_co, &inner.wiring, t)
    }

    /// Prove a transparent `BinPcs` (`SPO1` [`SlabOpening`]) proof from an assembled table.
    pub fn prove_plain_table_binpcs(
        &self,
        stmt: &SemVmStatement,
        assembled: SemPlainTable,
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<SemVmBinPcsProof, SemVmError> {
        self.validate_shape(&assembled.shape, false)?;
        let (layout, shape) = (assembled.layout, assembled.shape);
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let stmt_bytes = self.statement_bytes(stmt, &shape);
        let mut sp = SlabProver::commit(layout.clone(), assembled.words, target, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Prove(format!("commit: {e:?}")))?;
        let inner = self.prove_transparent(&mut sp, &layout, stmt, &shape, &mut rng, &mut t)?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("open: {e:?}")))?;
        Ok(SemVmBinPcsProof { trace_shape: shape, opening, inner })
    }

    /// Prove a transparent `BinPcs` (`SPO1`) proof for `exec`.
    pub fn prove_binpcs(
        &self,
        exec: &SemExecution,
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<SemVmBinPcsProof, SemVmError> {
        let assembled = self.assemble_plain_table(exec, false)?;
        self.prove_plain_table_binpcs(&exec.statement, assembled, target, seed)
    }

    /// Verify a transparent `BinPcs` (`SPO1`) proof against `(self, stmt, target)`.
    pub fn verify_binpcs(
        &self,
        stmt: &SemVmStatement,
        target: BinTarget,
        proof: &SemVmBinPcsProof,
    ) -> Result<(), SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, false)?;
        let layout = self.build_plain_layout(shape)?;
        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabVerifier::new(layout.clone(), &proof.opening.commitment, target, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;
        self.verify_transparent(&mut sv, &layout, stmt, shape, &proof.inner, &mut t)?;
        sv.finish(&proof.opening, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// Prove a compressed [`SlabAkitaProof`] (a table opening under 64 KiB) from an assembled table.
    pub fn prove_plain_table_akita(
        &self,
        stmt: &SemVmStatement,
        assembled: SemPlainTable,
        seed: [u8; 32],
    ) -> Result<SemVmAkitaProof, SemVmError> {
        self.validate_shape(&assembled.shape, false)?;
        let (layout, shape) = (assembled.layout, assembled.shape);
        let params = SlabAkitaParams::for_layout(&layout)
            .ok_or_else(|| SemVmError::Layout(format!("unsupported Akita bit_vars={}", layout.bit_vars())))?;
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL_AKITA);
        let stmt_bytes = self.statement_bytes(stmt, &shape);
        let mut sp = SlabAkitaProver::commit(params, layout.clone(), assembled.words, &stmt_bytes, &mut rng, &mut t)
            .map_err(|e| SemVmError::Prove(format!("akita commit: {e:?}")))?;
        let inner = self.prove_transparent(&mut sp, &layout, stmt, &shape, &mut rng, &mut t)?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("akita open: {e:?}")))?;
        Ok(SemVmAkitaProof { trace_shape: shape, opening, inner })
    }

    /// Prove a compressed [`SlabAkitaProof`] for `exec`.
    pub fn prove_akita(&self, exec: &SemExecution, seed: [u8; 32]) -> Result<SemVmAkitaProof, SemVmError> {
        let assembled = self.assemble_plain_table(exec, true)?;
        self.prove_plain_table_akita(&exec.statement, assembled, seed)
    }

    /// Return the [`SlabAkitaParams`] for a given [`SemTraceShape`] (used for wire serialization).
    pub fn akita_params(&self, shape: &SemTraceShape) -> Result<SlabAkitaParams, SemVmError> {
        self.validate_shape(shape, false)?;
        let layout = self.build_plain_layout(shape)?;
        SlabAkitaParams::for_layout(&layout)
            .ok_or_else(|| SemVmError::Layout(format!("unsupported Akita bit_vars={}", layout.bit_vars())))
    }

    /// Verify a compressed [`SemVmAkitaProof`] against `(self, stmt)`.
    pub fn verify_akita(&self, stmt: &SemVmStatement, proof: &SemVmAkitaProof) -> Result<(), SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, false)?;
        let layout = self.build_plain_layout(shape)?;
        let params = SlabAkitaParams::for_layout(&layout)
            .ok_or_else(|| SemVmError::Layout(format!("unsupported Akita bit_vars={}", layout.bit_vars())))?;
        let mut t = BinTranscript::new(PROTOCOL_AKITA);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabAkitaVerifier::new(params, layout.clone(), &proof.opening.root, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;
        self.verify_transparent(&mut sv, &layout, stmt, shape, &proof.inner, &mut t)?;
        sv.finish(&proof.opening, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// Prove a hiding zero-knowledge [`SemVmZkProof`] (`WordAndZkCo` + `PointerLinkZkCo`).
    pub fn prove_zk(
        &self,
        exec: &SemExecution,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<SemVmZkProof, SemVmError> {
        let shape = self.compute_shape(exec, true, false);
        self.prove_zk_with_shape(exec, &exec.statement, shape, None, profile, seed, None)
    }

    /// Prove a control-flow-oblivious hiding zero-knowledge [`SemVmZkProof`] padded to a public
    /// [`CondSClkEnvelope`]. All regions (including untaken `0`-activation branch arms) are padded
    /// with `en = 0` lanes to `1 << envelope.region_lane_vars[k]` (the call link's target parts),
    /// and remaining fuel is quantized to the public
    /// [`EnvelopeBucket::fuel_envelope`] (verified in ZK via `actual_fuel_spent <= fuel_envelope`),
    /// hiding branch decisions and loop trip counts from both proof silhouette and public statement.
    ///
    /// Verify the returned proof against `envelope.quantize_statement(self, &exec.statement)` via
    /// [`SemVmProgram::verify_zk_oblivious`].
    pub fn prove_zk_oblivious(
        &self,
        exec: &SemExecution,
        envelope: &CondSClkEnvelope,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<SemVmZkProof, SemVmError> {
        envelope.check_execution_fits(exec)?;
        let shape = envelope.to_trace_shape(self)?;
        let bucket = envelope.resolved_fuel_bucket(self);
        let actual_spent = exec.statement.fuel_limit.checked_sub(exec.statement.fuel_out).ok_or_else(|| {
            SemVmError::InvalidStatement("execution fuel_out exceeds fuel_limit".into())
        })?;
        if actual_spent > bucket.fuel_envelope {
            return Err(SemVmError::InvalidStatement(format!(
                "execution fuel spent ({actual_spent}) exceeds EnvelopeBucket fuel_envelope ({})",
                bucket.fuel_envelope
            )));
        }
        let pub_stmt = envelope.quantize_statement(self, &exec.statement);
        self.prove_zk_with_shape(exec, &pub_stmt, shape, Some(bucket.fuel_envelope), profile, seed, None)
    }

    /// `tamper` edits the table after every segment is filled and before the pointers are derived
    /// from it: the hiding counterpart of proving a doctored [`SemPlainTable`], for falsifiers.
    #[allow(clippy::too_many_arguments)]
    fn prove_zk_with_shape(
        &self,
        exec: &SemExecution,
        pub_stmt: &SemVmStatement,
        shape: SemTraceShape,
        fuel_envelope: Option<u64>,
        profile: BinZkProfile,
        seed: [u8; 32],
        tamper: Option<&dyn Fn(&Layout, &mut [u64])>,
    ) -> Result<SemVmZkProof, SemVmError> {
        let oblivious = fuel_envelope.is_some();
        self.validate_shape(&shape, true)?;
        let plan = self.build_zk_systems_and_layout(&shape, oblivious)?;
        let layout = &plan.layout;
        let mut rng = XofRng::from_seed(seed);
        let mut data_words = vec![0u64; layout.words()];

        // 1. Entry segment (`WordAndZkCo`).
        let entry_co = WordAndZkCo::new(layout, "entry", &plan.entry.sys)
            .map_err(|e| SemVmError::Prove(format!("entry zk: {e:?}")))?;
        let entry_w = fill_entry_witness(&plan.entry, &exec.statement, exec.post_root, fuel_envelope);
        entry_co.fill(layout, &entry_w, &mut data_words, &mut rng);

        // 2. Active regions evaluated in 1 pass via SIMD JIT, then filled into `WordAndZkCo`.
        let mut region_cos: Vec<WordAndZkCo<'_>> = Vec::new();
        let mut mul_instances: Vec<IntMulInstance> = Vec::new();
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let r = &self.regions[k];
            let tiled = plan.tiled_regions[k].as_ref().expect("tiled region");
            let rco = WordAndZkCo::new(layout, &format!("r{k}"), tiled)
                .map_err(|e| SemVmError::Prove(format!("r{k} zk: {e:?}")))?;
            let num_lanes = 1usize << lv;
            let stride = r.jit.lane_stride();
            let mut lane_refs: Vec<&[u64]> = Vec::with_capacity(num_lanes);
            for act in &exec.region_lane_inputs[k] {
                lane_refs.push(act.as_slice());
            }
            while lane_refs.len() < num_lanes {
                lane_refs.push(r.pad_jit_inputs.as_slice());
            }
            let mut seg_buf = vec![0u64; num_lanes * stride];
            r.jit.eval_batch(&lane_refs, &mut seg_buf);
            rco.fill(layout, &seg_buf, &mut data_words, &mut rng);

            if !r.muls.is_empty() {
                for l in 0..num_lanes {
                    let lane_w = &seg_buf[l * stride..l * stride + r.system.word_count];
                    for m in &r.muls {
                        mul_instances.push(IntMulInstance::from_u64(lane_w[m.a_word], lane_w[m.b_word]));
                    }
                }
            }
            region_cos.push(rco);
        }

        // 3. Write-once ADT arena: its words, read by the arena pointer link.
        if let Some(a) = shape.arena {
            if exec.arena_words.len() > 1usize << a.log_k {
                return Err(SemVmError::Prove("arena larger than its shape".into()));
            }
            let seg = layout.id("arena").ok_or_else(|| SemVmError::Layout("missing arena seg".into()))?;
            data_words[layout.word_range(seg)][..exec.arena_words.len()].copy_from_slice(&exec.arena_words);
        }

        // 4. ZK Keccak sponge (`WordAndZkCo`), one instance per hash op (zero messages pad the
        //    rest), read by the hash pointer link.
        let keccak_co = if let (Some(lh), Some(kz)) = (shape.hash_log_instances, &plan.keccak_zk) {
            let instances = 1usize << lh;
            if exec.hash_ops.len() > instances {
                return Err(SemVmError::Prove("more hash ops than the sponge's instances".into()));
            }
            let msgs: Vec<[u64; 8]> = (0..instances).map(|i| exec.hash_ops.get(i).map_or([0u64; 8], |op| op.0)).collect();
            let kw = fill_keccak_zk_witness(self.hash_kind, &msgs);
            let k_co = WordAndZkCo::new(layout, "keccak", kz)
                .map_err(|e| SemVmError::Prove(format!("keccak zk: {e:?}")))?;
            k_co.fill(layout, &kw, &mut data_words, &mut rng);
            Some(k_co)
        } else {
            None
        };

        // 5. Optional `IntMulZkCo`.
        let mul_co = if let Some(lm) = shape.intmul_log_n {
            let co = IntMulZkCo::new(layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Prove(format!("intmul zk: {e:?}")))?;
            mul_instances.resize(1usize << lm, IntMulInstance::from_u64(0, 0));
            co.fill(layout, &mul_instances, &mut data_words, &mut rng);
            Some(co)
        } else {
            None
        };

        if let Some(f) = tamper {
            f(layout, &mut data_words);
        }

        // 6. Pointer links: every pointer (once its host and target are filled) and the blinding
        //    segments.
        let arena_link = self.build_zk_link(LinkKind::Arena, layout, &plan.entry, &shape)?;
        let hash_link = self.build_zk_link(LinkKind::Hash, layout, &plan.entry, &shape)?;
        let exec_link = self.exec_zk_link(layout, &plan.entry, &shape)?;
        for link in arena_link.iter().chain(&hash_link).chain([&exec_link]) {
            link.fill_pointers(layout, &mut data_words);
            link.fill_blind(layout, &mut data_words, &mut rng);
        }

        let wiring = self.build_zk_wiring(&plan, pub_stmt, &shape, fuel_envelope)?;
        let wz = WiringZk(&wiring);

        let mut shapes: Vec<Vec<Vec<usize>>> = vec![entry_co.mask_degrees(layout)];
        for rco in &region_cos {
            shapes.push(rco.mask_degrees(layout));
        }
        if let Some(kc) = &keccak_co {
            shapes.push(kc.mask_degrees(layout));
        }
        if let Some(mc) = &mul_co {
            shapes.push(mc.mask_degrees(layout));
        }
        for link in arena_link.iter().chain(&hash_link).chain([&exec_link]) {
            shapes.push(ZkCoProver::mask_degrees(link, layout));
        }
        shapes.push(ZkCoProver::mask_degrees(&wz, layout));

        let mut t = BinTranscript::new(if oblivious { PROTOCOL_ZK_OBLIVIOUS } else { PROTOCOL_ZK });
        let mut stmt_bytes = self.statement_bytes(pub_stmt, &shape);
        if let Some(fe) = fuel_envelope {
            stmt_bytes.extend_from_slice(&fe.to_le_bytes());
        }
        let mut sp = ZkSlabProver::commit_with_profile(
            layout.clone(),
            &data_words,
            &shapes,
            &stmt_bytes,
            profile,
            &mut rng,
            &mut t,
        )
        .map_err(|e| SemVmError::Prove(format!("zk commit: {e:?}")))?;

        let entry_p = sp.run(&entry_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("entry zk: {e:?}")))?;
        let mut region_ps = Vec::with_capacity(region_cos.len());
        for (idx, rco) in region_cos.iter().enumerate() {
            region_ps.push(sp.run(rco, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("r[{idx}] zk: {e:?}")))?);
        }
        let keccak_p = keccak_co
            .as_ref()
            .map(|kc| sp.run(kc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("keccak zk: {e:?}"))))
            .transpose()?;
        let intmul_p = mul_co
            .as_ref()
            .map(|mc| sp.run(mc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("intmul zk: {e:?}"))))
            .transpose()?;
        let arena_link_p = arena_link
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_link zk: {e:?}"))))
            .transpose()?;
        let hash_link_p = hash_link
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_link zk: {e:?}"))))
            .transpose()?;
        let exec_link_p = sp.run(&exec_link, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("exec_link zk: {e:?}")))?;
        let wiring_p = sp.run(&wz, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("wiring zk: {e:?}")))?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("zk open: {e:?}")))?;

        Ok(SemVmZkProof {
            trace_shape: shape,
            opening,
            entry: entry_p,
            regions: region_ps,
            keccak: keccak_p,
            intmul: intmul_p,
            arena_link: arena_link_p,
            hash_link: hash_link_p,
            exec_link: exec_link_p,
            wiring: wiring_p,
        })
    }

    /// Verify a hiding zero-knowledge [`SemVmZkProof`] strictly enforcing `profile`.
    pub fn verify_zk(
        &self,
        stmt: &SemVmStatement,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
    ) -> Result<(), SemVmError> {
        self.verify_zk_inner(stmt, None, None, profile, proof)
    }

    /// Verify a control-flow-oblivious hiding zero-knowledge [`SemVmZkProof`] strictly enforcing
    /// `envelope` (public `CondSClk` shape), quantized public fuel bucket
    /// (`stmt.fuel_out == stmt.fuel_limit.saturating_sub(bucket.fuel_envelope)`), and `profile`.
    pub fn verify_zk_oblivious(
        &self,
        stmt: &SemVmStatement,
        envelope: &CondSClkEnvelope,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
    ) -> Result<(), SemVmError> {
        let expected_shape = envelope.to_trace_shape(self)?;
        let bucket = envelope.resolved_fuel_bucket(self);
        let expected_fuel_out = stmt.fuel_limit.saturating_sub(bucket.fuel_envelope);
        if stmt.fuel_out != expected_fuel_out {
            return Err(SemVmError::InvalidStatement(format!(
                "oblivious statement fuel_out ({}) must equal quantized bucket ceiling ({expected_fuel_out})",
                stmt.fuel_out
            )));
        }
        self.verify_zk_inner(stmt, Some(&expected_shape), Some(bucket.fuel_envelope), profile, proof)
    }

    fn verify_zk_inner(
        &self,
        stmt: &SemVmStatement,
        expected_shape: Option<&SemTraceShape>,
        fuel_envelope: Option<u64>,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
    ) -> Result<(), SemVmError> {
        let oblivious = fuel_envelope.is_some();
        let shape = &proof.trace_shape;
        if let Some(exp) = expected_shape {
            if shape != exp {
                return Err(SemVmError::Rejected {
                    coprocessor: "envelope".into(),
                    reason: "proof trace_shape does not match public CondSClkEnvelope".into(),
                });
            }
        }
        self.validate_shape(shape, true)?;
        let plan = self.build_zk_systems_and_layout(shape, oblivious)?;
        let layout = &plan.layout;

        let entry_co = WordAndZkCo::new(layout, "entry", &plan.entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry zk: {e:?}")))?;
        let mut region_cos: Vec<WordAndZkCo<'_>> = Vec::new();
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if opt_lv.is_some() {
                let tiled = plan.tiled_regions[k].as_ref().expect("tiled region");
                region_cos.push(
                    WordAndZkCo::new(layout, &format!("r{k}"), tiled)
                        .map_err(|e| SemVmError::Layout(format!("r{k} zk: {e:?}")))?,
                );
            }
        }
        let keccak_co = plan
            .keccak_zk
            .as_ref()
            .map(|kz| WordAndZkCo::new(layout, "keccak", kz))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("keccak zk: {e:?}")))?;
        let mul_co = shape
            .intmul_log_n
            .map(|lm| IntMulZkCo::new(layout, "intmul", IntMulMode::General { log_n: lm }))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("intmul zk: {e:?}")))?;

        let arena_link = self.build_zk_link(LinkKind::Arena, layout, &plan.entry, shape)?;
        let hash_link = self.build_zk_link(LinkKind::Hash, layout, &plan.entry, shape)?;
        let exec_link = self.exec_zk_link(layout, &plan.entry, shape)?;
        let wiring = self.build_zk_wiring(&plan, stmt, shape, fuel_envelope)?;
        let wz = WiringZk(&wiring);

        if proof.regions.len() != region_cos.len()
            || proof.keccak.is_some() != keccak_co.is_some()
            || proof.intmul.is_some() != mul_co.is_some()
            || proof.arena_link.is_some() != arena_link.is_some()
            || proof.hash_link.is_some() != hash_link.is_some()
        {
            return Err(SemVmError::Rejected {
                coprocessor: "shape".into(),
                reason: "ZK proof component presence mismatch".into(),
            });
        }

        let mut shapes: Vec<Vec<Vec<usize>>> = vec![entry_co.mask_degrees(layout)];
        for rco in &region_cos {
            shapes.push(rco.mask_degrees(layout));
        }
        if let Some(kc) = &keccak_co {
            shapes.push(kc.mask_degrees(layout));
        }
        if let Some(mc) = &mul_co {
            shapes.push(mc.mask_degrees(layout));
        }
        for link in arena_link.iter().chain(&hash_link).chain([&exec_link]) {
            shapes.push(ZkCoProver::mask_degrees(link, layout));
        }
        shapes.push(ZkCoProver::mask_degrees(&wz, layout));

        let mut t = BinTranscript::new(if oblivious { PROTOCOL_ZK_OBLIVIOUS } else { PROTOCOL_ZK });
        let mut stmt_bytes = self.statement_bytes(stmt, shape);
        if let Some(fe) = fuel_envelope {
            stmt_bytes.extend_from_slice(&fe.to_le_bytes());
        }
        let mut sv = ZkSlabVerifier::new_with_profile(
            layout.clone(),
            &shapes,
            &proof.opening,
            &stmt_bytes,
            profile,
            &mut t,
        )
        .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        sv.run(&entry_co, &proof.entry, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "entry".into(),
            reason: format!("{e:?}"),
        })?;
        for (idx, (rco, rp)) in region_cos.iter().zip(&proof.regions).enumerate() {
            sv.run(rco, rp, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: format!("r[{idx}]"),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(kc), Some(kp)) = (&keccak_co, &proof.keccak) {
            sv.run(kc, kp, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "keccak".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let Some(mc) = &mul_co {
            sv.run(mc, proof.intmul.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "intmul".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(c), Some(p)) = (&arena_link, &proof.arena_link) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_link".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(c), Some(p)) = (&hash_link, &proof.hash_link) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_link".into(),
                reason: format!("{e:?}"),
            })?;
        }
        sv.run(&exec_link, &proof.exec_link, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "exec_link".into(),
            reason: format!("{e:?}"),
        })?;
        sv.run(&wz, &proof.wiring, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "wiring".into(),
            reason: format!("{e:?}"),
        })?;
        sv.finish(&proof.opening, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// Unified proving entry point across all three opening backends (`BinPcs`, `Akita`, `Zk`).
    pub fn prove(
        &self,
        exec: &SemExecution,
        mode: SemOpeningMode,
        seed: [u8; 32],
    ) -> Result<SemVmProof, SemVmError> {
        match mode {
            SemOpeningMode::BinPcs(target) => Ok(SemVmProof::BinPcs(self.prove_binpcs(exec, target, seed)?)),
            SemOpeningMode::Akita => Ok(SemVmProof::Akita(self.prove_akita(exec, seed)?)),
            SemOpeningMode::Zk(profile) => Ok(SemVmProof::Zk(self.prove_zk(exec, profile, seed)?)),
        }
    }

    /// Unified verification entry point across all three opening backends.
    pub fn verify(
        &self,
        stmt: &SemVmStatement,
        mode: SemOpeningMode,
        proof: &SemVmProof,
    ) -> Result<(), SemVmError> {
        match (mode, proof) {
            (SemOpeningMode::BinPcs(target), SemVmProof::BinPcs(p)) => self.verify_binpcs(stmt, target, p),
            (SemOpeningMode::Akita, SemVmProof::Akita(p)) => self.verify_akita(stmt, p),
            (SemOpeningMode::Zk(profile), SemVmProof::Zk(p)) => self.verify_zk(stmt, profile, p),
            _ => Err(SemVmError::InvalidStatement("proof backend does not match opening mode".into())),
        }
    }
}

struct ZkPlan {
    entry: EntrySystem,
    tiled_regions: Vec<Option<WordSystem>>,
    keccak_zk: Option<WordSystem>,
    layout: Layout,
}

fn pin_entry_statement(
    w: &mut Wiring,
    mut pos: impl FnMut(usize) -> usize,
    entry: &EntrySystem,
    stmt: &SemVmStatement,
    fuel_envelope: Option<u64>,
) {
    w.fix_word(pos(entry.w_en), 1, 64);
    w.fix_word(pos(entry.w_region), stmt.entry_region, 64);
    w.fix_word(pos(entry.w_call_id), 1, 64);
    w.fix_word(pos(entry.w_arg0), stmt.arg0, 64);
    w.fix_word(pos(entry.w_arg1), stmt.arg1, 64);
    w.fix_word(pos(entry.w_fuel_in), stmt.fuel_limit, 64);
    w.fix_word(pos(entry.w_ret0), stmt.ret0, 64);
    if let Some(env_fuel) = fuel_envelope {
        let w_env = entry.w_fuel_envelope.expect("oblivious entry has w_fuel_envelope");
        w.fix_word(pos(w_env), env_fuel, 64);
    } else {
        w.fix_word(pos(entry.w_fuel_out), stmt.fuel_out, 64);
    }
    w.fix_word(pos(entry.w_status), stmt.outcome as u64, 64);
    for j in 0..4 {
        w.fix_word(pos(entry.w_pre_root[j]), stmt.pre_root[j], 64);
        w.fix_word(pos(entry.w_settled_root[j]), stmt.settled_root[j], 64);
    }
}

fn wire_intmul_slot(
    w: &mut Wiring,
    mut word_pos: impl FnMut(usize) -> usize,
    mut mul_pos: impl FnMut(usize, usize) -> usize,
    m: &WordMulBinding,
) {
    w.equal_run(word_pos(m.a_word), mul_pos(INTMUL_OFF_A, 0), 64);
    w.fix_word(mul_pos(INTMUL_OFF_A, 64), 0, 64);
    w.fix_word(mul_pos(INTMUL_OFF_A, 128), 0, 2);

    w.equal_run(word_pos(m.b_word), mul_pos(INTMUL_OFF_B, 0), 64);
    w.fix_word(mul_pos(INTMUL_OFF_B, 64), 0, 64);
    w.fix_word(mul_pos(INTMUL_OFF_B, 128), 0, 2);

    w.equal_run(word_pos(m.lo_word), mul_pos(INTMUL_OFF_C, 0), 64);
    w.equal_run(word_pos(m.hi_word), mul_pos(INTMUL_OFF_C, 64), 64);
    w.fix_word(mul_pos(INTMUL_OFF_C, 128), 0, 64);
    w.fix_word(mul_pos(INTMUL_OFF_C, 192), 0, 64);
    w.fix_word(mul_pos(INTMUL_OFF_C, 256), 0, 4);
}

/// Assembled transparent spine table (exposed for adversarial soundness falsifiers).
#[derive(Clone, Debug)]
pub struct SemPlainTable {
    pub shape: SemTraceShape,
    pub layout: Layout,
    pub words: Vec<u64>,
}

/// Which ports a pointer link serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinkKind {
    Arena,
    Hash,
    /// Calls and returns: every call port reads the activation it calls.
    Exec,
}

impl LinkKind {
    /// The hiding link's blinding segment.
    fn blind_seg(self) -> &'static str {
        match self {
            Self::Arena => "arena_blind",
            Self::Hash => "hash_blind",
            Self::Exec => "exec_blind",
        }
    }
}

/// One host of a pointer link, by segment name (see [`SemVmProgram::link_hosts`]).
struct LinkHostSpec {
    seg: String,
    ptr_seg: String,
    lane_vars: usize,
    stride_vars: usize,
    ports: Vec<LinkPort>,
}

impl LinkHostSpec {
    /// Variables of the pointer segment: one word per lane and port ([`LinkHost::ptr_seg_vars`]).
    fn ptr_seg_vars(&self) -> usize {
        self.lane_vars + 6 + self.ports.len().max(1).next_power_of_two().trailing_zeros() as usize
    }
}

/// A transparent opening's prover (`BinPcs` or Akita) as [`SemVmProgram::prove_transparent`] uses it.
trait TransparentProver {
    fn run_co<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug;
}

/// A transparent opening's verifier, as [`SemVmProgram::verify_transparent`] uses it.
trait TransparentVerifier {
    fn run_co<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug;
}

impl TransparentProver for SlabProver {
    fn run_co<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, rng, t).map_err(|e| SemVmError::Prove(format!("{name}: {e:?}")))
    }
}

impl TransparentProver for SlabAkitaProver {
    fn run_co<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, rng, t).map_err(|e| SemVmError::Prove(format!("{name}: {e:?}")))
    }
}

impl TransparentVerifier for SlabVerifier {
    fn run_co<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, proof, t).map_err(|e| SemVmError::Rejected { coprocessor: name.into(), reason: format!("{e:?}") })
    }
}

impl TransparentVerifier for SlabAkitaVerifier {
    fn run_co<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, proof, t).map_err(|e| SemVmError::Rejected { coprocessor: name.into(), reason: format!("{e:?}") })
    }
}

impl SemPlainTable {
    /// Access the segment ID of an active region `region_id`, if active in this trace.
    pub fn region_seg(&self, region_id: usize) -> Option<SegId> {
        self.layout.id(&format!("r{region_id}"))
    }

    /// Flip bit `bit` of word `word_idx` inside lane `lane` of active region `region_id`.
    pub fn flip_region_word_bit(&mut self, region: &SemRegion, lane: usize, word_idx: usize, bit: usize) {
        let seg = self.layout.id(&format!("r{}", region.region_id)).expect("active region segment");
        let wv = region.system.transparent_word_vars();
        let pos = self.layout.position(seg, (lane << (6 + wv)) | (word_idx << 6) | bit);
        self.words[pos / 64] ^= 1u64 << (pos % 64);
    }

    /// Flip bit `bit` of word `word_idx` inside the `"arena"` write-once arena segment.
    pub fn flip_arena_word_bit(&mut self, addr: usize, bit: usize) {
        let seg = self.layout.id("arena").expect("arena segment");
        let pos = self.layout.position(seg, (addr << 6) | bit);
        self.words[pos / 64] ^= 1u64 << (pos % 64);
    }
}

// ------------------------------------------------------------------------------------------------
// Three Opening Modes & Wire Codecs
// ------------------------------------------------------------------------------------------------

/// Opening backend selector for [`SemVmProgram::prove`] / [`SemVmProgram::verify`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemOpeningMode {
    /// Transparent `BinPcs` (`SPO1` [`SlabOpening`]).
    BinPcs(BinTarget),
    /// Compressed `Ring71` LaBRADOR [`SlabAkitaProof`] (`SPA1`).
    Akita,
    /// Hiding zero-knowledge [`ZkSlabProver`] (`WordAndZkCo` + `PointerLinkZkCo`).
    Zk(BinZkProfile),
}

/// Shared transparent coprocessor proof payload used by both `BinPcs` and `Akita` modes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemTransparentInner {
    pub entry: WordAndProof,
    pub regions: RaggedSimdWordAndProof,
    /// The arena lookups of every arena port ([`PointerLinkCo`]).
    pub arena_link: Option<PointerLinkProof>,
    pub keccak: Option<SpongeProof>,
    /// The sponge lookups of every hash port ([`PointerLinkCo`]).
    pub hash_link: Option<PointerLinkProof>,
    pub intmul: Option<IntMulProof>,
    /// The call/return lookups of every call port ([`PointerLinkCo`]).
    pub exec_link: PointerLinkProof,
    pub wiring: WiringProof,
}

fn write_blob(out: &mut Vec<u8>, b: &[u8]) {
    let len = u32::try_from(b.len()).expect("proof blob fits u32");
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(b);
}

fn read_blob(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let (len_b, rem) = bytes.split_at_checked(4)?;
    let len = u32::from_le_bytes(len_b.try_into().ok()?) as usize;
    rem.split_at_checked(len)
}

fn write_opt_blob(out: &mut Vec<u8>, opt: Option<Vec<u8>>) {
    match opt {
        None => out.push(0),
        Some(b) => {
            out.push(1);
            write_blob(out, &b);
        }
    }
}

fn read_opt_blob<'a>(bytes: &'a [u8]) -> Option<(Option<&'a [u8]>, &'a [u8])> {
    let (&tag, rem) = bytes.split_first()?;
    match tag {
        0 => Some((None, rem)),
        1 => {
            let (b, rest) = read_blob(rem)?;
            Some((Some(b), rest))
        }
        _ => None,
    }
}

fn decode_opt<T>(opt: Option<&[u8]>, f: fn(&[u8]) -> Option<T>) -> Option<Option<T>> {
    match opt {
        None => Some(None),
        Some(b) => Some(Some(f(b)?)),
    }
}

impl SemTransparentInner {
    fn write_to(&self, out: &mut Vec<u8>) {
        write_blob(out, &self.entry.to_bytes());
        write_blob(out, &self.regions.to_bytes());
        write_opt_blob(out, self.arena_link.as_ref().map(PointerLinkProof::to_bytes));
        write_opt_blob(out, self.keccak.as_ref().map(SpongeProof::to_bytes));
        write_opt_blob(out, self.hash_link.as_ref().map(PointerLinkProof::to_bytes));
        write_opt_blob(out, self.intmul.as_ref().map(IntMulProof::to_bytes));
        write_blob(out, &self.exec_link.to_bytes());
        write_blob(out, &self.wiring.to_bytes());
    }

    fn read_from<'a>(bytes: &'a [u8]) -> Option<(Self, &'a [u8])> {
        let (eb, mut rest) = read_blob(bytes)?;
        let entry = WordAndProof::from_bytes(eb)?;
        let (rb, rem) = read_blob(rest)?;
        rest = rem;
        let regions = RaggedSimdWordAndProof::from_bytes(rb)?;
        let (ab, rem) = read_opt_blob(rest)?;
        rest = rem;
        let arena_link = decode_opt(ab, PointerLinkProof::from_bytes)?;
        let (kb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let keccak = decode_opt(kb, SpongeProof::from_bytes)?;
        let (hpb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let hash_link = decode_opt(hpb, PointerLinkProof::from_bytes)?;
        let (mb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let intmul = decode_opt(mb, IntMulProof::from_bytes)?;
        let (ecb, rem) = read_blob(rest)?;
        rest = rem;
        let exec_link = PointerLinkProof::from_bytes(ecb)?;
        let (wb, rem) = read_blob(rest)?;
        let wiring = WiringProof::from_bytes(wb)?;
        Some((
            Self {
                entry,
                regions,
                arena_link,
                keccak,
                hash_link,
                intmul,
                exec_link,
                wiring,
            },
            rem,
        ))
    }
}

/// Transparent `BinPcs` (`SPO1` [`SlabOpening`]) proof of a [`SemVmProgram`] execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmBinPcsProof {
    pub trace_shape: SemTraceShape,
    pub opening: SlabOpening,
    pub inner: SemTransparentInner,
}

impl SemVmBinPcsProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&SEM_BINPCS_PROOF_MAGIC);
        write_blob(&mut out, &self.trace_shape.to_bytes());
        write_blob(&mut out, &self.opening.to_bytes());
        self.inner.write_to(&mut out);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(SEM_BINPCS_PROOF_MAGIC.as_slice())?;
        let (sb, rest) = read_blob(rest)?;
        let (trace_shape, s_rem) = SemTraceShape::read_from(sb)?;
        if !s_rem.is_empty() {
            return None;
        }
        let (ob, rest) = read_blob(rest)?;
        let opening = SlabOpening::from_bytes(ob)?;
        let (inner, rem) = SemTransparentInner::read_from(rest)?;
        if !rem.is_empty() {
            return None;
        }
        Some(Self { trace_shape, opening, inner })
    }
}

/// Compressed `Ring71` [`SlabAkitaProof`] proof of a [`SemVmProgram`] execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmAkitaProof {
    pub trace_shape: SemTraceShape,
    pub opening: SlabAkitaProof,
    pub inner: SemTransparentInner,
}

impl SemVmAkitaProof {
    pub fn to_bytes(&self, params: &SlabAkitaParams) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&SEM_AKITA_PROOF_MAGIC);
        write_blob(&mut out, &self.trace_shape.to_bytes());
        write_blob(&mut out, &self.opening.to_bytes(params));
        self.inner.write_to(&mut out);
        out
    }

    pub fn from_bytes(program: &SemVmProgram, bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(SEM_AKITA_PROOF_MAGIC.as_slice())?;
        let (sb, rest) = read_blob(rest)?;
        let (trace_shape, s_rem) = SemTraceShape::read_from(sb)?;
        if !s_rem.is_empty() {
            return None;
        }
        let params = program.akita_params(&trace_shape).ok()?;
        let (ob, rest) = read_blob(rest)?;
        let opening = SlabAkitaProof::from_bytes(&params, ob)?;
        let (inner, rem) = SemTransparentInner::read_from(rest)?;
        if !rem.is_empty() {
            return None;
        }
        Some(Self { trace_shape, opening, inner })
    }
}

/// Zero-knowledge hiding proof of a [`SemVmProgram`] execution (`ZkSlabProver`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmZkProof {
    pub trace_shape: SemTraceShape,
    pub opening: ZkOpening,
    pub entry: WordAndZkProof,
    pub regions: Vec<WordAndZkProof>,
    pub keccak: Option<WordAndZkProof>,
    pub intmul: Option<IntMulZkProof>,
    pub arena_link: Option<PointerLinkZkProof>,
    pub hash_link: Option<PointerLinkZkProof>,
    /// The call/return lookups of every call port ([`PointerLinkZkCo`]).
    pub exec_link: PointerLinkZkProof,
    pub wiring: WiringZkProof,
}

impl SemVmZkProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len()
            + self.entry.byte_len()
            + self.regions.iter().map(WordAndZkProof::byte_len).sum::<usize>()
            + self.keccak.as_ref().map_or(0, WordAndZkProof::byte_len)
            + self.intmul.as_ref().map_or(0, IntMulZkProof::byte_len)
            + self.arena_link.as_ref().map_or(0, PointerLinkZkProof::byte_len)
            + self.hash_link.as_ref().map_or(0, PointerLinkZkProof::byte_len)
            + self.exec_link.byte_len()
            + self.wiring.byte_len()
    }
}

/// Unified proof enum covering all three opening backends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemVmProof {
    BinPcs(SemVmBinPcsProof),
    Akita(SemVmAkitaProof),
    Zk(SemVmZkProof),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zk_keccak_word_system_matches_reference_sponge_bit_for_bit() {
        for kind in [HashSpongeKind::Keccak256, HashSpongeKind::TurboShake12] {
            let msgs = [
                [0u64; 8],
                [1, 2, 3, 4, 5, 6, 7, 8],
                [
                    0xDEAD_BEEF_CAFE_BABE,
                    0x0123_4567_89AB_CDEF,
                    0xFEDC_BA98_7654_3210,
                    0x1111_2222_3333_4444,
                    0x5555_6666_7777_8888,
                    0x9999_AAAA_BBBB_CCCC,
                    0xDDDD_EEEE_FFFF_0000,
                    0xA5A5_5A5A_1234_5678,
                ],
                [u64::MAX; 8],
            ];
            let kz = load_keccak_zk_system(kind, msgs.len());
            let wit = fill_keccak_zk_witness(kind, &msgs);
            assert!(kz.eval_check(&wit), "{kind:?} WordSystem witness must satisfy all rows");
            let (_, stride_vars) = keccak_zk_instance(kind);
            let (in_words, out_words) = keccak_zk_record_words(kind);

            let co = KeccakSponge1BlockCo::new(kind.variant(), SegId(0), 4, 64, kind.domain_byte()).unwrap();
            for (i, &m) in msgs.iter().enumerate() {
                let want_hash = kind.hash64(m);
                let ref_state = co.output_state(&HashSpongeKind::pack_msg_bytes(m));
                assert_eq!(want_hash, [ref_state[0], ref_state[1], ref_state[2], ref_state[3]]);
                for j in 0..4 {
                    assert_eq!(wit[(i << stride_vars) + out_words[j]], want_hash[j]);
                }
                for k in 0..8 {
                    assert_eq!(wit[(i << stride_vars) + in_words[k]], m[k]);
                }
            }
        }
    }

    /// The call/return link against lies that keep every lane valid for its region: each lie is
    /// made in the lanes' inputs, so assembling the table re-runs every lane through its region's
    /// code and only the link can notice. A forged or swapped return, or a dropped activation, is
    /// rejected, and so is a second caller naming an activation that holds another call; a phantom
    /// activation (a valid lane no caller reads) is accepted (`notes/pointer-link.md`, section 5).
    #[test]
    fn exec_link_rejects_forged_swapped_dropped_and_claimed_calls() {
        let prog = SemVmProgram::embedded_recursive_tree().unwrap();
        let alloc = |arena: &mut Vec<u64>, a: u64, b: u64| {
            let p = (arena.len() / 2) as u64;
            arena.extend([a, b]);
            p
        };
        // A root node whose two children are one shared subtree.
        let mut arena = Vec::new();
        let leaf_a = alloc(&mut arena, 0, 7);
        let leaf_b = alloc(&mut arena, 0, 9);
        let inner = alloc(&mut arena, leaf_a, leaf_b);
        let sub = alloc(&mut arena, 1, inner);
        let pair = alloc(&mut arena, sub, sub);
        let root = alloc(&mut arena, 1, pair);
        let exec = prog.execute(0, root, 0, 1 << 20, [1, 2, 3, 4], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);

        let run = |e: &SemExecution| -> Result<(), String> {
            let tbl = prog.assemble_plain_table(e, false).map_err(|x| format!("{x:?}"))?;
            let proof = prog.prove_plain_table_binpcs(&e.statement, tbl, BinTarget::Classical128, [3; 32]).map_err(|x| format!("{x:?}"))?;
            prog.verify_binpcs(&e.statement, BinTarget::Classical128, &proof).map_err(|x| format!("{x:?}"))
        };
        // The exec link alone on the assembled table (the same table `run` proves).
        let link_only = |e: &SemExecution| -> Result<(), String> {
            let tbl = prog.assemble_plain_table(e, false).map_err(|x| format!("{x:?}"))?;
            let entry = load_entry_system(prog.root_mode, false);
            let co = prog.exec_link(&tbl.layout, &entry, &tbl.shape).map_err(|x| format!("{x:?}"))?;
            let mut t = BinTranscript::new(b"exec-link-only");
            let mut sp = dsig_slab::SlabProver::commit(tbl.layout.clone(), tbl.words, BinTarget::Classical128, b"", &mut t).unwrap();
            let proof = sp.run(&co, &mut XofRng::from_seed([4; 32]), &mut t).unwrap();
            let opening = sp.open(&mut t).unwrap();
            let mut t = BinTranscript::new(b"exec-link-only");
            let mut sv = dsig_slab::SlabVerifier::new(tbl.layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).unwrap();
            sv.run(&co, &proof, &mut t).map_err(|x| format!("{x:?}"))?;
            sv.finish(&opening, &mut t).map_err(|x| format!("{x:?}"))
        };
        let rejected = |e: &SemExecution| {
            assert!(run(e).is_err());
            let err = link_only(e).unwrap_err();
            assert!(err.contains("RowFinal") || err.contains("IndexFinal") || err.contains("Shares"), "{err}");
        };
        run(&exec).unwrap();
        link_only(&exec).unwrap();

        // Every enabled call port: (region, lane, subcall), from the honest table.
        let tbl = prog.assemble_plain_table(&exec, false).unwrap();
        let lane_words = |k: usize, lane: usize| -> &[u64] {
            let wv = prog.regions[k].system.transparent_word_vars();
            let start = tbl.layout.word_range(tbl.layout.id(&format!("r{k}")).unwrap()).start + (lane << wv);
            &tbl.words[start..start + (1 << wv)]
        };
        let input_of = |k: usize, word: usize| prog.regions[k].jit_inputs.iter().position(|&w| w == word).expect("an oracle input");
        let mut calls = Vec::new();
        for (k, r) in prog.regions.iter().enumerate() {
            for lane in 0..exec.activation_counts[k] {
                for (c, sc) in r.subcalls.iter().enumerate() {
                    if lane_words(k, lane)[sc.en_word] == 1 {
                        calls.push((k, lane, c));
                    }
                }
            }
        }
        assert!(!calls.is_empty());

        // A forged return: the caller lane takes another `ret0` from its subcall.
        let (k, lane, c) = calls[0];
        let mut lie = exec.clone();
        lie.region_lane_inputs[k][lane][input_of(k, prog.regions[k].subcalls[c].ret0_word)] ^= 1 << 5;
        rejected(&lie);

        // A swapped return: a lane with two enabled calls of different results exchanges them.
        let (k, lane, c0, c1) = calls
            .iter()
            .find_map(|&(k, lane, c0)| {
                calls.iter().find(|&&(k2, l2, c1)| {
                    let r = &prog.regions[k];
                    let w = lane_words(k, lane);
                    k2 == k && l2 == lane && c1 > c0 && w[r.subcalls[c0].ret0_word] != w[r.subcalls[c1].ret0_word]
                })
                .map(|&(_, _, c1)| (k, lane, c0, c1))
            })
            .expect("a lane with two calls of different results");
        // (Only the values: swapping `fuel_out` too would break the caller's own fuel rows.)
        let mut lie = exec.clone();
        let r = &prog.regions[k];
        lie.region_lane_inputs[k][lane].swap(input_of(k, r.subcalls[c0].ret0_word), input_of(k, r.subcalls[c1].ret0_word));
        rejected(&lie);

        // A dropped activation: a called lane turned off (`en = 0`).
        let (k, lane, c) = calls[0];
        let callee = lane_words(k, lane)[prog.regions[k].subcalls[c].callee_word] as usize;
        let call_id = lane_words(k, lane)[prog.regions[k].subcalls[c].call_id_word];
        let callee_lane = (0..exec.activation_counts[callee])
            .find(|&l| lane_words(callee, l)[prog.regions[callee].call_id_word] == call_id)
            .unwrap();
        let mut lie = exec.clone();
        lie.region_lane_inputs[callee][callee_lane][0] = 0;
        rejected(&lie);

        // Two callers claiming one activation: a lane's second call names the first callee's
        // `call_id`. Its record (its own arguments and fuel) is held by no lane, so it is rejected.
        // Two ports with equal records may read one lane; that is the same call twice and the
        // dsig-slab link tests cover it.
        let (k, lane, c0, c1) = calls
            .iter()
            .find_map(|&(k, lane, c0)| {
                calls
                    .iter()
                    .find(|&&(k2, l2, c1)| {
                        let r = &prog.regions[k];
                        let w = lane_words(k, lane);
                        k2 == k && l2 == lane && c1 > c0 && w[r.subcalls[c0].callee_word] == w[r.subcalls[c1].callee_word]
                    })
                    .map(|&(_, _, c1)| (k, lane, c0, c1))
            })
            .expect("a lane with two calls into one region");
        let mut twice = exec.clone();
        let r = &prog.regions[k];
        let id0 = lane_words(k, lane)[r.subcalls[c0].call_id_word];
        twice.region_lane_inputs[k][lane][input_of(k, r.subcalls[c1].call_id_word)] = id0;
        rejected(&twice);

        // A phantom activation in a padding lane: an extra valid lane that no caller reads. Accepted.
        let (pk, n) = exec
            .activation_counts
            .iter()
            .enumerate()
            .find(|&(_, &n)| n > 0 && !n.is_power_of_two())
            .map(|(k, &n)| (k, n))
            .expect("a region with a padding lane");
        let mut phantom = exec.clone();
        let mut extra = exec.region_lane_inputs[pk][n - 1].clone();
        extra[input_of(pk, prog.regions[pk].call_id_word)] ^= 1 << 40;
        phantom.region_lane_inputs[pk].push(extra);
        run(&phantom).unwrap();
        link_only(&phantom).unwrap();
    }

    /// A hiding-mode call may only read a lane its region's circuit constrains
    /// (Lean `PanZk.Zkvm.ExecLookup.tooth_unconstrained_lane_forges`). A region of `2^lv` lanes of
    /// `2^wv` words with `lv + wv < 6` leaves unconstrained words in its segment's data half (a
    /// hiding segment has at least 64 data words). The forger writes a lane-shaped record with a
    /// return value of its choice there, has the root lane take that value from its call, and
    /// claims the statement that follows. Every region circuit holds; only the call link's target
    /// decides. It must not reach past the `2^lv` constrained lanes.
    #[test]
    fn a_hiding_call_cannot_read_an_unconstrained_lane() {
        let prog = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let exec = prog.execute(0, 100, 1, 50, [1, 2, 3, 4], vec![]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.activation_counts, vec![1, 1, 0, 2]);
        let profile = BinZkProfile::Everyday80;
        let honest = prog.prove_zk(&exec, profile, [5; 32]).unwrap();
        prog.verify_zk(&exec.statement, profile, &honest).unwrap();

        // The root lane (`dispatch`, region 0) and its call into `branch_even` (region 1): one
        // activation of 32-word lanes, so the hiding data half has a second, unconstrained lane.
        let (caller, callee) = (&prog.regions[0], &prog.regions[1]);
        let wv = callee.system.transparent_word_vars();
        assert!(wv < 6, "the callee's single lane leaves free words in a 64-word data half");
        let eval = |inputs: &[u64]| {
            let mut lane = vec![0u64; caller.jit.lane_stride()];
            caller.jit.eval_batch(&[inputs], &mut lane);
            lane
        };
        let honest_lane = eval(&exec.region_lane_inputs[0][0]);
        let port = caller
            .subcalls
            .iter()
            .find(|sc| honest_lane[sc.en_word] == 1 && honest_lane[sc.callee_word] == 1)
            .expect("the root lane calls branch_even");
        let ret_input = caller.jit_inputs.iter().position(|&w| w == port.ret0_word).expect("ret0 is an oracle input");

        // The lie: `branch_even` returned 999. The root lane passes that on to its next call
        // (`countdown_loop`, region 3), so that call is re-run honestly on the forged argument and
        // its lanes and results replace the honest ones. Every lane then satisfies its region.
        let input_of = |k: usize, word: usize| prog.regions[k].jit_inputs.iter().position(|&w| w == word).expect("an oracle input");
        let mut lie = exec.clone();
        lie.region_lane_inputs[0][0][ret_input] = 999;
        let after_branch = eval(&lie.region_lane_inputs[0][0]);
        assert_eq!(after_branch[port.ret0_word], 999);
        let next = caller
            .subcalls
            .iter()
            .find(|sc| after_branch[sc.en_word] == 1 && after_branch[sc.callee_word] == 3)
            .expect("the root lane calls countdown_loop");
        let rerun = prog
            .execute(3, after_branch[next.arg0_word], after_branch[next.arg1_word], after_branch[next.fuel_in_word], [1, 2, 3, 4], vec![])
            .unwrap();
        assert_eq!(rerun.activation_counts[3], exec.activation_counts[3]);
        let id_input = input_of(3, prog.regions[3].call_id_word);
        let mut loop_lanes = rerun.region_lane_inputs[3].clone();
        // The re-run's root activation carries the entry's call id 1; the caller's port names its own.
        let root = loop_lanes.iter().position(|l| l[id_input] == 1).expect("the re-run's root activation");
        loop_lanes[root][id_input] = after_branch[next.call_id_word];
        lie.region_lane_inputs[3] = loop_lanes;
        lie.region_lane_inputs[0][0][input_of(0, next.ret0_word)] = rerun.statement.ret0;
        lie.region_lane_inputs[0][0][input_of(0, next.fuel_out_word)] = rerun.statement.fuel_out;
        lie.region_lane_inputs[0][0][input_of(0, next.status_word)] = rerun.statement.outcome as u64;
        let forged_lane = eval(&lie.region_lane_inputs[0][0]);
        for w in [next.en_word, next.callee_word, next.call_id_word, next.arg0_word, next.arg1_word, next.fuel_in_word] {
            assert_eq!(forged_lane[w], after_branch[w], "the re-run answers the call the lane makes");
        }
        lie.statement.ret0 = forged_lane[caller.ret0_word];
        lie.statement.fuel_out = forged_lane[caller.fuel_out_word];
        lie.statement.outcome = SemOutcome::from_u64(forged_lane[caller.status_word]).unwrap();
        assert_eq!((prog.root_mode, lie.statement.outcome), (StateRootMode::RetWord, SemOutcome::Ok));
        lie.post_root = [lie.statement.ret0, 0, 0, 0];
        lie.statement.settled_root = lie.post_root;
        assert_ne!(lie.statement.ret0, exec.statement.ret0, "the forged statement is false");

        // The record the forged call reads, written into the callee's unconstrained second lane.
        let record = [
            (callee.en_word, forged_lane[port.en_word]),
            (callee.region_id_word, forged_lane[port.callee_word]),
            (callee.call_id_word, forged_lane[port.call_id_word]),
            (callee.arg0_word, forged_lane[port.arg0_word]),
            (callee.arg1_word, forged_lane[port.arg1_word]),
            (callee.fuel_in_word, forged_lane[port.fuel_in_word]),
            (callee.ret0_word, forged_lane[port.ret0_word]),
            (callee.fuel_out_word, forged_lane[port.fuel_out_word]),
            (callee.status_word, forged_lane[port.status_word]),
        ];
        let plant = move |layout: &Layout, words: &mut [u64]| {
            let lane1 = layout.word_range(layout.id("r1").unwrap()).start + (1 << wv);
            for (w, v) in record {
                words[lane1 + w] = v;
            }
        };
        let shape = prog.compute_shape(&lie, true, false);
        let forged = prog.prove_zk_with_shape(&lie, &lie.statement, shape, None, profile, [6; 32], Some(&plant));
        // With the planted lane outside every part, no entry holds the forged record: the forger's
        // pointer has nowhere to go and the call link refuses.
        let verdict = prog.verify_zk(&lie.statement, profile, &forged.expect("the forger still produces a proof"));
        let err = format!("{:?}", verdict.expect_err("a false statement was proved through an unconstrained lane"));
        assert!(err.contains("exec_link"), "{err}");
    }

    #[test]
    fn lean_semvm_artifacts_pin_check_decode_and_reject_tamper() {
        // The infrastructure WPRG artifacts the prover loads pass their SHA-256 pins. The sponge
        // is tiled at power-of-two instance stride (625 -> 1024, 325 -> 512 words).
        assert_eq!(load_keccak_zk_system(HashSpongeKind::Keccak256, 2).word_count, 2 * 1024);
        assert_eq!(load_keccak_zk_system(HashSpongeKind::TurboShake12, 2).word_count, 2 * 512);
        for rm in [StateRootMode::RetWord, StateRootMode::ArenaHashPtr] {
            for obl in [false, true] {
                let e = load_entry_system(rm, obl);
                assert!(e.sys.validate().is_ok());
            }
        }
        // Verify all 7 Lean-emitted SVB1 region books load & validate cleanly.
        assert_eq!(SemVmProgram::embedded_recursive_tree().unwrap().regions.len(), 3);
        assert_eq!(SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).unwrap().regions.len(), 1);
        let disp = SemVmProgram::embedded_dynamic_dispatch_book().unwrap();
        assert_eq!(disp.regions.len(), 4);
        assert_eq!(disp.regions[2].muls.len(), 1);
        assert_eq!(SemVmProgram::embedded_guarded_trap().unwrap().regions.len(), 1);
        assert_eq!(SemVmProgram::embedded_skewed_multi_region().unwrap().regions.len(), 6);
        assert_eq!(SemVmProgram::embedded_oblivious_branch_and_loop().unwrap().regions.len(), 4);
        assert_eq!(SemVmProgram::embedded_secret_trip_count_oblivious().unwrap().regions.len(), 2);

        // Negative controls: truncated SVB1, bad magic, and tampered WPRG byte rejected.
        assert!(SemVmProgram::from_lean_book_bytes(&GUARDED_TRAP_SEMBOOK[..GUARDED_TRAP_SEMBOOK.len() - 1]).is_err());
        let mut bad_magic = GUARDED_TRAP_SEMBOOK.to_vec();
        bad_magic[0] ^= 0xFF;
        assert!(SemVmProgram::from_lean_book_bytes(&bad_magic).is_err());
        assert!(SemVmProgram::from_pinned_sembook(&bad_magic, GUARDED_TRAP_SEMBOOK_SHA256, "guarded_trap").is_err());
    }
}
