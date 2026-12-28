//! Semantic zkVM v2: dynamic multi-region 64-bit word execution on `dsig-slab` with zero CPU
//! fetch/decode/register Twist tax.
//!
//! # Architecture
//!
//! * **Program book ([`SemVmProgram`] / [`SemRegion`]):** a static book of straight-line 64-bit
//!   word regions `R_0 .. R_{K-1}`, each a Lean-compiled flat CSR [`WordSystem`] with its record
//!   words and its effects ([`SemEffect`]: calls, arena reads and allocations, hashes, 64x64->128
//!   multiplications) in program order. A lane runs by solving the rows in stages between the
//!   effects ([`CompiledWordWitness::compile_staged`]); an effect whose enable has bit 0 clear
//!   takes its disabled values. Rust holds no copy of the compiler: the circuit is the program.
//!   The ports each link reads, and the entry circuit's layout and ports, are emitted by Lean
//!   (`SVB3`, `SVE1`) and loaded; Rust checks their shape and derives none.
//! * **Untaken regions cost zero (`n_k == 0`):** any region executed `0` times in a trace
//!   allocates zero segment bits and zero prover/verifier work.
//! * **Active regions (`n_k > 0`):** all `n_k` activations of region `R_k` (padded to
//!   `2^lane_vars` with `en = 0` inactive lanes) are evaluated in 1 pass via
//!   [`CompiledWordWitness::eval_batch`], and in transparent / OuterLab71 modes all active regions
//!   are proved together by a **single** [`RaggedSimdWordAndCo`] (`max_k w_k` outer sumcheck
//!   rounds across heterogeneous region widths in `O(sum_k 2^{w_k})` work, zero padding to `2^W`),
//!   followed by rank-1 collapsed inner sumchecks so the verifier checks each active static region
//!   once in `O(|R_k| + log n_k)` independent of recursion depth or loop trip count.
//! * **Calls and returns (pointer link):** every call port (the entry's root call and each subcall
//!   of each lane) reads, through a committed one-hot pointer, the 8-word record
//!   `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)` of the activation it calls, in a
//!   target made of every active region's lanes (one part per region; dynamic dispatch picks the
//!   part). `en` is a mask: `!0` in an enabled lane and in an enabled port, `0` in a disabled lane
//!   (Lean `SemVmFuelDescent.books_call_en`). Every region has fuel cost `cost >= 1`. A lane does not
//!   check the `fuel_out` a call hands back: that is the end of another lane, which ends with no more
//!   than it started with, so over all lanes together every call port names a callee `fuel_in` below
//!   its lane's (`SemVmRefine.lanes_return`, `books_fuel_strict`). With the lookups,
//!   and the arena and hash ports consistent with a heap and the sponge, every enabled lane's and
//!   the entry's record is in the big-step semantics of the book's source programs (Lean
//!   `SemVmRefine.book_sound`, `entry_sound`; `dsig-v2/notes/pointer-link.md`, section 5).
//!   Forged, swapped and dropped returns are rejected; a valid lane nobody calls is harmless.
//! * **Immutable ADT arena:** `(fst, snd)` cons cells and 256-bit hash records live in one
//!   committed arena segment, so within a proof every pointer names one record and every read of
//!   it agrees. The circuit does not make allocation fresh (an allocation pointer is an oracle
//!   whose cells must hold the allocated words; the native interpreter's bump allocator is one
//!   prover strategy) nor bind cells no allocation constrains (the `initial_arena` input): a
//!   statement is about *some* heap consistent with every read. What ties that heap to `pre_root`
//!   is the entry and the book: a root-bound entry (`SVE3`, [`SemVmProgram::opens_pre_root`],
//!   Lean `PanZk.Zkvm.SemVmRootBound`) reads `pre_root` as the hash record at `arg0`, and its
//!   book rehashes every node it reads from there; a state entry (`SVE2`) hands `pre_root` to the
//!   book; under the pinned entries nothing does (`panzk/docs/DRIFT_LEDGER.md`, V2-8). The arena is
//!   a target of pair records (cell `c` is words `2c, 2c + 1`) indexed by the cell itself; a hash
//!   record is the cells `p` and `p ^ 1`. Every arena port `(en, cell, fst, snd)` of the entry and
//!   of each active region is a lookup through a committed one-hot pointer beside its lane (the lookup link of Hotwire, ePrint 2026/3226:
//!   [`PointerLinkCo`] in every mode, run via [`ZkSlabProver::run_hidden`] in the hiding mode):
//!   no query channel, no bridge segment, no query table. Hash ports `(en, in[0..8], out[0..4])`
//!   are lookups the same way into the sponge's instance table, one pointer per port selecting an
//!   instance record of 12 words.
//! * **Lazy Merkle state DAG (`KeccakSpongeIoCo` + pointer link):** only the `O(visited)`
//!   hash compressions actually executed are committed and verified (transparent / OuterLab71 use
//!   `KeccakSpongeIoCo`, committing only the 12 I/O words per instance; the hiding mode proves the identical Keccak-p sponge as a
//!   [`WordSystem`], one lane per instance, with [`SimdWordAndCo`]).
//! * **Total fuel & atomic revert ([`SemOutcome`]):** when `fuel_in < cost`, an activation takes
//!   the `OutOfFuel` branch cleanly and the `"entry"` settlement boundary enforces
//!   `settled_root = if outcome == Ok { post_root } else { pre_root }`.
//! * **Three opening backends:** transparent `BinPcs` (`SPO1` [`SlabOpening`]), compressed
//!   [`SlabOuterLabProof`] (`dsig_compress::wrap`), and hiding [`ZkSlabProver`]: word rows, field
//!   rows, pointer links (calls, arena, hash, carried inputs), and static/adjacent/public-table
//!   links are the transparent mode's coprocessors on the transparent mode's segments, run hiding
//!   ([`ZkSlabProver::run_hidden`], `dsig_slab::hidden`).

#[cfg(test)]
#[path = "fp_shape_trial.rs"]
mod fp_shape_trial;
#[cfg(test)]
#[path = "fp_weight.rs"]
mod fp_weight;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::OnceLock;

use dsig_binfield::pcs::uniform::{MIN_UNIFORM_ROWS_128, UniformPlan};
use dsig_binfield::pcs::{FiberWire, OpeningEncoding, WORD_CLAIM_INDEX_BITS};
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinExt, BinExt192, BinPcsParams, BinTarget, BinTranscript, BinZkProfile, ChallengeField, Destination};
use dsig_compress::{SecurityTier, SlabOuterLabParams, SlabOuterLabProof, SlabOuterLabProver, SlabOuterLabVerifier, tier_for_target};
use dsig_field::keccak::{DOMAIN_SEM_BOOK, RC, State as DuplexState, keccak_p, round as keccak_round};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::binext_mul::{BinExtMulError, BinExtSystem, SLOT_WORD_STRIDE, SimdBinExtMulCo, SimdBinExtMulProof};
use dsig_slab::channel::{ChannelCo, ChannelPort, ChannelProof};
use dsig_slab::intmul::{IntMulCo, IntMulProof, MulField, MulShape, mul_u64_to_u128};
use dsig_slab::adjacent_link::{AdjacentHost, AdjacentLinkCo, AdjacentLinkProof, PublicTable, RecordSource, StaticSource, StaticTarget};
use dsig_slab::aligned_link::{AlignedHost, AlignedLinkCo, AlignedLinkProof, AlignedPort};
use dsig_slab::keccak::{GkrField, KeccakSpongeIoCo, SpongeIoProof, State as KeccakState, Variant as KeccakVariant};
use dsig_slab::keccak_in_place::{KeccakInPlaceCo, KeccakInPlaceProof, PermHost, PermPort};
use dsig_slab::pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, PointerLinkProof, TargetPart};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::twist::{LANE_CELL_INC, LANE_CELL_OH, LANE_CELL_RV, LANE_CELL_T, LANE_CELL_WORDS, TwistLaneCo, TwistLaneProof, lane_oh_word, lane_params};
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::word_ops::{
    RaggedRegionSpec, RaggedSimdWordAndCo, RaggedSimdWordAndProof, ShiftOp,
    SimdWordAndCo, WordAndCo,
    WordCircuitBundle, WordSystem,
};
use dsig_slab::zk::{ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::layout::{MIN_TABLE_VARS, ReservedLayout};
use dsig_slab::{Axis, CoProver, CoVerifier, Layout, Pad, SegId, SlabOpening, SlabProver, SlabVerifier};

use crate::bundle::WordMulBinding;
use crate::simd_jit::CompiledWordWitness;

pub(crate) const PROTOCOL_BINPCS: &[u8] = b"panzk-zkvm/sem-vm/binpcs/v8";
const PROTOCOL_KECCAK: &[u8] = b"panzk-zkvm/sem-vm/binpcs-keccak/v1";
const PROTOCOL_OUTERLAB: &[u8] = b"panzk-zkvm/sem-vm/outerlab/v8";
/// Lean `FixedPointSemVmVerifier.semVmZkProtocol` holds the same label: a sequential recursive
/// parent checks its child's transcript prefix against it, so a new version changes both.
pub(crate) const PROTOCOL_ZK: &[u8] = b"panzk-zkvm/sem-vm/zk/v11";
const PROTOCOL_ZK_OBLIVIOUS: &[u8] = b"panzk-zkvm/sem-vm/zk-oblivious/v11";
const PROTOCOL_ZK_COMPACT: &[u8] = b"panzk-zkvm/sem-vm/zk-compact/v2";

/// One opening shape of a SemVM hiding table: a fold stage of `2^k` rows for each `k` in `folds`,
/// the rest sent as the final polynomial. A one-stage row sends its fibers in the reduced
/// encoding ([`FiberWire::Reduced`]), a row of more stages the full fibers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmallTableRow {
    pub bit_vars: usize,
    pub log_inv_rate: usize,
    pub folds: &'static [usize],
    pub final_vars: usize,
    pub pow_bits: u32,
}

impl SmallTableRow {
    const fn new(bit_vars: usize, log_inv_rate: usize, folds: &'static [usize], final_vars: usize, pow_bits: u32) -> Self {
        Self { bit_vars, log_inv_rate, folds, final_vars, pow_bits }
    }

    /// The fiber encoding of the row's opening: reduced fibers need a single fold stage.
    pub fn wire(&self) -> FiberWire {
        if self.folds.len() == 1 { FiberWire::Reduced } else { FiberWire::Full }
    }

    /// The opening's parameters at `target`: the query count is the least the accounting of
    /// [`BinPcsParams`] admits (Lean `Dsig.ConcreteSecurity.ShapedRows`, `smallTableRows`, has a row
    /// at each tier and proves that it meets its target).
    pub fn params(&self, target: BinTarget) -> Result<BinPcsParams, SemVmError> {
        BinPcsParams::new_with_schedule(self.bit_vars, self.log_inv_rate, self.folds.to_vec(), self.final_vars, target, self.pow_bits)
            .map_err(|e| SemVmError::Layout(format!("small-table opening {self:?}: {e:?}")))
    }
}

/// The openings [`SemHidingPolicy::Standard`] tries, smallest first, before the slab's plan
/// table. The plan table's rows are sized for large tables' prover time: rate `1/8`, 174 to 179
/// queries, 16 to 18 grinding bits and a final polynomial of up to `2^10` coefficients, 122 KB to
/// 131 KB of opening at `2^19..2^21` bits and 174 KB at `2^22`. Without grinding, at rate `1/64`
/// with one fold stage the table opens in 62 KB (`2^19` bits), 76 KB (`2^20`), 100 KB (`2^21`)
/// or 126 KB (`2^22`); at `2^23` (rate `1/64`) and `2^24` (rate `1/32`) two fold stages and
/// full fibers open it in 151 KB and 194 KB (`tests/sem_vm_turn_cost.rs`,
/// `opening_shapes_for_small_tables`). Past `2^24` bits a table opens under the plan table.
pub const SMALL_TABLE_ROWS: [SmallTableRow; 6] = [
    SmallTableRow::new(19, 6, &[5], 8, 0),
    SmallTableRow::new(20, 6, &[5], 9, 0),
    SmallTableRow::new(21, 6, &[6], 9, 0),
    SmallTableRow::new(22, 6, &[6], 10, 0),
    SmallTableRow::new(23, 6, &[5, 3], 9, 0),
    SmallTableRow::new(24, 5, &[6, 3], 9, 0),
];

/// The openings [`SemHidingPolicy::Compact`] tries: rate `1/512`, 58 queries, for the fewest
/// bytes (55 KB, 71 KB and 83 KB of opening) at eight times the code of [`SMALL_TABLE_ROWS`].
/// The grinding bits bring the query count to 58, which leaves the five spare words of a pad
/// block of 64 that the hiding of a row needs. The `2^20` row is Lean
/// `Dsig.ConcreteSecurity.BinPcsPlan.evmJoinSplit`.
pub const COMPACT_TABLE_ROWS: [SmallTableRow; 3] =
    [SmallTableRow::new(19, 9, &[5], 8, 16), SmallTableRow::new(20, 9, &[6], 8, 18), SmallTableRow::new(21, 9, &[6], 9, 16)];

/// Local policy, never supplied by the proof: the profile, the destination whose plan table a
/// table that fits no small-table row takes, the small-table openings tried before that table,
/// and the protocol label.
#[derive(Clone)]
struct SemZkSchedule {
    profile: BinZkProfile,
    dest: Destination,
    rows: Vec<SmallTableRow>,
    /// Whether a table that fits no row may fall back to the slab's plan table.
    plan_table: bool,
    protocol: &'static [u8],
}

/// The opening both sides derive for a hiding table from its public shape: the plan, where the
/// table's pieces and the mask bank sit in it, the parameters to pin (`None` for the slab's plan
/// table) and the fiber encoding.
pub(crate) struct SemOpeningPlan {
    pub(crate) plan: UniformPlan,
    pub(crate) reserved: ReservedLayout,
    pinned: Option<BinPcsParams>,
    wire: FiberWire,
}

impl SemZkSchedule {
    fn standard(profile: BinZkProfile, dest: Destination, oblivious: bool) -> Self {
        let protocol = if oblivious { PROTOCOL_ZK_OBLIVIOUS } else { PROTOCOL_ZK };
        // `Qrom148` has no Lean rows beside the plan table's.
        let rows = if profile == BinZkProfile::Qrom148 { Vec::new() } else { SMALL_TABLE_ROWS.to_vec() };
        Self { profile, dest, rows, plan_table: true, protocol }
    }

    /// The compact schedule never takes the plan table; its rows are the EVM JoinSplit's
    /// (`Dsig.ConcreteSecurity.BinPcsPlan.evmJoinSplit`), chosen for a chain verifier.
    fn compact() -> Self {
        Self {
            profile: BinZkProfile::Standard128,
            dest: Destination::Chain,
            rows: COMPACT_TABLE_ROWS.to_vec(),
            plan_table: false,
            protocol: PROTOCOL_ZK_COMPACT,
        }
    }

    /// The opening of a table with `layout` and `cop_slots` coprocessor mask slots: the first row
    /// whose plan holds the table's pieces and the mask bank outside its reserved blocks
    /// (`dsig_slab::zk`'s own placement test, which the commitment and the verifier repeat), else
    /// the slab's plan table.
    pub(crate) fn opening_plan(&self, layout: &Layout, cop_slots: usize) -> Result<SemOpeningPlan, SemVmError> {
        let target = dsig_slab::zk::uniform_target(self.profile);
        for row in &self.rows {
            if row.bit_vars < layout.committed_vars().max(16) {
                continue;
            }
            let params = row.params(target)?;
            let plan = UniformPlan::from_params(params.clone(), MIN_UNIFORM_ROWS_128)
                .map_err(|e| SemVmError::Layout(format!("small-table plan {row:?}: {e:?}")))?;
            // A row's hiding needs five words of its pad block beyond the opened fibers
            // (Lean `Dsig.Crypto.UniformZkWholeProofHvzk`, `pad_null`); a shape that leaves
            // fewer at this target is not used.
            if (1usize << plan.pad_bits) < params.queries + 5 {
                continue;
            }
            let bank_words = 5 * (cop_slots + 2 * row.bit_vars);
            // Pieces start on a fresh row after the bank, as in `dsig_slab::zk`.
            let placed = layout.place_with_reserved(row.bit_vars, &plan.reserved_blocks(), bank_words, 1usize << plan.row_bits());
            if let Ok(reserved) = placed
                && reserved.bank_index_mask().count_ones() <= WORD_CLAIM_INDEX_BITS
            {
                return Ok(SemOpeningPlan { plan, reserved, pinned: Some(params), wire: row.wire() });
            }
        }
        if !self.plan_table {
            return Err(SemVmError::Prove("zk commit: TableSize".into()));
        }
        let (plan, reserved) = dsig_slab::zk::resolve_uniform_plan(layout, cop_slots, target, &dsig_slab::zk::PlanChoice::Table(self.dest))
            .map_err(|e| SemVmError::Layout(format!("uniform plan: {e:?}")))?;
        Ok(SemOpeningPlan { plan, reserved, pinned: None, wire: FiberWire::Full })
    }
}

/// Canonical magic for serialized transparent `BinPcs` [`SemVmBinPcsProof`].
pub const SEM_BINPCS_PROOF_MAGIC: [u8; 4] = *b"SVM7";
/// Canonical magic for serialized compressed [`SemVmOuterLabProof`].
pub const SEM_OUTERLAB_PROOF_MAGIC: [u8; 4] = *b"SVA7";
/// Canonical magic for serialized zero-knowledge hiding [`SemVmZkProof`].
pub const SEM_ZK_PROOF_MAGIC: [u8; 4] = *b"SVZ7";

const OUTERLAB_MIN_BIT_VARS: usize = 12;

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
///
/// In every mode the arena is one immutable heap consistent with every read and allocation of the
/// trace, chosen by the prover: a cell the book reads at a fixed address is advice. What a proof
/// says about the state it started from depends on the entry, not on this mode. Under the two
/// entries pinned here (`RetWord`, `ArenaHashPtr` without a [`StateAbi`]) the book never sees
/// `pre_root`, which reaches only the revert mux. A state book ([`SemVmProgram::state_abi`]) is
/// handed `pre_root` as carried inputs of its root call and has to open it (Lean
/// `PanZk.Zkvm.SemVmState`). A root-bound book ([`SemVmProgram::opens_pre_root`]) finds it in the
/// arena at `arg0`, where its entry has read it (Lean `PanZk.Zkvm.SemVmRootBound`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateRootMode {
    /// `post_root = [ret0, 0, 0, 0]` (application return word placed in lane 0 of `settled_root`).
    RetWord,
    /// When `outcome == Ok`, `post_root` is a hash record of the arena (cells `p` and `p ^ 1`):
    /// `p = ret0` under the pinned entry, and under a state entry `ret0` names the cons cell
    /// `(p, outs)`.
    ArenaHashPtr,
}

/// The public interface of a state book's root region beyond `arg0, arg1` (Lean
/// `SemVmState.StateAbi`): the root call carries the four words of `pre_root`, then `nargs` public
/// argument words; on `Ok` its return word names a cons cell `(root_ptr, outs)`, `root_ptr` a hash
/// record holding `post_root` and `outs` a cons list whose first `nouts` words are public outputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateAbi {
    pub nargs: usize,
    pub nouts: usize,
}

mod mul_wiring;
mod sponge_fill;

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

    /// Pack 8 input words into 64 little-endian bytes for [`KeccakSpongeIoCo::fill`].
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

/// Canonical magic for Lean-emitted `SemVm` region books.
pub const SEM_BOOK_MAGIC: [u8; 4] = *b"SVB7";

/// Magic of a Lean-emitted entry layout (`SemVmRegionsEmit.encodeSemEntry`).
pub const SEM_ENTRY_MAGIC: [u8; 4] = *b"SVE1";

/// Lean-emitted 64-byte 1-block Keccak-256 sponge `WPRG` (`PanZk.Zkvm.SemVmRegionsEmit.keccak256Sponge64Circuit`).
pub const KECCAK256_64B_WPROG: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/keccak256_64b.wprog");
pub const KECCAK256_64B_SHA256: &str = "676955f0e712b2f0b08bd3b957481155ac98664addd00e2813d0e5905725a1d1";

/// Lean-emitted 64-byte 1-block TurboSHAKE12 sponge `WPRG` (`PanZk.Zkvm.SemVmRegionsEmit.turboShake12Sponge64Circuit`).
pub const TURBOSHAKE12_64B_WPROG: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/turboshake12_64b.wprog");
pub const TURBOSHAKE12_64B_SHA256: &str = "86ba564e238cb37c06dacb6c65068de0cdc43295b0f7a9244873162f3a6dbd6d";

/// Lean-emitted entry settlement boundary `WPRG`s (`PanZk.Zkvm.SemVmRegionsEmit.entryCircuit`).
pub const ENTRY_RETWORD_PLAIN_SEMENTRY: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/entry_retword_plain.sementry");
pub const ENTRY_RETWORD_PLAIN_SHA256: &str = "98172af8c1ecc7f62d8b617940b0a8184141e13aed3ad443897132684c583da9";

pub const ENTRY_RETWORD_OBLIVIOUS_SEMENTRY: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/entry_retword_oblivious.sementry");
pub const ENTRY_RETWORD_OBLIVIOUS_SHA256: &str = "f9019ddc50834ca52b5ad0f707c52134d6a3ca562a90fe5d2a9db738d2203abb";

pub const ENTRY_ARENAHASH_PLAIN_SEMENTRY: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/entry_arenahash_plain.sementry");
pub const ENTRY_ARENAHASH_PLAIN_SHA256: &str = "0d23e6512b085018e17ad6ed69f5f3a5a65b5ed5b193ec337d3a210ca7e50dd2";

pub const ENTRY_ARENAHASH_OBLIVIOUS_SEMENTRY: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/entry_arenahash_oblivious.sementry");
pub const ENTRY_ARENAHASH_OBLIVIOUS_SHA256: &str = "2b01a7f375fdd6c254b42667f97b6bffc7ece7da5c3a43b78c8b6cf710fe2b38";

/// Lean-emitted `SVB3` region books (`PanZk.Zkvm.SemVmRegionsEmit.allSemBookArtifacts`).
pub const RECURSIVE_TREE_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/recursive_tree.sembook");
pub const RECURSIVE_TREE_SEMBOOK_SHA256: &str = "43bcc1cedf563488de8fc4683a7858823defaa56b0ad79320102c55b6aacc378";

pub const LAZY_MERKLE_LOOP_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/lazy_merkle_loop.sembook");
pub const LAZY_MERKLE_LOOP_SEMBOOK_SHA256: &str = "33b8651c6f2b86490f2a4d032b4b66b69b8e757d3f4806c3993aec7d337f99e3";

pub const DYNAMIC_DISPATCH_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/dynamic_dispatch.sembook");
pub const DYNAMIC_DISPATCH_SEMBOOK_SHA256: &str = "f19e50c4a75a90edf9e339adba429c6d0018d907dd3ba06b905d5b6b93e0a08a";

pub const GUARDED_TRAP_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/guarded_trap.sembook");
pub const GUARDED_TRAP_SEMBOOK_SHA256: &str = "15ca94bf0d16b88754af33ab20c5034166940b8d5ec47ab411692d28f3401d1a";

pub const SKEWED_MULTI_REGION_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/skewed_multi_region.sembook");
pub const SKEWED_MULTI_REGION_SEMBOOK_SHA256: &str = "e9fdd69de5744ed7ea945ef397616983a2c4ce14c656ea6507b024ca434fc005";

pub const OBLIVIOUS_BRANCH_LOOP_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/oblivious_branch_loop.sembook");
pub const OBLIVIOUS_BRANCH_LOOP_SEMBOOK_SHA256: &str = "42be4a92fa69d8e6c91de41754cbf89b225da753df8eb239e99b5638832c6c84";

pub const SECRET_TRIP_COUNT_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/secret_trip_count.sembook");
pub const SECRET_TRIP_COUNT_SEMBOOK_SHA256: &str = "1a67395861fd860f253a07551f598c031e09232647cf8afe9aa8105765277c36";

pub const SUMCHECK_ROUNDS_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/sumcheck_rounds.sembook");
pub const SUMCHECK_ROUNDS_SEMBOOK_SHA256: &str = "837d3b0f5d8e7712808fef841a48f80495e047c01ce32d65827d297d6476a983";

pub const LAZY_MERKLE_ADJACENT_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/lazy_merkle_adjacent.sembook");
pub const LAZY_MERKLE_ADJACENT_SEMBOOK_SHA256: &str = "fd951bd920caeb9f9902c810eb874ec4f0fd01624d3a10254ccecbbfd0e089b4";

pub const SUMCHECK_ROUNDS_ADJACENT_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/sumcheck_rounds_adjacent.sembook");
pub const SUMCHECK_ROUNDS_ADJACENT_SEMBOOK_SHA256: &str = "8eb2a262099bb0d17fc715de1f6b9cd673b75df378232fc1f7aebdbea615dc5b";

pub const PERM_CHAIN_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/perm_chain.sembook");
pub const PERM_CHAIN_SEMBOOK_SHA256: &str = "ea4360c24553284ef062377acc6cb2904b311b7a0bb077791f7935dc34c417e3";

pub const LAZY_MERKLE_CARRIED_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/lazy_merkle_carried.sembook");
pub const LAZY_MERKLE_CARRIED_SEMBOOK_SHA256: &str = "c4635d5a3f43f35a72f4d4a190da0763566187a89c90ed25f3a26c1dcd520a10";

pub const DIGEST50_CLIMB_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/digest50_climb.sembook");
pub const DIGEST50_CLIMB_SEMBOOK_SHA256: &str = "b9c8620ea2105e00751e2dfa89cfaae1590711bedd69fcc503511cc4e2b790a8";

pub const FC_BUTTERFLY_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/fc_butterfly.sembook");
pub const FC_BUTTERFLY_SEMBOOK_SHA256: &str = "fe30d497755bf795bde6c8fb8501d222725f99a5f26488870465820155fbccaf";

pub const FC_BUTTERFLY_ROWS_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/fc_butterfly_rows.sembook");
pub const FC_BUTTERFLY_ROWS_SEMBOOK_SHA256: &str = "4bc7bdd7130d85f843f3429460d47968a96934e511e3199b48ab127f09edd599";

pub const STATIC_READS_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/static_reads.sembook");
pub const STATIC_READS_SEMBOOK_SHA256: &str = "d33fe620b38d831aee248f0223fb8b32b79d9e077b44f4052cd39d4b2bd99ee0";

pub const CHACHA20_BLOCK_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/chacha20_block.sembook");
pub const CHACHA20_BLOCK_SEMBOOK_SHA256: &str = "0a38edfdb98617c9520f931c40ee08fcb18c1300311e2dd949728f10e3d79f55";

/// The Bushel tab escrow step as a state book (Lean `PanZk.Zkvm.SemVmTabTurn.tabTurnStateBook`;
/// its digest is the line of `artifacts/sem_vm/state_book_digests.txt`).
pub const TAB_TURN_SEMSTATE: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tab_turn.semstate");
pub const TAB_TURN_SEMSTATE_SHA256: &str = "bcfa0fd6e9f12caca94f6fa7cf7ec010e759a20b970396fdc8592971b1378415";

/// `n` Bushel tab escrow calls under one context as a state book (Lean
/// `PanZk.Zkvm.SemVmTabBatch.tabBatchStateBook`; digest line in `state_book_digests.txt`).
pub const TAB_BATCH_SEMSTATE: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tab_batch.semstate");
pub const TAB_BATCH_SEMSTATE_SHA256: &str = "06100cf5a859d536a2ad40ff6d06206c5dde02a33d1fe46f7d7a99612192527d";

/// Adding to one leaf of a committed tree of depth 16, as a root-bound book (Lean
/// `PanZk.Zkvm.SemVmDagTally.tallyRootBook`; its digest is the line of
/// `artifacts/sem_vm/root_book_digests.txt`).
pub const DAG_TALLY_SEMROOT: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/dag_tally.semroot");
pub const DAG_TALLY_SEMROOT_SHA256: &str = "432ac631cc735af9d3984239843f376ae01c8aa836a5a12ecabb8d868f1db0da";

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

/// The pinned Lean-authored single-instance 64-byte Keccak-p sponge [`WordSystem`]
/// (`keccak256_64b.wprog` / `turboshake12_64b.wprog`). The hiding mode proves `2^lh` instances of
/// it as the lanes of one [`SimdWordAndCo`] segment, so instance `i`'s input and output words sit
/// at fixed offsets of lane `i` (a record slot of `2^stride_vars` words, [`keccak_zk_instance`])
/// and the hash pointer link can read them ([`SemVmProgram::link_parts`]).
fn keccak_zk_system(kind: HashSpongeKind) -> &'static WordSystem {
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
    debug_assert_eq!(base.transparent_word_vars(), stride_vars);
    base
}

/// Stream each message straight into the padded slot that the slab will prove.
/// Neither the message batch nor a second 512/1024-word-per-lane trace is needed.
fn fill_keccak_zk_witness(kind: HashSpongeKind, words: &mut [u64], msgs: impl ExactSizeIterator<Item = [u64; 8]>) {
    let rounds = kind.rounds();
    let (used, stride_vars) = keccak_zk_instance(kind);
    assert_eq!(words.len(), msgs.len() << stride_vars);
    for (slot, msg) in words.chunks_exact_mut(1 << stride_vars).zip(msgs) {
        let mut st: KeccakState = [0u64; 25];
        st[..8].copy_from_slice(&msg);
        st[8] = kind.domain_byte() as u64;
        st[16] = 1u64 << 63;
        slot[..25].copy_from_slice(&st);
        for (dst, &rc) in slot[25..used].chunks_exact_mut(25).zip(&RC[24 - rounds..]) {
            keccak_round(&mut st, rc);
            dst.copy_from_slice(&st);
        }
        slot[used..].fill(0);
    }
}

// ------------------------------------------------------------------------------------------------
// Lean-emitted Region Metadata & `SVB3` Book Loader (`SemRegion` / `SemVmProgram`)
// ------------------------------------------------------------------------------------------------

/// A call port: the callee's activation record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out,
/// status, carry..)` as words of the caller's lane. `en` is a mask word (`!0` when the call runs).
/// An adjacent call (`adj`) is answered by the next lane of the caller's own region; a row-0 call
/// (`row0 = Some(target)`) is answered by physical row `0` of region `target` (certified by a
/// static `.row 0` link of [`AdjacentLinkCo`], anchoring the callee's entry origin to row `0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubcallPort {
    pub en_word: usize,
    pub callee_word: usize,
    pub arg0_word: usize,
    pub arg1_word: usize,
    pub fuel_in_word: usize,
    pub ret0_word: usize,
    pub fuel_out_word: usize,
    pub status_word: usize,
    /// The callee's carried inputs (Lean `CallPort.carry`).
    pub carry_words: Vec<usize>,
    pub adj: bool,
    /// Optional fixed target region whose physical row `0` answers this call (`Lean CallPort.row0`).
    pub row0: Option<usize>,
}

impl SubcallPort {
    fn link_port(&self) -> LinkPort {
        let mut val_words = Vec::with_capacity(8 + self.carry_words.len());
        val_words.extend_from_slice(&[
            self.en_word,
            self.callee_word,
            self.arg0_word,
            self.arg1_word,
            self.fuel_in_word,
            self.ret0_word,
            self.fuel_out_word,
            self.status_word,
        ]);
        val_words.extend_from_slice(&self.carry_words);
        LinkPort { en_word: self.en_word, addr_word: None, val_words }
    }
}

/// An arena port `(en, cell, fst, snd)`: the cons cell (pair record) `cell` holds `(fst, snd)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaPort {
    pub en_word: usize,
    pub addr_word: usize,
    pub fst_word: usize,
    pub snd_word: usize,
}

/// A static read (Lean `LookPort`): the record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out,
/// status, carry..)` of a lane of region `src`, read in the reader's lane without a call. The lane
/// is a fixed function of the reader's own row `u` in its region's table: row `u + s` or row `r`
/// of `src`'s table ([`StaticTarget`]), certified by a static link of [`AdjacentLinkCo`].
///
/// A *keyed* read (Lean `SOp.look`) names the lane by its inputs: the words of `arg0`, `arg1` and
/// the carried inputs are the reader's own values for them, rows of its lane, and the oracles
/// are `fuel_in, ret0, fuel_out, status`. The link holds the port to the record at the target
/// row, so a lane on other inputs there is refused. A read *by position* (Lean `SOp.peek`) takes
/// the whole record from the row: every value word is an oracle. Its source must be a single-port
/// chain (a region with `adj_ports.len() == 1`; any other region read by position is refused on
/// load), and the adjacent link holds that region's table to one chain ([`AdjacentHost::chain`]):
/// row `j` is the `j`-th adjacent callee of row `0`, so the row is a key relative to row `0`,
/// which a keyed static read of `.row 0` (`SOp.look ... (.row 0) ...`) pins. Note that an ordinary
/// `SOp.call` (`PointerLinkCo`) does *not* pin row `0` (prepending a valid predecessor at row `0`
/// calling the head at row `1` satisfies both `AdjacentHost::chain` and `SOp.call` while shifting
/// `.row 0` peeks). Likewise, for a cross-region unkeyed `StaticTarget::Shift(s)` (`p.src != reader`),
/// target row `u + s` is relative to the reader's physical row `u`: floating an unanchored reader
/// by `+k` rows shifts relative reads to `u + k + s` unless the reader's row is itself anchored or
/// key-checked against the source record (when the reader has `adj_ports.len() == 1`,
/// [`SemVmProgram::adjacent_co`] also enables `AdjacentHost::chain` on the reader).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LookPort {
    pub en_word: usize,
    pub src: usize,
    /// A word pinned to `src`.
    pub region_word: usize,
    /// The words of `arg0, arg1, fuel_in, ret0, fuel_out, status` and the carried inputs.
    pub val_words: Vec<usize>,
    pub target: StaticTarget,
    pub keyed: bool,
}

/// A read of a public table (Lean `TablePort`): the oracle words are the row the `key` word names,
/// checked by the static link against the table's record `(!0, j, row_j..)` at the row `target`
/// names for the reader's row. The table is a constant of the program, never committed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableReadPort {
    pub en_word: usize,
    pub key_word: usize,
    pub val_words: Vec<usize>,
    pub target: StaticTarget,
    /// The table as the link reads it: row `j` is `(!0, j, row_j..)`.
    pub table: std::sync::Arc<PublicTable>,
}

impl TableReadPort {
    /// The table's rows (without the `!0, j` columns).
    pub fn rows(&self) -> impl Iterator<Item = &[u64]> {
        self.table.rows.iter().map(|r| &r[2..])
    }

    fn link_port(&self) -> LinkPort {
        LinkPort {
            en_word: self.en_word,
            addr_word: None,
            val_words: [self.en_word, self.key_word].into_iter().chain(self.val_words.iter().copied()).collect(),
        }
    }
}

impl LookPort {
    /// The oracle words: `fuel_in, ret0, fuel_out, status` of a keyed read, every value word of a
    /// read by position.
    fn oracle_words(&self) -> &[usize] {
        if self.keyed { &self.val_words[2..6] } else { &self.val_words }
    }

    /// The key words of a keyed read, in the order `arg0, arg1, carry..`.
    fn key_words(&self) -> impl Iterator<Item = usize> + '_ {
        let keys: &[usize] = if self.keyed { &self.val_words } else { &[] };
        keys.iter().copied().enumerate().filter(|&(i, _)| !(2..6).contains(&i)).map(|(_, w)| w)
    }

    /// The port's words in the record's order.
    fn link_port(&self) -> LinkPort {
        LinkPort {
            en_word: self.en_word,
            addr_word: None,
            val_words: [self.en_word, self.region_word].into_iter().chain(self.val_words.iter().copied()).collect(),
        }
    }
}

/// Channel endpoint for one conditional 64-byte 1-block sponge hash `(en, in[0..8], out[0..4])`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HashOpPort {
    pub en_word: usize,
    pub in_words: [usize; 8],
    pub out_words: [usize; 4],
}

/// An effect of a region, in program order (Lean `SemVmRegionsEmit.Effect`): what a lane does
/// between stages of solving its rows. An effect whose `en` word has bit 0 clear is not performed
/// and its oracle words take their disabled values (Lean `SemReg.compile_disabled`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemEffect {
    /// A call: oracles `ret0, fuel_out, status`; disabled `(0, fuel_in, 0)`.
    Call(SubcallPort),
    /// A read of cell `addr`: oracles `fst, snd`; disabled `(0, 0)`.
    Read(ArenaPort),
    /// An allocation of `cells.len()` consecutive cells aligned to their count, written with the
    /// `(fst, snd)` words of each `(addr, fst, snd)`: oracle `ptr` (the first cell); disabled `0`.
    Alloc { en_word: usize, ptr_word: usize, cells: Vec<[usize; 3]> },
    /// A one-block hash: oracles `out`; disabled zeros.
    Hash(HashOpPort),
    /// A 64x64 -> 128 multiplication: oracles `lo, hi`; always performed.
    Mul(WordMulBinding),
    /// A field row (Lean `Effect.field`): the five limb words of slot `slot` are the value of row
    /// `row` of the region's field system, `A * B + C'` where `C'` is `C` without `slot`; inputs are
    /// the limbs of every other slot the row names. Always performed.
    Field { row: usize, slot: usize, out_words: [usize; 5], in_words: Vec<usize> },
    /// An aligned hash (Lean `Effect.hashAl`): eight message words to a 4-word digest (the
    /// one-block sponge), or a 25-word state to its `Keccak-p` permutation. Always performed; its
    /// instance is entry `u` of a companion table in lane `u`.
    HashAl { in_words: Vec<usize>, out_words: Vec<usize> },
    /// A static read: oracles the read lane's record past `en, region`; disabled zeros.
    Look(LookPort),
    /// A public table read: oracles the row the key names; disabled zeros.
    TableRead(TableReadPort),
    /// The read of a Twist port's access (Lean `Effect.twistRd`), on the cell at the lane words
    /// `cell ..= cell + 3` (`inc, oh, rv, T`: [`dsig_slab::twist::TwistLaneCo`]). Always
    /// performed: oracles `rv` (the port's memory at the low bits of the address word when bit 0
    /// of `en` is set, else `0`) and `oh` (the one-hot indicators of the digits of the access's
    /// Twist address, which for a disabled access is the null address).
    TwistRd { port: usize, digits: Vec<usize>, cell: usize, en_word: usize, addr_word: usize },
    /// The write of the access of `cell` (Lean `Effect.twistWr`): if that access's read was
    /// enabled (bit 63 of the cell's `T` is clear), the port's memory at its address becomes the
    /// value word. Always performed; it has no oracle.
    TwistWr { cell: usize, val_word: usize },
}

impl SemEffect {
    fn en_word(&self) -> Option<usize> {
        match self {
            SemEffect::Call(p) => Some(p.en_word),
            SemEffect::Read(p) => Some(p.en_word),
            SemEffect::Alloc { en_word, .. } => Some(*en_word),
            SemEffect::Hash(h) => Some(h.en_word),
            SemEffect::Look(p) => Some(p.en_word),
            SemEffect::TableRead(p) => Some(p.en_word),
            SemEffect::Mul(_) | SemEffect::Field { .. } | SemEffect::HashAl { .. } => None,
            // A Twist effect is performed in every lane; it reads its enable itself.
            SemEffect::TwistRd { .. } | SemEffect::TwistWr { .. } => None,
        }
    }

    /// The oracle words, in the order of the values the effect produces.
    fn oracles(&self) -> Vec<usize> {
        match self {
            SemEffect::Call(p) => vec![p.ret0_word, p.fuel_out_word, p.status_word],
            SemEffect::Read(p) => vec![p.fst_word, p.snd_word],
            SemEffect::Alloc { ptr_word, .. } => vec![*ptr_word],
            SemEffect::Hash(h) => h.out_words.to_vec(),
            SemEffect::Mul(m) => vec![m.lo_word, m.hi_word],
            SemEffect::Field { out_words, .. } => out_words.to_vec(),
            SemEffect::HashAl { out_words, .. } => out_words.clone(),
            SemEffect::Look(p) => p.oracle_words().to_vec(),
            SemEffect::TableRead(p) => p.val_words.clone(),
            SemEffect::TwistRd { cell, .. } => vec![cell + LANE_CELL_RV, cell + LANE_CELL_OH],
            SemEffect::TwistWr { .. } => Vec::new(),
        }
    }

    /// The words the effect reads, which must be solved before it runs.
    fn inputs(&self) -> Vec<usize> {
        match self {
            SemEffect::Call(p) => {
                [p.en_word, p.callee_word, p.arg0_word, p.arg1_word, p.fuel_in_word].into_iter().chain(p.carry_words.iter().copied()).collect()
            }
            SemEffect::Read(p) => vec![p.en_word, p.addr_word],
            SemEffect::Alloc { en_word, cells, .. } => {
                core::iter::once(*en_word).chain(cells.iter().flat_map(|c| [c[1], c[2]])).collect()
            }
            SemEffect::Hash(h) => core::iter::once(h.en_word).chain(h.in_words).collect(),
            SemEffect::Mul(m) => vec![m.a_word, m.b_word],
            SemEffect::Field { in_words, .. } => in_words.clone(),
            SemEffect::HashAl { in_words, .. } => in_words.clone(),
            SemEffect::Look(p) => core::iter::once(p.en_word).chain(p.key_words()).collect(),
            SemEffect::TableRead(p) => vec![p.en_word, p.key_word],
            SemEffect::TwistRd { en_word, addr_word, .. } => vec![*en_word, *addr_word],
            SemEffect::TwistWr { cell, val_word } => vec![*val_word, cell + LANE_CELL_T],
        }
    }

}

/// A region's field system (Lean `CompiledSemRegion.bx`, `BXPR`): its `2^slot_vars` slots are the
/// lane words `slot_base + 8 s ..` (five limbs, three zero words), an aligned block of the lane.
///
/// Such a lane's data is two ranges, the body `0 .. body_words` and the limbs of the slots
/// `0 .. live_slots`: the words between the body and the block, a slot's three tail words and the
/// slots past `live_slots` are named by nothing and hold zero in every lane. The plain table
/// commits the two ranges, each up to a cut ([`FieldBlock::committed_ranges`],
/// [`SemVmProgram::build_plain_layout`]), and nothing else of the lane.
#[derive(Clone, Debug)]
pub struct FieldBlock {
    pub slot_base: usize,
    pub system: BinExtSystem,
    /// One past the last word below `slot_base` that a word row, the record, an effect or a port
    /// names.
    pub body_words: usize,
    /// One past the last slot that a field row names or one of whose limbs a word row, the
    /// record, an effect or a port names.
    pub live_slots: usize,
}

/// The limbs of a `GF(2^320)` element: the live words of its slot of [`SLOT_WORD_STRIDE`].
const SLOT_LIMBS: usize = 5;

/// Where a live range `0 .. n` inside `0 .. limit` is cut with at most `digits` binary digits: the
/// least such extent that holds it, or `limit` if that lies past it. A cut costs one piece per
/// digit, times the covers of the segment's other axes, and every piece costs the claim batch's
/// verifier its weight in each claim on the segment; two digits commit less than a third more
/// than the range, and `usize::MAX` digits the range itself.
fn cut_extent(n: usize, limit: usize, digits: usize) -> usize {
    let mut m = n;
    while m.count_ones() as usize > digits {
        m += m & m.wrapping_neg();
    }
    m.min(limit)
}

/// The cuts the hiding layout tries for a field block's ranges, coarsest first: binary digits per
/// range.
const CUT_DIGITS: [usize; 3] = [2, 3, usize::MAX];

/// What an axis of `2^vars` entries commits when its live range is cut at `extent`, and in how
/// many blocks: the entries up to the cut, and with `repeat` the padding instance after them.
fn cut_cost(vars: usize, extent: usize, repeat: bool) -> (u64, u64) {
    if extent == 1 << vars {
        (extent as u64, 1)
    } else {
        ((extent + usize::from(repeat)) as u64, u64::from(extent.count_ones()) + u64::from(repeat))
    }
}

/// The extents at which a live range `0 .. n` inside `0 .. limit` may be cut ([`cut_extent`]),
/// least first: each commits more entries than the one before it, in fewer blocks. The first
/// commits what the range itself does.
fn cut_ladder(vars: usize, n: usize, limit: usize, repeat: bool) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    for digits in (1..=(n.count_ones() as usize).max(1)).rev() {
        let extent = cut_extent(n, limit, digits);
        let (entries, blocks) = cut_cost(vars, extent, repeat);
        while out.last().is_some_and(|&last| {
            let (e, b) = cut_cost(vars, last, repeat);
            entries <= e && blocks <= b
        }) {
            out.pop();
        }
        if out.last().is_none_or(|&last| blocks < cut_cost(vars, last, repeat).1) {
            out.push(extent);
        }
    }
    out
}

/// An axis of a segment of the plain table before its live range is cut.
#[derive(Clone, Copy)]
enum PlainAxis {
    /// Whole, one entry, or a range committed as it is.
    Fixed(Axis),
    /// The entries past live range `range` of [`PlainCuts::ladders`] are zero.
    Zero { vars: usize, range: usize },
    /// The entries past the live range repeat the first of them, the padding instance.
    Repeat { vars: usize, range: usize },
}

impl PlainAxis {
    fn vars(&self) -> usize {
        match *self {
            PlainAxis::Fixed(a) => a.vars,
            PlainAxis::Zero { vars, .. } | PlainAxis::Repeat { vars, .. } => vars,
        }
    }
}

/// The plain table's segments and the live ranges in them that may be committed past their end
/// ([`SemVmProgram::build_plain_layout`]). Every cut of a range is a block of the tiling, each
/// block of an axis is a piece for every block of the segment's other axes, and every piece costs
/// the claim batch's verifier its weight in each claim on the segment.
struct PlainCuts {
    /// Per segment its name and its parts.
    specs: Vec<(String, Vec<Vec<PlainAxis>>)>,
    /// Per range its [`cut_ladder`].
    ladders: Vec<Vec<usize>>,
}

impl PlainCuts {
    fn extent(&self, range: usize, levels: &[usize]) -> usize {
        self.ladders[range][levels[range]]
    }

    /// The bits segment `s` commits and its pieces, with every range at its level of its ladder.
    fn cost(&self, s: usize, levels: &[usize]) -> (u64, u64) {
        let (mut bits, mut pieces) = (0, 0);
        for part in &self.specs[s].1 {
            let (mut entries, mut blocks) = (64u64, 1u64);
            for axis in part {
                let (e, b) = match *axis {
                    PlainAxis::Fixed(a) if a.pad == Pad::Only => (1, 1),
                    PlainAxis::Fixed(a) => cut_cost(a.vars, a.live, a.pad == Pad::Repeat),
                    PlainAxis::Zero { vars, range } => cut_cost(vars, self.extent(range, levels), false),
                    PlainAxis::Repeat { vars, range } => cut_cost(vars, self.extent(range, levels), true),
                };
                entries *= e;
                blocks *= b;
            }
            bits += entries;
            pieces += blocks;
        }
        (bits, pieces)
    }

    /// The level of each range: the coarsest cuts under which the committed table is no larger
    /// than the exact extents make it. Every range starts at its coarsest cut; while the table is
    /// too large, the range goes one cut finer whose step frees the most bits for each piece it
    /// adds (the first of those that tie).
    fn settle(&self) -> Vec<usize> {
        let segments = 0..self.specs.len();
        let mut owner = vec![0; self.ladders.len()];
        for (s, (_, parts)) in self.specs.iter().enumerate() {
            for axis in parts.iter().flatten() {
                if let PlainAxis::Zero { range, .. } | PlainAxis::Repeat { range, .. } = *axis {
                    owner[range] = s;
                }
            }
        }
        let finest = vec![0; self.ladders.len()];
        let exact: u64 = segments.clone().map(|s| self.cost(s, &finest).0).sum();
        let room = 1u64 << (exact.max(1).next_power_of_two().trailing_zeros() as usize).max(MIN_TABLE_VARS);
        let mut levels: Vec<usize> = self.ladders.iter().map(|l| l.len() - 1).collect();
        let mut bits: u64 = segments.map(|s| self.cost(s, &levels).0).sum();
        while bits > room {
            let mut best: Option<(usize, u64, u64)> = None;
            for range in 0..levels.len() {
                if levels[range] == 0 {
                    continue;
                }
                let (b0, p0) = self.cost(owner[range], &levels);
                levels[range] -= 1;
                let (b1, p1) = self.cost(owner[range], &levels);
                levels[range] += 1;
                let (freed, added) = (b0 - b1, p1 - p0);
                if best.is_none_or(|(_, f, a)| u128::from(freed) * u128::from(a) > u128::from(f) * u128::from(added)) {
                    best = Some((range, freed, added));
                }
            }
            let Some((range, freed, _)) = best else { break };
            levels[range] -= 1;
            bits -= freed;
        }
        levels
    }

    /// The layout with every range cut at its level.
    fn layout(&self, levels: &[usize]) -> Result<Layout, SemVmError> {
        let cut = |vars: usize, extent: usize, repeat: bool| match (extent == 1 << vars, repeat) {
            (true, _) => Axis::whole(vars),
            (false, true) => Axis::repeat(vars, extent),
            (false, false) => Axis::zero(vars, extent),
        };
        let axis = |a: &PlainAxis| match *a {
            PlainAxis::Fixed(a) => a,
            PlainAxis::Zero { vars, range } => cut(vars, self.extent(range, levels), false),
            PlainAxis::Repeat { vars, range } => cut(vars, self.extent(range, levels), true),
        };
        let specs: Vec<Vec<Vec<Axis>>> = self.specs.iter().map(|(_, parts)| parts.iter().map(|p| p.iter().map(axis).collect()).collect()).collect();
        let parts: Vec<Vec<&[Axis]>> = specs.iter().map(|p| p.iter().map(Vec::as_slice).collect()).collect();
        let refs: Vec<(&str, &[&[Axis]])> = self.specs.iter().zip(&parts).map(|((n, _), p)| (n.as_str(), p.as_slice())).collect();
        Layout::tiled_parts(&refs).map_err(|e| SemVmError::Layout(format!("{e:?}")))
    }
}

impl FieldBlock {
    fn block_words(&self) -> usize {
        self.system.num_slots() * SLOT_WORD_STRIDE
    }

    /// What the plain table commits of a lane when its ranges are cut with at most `digits`
    /// binary digits: the words `0 .. .0` and the limbs of the slots `0 .. .1`. A word inside a
    /// cut that nothing names is committed and unconstrained, as every unnamed word of a lane
    /// without a field block is.
    pub fn committed_ranges(&self, digits: usize) -> (usize, usize) {
        (cut_extent(self.body_words, self.slot_base, digits), cut_extent(self.live_slots, self.system.num_slots(), digits))
    }
}

/// A Twist port of a region (Lean `TwistPort`, with where its cells lie): one mutable memory of
/// `2^log_k` 64-bit words, zero at the start of a proof, whose cycle table is the region's own
/// lane table. Cycle `s + S j` is the cell at words `base + 4 s ..` of lane `j`, `S = 2^slot_vars`
/// the accesses of a lane in program order, lanes in the table's row order
/// ([`dsig_slab::twist::TwistLaneCo`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemTwistPort {
    pub port: usize,
    /// One-hot digit widths of the Twist address, low first: one bit more than the memory's
    /// address, the top bit the null flag of a disabled access.
    pub digits: Vec<usize>,
    /// First word of the port's block of cells in a lane, a multiple of the block's size.
    pub base: usize,
    pub slot_vars: usize,
    /// The one-address parameters of the digits (at one cycle variable).
    params: dsig_twist::TwistParams,
}

impl SemTwistPort {
    /// The memory has `2^log_k` words.
    pub fn log_k(&self) -> usize {
        self.params.log_k - 1
    }

    /// The lane words of the port's cells.
    pub fn cells(&self) -> core::ops::Range<usize> {
        self.base..self.base + (LANE_CELL_WORDS << self.slot_vars)
    }

    /// The `oh` word of an access at Twist address `address`.
    fn oh(&self, address: u32) -> u64 {
        lane_oh_word(&self.params, address)
    }

    /// The `oh` word of a disabled access: the null address, memory address zero.
    fn null_oh(&self) -> u64 {
        self.oh(1 << self.log_k())
    }
}

/// The Twist ports of a region, read off its effects, with the shape Lean's `twistWF` states:
/// every read of an access is followed by the write of its cell before any other Twist effect,
/// and a port's cells are `base + 4 s`, `s = 0 .. S`, in program order, `S` a power of two at
/// least 2 and `base` a multiple of `4 S`. A region whose Twist effects have another shape is
/// refused: the port's coprocessor reads the cells as one cycle table in that order.
fn load_twist_ports(effects: &[SemEffect], wc: usize, name: &str) -> Result<Vec<SemTwistPort>, SemVmError> {
    let bad = |what: String| SemVmError::InvalidProgram(format!("region '{name}': {what}"));
    let mut open: Option<usize> = None;
    let mut by_port: BTreeMap<usize, (&[usize], Vec<usize>)> = BTreeMap::new();
    for e in effects {
        match e {
            SemEffect::TwistRd { port, digits, cell, .. } => {
                if open.is_some() {
                    return Err(bad("a Twist read before the write of the access before it".into()));
                }
                if !cell.is_multiple_of(LANE_CELL_WORDS) || cell + LANE_CELL_WORDS > wc {
                    return Err(bad("a Twist cell not aligned inside the lane".into()));
                }
                let entry = by_port.entry(*port).or_insert_with(|| (digits.as_slice(), Vec::new()));
                if entry.0 != digits.as_slice() {
                    return Err(bad(format!("Twist port {port} with two digit splits")));
                }
                entry.1.push(*cell);
                open = Some(*cell);
            }
            SemEffect::TwistWr { cell, .. } => {
                if open.take() != Some(*cell) {
                    return Err(bad("a Twist write that does not follow the read of its cell".into()));
                }
            }
            _ => {}
        }
    }
    if open.is_some() {
        return Err(bad("a Twist read without its write".into()));
    }
    let mut ports: Vec<SemTwistPort> = Vec::with_capacity(by_port.len());
    for (port, (digits, cells)) in by_port {
        let params = lane_params(digits, 1).map_err(|e| bad(format!("Twist port {port}: {e:?}")))?;
        let slots = cells.len();
        let aligned = slots >= 2
            && slots.is_power_of_two()
            && cells[0].is_multiple_of(LANE_CELL_WORDS * slots)
            && cells.iter().enumerate().all(|(s, &c)| c == cells[0] + LANE_CELL_WORDS * s);
        if !aligned {
            return Err(bad(format!("Twist port {port}: its cells are not one aligned block in program order")));
        }
        let tp = SemTwistPort { port, digits: digits.to_vec(), base: cells[0], slot_vars: slots.trailing_zeros() as usize, params };
        if ports.iter().any(|o| o.cells().start < tp.cells().end && tp.cells().start < o.cells().end) {
            return Err(bad(format!("Twist port {port}: its cells overlap another port's")));
        }
        ports.push(tp);
    }
    Ok(ports)
}

#[cfg(test)]
mod twist_port_shape_tests {
    use super::*;

    fn rd(port: usize, digits: &[usize], cell: usize) -> SemEffect {
        SemEffect::TwistRd { port, digits: digits.to_vec(), cell, en_word: 0, addr_word: 1 }
    }
    fn wr(cell: usize) -> SemEffect {
        SemEffect::TwistWr { cell, val_word: 2 }
    }
    /// The accesses `(port, cell)` in order, each a read followed by its write.
    fn accesses(cells: &[(usize, usize)]) -> Vec<SemEffect> {
        cells.iter().flat_map(|&(p, c)| [rd(p, &[3, 2], c), wr(c)]).collect()
    }

    /// The loader accepts the shape Lean's `twistWF` states and names each port's block.
    #[test]
    fn a_well_formed_region_gives_its_ports() {
        let mul = SemEffect::Mul(WordMulBinding { a_word: 0, b_word: 1, lo_word: 2, hi_word: 3 });
        let mut effects = accesses(&[(7, 16), (0, 8), (7, 20), (0, 12), (7, 24), (7, 28)]);
        // Another effect between an access's read and its write is the computation of the value.
        effects.insert(1, mul);
        let ports = load_twist_ports(&effects, 32, "r").unwrap();
        assert_eq!(ports.len(), 2);
        assert_eq!((ports[0].port, ports[0].base, ports[0].slot_vars, ports[0].log_k()), (0, 8, 1, 4));
        assert_eq!((ports[1].port, ports[1].base, ports[1].slot_vars), (7, 16, 2));
        assert_eq!(ports[1].cells(), 16..32);
        // The null address has digit 0 zero and digit 1 (two bits, indicators at bits 7..10) at 2.
        assert_eq!(ports[0].null_oh(), 1 << 8);
        assert!(load_twist_ports(&[], 32, "r").unwrap().is_empty());
    }

    /// Every other shape is refused: the port's coprocessor would read the cells as another
    /// cycle table than the one the region's accesses make.
    #[test]
    fn other_shapes_are_refused() {
        let refused = |effects: Vec<SemEffect>, what: &str| assert!(load_twist_ports(&effects, 32, "r").is_err(), "{what}");
        refused(vec![rd(0, &[3, 2], 8), wr(8), rd(0, &[3, 2], 12)], "a read without its write");
        refused(vec![rd(0, &[3, 2], 8), rd(0, &[3, 2], 12), wr(8), wr(12)], "two reads before a write");
        refused(vec![rd(0, &[3, 2], 8), wr(12), rd(0, &[3, 2], 12), wr(8)], "a write of another cell");
        refused(vec![wr(8)], "a write without a read");
        refused(accesses(&[(0, 8)]), "one cell");
        refused(accesses(&[(0, 0), (0, 4), (0, 8)]), "three cells");
        refused(accesses(&[(0, 4), (0, 8)]), "a block not aligned to its size");
        refused(accesses(&[(0, 8), (0, 16)]), "cells that are not consecutive");
        refused(accesses(&[(0, 12), (0, 8)]), "cells out of program order");
        refused(accesses(&[(0, 9), (0, 13)]), "a cell not aligned to four words");
        refused(accesses(&[(0, 24), (0, 28), (0, 32), (0, 36)]), "a cell past the lane");
        refused(accesses(&[(0, 8), (0, 12), (1, 8), (1, 12)]), "two ports on the same cells");
        refused(vec![rd(0, &[3, 2], 8), wr(8), rd(0, &[5], 12), wr(12)], "two digit splits of one port");
        refused(vec![rd(0, &[4, 1], 8), wr(8), rd(0, &[4, 1], 12), wr(12)], "a one-bit digit");
        refused(vec![rd(0, &[6, 2], 8), wr(8), rd(0, &[6, 2], 12), wr(12)], "indicators past one word");
    }
}

/// One compiled straight-line 64-bit word region inside a [`SemVmProgram`] book.
#[derive(Clone, Debug)]
pub struct SemRegion {
    pub region_id: u64,
    pub name: String,
    pub cost: u64,
    pub system: WordSystem,
    /// The witness schedule, staged at the effects ([`CompiledWordWitness::compile_staged`]).
    pub jit: CompiledWordWitness,
    pub en_word: usize,
    pub region_id_word: usize,
    pub arg0_word: usize,
    pub arg1_word: usize,
    pub fuel_in_word: usize,
    pub ret0_word: usize,
    pub fuel_out_word: usize,
    pub status_word: usize,
    /// The record: `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)` and the carried
    /// inputs (Lean `CompiledSemRegion.record`).
    pub record: Vec<usize>,
    pub effects: Vec<SemEffect>,
    /// The ports by kind, as Lean emits them (`CompiledSemRegion.lookupExecPorts`, `adjPorts`,
    /// `arenaPorts`, `lookupHashPorts`, `alignedPorts`): exec ports read the callee's record
    /// (through a pointer, or in the next lane for an adjacent one), arena ports a pair record
    /// `(cell; fst, snd)`, hash ports a sponge instance `(in[0..8]; out[0..4])` through a pointer,
    /// aligned ports a companion entry in the same lane. Lean proves they are the effects' words
    /// (`SemReg.compile_ports_sound`, `SemVmRefine.book_sound`); Rust checks their shape.
    pub exec_ports: Vec<LinkPort>,
    pub adj_ports: Vec<LinkPort>,
    /// The static reads' ports, in the order of their [`SemEffect::Look`] effects (Lean
    /// `CompiledSemRegion.staticPorts`).
    pub static_ports: Vec<LinkPort>,
    pub arena_ports: Vec<LinkPort>,
    pub hash_ports: Vec<LinkPort>,
    pub aligned_ports: Vec<LinkPort>,
    /// The book's hash kind (for aligned hashes, which a lane performs itself).
    pub hash_kind: HashSpongeKind,
    pub muls: Vec<WordMulBinding>,
    /// The field system, when the region computes in `GF(2^320)`.
    pub field: Option<FieldBlock>,
    /// The Twist ports, in order of port id ([`load_twist_ports`]).
    pub twist_ports: Vec<SemTwistPort>,
    /// Word indices fed as inputs to `jit.eval_batch`: `[en, arg0, arg1, fuel_in]`, the carried
    /// inputs, then every effect's oracle words in program order.
    jit_inputs: Vec<usize>,
    /// Each effect's oracle outputs are a contiguous slice of jit_inputs.
    oracle_offsets: Vec<usize>,
    /// Absolute end of the execution-only prefix of each JIT stage.
    execution_ends: Vec<usize>,
    /// The `en = 0` padding lane's inputs.
    pad_jit_inputs: Vec<u64>,
}

impl SemRegion {
    /// The carried inputs' words (the record past its eight).
    pub fn carry_words(&self) -> &[usize] {
        &self.record[8..]
    }

    /// The Twist port `port` of this region.
    fn twist_port(&self, port: usize) -> Result<&SemTwistPort, SemVmError> {
        self.twist_ports.iter().find(|p| p.port == port).ok_or(SemVmError::Codec)
    }

    /// The Twist port whose block holds the cell at word `cell`.
    fn twist_port_of_cell(&self, cell: usize) -> Result<&SemTwistPort, SemVmError> {
        self.twist_ports.iter().find(|p| p.cells().contains(&cell)).ok_or(SemVmError::Codec)
    }

    /// Run one lane on inputs `(en, arg0, arg1, fuel_in, carry..)`: solve the rows stage by stage,
    /// and between stages perform each effect whose enable has bit 0 set with `perform` (a
    /// multiplication always), giving every other effect its disabled values. Returns the lane's
    /// words.
    fn run_lane(
        &self,
        inputs: &[u64],
        mut perform: impl FnMut(&SemEffect, &[u64]) -> Result<Vec<u64>, SemVmError>,
    ) -> Result<Vec<u64>, SemVmError> {
        let mut words = self.lane_start(inputs);
        let mut stage = 0;
        while let Some(call) = self.lane_advance::<false>(&mut words, &mut stage, &mut perform)? {
            let vals = perform(&self.effects[call], &words)?;
            self.lane_resume(&mut words, &mut stage, &vals);
        }
        Ok(words)
    }

    /// A lane's words before its first stage: its inputs `(en, arg0, arg1, fuel_in, carry..)`.
    fn lane_start(&self, inputs: &[u64]) -> Vec<u64> {
        debug_assert_eq!(inputs.len(), 4 + self.carry_words().len());
        let mut words = vec![0u64; self.system.word_count];
        let ins = [self.en_word, self.arg0_word, self.arg1_word, self.fuel_in_word].into_iter().chain(self.carry_words().iter().copied());
        for (w, &v) in ins.zip(inputs) {
            words[w] = v;
        }
        words
    }

    /// Solve a flat memory-only lane against an immutable image. Preserve
    /// the native allocator's alignment and copy only the appended suffix.
    /// Like the unrestricted interpreter this constructs witness values.
    /// The surrounding relation decides which replies are admissible.
    pub fn arena_lane(&self, args: [u64; 2], image: &[u64]) -> Result<Vec<u64>, SemVmError> {
        let bad = || SemVmError::Execution("expected a flat Arena lane".into());
        if !self.carry_words().is_empty() || image.len() % 2 != 0
            || self.effects.iter().any(|e| !matches!(e, SemEffect::Read(_) | SemEffect::Alloc { .. }))
        {
            return Err(bad());
        }
        let mut words = self.lane_start(&[u64::MAX, args[0], args[1], self.cost]);
        let mut tail = Vec::<[u64; 2]>::new();
        let start = image.len() / 2;
        let mut stage = 0;
        self.lane_advance::<false>(&mut words, &mut stage, &mut |effect, w| match effect {
            SemEffect::Read(p) => {
                let i = usize::try_from(w[p.addr_word]).map_err(|_| bad())?;
                if i < start {
                    Ok(image[2*i..2*i+2].to_vec())
                } else {
                    Ok(tail.get(i-start).ok_or_else(bad)?.to_vec())
                }
            }
            SemEffect::Alloc { cells, .. } => {
                if !(1..=2).contains(&cells.len()) {
                    return Err(bad());
                }
                let ptr = (start + tail.len()).next_multiple_of(cells.len());
                tail.resize(ptr - start, [0, 0]);
                tail.extend(cells.iter().map(|&[_, a, b]| [w[a], w[b]]));
                Ok(vec![ptr as u64])
            }
            _ => Err(bad()),
        })?;
        Ok(words)
    }

    /// Run a lane from `stage` (its rows not yet solved): solve each stage and perform its effect,
    /// field rows natively and every other enabled effect but a call with `perform`, until an
    /// enabled call is due (returns its effect index; the stage's rows are solved) or the lane
    /// ends (returns `None`).
    fn lane_advance<const EXECUTION_ONLY: bool>(
        &self,
        words: &mut [u64],
        stage: &mut usize,
        perform: &mut impl FnMut(&SemEffect, &[u64]) -> Result<Vec<u64>, SemVmError>,
    ) -> Result<Option<usize>, SemVmError> {
        loop {
            if EXECUTION_ONLY {
                self.jit.eval_prefix(*stage, self.execution_ends[*stage], words);
            } else {
                self.jit.eval_stage(*stage, words);
            }
            let Some(eff) = self.effects.get(*stage) else { return Ok(None) };
            if let SemEffect::Field { row, .. } = eff {
                let limbs = self.field_value(*row, words)?;
                self.lane_resume(words, stage, &limbs);
            } else if let SemEffect::HashAl { in_words, .. } = eff {
                // Gather all inputs before writing any outputs, including for an in-place permutation.
                if in_words.len() == 8 {
                    let digest = self.hash_kind.hash64(core::array::from_fn(|i| words[in_words[i]]));
                    self.lane_resume(words, stage, &digest);
                } else {
                    let mut state: KeccakState = core::array::from_fn(|i| words[in_words[i]]);
                    keccak_p(&mut state, self.hash_kind.rounds());
                    self.lane_resume(words, stage, &state);
                }
            } else if eff.en_word().is_none_or(|en| words[en] & 1 == 1) {
                if matches!(eff, SemEffect::Call(_)) {
                    return Ok(Some(*stage));
                }
                let vals = perform(eff, words)?;
                self.lane_resume(words, stage, &vals);
            } else {
                // The lane starts zeroed. compile_staged guarantees that each
                // oracle is a fresh input. Only a disabled call forwards fuel.
                if let SemEffect::Call(p) = eff {
                    words[p.fuel_out_word] = words[p.fuel_in_word];
                }
                *stage += 1;
            }
        }
    }

    /// Write the oracle values of the effect at `stage` and move to the next stage.
    fn lane_resume(&self, words: &mut [u64], stage: &mut usize, vals: &[u64]) {
        let outputs = &self.jit_inputs[self.oracle_offsets[*stage]..self.oracle_offsets[*stage + 1]];
        debug_assert_eq!(outputs.len(), vals.len());
        for (&w, &v) in outputs.iter().zip(vals) {
            words[w] = v;
        }
        *stage += 1;
    }

    /// The limbs of field row `row` at a lane whose output slot is still zero: `A * B + C`.
    fn field_value(&self, row: usize, words: &[u64]) -> Result<[u64; SLOT_LIMBS], SemVmError> {
        let fb = self.field.as_ref().ok_or(SemVmError::Codec)?;
        let blk = &words[fb.slot_base..fb.slot_base + fb.block_words()];
        let [a, b, c] = fb.system.eval_row_with(row, |s| BinExtSystem::read_slot::<BinExt>(blk, s));
        Ok(((a * b) ^ c).0.map(|l| l.0))
    }

    /// A lane's inputs to `jit.eval_batch`.
    fn lane_inputs(&self, words: &[u64]) -> Vec<u64> {
        self.jit_inputs.iter().map(|&w| words[w]).collect()
    }

    /// The inputs of a disabled lane (`en = 0`) on `(arg0, arg1, fuel_in)` and zero carried
    /// inputs: every effect but a multiplication or an aligned hash takes its disabled values, and
    /// the lane satisfies the region's rows. On zeros it is the padding lane.
    pub fn disabled_lane_inputs(&self, arg0: u64, arg1: u64, fuel_in: u64) -> Result<Vec<u64>, SemVmError> {
        let mut inputs = vec![0, arg0, arg1, fuel_in];
        inputs.resize(4 + self.carry_words().len(), 0);
        let words = self.run_lane(&inputs, |eff, words| match eff {
            SemEffect::Mul(m) => {
                let p = mul_u64_to_u128(words[m.a_word], words[m.b_word]);
                Ok(vec![p as u64, (p >> 64) as u64])
            }
            // A disabled access reads zero at the null address and writes nothing.
            SemEffect::TwistRd { port, en_word, .. } if words[*en_word] & 1 == 0 => Ok(vec![0, self.twist_port(*port)?.null_oh()]),
            SemEffect::TwistWr { cell, .. } if words[cell + LANE_CELL_T] >> 63 == 1 => Ok(Vec::new()),
            _ => Err(SemVmError::InvalidProgram("an effect of a disabled lane is enabled".into())),
        })?;
        if !self.system.eval_check(&words) {
            return Err(SemVmError::InvalidProgram(format!("region '{}': a disabled lane failed its WordSystem", self.name)));
        }
        Ok(self.lane_inputs(&words))
    }
}

// ------------------------------------------------------------------------------------------------
// Top-level `"entry"` settlement boundary `WordSystem`
// ------------------------------------------------------------------------------------------------

/// The entry circuit and its layout, all read from its Lean-emitted `SVE1` artifact
/// (`SemVmRegionsEmit.encodeSemEntry`): the root record's words, the root words, the optional
/// fuel envelope word, and its exec and arena ports.
#[derive(Clone, Debug)]
struct EntrySystem {
    sys: WordSystem,
    w_en: usize,
    w_region: usize,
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
    /// The root call's record words (the value words of Lean `entryExecPorts`,
    /// `SemVmState.stateEntryExecPorts`): the wiring copies them to the record words of lane 0
    /// of the entry region ([`SemVmProgram::wire_root_call`], Lean `SemVmLinks.Trace.RootCopy`).
    root_record: Vec<usize>,
    /// `ArenaHashPtr`: the root's hash record, cells `ret0` and `ret0 ^ 1`, read when
    /// `status = 0` (Lean `entryArenaPorts`, `entry_ports_sound`). A state entry: the return cell,
    /// the two cells of `post_root`'s record and one cons cell per output word, all read when
    /// `status = 0` (Lean `SemVmState.stateEntryArenaPorts`, `stateEntry_reads`).
    /// A root-bound entry: the two cells of `pre_root`'s record at `arg0`, read whatever the
    /// status, then `post_root`'s (Lean `SemVmRootBound.rootBoundArenaPorts`, `rootBound_reads`).
    arena_ports: Vec<LinkPort>,
    /// A state entry's further words; `None` under the other entries.
    state: Option<StateEntryWords>,
    /// Whether the entry reads `pre_root` as the hash record at `arg0`.
    opens_pre_root: bool,
}

/// The words a state entry has beyond the pinned layout (Lean `SemVmState`: `sArg`, `sRootPtr`,
/// `sSpine`, `sOut`).
#[derive(Clone, Debug)]
struct StateEntryWords {
    /// The public argument words, carried by the root call after `pre_root`.
    w_args: Vec<usize>,
    /// The pointer to `post_root`'s hash record: the first word of the return cell.
    w_root_ptr: usize,
    /// The pointers to the output list's cons cells, one more than the outputs: the first is the
    /// second word of the return cell, each next one the second word of the cell before.
    w_spine: Vec<usize>,
    /// The public output words: the first word of each cons cell.
    w_outs: Vec<usize>,
}

impl EntrySystem {
    /// The words of the root call's record: eight, and under a state entry `pre_root` and the
    /// public arguments as carried inputs.
    fn record_words(&self) -> usize {
        self.root_record.len()
    }
}

/// Decode an `SVE1` entry artifact for `(root_mode, oblivious)`, checking only its shape.
fn decode_entry(bytes: &[u8], root_mode: StateRootMode, oblivious: bool) -> Result<EntrySystem, SemVmError> {
    let mut rd = ByteReader { b: bytes, pos: 0 };
    if rd.take(4)? != SEM_ENTRY_MAGIC || rd.u32()? != 1 {
        return Err(SemVmError::Codec);
    }
    let rm = match rd.u8()? {
        0 => StateRootMode::RetWord,
        1 => StateRootMode::ArenaHashPtr,
        _ => return Err(SemVmError::Codec),
    };
    let obl = match rd.u8()? {
        0 => false,
        1 => true,
        _ => return Err(SemVmError::Codec),
    };
    if rm != root_mode || obl != oblivious {
        return Err(SemVmError::InvalidProgram("entry artifact of another mode".into()));
    }
    decode_entry_layout(rd, oblivious)
}

/// The fields `SVE1` and `SVE3` share, to the end of the artifact: the circuit, the record and
/// root words, the fuel envelope word, the exec port and the arena ports.
fn decode_entry_layout(mut rd: ByteReader<'_>, oblivious: bool) -> Result<EntrySystem, SemVmError> {
    let sys = WordSystem::from_lean_wprg_bytes(rd.bytes()?)
        .map_err(|e| SemVmError::InvalidProgram(format!("entry WPRG: {e:?}")))?;
    let wc = sys.word_count;
    let [w_en, w_region, w_arg0, w_arg1, w_fuel_in, w_ret0, w_fuel_out, w_status] = rd.words::<8>(wc)?;
    let w_pre_root = rd.words::<4>(wc)?;
    let w_post_root = rd.words::<4>(wc)?;
    let w_settled_root = rd.words::<4>(wc)?;
    let w_fuel_envelope = match rd.u8()? {
        0 => None,
        1 => Some(rd.word(wc)?),
        _ => return Err(SemVmError::Codec),
    };
    let mut exec_ports = rd.ports(wc)?;
    check_ports(&exec_ports, false, 8, "entry", "exec")?;
    let arena_ports = rd.ports(wc)?;
    check_ports(&arena_ports, true, 2, "entry", "arena")?;
    if rd.pos != rd.b.len() || exec_ports.len() != 1 || exec_ports[0].en_word != w_en || w_fuel_envelope.is_some() != oblivious {
        return Err(SemVmError::Codec);
    }
    let root_record = exec_ports.swap_remove(0).val_words;
    Ok(EntrySystem {
        sys,
        w_en,
        w_region,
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
        root_record,
        arena_ports,
        state: None,
        opens_pre_root: false,
    })
}

/// Magic of a Lean-emitted root-bound entry (`SemVmRootBound.encodeRootBoundEntry`).
pub const SEM_ROOT_ENTRY_MAGIC: [u8; 4] = *b"SVE3";

/// Magic of a Lean-emitted root-bound book (`SemVmRootBound.encodeRootBoundBook`): an `SVB7` book
/// and its two root-bound entries (plain, oblivious).
pub const SEM_ROOT_BOOK_MAGIC: [u8; 4] = *b"SVR1";

/// Decode an `SVE3` root-bound entry artifact, checking only its shape: the arena ports are the
/// two cells of `pre_root`'s record, the first at `arg0` and both enabled by `en`, then the two of
/// `post_root`'s, the first at `ret0`.
fn decode_root_bound_entry(bytes: &[u8], oblivious: bool) -> Result<EntrySystem, SemVmError> {
    let mut rd = ByteReader { b: bytes, pos: 0 };
    if rd.take(4)? != SEM_ROOT_ENTRY_MAGIC || rd.u32()? != 1 {
        return Err(SemVmError::Codec);
    }
    if rd.u8()? != u8::from(oblivious) {
        return Err(SemVmError::InvalidProgram("root-bound entry artifact of another mode".into()));
    }
    let mut entry = decode_entry_layout(rd, oblivious)?;
    let (pre, post) = (entry.w_pre_root, entry.w_post_root);
    let shape_ok = match entry.arena_ports.as_slice() {
        [a, b, c, d] => {
            (a.en_word, b.en_word, a.addr_word, c.addr_word) == (entry.w_en, entry.w_en, Some(entry.w_arg0), Some(entry.w_ret0))
                && [a, b, c, d].iter().zip([&pre[..2], &pre[2..], &post[..2], &post[2..]]).all(|(p, vals)| p.val_words == vals)
        }
        _ => false,
    };
    if !shape_ok {
        return Err(SemVmError::Codec);
    }
    entry.opens_pre_root = true;
    Ok(entry)
}

/// Magic of a Lean-emitted state entry (`SemVmState.encodeStateEntry`).
pub const SEM_STATE_ENTRY_MAGIC: [u8; 4] = *b"SVE2";

/// Magic of a Lean-emitted state book (`SemVmState.encodeStateBook`): an `SVB7` book and its two
/// state entries (plain, oblivious).
pub const SEM_STATE_BOOK_MAGIC: [u8; 4] = *b"SVS1";

/// Decode an `SVE2` state entry artifact, checking only its shape: the root call's record is the
/// eight record words, `pre_root` and the argument words in that order; the arena ports are the
/// return cell, the two cells of `post_root`'s record and one cons cell per output word.
fn decode_state_entry(bytes: &[u8], oblivious: bool) -> Result<EntrySystem, SemVmError> {
    let mut rd = ByteReader { b: bytes, pos: 0 };
    if rd.take(4)? != SEM_STATE_ENTRY_MAGIC || rd.u32()? != 1 {
        return Err(SemVmError::Codec);
    }
    if rd.u8()? != u8::from(oblivious) {
        return Err(SemVmError::InvalidProgram("state entry artifact of another mode".into()));
    }
    let sys = WordSystem::from_lean_wprg_bytes(rd.bytes()?)
        .map_err(|e| SemVmError::InvalidProgram(format!("state entry WPRG: {e:?}")))?;
    let wc = sys.word_count;
    let record = rd.words::<8>(wc)?;
    let [w_en, w_region, w_arg0, w_arg1, w_fuel_in, w_ret0, w_fuel_out, w_status] = record;
    let w_pre_root = rd.words::<4>(wc)?;
    let w_post_root = rd.words::<4>(wc)?;
    let w_settled_root = rd.words::<4>(wc)?;
    let w_fuel_envelope = match rd.u8()? {
        0 => None,
        1 => Some(rd.word(wc)?),
        _ => return Err(SemVmError::Codec),
    };
    let word_list = |rd: &mut ByteReader<'_>| -> Result<Vec<usize>, SemVmError> {
        let n = rd.u32()?;
        (0..n).map(|_| rd.word(wc)).collect()
    };
    let w_args = word_list(&mut rd)?;
    let w_root_ptr = rd.word(wc)?;
    let w_spine = word_list(&mut rd)?;
    let w_outs = word_list(&mut rd)?;
    let mut exec_ports = rd.ports(wc)?;
    check_ports(&exec_ports, false, 12 + w_args.len(), "state entry", "exec")?;
    let arena_ports = rd.ports(wc)?;
    check_ports(&arena_ports, true, 2, "state entry", "arena")?;
    let carried: Vec<usize> = record.iter().chain(&w_pre_root).chain(&w_args).copied().collect();
    let cell = |addr: usize, fst: usize, snd: usize| (Some(addr), vec![fst, snd]);
    let mut reads = vec![cell(w_ret0, w_root_ptr, *w_spine.first().ok_or(SemVmError::Codec)?)];
    reads.push(cell(w_root_ptr, w_post_root[0], w_post_root[1]));
    // The second cell of `post_root`'s record is addressed by a word the rows hold to
    // `root_ptr ^ 1`; its address word is read from the port.
    let root1 = arena_ports.get(2).and_then(|p| p.addr_word).ok_or(SemVmError::Codec)?;
    reads.push(cell(root1, w_post_root[2], w_post_root[3]));
    for (j, &out) in w_outs.iter().enumerate() {
        reads.push(cell(w_spine[j], out, *w_spine.get(j + 1).ok_or(SemVmError::Codec)?));
    }
    if rd.pos != bytes.len()
        || exec_ports.len() != 1
        || exec_ports[0].en_word != w_en
        || exec_ports[0].val_words != carried
        || w_fuel_envelope.is_some() != oblivious
        || w_spine.len() != w_outs.len() + 1
        || arena_ports.len() != reads.len()
        || arena_ports.iter().zip(&reads).any(|(p, r)| (p.addr_word, &p.val_words) != (r.0, &r.1))
    {
        return Err(SemVmError::Codec);
    }
    Ok(EntrySystem {
        sys,
        w_en,
        w_region,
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
        root_record: exec_ports.swap_remove(0).val_words,
        arena_ports,
        state: Some(StateEntryWords { w_args, w_root_ptr, w_spine, w_outs }),
        opens_pre_root: false,
    })
}

/// Load the pinned Lean-authored top-level `"entry"` settlement circuit and layout
/// (`PanZk.Zkvm.SemVmRegionsEmit.entryCircuit`) for `(root_mode, oblivious)`.
fn load_entry_system(root_mode: StateRootMode, oblivious: bool) -> &'static EntrySystem {
    static CACHE: [OnceLock<EntrySystem>; 4] = [OnceLock::new(), OnceLock::new(), OnceLock::new(), OnceLock::new()];
    let (k, bytes, sha, label) = match (root_mode, oblivious) {
        (StateRootMode::RetWord, false) => (0, ENTRY_RETWORD_PLAIN_SEMENTRY, ENTRY_RETWORD_PLAIN_SHA256, "entry_retword_plain"),
        (StateRootMode::RetWord, true) => {
            (1, ENTRY_RETWORD_OBLIVIOUS_SEMENTRY, ENTRY_RETWORD_OBLIVIOUS_SHA256, "entry_retword_oblivious")
        }
        (StateRootMode::ArenaHashPtr, false) => {
            (2, ENTRY_ARENAHASH_PLAIN_SEMENTRY, ENTRY_ARENAHASH_PLAIN_SHA256, "entry_arenahash_plain")
        }
        (StateRootMode::ArenaHashPtr, true) => {
            (3, ENTRY_ARENAHASH_OBLIVIOUS_SEMENTRY, ENTRY_ARENAHASH_OBLIVIOUS_SHA256, "entry_arenahash_oblivious")
        }
    };
    CACHE[k]
        .get_or_init(|| {
            assert_eq!(sha256_hex(bytes), sha, "pinned Lean entry artifact '{label}' SHA-256 mismatch");
            decode_entry(bytes, root_mode, oblivious)
                .unwrap_or_else(|e| panic!("pinned Lean entry artifact '{label}' failed decode: {e:?}"))
        })
}

/// The entry's words for `stmt`. Under a state entry the pointer words are read from `arena` (the
/// return cell and the output list's cons cells, when the outcome is `Ok`), and the output words
/// are the statement's.
fn fill_entry_witness(
    entry: &EntrySystem,
    stmt: &SemVmStatement,
    post_root: [u64; 4],
    fuel_envelope: Option<u64>,
    arena: &[u64],
) -> Vec<u64> {
    let mut w = vec![0u64; entry.sys.word_count];
    w[entry.w_en] = u64::MAX;
    w[entry.w_region] = stmt.entry_region;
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
    if !entry.arena_ports.is_empty() {
        base_inputs.extend_from_slice(&entry.w_post_root);
    }
    if let Some(st) = &entry.state {
        for (&word, &v) in st.w_args.iter().zip(&stmt.args).chain(st.w_outs.iter().zip(&stmt.outs)) {
            w[word] = v;
        }
        if stmt.outcome == SemOutcome::Ok {
            let cell = |c: u64| -> [u64; 2] {
                usize::try_from(c).ok().and_then(|c| c.checked_mul(2)).and_then(|a| arena.get(a..a.checked_add(2)?)).map_or([0, 0], |s| [s[0], s[1]])
            };
            let [root_ptr, mut next] = cell(stmt.ret0);
            w[st.w_root_ptr] = root_ptr;
            for &word in &st.w_spine {
                w[word] = next;
                next = cell(next)[1];
            }
        }
        base_inputs.extend(st.w_args.iter().chain(&st.w_outs).chain(&st.w_spine).copied());
        base_inputs.push(st.w_root_ptr);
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

/// Public statement of a Semantic zkVM v2 execution (`∃ immutable_heap, BookSem ...`).
///
/// Under the pinned entries `pre_root` is a public revert fallback wired only into the entry
/// revert mux (`settled_root = if outcome == Ok { post_root } else { pre_root }`) and the book
/// never sees it. Under a state entry ([`SemVmProgram::state_abi`]) the root region receives
/// `pre_root` and `args` as carried inputs, and `outs` are the head of the list its return cell
/// names (zeros unless `outcome == Ok`): with a book whose root region opens `pre_root`, the
/// statement is a transition from a state `pre_root` commits to a state `settled_root` commits
/// (Lean `SemVmState.state_entry_contract`, `Turn`). Under a root-bound entry
/// ([`SemVmProgram::opens_pre_root`]) `pre_root` is the hash record at arena cell `arg0`, and a
/// completed run of a book that rehashes what it reads is that book's function of the hash DAG
/// under `pre_root` (Lean `SemVmRootBound.root_bound_trace_sound`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmStatement {
    pub entry_region: u64,
    pub arg0: u64,
    pub arg1: u64,
    pub fuel_limit: u64,
    /// The pre-state root: the revert fallback returned as `settled_root` when `outcome != Ok`,
    /// and under a state entry the first four carried inputs of the root call.
    pub pre_root: [u64; 4],
    pub ret0: u64,
    pub fuel_out: u64,
    pub outcome: SemOutcome,
    /// Entry-muxed application output root: `post_root` on `Ok`, `pre_root` on `OutOfFuel`/`Trap`.
    pub settled_root: [u64; 4],
    /// The public argument words after `arg0, arg1`: [`StateAbi::nargs`] of them under a state
    /// entry, none otherwise.
    pub args: Vec<u64>,
    /// The public output words: [`StateAbi::nouts`] of them under a state entry, none otherwise.
    pub outs: Vec<u64>,
}

impl SemVmStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(15 * 8);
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
        ]
        .into_iter()
        .chain(self.args.iter().copied())
        .chain(self.outs.iter().copied())
        {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }
}

/// Existential immutable arena geometry for a dynamic trace (every cell pointer names one
/// immutable pair record within a proof; allocation freshness is not enforced by the circuit —
/// `DRIFT_LEDGER` V2-8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaShape {
    /// `2^log_k` committed 64-bit arena words (`log_k >= 2`, even): `2^(log_k - 1)` pair cells,
    /// the entries of the arena link's indexed target.
    pub log_k: usize,
}

/// Public fuel quantization bucket ceiling for control-flow-oblivious ZK proofs.
///
/// In oblivious mode (a [`SemHidingPolicy::oblivious`] policy),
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

fn trace_capacity(log: usize) -> Result<usize, SemVmError> {
    u32::try_from(log).ok().and_then(|n| 1usize.checked_shl(n))
        .ok_or_else(|| SemVmError::InvalidStatement("trace capacity does not fit the host".into()))
}

fn trace_mul_slots(rows: impl Iterator<Item = (usize, Option<usize>)>) -> Result<usize, SemVmError> {
    let mut total = 0usize;
    for (width, active) in rows {
        let Some(log) = active else { continue };
        let lanes = trace_capacity(log)?;
        total = width.checked_mul(lanes).and_then(|n| total.checked_add(n))
            .ok_or_else(|| SemVmError::InvalidStatement("trace multiplication count does not fit the host".into()))?;
    }
    Ok(total)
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
            || program.regions.iter().any(|r| !r.arena_ports.is_empty());
        if needs_arena && self.arena.is_none() {
            return Err(SemVmError::InvalidStatement(
                "CondSClkEnvelope missing arena envelope for program with arena operations".into(),
            ));
        }
        let needs_hash = program.regions.iter().any(|r| !r.hash_ports.is_empty());
        if needs_hash && self.hash_log_instances.is_none() {
            return Err(SemVmError::InvalidStatement(
                "CondSClkEnvelope missing hash_log_instances envelope for program with hash operations".into(),
            ));
        }
        let total_muls = trace_mul_slots(program.regions.iter().zip(&self.region_lane_vars)
            .map(|(r, &lv)| (r.muls.len(), Some(lv))))?;
        let intmul_log_n = if total_muls == 0 {
            None
        } else {
            let padded = total_muls.checked_next_power_of_two()
                .ok_or_else(|| SemVmError::InvalidStatement("padded multiplication count does not fit the host".into()))?;
            Some((padded.trailing_zeros() as usize).max(2))
        };
        let shape = SemTraceShape {
            region_lane_vars: self.region_lane_vars.iter().map(|&lv| Some(lv)).collect(),
            arena: self.arena,
            hash_log_instances: self.hash_log_instances,
            intmul_log_n,
            outerlab_pad: false,
            tiles: None,
        };
        program.validate_shape(&shape, true)?;
        Ok(shape)
    }

    /// Check private dimensions and an explicit fuel ceiling, if present.
    /// Use [`Self::check_execution_fits_for`] to check the program-derived ceiling too.
    pub fn check_execution_fits(&self, exec: &SemExecution) -> Result<(), SemVmError> {
        self.check_fit(exec, self.fuel_bucket)
    }

    /// Check the private execution with the same explicit or derived fuel
    /// ceiling used by the oblivious prover. This does not verify a proof.
    pub fn check_execution_fits_for(
        &self,
        program: &SemVmProgram,
        exec: &SemExecution,
    ) -> Result<(), SemVmError> {
        if self.region_lane_vars.len() != program.regions.len() {
            return Err(SemVmError::InvalidStatement("CondSClkEnvelope region count mismatch".into()));
        }
        self.check_fit(exec, Some(self.resolved_fuel_bucket(program)))
    }

    fn check_fit(&self, exec: &SemExecution, bucket: Option<EnvelopeBucket>) -> Result<(), SemVmError> {
        let spent = exec.statement.fuel_limit.checked_sub(exec.statement.fuel_out).ok_or_else(|| {
            SemVmError::InvalidStatement("execution fuel_out exceeds fuel_limit".into())
        })?;
        if bucket.is_some_and(|b| spent > b.fuel_envelope) {
            return Err(SemVmError::InvalidStatement(
                "execution fuel spent exceeds EnvelopeBucket fuel_envelope".into(),
            ));
        }
        if self.region_lane_vars.is_empty() || self.region_lane_vars.iter().any(|&lv| lv > 24) {
            return Err(SemVmError::InvalidStatement("invalid CondSClkEnvelope region lanes".into()));
        }
        if self.arena.is_some_and(|a| !a.log_k.is_multiple_of(2) || a.log_k > 32)
            || self.hash_log_instances.is_some_and(|lh| lh >= usize::BITS as usize)
        {
            return Err(SemVmError::InvalidStatement("CondSClkEnvelope capacity overflow".into()));
        }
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
    /// Whether a minimal `12`-var zero pad segment was added to meet OuterLab71's `bit_vars >= 12` floor.
    pub outerlab_pad: bool,
    /// The exact counts in the transparent modes (`None` in the hiding mode, which publishes only
    /// the powers of two).
    pub tiles: Option<SemTileCounts>,
}

/// The exact counts behind a transparent shape's powers of two. Both sides cut the plain table's
/// segments by them ([`dsig_slab::Layout::tiled`]): the opening commits the live lanes, sponge
/// instances and arena words, and one padding instance per segment, not the padded table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemTileCounts {
    /// Activations of each region (`0` for an untaken one).
    pub activations: Vec<usize>,
    /// Words of the arena (`0` without one).
    pub arena_words: usize,
    /// Sponge hashes (`0` without a sponge table).
    pub hash_ops: usize,
}

impl SemTileCounts {
    /// The counts of a run.
    pub fn of(exec: &SemExecution) -> Self {
        SemTileCounts { activations: exec.activation_counts.clone(), arena_words: exec.arena_words.len(), hash_ops: exec.hash_ops.len() }
    }

    /// Whether `room` has as many of each.
    pub fn fits(&self, room: &Self) -> bool {
        self.activations.len() == room.activations.len()
            && self.activations.iter().zip(&room.activations).all(|(n, m)| n <= m)
            && self.arena_words <= room.arena_words
            && self.hash_ops <= room.hash_ops
    }
}

impl SemTraceShape {
    /// Canonical whole-word representation of the trace shape for header statement binding.
    fn write_statement_words(&self, out: &mut Vec<u8>) {
        let mut put = |w: u64| out.extend_from_slice(&w.to_le_bytes());
        put(self.region_lane_vars.len() as u64);
        for opt in &self.region_lane_vars {
            put(opt.map_or(u64::MAX, |lv| lv as u64));
        }
        put(self.arena.map_or(u64::MAX, |a| a.log_k as u64));
        put(self.hash_log_instances.map_or(u64::MAX, |lh| lh as u64));
        put(self.intmul_log_n.map_or(u64::MAX, |lm| lm as u64));
        put(u64::from(self.outerlab_pad));
        put(u64::from(self.tiles.is_some()));
        if let Some(c) = &self.tiles {
            for &n in c.activations.iter().chain([&c.arena_words, &c.hash_ops]) {
                put(n as u64);
            }
        }
    }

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
        out.push(u8::from(self.outerlab_pad));
        if let Some(c) = &self.tiles {
            for &n in c.activations.iter().chain([&c.arena_words, &c.hash_ops]) {
                out.extend_from_slice(&(n as u64).to_le_bytes());
            }
        }
    }

    /// Decode a shape; `tiled` for the transparent modes' shapes, which carry [`SemTileCounts`].
    fn read_from<'a>(bytes: &'a [u8], tiled: bool) -> Option<(Self, &'a [u8])> {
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
                let (&kb, rem2) = rest.split_first()?;
                rest = rem2;
                let log_k = kb as usize;
                if log_k < 2 || !log_k.is_multiple_of(2) || log_k > 32 {
                    return None;
                }
                Some(ArenaShape { log_k })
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
        let (&pad_b, mut rem) = rest.split_first()?;
        if pad_b > 1 {
            return None;
        }
        let tiles = if tiled {
            let mut next = || -> Option<usize> {
                let (b, r) = rem.split_at_checked(8)?;
                rem = r;
                usize::try_from(u64::from_le_bytes(b.try_into().ok()?)).ok()
            };
            let activations = (0..region_lane_vars.len()).map(|_| next()).collect::<Option<Vec<_>>>()?;
            let (arena_words, hash_ops) = (next()?, next()?);
            Some(SemTileCounts { activations, arena_words, hash_ops })
        } else {
            None
        };
        Some((
            Self {
                region_lane_vars,
                arena,
                hash_log_instances,
                intmul_log_n,
                outerlab_pad: pad_b != 0,
                tiles,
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

/// The opening of a hiding proof ([`SemVmProgram::zk_opening_shape`]).
#[derive(Clone, Debug, PartialEq)]
pub struct SemOpeningShape {
    pub params: BinPcsParams,
    /// The wholly uniform rows of the plan, of its `2^fold` rows.
    pub uniform_rows: usize,
    /// `log2` of the uniform words at the head of every other row.
    pub pad_bits: usize,
    /// The words the plan leaves to the table's pieces and the mask bank.
    pub caller_words: usize,
    /// The words of the table's pieces.
    pub data_words: usize,
    /// The words of the mask bank: five a slot, the claim batch's included.
    pub bank_words: usize,
    /// Whether stage-0 fibers are sent without the five symbols the final polynomial fixes.
    pub reduced_fibers: bool,
}

/// One run in the standard hiding schedule and its mask slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemMaskCost {
    pub family: &'static str,
    pub slots: usize,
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
    /// Write-once ADT arena words (cell `c` at `2c`, `2c + 1`).
    pub arena_words: Vec<u64>,
    /// The cells `(cell, [fst, snd])` read or written by enabled arena ports, one per port.
    pub arena_queries: Vec<(u64, [u64; 2])>,
    /// Verified 64-byte 1-block sponge hashes `(in_words, out_words)`.
    pub hash_ops: Vec<([u64; 8], [u64; 4])>,
}

/// A lane that has ended in a chain whose head is still running: it answered an adjacent call.
struct EndedLane {
    inputs: Vec<u64>,
    /// Only a region named as a static read source needs its completed records.
    record: Option<Box<[u64]>>,
    /// Its adjacent callee, among its region's pending lanes.
    next: Option<usize>,
    /// The row it was run as, when it made a static read (whose rows are relative to it).
    read_at: Option<usize>,
}

/// The heap and records of a native execution in progress.
struct ExecState {
    arena_words: Vec<u64>,
    arena_queries: Vec<(u64, [u64; 2])>,
    hash_ops: Vec<([u64; 8], [u64; 4])>,
    /// Per region, its table so far: the lanes of every finished chain (a lane, its adjacent
    /// callee, that one's, ...), one chain after another in the order their heads end, so that
    /// every adjacent call is answered by the next lane; the root's chain goes first
    /// ([`Self::lay_root_chain`]).
    region_lane_inputs: Vec<Vec<Vec<u64>>>,
    /// The records of those lanes, which a static read reads.
    region_records: Vec<Vec<Box<[u64]>>>,
    /// Per region, whether a row of its table is fixed: a lane of it made a static read (rows
    /// relative to its own), or a static read named a row of it.
    fixed_rows: Vec<bool>,
    /// Per region, the ended lanes of chains whose head is still running.
    pending: Vec<Vec<Option<EndedLane>>>,
    /// The memory of each Twist port `(region, port)` that an access has touched, zero before.
    twist_mem: BTreeMap<(usize, usize), Vec<u64>>,
    /// The records allocated so far.
    allocs: usize,
    /// The record of this number goes to this cell, past cells that nothing uses.
    seat: Option<(usize, usize)>,
}

impl ExecState {
    fn new(regions: usize, initial_arena: Vec<u64>, seat: Option<(usize, usize)>) -> Self {
        Self {
            arena_words: initial_arena,
            arena_queries: Vec::new(),
            hash_ops: Vec::new(),
            region_lane_inputs: vec![Vec::new(); regions],
            region_records: vec![Vec::new(); regions],
            fixed_rows: vec![false; regions],
            pending: (0..regions).map(|_| Vec::new()).collect(),
            twist_mem: BTreeMap::new(),
            allocs: 0,
            seat,
        }
    }

    /// Lay out a finished chain of region `k` from its head. A lane that made a static read ran
    /// as the row its chain was predicted to start at plus its depth; it must land there.
    fn lay_chain(&mut self, k: usize, head: EndedLane) -> Result<(), SemVmError> {
        let mut cur = Some(head);
        while let Some(l) = cur {
            if l.read_at.is_some_and(|r| r != self.region_lane_inputs[k].len()) {
                return Err(SemVmError::Execution(format!(
                    "a lane of region {k} made a static read as row {} and was laid out at row {}",
                    l.read_at.unwrap_or(0),
                    self.region_lane_inputs[k].len()
                )));
            }
            self.fixed_rows[k] |= l.read_at.is_some();
            self.region_lane_inputs[k].push(l.inputs);
            if let Some(record) = l.record {
                self.region_records[k].push(record);
            }
            cur = l.next.map(|i| self.pending[k][i].take().expect("a lane is in one chain"));
        }
        Ok(())
    }

    /// Lay out the root's chain at the start of the entry region `k`'s table, so that lane 0 is
    /// the root (the wiring copies the entry's record there: `SemVmProgram::wire_root_call`).
    /// The root ran as row 0 and each lane of its chain as its depth. Chains of `k` that ended
    /// before the root move up by the root chain's length, which no row of them may notice.
    fn lay_root_chain(&mut self, k: usize, head: EndedLane) -> Result<(), SemVmError> {
        let mut lanes = Vec::new();
        let mut cur = Some(head);
        while let Some(l) = cur {
            if l.read_at.is_some_and(|r| r != lanes.len()) {
                return Err(SemVmError::Execution(format!(
                    "a lane of the root's chain made a static read as row {} and is laid out at row {}",
                    l.read_at.unwrap_or(0),
                    lanes.len()
                )));
            }
            cur = l.next.map(|i| self.pending[k][i].take().expect("a lane is in one chain"));
            lanes.push(l);
        }
        if self.fixed_rows[k] && !self.region_lane_inputs[k].is_empty() {
            return Err(SemVmError::Execution(format!(
                "the entry region {k} ran again inside the root's run at rows a static read fixed; the root's chain cannot go first"
            )));
        }
        self.region_lane_inputs[k].splice(0..0, lanes.iter_mut().map(|l| std::mem::take(&mut l.inputs)));
        self.region_records[k].splice(0..0, lanes.into_iter().filter_map(|l| l.record));
        Ok(())
    }

    /// The words of cell `cell`, recorded as an arena query.
    fn read_cell(&mut self, cell: u64) -> Result<[u64; 2], SemVmError> {
        let a = usize::try_from(cell)
            .ok()
            .and_then(|c| c.checked_mul(2))
            .filter(|&a| a.checked_add(2).is_some_and(|end| end <= self.arena_words.len()))
            .ok_or_else(|| SemVmError::Execution(format!("arena cell {cell} out of bounds ({} cells)", self.arena_words.len() / 2)))?;
        let v = [self.arena_words[a], self.arena_words[a + 1]];
        self.arena_queries.push((cell, v));
        Ok(v)
    }
}

/// A little-endian reader of Lean-emitted artifact bytes (`SVB3`, `SVE1`).
struct ByteReader<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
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
    /// A word index of a circuit of `wc` words.
    fn word(&mut self, wc: usize) -> Result<usize, SemVmError> {
        let w = self.u32()?;
        if w >= wc {
            return Err(SemVmError::Codec);
        }
        Ok(w)
    }
    fn words<const N: usize>(&mut self, wc: usize) -> Result<[usize; N], SemVmError> {
        let mut out = [0usize; N];
        for slot in &mut out {
            *slot = self.word(wc)?;
        }
        Ok(out)
    }
    fn bytes(&mut self) -> Result<&'a [u8], SemVmError> {
        let len = self.u32()?;
        self.take(len)
    }
    fn string(&mut self) -> Result<String, SemVmError> {
        let raw = self.bytes()?;
        String::from_utf8(raw.to_vec()).map_err(|_| SemVmError::Codec)
    }
    /// A port (Lean `Port`): `en`, a flag byte and the indexed coordinate, the looked-up words.
    fn port(&mut self, wc: usize) -> Result<LinkPort, SemVmError> {
        let en_word = self.word(wc)?;
        let addr_word = match self.u8()? {
            0 => None,
            1 => Some(self.word(wc)?),
            _ => return Err(SemVmError::Codec),
        };
        // A port's words may repeat (a carried constant), so their count is bounded by the bytes
        // left, not by the circuit's words.
        let n = self.u32()?;
        if n.saturating_mul(4) > self.b.len() - self.pos {
            return Err(SemVmError::Codec);
        }
        let val_words = (0..n).map(|_| self.word(wc)).collect::<Result<Vec<_>, _>>()?;
        Ok(LinkPort { en_word, addr_word, val_words })
    }
    fn ports(&mut self, wc: usize) -> Result<Vec<LinkPort>, SemVmError> {
        let n = self.u32()?;
        if n > wc {
            return Err(SemVmError::Codec);
        }
        (0..n).map(|_| self.port(wc)).collect()
    }
    /// A bitmap of `n` bits, least significant first; bits past `n` must be clear.
    fn bitmap(&mut self, n: usize) -> Result<Vec<bool>, SemVmError> {
        let raw = self.take(n.div_ceil(8))?;
        let bits: Vec<bool> = (0..raw.len() * 8).map(|i| raw[i / 8] >> (i % 8) & 1 == 1).collect();
        if bits[n..].contains(&true) {
            return Err(SemVmError::Codec);
        }
        Ok(bits[..n].to_vec())
    }
}

/// A region's word circuit as a book holds it (Lean `encodeRegionCircuit`), written out as the
/// `WPRG` v1 bytes it stands for: the zero constants the bitmap leaves out are put back.
fn region_circuit_wprg(b: &[u8]) -> Result<Vec<u8>, SemVmError> {
    let mut rd = ByteReader { b, pos: 0 };
    let mut hdr = [0usize; 7];
    for h in &mut hdr {
        *h = rd.u32()?;
    }
    let [_, _, _, _, n_and, n_mul, total] = hdr;
    let lins = n_and.checked_mul(3).and_then(|a| n_mul.checked_mul(4).and_then(|m| a.checked_add(m))).ok_or(SemVmError::Codec)?;
    if lins > b.len() {
        return Err(SemVmError::Codec);
    }
    let nonzero = rd.bitmap(lins)?;
    let mut out = Vec::with_capacity(36 + 12 * lins + 6 * total);
    out.extend_from_slice(b"WPRG");
    out.extend_from_slice(&1u32.to_le_bytes());
    for h in hdr {
        out.extend_from_slice(&(h as u32).to_le_bytes());
    }
    for nz in nonzero {
        let c = if nz {
            let c = rd.u64()?;
            if c == 0 {
                return Err(SemVmError::Codec);
            }
            c
        } else {
            0
        };
        out.extend_from_slice(&c.to_le_bytes());
    }
    let rest_len = (lins + 1).checked_mul(4).and_then(|o| total.checked_mul(6).and_then(|t| o.checked_add(t))).ok_or(SemVmError::Codec)?;
    out.extend_from_slice(rd.take(rest_len)?);
    if rd.pos != b.len() {
        return Err(SemVmError::Codec);
    }
    Ok(out)
}

/// A region's field system as a book holds it (Lean `encodeFieldSystem`), written out as the
/// `BXPR` v2 bytes of the same `BinExtSystem`: the zero row constants the bitmap leaves out and
/// the unit coefficients of terms whose flag bit is clear are put back.
fn field_system_bxpr(b: &[u8]) -> Result<Vec<u8>, SemVmError> {
    const EXT: usize = 40;
    let mut rd = ByteReader { b, pos: 0 };
    let (slot_vars, rows, terms) = (rd.u32()?, rd.u32()?, rd.u32()?);
    let lins = rows.checked_mul(3).ok_or(SemVmError::Codec)?;
    if lins > b.len() || terms > b.len() {
        return Err(SemVmError::Codec);
    }
    let mut out = Vec::with_capacity(20 + 4 * (lins + 1) + EXT * lins + (6 + EXT) * terms);
    out.extend_from_slice(b"BXPR");
    for v in [2, slot_vars, rows, terms] {
        out.extend_from_slice(&(v as u32).to_le_bytes());
    }
    out.extend_from_slice(rd.take((lins + 1) * 4)?);
    let zero = [0u8; EXT];
    let mut one = [0u8; EXT];
    one[0] = 1;
    for nz in rd.bitmap(lins)? {
        if nz {
            let c = rd.take(EXT)?;
            if c == zero {
                return Err(SemVmError::Codec);
            }
            out.extend_from_slice(c);
        } else {
            out.extend_from_slice(&zero);
        }
    }
    for _ in 0..terms {
        out.extend_from_slice(rd.take(4)?);
        let ft = u16::from_le_bytes(rd.take(2)?.try_into().unwrap());
        out.extend_from_slice(&(ft & 0x7fff).to_le_bytes());
        if ft & 0x8000 != 0 {
            let c = rd.take(EXT)?;
            if c == one {
                return Err(SemVmError::Codec);
            }
            out.extend_from_slice(c);
        } else {
            out.extend_from_slice(&one);
        }
    }
    if rd.pos != b.len() {
        return Err(SemVmError::Codec);
    }
    Ok(out)
}

/// The shape a link reads: an indexed coordinate or none, and `cols` looked-up words.
fn check_ports(ports: &[LinkPort], indexed: bool, cols: usize, name: &str, kind: &str) -> Result<(), SemVmError> {
    for p in ports {
        if p.addr_word.is_some() != indexed || p.val_words.len() != cols {
            return Err(SemVmError::InvalidProgram(format!("'{name}': a {kind} port of the wrong shape")));
        }
    }
    Ok(())
}

/// Read a region's field block: an empty field system means none (and slot base `0`, no field effect).
/// Checks shape only: the block is aligned in the lane, and each field effect names a row whose
/// `C` side holds its slot; its words are the slot's limbs and every other slot the row names.
/// `named` marks the lane's words that a word row, the record, an effect other than a field row
/// or a port names: with the field rows' slots they give the lane's live ranges, and none may be
/// a slot's tail word or lie past the block.
fn load_field_block(
    slot_base: usize,
    bx: &[u8],
    wc: usize,
    effects: &mut [SemEffect],
    named: &[bool],
    name: &str,
) -> Result<Option<FieldBlock>, SemVmError> {
    let bad = |what: &str| SemVmError::InvalidProgram(format!("region '{name}': {what}"));
    if bx.is_empty() {
        if slot_base != 0 || effects.iter().any(|e| matches!(e, SemEffect::Field { .. })) {
            return Err(bad("field effects without a field system"));
        }
        return Ok(None);
    }
    let system = BinExtSystem::from_bytes(&field_system_bxpr(bx)?).ok_or(SemVmError::Codec)?;
    let mut fb = FieldBlock { slot_base, body_words: 0, live_slots: 0, system };
    let bw = fb.block_words();
    if !slot_base.is_multiple_of(bw) || slot_base + bw > wc {
        return Err(bad("slot block not aligned inside the lane"));
    }
    let block = slot_base..slot_base + bw;
    if named[block.end..].contains(&true) || block.clone().any(|w| named[w] && (w - slot_base) % SLOT_WORD_STRIDE >= SLOT_LIMBS) {
        return Err(bad("a word past the slot block or in a slot's tail is named"));
    }
    fb.body_words = named[..slot_base].iter().rposition(|&n| n).map_or(0, |w| w + 1);
    let row_slots = fb.system.terms.iter().map(|t| t.slot as usize + 1).max().unwrap_or(0);
    let word_slots = block.rev().find(|&w| named[w]).map_or(0, |w| (w - slot_base) / SLOT_WORD_STRIDE + 1);
    fb.live_slots = row_slots.max(word_slots).max(1);
    if fb.live_slots > fb.system.num_slots() {
        return Err(bad("a field row names a slot past the block"));
    }
    let limbs = |s: usize| -> [usize; 5] { core::array::from_fn(|k| slot_base + s * SLOT_WORD_STRIDE + k) };
    for eff in effects.iter_mut() {
        if let SemEffect::Field { row, slot, out_words, in_words } = eff {
            if *row >= fb.system.num_rows()
                || *slot >= fb.system.num_slots()
                || !fb.system.row_terms(*row, 2).contains(&dsig_slab::binext_mul::PackedBinExtTerm::id(*slot as u32))
            {
                return Err(bad("a field effect does not name its row's slot"));
            }
            *out_words = limbs(*slot);
            let mut ins: Vec<usize> = (0..3)
                .flat_map(|side| fb.system.row_terms(*row, side).iter().map(|t| t.slot as usize).collect::<Vec<_>>())
                .filter(|s| s != slot)
                .collect();
            ins.sort_unstable();
            ins.dedup();
            *in_words = ins.into_iter().flat_map(limbs).collect();
        }
    }
    Ok(Some(fb))
}

/// Book of Semantic zkVM v2 regions together with hash and state-root configuration.
/// One zero-column emission or consumption port of a [`SemChannelSpec`], attached directly to an
/// existing [`SemRegion`]'s committed lane words (`0` extra committed columns/bits; mirrors Lean
/// `PanZk.Zkvm.SemDsl.ChannelPortDecl`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemChannelPort {
    /// Index of the host [`SemRegion`] in [`SemVmProgram::regions`].
    pub region: usize,
    /// Word index of the enable flag (`bit 0` gates emission/consumption; typically `region.en_word`).
    pub en_word: usize,
    /// Word indices of the tuple carried on this port (e.g. `[arg0_word, arg1_word]` for `(cap_id, payload)`).
    pub tuple_words: Vec<usize>,
}

impl SemChannelPort {
    /// Attach a linear capability port to a region's standard header `(en_word, [arg0_word, arg1_word])`
    /// (mirrors Lean `PanZk.Zkvm.SemDsl.regionHeaderCapPort`).
    pub fn region_header_cap(region: usize, r: &SemRegion) -> Self {
        Self { region, en_word: r.en_word, tuple_words: vec![r.arg0_word, r.arg1_word] }
    }
}

/// Zero-column char-2 UFD multiplicative multiset channel ([`ChannelCo`]) pairing `emit` ports and
/// `recv` ports directly across [`SemRegion`] lane words with `0` extra committed memory bits
/// (mirrors Lean `PanZk.Zkvm.SemDsl.LinearCapChannel`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemChannelSpec {
    pub name: String,
    pub emit: Vec<SemChannelPort>,
    pub recv: Vec<SemChannelPort>,
}

/// Facts about static reads of a region, indexed once when the immutable book is loaded.
#[derive(Clone, Debug, Default)]
struct StaticReads {
    /// A keyed or unkeyed read names this region.
    source: bool,
    /// An unkeyed read names this region (Lean `SemBook.peeked`).
    read_by_position: bool,
    /// This region makes an unkeyed shift read of another region.
    shift_reader: bool,
    /// Live non-self row-0 anchors (caller, enable word), one entry per port in book order.
    anchors: Vec<(usize, usize)>,
}

impl StaticReads {
    fn needs_chain(&self) -> bool {
        self.read_by_position || self.shift_reader
    }

    /// The single active anchor (caller, lane variables, enable word), or the number of active
    /// anchors if not unique. Multiple ports on the same caller still count separately.
    fn active_anchor(&self, shape: &SemTraceShape) -> Result<(usize, usize, usize), usize> {
        let mut active = self.anchors.iter().filter_map(|&(caller, en)| {
            shape.region_lane_vars.get(caller).copied().flatten().map(|lv| (caller, lv, en))
        });
        let first = active.next().ok_or(0usize)?;
        match active.count() {
            0 => Ok(first),
            rest => Err(1 + rest),
        }
    }
}

/// Fields are private so post-load mutation cannot desync [`Self::book_digest`] from the active
/// regions, name, or state-root mode; [`Self::with_hash_kind`] and [`Self::with_channel`] are the
/// controlled overrides (and [`Self::statement_bytes`] binds `hash_kind` and any attached channels
/// alongside `book_digest`).
#[derive(Clone, Debug)]
pub struct SemVmProgram {
    name: String,
    regions: Vec<SemRegion>,
    static_reads: Vec<StaticReads>,
    /// Explicit transparent wiring choice for a new verifier registration.
    stride_short_products: bool,
    hash_kind: HashSpongeKind,
    root_mode: StateRootMode,
    /// [`Self::book_digest`].
    book_digest: BinDigest,
    /// Optional zero-column [`ChannelCo`] linear-capability conservation channels attached directly
    /// to committed region lane words.
    channels: Vec<SemChannelSpec>,
    /// The entries (plain, oblivious) a state book (`SVS1`) or a root-bound book (`SVR1`) carries
    /// in its own bytes; `None` for a book that runs under the entries pinned here.
    own_entries: Option<std::sync::Arc<[EntrySystem; 2]>>,
}

/// Borrowed and owned coprocessors in a verifier plan. Construct them
/// from the registered program and trace shape before examining the messages.
struct HiddenCoprocessors<'a> {
    regions: RaggedSimdWordAndCo<'a>,
    fields: Vec<SimdBinExtMulCo<'a>>,
    intmul: Option<IntMulCo>,
    arena_link: Option<PointerLinkCo>,
    hash_link: Option<PointerLinkCo>,
    exec_links: Vec<PointerLinkCo>,
    adjacent: Option<AdjacentLinkCo>,
    perm: Option<KeccakInPlaceCo>,
    aligned: Option<AlignedLinkCo>,
    wiring: Wiring,
    channels: Vec<ChannelCo>,
    /// The Twist ports' coprocessors, run after every family [`visit_hidden!`] visits (which the
    /// fixed-point verifier's chain row admits; a Twist run it does not). Empty from
    /// [`SemVmProgram::hidden_coprocessors`], which refuses a shape with Twist runs.
    twists: Vec<TwistLaneCo>,
}

fn hidden_shape_mismatch() -> SemVmError {
    SemVmError::Rejected {
        coprocessor: "shape".into(),
        reason: "ZK proof component presence mismatch".into(),
    }
}

/// The number of fixed-point family tags: every tag [`visit_hidden!`] passes is below it, which
/// the macro checks at compile time. The fixed-point verifier's chain row admits exactly the tags
/// below Lean `FixedPointSemVmVerifier.CoprocessorFamily.count`, and
/// `fixed_point_recursion::lean_ties` holds the two equal.
pub(crate) const HIDDEN_FAMILY_COUNT: usize = 12;

/// The verifier's transcript order. Each visit receives the fixed-point
/// family tag, concrete coprocessor, matched proof, and diagnostic label.
/// Optional and repeated groups both expose slices; check their lengths
/// before zipping so neither a missing nor an extra run can disappear.
macro_rules! visit_hidden {
    ($cos:ident, $proof:ident, $visit:ident) => {{
        visit_hidden!(@one $visit, 1, &$cos.regions, &$proof.regions, "regions");
        visit_hidden!(@group $cos, $proof, $visit, 2, fields, "field");
        visit_hidden!(@group $cos, $proof, $visit, 11, intmul, "intmul");
        visit_hidden!(@group $cos, $proof, $visit, 3, arena_link, "arena_link");
        visit_hidden!(@group $cos, $proof, $visit, 3, hash_link, "hash_link");
        visit_hidden!(@group $cos, $proof, $visit, 3, exec_links, "exec_link");
        visit_hidden!(@group $cos, $proof, $visit, 4, adjacent, "adjacent_link");
        visit_hidden!(@group $cos, $proof, $visit, 5, perm, "perm");
        visit_hidden!(@group $cos, $proof, $visit, 7, aligned, "aligned_link");
        visit_hidden!(@one $visit, 8, &$cos.wiring, &$proof.wiring, "wiring");
        visit_hidden!(@group $cos, $proof, $visit, 9, channels, "channel");
    }};
    (@one $visit:ident, $tag:tt, $co:expr, $message:expr, $label:literal) => {{
        const { assert!($tag < HIDDEN_FAMILY_COUNT) };
        $visit!($tag, $co, $message, $label);
    }};
    (@group $cos:ident, without_messages, $visit:ident, $tag:tt, $field:ident, $label:literal) => {{
        const { assert!($tag < HIDDEN_FAMILY_COUNT) };
        for co in $cos.$field.as_slice() {
            $visit!($tag, co, (), $label);
        }
    }};
    (@group $cos:ident, $proof:ident, $visit:ident, $tag:literal, $field:ident, $label:literal) => {{
        const { assert!($tag < HIDDEN_FAMILY_COUNT) };
        let runs = $cos.$field.as_slice();
        let messages = $proof.$field.as_slice();
        if runs.len() != messages.len() {
            return Err(hidden_shape_mismatch());
        }
        for (co, message) in runs.iter().zip(messages) {
            $visit!($tag, co, message, $label);
        }
    }};
}

pub mod ordinals;
pub mod successor;

impl HiddenCoprocessors<'_> {
    fn mask_shapes(&self, layout: &Layout, proof: &SemVmZkProof) -> Result<Vec<Vec<Vec<usize>>>, SemVmError> {
        if proof.regions.inner().num_regions() != self.regions.num_regions() {
            return Err(hidden_shape_mismatch());
        }
        let mut shapes = Vec::new();
        macro_rules! collect_shape {
            ($tag:expr, $co:expr, $message:expr, $label:expr) => {{
                let _ = $message;
                shapes.push(($co).hidden_shape(layout).mask_shape());
            }};
        }
        visit_hidden!(self, proof, collect_shape);
        if self.twists.len() != proof.twists.len() {
            return Err(hidden_shape_mismatch());
        }
        for co in &self.twists {
            shapes.push(co.hidden_shape(layout).mask_shape());
        }
        Ok(shapes)
    }
}

impl SemVmProgram {
    /// Canonical book name decoded from `SVB7`.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Compiled regions of this book, in `region_id` order.
    pub fn regions(&self) -> &[SemRegion] {
        &self.regions
    }

    /// Active 64-byte sponge hash primitive (separately bound in [`Self::statement_bytes`]).
    pub fn hash_kind(&self) -> HashSpongeKind {
        self.hash_kind
    }

    /// State-root settlement mode decoded from `SVB7`.
    pub fn root_mode(&self) -> StateRootMode {
        self.root_mode
    }

    /// The interface of a state book's root region; `None` for a book under the pinned entries,
    /// whose root region gets two argument words and never sees `pre_root`.
    pub fn state_abi(&self) -> Option<StateAbi> {
        let st = self.own_entries.as_ref()?[0].state.as_ref()?;
        Some(StateAbi { nargs: st.w_args.len(), nouts: st.w_outs.len() })
    }

    /// Whether this program's entry reads `pre_root` as the hash record at arena cell `arg0`
    /// (Lean `SemVmRootBound.rootBoundEntryCircuit`).
    pub fn opens_pre_root(&self) -> bool {
        self.own_entries.as_ref().is_some_and(|e| e[0].opens_pre_root)
    }

    /// The entry this program runs under: its own if its bytes carry one, else the pinned one of
    /// its root mode.
    fn entry_system(&self, oblivious: bool) -> &EntrySystem {
        match &self.own_entries {
            Some(e) => &e[usize::from(oblivious)],
            None => load_entry_system(self.root_mode, oblivious),
        }
    }

    /// Check that a statement has the public argument and output words this program's entry
    /// declares.
    fn check_statement_widths(&self, stmt: &SemVmStatement) -> Result<(), SemVmError> {
        let abi = self.state_abi().unwrap_or(StateAbi { nargs: 0, nouts: 0 });
        if (stmt.args.len(), stmt.outs.len()) != (abi.nargs, abi.nouts) {
            return Err(SemVmError::InvalidStatement(format!(
                "statement has {} argument and {} output words, the entry declares {} and {}",
                stmt.args.len(),
                stmt.outs.len(),
                abi.nargs,
                abi.nouts
            )));
        }
        Ok(())
    }
    /// The name a statement gives this program: `TurboSHAKE256` ([`DOMAIN_SEM_BOOK`]) of the
    /// Lean-emitted `SVB7` bytes it was decoded from, at the width of the commitment's digest
    /// (Lean `SemVmBookDigest.bookDigest`). It is computed once, when the book is loaded; a
    /// proof's transcript absorbs it in place of the description ([`Self::statement_bytes`]), no
    /// verifier hashes a region, and the word, field and link coprocessors absorb no description
    /// of their own (their `bound` forms). A verifier that holds only the digest needs, to check
    /// a proof, what the checks themselves read from the book: each region's sizes and port lists
    /// (the layout and the links) and the value of each region's and field system's constraint
    /// rows at the points the sum-checks end on.
    pub fn book_digest(&self) -> &BinDigest {
        &self.book_digest
    }

    /// Zero-column [`ChannelCo`] linear-capability channels attached to this program.
    pub fn channels(&self) -> &[SemChannelSpec] {
        &self.channels
    }

    /// Attach a zero-column [`ChannelCo`] linear-capability channel directly over existing region
    /// lane words (`0` extra committed table bits). Validates all region and word bounds up front.
    pub fn with_channel(mut self, spec: SemChannelSpec) -> Result<Self, SemVmError> {
        if spec.emit.is_empty() && spec.recv.is_empty() {
            return Err(SemVmError::InvalidProgram(format!(
                "channel '{}' must declare at least one emit or recv port",
                spec.name
            )));
        }
        let mut width: Option<usize> = None;
        for p in spec.emit.iter().chain(&spec.recv) {
            let Some(r) = self.regions.get(p.region) else {
                return Err(SemVmError::InvalidProgram(format!(
                    "channel '{}': region {} out of range ({} regions)",
                    spec.name,
                    p.region,
                    self.regions.len()
                )));
            };
            let wc = r.system.word_count;
            if p.en_word >= wc {
                return Err(SemVmError::InvalidProgram(format!(
                    "channel '{}': region {} en_word {} >= word_count {wc}",
                    spec.name, p.region, p.en_word
                )));
            }
            if p.tuple_words.is_empty() {
                return Err(SemVmError::InvalidProgram(format!(
                    "channel '{}': region {} port has empty tuple_words",
                    spec.name, p.region
                )));
            }
            for &w in &p.tuple_words {
                if w >= wc {
                    return Err(SemVmError::InvalidProgram(format!(
                        "channel '{}': region {} tuple word {w} >= word_count {wc}",
                        spec.name, p.region
                    )));
                }
            }
            match width {
                None => width = Some(p.tuple_words.len()),
                Some(w) if w != p.tuple_words.len() => {
                    return Err(SemVmError::InvalidProgram(format!(
                        "channel '{}': mismatched tuple width {} vs {w}",
                        spec.name,
                        p.tuple_words.len()
                    )));
                }
                Some(_) => {}
            }
        }
        self.channels.push(spec);
        Ok(self)
    }

    fn new(
        name: impl Into<String>,
        regions: Vec<SemRegion>,
        hash_kind: HashSpongeKind,
        root_mode: StateRootMode,
        book_digest: BinDigest,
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
        let static_reads = Self::check_static_reads(&regions)?;
        Ok(Self {
            name: name.into(), regions, static_reads, stride_short_products: false,
            hash_kind, root_mode, book_digest, channels: Vec::new(), own_entries: None,
        })
    }

    /// Use strided copies also for short runs of repeated transparent products.
    /// This changes the explicit wiring header and hence the transcript. Choose
    /// it on both sides of a separate descriptor registration. The loaded book,
    /// public inputs, witness placement and hiding mode stay the same.
    pub fn with_strided_products(mut self) -> Self {
        self.stride_short_products = true;
        self
    }

    /// Override the 64-byte sponge hash primitive (e.g. `Keccak256` vs `TurboShake12`) for a
    /// loaded region book whose regions invoke `hash_64` over the hash coprocessor channel. The
    /// book's digest is of the bytes as loaded; a statement binds the kind in force beside it.
    pub fn with_hash_kind(mut self, hash_kind: HashSpongeKind) -> Self {
        self.hash_kind = hash_kind;
        for r in &mut self.regions {
            r.hash_kind = hash_kind;
            if !r.aligned_ports.is_empty() {
                r.pad_jit_inputs = r.disabled_lane_inputs(0, 0, 0).expect("the padding lane of a loaded region runs");
            }
        }
        self
    }

    /// Decode a canonical Lean-emitted `SVB7` region book (`PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook`),
    /// loading every region's constraint system strictly through [`WordCircuitBundle::from_lean_wprg_bytes`].
    /// A region is its circuit, its record words, its effects and its exec, arena and hash ports;
    /// the witness schedule is staged at the effects, and the `en = 0` padding lane is run once and
    /// checked against the circuit.
    pub fn from_lean_book_bytes(bytes: &[u8]) -> Result<Self, SemVmError> {
        let mut rd = ByteReader { b: bytes, pos: 0 };
        if rd.take(4)? != SEM_BOOK_MAGIC {
            return Err(SemVmError::Codec);
        }
        if rd.u32()? != 7 {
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
        // Grow only after decoding each complete record. Both region and
        // effect counts are supplied by the input, even for truncated books.
        let mut regions = Vec::new();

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
            let wprg = region_circuit_wprg(rd.bytes()?)?;
            let bundle = WordCircuitBundle::from_lean_wprg_bytes(&wprg)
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

            let n_record = rd.u32()?;
            if !(8..=wc).contains(&n_record) {
                return Err(SemVmError::Codec);
            }
            let record = (0..n_record).map(|_| rd.word(wc)).collect::<Result<Vec<_>, _>>()?;
            let [en_word, region_id_word, arg0_word, arg1_word, fuel_in_word, ret0_word, fuel_out_word, status_word] =
                core::array::from_fn(|i| record[i]);

            let n_effects = rd.u32()?;
            let mut effects = Vec::new();
            for _ in 0..n_effects {
                let eff = match rd.u8()? {
                    0 => {
                        let [en, callee, a0, a1, fuel_in, ret0, fuel_out, status] = rd.words::<8>(wc)?;
                        let n = rd.u32()?;
                        if n.saturating_mul(4) > rd.b.len() - rd.pos {
                            return Err(SemVmError::Codec);
                        }
                        let carry_words = (0..n).map(|_| rd.word(wc)).collect::<Result<Vec<_>, _>>()?;
                        let (adj, row0) = match rd.u8()? {
                            0 => (false, None),
                            1 => (true, None),
                            2 => (false, Some(rd.u32()?)),
                            _ => return Err(SemVmError::Codec),
                        };
                        SemEffect::Call(SubcallPort {
                            en_word: en,
                            callee_word: callee,
                            arg0_word: a0,
                            arg1_word: a1,
                            fuel_in_word: fuel_in,
                            ret0_word: ret0,
                            fuel_out_word: fuel_out,
                            status_word: status,
                            carry_words,
                            adj,
                            row0,
                        })
                    }
                    1 => {
                        let [en, addr, fst, snd] = rd.words::<4>(wc)?;
                        SemEffect::Read(ArenaPort { en_word: en, addr_word: addr, fst_word: fst, snd_word: snd })
                    }
                    2 => {
                        let [en, ptr] = rd.words::<2>(wc)?;
                        let n = rd.u32()?;
                        if n != 1 && n != 2 {
                            return Err(SemVmError::InvalidProgram(format!("region '{name}': an allocation of {n} cells")));
                        }
                        let mut cells = Vec::with_capacity(n);
                        for _ in 0..n {
                            cells.push(rd.words::<3>(wc)?);
                        }
                        if cells[0][0] != ptr {
                            return Err(SemVmError::InvalidProgram(format!("region '{name}': allocation's first cell is not its pointer")));
                        }
                        SemEffect::Alloc { en_word: en, ptr_word: ptr, cells }
                    }
                    3 => {
                        let en = rd.word(wc)?;
                        if rd.u32()? != 8 {
                            return Err(SemVmError::Codec);
                        }
                        let in_words = rd.words::<8>(wc)?;
                        if rd.u32()? != 4 {
                            return Err(SemVmError::Codec);
                        }
                        let out_words = rd.words::<4>(wc)?;
                        SemEffect::Hash(HashOpPort { en_word: en, in_words, out_words })
                    }
                    4 => {
                        let [a, b, lo, hi] = rd.words::<4>(wc)?;
                        SemEffect::Mul(WordMulBinding { a_word: a, b_word: b, lo_word: lo, hi_word: hi })
                    }
                    5 => {
                        let (row, slot) = (rd.u32()?, rd.u32()?);
                        SemEffect::Field { row, slot, out_words: [0; 5], in_words: Vec::new() }
                    }
                    6 => {
                        let mut list = || -> Result<Vec<usize>, SemVmError> {
                            let n = rd.u32()?;
                            if n.saturating_mul(4) > rd.b.len() - rd.pos {
                                return Err(SemVmError::Codec);
                            }
                            (0..n).map(|_| rd.word(wc)).collect()
                        };
                        let (in_words, out_words) = (list()?, list()?);
                        if !matches!((in_words.len(), out_words.len()), (8, 4) | (25, 25)) {
                            return Err(SemVmError::InvalidProgram(format!("region '{name}': an aligned hash of another shape")));
                        }
                        SemEffect::HashAl { in_words, out_words }
                    }
                    7 => {
                        let en = rd.word(wc)?;
                        let src = rd.u32()?;
                        let region_word = rd.word(wc)?;
                        let n = rd.u32()?;
                        if n.saturating_mul(4) > rd.b.len() - rd.pos {
                            return Err(SemVmError::Codec);
                        }
                        let val_words = (0..n).map(|_| rd.word(wc)).collect::<Result<Vec<_>, _>>()?;
                        let target = match rd.u8()? {
                            0 => StaticTarget::Shift(rd.u32()?),
                            1 => StaticTarget::Row(rd.u32()?),
                            _ => return Err(SemVmError::Codec),
                        };
                        let keyed = match rd.u8()? {
                            0 => false,
                            1 => true,
                            _ => return Err(SemVmError::Codec),
                        };
                        if val_words.len() < 6 || matches!(target, StaticTarget::Shift(0)) {
                            return Err(SemVmError::InvalidProgram(format!("region '{name}': a static read of the wrong shape")));
                        }
                        SemEffect::Look(LookPort { en_word: en, src, region_word, val_words, target, keyed })
                    }
                    8 => {
                        let [en, key] = rd.words::<2>(wc)?;
                        let n = rd.u32()?;
                        if n.saturating_mul(4) > rd.b.len() - rd.pos {
                            return Err(SemVmError::Codec);
                        }
                        let val_words = (0..n).map(|_| rd.word(wc)).collect::<Result<Vec<_>, _>>()?;
                        let target = match rd.u8()? {
                            0 => StaticTarget::Shift(rd.u32()?),
                            1 => StaticTarget::Row(rd.u32()?),
                            _ => return Err(SemVmError::Codec),
                        };
                        let nrows = rd.u32()?;
                        if nrows == 0 || nrows.saturating_mul(n).saturating_mul(8) > rd.b.len() - rd.pos {
                            return Err(SemVmError::Codec);
                        }
                        let rows = (0..nrows)
                            .map(|j| {
                                let mut row = vec![u64::MAX, j as u64];
                                for _ in 0..n {
                                    row.push(rd.u64()?);
                                }
                                Ok(row)
                            })
                            .collect::<Result<Vec<_>, SemVmError>>()?;
                        let table = std::sync::Arc::new(PublicTable { lane_vars: nrows.next_power_of_two().trailing_zeros() as usize, rows });
                        SemEffect::TableRead(TableReadPort { en_word: en, key_word: key, val_words, target, table })
                    }
                    9 => {
                        let (port, cell) = (rd.u32()?, rd.u32()?);
                        let [en, addr] = rd.words::<2>(wc)?;
                        let n = rd.u32()?;
                        if n.saturating_mul(4) > rd.b.len() - rd.pos {
                            return Err(SemVmError::Codec);
                        }
                        let digits = (0..n).map(|_| rd.u32()).collect::<Result<Vec<_>, _>>()?;
                        SemEffect::TwistRd { port, digits, cell, en_word: en, addr_word: addr }
                    }
                    10 => {
                        let cell = rd.u32()?;
                        SemEffect::TwistWr { cell, val_word: rd.word(wc)? }
                    }
                    _ => return Err(SemVmError::Codec),
                };
                effects.push(eff);
            }
            let twist_ports = load_twist_ports(&effects, wc, &name)?;
            let effect_muls: Vec<WordMulBinding> =
                effects.iter().filter_map(|e| if let SemEffect::Mul(m) = e { Some(*m) } else { None }).collect();
            if effect_muls != muls {
                return Err(SemVmError::InvalidProgram(format!("region '{name}': mul effects differ from its IntMul rows")));
            }
            let exec_ports = rd.ports(wc)?;
            if exec_ports.iter().any(|p| p.addr_word.is_some() || p.val_words.len() < 8) {
                return Err(SemVmError::InvalidProgram(format!("'{name}': an exec port of the wrong shape")));
            }
            let adj_ports = rd.ports(wc)?;
            check_ports(&adj_ports, false, record.len(), &name, "adjacent")?;
            let static_ports = rd.ports(wc)?;
            let expected_static: Vec<LinkPort> = effects
                .iter()
                .filter_map(|e| match e {
                    SemEffect::Look(p) => Some(p.link_port()),
                    SemEffect::Call(p) if !p.adj && p.row0.is_some() => Some(p.link_port()),
                    _ => None,
                })
                .collect();
            if static_ports != expected_static {
                return Err(SemVmError::InvalidProgram(format!("'{name}': static ports differ from its static reads and row-0 calls")));
            }
            let arena_ports = rd.ports(wc)?;
            check_ports(&arena_ports, true, 2, &name, "arena")?;
            let hash_ports = rd.ports(wc)?;
            check_ports(&hash_ports, false, 12, &name, "hash")?;
            let aligned_ports = rd.ports(wc)?;
            if aligned_ports.iter().any(|p| p.addr_word.is_some() || p.en_word != en_word || !matches!(p.val_words.len(), 12 | 50)) {
                return Err(SemVmError::InvalidProgram(format!("'{name}': an aligned port of the wrong shape")));
            }
            let slot_base = rd.u32()?;
            let named = {
                let ports = [&exec_ports, &adj_ports, &static_ports, &arena_ports, &hash_ports, &aligned_ports];
                let port_words = ports.into_iter().flatten().flat_map(|p| core::iter::once(p.en_word).chain(p.addr_word).chain(p.val_words.iter().copied()));
                let effect_words =
                    effects.iter().filter(|e| !matches!(e, SemEffect::Field { .. })).flat_map(|e| e.inputs().into_iter().chain(e.oracles()));
                let mut named = vec![false; wc];
                for w in system.terms.iter().map(|t| t.word_idx as usize).chain(record.iter().copied()).chain(port_words).chain(effect_words) {
                    named[w] = true;
                }
                named
            };
            let field = load_field_block(slot_base, rd.bytes()?, wc, &mut effects, &named, &name)?;

            // Stage 0 knows the lane's inputs; stage `s + 1` also the oracles of effect `s`, whose
            // inputs must be solved by the end of stage `s`.
            let lane_in: Vec<usize> = [en_word, arg0_word, arg1_word, fuel_in_word].into_iter().chain(record[8..].iter().copied()).collect();
            let oracles: Vec<Vec<usize>> = effects.iter().map(SemEffect::oracles).collect();
            let needs: Vec<Vec<usize>> = effects.iter().map(SemEffect::inputs).collect();
            let stages: Vec<&[usize]> = core::iter::once(&lane_in[..]).chain(oracles.iter().map(Vec::as_slice)).collect();
            let need_refs: Vec<&[usize]> = needs.iter().map(Vec::as_slice).collect();
            // The words that no row reads and nothing writes (an input, an effect's oracle, a field
            // row's slot) hold zero: a slot's tail words, the limbs of a slot the region does not
            // use, and the words between the body and the aligned slot block.
            let zeros: Vec<usize> = {
                let mut used = vec![false; wc];
                for t in &system.terms {
                    used[t.word_idx as usize] = true;
                }
                for &w in stages.iter().flat_map(|s| s.iter()) {
                    used[w] = true;
                }
                for e in &effects {
                    if let SemEffect::Field { out_words, .. } = e {
                        out_words.iter().for_each(|&w| used[w] = true);
                    }
                }
                (0..wc).filter(|&w| !used[w]).collect()
            };
            let mut jit = CompiledWordWitness::compile_staged(&system, &stages, &need_refs, &zeros)
                .map_err(|e| SemVmError::InvalidProgram(format!("region '{name}' witness schedule: {e:?}")))?;
            let execution_ends = jit.execution_prefixes(record.iter().chain(needs.iter().flatten()).copied());
            let oracle_offsets = stages.iter().scan(0, |end, s| {
                *end += s.len();
                Some(*end)
            }).collect();
            let jit_inputs: Vec<usize> = stages.concat();

            let mut region = SemRegion {
                region_id,
                name,
                cost,
                system,
                jit,
                en_word,
                region_id_word,
                arg0_word,
                arg1_word,
                fuel_in_word,
                ret0_word,
                fuel_out_word,
                status_word,
                record,
                effects,
                exec_ports,
                adj_ports,
                static_ports,
                arena_ports,
                hash_ports,
                aligned_ports,
                hash_kind,
                muls,
                field,
                twist_ports,
                jit_inputs,
                oracle_offsets,
                execution_ends,
                pad_jit_inputs: Vec::new(),
            };
            // The padding lane: `en = 0` disables every effect but a multiplication.
            region.pad_jit_inputs = region.disabled_lane_inputs(0, 0, 0)?;
            regions.push(region);
        }

        if rd.pos != bytes.len() {
            return Err(SemVmError::Codec);
        }
        let mut book_digest: BinDigest = [0; BIN_DIGEST_BYTES];
        dsig_field::keccak::turboshake256(bytes, DOMAIN_SEM_BOOK, &mut book_digest);
        Self::new(book_name, regions, hash_kind, root_mode, book_digest)
    }

    /// Decode a Lean-emitted `SVS1` state book (`PanZk.Zkvm.SemVmState.encodeStateBook`): an
    /// `SVB7` book whose root mode is `ArenaHashPtr`, and its plain and oblivious state entries.
    /// The program's digest is of the whole `SVS1` bytes, so a statement binds the entry (the
    /// widths of the public arguments and outputs, and that `pre_root` is carried into the book)
    /// with the regions.
    pub fn from_lean_state_book_bytes(bytes: &[u8]) -> Result<Self, SemVmError> {
        let mut rd = ByteReader { b: bytes, pos: 0 };
        if rd.take(4)? != SEM_STATE_BOOK_MAGIC || rd.u32()? != 1 {
            return Err(SemVmError::Codec);
        }
        let mut prog = Self::from_lean_book_bytes(rd.bytes()?)?;
        let plain = decode_state_entry(rd.bytes()?, false)?;
        let oblivious = decode_state_entry(rd.bytes()?, true)?;
        let widths = |e: &EntrySystem| e.state.as_ref().map(|s| (s.w_args.len(), s.w_outs.len()));
        if rd.pos != bytes.len() || prog.root_mode != StateRootMode::ArenaHashPtr || widths(&plain) != widths(&oblivious) {
            return Err(SemVmError::Codec);
        }
        if !prog.regions.iter().any(|r| r.record.len() == plain.record_words()) {
            return Err(SemVmError::InvalidProgram(format!(
                "state book '{}': no region takes the {} carried words of the entry's root call",
                prog.name,
                plain.record_words() - RECORD_WORDS
            )));
        }
        dsig_field::keccak::turboshake256(bytes, DOMAIN_SEM_BOOK, &mut prog.book_digest);
        prog.own_entries = Some(std::sync::Arc::new([plain, oblivious]));
        Ok(prog)
    }

    /// Decode a Lean-emitted `SVR1` root-bound book (`PanZk.Zkvm.SemVmRootBound.encodeRootBoundBook`):
    /// an `SVB7` book whose root mode is `ArenaHashPtr`, and its plain and oblivious root-bound
    /// entries. The program's digest is of the whole `SVR1` bytes, so a statement of this program
    /// is never one of the same regions under the pinned entry.
    pub fn from_lean_root_bound_book_bytes(bytes: &[u8]) -> Result<Self, SemVmError> {
        let mut rd = ByteReader { b: bytes, pos: 0 };
        if rd.take(4)? != SEM_ROOT_BOOK_MAGIC || rd.u32()? != 1 {
            return Err(SemVmError::Codec);
        }
        let mut prog = Self::from_lean_book_bytes(rd.bytes()?)?;
        let plain = decode_root_bound_entry(rd.bytes()?, false)?;
        let oblivious = decode_root_bound_entry(rd.bytes()?, true)?;
        if rd.pos != bytes.len() || prog.root_mode != StateRootMode::ArenaHashPtr {
            return Err(SemVmError::Codec);
        }
        dsig_field::keccak::turboshake256(bytes, DOMAIN_SEM_BOOK, &mut prog.book_digest);
        prog.own_entries = Some(std::sync::Arc::new([plain, oblivious]));
        Ok(prog)
    }

    /// Find words constrained to zero on every lane by propagating flat `A & B == C` rows
    /// where `A & B` is identically zero and `C` isolates one word.
    fn statically_zero_words(sys: &WordSystem) -> Vec<bool> {
        let mut zeros = vec![false; sys.word_count];
        let mut changed = true;
        while changed {
            changed = false;
            for r in 0..sys.consts.len() {
                let [ca, cb, cc] = sys.consts[r];
                let a_terms = sys.row_terms(r, 0);
                let b_terms = sys.row_terms(r, 1);
                let c_terms = sys.row_terms(r, 2);
                let a_all_zero = a_terms.iter().all(|t| zeros[t.word_idx as usize]);
                let b_all_zero = b_terms.iter().all(|t| zeros[t.word_idx as usize]);
                let ab_zero = (a_all_zero && ca == 0)
                    || (b_all_zero && cb == 0)
                    || (a_all_zero && b_all_zero && (ca & cb) == 0);
                if ab_zero && cc == 0 {
                    let mut unknown: Option<usize> = None;
                    let mut single_id = true;
                    for t in c_terms {
                        let idx = t.word_idx as usize;
                        if zeros[idx] {
                            continue;
                        }
                        if t.op != 0 || unknown.is_some() {
                            single_id = false;
                            break;
                        }
                        unknown = Some(idx);
                    }
                    if single_id {
                        if let Some(u) = unknown {
                            if !zeros[u] {
                                zeros[u] = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        zeros
    }

    /// Index static sources, chained readers and callers by region in two passes over effects.
    /// An out-of-range source or target is rejected by `check_static_reads` below.
    fn index_static_reads(regions: &[SemRegion]) -> Vec<StaticReads> {
        let mut by_region = vec![StaticReads::default(); regions.len()];
        for (k, reader) in regions.iter().enumerate() {
            for e in &reader.effects {
                let SemEffect::Look(p) = e else { continue };
                if let Some(src) = by_region.get_mut(p.src) {
                    src.source = true;
                    src.read_by_position |= !p.keyed;
                }
                if !p.keyed && p.src != k && matches!(p.target, StaticTarget::Shift(_)) {
                    by_region[k].shift_reader = true;
                }
            }
        }
        for (k, caller) in regions.iter().enumerate() {
            let mut zeros = None;
            for e in &caller.effects {
                let (target, en) = match e {
                    SemEffect::Call(c) if !c.adj => {
                        let Some(target) = c.row0 else { continue };
                        (target, c.en_word)
                    }
                    SemEffect::Look(p) if p.keyed && p.target == StaticTarget::Row(0) => (p.src, p.en_word),
                    _ => continue,
                };
                let Some(dst) = by_region.get_mut(target) else { continue };
                if target == k || !dst.needs_chain() {
                    continue;
                }
                let dead = zeros.get_or_insert_with(|| Self::statically_zero_words(&caller.system));
                if !dead.get(en).copied().unwrap_or(false) {
                    dst.anchors.push((k, en));
                }
            }
        }
        by_region
    }

    /// What a book's static reads and row-0 calls need of the other regions:
    /// - Every row-0 call targets an existing region of matching record width (`8 + carry_words.len()`).
    /// - Every static read's port is as wide as its source's record, and every unkeyed read (`!p.keyed`,
    ///   `SOp::Peek`) targets a single-port chain (`src.adj_ports.len() == 1`, aligning char-2
    ///   `1 + sum_p en_p` with Lean `ChainAt`) whose row `0` is anchored by a live non-self
    ///   `callRow0` / keyed `.row 0` read (or is the entry region `0`), blocking forged uncalled
    ///   producer prefixes (`H-02`).
    /// - Every region `r` that performs a cross-region unkeyed `StaticTarget::Shift(s)` read
    ///   (`p.src != r.region_id`) must ALSO be a single-port chain (`r.adj_ports.len() == 1`) AND
    ///   have its physical row `0` origin anchored by a live non-self `callRow0` / keyed `.row 0`
    ///   read (or be the entry region `0`).
    fn check_static_reads(regions: &[SemRegion]) -> Result<Vec<StaticReads>, SemVmError> {
        let by_region = Self::index_static_reads(regions);
        let has_row0_anchor = |target: usize| target == 0 || by_region.get(target).is_some_and(|r| !r.anchors.is_empty());
        for r in regions {
            for e in &r.effects {
                match e {
                    SemEffect::Call(c) if c.row0.is_some() => {
                        let target = c.row0.unwrap();
                        if c.adj {
                            return Err(SemVmError::InvalidProgram(format!(
                                "'{}': call cannot be both adjacent and row-0 anchored",
                                r.name
                            )));
                        }
                        if regions.get(target).is_none_or(|dst| dst.record.len() != 8 + c.carry_words.len()) {
                            return Err(SemVmError::InvalidProgram(format!(
                                "'{}': row-0 call targets missing region {target} or record of another width",
                                r.name
                            )));
                        }
                    }
                    SemEffect::Look(p) => {
                        let Some(src) = regions.get(p.src).filter(|s| s.record.len() == 2 + p.val_words.len()) else {
                            return Err(SemVmError::InvalidProgram(format!(
                                "'{}': a static read of a record of another width",
                                r.name
                            )));
                        };
                        if !p.keyed {
                            if src.adj_ports.len() != 1 {
                                return Err(SemVmError::InvalidProgram(format!(
                                    "'{}': a read by position of '{}', which is not a chain of one adjacent call (adj_ports = {})",
                                    r.name,
                                    src.name,
                                    src.adj_ports.len()
                                )));
                            }
                            if !has_row0_anchor(p.src) {
                                return Err(SemVmError::InvalidProgram(format!(
                                    "'{}': peeked chain producer '{}' lacks a live row-0 origin anchor (callRow0 or keyed .row 0 pin)",
                                    r.name,
                                    src.name
                                )));
                            }
                        }
                        let reader_id = r.region_id as usize;
                        if !p.keyed && p.src != reader_id && matches!(p.target, StaticTarget::Shift(_)) {
                            if r.adj_ports.len() != 1 {
                                return Err(SemVmError::InvalidProgram(format!(
                                    "'{}': cross-region shift reader must be a chain of one adjacent call (adj_ports = {})",
                                    r.name,
                                    r.adj_ports.len()
                                )));
                            }
                            if !has_row0_anchor(reader_id) {
                                return Err(SemVmError::InvalidProgram(format!(
                                    "'{}': cross-region shift reader lacks a live row-0 origin anchor (callRow0 or keyed .row 0 pin)",
                                    r.name
                                )));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(by_region)
    }

    fn from_pinned_sembook(bytes: &[u8], expected_sha256: &str, label: &str) -> Result<Self, SemVmError> {
        if sha256_hex(bytes) != expected_sha256 {
            return Err(SemVmError::InvalidProgram(format!(
                "pinned Lean SVB7 book '{label}' SHA-256 mismatch"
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

    /// `arg1` rounds of a degree-2 sum-check from the round record at cell `arg0`, one region lane
    /// per round with its `GF(2^320)` arithmetic as field rows (Lean `sumcheckRoundsBook`).
    pub fn embedded_sumcheck_rounds() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(SUMCHECK_ROUNDS_SEMBOOK, SUMCHECK_ROUNDS_SEMBOOK_SHA256, "sumcheck_rounds")
    }

    /// `embedded_lazy_merkle_loop` with its hash aligned and its loop adjacent.
    pub fn embedded_lazy_merkle_adjacent(hash_kind: HashSpongeKind) -> Result<Self, SemVmError> {
        Ok(Self::from_pinned_sembook(LAZY_MERKLE_ADJACENT_SEMBOOK, LAZY_MERKLE_ADJACENT_SEMBOOK_SHA256, "lazy_merkle_adjacent")?
            .with_hash_kind(hash_kind))
    }

    /// The Merkle-path walk with its running digest carried by adjacency (Lean `lazyMerkleCarryBook`).
    pub fn embedded_lazy_merkle_carried(hash_kind: HashSpongeKind) -> Result<Self, SemVmError> {
        Ok(Self::from_pinned_sembook(LAZY_MERKLE_CARRIED_SEMBOOK, LAZY_MERKLE_CARRIED_SEMBOOK_SHA256, "lazy_merkle_carried")?
            .with_hash_kind(hash_kind))
    }

    /// `embedded_sumcheck_rounds` with its loop adjacent.
    pub fn embedded_sumcheck_rounds_adjacent() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(SUMCHECK_ROUNDS_ADJACENT_SEMBOOK, SUMCHECK_ROUNDS_ADJACENT_SEMBOOK_SHA256, "sumcheck_rounds_adjacent")
    }

    /// `arg0` rows of a carried 25-word state each permuted by an aligned Keccak-p port (Lean
    /// `permChainBook`): returns word 0 of `Keccak-p^arg0(0)`.
    pub fn embedded_perm_chain() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(PERM_CHAIN_SEMBOOK, PERM_CHAIN_SEMBOOK_SHA256, "perm_chain")
    }

    /// A TurboSHAKE256 `Digest50` Merkle climb, one aligned permutation per level and the digest
    /// carried by adjacency (Lean `digest50ClimbBook`).
    pub fn embedded_digest50_climb() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(DIGEST50_CLIMB_SEMBOOK, DIGEST50_CLIMB_SEMBOOK_SHA256, "digest50_climb")
    }

    /// `arg0` rows of the final codeword's 16-point butterfly from seed `arg1` (Lean
    /// `fcButterflyBook true`), the products by twiddles coefficients of the linear forms.
    pub fn embedded_fc_butterfly() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(FC_BUTTERFLY_SEMBOOK, FC_BUTTERFLY_SEMBOOK_SHA256, "fc_butterfly")
    }

    /// The same program with each product by a twiddle a field row (Lean `fcButterflyBook false`).
    pub fn embedded_fc_butterfly_rows() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(FC_BUTTERFLY_ROWS_SEMBOOK, FC_BUTTERFLY_ROWS_SEMBOOK_SHA256, "fc_butterfly_rows")
    }

    /// Lean `staticReadsBook`: a chain of rows carrying a state, and a chain whose row `u` reads
    /// row `u + 1` of the first (a shift across regions) and its row `0` (a broadcast) without a
    /// call.
    pub fn embedded_static_reads() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(STATIC_READS_SEMBOOK, STATIC_READS_SEMBOOK_SHA256, "static_reads")
    }

    /// Embedded Lean-emitted `chacha20_block` book (`PanZk.Zkvm.SemVmChaCha.chachaBook`): region
    /// `chacha_root` reads `arg1` blocks of eleven arena cells from `arg0` and calls
    /// `chacha_block`, which hosts the Lean-emitted ChaCha20 block as 168 of its own rows and traps
    /// when its output differs from the expected ciphertext it carries.
    pub fn embedded_chacha20_block() -> Result<Self, SemVmError> {
        Self::from_pinned_sembook(CHACHA20_BLOCK_SEMBOOK, CHACHA20_BLOCK_SEMBOOK_SHA256, "chacha20_block")
    }

    /// The Bushel tab escrow turn (Lean `SemVmTabTurn.tabTurnBook`): a state book. Region `0` on
    /// `(tag, x)` and the public arguments `caller, actor, floor, ceil, era` reads the escrow's
    /// eight cells from arena cells `0..3`, requires their hash to be `pre_root`, decides the call
    /// by `Bushel.tabStep`, and returns the hash of the successor cells as `post_root` with the
    /// outputs `why, dAsset, dDelta` (Lean `SemVmTabTurnSound.tab_turn_sound`).
    pub fn embedded_tab_turn() -> Result<Self, SemVmError> {
        if sha256_hex(TAB_TURN_SEMSTATE) != TAB_TURN_SEMSTATE_SHA256 {
            return Err(SemVmError::InvalidProgram("pinned Lean state book 'tab_turn' SHA-256 mismatch".into()));
        }
        Self::from_lean_state_book_bytes(TAB_TURN_SEMSTATE)
    }

    /// `n` Bushel tab escrow calls in one proof (Lean `SemVmTabBatch.tabBatchBook`): a state book.
    /// Region `0` on `(n, caller)` and the public arguments `actor0, actor1, actor2, floor, ceil,
    /// era` (the principal settle, roll and expire are done for, the allowance slice, the verified
    /// era) reads the escrow's eight cells from arena cells `0..3`, requires their hash to be
    /// `pre_root` and calls the first lane of region `1` on the operation list at arena cell `4`.
    /// Lane `i` reads operation `i` as the cell `(tag, x)`, steps the cells by `Bushel.tabStep` and
    /// passes them to the next lane; the last returns the hash of the cells as `post_root` with the
    /// totals `accepted, asset, delta` (Lean `SemVmTabBatchSound.tab_batch_sound`).
    pub fn embedded_tab_batch() -> Result<Self, SemVmError> {
        if sha256_hex(TAB_BATCH_SEMSTATE) != TAB_BATCH_SEMSTATE_SHA256 {
            return Err(SemVmError::InvalidProgram("pinned Lean state book 'tab_batch' SHA-256 mismatch".into()));
        }
        Self::from_lean_state_book_bytes(TAB_BATCH_SEMSTATE)
    }

    /// Adding to one leaf of a committed binary tree of depth 16 (Lean `SemVmDagTally.tallyBook`):
    /// a root-bound book. Cells `arg0, arg0 ^ 1` hold `pre_root` and cell `arg0 + 2` the root
    /// node's pointer; a node at `p` is its eight-word block (cells `p, p ^ 1, p + 2, (p + 2) ^ 1`)
    /// and its children's pointers (cell `p + 4`), of which the run reads one node per level.
    /// `arg1`'s low 16 bits name the leaf, lowest first from the root, and the bits above them are
    /// added to its first word. Region `1` rehashes each node against the digest its parent holds
    /// and traps on another (Lean `SemVmDagTally.tally_sound`).
    pub fn embedded_dag_tally() -> Result<Self, SemVmError> {
        if sha256_hex(DAG_TALLY_SEMROOT) != DAG_TALLY_SEMROOT_SHA256 {
            return Err(SemVmError::InvalidProgram("pinned Lean root-bound book 'dag_tally' SHA-256 mismatch".into()));
        }
        Self::from_lean_root_bound_book_bytes(DAG_TALLY_SEMROOT)
    }

    /// Execute the program book natively starting at `(entry_region, arg0, arg1, fuel_limit)` with
    /// optional pre-populated write-once `initial_arena` (pairs of words: cell `c` is words
    /// `2c, 2c + 1`; a hash record is the cells `p` and `p ^ 1`).
    pub fn execute(
        &self,
        entry_region: u64,
        arg0: u64,
        arg1: u64,
        fuel_limit: u64,
        pre_root: [u64; 4],
        initial_arena: Vec<u64>,
    ) -> Result<SemExecution, SemVmError> {
        self.execute_with_args(entry_region, arg0, arg1, &[], fuel_limit, pre_root, initial_arena)
    }

    /// [`Self::execute`] with the public argument words `args` after `arg0, arg1`: as many as the
    /// program's entry declares ([`Self::state_abi`]; none under the pinned entries). Under a
    /// state entry the root region runs on the carried inputs `pre_root ++ args`, and
    /// `initial_arena` is the advice the book reads at fixed cells (what it opens `pre_root` with).
    pub fn execute_with_args(
        &self,
        entry_region: u64,
        arg0: u64,
        arg1: u64,
        args: &[u64],
        fuel_limit: u64,
        pre_root: [u64; 4],
        initial_arena: Vec<u64>,
    ) -> Result<SemExecution, SemVmError> {
        self.execute_seated(entry_region, [arg0, arg1], args, fuel_limit, pre_root, initial_arena, None).map(|(exec, _)| exec)
    }

    /// [`Self::execute_with_args`] for a proof under `envelope`. The record that the run returns, whose cell `ret0` is
    /// public, goes to the last cells of the envelope's arena, however many the run used; and the fuel is the envelope's. So the
    /// quantized statement ([`CondSClkEnvelope::quantize_statement`]) has nothing of the run but its roots and outputs.
    pub fn execute_in(
        &self,
        envelope: &CondSClkEnvelope,
        args: &[u64],
        pre_root: [u64; 4],
        initial_arena: Vec<u64>,
    ) -> Result<SemExecution, SemVmError> {
        let room = envelope.arena.ok_or_else(|| SemVmError::InvalidStatement("an envelope without an arena".into()))?;
        let last = trace_capacity(room.log_k)? / 2 - 2;
        let fuel = envelope.resolved_fuel_bucket(self).fuel_envelope;
        let run = |arena, seat| self.execute_seated(0, [0, 0], args, fuel, pre_root, arena, seat);
        let (first, allocs) = run(initial_arena.clone(), None)?;
        let number = allocs.checked_sub(1).ok_or_else(|| SemVmError::Execution("a run that returns no record".into()))?;
        // Before the capacities are filled, whether they hold the run.
        envelope.check_execution_fits_for(self, &first)?;
        let (exec, _) = run(initial_arena, Some((number, last)))?;
        if exec.statement.outcome == SemOutcome::Ok && exec.statement.ret0 != last as u64 {
            return Err(SemVmError::Execution("a run whose last record is not the one it returns".into()));
        }
        Ok(exec)
    }

    /// The execution, and how many records it allocated.
    #[allow(clippy::too_many_arguments)]
    fn execute_seated(
        &self,
        entry_region: u64,
        [arg0, arg1]: [u64; 2],
        args: &[u64],
        fuel_limit: u64,
        pre_root: [u64; 4],
        initial_arena: Vec<u64>,
        seat: Option<(usize, usize)>,
    ) -> Result<(SemExecution, usize), SemVmError> {
        if !initial_arena.len().is_multiple_of(2) {
            return Err(SemVmError::Execution("initial_arena word length must be even (cons pairs)".into()));
        }
        let abi = self.state_abi();
        if args.len() != abi.map_or(0, |a| a.nargs) {
            return Err(SemVmError::Execution(format!(
                "{} public argument words for an entry that declares {}",
                args.len(),
                abi.map_or(0, |a| a.nargs)
            )));
        }
        let mut st = ExecState::new(self.regions.len(), initial_arena, seat);
        // A root-bound entry reads `pre_root` at `arg0` on every outcome.
        if self.opens_pre_root() {
            let ([a, b], [c, d]) = (st.read_cell(arg0)?, st.read_cell(arg0 ^ 1)?);
            if [a, b, c, d] != pre_root {
                return Err(SemVmError::Execution(format!("the hash record at cell {arg0} is not pre_root")));
            }
        }
        let carry: Vec<u64> = if abi.is_some() { pre_root.iter().chain(args).copied().collect() } else { Vec::new() };
        let (ret0, fuel_out, outcome) = self.exec_region(entry_region, arg0, arg1, &carry, fuel_limit, &mut st)?;

        let ok = outcome == SemOutcome::Ok;
        let mut outs = vec![0u64; abi.map_or(0, |a| a.nouts)];
        let post_root = match (self.root_mode, abi) {
            (StateRootMode::RetWord, _) => [ret0, 0, 0, 0],
            (StateRootMode::ArenaHashPtr, _) if !ok => [0u64; 4],
            (StateRootMode::ArenaHashPtr, None) => {
                let [a, b] = st.read_cell(ret0)?;
                let [c, d] = st.read_cell(ret0 ^ 1)?;
                [a, b, c, d]
            }
            // The entry's reads, in the order of its arena ports: the return cell
            // `(root_ptr, outs)`, the two cells of `post_root`'s record, one cons cell per output.
            (StateRootMode::ArenaHashPtr, Some(_)) => {
                let [root_ptr, mut next] = st.read_cell(ret0)?;
                let [a, b] = st.read_cell(root_ptr)?;
                let [c, d] = st.read_cell(root_ptr ^ 1)?;
                for out in &mut outs {
                    [*out, next] = st.read_cell(next)?;
                }
                [a, b, c, d]
            }
        };

        let settled_root = if ok { post_root } else { pre_root };
        debug_assert!(st.pending.iter().flatten().all(Option::is_none), "every chain is finished");
        let activation_counts = st.region_lane_inputs.iter().map(Vec::len).collect();
        let region_lane_inputs = st.region_lane_inputs;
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
            args: args.to_vec(),
            outs,
        };
        let exec = SemExecution {
            statement,
            post_root,
            activation_counts,
            region_lane_inputs,
            arena_words: st.arena_words,
            arena_queries: st.arena_queries,
            hash_ops: st.hash_ops,
        };
        Ok((exec, st.allocs))
    }

    /// Exercise a subroutine with its actual carry width, without interpreting its
    /// return as a state-book receipt. Only tests can ask for the raw return and arena.
    #[cfg(feature = "deterministic-testing")]
    pub fn test_region(
        &self, id: u64, args: [u64; 2], carry: &[u64], fuel: u64, arena: Vec<u64>,
    ) -> Result<(SemOutcome, u64, Vec<u64>), SemVmError> {
        if !arena.len().is_multiple_of(2) {
            return Err(SemVmError::Execution("a partial arena cell".into()));
        }
        let mut state = ExecState::new(self.regions.len(), arena, None);
        let (value, _, outcome) = self.exec_region(id, args[0], args[1], carry, fuel, &mut state)?;
        Ok((outcome, value, state.arena_words))
    }

    /// Run one enabled activation of `region_id` with every enabled effect performed, each call
    /// an activation of its own on an explicit stack of suspended lanes (so the depth of the
    /// calls is bounded by memory, not by the thread's stack). A lane ends callee-first; a chain
    /// (a lane, its adjacent callee, ...) is laid out in its region's table when its head ends
    /// ([`ExecState::lay_chain`]). Each activation runs as a predicted row of that table: a
    /// chain's head as the next free row when it starts, an adjacent callee as its caller's row
    /// plus one; a static read reads the row its target names from that, which must already be
    /// laid out. Returns `(ret0, fuel_out, status)`.
    fn exec_region(
        &self,
        region_id: u64,
        arg0: u64,
        arg1: u64,
        carry: &[u64],
        fuel_in: u64,
        st: &mut ExecState,
    ) -> Result<(u64, u64, SemOutcome), SemVmError> {
        struct Frame<'r> {
            region_id: usize,
            region: &'r SemRegion,
            words: Vec<u64>,
            stage: usize,
            /// The call this activation answers is adjacent.
            adj: bool,
            /// The pending lane of this activation's adjacent callee, once it has ended.
            adj_child: Option<usize>,
            /// The row of its region's table this activation runs as.
            row: usize,
            /// It made a static read.
            read: bool,
        }
        let open = |region_id: u64, inputs: &[u64], adj: bool, row: usize| -> Result<Frame<'_>, SemVmError> {
            let region = self
                .regions
                .get(region_id as usize)
                .ok_or_else(|| SemVmError::Execution(format!("unknown target region_id {region_id}")))?;
            if inputs.len() != 4 + region.carry_words().len() {
                return Err(SemVmError::Execution(format!("a call passes {} carried words to region {region_id}", inputs.len() - 4)));
            }
            Ok(Frame { region_id: region_id as usize, region, words: region.lane_start(inputs), stage: 0, adj, adj_child: None, row, read: false })
        };
        let head_row = |st: &ExecState, region_id: u64| st.region_lane_inputs.get(region_id as usize).map_or(0, Vec::len);
        // lane_start copies the arguments into the frame, so all calls can reuse this buffer.
        let mut inputs: Vec<u64> = [u64::MAX, arg0, arg1, fuel_in].into_iter().chain(carry.iter().copied()).collect();
        let mut stack = vec![open(region_id, &inputs, false, head_row(st, region_id))?];
        loop {
            let top = stack.last_mut().expect("an activation is running");
            let (region, mut stage, row, reader) = (top.region, top.stage, top.row, top.region_id);
            let mut read = false;
            let due = region.lane_advance::<true>(&mut top.words, &mut stage, &mut |eff, words| {
                read |= matches!(eff, SemEffect::Look(_) | SemEffect::TableRead(_));
                self.perform(eff, words, row, reader, st)
            })?;
            top.stage = stage;
            top.read |= read;
            if let Some(call) = due {
                let SemEffect::Call(p) = &region.effects[call] else { unreachable!("only a call is left due") };
                let w = &top.words;
                inputs.clear();
                inputs.extend([u64::MAX, w[p.arg0_word], w[p.arg1_word], w[p.fuel_in_word]]);
                inputs.extend(p.carry_words.iter().map(|&c| w[c]));
                let callee = w[p.callee_word];
                if p.adj && callee != top.region_id as u64 {
                    return Err(SemVmError::Execution("an adjacent call to another region".into()));
                }
                if let Some(target) = p.row0 {
                    if callee != target as u64 {
                        return Err(SemVmError::Execution("a row-0 call to another region than its static target".into()));
                    }
                    if head_row(st, callee) != 0 {
                        return Err(SemVmError::Execution(format!("a row-0 call to region {target}, whose row 0 is already laid out")));
                    }
                }
                let adj = p.adj;
                let row = if adj { row + 1 } else { head_row(st, callee) };
                stack.push(open(callee, &inputs, adj, row)?);
                continue;
            }
            let done = stack.pop().expect("the finished activation");
            let words = &done.words;
            let status = words[region.status_word];
            let outcome =
                SemOutcome::from_u64(status).ok_or_else(|| SemVmError::Execution(format!("invalid status {status}")))?;
            let inputs = region.lane_inputs(words);
            if outcome != SemOutcome::Ok && exec_trace_on() {
                eprintln!("semvm lane ended {outcome:?}: region {} ({}) row {} arg0={} arg1={}",
                    done.region_id, region.name, done.row, inputs[1], inputs[2]);
            }
            let lane = EndedLane {
                inputs,
                record: self.static_reads[done.region_id].source.then(|| region.record.iter().map(|&w| words[w]).collect()),
                next: done.adj_child,
                read_at: done.read.then_some(done.row),
            };
            let ret = (words[region.ret0_word], words[region.fuel_out_word], outcome);
            let pending = if done.adj {
                st.pending[done.region_id].push(Some(lane));
                Some(st.pending[done.region_id].len() - 1)
            } else if stack.is_empty() {
                st.lay_root_chain(done.region_id, lane)?;
                None
            } else {
                st.lay_chain(done.region_id, lane)?;
                None
            };
            match stack.last_mut() {
                None => return Ok(ret),
                Some(parent) => {
                    if done.adj && parent.adj_child.replace(pending.expect("an adjacent lane is pending")).is_some() {
                        return Err(SemVmError::Execution("a lane makes two adjacent calls".into()));
                    }
                    let vals = [ret.0, ret.1, ret.2 as u64];
                    let mut stage = parent.stage;
                    parent.region.lane_resume(&mut parent.words, &mut stage, &vals);
                    parent.stage = stage;
                }
            }
        }
    }

    /// Perform one enabled effect of a lane that runs as row `row` of its region's table: the
    /// values of its oracle words.
    fn perform(&self, eff: &SemEffect, words: &[u64], row: usize, reader: usize, st: &mut ExecState) -> Result<Vec<u64>, SemVmError> {
        #[cfg(not(test))]
        let _ = reader;
        match eff {
            SemEffect::Look(p) => {
                let at = match p.target {
                    StaticTarget::Shift(s) => row + s,
                    StaticTarget::Row(r) => r,
                };
                let rec = st.region_records.get(p.src).and_then(|t| t.get(at)).ok_or_else(|| {
                    SemVmError::Execution(format!("a static read of row {at} of region {} before it is laid out", p.src))
                })?;
                st.fixed_rows[p.src] = true;
                // A keyed read names the lane by its inputs: the record at the row must be on them.
                let keys = [0usize, 1].into_iter().chain(6..p.val_words.len()).filter(|_| p.keyed);
                if let Some(i) = keys.clone().find(|&i| rec[2 + i] != words[p.val_words[i]]) {
                    return Err(SemVmError::Execution(format!(
                        "a static read of row {at} of region {} keyed on other inputs than the lane there ran on (input {i})",
                        p.src
                    )));
                }
                #[allow(unused_mut)]
                let mut vals = if p.keyed { rec[4..8].to_vec() } else { rec[2..].to_vec() };
                #[cfg(test)]
                if let Some((rd, k, r, w, x)) = LOOK_LIE.with(|l| l.get())
                    && (rd, k, r) == (reader, p.src, at)
                {
                    vals[w] ^= x;
                }
                Ok(vals)
            }
            SemEffect::TableRead(p) => {
                let at = match p.target {
                    StaticTarget::Shift(s) => row + s,
                    StaticTarget::Row(r) => r,
                };
                let key = words[p.key_word];
                if key != at as u64 {
                    return Err(SemVmError::Execution(format!("a table read keyed {key} in a lane that runs as row {row}, which reads row {at}")));
                }
                let r = p.rows().nth(at).ok_or_else(|| SemVmError::Execution(format!("a table read of row {at} past its end")))?;
                #[allow(unused_mut)]
                let mut vals = r.to_vec();
                #[cfg(test)]
                if let Some((r, w, x)) = TABLE_LIE.with(|l| l.get())
                    && r == at
                {
                    vals[w] ^= x;
                }
                Ok(vals)
            }
            SemEffect::Call(_) => Err(SemVmError::Execution("a call is an activation of its own".into())),
            SemEffect::Read(p) => Ok(st.read_cell(words[p.addr_word])?.to_vec()),
            SemEffect::Alloc { cells, .. } => {
                // Records of `n` cells are aligned to `n`, so a hash record's second cell is `p ^ 1`.
                let n = cells.len();
                if let Some((_, cell)) = st.seat.filter(|s| s.0 == st.allocs) {
                    if st.arena_words.len() > 2 * cell {
                        return Err(SemVmError::Execution(format!("a record's cell {cell} is taken")));
                    }
                    st.arena_words.resize(2 * cell, 0);
                }
                st.allocs += 1;
                while !(st.arena_words.len() / 2).is_multiple_of(n) {
                    st.arena_words.extend([0, 0]);
                }
                let ptr = st.arena_words.len() / 2;
                for c in cells {
                    let (f, s) = (words[c[1]], words[c[2]]);
                    st.arena_queries.push(((st.arena_words.len() / 2) as u64, [f, s]));
                    st.arena_words.extend([f, s]);
                }
                Ok(vec![ptr as u64])
            }
            SemEffect::Hash(h) => {
                let ins: [u64; 8] = core::array::from_fn(|i| words[h.in_words[i]]);
                let outs = self.hash_kind.hash64(ins);
                st.hash_ops.push((ins, outs));
                Ok(outs.to_vec())
            }
            SemEffect::Mul(m) => {
                let p = mul_u64_to_u128(words[m.a_word], words[m.b_word]);
                Ok(vec![p as u64, (p >> 64) as u64])
            }
            SemEffect::Field { .. } | SemEffect::HashAl { .. } => {
                Err(SemVmError::Execution("a field row or an aligned hash is solved by its lane".into()))
            }
            SemEffect::TwistRd { port, en_word, addr_word, .. } => {
                let tp = self.regions[reader].twist_port(*port)?;
                let k = tp.log_k();
                if words[*en_word] & 1 == 0 {
                    return Ok(vec![0, tp.null_oh()]);
                }
                let a = (words[*addr_word] & ((1u64 << k) - 1)) as usize;
                let mem = st.twist_mem.entry((reader, *port)).or_insert_with(|| vec![0u64; 1 << k]);
                #[allow(unused_mut)]
                let mut rv = mem[a];
                #[cfg(test)]
                if let Some((r, p, nth, x)) = TWIST_LIE.with(|l| l.get())
                    && (r, p) == (reader, *port)
                {
                    if nth == 0 {
                        rv ^= x;
                    }
                    TWIST_LIE.with(|l| l.set(nth.checked_sub(1).map(|nth| (r, p, nth, x))));
                }
                Ok(vec![rv, tp.oh(a as u32)])
            }
            SemEffect::TwistWr { cell, val_word } => {
                let t = words[cell + LANE_CELL_T];
                if t >> 63 == 0 {
                    let tp = self.regions[reader].twist_port_of_cell(*cell)?;
                    let k = tp.log_k();
                    let mem = st.twist_mem.entry((reader, tp.port)).or_insert_with(|| vec![0u64; 1 << k]);
                    mem[(t & ((1u64 << k) - 1)) as usize] = words[*val_word];
                }
                Ok(Vec::new())
            }
        }
    }

    /// The Twist ports' coprocessors of a proof of `shape`: one per port of each active region,
    /// in order of region then port id, each on the cells of its region's own segment.
    fn twist_cos(&self, layout: &Layout, shape: &SemTraceShape) -> Result<Vec<TwistLaneCo>, SemVmError> {
        if skip_check("twist") {
            return Ok(Vec::new());
        }
        let mut cos = Vec::new();
        for (k, (r, opt_lv)) in self.regions.iter().zip(&shape.region_lane_vars).enumerate() {
            let Some(lv) = *opt_lv else { continue };
            for tp in &r.twist_ports {
                let seg = layout.id(&format!("r{k}")).ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
                let co = TwistLaneCo::new(layout, seg, r.system.transparent_word_vars(), lv, tp.base, tp.slot_vars, &tp.digits, dsig_twist::Init::Zero)
                    .map_err(|e| SemVmError::Layout(format!("r{k} Twist port {}: {e:?}", tp.port)))?;
                cos.push(co);
            }
        }
        Ok(cos)
    }

    /// Refuse a proof shape with Twist runs on a path that has no verifier for them (the
    /// fixed-point recursion's recorders and the deferred transparent verifier).
    pub(crate) fn refuse_twist(&self, shape: &SemTraceShape, path: &str) -> Result<(), SemVmError> {
        match self.regions.iter().zip(&shape.region_lane_vars).find(|(r, lv)| lv.is_some() && !r.twist_ports.is_empty()) {
            Some((r, _)) => Err(SemVmError::InvalidProgram(format!("region '{}' has Twist ports, which {path} does not verify", r.name))),
            None => Ok(()),
        }
    }

    /// Replay region `k`'s Twist ports over its filled lanes in the order their coprocessors
    /// read them (lane, then slot), from zero memory. The native execution performed the
    /// accesses in its own order; when that is another order (a port accessed after its lane's
    /// adjacent call, or from two interleaved chains), a read here differs from its cell's
    /// `rv`, and no proof of this table would be accepted.
    fn check_twist_order(&self, k: usize, num_lanes: usize, lanes: &[u64]) -> Result<(), SemVmError> {
        #[cfg(test)]
        if TWIST_REPLAY_OFF.with(|c| c.get()) {
            return Ok(());
        }
        let r = &self.regions[k];
        let stride = r.jit.lane_stride();
        for tp in &r.twist_ports {
            let mask = (1u64 << tp.log_k()) - 1;
            let mut mem = vec![0u64; 1 << tp.log_k()];
            for l in 0..num_lanes {
                for s in 0..1usize << tp.slot_vars {
                    let c = l * stride + tp.base + LANE_CELL_WORDS * s;
                    let (inc, rv, t) = (lanes[c + LANE_CELL_INC], lanes[c + LANE_CELL_RV], lanes[c + LANE_CELL_T]);
                    let a = (t & mask) as usize;
                    if (t >> 63 == 1 && (inc, rv) != (0, 0)) || (t >> 63 == 0 && rv != mem[a]) {
                        return Err(SemVmError::Execution(format!(
                            "region '{}': Twist port {} accessed out of table order (lane {l}, access {s})",
                            r.name, tp.port
                        )));
                    }
                    if t >> 63 == 0 {
                        mem[a] = rv ^ inc;
                    }
                }
            }
        }
        Ok(())
    }

    /// Compute the canonical dynamic [`SemTraceShape`] for an execution under `zk` / `outerlab` flags.
    fn compute_shape(&self, exec: &SemExecution, zk: bool, outerlab: bool) -> SemTraceShape {
        #[cfg(test)]
        if zk && !outerlab && fp_shape_trial::selected(self) {
            let limits = fp_shape_trial::envelope();
            assert_eq!(exec.activation_counts.len(), limits.len());
            assert!(exec.activation_counts.iter().zip(limits).all(|(&n, max)| n <= max));
            assert!(exec.arena_words.len() <= fp_shape_trial::arena_bound());
            return fp_shape_trial::fixed_shape();
        }
        self.shape_of(&SemTileCounts::of(exec), !exec.arena_queries.is_empty(), zk, outerlab)
    }

    /// The shape of a run of so many activations, arena words and hashes. `reads`: the run reads its arena.
    fn shape_of(&self, counts: &SemTileCounts, reads: bool, zk: bool, outerlab: bool) -> SemTraceShape {
        let region_lane_vars: Vec<Option<usize>> = counts
            .activations
            .iter()
            .map(|&n| {
                if n == 0 {
                    None
                } else {
                    Some(n.next_power_of_two().trailing_zeros() as usize)
                }
            })
            .collect();

        let plain_entry = self.entry_system(false);
        let arena_hosts = !self.link_hosts(LinkKind::Arena, &plain_entry, &region_lane_vars).is_empty();
        let hash_hosts = !self.link_hosts(LinkKind::Hash, &plain_entry, &region_lane_vars).is_empty();
        let arena = if !reads && !arena_hosts {
            None
        } else {
            let mut log_k = counts.arena_words.max(4).next_power_of_two().trailing_zeros() as usize;
            if !log_k.is_multiple_of(2) {
                log_k += 1;
            }
            Some(ArenaShape { log_k })
        };

        // Every mode keeps a sponge table (of at least two instances, so a pointer has a bit)
        // whenever an active region has hash ports, as it keeps an arena for arena ports.
        let hash_log_instances = if counts.hash_ops == 0 && !hash_hosts {
            None
        } else {
            Some((counts.hash_ops.max(1).next_power_of_two().trailing_zeros() as usize).max(1))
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

        let tiles = (!zk).then(|| SemTileCounts {
            activations: counts.activations.clone(),
            arena_words: if arena.is_some() { counts.arena_words } else { 0 },
            hash_ops: if hash_log_instances.is_some() { counts.hash_ops } else { 0 },
        });
        let mut shape = SemTraceShape {
            region_lane_vars,
            arena,
            hash_log_instances,
            intmul_log_n,
            outerlab_pad: false,
            tiles,
        };
        if outerlab {
            let trial_layout = self.build_plain_layout(&shape).expect("trial layout");
            if trial_layout.committed_vars() < OUTERLAB_MIN_BIT_VARS {
                shape.outerlab_pad = true;
            }
        }
        shape
    }

    fn validate_shape(&self, shape: &SemTraceShape, zk: bool) -> Result<(), SemVmError> {
        if shape.region_lane_vars.len() != self.regions.len() {
            return Err(SemVmError::InvalidStatement("trace_shape region count mismatch".into()));
        }
        // Check all dimensions before transparent counts or table layouts use them.
        let total_muls = trace_mul_slots(self.regions.iter().zip(&shape.region_lane_vars)
            .map(|(r, &lv)| (r.muls.len(), lv)))?;
        for log in [shape.arena.map(|a| a.log_k), shape.hash_log_instances, shape.intmul_log_n]
            .into_iter().flatten()
        {
            trace_capacity(log)?;
        }
        match (&shape.tiles, zk) {
            (None, true) => {}
            (Some(c), false) => {
                let fits = |n: usize, log: Option<usize>| log.map_or(n == 0, |l| n <= 1usize << l);
                if c.activations.len() != self.regions.len()
                    || c.activations.iter().zip(&shape.region_lane_vars).any(|(&n, lv)| !fits(n, *lv) || (lv.is_some() && n == 0))
                    || !fits(c.arena_words, shape.arena.map(|a| a.log_k))
                    || !fits(c.hash_ops, shape.hash_log_instances)
                {
                    return Err(SemVmError::InvalidStatement("trace_shape counts do not fit its powers of two".into()));
                }
            }
            _ => {
                return Err(SemVmError::InvalidStatement(
                    "a transparent trace_shape carries exact counts and a hiding one none".into(),
                ));
            }
        }
        if shape.region_lane_vars.iter().all(Option::is_none) {
            return Err(SemVmError::InvalidStatement("at least one region must be active".into()));
        }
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
        let entry = self.entry_system(false);
        let active = || self.regions.iter().zip(&shape.region_lane_vars).filter_map(|(r, lv)| lv.map(|_| r));
        if let Some(a) = shape.arena {
            if a.log_k < 2 || !a.log_k.is_multiple_of(2) || a.log_k > 32 {
                return Err(SemVmError::InvalidStatement("invalid arena shape".into()));
            }
        } else if !entry.arena_ports.is_empty() || active().any(|r| !r.arena_ports.is_empty()) {
            // Without an arena there is no pointer link to hold an enabled arena port to a cell.
            return Err(SemVmError::InvalidStatement("active arena ports need an arena".into()));
        }
        if active().any(|r| !r.hash_ports.is_empty()) {
            // Likewise a hash port needs a sponge table of at least two instances to point into.
            if shape.hash_log_instances.is_none_or(|lh| lh < 1) {
                return Err(SemVmError::InvalidStatement("active hash ports need a sponge table".into()));
            }
        }
        // When a lookup call width `w` has zero active target regions, `adjacent_co` links every
        // active caller's width-`w` lookup call ports against an empty `PublicTable` (all-zero
        // record), proving `en == 0` on every lane without allocating pointer columns. The root
        // call needs the entry region active at its record's width (`wire_root_call`).
        // Every active chained region (peeked producer or cross-region unkeyed shift reader) must
        // have a unique active row-0 origin anchor in `shape` (either on entry region 0 or on a
        // single-lane `lv == 0` caller), preventing dead-region or unpinned multi-caller/multi-lane
        // `callRow0` anchors from bypassing `pin_active_row0_anchors` (`H-02`).
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if opt_lv.is_none() {
                continue;
            }
            if self.static_reads[k].needs_chain() && k != 0 {
                let (caller, lv_c, _) = self.static_reads[k].active_anchor(shape).map_err(|count| {
                    let name = &self.regions[k].name;
                    SemVmError::InvalidStatement(if count == 0 {
                        format!("active chained region '{name}' lacks an active row-0 anchor caller in trace_shape")
                    } else {
                        format!("active chained region '{name}' has {count} active row-0 anchor callers; unique origin anchor required")
                    })
                })?;
                if caller != 0 && lv_c != 0 {
                    return Err(SemVmError::InvalidStatement(format!(
                        "active chained region '{}' has multi-lane non-entry anchor caller '{}' (lane_vars={lv_c}); row-0 origin cannot be uniquely pinned",
                        self.regions[k].name, self.regions[caller].name
                    )));
                }
            }
        }
        Ok(())
    }

    /// What a proof's transcript absorbs as its statement (`wire.md` §2.3): the 48-byte program
    /// digest ([`Self::book_digest`]: six words), the active hash kind's domain word and round
    /// count word (one word each), then the public statement values and trace shape as words.
    pub(crate) fn statement_bytes(&self, stmt: &SemVmStatement, shape: &SemTraceShape) -> Vec<u8> {
        let mut out = Vec::new();
        if !skip_check("book") {
            out.extend_from_slice(&self.book_digest);
        }
        out.extend_from_slice(&(self.hash_kind.domain_byte() as u64).to_le_bytes());
        out.extend_from_slice(&(self.hash_kind.rounds() as u64).to_le_bytes());
        out.extend_from_slice(&stmt.to_bytes());
        shape.write_statement_words(&mut out);
        self.write_channel_words(&mut out);
        debug_assert_eq!(out.len() % 8, 0);
        out
    }

    /// Canonical transcript suffix for program registrations with attached channels.
    pub(crate) fn write_channel_words(&self, out: &mut Vec<u8>) {
        if !self.channels.is_empty() {
            // Bind declared zero-column channel topology onto 64-bit transcript words; omitted
            // completely when `self.channels` is empty so existing books keep identical digests.
            out.extend_from_slice(&u64::from_le_bytes(*b"SEMCHAN1").to_le_bytes());
            out.extend_from_slice(&(self.channels.len() as u64).to_le_bytes());
            for ch in &self.channels {
                out.extend_from_slice(&(ch.emit.len() as u64).to_le_bytes());
                for p in &ch.emit {
                    out.extend_from_slice(&(p.region as u64).to_le_bytes());
                    out.extend_from_slice(&(p.en_word as u64).to_le_bytes());
                    out.extend_from_slice(&(p.tuple_words.len() as u64).to_le_bytes());
                    for &w in &p.tuple_words {
                        out.extend_from_slice(&(w as u64).to_le_bytes());
                    }
                }
                out.extend_from_slice(&(ch.recv.len() as u64).to_le_bytes());
                for p in &ch.recv {
                    out.extend_from_slice(&(p.region as u64).to_le_bytes());
                    out.extend_from_slice(&(p.en_word as u64).to_le_bytes());
                    out.extend_from_slice(&(p.tuple_words.len() as u64).to_le_bytes());
                    for &w in &p.tuple_words {
                        out.extend_from_slice(&(w as u64).to_le_bytes());
                    }
                }
            }
        }
    }

    /// Build zero-column [`ChannelCo`] instances over the active region segments in `layout`.
    /// Untaken regions (`region_lane_vars[k] == None`) become [`ChannelPort::inactive`] (`0` prover
    /// work and `0` claims). Adds `0` segments and `0` committed bits to `layout`.
    fn channel_cos(&self, layout: &Layout, shape: &SemTraceShape) -> Result<Vec<ChannelCo>, SemVmError> {
        if self.channels.is_empty() {
            return Ok(Vec::new());
        }
        let inactive_seg = layout.id("entry").ok_or_else(|| SemVmError::Layout("missing entry seg".into()))?;
        let build_port = |p: &SemChannelPort| -> Result<ChannelPort, SemVmError> {
            match shape.region_lane_vars.get(p.region).copied().flatten() {
                Some(lv) => {
                    let seg = layout
                        .id(&format!("r{}", p.region))
                        .ok_or_else(|| SemVmError::Layout(format!("missing r{} seg", p.region)))?;
                    let wv = self.regions[p.region].system.transparent_word_vars();
                    ChannelPort::from_word_layout(seg, 1usize << lv, wv, p.en_word, 0, &p.tuple_words)
                        .map_err(|e| SemVmError::Layout(format!("channel port r{}: {e:?}", p.region)))
                }
                None => Ok(ChannelPort::inactive(inactive_seg)),
            }
        };
        let mut out = Vec::with_capacity(self.channels.len());
        for spec in &self.channels {
            let emit = spec.emit.iter().map(&build_port).collect::<Result<Vec<_>, _>>()?;
            let recv = spec.recv.iter().map(&build_port).collect::<Result<Vec<_>, _>>()?;
            out.push(
                ChannelCo::new(emit, recv)
                    .map_err(|e| SemVmError::Layout(format!("channel '{}': {e:?}", spec.name)))?,
            );
        }
        Ok(out)
    }

    /// The plain table's layout. With exact counts ([`SemTileCounts`]) its segments are cut by
    /// them: a region's lanes are `word_count` live words of `2^wv` by its activations, the padding
    /// lane repeated; a pointer segment's lanes are its ports by the host's activations; the sponge
    /// is 25 live words of 32 by its hashes, the zero-message instance repeated, by the two
    /// halves; the arena its words. The entry, the multiplier and the OuterLab71 pad are whole.
    ///
    /// A region with a field block ([`FieldBlock`]) has lanes of two parts, each by the
    /// activations: the body's words, and the slot block as five limbs of eight words by the live
    /// slots at the block's index in the lane. What lies between and after them (the gap up to
    /// the aligned block, the slots' tails, the unused slots) is in no part: it reads zero and is
    /// not committed.
    ///
    /// The counts are cut as coarsely as leaves the committed table no larger than their exact
    /// extents would make it ([`PlainCuts::settle`]): the words of a lane, the two ranges of a
    /// field block, the lanes of a region, of its pointer segments and of its companions, the
    /// sponge's instances and the arena's words. A coarser cut is fewer pieces for more committed
    /// words; a table twice the size is never worth them. What a coarser cut commits past a count
    /// is what the table already holds below it: a word of a lane that no row, record, effect or
    /// port names is committed and unconstrained wherever it lies, and a lane, a sponge instance
    /// or an arena word past the count is one more of those the rows hold of, as a larger count
    /// would have made it. The ports of a pointer segment, the limbs of a slot and the 25 words
    /// of a sponge state are not cut: the positions past them are read as zero.
    /// The last wire reads the exact layout used by VM proving.
    pub fn build_plain_layout(&self, shape: &SemTraceShape) -> Result<Layout, SemVmError> {
        #[cfg(any(test, feature = "deterministic-testing"))]
        PLAIN_LAYOUTS.set(PLAIN_LAYOUTS.get() + 1);
        let cuts = self.plain_cuts(shape)?;
        cuts.layout(&cuts.settle())
    }

    /// The segments of [`Self::build_plain_layout`] with their live ranges uncut.
    fn plain_cuts(&self, shape: &SemTraceShape) -> Result<PlainCuts, SemVmError> {
        let entry = self.entry_system(false);
        let tiles = shape.tiles.as_ref();
        let ladders = core::cell::RefCell::new(Vec::new());
        // An axis of `2^vars` entries with the live range `0 .. n`, which a cut may extend up to
        // `limit`. Without counts every segment is whole (`seg` below).
        let range = |vars: usize, n: usize, limit: usize, repeat: bool| -> PlainAxis {
            if tiles.is_none() || vars == 0 {
                return PlainAxis::Fixed(Axis { vars, live: 1 << vars, pad: Pad::Zero });
            }
            let mut ladders = ladders.borrow_mut();
            ladders.push(cut_ladder(vars, n, limit, repeat));
            let range = ladders.len() - 1;
            if repeat { PlainAxis::Repeat { vars, range } } else { PlainAxis::Zero { vars, range } }
        };
        let lanes = |vars: usize, n: usize| range(vars, n, 1 << vars, true);
        let fixed = PlainAxis::Fixed;
        // Axes of a segment of `vars` variables; whole without counts. Axes without variables drop.
        let seg = |vars: usize, axes: Vec<PlainAxis>| -> Result<Vec<PlainAxis>, SemVmError> {
            let axes = if tiles.is_some() { axes } else { vec![fixed(Axis::whole(vars - 6))] };
            let axes: Vec<PlainAxis> = axes.into_iter().filter(|a| a.vars() > 0).collect();
            if 6 + axes.iter().map(PlainAxis::vars).sum::<usize>() != vars {
                return Err(SemVmError::Layout(format!("axes do not cover a segment of {vars} variables")));
            }
            Ok(axes)
        };
        let acts = |k: usize| tiles.map_or(0, |c| c.activations[k]);
        let host_axes = |host: &LinkHostSpec| {
            let pv = host.ports.len().max(1).next_power_of_two().trailing_zeros() as usize;
            seg(host.ptr_seg_vars(), vec![fixed(Axis::zero(pv, host.ports.len())), lanes(host.lane_vars, host.region.map_or(1, acts))])
        };
        let whole = |vars: usize| -> Vec<PlainAxis> { (vars > 6).then(|| fixed(Axis::whole(vars - 6))).into_iter().collect() };
        // Each segment's parts: one, but for the lanes of a region with a field block.
        let mut specs: Vec<(String, Vec<Vec<PlainAxis>>)> = vec![("entry".into(), vec![whole(WordAndCo::segment_vars(&entry.sys))])];
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                let r = &self.regions[k];
                let sys = &r.system;
                let (vars, wv, lanes) = (SimdWordAndCo::segment_vars(sys, lv), sys.transparent_word_vars(), lanes(lv, acts(k)));
                let parts = match r.field.as_ref().filter(|_| tiles.is_some()) {
                    None => vec![seg(vars, vec![range(wv, sys.word_count, 1 << wv, false), lanes])?],
                    Some(fb) => {
                        let (limb_vars, sv) = (SLOT_WORD_STRIDE.trailing_zeros() as usize, fb.system.slot_vars);
                        let block_vars = wv.checked_sub(limb_vars + sv).ok_or_else(|| SemVmError::Layout(format!("r{k}: slot block larger than the lane")))?;
                        let slots = vec![
                            fixed(Axis::zero(limb_vars, SLOT_LIMBS)),
                            range(sv, fb.live_slots, fb.system.num_slots(), false),
                            fixed(Axis::only(block_vars, fb.slot_base / fb.block_words())),
                            lanes,
                        ];
                        vec![seg(vars, vec![range(wv, fb.body_words, fb.slot_base, false), lanes])?, seg(vars, slots)?]
                    }
                };
                specs.push((format!("r{k}"), parts));
            }
        }
        if let Some(a) = shape.arena {
            specs.push(("arena".into(), vec![seg(6 + a.log_k, vec![range(a.log_k, tiles.map_or(0, |c| c.arena_words), 1 << a.log_k, false)])?]));
            for host in self.link_hosts(LinkKind::Arena, &entry, &shape.region_lane_vars) {
                specs.push((host.ptr_seg.clone(), vec![host_axes(&host)?]));
            }
        }
        if let Some(lh) = shape.hash_log_instances {
            let axes = vec![fixed(Axis::zero(4, 12)), lanes(lh, tiles.map_or(0, |c| c.hash_ops))];
            specs.push(("keccak".into(), vec![seg(KeccakSpongeIoCo::vars(1usize << lh), axes)?]));
            for host in self.link_hosts(LinkKind::Hash, &entry, &shape.region_lane_vars) {
                specs.push((host.ptr_seg.clone(), vec![host_axes(&host)?]));
            }
        }
        let active_widths = self.active_record_widths(&shape.region_lane_vars);
        for w in self.exec_widths() {
            if active_widths.contains(&w) {
                for host in self.link_hosts(LinkKind::Exec(w), &entry, &shape.region_lane_vars) {
                    specs.push((host.ptr_seg.clone(), vec![host_axes(&host)?]));
                }
            }
        }
        for c in self.companions(&shape.region_lane_vars) {
            let axes = vec![fixed(Axis::zero(4, 12)), lanes(c.lane_vars, acts(c.region))];
            specs.push((c.seg(), vec![seg(KeccakSpongeIoCo::vars(1usize << c.lane_vars), axes)?]));
        }
        if let Some(lm) = shape.intmul_log_n {
            specs.push(("intmul".into(), vec![whole(intmul_segment_vars(lm))]));
            specs.push(("intmulmask".into(), vec![whole(MulShape::WORD.mask_segment_vars())]));
        }
        if shape.outerlab_pad {
            specs.push(("outerlab_pad".into(), vec![whole(OUTERLAB_MIN_BIT_VARS)]));
        }
        Ok(PlainCuts { specs, ladders: ladders.into_inner() })
    }

    /// The hosts of a pointer link: the entry (arena ports only) and every active region with
    /// ports of that kind. Arena ports are `(en, addr, val)`; hash ports `(en, in[0..8],
    /// out[0..4])`; call ports read the activation record of [`Self::exec_parts`] with `en` as its
    /// first value. The entry's root call is no port: the wiring copies its record to lane 0 of
    /// the entry region ([`Self::wire_root_call`]). A host's segment is the same in every mode:
    /// the entry's words, or a region's `2^lv` lanes of `2^wv` words.
    fn link_hosts(&self, kind: LinkKind, entry: &EntrySystem, region_lane_vars: &[Option<usize>]) -> Vec<LinkHostSpec> {
        let prefix = kind.prefix();
        let entry_ports = match kind {
            LinkKind::Arena => entry.arena_ports.clone(),
            LinkKind::Hash | LinkKind::Exec(_) => Vec::new(),
        };
        let mut hosts = Vec::new();
        if !entry_ports.is_empty() {
            hosts.push(LinkHostSpec {
                seg: "entry".into(),
                ptr_seg: format!("{prefix}_entry"),
                region: None,
                lane_vars: 0,
                stride_vars: WordAndCo::segment_vars(&entry.sys),
                ports: entry_ports,
            });
        }
        for (k, (r, opt_lv)) in self.regions.iter().zip(region_lane_vars).enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let ports = match kind {
                LinkKind::Arena => r.arena_ports.clone(),
                LinkKind::Hash => r.hash_ports.clone(),
                LinkKind::Exec(w) => r.exec_ports.iter().filter(|p| p.val_words.len() == w).cloned().collect(),
            };
            if !ports.is_empty() {
                let wv = r.system.transparent_word_vars();
                hosts.push(LinkHostSpec {
                    seg: format!("r{k}"),
                    ptr_seg: format!("{prefix}{k}"),
                    region: Some(k),
                    lane_vars: lv,
                    stride_vars: 6 + wv,
                    ports,
                });
            }
        }
        hosts
    }

    /// The exec link's target: one part per active region, whose records are its lanes
    /// `(en, region_id, arg0, arg1, fuel_in, ret0, fuel_out, status)` as
    /// `(segment, entry_vars, slot_vars, column bit offsets)`. A call port reads the activation it
    /// calls through its pointer (see `notes/pointer-link.md`, section 5).
    ///
    /// A part is exactly the `2^lv` lanes the region's circuit constrains, which in every mode is
    /// the region's whole segment. Words that no circuit constrains must stay outside every part:
    /// a part that reached them would let a call read a record the prover wrote freely
    /// (`notes/pointer-link.md`, section 8; Lean
    /// `PanZk.Zkvm.ExecLookup.tooth_unconstrained_lane_forges`).
    /// Only the regions whose record has `width` words are parts of that width's link.
    fn exec_parts(&self, region_lane_vars: &[Option<usize>], width: usize) -> Vec<(String, usize, usize, Vec<usize>)> {
        self.regions
            .iter()
            .zip(region_lane_vars)
            .enumerate()
            .filter_map(|(k, (r, opt_lv))| {
                let lv = (*opt_lv)?;
                if r.record.len() != width {
                    return None;
                }
                let wv = r.system.transparent_word_vars();
                Some((format!("r{k}"), lv, 6 + wv, r.record.iter().map(|&w| w << 6).collect()))
            })
            .collect()
    }

    /// A shape query needs only widths. Materialize column offsets only for an actual link.
    fn active_record_widths(&self, lanes: &[Option<usize>]) -> BTreeSet<usize> {
        self.regions.iter().zip(lanes).filter_map(|(r, lv)| lv.map(|_| r.record.len())).collect()
    }

    /// Ports with no active target must read the empty public table. Group just those
    /// ports in one pass, retaining ascending width and program order within each width.
    fn empty_target_ports(r: &SemRegion, active: &BTreeSet<usize>) -> BTreeMap<usize, Vec<LinkPort>> {
        let mut groups = BTreeMap::<usize, Vec<LinkPort>>::new();
        for p in &r.exec_ports {
            let w = p.val_words.len();
            if !active.contains(&w) {
                groups.entry(w).or_default().push(p.clone());
            }
        }
        groups
    }

    /// The record widths of the lookup call ports of the book's regions.
    fn exec_widths(&self) -> Vec<usize> {
        let mut ws: Vec<usize> = self.regions.iter().flat_map(|r| r.exec_ports.iter().map(|p| p.val_words.len())).collect();
        ws.sort_unstable();
        ws.dedup();
        ws
    }

    /// The companion tables of the active regions' aligned sponge ports (a permutation port has
    /// none: [`Self::perm_co`] proves it on the region's own words).
    fn companions(&self, region_lane_vars: &[Option<usize>]) -> Vec<Companion> {
        let mut out = Vec::new();
        for (k, (r, opt_lv)) in self.regions.iter().zip(region_lane_vars).enumerate() {
            let Some(lv) = *opt_lv else { continue };
            for (j, p) in r.aligned_ports.iter().enumerate() {
                if p.val_words.len() != 50 {
                    out.push(Companion { region: k, port: j, lane_vars: lv });
                }
            }
        }
        out
    }

    /// The static links of the active regions: each region's adjacent ports against its next lane
    /// (with the single-chain check where some region reads this one by position), and its static
    /// reads, grouped by source region and target row, against the source's table (another
    /// region's, or its own). A test may switch a kind off (`skip_check`).
    fn adjacent_co(&self, layout: &Layout, shape: &SemTraceShape) -> Result<Option<AdjacentLinkCo>, SemVmError> {
        let seg_of = |k: usize| layout.id(&format!("r{k}")).ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")));
        let active_widths = self.active_record_widths(&shape.region_lane_vars);
        let mut hosts = Vec::new();
        for (k, (r, opt_lv)) in self.regions.iter().zip(&shape.region_lane_vars).enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let stride_vars = 6 + r.system.transparent_word_vars();
            if !r.adj_ports.is_empty() && !skip_check("adjacent") {
                hosts.push(AdjacentHost {
                    seg: seg_of(k)?,
                    lane_vars: lv,
                    stride_vars,
                    target: StaticTarget::Shift(1),
                    source: RecordSource::Host,
                    record: r.record.clone(),
                    ports: r.adj_ports.clone(),
                    chain: self.static_reads[k].needs_chain() && !skip_check("chain"),
                });
            }
            if !skip_check("exec") {
                for (w, ports) in Self::empty_target_ports(r, &active_widths) {
                    hosts.push(AdjacentHost {
                        seg: seg_of(k)?,
                        lane_vars: lv,
                        stride_vars,
                        target: StaticTarget::Row(0),
                        source: RecordSource::Public(std::sync::Arc::new(PublicTable {
                            lane_vars: 0,
                            rows: Vec::new(),
                        })),
                        record: (0..w).collect(),
                        ports,
                        chain: false,
                    });
                }
            }
            if skip_check("static") {
                continue;
            }
            let mut groups: Vec<(usize, StaticTarget, Vec<LinkPort>)> = Vec::new();
            // Only the vector determines emission order. Row(n) and Shift(n) are distinct.
            let mut group_index = HashMap::new();
            for e in &r.effects {
                let (src, target, lp) = match e {
                    SemEffect::Look(p) => (p.src, p.target, p.link_port()),
                    SemEffect::Call(p) if !p.adj && p.row0.is_some() => {
                        (p.row0.unwrap(), StaticTarget::Row(0), p.link_port())
                    }
                    _ => continue,
                };
                let key = match target {
                    StaticTarget::Row(n) => (src, false, n),
                    StaticTarget::Shift(n) => (src, true, n),
                };
                let idx = *group_index.entry(key).or_insert_with(|| {
                    groups.push((src, target, Vec::new()));
                    groups.len() - 1
                });
                groups[idx].2.push(lp);
            }
            if !skip_check("table") {
                for e in &r.effects {
                    let SemEffect::TableRead(p) = e else { continue };
                    hosts.push(AdjacentHost {
                        seg: seg_of(k)?,
                        lane_vars: lv,
                        stride_vars,
                        target: p.target,
                        source: RecordSource::Public(p.table.clone()),
                        record: (0..2 + p.val_words.len()).collect(),
                        ports: vec![p.link_port()],
                        chain: false,
                    });
                }
            }
            for (src, target, ports) in groups {
                let (source, record) = if src == k {
                    (RecordSource::Host, self.regions[src].record.clone())
                } else if let Some(slv) = shape.region_lane_vars.get(src).copied().flatten() {
                    (
                        RecordSource::Segment(StaticSource {
                            seg: seg_of(src)?,
                            lane_vars: slv,
                            stride_vars: 6 + self.regions[src].system.transparent_word_vars(),
                        }),
                        self.regions[src].record.clone(),
                    )
                } else {
                    // Untaken source region (0 lanes): link against an empty public table whose
                    // record is all-zero, proving that every port targeting `src` has `en == 0`.
                    (
                        RecordSource::Public(std::sync::Arc::new(PublicTable { lane_vars: 0, rows: Vec::new() })),
                        (0..self.regions[src].record.len()).collect(),
                    )
                };
                hosts.push(AdjacentHost { seg: seg_of(k)?, lane_vars: lv, stride_vars, target, source, record, ports, chain: false });
            }
        }
        if hosts.is_empty() {
            return Ok(None);
        }
        AdjacentLinkCo::new(layout, hosts).map(|co| Some(co.bound())).map_err(|e| SemVmError::Layout(format!("adjacent link: {e:?}")))
    }

    /// A companion's target part: transparently the 12 I/O words (`0..8` input, `8..12` digest)
    /// of [`KeccakSpongeIoCo`]; in hiding mode (`zk = true`) the instance slot offsets of
    /// [`keccak_zk_system`].
    fn companion_part(&self, layout: &Layout, c: &Companion, zk: bool) -> Result<TargetPart, SemVmError> {
        let seg = layout.id(&c.seg()).ok_or_else(|| SemVmError::Layout(format!("missing {} seg", c.seg())))?;
        let (slot_vars, columns) = if zk {
            let (_, stride_vars) = keccak_zk_instance(self.hash_kind);
            let (ins, outs) = keccak_zk_record_words(self.hash_kind);
            (6 + stride_vars, ins.iter().chain(&outs).map(|&w| w << 6).collect())
        } else {
            let slot_vars = KeccakSpongeIoCo::SLOT_VARS;
            (slot_vars, (0..12).map(|j| j << 6).collect())
        };
        Ok(TargetPart { seg, entry_vars: c.lane_vars, slot_vars, columns })
    }

    /// The aligned link of the active regions with aligned ports, each port against its companion.
    fn aligned_co(&self, layout: &Layout, shape: &SemTraceShape) -> Result<Option<AlignedLinkCo>, SemVmError> {
        self.aligned_co_mode(layout, shape, false)
    }

    fn aligned_co_mode(&self, layout: &Layout, shape: &SemTraceShape, zk: bool) -> Result<Option<AlignedLinkCo>, SemVmError> {
        let comps = self.companions(&shape.region_lane_vars);
        let mut hosts: Vec<AlignedHost> = Vec::new();
        for c in &comps {
            let r = &self.regions[c.region];
            let port = AlignedPort { val_words: r.aligned_ports[c.port].val_words.clone(), target: self.companion_part(layout, c, zk)? };
            let seg = layout.id(&format!("r{}", c.region)).ok_or_else(|| SemVmError::Layout("missing region seg".into()))?;
            match hosts.last_mut() {
                Some(h) if h.seg == seg => h.ports.push(port),
                _ => hosts.push(AlignedHost { seg, lane_vars: c.lane_vars, stride_vars: 6 + r.system.transparent_word_vars(), ports: vec![port] }),
            }
        }
        if hosts.is_empty() {
            return Ok(None);
        }
        AlignedLinkCo::new(layout, hosts).map(|co| Some(co.bound())).map_err(|e| SemVmError::Layout(format!("aligned link: {e:?}")))
    }

    /// Fill every hiding companion table from its region's lanes (padding included): lane `u` of
    /// [`keccak_zk_system`] in segment `al<k>_<p>` is the sponge of lane `u`'s input words. The
    /// regions batch proves the rows ([`Self::build_ragged_regions_co`]).
    fn fill_zk_companions(&self, layout: &Layout, shape: &SemTraceShape, words: &mut [u64]) -> Result<(), SemVmError> {
        for c in &self.companions(&shape.region_lane_vars) {
            let r = &self.regions[c.region];
            let rseg = layout.id(&format!("r{}", c.region)).ok_or_else(|| SemVmError::Layout("missing region seg".into()))?;
            let lane_words = 1usize << r.system.transparent_word_vars();
            let in_words = &r.aligned_ports[c.port].val_words[..8];
            let cseg = layout.id(&c.seg()).ok_or_else(|| SemVmError::Layout(format!("missing {} seg", c.seg())))?;
            let [source, dest] = words.get_disjoint_mut([layout.word_range(rseg), layout.word_range(cseg)])
                .map_err(|_| SemVmError::Layout("invalid companion or region range".into()))?;
            let msgs = (0..1usize << c.lane_vars)
                .map(|u| core::array::from_fn(|i| source[u * lane_words + in_words[i]]));
            fill_keccak_zk_witness(self.hash_kind, dest, msgs);
        }
        Ok(())
    }

    /// The sponge coprocessor of a companion table.
    fn companion_co(&self, layout: &Layout, c: &Companion) -> Result<KeccakSpongeIoCo, SemVmError> {
        let seg = layout.id(&c.seg()).ok_or_else(|| SemVmError::Layout(format!("missing {} seg", c.seg())))?;
        KeccakSpongeIoCo::new(self.hash_kind.variant(), seg, 1usize << c.lane_vars, self.hash_kind.domain_byte())
            .map_err(|e| SemVmError::Layout(format!("companion sponge: {e:?}")))
    }

    /// Every permutation port of every active region, proved on the region's own words by one
    /// Keccak-GKR ([`KeccakInPlaceCo`]): the port's 25 input and 25 output words are the
    /// instance, with no companion table and no link.
    fn perm_co(&self, layout: &Layout, shape: &SemTraceShape) -> Result<Option<KeccakInPlaceCo>, SemVmError> {
        let mut hosts = Vec::new();
        for (k, (r, opt_lv)) in self.regions.iter().zip(&shape.region_lane_vars).enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let ports: Vec<PermPort> = r
                .aligned_ports
                .iter()
                .filter(|p| p.val_words.len() == 50)
                .map(|p| PermPort { in_words: p.val_words[..25].to_vec(), out_words: p.val_words[25..].to_vec() })
                .collect();
            if ports.is_empty() {
                continue;
            }
            let seg = layout.id(&format!("r{k}")).ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
            hosts.push(PermHost { seg, lane_vars: lv, stride_vars: 6 + r.system.transparent_word_vars(), ports });
        }
        if hosts.is_empty() {
            return Ok(None);
        }
        KeccakInPlaceCo::new(layout, self.hash_kind.variant(), hosts).map(|co| Some(co.bound())).map_err(|e| SemVmError::Layout(format!("permutations: {e:?}")))
    }

    /// Write every companion table from its region's lanes (all of them, padding included): the
    /// instance of lane `u` is the aligned hash of lane `u`'s input words.
    fn fill_companions(&self, layout: &Layout, shape: &SemTraceShape, words: &mut [u64]) -> Result<(), SemVmError> {
        for c in self.companions(&shape.region_lane_vars) {
            let r = &self.regions[c.region];
            let rseg = layout.id(&format!("r{}", c.region)).ok_or_else(|| SemVmError::Layout("missing region seg".into()))?;
            let lane_words = 1usize << r.system.transparent_word_vars();
            let SemEffect::HashAl { in_words, .. } = r
                .effects
                .iter()
                .filter(|e| matches!(e, SemEffect::HashAl { .. }))
                .nth(c.port)
                .ok_or_else(|| SemVmError::Layout("aligned port without its effect".into()))?
            else {
                unreachable!("filtered to aligned hashes")
            };
            let co = self.companion_co(layout, &c)?;
            let [source, dest] = words.get_disjoint_mut([layout.word_range(rseg), layout.word_range(co.seg)])
                .map_err(|_| SemVmError::Layout("invalid companion or region range".into()))?;
            sponge_fill::fill(self.hash_kind, co.instances, dest, |u| {
                core::array::from_fn(|i| source[u * lane_words + in_words[i]])
            });
        }
        Ok(())
    }

    /// The target and hosts of the lookups of one kind of port: arena ports into the `"arena"`
    /// segment's words, hash ports into the `"keccak"` segment's instance records (8 input words,
    /// then 4 output words). Transparently the records are the 12 contiguous I/O words of
    /// [`KeccakSpongeIoCo`]; in the hiding mode (`zk`) they are the tiled sponge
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
                arena_target(id("arena")?, a.log_k)
            }
            LinkKind::Hash => {
                let Some(lh) = shape.hash_log_instances else { return Ok(None) };
                let (slot_vars, columns) = if zk {
                    let (_, stride_vars) = keccak_zk_instance(self.hash_kind);
                    let (ins, outs) = keccak_zk_record_words(self.hash_kind);
                    (6 + stride_vars, ins.iter().chain(&outs).map(|&w| w << 6).collect())
                } else {
                    let slot_vars = KeccakSpongeIoCo::SLOT_VARS;
                    (slot_vars, (0..12).map(|j| j << 6).collect())
                };
                LinkTarget::records(vec![TargetPart { seg: id("keccak")?, entry_vars: lh, slot_vars, columns }])
            }
            LinkKind::Exec(w) => {
                let parts = self
                    .exec_parts(&shape.region_lane_vars, w)
                    .into_iter()
                    .map(|(seg, entry_vars, slot_vars, columns)| Ok(TargetPart { seg: id(&seg)?, entry_vars, slot_vars, columns }))
                    .collect::<Result<Vec<_>, SemVmError>>()?;
                if parts.is_empty() {
                    return Ok(None);
                }
                LinkTarget::records(parts)
            }
        };
        let hosts = self
            .link_hosts(kind, entry, &shape.region_lane_vars)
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
        PointerLinkCo::new(layout, target, hosts)
            .map(|co| Some(co.bound().shared_batches()))
            .map_err(|e| SemVmError::Layout(format!("{kind:?} link: {e:?}")))
    }

    /// The call/return links, one per record width that an active region's lookup call has, in
    /// order of width: every call port reads the record of the activation it starts. A book
    /// without lookup calls has none. The same in both modes (only the hash target differs
    /// between [`Self::build_link`] and [`Self::build_zk_link`]).
    fn exec_links(&self, layout: &Layout, entry: &EntrySystem, shape: &SemTraceShape) -> Result<Vec<PointerLinkCo>, SemVmError> {
        let mut out = Vec::new();
        for w in self.exec_widths() {
            if let Some(co) = self.build_link(LinkKind::Exec(w), layout, entry, shape)? {
                out.push(co);
            }
        }
        Ok(out)
    }

    /// The hiding lookups of one kind of port ([`Self::link_parts`] with `zk = true` so the hash
    /// target matches the hiding sponge layout), run via [`ZkSlabProver::run_hidden`].
    fn build_zk_link(
        &self,
        kind: LinkKind,
        layout: &Layout,
        entry: &EntrySystem,
        shape: &SemTraceShape,
    ) -> Result<Option<PointerLinkCo>, SemVmError> {
        let Some((target, hosts)) = self.link_parts(kind, layout, entry, shape, true)? else { return Ok(None) };
        let co = PointerLinkCo::new(layout, target, hosts)
            .map_err(|e| SemVmError::Layout(format!("{kind:?} zk link: {e:?}")))?
            .bound()
            .shared_batches();
        Ok(Some(co))
    }

    /// The Keccak sponge coprocessor of `2^lh` hash instances.
    fn sponge_co(&self, layout: &Layout, lh: usize) -> Result<KeccakSpongeIoCo, SemVmError> {
        let kseg = layout.id("keccak").ok_or_else(|| SemVmError::Layout("missing keccak seg".into()))?;
        KeccakSpongeIoCo::new(self.hash_kind.variant(), kseg, 1usize << lh, self.hash_kind.domain_byte())
            .map_err(|e| SemVmError::Layout(format!("keccak: {e:?}")))
    }

    /// The word system of this program's plain (not oblivious) entry circuit.
    pub(crate) fn plain_entry_system(&self) -> &WordSystem {
        &self.entry_system(false).sys
    }

    /// The word systems of the regions batch in its order ([`Self::build_ragged_regions_co`]): the
    /// plain entry circuit, every active region's, then, in a hiding proof, the sponge's
    /// ([`keccak_zk_system`]) when it has hashes and once more for each aligned-sponge companion.
    pub(crate) fn regions_batch_systems(&self, shape: &SemTraceShape, hiding: bool) -> Vec<&WordSystem> {
        let mut systems = vec![self.plain_entry_system()];
        systems.extend(self.regions.iter().zip(&shape.region_lane_vars).filter(|(_, lv)| lv.is_some()).map(|(r, _)| &r.system));
        if hiding {
            let sponges = usize::from(shape.hash_log_instances.is_some()) + self.companions(&shape.region_lane_vars).len();
            systems.extend(core::iter::repeat_n(keccak_zk_system(self.hash_kind), sponges));
        }
        systems
    }

    /// Every word system [`Self::regions_batch_systems`] can name for some shape: the plain entry
    /// circuit, every region's and the hiding sponge's. A receiver registers their wiring and
    /// constant matrices from the book alone.
    pub(crate) fn batch_word_systems(&self) -> impl Iterator<Item = &WordSystem> {
        core::iter::once(self.plain_entry_system())
            .chain(self.regions.iter().map(|r| &r.system))
            .chain(core::iter::once(keccak_zk_system(self.hash_kind)))
    }

    /// The word system of the hiding sponge's rows ([`keccak_zk_system`] of the book's hash).
    pub(crate) fn hiding_sponge_system(&self) -> &'static WordSystem {
        keccak_zk_system(self.hash_kind)
    }

    /// How many aligned-sponge companions a proof whose regions have `region_lane_vars` lanes
    /// carries: each is a region of a hiding proof's regions batch.
    pub(crate) fn companion_count(&self, region_lane_vars: &[Option<usize>]) -> usize {
        self.companions(region_lane_vars).len()
    }

    /// The regions batch: one [`RaggedSimdWordAndCo`] over the entry's rows (region 0, one lane
    /// of the entry circuit in the `"entry"` segment), every active region's lanes, and, for a
    /// hiding proof, the sponge's word rows (one lane of [`keccak_zk_system`] per hash instance)
    /// in the `"keccak"` segment when it has hashes, then each aligned-sponge companion's
    /// (one lane per lane of its region) in its `al<k>_<p>` segment. Their rows share one outer
    /// sum-check; each keeps its own inner sum-check and claim.
    fn build_ragged_regions_co<'a>(
        &'a self,
        layout: &Layout,
        shape: &SemTraceShape,
        entry: &'a EntrySystem,
        hiding: bool,
    ) -> Result<RaggedSimdWordAndCo<'a>, SemVmError> {
        let entry_seg = layout.id("entry").ok_or_else(|| SemVmError::Layout("missing entry seg".into()))?;
        let mut specs = vec![RaggedRegionSpec::new(entry_seg, 0, &entry.sys)];
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                let seg = layout
                    .id(&format!("r{k}"))
                    .ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
                specs.push(RaggedRegionSpec::new(seg, lv, &self.regions[k].system));
            }
        }
        if hiding {
            if let Some(lh) = shape.hash_log_instances {
                let seg = layout.id("keccak").ok_or_else(|| SemVmError::Layout("missing keccak seg".into()))?;
                specs.push(RaggedRegionSpec::new(seg, lh, keccak_zk_system(self.hash_kind)));
            }
            for c in self.companions(&shape.region_lane_vars) {
                let seg = layout.id(&c.seg()).ok_or_else(|| SemVmError::Layout(format!("missing {} seg", c.seg())))?;
                specs.push(RaggedRegionSpec::new(seg, c.lane_vars, keccak_zk_system(self.hash_kind)));
            }
        }
        RaggedSimdWordAndCo::bound(layout, &specs)
            .map_err(|e| SemVmError::Layout(format!("ragged regions: {e:?}")))
    }

    /// One [`SimdBinExtMulCo`] per active region with a field system, on the region's own segment:
    /// its lanes are the region's lanes, its slots the block at `slot_base`.
    fn field_cos<'a>(&'a self, layout: &Layout, shape: &SemTraceShape) -> Result<Vec<SimdBinExtMulCo<'a>>, SemVmError> {
        let mut cos = Vec::new();
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            let (Some(lv), Some(fb)) = (*opt_lv, &self.regions[k].field) else { continue };
            let seg = layout.id(&format!("r{k}")).ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
            let seg_vars = layout.segments()[seg.0].vars;
            let co = SimdBinExtMulCo::from_seg_bound(layout, seg, &fb.system, lv, seg_vars - lv, fb.slot_base / fb.block_words())
                .map_err(|e| SemVmError::Layout(format!("field r{k}: {e:?}")))?;
            cos.push(co);
        }
        Ok(cos)
    }

    /// The hiding table's entry system and layout. Word segments (`entry`, `r<k>`, the sponge's
    /// `keccak`, aligned-sponge companions `al<k>_<p>`), field blocks, integer multiplications
    /// (`intmul`), pointer links, static/adjacent links, aligned links, in-place Keccak-GKR
    /// permutations, and wiring are the transparent coprocessors' segments, with no blinding rows:
    /// every coprocessor runs hiding via [`ZkSlabProver::run_hidden`].
    ///
    /// Under the uniform opening (`ZKU1`), segments are tiled strictly by **public static
    /// program constants** (`word_count`, `FieldBlock` static ranges, sponge instance word count,
    /// host `ports.len()`) — never private activation counts, arena words, or hash counts — so
    /// `UniformPlan` commits only live static words while keeping every private count hidden
    /// (`hiding.md` §3a, §8 item 5).
    fn build_zk_systems_and_layout(&self, shape: &SemTraceShape, oblivious: bool) -> Result<ZkPlan, SemVmError> {
        let exact = self.zk_layout_cut(shape, oblivious, usize::MAX)?;
        #[cfg(test)]
        if fp_shape_trial::selected(self) {
            if *shape != fp_shape_trial::fixed_shape() {
                return Err(SemVmError::InvalidStatement("unexpected q30 opening trial shape".into()));
            }
            let layout = fp_shape_trial::retile(&self.regions, &exact.layout, true,
                Some(fp_shape_trial::BANK), Some(fp_shape_trial::ARENA))
                .map_err(|e| SemVmError::Layout(e.to_string()))?;
            return Ok(ZkPlan { entry: exact.entry, layout });
        }
        let has_field = self.regions.iter().zip(&shape.region_lane_vars).any(|(r, lv)| lv.is_some() && r.field.is_some());
        if has_field {
            for digits in CUT_DIGITS {
                let plan = self.zk_layout_cut(shape, oblivious, digits)?;
                if plan.layout.committed_vars() == exact.layout.committed_vars() {
                    return Ok(plan);
                }
            }
        }
        Ok(exact)
    }

    fn zk_layout_cut(&self, shape: &SemTraceShape, oblivious: bool, digits: usize) -> Result<ZkPlan, SemVmError> {
        let entry = self.entry_system(oblivious);
        let cut = |vars: usize, axes: Vec<Axis>| -> Result<Vec<Axis>, SemVmError> {
            let axes: Vec<Axis> = axes.into_iter().filter(|a| a.vars > 0).collect();
            if 6 + axes.iter().map(|a| a.vars).sum::<usize>() != vars {
                return Err(SemVmError::Layout(format!("zk axes do not cover a segment of {vars} variables")));
            }
            Ok(axes)
        };
        let host_axes = |host: &LinkHostSpec| {
            let pv = host.ports.len().max(1).next_power_of_two().trailing_zeros() as usize;
            cut(host.ptr_seg_vars(), vec![Axis::zero(pv, host.ports.len()), Axis::whole(host.lane_vars)])
        };
        let whole = |vars: usize| -> Vec<Axis> { (vars > 6).then(|| Axis::whole(vars - 6)).into_iter().collect() };

        let entry_vars = WordAndCo::segment_vars(&entry.sys);
        let entry_wv = entry.sys.transparent_word_vars();
        let mut specs: Vec<(String, Vec<Vec<Axis>>)> = vec![(
            "entry".into(),
            vec![cut(entry_vars, vec![Axis::zero(entry_wv, entry.sys.word_count)])?],
        )];
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                let r = &self.regions[k];
                let sys = &r.system;
                let (vars, wv) = (SimdWordAndCo::segment_vars(sys, lv), sys.transparent_word_vars());
                let lanes = Axis::whole(lv);
                let parts = match &r.field {
                    None => vec![cut(vars, vec![Axis::zero(wv, sys.word_count), lanes])?],
                    Some(fb) => {
                        let (limb_vars, sv) = (SLOT_WORD_STRIDE.trailing_zeros() as usize, fb.system.slot_vars);
                        let block_vars = wv
                            .checked_sub(limb_vars + sv)
                            .ok_or_else(|| SemVmError::Layout(format!("r{k}: slot block larger than the lane")))?;
                        let (body, live) = fb.committed_ranges(digits);
                        let slots = vec![
                            Axis::zero(limb_vars, SLOT_LIMBS),
                            Axis::zero(sv, live),
                            Axis::only(block_vars, fb.slot_base / fb.block_words()),
                            lanes,
                        ];
                        vec![cut(vars, vec![Axis::zero(wv, body), lanes])?, cut(vars, slots)?]
                    }
                };
                specs.push((format!("r{k}"), parts));
            }
        }
        if let Some(a) = shape.arena {
            specs.push(("arena".into(), vec![whole(6 + a.log_k)]));
            for host in self.link_hosts(LinkKind::Arena, &entry, &shape.region_lane_vars) {
                specs.push((host.ptr_seg.clone(), vec![host_axes(&host)?]));
            }
        }
        if let Some(lh) = shape.hash_log_instances {
            let (words_per_inst, stride_vars) = keccak_zk_instance(self.hash_kind);
            let kvars = SimdWordAndCo::segment_vars(keccak_zk_system(self.hash_kind), lh);
            specs.push(("keccak".into(), vec![cut(kvars, vec![Axis::zero(stride_vars, words_per_inst), Axis::whole(lh)])?]));
            for host in self.link_hosts(LinkKind::Hash, &entry, &shape.region_lane_vars) {
                specs.push((host.ptr_seg.clone(), vec![host_axes(&host)?]));
            }
        }
        let active_widths = self.active_record_widths(&shape.region_lane_vars);
        for w in self.exec_widths() {
            if active_widths.contains(&w) {
                for host in self.link_hosts(LinkKind::Exec(w), &entry, &shape.region_lane_vars) {
                    specs.push((host.ptr_seg.clone(), vec![host_axes(&host)?]));
                }
            }
        }
        for c in self.companions(&shape.region_lane_vars) {
            let (words_per_inst, stride_vars) = keccak_zk_instance(self.hash_kind);
            let cvars = SimdWordAndCo::segment_vars(keccak_zk_system(self.hash_kind), c.lane_vars);
            specs.push((c.seg(), vec![cut(cvars, vec![Axis::zero(stride_vars, words_per_inst), Axis::whole(c.lane_vars)])?]));
        }
        if let Some(lm) = shape.intmul_log_n {
            specs.push(("intmul".into(), vec![whole(intmul_segment_vars(lm))]));
            specs.push(("intmulmask".into(), vec![whole(MulShape::WORD.mask_segment_vars())]));
        }
        let parts: Vec<Vec<&[Axis]>> = specs.iter().map(|(_, p)| p.iter().map(Vec::as_slice).collect()).collect();
        let refs: Vec<(&str, &[&[Axis]])> = specs.iter().zip(&parts).map(|((n, _), p)| (n.as_str(), p.as_slice())).collect();
        let layout = Layout::tiled_parts(&refs).map_err(|e| SemVmError::Layout(format!("{e:?}")))?;
        Ok(ZkPlan { entry: entry.clone(), layout })
    }

    /// Cryptographically pin row-0 activation of every active chained region
    /// ([`StaticReads::needs_chain`]) to its active row-0 anchor (`H-02`), closing
    /// runtime `en = 0` guarded-anchor bypasses:
    /// - The chained region `stmt.entry_region` needs nothing here: its lane `0` is the root,
    ///   whose record the wiring copies from the entry ([`Self::wire_root_call`]).
    /// - Otherwise, require at least one active anchor caller in `shape`; when a unique active
    ///   anchor `(caller, en_word)` lives on `stmt.entry_region` (or a single-lane `lv == 0`
    ///   caller), wire bit `0` of `r{k}` lane `0`'s `en_word` equal to bit `0` of `r{caller}`
    ///   lane `0`'s `anchor_en_word` so row `0` of `r{k}` can only be active when the `callRow0` /
    ///   keyed `.row 0` anchor actually executed (compatible with oblivious padded `CondSClk`
    ///   traps where both bits are `0`).
    fn pin_active_row0_anchors(
        &self,
        layout: &Layout,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        w: &mut Wiring,
    ) -> Result<(), SemVmError> {
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            let Some(lv_k) = *opt_lv else { continue };
            if k as u64 == stmt.entry_region || !self.static_reads[k].needs_chain() {
                continue;
            }
            let r_k = &self.regions[k];
            let k_co = SimdWordAndCo::bound(layout, &format!("r{k}"), &r_k.system, lv_k)
                .map_err(|e| SemVmError::Layout(format!("r{k} row0 pin: {e:?}")))?;
            let (caller, lv_c, anchor_en_w) = self.static_reads[k].active_anchor(shape).map_err(|count| {
                let name = &r_k.name;
                SemVmError::InvalidStatement(if count == 0 {
                    format!("active chained region '{name}' lacks an active row-0 anchor caller for entry_region {}", stmt.entry_region)
                } else {
                    format!("active chained region '{name}' has {count} active row-0 anchor callers; multi-anchor origin pinning is unsupported")
                })
            })?;
            if caller as u64 != stmt.entry_region && lv_c != 0 {
                return Err(SemVmError::InvalidStatement(format!(
                    "active chained region '{}' has multi-lane non-entry anchor caller '{}' (lane_vars={lv_c}); row-0 origin cannot be uniquely pinned",
                    r_k.name, self.regions[caller].name
                )));
            }
            let c_co = SimdWordAndCo::bound(layout, &format!("r{caller}"), &self.regions[caller].system, lv_c)
                .map_err(|e| SemVmError::Layout(format!("r{caller} anchor pin: {e:?}")))?;
            let dst_en_bit0 = k_co.bit_position(layout, 0, r_k.en_word, 0);
            let src_en_bit0 = c_co.bit_position(layout, 0, anchor_en_w, 0);
            w.equal(dst_en_bit0, src_en_bit0);
        }
        Ok(())
    }

    /// **The root call as a wiring copy** (Lean `SemVmLinks.Trace.RootCopy`): every word of the
    /// entry's root record equals the same word of the record of lane 0 of `stmt.entry_region`,
    /// whose table the native execution starts with the root's chain
    /// ([`ExecState::lay_root_chain`]). With the entry's words pinned to the statement, lane 0 is
    /// an enabled activation of the entry region on the statement's inputs, whose outputs are
    /// the statement's: what the exec link proved when the root call was one of its ports, at a
    /// public position instead of a committed pointer. The statement is refused when the entry
    /// region is not active or its record has another width.
    fn wire_root_call(
        &self,
        layout: &Layout,
        entry: &EntrySystem,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        w: &mut Wiring,
    ) -> Result<(), SemVmError> {
        let k = usize::try_from(stmt.entry_region).ok().filter(|&k| k < self.regions.len());
        let Some((k, lv)) = k.and_then(|k| Some((k, shape.region_lane_vars.get(k).copied().flatten()?))) else {
            return Err(SemVmError::InvalidStatement(format!("the entry region {} is not active", stmt.entry_region)));
        };
        let r = &self.regions[k];
        if r.record.len() != entry.record_words() {
            return Err(SemVmError::InvalidStatement(format!(
                "the root call's record has {} words and the entry region's {}",
                entry.record_words(),
                r.record.len()
            )));
        }
        let entry_co = WordAndCo::bound(layout, "entry", &entry.sys).map_err(|e| SemVmError::Layout(format!("entry root copy: {e:?}")))?;
        let r_co = SimdWordAndCo::bound(layout, &format!("r{k}"), &r.system, lv)
            .map_err(|e| SemVmError::Layout(format!("r{k} root copy: {e:?}")))?;
        for (&src, &dst) in entry.root_record.iter().zip(&r.record) {
            w.equal_run(entry_co.bit_position(layout, src, 0), r_co.bit_position(layout, 0, dst, 0), 64);
        }
        Ok(())
    }

    /// Build public statement pins and cross-segment bridge [`Wiring`] (plain/OuterLab71 mode).
    fn build_plain_wiring(
        &self,
        layout: &Layout,
        entry: &EntrySystem,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
    ) -> Result<Wiring, SemVmError> {
        self.check_statement_widths(stmt)?;
        let mut w = Wiring::default();
        let entry_co = WordAndCo::bound(layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry co: {e:?}")))?;
        pin_entry_statement(&mut w, |word_idx| entry_co.bit_position(layout, word_idx, 0), entry, stmt, None);
        self.wire_root_call(layout, entry, stmt, shape, &mut w)?;
        self.pin_active_row0_anchors(layout, stmt, shape, &mut w)?;

        if shape.intmul_log_n.is_some() {
            let mul_seg = layout.id("intmul").ok_or_else(|| SemVmError::Layout("missing intmul seg".into()))?;
            let mut slot = 0usize;
            for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
                let Some(lv) = *opt_lv else { continue };
                let r = &self.regions[k];
                if r.muls.is_empty() {
                    continue;
                }
                let rco = SimdWordAndCo::bound(layout, &format!("r{k}"), &r.system, lv)
                    .map_err(|e| SemVmError::Layout(format!("r{k}: {e:?}")))?;
                mul_wiring::wire_region(&mut w, layout, &rco, mul_seg, slot, &r.muls, self.stride_short_products);
                slot += rco.num_lanes() * r.muls.len();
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
        self.check_statement_widths(stmt)?;
        let layout = &plan.layout;
        let mut w = Wiring::default();
        let entry_co = WordAndCo::bound(layout, "entry", &plan.entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry zk: {e:?}")))?;
        pin_entry_statement(
            &mut w,
            |word_idx| entry_co.bit_position(layout, word_idx, 0),
            &plan.entry,
            stmt,
            fuel_envelope,
        );
        self.wire_root_call(layout, &plan.entry, stmt, shape, &mut w)?;
        self.pin_active_row0_anchors(layout, stmt, shape, &mut w)?;

        if shape.intmul_log_n.is_some() {
            let mul_seg = layout.id("intmul").ok_or_else(|| SemVmError::Layout("missing intmul seg".into()))?;
            let mut slot = 0usize;
            for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
                let Some(lv) = *opt_lv else { continue };
                let r = &self.regions[k];
                if r.muls.is_empty() {
                    continue;
                }
                let rco = SimdWordAndCo::bound(layout, &format!("r{k}"), &r.system, lv)
                    .map_err(|e| SemVmError::Layout(format!("r{k} zk: {e:?}")))?;
                for l in 0..(1usize << lv) {
                    for m in &r.muls {
                        wire_intmul_slot(
                            &mut w,
                            |word_idx| rco.bit_position(layout, l, word_idx, 0),
                            |k| layout.position(mul_seg, (4 * slot + k) << 6),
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
    /// ([`CompiledWordWitness::eval_batch`]). The returned [`SemPlainTable`] is what the
    /// transparent backends commit; [`Self::prove`] also takes it, perhaps edited, as a
    /// [`SemProveInput::PlainTable`]. A table for [`SemOuterLabPolicy`] is assembled with `outerlab`.
    pub fn assemble_plain_table(&self, exec: &SemExecution, outerlab: bool) -> Result<SemPlainTable, SemVmError> {
        self.assemble_in(exec, self.compute_shape(exec, false, outerlab))
    }

    /// The table of `exec` in the shape of a run with the counts `room`, none of which `exec` exceeds: runs of many lengths in one
    /// shape, so that one key checks the proofs of all. The rest of the room is padding, as the rest of a power of two is.
    pub fn assemble_with_room(&self, exec: &SemExecution, room: &SemTileCounts) -> Result<SemPlainTable, SemVmError> {
        let run = SemTileCounts::of(exec);
        if !run.fits(room) {
            return Err(SemVmError::Prove(format!("a run larger than the room for it: {run:?} for {room:?}")));
        }
        self.assemble_in(exec, self.shape_of(room, true, false, false))
    }

    /// Assemble the witness and release all the execution buffers before committing the table.
    #[cfg(feature = "full")]
    /// Ledger proving uses the VM assembler with an assigned room.
    pub fn assemble_owned_with_room(&self, exec: SemExecution, room: &SemTileCounts) -> Result<(SemVmStatement, SemPlainTable), SemVmError> {
        let table = self.assemble_with_room(&exec, room)?;
        Ok((exec.statement, table))
    }

    /// The shape of the tables [`Self::assemble_with_room`] makes in `room`.
    #[cfg(feature = "full")]
    /// The step and closing crates size their proof rooms through the same VM shape calculation.
    pub fn shape_in_room(&self, room: &SemTileCounts) -> SemTraceShape {
        self.shape_of(room, true, false, false)
    }

    fn assemble_in(&self, exec: &SemExecution, shape: SemTraceShape) -> Result<SemPlainTable, SemVmError> {
        let mut laps = dsig_slab::slab::PhaseTimer::start();
        let entry = self.entry_system(false);
        let layout = self.build_plain_layout(&shape)?;
        let mut words = vec![0u64; layout.words()];
        laps.lap("table: layout");

        // 1. Entry segment.
        let entry_w = fill_entry_witness(&entry, &exec.statement, exec.post_root, None, &exec.arena_words);
        let entry_co = WordAndCo::bound(&layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Prove(format!("entry co: {e:?}")))?;
        entry_co.fill(&layout, &entry_w, &mut words);
        laps.lap("table: entry");

        // 2. Active regions via 1-pass SIMD `CompiledWordWitness::eval_batch`!
        let mut mul_rows: Vec<u64> = Vec::new();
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
            self.check_twist_order(k, num_lanes, seg_slice)?;

            if !r.muls.is_empty() {
                let stride = r.jit.lane_stride();
                for l in 0..num_lanes {
                    let lane_w = &seg_slice[l * stride..l * stride + r.system.word_count];
                    for m in &r.muls {
                        mul_rows.extend([lane_w[m.a_word], lane_w[m.b_word], lane_w[m.lo_word], lane_w[m.hi_word]]);
                    }
                }
            }
            if dsig_slab::slab::trace_enabled() {
                let used = exec.region_lane_inputs[k].len();
                laps.lap(&format!("table: region {} ({}), {used} of {num_lanes} lanes of {} words", k, r.name, r.system.word_count));
            }
        }

        // 3. Write-once ADT arena, and the pointer of every arena port (after the hosts are filled).
        if let Some(a) = shape.arena {
            if exec.arena_words.len() > 1usize << a.log_k {
                return Err(SemVmError::Prove("arena larger than its shape".into()));
            }
            let seg = layout.id("arena").ok_or_else(|| SemVmError::Layout("missing arena seg".into()))?;
            words[layout.word_range(seg)][..exec.arena_words.len()].copy_from_slice(&exec.arena_words);
            laps.lap(&format!("table: arena, {} of {} words", exec.arena_words.len(), 1u64 << a.log_k));
            if let Some(link) = self.build_link(LinkKind::Arena, &layout, &entry, &shape)? {
                link.fill_pointers(&layout, &mut words);
            }
            laps.lap("table: arena pointers");
        }

        // 4. Lazy Merkle sponge (`KeccakSpongeIoCo`), one instance per hash op (zero messages
        //    pad the rest), and the pointer of every hash port (after the regions are filled).
        if let Some(lh) = shape.hash_log_instances {
            let instances = 1usize << lh;
            if exec.hash_ops.len() > instances {
                return Err(SemVmError::Prove("more hash ops than the sponge's instances".into()));
            }
            let keccak = self.sponge_co(&layout, lh)?;
            sponge_fill::fill(self.hash_kind, instances, &mut words[layout.word_range(keccak.seg)], |i| {
                exec.hash_ops.get(i).map_or([0u64; 8], |op| op.0)
            });
            if let Some(link) = self.build_link(LinkKind::Hash, &layout, &entry, &shape)? {
                link.fill_pointers(&layout, &mut words);
            }
            laps.lap(&format!("table: sponge and its pointers, {} of {instances} instances", exec.hash_ops.len()));
        }

        // 5. The pointer of every lookup call port, of every record width (the entry and the
        //    regions are filled), and every companion table of an aligned port.
        for w in self.exec_widths() {
            if let Some(link) = self.build_link(LinkKind::Exec(w), &layout, &entry, &shape)? {
                link.fill_pointers(&layout, &mut words);
            }
        }
        laps.lap("table: call pointers");
        self.fill_companions(&layout, &shape, &mut words)?;
        laps.lap("table: companions");

        // 6. The multiplication slots of the optional `IntMulCo` (its mask is filled by the
        //    prover from its generator, before the commitment).
        if shape.intmul_log_n.is_some() {
            fill_intmul_rows(&layout, &mul_rows, &mut words)?;
            laps.lap("table: multiplications");
        }

        Ok(SemPlainTable { shape, layout, words })
    }

    /// Run the transparent coprocessors on a committed table, in the one order the `BinPcs` and
    /// OuterLab71 openings share, over the challenge field `E`. The channels and Twist run
    /// over `GF(2^320)` only ([`TransparentProver::run_320`]), so a book that has one proves there; the
    /// others run at either field, the field rows as equations of `E` ([`field_over`]).
    fn prove_transparent<E: SemField, P: TransparentProver<E>>(
        &self,
        sp: &mut P,
        layout: &Layout,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<SemTransparentInner<E>, SemVmError> {
        let entry = self.entry_system(false);
        let regions_co = self.build_ragged_regions_co(layout, shape, &entry, false)?.over::<E>();
        let regions = sp.run_co("regions", &regions_co, rng, t)?;
        let mut fields = Vec::new();
        for co in self.field_cos(layout, shape)? {
            let co = field_over::<E>(co).map_err(|e| SemVmError::Prove(format!("field: {e}")))?;
            fields.push(sp.run_co("field", &co, rng, t)?);
        }
        let arena_link = match self.build_link(LinkKind::Arena, layout, &entry, shape)?.filter(|_| !skip_check("arena")) {
            Some(co) => Some(sp.run_co("arena_link", &co.over::<E>(), rng, t)?),
            None => None,
        };
        let keccak = match shape.hash_log_instances {
            Some(lh) => Some(sp.run_co("keccak", &self.sponge_co(layout, lh)?, rng, t)?),
            None => None,
        };
        let hash_link = match self.build_link(LinkKind::Hash, layout, &entry, shape)? {
            Some(co) => Some(sp.run_co("hash_link", &co.over::<E>(), rng, t)?),
            None => None,
        };
        let intmul = match shape.intmul_log_n {
            Some(lm) => {
                Some(sp.run_co("intmul", &sem_mul_co::<E>(layout, lm)?, rng, t)?)
            }
            None => None,
        };
        let mut exec_links = Vec::new();
        for co in self.exec_links(layout, &entry, shape)? {
            exec_links.push(sp.run_co("exec_link", &co.over::<E>(), rng, t)?);
        }
        let adjacent = match self.adjacent_co(layout, shape)? {
            Some(co) => Some(sp.run_co("adjacent_link", &co.over::<E>(), rng, t)?),
            None => None,
        };
        let perm = match self.perm_co(layout, shape)? {
            Some(co) if !skip_check("perm") => Some(sp.run_co("perm", &co.over::<E>(), rng, t)?),
            _ => None,
        };
        let mut companions = Vec::new();
        for c in self.companions(&shape.region_lane_vars) {
            companions.push(sp.run_co("companion", &self.companion_co(layout, &c)?, rng, t)?);
        }
        let aligned = match self.aligned_co(layout, shape)? {
            Some(co) if !skip_check("aligned") => Some(sp.run_co("aligned_link", &co.over::<E>(), rng, t)?),
            _ => None,
        };
        let wiring_co = self.build_plain_wiring(layout, &entry, stmt, shape)?;
        let wiring = sp.run_co("wiring", &wiring_co.explicit().over::<E>(), rng, t)?;
        let mut channels = Vec::with_capacity(self.channels.len());
        for co in self.channel_cos(layout, shape)? {
            channels.push(sp.run_320("channel", &co, rng, t)?);
        }
        let mut twists = Vec::new();
        for co in self.twist_cos(layout, shape)? {
            twists.push(sp.run_320("twist", &co, rng, t)?);
        }
        Ok(SemTransparentInner {
            regions,
            fields,
            arena_link,
            keccak,
            hash_link,
            intmul,
            exec_links,
            adjacent,
            perm,
            companions,
            aligned,
            wiring,
            channels,
            twists,
        })
    }

    /// Replay [`Self::prove_transparent`]: the same coprocessors, in the same order.
    fn verify_transparent<E: SemField, V: TransparentVerifier<E>>(
        &self,
        sv: &mut V,
        layout: &Layout,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        inner: &SemTransparentInner<E>,
        t: &mut BinTranscript,
    ) -> Result<(), SemVmError> {
        let entry = self.entry_system(false);
        let regions_co = self.build_ragged_regions_co(layout, shape, &entry, false)?.over::<E>();
        let field_cos = self
            .field_cos(layout, shape)?
            .into_iter()
            .map(field_over::<E>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|reason| SemVmError::Rejected { coprocessor: "field".into(), reason })?;
        let arena_link = self.build_link(LinkKind::Arena, layout, &entry, shape)?.filter(|_| !skip_check("arena")).map(PointerLinkCo::over::<E>);
        let hash_link = self.build_link(LinkKind::Hash, layout, &entry, shape)?.map(PointerLinkCo::over::<E>);
        let exec_cos: Vec<PointerLinkCo<E>> = self.exec_links(layout, &entry, shape)?.into_iter().map(PointerLinkCo::over::<E>).collect();
        let adjacent_co = self.adjacent_co(layout, shape)?.map(AdjacentLinkCo::over::<E>);
        let perm_co = self.perm_co(layout, shape)?.filter(|_| !skip_check("perm")).map(KeccakInPlaceCo::over::<E>);
        let companions = self.companions(&shape.region_lane_vars);
        let aligned_co = self.aligned_co(layout, shape)?.filter(|_| !skip_check("aligned")).map(AlignedLinkCo::over::<E>);
        let wiring_co = self.build_plain_wiring(layout, &entry, stmt, shape)?;
        let channel_cos = self.channel_cos(layout, shape)?;
        let twist_cos = self.twist_cos(layout, shape)?;

        inner.check_components([
            1 + shape.region_lane_vars.iter().flatten().count(),
            field_cos.len(),
            usize::from(arena_link.is_some()),
            usize::from(shape.hash_log_instances.is_some()),
            usize::from(hash_link.is_some()),
            usize::from(shape.intmul_log_n.is_some()),
            exec_cos.len(),
            usize::from(adjacent_co.is_some()),
            usize::from(perm_co.is_some()),
            companions.len(),
            usize::from(aligned_co.is_some()),
            channel_cos.len(),
            twist_cos.len(),
        ])?;

        sv.run_co("regions", &regions_co, &inner.regions, t)?;
        crate::transparent_child::run_shape("ragged_word_and", || regions_co.transparent_shape(layout));
        for (co, p) in field_cos.iter().zip(&inner.fields) {
            sv.run_co("field", co, p, t)?;
            crate::transparent_child::run_shape("field", || co.transparent_shape(layout));
        }
        if let (Some(co), Some(p)) = (&arena_link, &inner.arena_link) {
            sv.run_co("arena_link", co, p, t)?;
            crate::transparent_child::run_shape("pointer_link", || co.transparent_shape(layout));
        }
        if let (Some(lh), Some(kp)) = (shape.hash_log_instances, &inner.keccak) {
            let co = self.sponge_co(layout, lh)?;
            sv.run_co("keccak", &co, kp, t)?;
            crate::transparent_child::run_shape("sponge_io", || Some(co.transparent_shape(layout)));
        }
        if let (Some(co), Some(p)) = (&hash_link, &inner.hash_link) {
            sv.run_co("hash_link", co, p, t)?;
            crate::transparent_child::run_shape("pointer_link", || co.transparent_shape(layout));
        }
        if let (Some(lm), Some(p)) = (shape.intmul_log_n, &inner.intmul) {
            let co = sem_mul_co::<E>(layout, lm)?;
            sv.run_co("intmul", &co, p, t)?;
            crate::transparent_child::run_shape("intmul", || co.transparent_shape(layout));
        }
        for (co, p) in exec_cos.iter().zip(&inner.exec_links) {
            sv.run_co("exec_link", co, p, t)?;
            crate::transparent_child::run_shape("pointer_link", || co.transparent_shape(layout));
        }
        if let (Some(co), Some(p)) = (&adjacent_co, &inner.adjacent) {
            sv.run_co("adjacent_link", co, p, t)?;
            crate::transparent_child::run_shape("adjacent_link", || co.transparent_shape(layout));
        }
        if let (Some(co), Some(p)) = (&perm_co, &inner.perm) {
            sv.run_co("perm", co, p, t)?;
            crate::transparent_child::run_shape("perm", || co.transparent_shape(layout));
        }
        for (c, p) in companions.iter().zip(&inner.companions) {
            let co = self.companion_co(layout, c)?;
            sv.run_co("companion", &co, p, t)?;
            crate::transparent_child::run_shape("sponge_io", || Some(co.transparent_shape(layout)));
        }
        if let (Some(co), Some(p)) = (&aligned_co, &inner.aligned) {
            sv.run_co("aligned_link", co, p, t)?;
            crate::transparent_child::run_shape("aligned_link", || co.transparent_shape(layout));
        }
        sv.run_co("wiring", &wiring_co.explicit().over::<E>(), &inner.wiring, t)?;
        crate::transparent_child::run_shape("wiring", || Some(wiring_co.transparent_shape(layout)));
        for (co, p) in channel_cos.iter().zip(&inner.channels) {
            sv.run_320("channel", co, p, t)?;
        }
        for (co, p) in twist_cos.iter().zip(&inner.twists) {
            sv.run_320("twist", co, p, t)?;
        }
        Ok(())
    }

    /// The table a transparent backend commits for `input`: assembled from an execution, or the
    /// caller's own.
    fn plain_table_input<'a>(
        &self,
        input: SemProveInput<'a>,
        outerlab: bool,
    ) -> Result<(&'a SemVmStatement, SemPlainTable), SemVmError> {
        match input {
            SemProveInput::Execution(exec) => Ok((&exec.statement, self.assemble_plain_table(exec, outerlab)?)),
            SemProveInput::PlainTable { statement, table } => Ok((statement, table)),
        }
    }

    /// Prove a transparent `BinPcs` (`SPO2` [`SlabOpening`]) proof from an assembled table under
    /// `policy`'s target and [`OpeningEncoding`].
    fn prove_binpcs_table<E: SemField>(
        &self,
        stmt: &SemVmStatement,
        assembled: SemPlainTable,
        policy: &SemBinPcsPolicy<E>,
        seed: [u8; 32],
    ) -> Result<SemVmBinPcsProof<E>, SemVmError> {
        self.validate_shape(&assembled.shape, false)?;
        let (layout, shape) = (assembled.layout, assembled.shape);
        let pcs_params = policy.params(&layout).map_err(SemVmError::Prove)?;
        let mut rng = XofRng::from_seed(seed);
        let mut words = assembled.words;
        fill_intmul_mask(&layout, &shape, &mut words, &mut rng)?;
        let mut t = policy.transcript();
        let stmt_bytes = self.statement_bytes(stmt, &shape);
        let mut sp = SlabProver::commit_with_params(layout.clone(), words, pcs_params, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Prove(format!("commit: {e:?}")))?
            .over::<E>();
        let inner = self.prove_transparent(&mut sp, &layout, stmt, &shape, &mut rng, &mut t)?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("open: {e:?}")))?;
        Ok(SemVmBinPcsProof { trace_shape: shape, opening, inner })
    }

    /// Verify a transparent `BinPcs` (`SPO2`) proof against `(self, stmt, policy)`.
    fn verify_binpcs<E: SemField>(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy<E>,
        proof: &SemVmBinPcsProof<E>,
    ) -> Result<(), SemVmError> {
        self.verify_binpcs_transcript(stmt, policy, proof, |_, _, _| ()).map(|_| ())
    }

    /// [`Self::verify`] under a [`SemBinPcsPolicy`], returning the transcript as the opening's
    /// verifier left it. A recorder can retain a description of the header
    /// without rebuilding the layout or deriving the opening parameters again.
    pub(crate) fn verify_binpcs_transcript<E: SemField, H>(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy<E>,
        proof: &SemVmBinPcsProof<E>,
        describe: impl FnOnce(&BinPcsParams, &Layout, &[u8]) -> H,
    ) -> Result<(BinTranscript, dsig_binfield::pcs::BoundStatement, H), SemVmError> {
        let (bound, claims, mut t, header) = self.before_opening(stmt, policy, proof, describe)?;
        verify_traced("opening", || dsig_binfield::pcs::verify_bound(&bound, &proof.opening.commitment, &claims, &proof.opening.pcs, &mut t))
            .map_err(|e| SemVmError::Opening(format!("{:?}", dsig_slab::OpeningError::from(e))))?;
        Ok((t, bound, header))
    }

    /// Everything [`Self::verify`] checks under a [`SemBinPcsPolicy`] before the table's one
    /// `BinPcs` opening, returning its transcript-bound [`dsig_binfield::pcs::BoundStatement`],
    /// opening claims, and aligned 25-word duplex transcript state (`wire.md` §2.3, §9.3).
    pub fn binpcs_opening_bound(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy,
        proof: &SemVmBinPcsProof,
    ) -> Result<(dsig_binfield::pcs::BoundStatement, Vec<(Vec<BinExt>, BinExt)>, DuplexState), SemVmError> {
        if matches!(policy.shape, Shape::Keccak(_)) {
            return Err(SemVmError::Opening("a Keccak transcript has no duplex state".into()));
        }
        let (bound, claims, t, ()) = self.before_opening(stmt, policy, proof, |_, _, _| ())?;
        Ok((bound, claims, *t.state()))
    }

    #[allow(clippy::type_complexity)]
    fn before_opening<E: SemField, H>(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy<E>,
        proof: &SemVmBinPcsProof<E>,
        describe: impl FnOnce(&BinPcsParams, &Layout, &[u8]) -> H,
    ) -> Result<(dsig_binfield::pcs::BoundStatement, Vec<(Vec<E>, E)>, BinTranscript, H), SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, false)?;
        let layout = self.build_plain_layout(shape)?;
        let pcs_params = policy.params(&layout).map_err(SemVmError::Opening)?;
        let mut t = policy.transcript();
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = verify_traced("bind", || SlabVerifier::new_with_params(layout.clone(), &proof.opening.commitment, pcs_params, &stmt_bytes, &mut t))
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?
            .over::<E>();
        self.verify_transparent(&mut sv, &layout, stmt, shape, &proof.inner, &mut t)?;
        crate::transparent_child::runs_end(&t, || layout.tiling_shape());
        let claims = verify_traced("claim_batch", || sv.opening_claims(&proof.opening, &mut t)).map_err(|e| SemVmError::Opening(format!("{e:?}")))?;
        assert!(t.is_aligned(), "opening_claims leaves the transcript aligned");
        crate::transparent_child::opening_starts(&t, &claims);
        let bound = sv.bound_statement();
        let header = describe(bound.params(), &layout, &stmt_bytes);
        Ok((bound.clone(), claims, t, header))
    }

    /// Of a proof under [`SemBinPcsPolicy::keccak`], for an L1 program: its opening's parameters, and where in its transcript the
    /// statement's words ([`SemVmStatement`]) and the root are.
    #[cfg(feature = "full")]
    /// Expose the same Keccak layout to the ledger.
    pub fn keccak_form<E: SemField>(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy<E>,
        proof: &SemVmBinPcsProof<E>,
    ) -> Result<(BinPcsParams, usize, usize), SemVmError> {
        let layout = self.build_plain_layout(&proof.trace_shape)?;
        let params = policy.params(&layout).map_err(SemVmError::Opening)?;
        // The format word, the context, the two descriptors (`TransparentChild::header_parts`).
        let at = 2 + PROTOCOL_KECCAK.len().div_ceil(8) + params.descriptor_words().len() + layout.descriptor_words().len();
        let bytes = self.statement_bytes(stmt, &proof.trace_shape).len();
        let program = self.book_digest().len() / 8 + 2;
        Ok((params, at + 1 + program, at + 1 + bytes.div_ceil(8)))
    }

    /// Everything [`Self::verify`] checks under a [`SemBinPcsPolicy`] before the table's one
    /// `BinPcs` opening, and that opening's input: its parameters, its claims, and the 25 state
    /// words of the aligned duplex transcript where `pcs::verify_bound` resumes (`wire.md` §2.3,
    /// §9.3).
    pub fn binpcs_opening_input(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy,
        proof: &SemVmBinPcsProof,
    ) -> Result<(BinPcsParams, Vec<(Vec<BinExt>, BinExt)>, DuplexState), SemVmError> {
        let (bound, claims, state) = self.binpcs_opening_bound(stmt, policy, proof)?;
        Ok((bound.params().clone(), claims, state))
    }

    /// One recursive opening step, checked as a whole: the native prefix of `step.child_proof`
    /// (everything [`Self::binpcs_opening_bound`] checks, ending in the claim batch), the vp
    /// book's proof that the child's one `BinPcs` opening verifies, and the link between them,
    /// `step.vp_stmt.settled_root == binpcs_opening_stmt_digest(params, state, root, claims)`.
    ///
    /// `self` is the child program. `BinPcsParams` (`params.descriptor_words()`) are
    /// cryptographically pinned inside [`binpcs_opening_stmt_digest`] via [`binpcs_params_digest`]
    /// and baked as compile-time constants into `vpBook`'s in-circuit `stmtWords`, so a `vpBook`
    /// compiled for mismatched `BinPcsParams` produces a disjoint `settled_root` and is rejected.
    /// The vp statement is pinned to the book's entry convention (`entry_region = 0`,
    /// `arg0 = arg1 = 0`) and to `outcome == Ok`: on any other outcome `settled_root` is the
    /// prover's free `pre_root`.
    ///
    /// `carried` holds the public-matrix obligations this verifier recorded at the child's level
    /// (deferred coprocessor checks). After the opening is accepted they are bound into
    /// `parent_t` behind the step's statement digest, so every later fold challenge drawn from
    /// `parent_t` depends on both the opening and the full claim set, and they move linearly into
    /// `parent_acc`, which must fold and decide them. On rejection they are discarded together
    /// with the step.
    ///
    /// Returns the child opening's statement digest (the vp statement's `settled_root`).
    pub fn verify_recursive_opening_step<P: SemVerifyPolicy>(
        &self,
        step: &RecursiveOpeningStep<'_, P>,
        carried: dsig_slab::carried_public::CarriedMatrixAccumulator,
        parent_acc: &mut dsig_slab::carried_public::CarriedMatrixAccumulator,
        parent_t: &mut BinTranscript,
    ) -> Result<[u64; 4], SemVmError> {
        let digest = match self.check_recursive_opening_step(step) {
            Ok(d) => d,
            Err(e) => {
                carried.discard_on_error();
                return Err(e);
            }
        };
        parent_t.absorb_header(b"sem-vm/recursive-opening-step/v1", RECURSIVE_OPENING_STEP_DOMAIN);
        parent_t.absorb_words(b"child-opening-stmt", &digest);
        parent_t.absorb_header(b"vp-statement", &step.vp_stmt.to_bytes());
        carried.absorb_into(parent_t);
        carried.into_claims().carry_into(parent_acc);
        Ok(digest)
    }

    fn check_recursive_opening_step<P: SemVerifyPolicy>(&self, step: &RecursiveOpeningStep<'_, P>) -> Result<[u64; 4], SemVmError> {
        let (bound, claims, state) = self.binpcs_opening_bound(step.child_stmt, &step.child_policy, step.child_proof)?;
        let digest = binpcs_opening_stmt_digest(
            bound.params(),
            &state,
            &step.child_proof.opening.commitment.root,
            &claims,
        );
        let vs = step.vp_stmt;
        if vs.outcome != SemOutcome::Ok {
            return Err(SemVmError::InvalidStatement(format!("vp statement outcome {:?} is not Ok", vs.outcome)));
        }
        if vs.entry_region != 0 || vs.arg0 != 0 || vs.arg1 != 0 {
            return Err(SemVmError::InvalidStatement("vp statement does not use the vp book entry (region 0, no arguments)".into()));
        }
        if vs.settled_root != digest {
            return Err(SemVmError::InvalidStatement(
                "vp statement settled_root is not the child opening's statement digest".into(),
            ));
        }
        step.vp_book.verify(vs, step.vp_proof, &step.vp_policy)?;
        Ok(digest)
    }

    /// Prove a compressed [`SlabOuterLabProof`] from an assembled table, at the tier of `policy`'s target.
    fn prove_outerlab_table(
        &self,
        stmt: &SemVmStatement,
        assembled: SemPlainTable,
        policy: &SemOuterLabPolicy,
        seed: [u8; 32],
    ) -> Result<SemVmOuterLabProof, SemVmError> {
        self.validate_shape(&assembled.shape, false)?;
        let (layout, shape) = (assembled.layout, assembled.shape);
        let params = policy.params(&layout)?;
        let mut rng = XofRng::from_seed(seed);
        let mut words = assembled.words;
        fill_intmul_mask(&layout, &shape, &mut words, &mut rng)?;
        let mut t = BinTranscript::new(PROTOCOL_OUTERLAB);
        let stmt_bytes = self.statement_bytes(stmt, &shape);
        let mut sp = SlabOuterLabProver::commit(params, layout.clone(), words, &stmt_bytes, &mut rng, &mut t)
            .map_err(|e| SemVmError::Prove(format!("outerlab commit: {e:?}")))?;
        let inner = self.prove_transparent(&mut sp, &layout, stmt, &shape, &mut rng, &mut t)?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("outerlab open: {e:?}")))?;
        Ok(SemVmOuterLabProof { trace_shape: shape, opening, inner })
    }

    /// The [`SlabOuterLabParams`] of a proof of the shape `shape` under `policy` (the wire form
    /// needs them).
    pub fn outerlab_params(&self, shape: &SemTraceShape, policy: &SemOuterLabPolicy) -> Result<SlabOuterLabParams, SemVmError> {
        self.validate_shape(shape, false)?;
        policy.params(&self.build_plain_layout(shape)?)
    }

    /// Verify a compressed [`SemVmOuterLabProof`] against `(self, stmt)` under `policy`.
    fn verify_outerlab(&self, stmt: &SemVmStatement, policy: &SemOuterLabPolicy, proof: &SemVmOuterLabProof) -> Result<(), SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, false)?;
        let layout = self.build_plain_layout(shape)?;
        let params = policy.params(&layout)?;
        let mut t = BinTranscript::new(PROTOCOL_OUTERLAB);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabOuterLabVerifier::new(params, layout.clone(), &proof.opening.root, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;
        self.verify_transparent(&mut sv, &layout, stmt, shape, &proof.inner, &mut t)?;
        sv.finish(&proof.opening, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// The layout of the table the hiding backend commits for `exec` without an envelope (the
    /// plain counterpart is [`SemPlainTable::layout`]).
    pub fn zk_layout(&self, exec: &SemExecution) -> Result<Layout, SemVmError> {
        let shape = self.compute_shape(exec, true, false);
        self.validate_shape(&shape, true)?;
        Ok(self.build_zk_systems_and_layout(&shape, false)?.layout)
    }

    /// Word constraints in the standard hiding regions batch, including padded lanes,
    /// the entry, the hash table and aligned sponge companions. Separate coprocessors
    /// (e.g. integer multiplication, field constraints and links) are not word rows.
    pub fn zk_word_rows(&self, shape: &SemTraceShape) -> Result<usize, SemVmError> {
        self.validate_shape(shape, true)?;
        let entry = std::iter::once((self.plain_entry_system().num_rows(), Some(0)));
        let regions = self.regions.iter().zip(&shape.region_lane_vars).map(|(r, &lv)| (r.system.num_rows(), lv));
        let hashes = shape.hash_log_instances.into_iter()
            .chain(self.companions(&shape.region_lane_vars).into_iter().map(|c| c.lane_vars))
            .map(|lv| (self.hiding_sponge_system().num_rows(), Some(lv)));
        trace_mul_slots(entry.chain(regions).chain(hashes))
    }

    /// The bits of the table a hiding proof of this shape commits ([`SemVmZkProof::trace_shape`]).
    pub fn zk_trace_bits(&self, shape: &SemTraceShape) -> Result<u64, SemVmError> {
        self.validate_shape(shape, true)?;
        Ok(64 * self.build_zk_systems_and_layout(shape, false)?.layout.committed_words() as u64)
    }

    /// Mask slots in verifier order for the standard hiding schedule.
    /// Excludes the `2 * bit_vars` ClaimBatch slots added by the uniform
    /// planner. This uses only shape and statement, without proving.
    pub fn zk_mask_slots(&self, exec: &SemExecution) -> Result<Vec<SemMaskCost>, SemVmError> {
        let shape = self.compute_shape(exec, true, false);
        self.validate_shape(&shape, true)?;
        let plan = self.build_zk_systems_and_layout(&shape, false)?;
        let cos = self.hidden_coprocessors_all(&plan, &exec.statement, &shape, None)?;
        let mut costs = Vec::new();
        macro_rules! collect_slots {
            ($tag:expr, $co:expr, $message:expr, $label:expr) => {{
                let slots = ($co).hidden_shape(&plan.layout).slots().max(1);
                costs.push(SemMaskCost { family: $label, slots });
            }};
        }
        visit_hidden!(cos, without_messages, collect_slots);
        for co in &cos.twists {
            collect_slots!(0, co, (), "twist");
        }
        Ok(costs)
    }

    /// The opening a hiding proof of `exec` under `policy` uses: a function of the execution's
    /// public shape, for sizing and reports. Nothing is proved.
    pub fn zk_opening_shape(&self, exec: &SemExecution, policy: &SemHidingPolicy<'_>) -> Result<SemOpeningShape, SemVmError> {
        let (shape, schedule) = match *policy {
            SemHidingPolicy::Standard { profile, dest, envelope: None } => (self.compute_shape(exec, true, false), SemZkSchedule::standard(profile, dest, false)),
            SemHidingPolicy::Standard { profile, dest, envelope: Some(envelope) } => (envelope.to_trace_shape(self)?, SemZkSchedule::standard(profile, dest, true)),
            SemHidingPolicy::Compact => (self.compute_shape(exec, true, false), SemZkSchedule::compact()),
        };
        self.validate_shape(&shape, true)?;
        let oblivious = matches!(policy, SemHidingPolicy::Standard { envelope: Some(_), .. });
        let plan = self.build_zk_systems_and_layout(&shape, oblivious)?;
        let cos = self.hidden_coprocessors_all(&plan, &exec.statement, &shape, None)?;
        let mut cop_slots = 0usize;
        macro_rules! count {
            ($tag:expr, $co:expr, $message:expr, $label:expr) => {{
                cop_slots += ($co).hidden_shape(&plan.layout).slots().max(1);
            }};
        }
        visit_hidden!(cos, without_messages, count);
        for co in &cos.twists {
            count!(0, co, (), "twist");
        }
        let opening = schedule.opening_plan(&plan.layout, cop_slots)?;
        Ok(SemOpeningShape {
            caller_words: opening.plan.data_words(),
            data_words: plan.layout.committed_data_bits() / 64,
            bank_words: opening.reserved.bank_words(),
            uniform_rows: opening.plan.uniform_rows,
            pad_bits: opening.plan.pad_bits,
            reduced_fibers: opening.wire == FiberWire::Reduced,
            params: opening.plan.params,
        })
    }

    /// Prove `input` for the receiver whose policy is `options.policy`: the one proving entry
    /// point of every backend.
    ///
    /// The policy picks the backend and with it the proof's type: [`SemBinPcsPolicy`] gives a
    /// [`SemVmBinPcsProof`], [`SemOuterLabPolicy`] a [`SemVmOuterLabProof`], [`SemHidingPolicy`] a
    /// [`SemVmZkProof`]. `input` is a [`SemExecution`]; the transparent backends also take a
    /// [`SemProveInput::PlainTable`]. The receiver runs [`Self::verify`] with the same policy.
    ///
    /// [`SemProveOptions::randomness`] seeds the prover and [`SemProveOptions::device`] says
    /// where its kernels run. Neither changes what the receiver checks.
    pub fn prove<'a, P: SemVerifyPolicy>(
        &self,
        input: impl Into<P::Input<'a>>,
        options: &SemProveOptions<P>,
    ) -> Result<P::Proof, SemVmError> {
        let input = input.into();
        let seed = options.policy.seed(options.randomness)?;
        match &options.device {
            SemDevice::Cpu => options.policy.prove(self, input, seed),
            #[cfg(feature = "vulkan")]
            SemDevice::Vulkan { device, stats } => {
                let (proof, run) = dsig_slab::gpu::try_with_gpu(device, || options.policy.prove(self, input, seed))
                    .map_err(|e| SemVmError::Prove(format!("vulkan device error: {e:?}")))?;
                stats.set(run);
                proof
            }
        }
    }

    /// Check `proof` of `stmt` against this receiver's `policy`: the one verifying entry point of
    /// every backend. The policy is the receiver's own and nothing in it is read from the proof
    /// ([`SemVerifyPolicy`]).
    pub fn verify<P: SemVerifyPolicy>(
        &self,
        stmt: &SemVmStatement,
        proof: &P::Proof,
        policy: &P,
    ) -> Result<(), SemVmError> {
        policy.verify(self, stmt, proof)
    }

    /// Prove a hiding [`SemVmZkProof`] of `exec` under `policy`, every mask, pad and blind drawn
    /// from `seed` ([`Self::zk_prover_rng`]).
    fn prove_hiding(
        &self,
        exec: &SemExecution,
        policy: &SemHidingPolicy<'_>,
        seed: [u8; 32],
    ) -> Result<SemVmZkProof, SemVmError> {
        match *policy {
            SemHidingPolicy::Standard { profile, dest, envelope: None } => {
                let shape = self.compute_shape(exec, true, false);
                self.prove_zk_with_shape(exec, &exec.statement, shape, None, SemZkSchedule::standard(profile, dest, false), seed, None)
            }
            SemHidingPolicy::Standard { profile, dest, envelope: Some(envelope) } => {
                envelope.check_execution_fits_for(self, exec)?;
                let shape = envelope.to_trace_shape(self)?;
                let bucket = envelope.resolved_fuel_bucket(self);
                let pub_stmt = envelope.quantize_statement(self, &exec.statement);
                self.prove_zk_with_shape(exec, &pub_stmt, shape, Some(bucket.fuel_envelope), SemZkSchedule::standard(profile, dest, true), seed, None)
            }
            SemHidingPolicy::Compact => {
                let shape = self.compute_shape(exec, true, false);
                self.prove_zk_with_shape(exec, &exec.statement, shape, None, SemZkSchedule::compact(), seed, None)
            }
        }
    }

    /// The hiding prover's generator: keyed on `seed` ([`fresh_zk_seed`] of the caller's entropy
    /// unless the options fix it for a test) and on everything the
    /// execution's table is built from (both statements, the post-state root, every region's
    /// activation inputs, the arena and its queries, the hash operations). The segments' blinding
    /// halves are drawn from it before the table exists, so it cannot wait for the slab's own
    /// rekeying over the finished table; a seed reused with another execution still gives
    /// unrelated blinds.
    fn zk_prover_rng(
        &self,
        exec: &SemExecution,
        pub_stmt: &SemVmStatement,
        shape: &SemTraceShape,
        fuel_envelope: Option<u64>,
        seed: [u8; 32],
    ) -> XofRng {
        let public = self.statement_bytes(pub_stmt, shape);
        let private = self.statement_bytes(&exec.statement, shape);
        let fuel = fuel_envelope.map_or([0u8; 9], |f| {
            let mut b = [1u8; 9];
            b[1..].copy_from_slice(&f.to_le_bytes());
            b
        });
        let emit = |write: &mut dyn FnMut(&[u64])| {
            write(&exec.post_root);
            write(&[exec.activation_counts.len() as u64]);
            for &n in &exec.activation_counts {
                write(&[n as u64]);
            }
            write(&[exec.region_lane_inputs.len() as u64]);
            for region in &exec.region_lane_inputs {
                write(&[region.len() as u64]);
                for act in region {
                    write(&[act.len() as u64]);
                    write(act);
                }
            }
            write(&[exec.arena_queries.len() as u64]);
            for (cell, pair) in &exec.arena_queries {
                write(&[*cell, pair[0], pair[1]]);
            }
            write(&[exec.hash_ops.len() as u64]);
            for (input, out) in &exec.hash_ops {
                write(input);
                write(out);
            }
        };
        XofRng::bound_streaming(seed, b"panzk-zkvm/sem_vm/prove_zk/rng/v1", &[&public, &private, &fuel], emit, &[&exec.arena_words])
    }

    #[cfg(test)]
    pub(crate) fn profile_rv64_openings(&self, exec: &SemExecution) {
        let shape = self.compute_shape(exec, true, false);
        let layout = self.build_zk_systems_and_layout(&shape, false).unwrap().layout;
        eprintln!("RV64 layout={} words min_bits={}", layout.words(), layout.committed_vars());
        let profile = BinZkProfile::Standard128;
        let target = dsig_slab::zk::uniform_target(profile);
        let start = std::time::Instant::now();
        let baseline = self.prove(exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x90; 32])).unwrap();
        let prove = start.elapsed();
        let start = std::time::Instant::now();
        self.verify(&exec.statement, &baseline, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();
        let verify = start.elapsed();
        eprintln!("RV64 default proof={} opening={} prove={prove:.2?} verify={verify:.2?}",
            baseline.to_bytes().len(), baseline.opening.to_bytes().len());
        let mut verified = 0;
        // Reduced fibers require a single fold stage. Limit the encoded table to 2^25 symbols.
        for (bits, rate, folds) in [
            (21, 9, &[7][..]), (21, 9, &[6]),
            (22, 9, &[6]), (22, 9, &[7]),
            (23, 8, &[6]), (23, 8, &[7]),
            (23, 7, &[6]), (23, 7, &[7]),
        ] {
            let last = bits - 6 - folds.iter().sum::<usize>();
            let params = BinPcsParams::new_with_schedule(bits, rate, folds.to_vec(), last, target, 18).unwrap();
            eprint!("RV64 bits={bits} rate={rate} folds={folds:?} queries={} ", params.queries);
            let schedule = || SemZkSchedule {
                profile,
                dest: Destination::Offchain,
                rows: vec![SmallTableRow::new(bits, rate, folds, last, 18)],
                plan_table: false,
                protocol: b"panzk-zkvm/sem-vm/rv64-test/v1",
            };
            let start = std::time::Instant::now();
            let result = self.prove_zk_with_shape(
                exec, &exec.statement, shape.clone(), None, schedule(),
                fresh_zk_seed([0x91; 32]).unwrap(), None,
            );
            if matches!(&result, Err(SemVmError::Prove(s)) if s == "zk commit: TableSize") {
                eprintln!("TableSize");
                continue;
            }
            let proof = result.unwrap();
            let prove = start.elapsed();
            let start = std::time::Instant::now();
            self.verify_zk_inner(&exec.statement, None, None, schedule(), &proof).unwrap();
            let verify = start.elapsed();
            let mut wrong = exec.statement.clone();
            wrong.settled_root[0] ^= 1;
            assert!(self.verify_zk_inner(&wrong, None, None, schedule(), &proof).is_err());
            verified += 1;
            eprintln!("proof={} opening={} prove={prove:.2?} verify={verify:.2?}",
                proof.to_bytes().len(), proof.opening.to_bytes().len());
        }
        assert!(verified > 0);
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
        schedule: SemZkSchedule,
        seed: [u8; 32],
        tamper: Option<&dyn Fn(&Layout, &mut [u64])>,
    ) -> Result<SemVmZkProof, SemVmError> {
        let oblivious = fuel_envelope.is_some();
        let mut laps = dsig_slab::slab::PhaseTimer::start();
        self.validate_shape(&shape, true)?;
        let plan = self.build_zk_systems_and_layout(&shape, oblivious)?;
        let layout = &plan.layout;
        laps.lap("sem zk: systems and layout");
        let mut rng = self.zk_prover_rng(exec, pub_stmt, &shape, fuel_envelope, seed);
        rng.rebind(schedule.protocol, &[], &[]);
        laps.lap("sem zk: prover generator");
        let regions_co = self.build_ragged_regions_co(layout, &shape, &plan.entry, true)?;
        let mul_co = shape.intmul_log_n.map(|lm| sem_mul_co(layout, lm)).transpose()?;

        // Pointer links (arena, hash, exec, carried-input exec), field rows, static/adjacent
        // links, in-place Keccak-GKR permutations, and aligned companion links.
        let field_cos = self.field_cos(layout, &shape)?;
        let arena_link = self.build_zk_link(LinkKind::Arena, layout, &plan.entry, &shape)?;
        let hash_link = self.build_zk_link(LinkKind::Hash, layout, &plan.entry, &shape)?;
        let exec_links = self.exec_links(layout, &plan.entry, &shape)?;
        laps.lap("sem zk: coprocessors");
        let adjacent_co = self.adjacent_co(layout, &shape)?;
        let perm_co = self.perm_co(layout, &shape)?.filter(|_| !skip_check("perm"));
        let aligned_co = self.aligned_co_mode(layout, &shape, true)?.filter(|_| !skip_check("aligned"));

        // The logical table. The prover does without a large one while it commits and frees it at the opening,
        // so it is filled again for the coprocessors and by an attempt that has to start again.
        let fill_table = |rng: &mut XofRng| -> Result<Vec<u64>, SemVmError> {
            let mut laps = dsig_slab::slab::PhaseTimer::start();
            let mut data_words = dsig_field::par::fill_vec(layout.words(), 0u64, 1 << 16, |_, _| {});

            // 1. Entry segment: one lane of the entry circuit.
            let entry_w = fill_entry_witness(&plan.entry, &exec.statement, exec.post_root, fuel_envelope, &exec.arena_words);
            let entry_seg = layout.id("entry").ok_or_else(|| SemVmError::Layout("missing entry seg".into()))?;
            data_words[layout.word_range(entry_seg)][..entry_w.len()].copy_from_slice(&entry_w);

            // 2. Active regions, evaluated in one pass by the SIMD JIT into their segments.
            let mut mul_rows: Vec<u64> = Vec::new();
            for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
                let Some(lv) = *opt_lv else { continue };
                let r = &self.regions[k];
                let num_lanes = 1usize << lv;
                let seg = layout.id(&format!("r{k}")).ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
                let mut lane_refs: Vec<&[u64]> = Vec::with_capacity(num_lanes);
                for act in &exec.region_lane_inputs[k] {
                    lane_refs.push(act.as_slice());
                }
                while lane_refs.len() < num_lanes {
                    lane_refs.push(r.pad_jit_inputs.as_slice());
                }
                let seg_slice = &mut data_words[layout.word_range(seg)];
                r.jit.eval_batch(&lane_refs, seg_slice);
                self.check_twist_order(k, num_lanes, seg_slice)?;

                if !r.muls.is_empty() {
                    let stride = r.jit.lane_stride();
                    for l in 0..num_lanes {
                        let lane_w = &seg_slice[l * stride..l * stride + r.system.word_count];
                        for m in &r.muls {
                            mul_rows.extend([lane_w[m.a_word], lane_w[m.b_word], lane_w[m.lo_word], lane_w[m.hi_word]]);
                        }
                    }
                }
            }
            laps.lap("sem zk: entry and region witnesses");
            // 3. Write-once ADT arena: its words, read by the arena pointer link.
            if let Some(a) = shape.arena {
                if exec.arena_words.len() > 1usize << a.log_k {
                    return Err(SemVmError::Prove("arena larger than its shape".into()));
                }
                let seg = layout.id("arena").ok_or_else(|| SemVmError::Layout("missing arena seg".into()))?;
                data_words[layout.word_range(seg)][..exec.arena_words.len()].copy_from_slice(&exec.arena_words);
            }

            // 4. The sponge as word rows, one lane per hash op (zero messages pad the rest), read by
            //    the hash pointer link; the regions batch proves them.
            if let Some(lh) = shape.hash_log_instances {
                let instances = 1usize << lh;
                if exec.hash_ops.len() > instances {
                    return Err(SemVmError::Prove("more hash ops than the sponge's instances".into()));
                }
                let msgs = (0..instances).map(|i| exec.hash_ops.get(i).map_or([0u64; 8], |op| op.0));
                let seg = layout.id("keccak").ok_or_else(|| SemVmError::Layout("missing keccak seg".into()))?;
                fill_keccak_zk_witness(self.hash_kind, &mut data_words[layout.word_range(seg)], msgs);
            }

            // 5. Aligned-sponge companion tables (rows of `keccak_zk_system`, proved by the regions
            //    batch) and the optional `IntMulCo`.
            self.fill_zk_companions(layout, &shape, &mut data_words)?;
            if let Some(co) = &mul_co {
                fill_intmul_rows(layout, &mul_rows, &mut data_words)?;
                co.fill_mask(layout, &mut data_words, rng);
            }

            laps.lap("sem zk: arena, sponge, companion and multiplier witnesses");

            if let Some(f) = tamper {
                f(layout, &mut data_words);
            }
            for link in arena_link.iter().chain(&hash_link).chain(&exec_links) {
                link.fill_pointers(layout, &mut data_words);
            }
            laps.lap("sem zk: pointers");
            Ok(data_words)
        };

        let wiring = self.build_zk_wiring(&plan, pub_stmt, &shape, fuel_envelope)?;

        let mut shapes: Vec<Vec<Vec<usize>>> = vec![regions_co.hidden_shape(layout).mask_shape()];
        for fc in &field_cos {
            shapes.push(fc.hidden_shape(layout).mask_shape());
        }
        if let Some(mc) = &mul_co {
            shapes.push(mc.hidden_shape(layout).mask_shape());
        }
        for link in arena_link.iter().chain(&hash_link).chain(&exec_links) {
            shapes.push(link.hidden_shape(layout).mask_shape());
        }
        if let Some(ac) = &adjacent_co {
            shapes.push(ac.hidden_shape(layout).mask_shape());
        }
        if let Some(pc) = &perm_co {
            shapes.push(pc.hidden_shape(layout).mask_shape());
        }
        if let Some(alc) = &aligned_co {
            shapes.push(alc.hidden_shape(layout).mask_shape());
        }
        shapes.push(wiring.hidden_shape(layout).mask_shape());
        let channel_cos = self.channel_cos(layout, &shape)?;
        for cc in &channel_cos {
            shapes.push(cc.hidden_shape(layout).mask_shape());
        }
        let twist_cos = self.twist_cos(layout, &shape)?;
        for tc in &twist_cos {
            shapes.push(tc.hidden_shape(layout).mask_shape());
        }

        let mut stmt_bytes = self.statement_bytes(pub_stmt, &shape);
        if let Some(fe) = fuel_envelope {
            stmt_bytes.extend_from_slice(&fe.to_le_bytes());
        }

        let cop_slots: usize = shapes.iter().flatten().flatten().map(|d| d + 1).sum();
        let opening_plan = schedule.opening_plan(layout, cop_slots)?;

        laps.lap("sem zk: wiring, shapes and opening plan");

        const MAX_GP_RETRIES: usize = 16;
        for _ in 0..MAX_GP_RETRIES {
            let from = rng.again();
            let data_words = fill_table(&mut rng)?;
            let refill = || fill_table(&mut from.again()).expect("the table was filled once");
            let mut t = BinTranscript::new(schedule.protocol);
            let mut sp = ZkSlabProver::commit_uniform_owned(
                layout.clone(),
                data_words,
                &refill,
                &shapes,
                &stmt_bytes,
                schedule.profile,
                &dsig_slab::zk::PlanChoice::pinned_or(opening_plan.pinned.clone(), schedule.dest),
                &mut rng,
                &mut t,
            )
            .map_err(|e| SemVmError::Prove(format!("zk commit: {e:?}")))?;

            let regions_p = sp.run_hidden(&regions_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("regions zk: {e:?}")))?;
            let mut fields_p = Vec::with_capacity(field_cos.len());
            for fc in &field_cos {
                fields_p.push(sp.run_hidden(fc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("field zk: {e:?}")))?);
            }
            let intmul_p = mul_co
                .as_ref()
                .map(|mc| sp.run_hidden(mc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("intmul zk: {e:?}"))))
                .transpose()?;
            let arena_link_p = arena_link
                .as_ref()
                .map(|c| sp.run_hidden(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_link zk: {e:?}"))))
                .transpose()?;
            let hash_link_p = hash_link
                .as_ref()
                .map(|c| sp.run_hidden(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_link zk: {e:?}"))))
                .transpose()?;
            let mut exec_links_p = Vec::with_capacity(exec_links.len());
            for c in &exec_links {
                exec_links_p.push(sp.run_hidden(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("exec_link zk: {e:?}")))?);
            }
            let adjacent_p = adjacent_co
                .as_ref()
                .map(|c| sp.run_hidden(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("adjacent_link zk: {e:?}"))))
                .transpose()?;
            let perm_p = perm_co
                .as_ref()
                .map(|c| sp.run_hidden(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("perm zk: {e:?}"))))
                .transpose()?;
            let aligned_p = aligned_co
                .as_ref()
                .map(|c| sp.run_hidden(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("aligned_link zk: {e:?}"))))
                .transpose()?;
            let wiring_p = sp.run_hidden(&wiring, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("wiring zk: {e:?}")))?;
            let mut channels_p = Vec::with_capacity(channel_cos.len());
            for cc in &channel_cos {
                channels_p.push(sp.run_hidden(cc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("channel zk: {e:?}")))?);
            }
            let mut twists_p = Vec::with_capacity(twist_cos.len());
            for tc in &twist_cos {
                twists_p.push(sp.run_hidden(tc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("twist zk: {e:?}")))?);
            }
            let opening = match sp.open_uniform_encoded(opening_plan.wire, &mut t) {
                Ok(o) => ZkSlabOpening::Uniform(o),
                // Restart from the header: `rng` has advanced, so the next attempt draws fresh
                // uniform words and bank pads and produces a new root.
                Err(ZkSlabError::GeneralPosition) => continue,
                Err(e) => return Err(SemVmError::Prove(format!("zk open: {e:?}"))),
            };

            return Ok(SemVmZkProof {
                trace_shape: shape,
                opening,
                regions: regions_p,
                fields: fields_p,
                intmul: intmul_p,
                arena_link: arena_link_p,
                hash_link: hash_link_p,
                exec_links: exec_links_p,
                adjacent: adjacent_p,
                perm: perm_p,
                aligned: aligned_p,
                wiring: wiring_p,
                channels: channels_p,
                twists: twists_p,
            });
        }
        Err(SemVmError::Prove("zk open: exceeded GeneralPosition retry limit".into()))
    }

    /// Verify a hiding [`SemVmZkProof`] against `(self, stmt, policy)`, strictly enforcing the
    /// policy's profile and schedule and, with an envelope, its public `CondSClk` shape and
    /// quantized public fuel bucket.
    fn verify_hiding(
        &self,
        stmt: &SemVmStatement,
        policy: &SemHidingPolicy<'_>,
        proof: &SemVmZkProof,
    ) -> Result<(), SemVmError> {
        match *policy {
            SemHidingPolicy::Standard { profile, dest, envelope: None } => {
                self.verify_zk_inner(stmt, None, None, SemZkSchedule::standard(profile, dest, false), proof)
            }
            SemHidingPolicy::Standard { profile, dest, envelope: Some(envelope) } => {
                let expected_shape = envelope.to_trace_shape(self)?;
                let bucket = envelope.resolved_fuel_bucket(self);
                let expected_fuel_out = stmt.fuel_limit.saturating_sub(bucket.fuel_envelope);
                if stmt.fuel_out != expected_fuel_out {
                    return Err(SemVmError::InvalidStatement(format!(
                        "oblivious statement fuel_out ({}) must equal quantized bucket ceiling ({expected_fuel_out})",
                        stmt.fuel_out
                    )));
                }
                self.verify_zk_inner(stmt, Some(&expected_shape), Some(bucket.fuel_envelope), SemZkSchedule::standard(profile, dest, true), proof)
            }
            SemHidingPolicy::Compact => self.verify_zk_inner(stmt, None, None, SemZkSchedule::compact(), proof),
        }
    }

    /// The hiding coprocessors of the families [`visit_hidden!`] visits, for the paths that walk
    /// exactly those (the fixed-point recursion's recorders and ordinals). A shape with Twist
    /// runs is refused here; the hiding verifier and the size reports take
    /// [`Self::hidden_coprocessors_all`].
    fn hidden_coprocessors<'a>(
        &'a self,
        plan: &'a ZkPlan,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        fuel_envelope: Option<u64>,
    ) -> Result<HiddenCoprocessors<'a>, SemVmError> {
        self.refuse_twist(shape, "the fixed-point recursion")?;
        self.hidden_coprocessors_all(plan, stmt, shape, fuel_envelope)
    }

    fn hidden_coprocessors_all<'a>(
        &'a self,
        plan: &'a ZkPlan,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        fuel_envelope: Option<u64>,
    ) -> Result<HiddenCoprocessors<'a>, SemVmError> {
        let layout = &plan.layout;
        let regions_co = self.build_ragged_regions_co(layout, shape, &plan.entry, true)?;
        let field_cos = self.field_cos(layout, shape)?;
        let mul_co = shape
            .intmul_log_n
            .map(|lm| sem_mul_co(layout, lm))
            .transpose()?;

        let arena_link = self.build_zk_link(LinkKind::Arena, layout, &plan.entry, shape)?;
        let hash_link = self.build_zk_link(LinkKind::Hash, layout, &plan.entry, shape)?;
        let exec_links = self.exec_links(layout, &plan.entry, shape)?;
        let adjacent_co = self.adjacent_co(layout, shape)?;
        let perm_co = self.perm_co(layout, shape)?.filter(|_| !skip_check("perm"));
        let aligned_co = self.aligned_co_mode(layout, shape, true)?.filter(|_| !skip_check("aligned"));
        let wiring = self.build_zk_wiring(plan, stmt, shape, fuel_envelope)?;
        let channel_cos = self.channel_cos(layout, shape)?;

        Ok(HiddenCoprocessors {
            regions: regions_co,
            fields: field_cos,
            intmul: mul_co,
            arena_link,
            hash_link,
            exec_links,
            adjacent: adjacent_co,
            perm: perm_co,
            aligned: aligned_co,
            wiring,
            channels: channel_cos,
            twists: self.twist_cos(layout, shape)?,
        })
    }

    fn verify_zk_inner(
        &self,
        stmt: &SemVmStatement,
        expected_shape: Option<&SemTraceShape>,
        fuel_envelope: Option<u64>,
        schedule: SemZkSchedule,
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
        let plan = verify_traced("layout", || self.build_zk_systems_and_layout(shape, oblivious))?;
        let layout = &plan.layout;

        let cos = verify_traced("coprocessors", || self.hidden_coprocessors_all(&plan, stmt, shape, fuel_envelope))?;
        let shapes = cos.mask_shapes(layout, proof)?;
        let mut t = BinTranscript::new(schedule.protocol);
        let mut stmt_bytes = self.statement_bytes(stmt, shape);
        if let Some(fe) = fuel_envelope {
            stmt_bytes.extend_from_slice(&fe.to_le_bytes());
        }
        let ZkSlabOpening::Uniform(opening) = &proof.opening;
        let cop_slots: usize = shapes.iter().flatten().flatten().map(|d| d + 1).sum();
        let opening_plan = verify_traced("opening plan", || schedule.opening_plan(layout, cop_slots))?;
        let mut sv = verify_traced("bind", || {
            ZkSlabVerifier::new_uniform(
                layout.clone(),
                &shapes,
                opening,
                &stmt_bytes,
                schedule.profile,
                &dsig_slab::zk::PlanChoice::pinned_or(opening_plan.pinned, schedule.dest),
                &mut t,
            )
        })
        .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        // Each hidden check contributes a linear query discharged at finish.
        macro_rules! verify {
            ($tag:expr, $co:expr, $message:expr, $label:expr) => {{
                verify_traced($label, || sv.run_hidden($co, $message, &mut t)).map_err(|e| SemVmError::Rejected {
                    coprocessor: $label.into(),
                    reason: format!("{e:?}"),
                })?;
            }};
        }
        visit_hidden!(cos, proof, verify);
        for (co, message) in cos.twists.iter().zip(&proof.twists) {
            verify!(0, co, message, "twist");
        }
        verify_traced("opening", || sv.finish_uniform_encoded(opening, opening_plan.wire, &mut t))
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// Collect prover-side deferred public-matrix advice (`RaggedDeferredAdvice`, optional
    /// `KeccakDeferredAdvice`, and `ClaimBatch` tiling advice) for
    /// [`Self::verify_binpcs_deferred`], under the transparent prover's policy.
    pub fn collect_binpcs_deferred_advice(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy,
        proof: &SemVmBinPcsProof,
    ) -> Result<(SemVmDeferredAdvice, Vec<Box<dyn dsig_slab::carried_public::PublicMatrixOracle + '_>>), SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, false)?;
        self.refuse_twist(shape, "the deferred transparent verifier")?;
        let layout = self.build_plain_layout(shape)?;
        let pcs_params = policy.params(&layout).map_err(SemVmError::Opening)?;
        let entry = self.entry_system(false);
        let regions_co = self.build_ragged_regions_co(&layout, shape, entry, false)?;
        let field_cos = self.field_cos(&layout, shape)?;
        let arena_link = self.build_link(LinkKind::Arena, &layout, &entry, shape)?;
        let hash_link = self.build_link(LinkKind::Hash, &layout, &entry, shape)?;
        let exec_cos = self.exec_links(&layout, &entry, shape)?;
        let adjacent_co = self.adjacent_co(&layout, shape)?;
        let perm_co = self.perm_co(&layout, shape)?.filter(|_| !skip_check("perm"));
        let companions = self.companions(&shape.region_lane_vars);
        let aligned_co = self.aligned_co_mode(&layout, shape, false)?.filter(|_| !skip_check("aligned"));
        let wiring_co = self.build_plain_wiring(&layout, &entry, stmt, shape)?;
        let channel_cos = self.channel_cos(&layout, shape)?;
        proof.inner.check_components([
            1 + shape.region_lane_vars.iter().flatten().count(),
            field_cos.len(),
            usize::from(arena_link.is_some()),
            usize::from(shape.hash_log_instances.is_some()),
            usize::from(hash_link.is_some()),
            usize::from(shape.intmul_log_n.is_some()),
            exec_cos.len(),
            usize::from(adjacent_co.is_some()),
            usize::from(perm_co.is_some()),
            companions.len(),
            usize::from(aligned_co.is_some()),
            channel_cos.len(),
            0,
        ])?;

        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabVerifier::new_with_params(
            layout.clone(),
            &proof.opening.commitment,
            pcs_params,
            &stmt_bytes,
            &mut t,
        )
        .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        let mut regions_advice = None;
        sv.run_custom(&mut t, |l, tr| {
            let (_, adv) = regions_co.collect_deferred_advice(l, &proof.inner.regions, &mut tr.clone())?;
            regions_advice = Some(adv);
            regions_co.verify(l, &proof.inner.regions, tr)
        })
        .map_err(|e| SemVmError::Rejected { coprocessor: "regions".into(), reason: format!("{e:?}") })?;
        for (co, p) in field_cos.iter().zip(&proof.inner.fields) {
            sv.run_co("field", co, p, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&arena_link, &proof.inner.arena_link) {
            sv.run_co("arena_link", co, p, &mut t)?;
        }
        if let (Some(lh), Some(kp)) = (shape.hash_log_instances, &proof.inner.keccak) {
            sv.run_co("keccak", &self.sponge_co(&layout, lh)?, kp, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&hash_link, &proof.inner.hash_link) {
            sv.run_co("hash_link", co, p, &mut t)?;
        }
        if let (Some(lm), Some(p)) = (shape.intmul_log_n, &proof.inner.intmul) {
            let mul_co = sem_mul_co::<BinExt>(&layout, lm)?;
            sv.run_co("intmul", &mul_co, p, &mut t)?;
        }
        for (co, p) in exec_cos.iter().zip(&proof.inner.exec_links) {
            sv.run_co("exec_link", co, p, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&adjacent_co, &proof.inner.adjacent) {
            sv.run_co("adjacent_link", co, p, &mut t)?;
        }
        let mut perm_advice = None;
        if let (Some(co), Some(p)) = (&perm_co, &proof.inner.perm) {
            sv.run_custom(&mut t, |l, tr| {
                let (_, adv) = co.collect_deferred_advice(l, p, &mut tr.clone())?;
                perm_advice = Some(adv);
                co.verify(l, p, tr)
            })
            .map_err(|e| SemVmError::Rejected { coprocessor: "perm".into(), reason: format!("{e:?}") })?;
        }
        for (c, p) in companions.iter().zip(&proof.inner.companions) {
            sv.run_co("companion", &self.companion_co(&layout, c)?, p, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&aligned_co, &proof.inner.aligned) {
            sv.run_co("aligned_link", co, p, &mut t)?;
        }
        sv.run_co("wiring", &wiring_co, &proof.inner.wiring, &mut t)?;
        for (co, p) in channel_cos.iter().zip(&proof.inner.channels) {
            sv.run_co("channel", co, p, &mut t)?;
        }
        let tiling_advice = sv
            .collect_tiling_advice(&proof.opening, &mut t.clone())
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        let mut oracles: Vec<Box<dyn dsig_slab::carried_public::PublicMatrixOracle + '_>> = Vec::new();
        oracles.push(Box::new(OwnedTilingOracle::new(layout)));
        if perm_advice.is_some() {
            oracles.push(Box::new(dsig_slab::carried_public::KeccakThetaRhoPiOracle::new()));
            oracles.push(Box::new(dsig_slab::carried_public::KeccakIotaOracle::new()));
        }
        for r in &regions_co.regions {
            oracles.push(Box::new(dsig_slab::carried_public::WordSystemWiringOracle::new(r.system)));
            oracles.push(Box::new(dsig_slab::carried_public::WordSystemConstOracle::new(r.system)));
        }
        Ok((
            SemVmDeferredAdvice {
                regions: regions_advice.expect("regions advice populated"),
                perm: perm_advice,
                tiling: tiling_advice,
            },
            oracles,
        ))
    }

    /// Verify a transparent `SemVmBinPcsProof` in **genuine deferred public-matrix mode**: skips
    /// eager `WordSystemWiring`, `WordSystemConst`, `KeccakThetaRhoPi`, `KeccakIota`, and
    /// `ClaimBatchTiling` evaluations, pushing their real [`dsig_slab::carried_public::PublicMatrixClaim`]
    /// obligations into `acc` and returning `(opening_stmt_digest, active_oracles)`. The
    /// receiver's policy binds the target and the encoding even when the opening is checked by a
    /// parent.
    pub fn verify_binpcs_deferred(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy,
        proof: &SemVmBinPcsProof,
        advice: &SemVmDeferredAdvice,
        verify_opening_now: bool,
        acc: &mut dsig_slab::carried_public::CarriedMatrixAccumulator,
    ) -> Result<([u64; 4], Vec<Box<dyn dsig_slab::carried_public::PublicMatrixOracle + '_>>), SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, false)?;
        self.refuse_twist(shape, "the deferred transparent verifier")?;
        let layout = self.build_plain_layout(shape)?;
        let pcs_params = policy.params(&layout).map_err(SemVmError::Opening)?;
        let entry = self.entry_system(false);
        let regions_co = self.build_ragged_regions_co(&layout, shape, entry, false)?;
        let region_ids = regions_co.matrix_ids();
        let tiling_oracle = dsig_slab::carried_public::ClaimBatchTilingOracle::new(&layout);
        let tiling_id = dsig_slab::carried_public::PublicMatrixOracle::matrix_id(&tiling_oracle);
        let field_cos = self.field_cos(&layout, shape)?;
        let arena_link = self.build_link(LinkKind::Arena, &layout, &entry, shape)?;
        let hash_link = self.build_link(LinkKind::Hash, &layout, &entry, shape)?;
        let exec_cos = self.exec_links(&layout, &entry, shape)?;
        let adjacent_co = self.adjacent_co(&layout, shape)?;
        let perm_co = self.perm_co(&layout, shape)?.filter(|_| !skip_check("perm"));
        let companions = self.companions(&shape.region_lane_vars);
        let aligned_co = self.aligned_co_mode(&layout, shape, false)?.filter(|_| !skip_check("aligned"));
        let wiring_co = self.build_plain_wiring(&layout, &entry, stmt, shape)?;
        let channel_cos = self.channel_cos(&layout, shape)?;
        proof.inner.check_components([
            1 + shape.region_lane_vars.iter().flatten().count(),
            field_cos.len(),
            usize::from(arena_link.is_some()),
            usize::from(shape.hash_log_instances.is_some()),
            usize::from(hash_link.is_some()),
            usize::from(shape.intmul_log_n.is_some()),
            exec_cos.len(),
            usize::from(adjacent_co.is_some()),
            usize::from(perm_co.is_some()),
            companions.len(),
            usize::from(aligned_co.is_some()),
            channel_cos.len(),
            0,
        ])?;

        if perm_co.is_some() != advice.perm.is_some() {
            return Err(SemVmError::Rejected {
                coprocessor: "perm".into(),
                reason: "deferred advice presence mismatch".into(),
            });
        }

        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabVerifier::new_with_params(
            layout.clone(),
            &proof.opening.commitment,
            pcs_params.clone(),
            &stmt_bytes,
            &mut t,
        )
        .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        sv.run_custom(&mut t, |l, tr| {
            regions_co.verify_deferred(l, &proof.inner.regions, &region_ids, &advice.regions, acc, tr)
        })
        .map_err(|e| SemVmError::Rejected { coprocessor: "regions".into(), reason: format!("{e:?}") })?;
        for (co, p) in field_cos.iter().zip(&proof.inner.fields) {
            sv.run_co("field", co, p, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&arena_link, &proof.inner.arena_link) {
            sv.run_co("arena_link", co, p, &mut t)?;
        }
        if let (Some(lh), Some(kp)) = (shape.hash_log_instances, &proof.inner.keccak) {
            sv.run_co("keccak", &self.sponge_co(&layout, lh)?, kp, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&hash_link, &proof.inner.hash_link) {
            sv.run_co("hash_link", co, p, &mut t)?;
        }
        if let (Some(lm), Some(p)) = (shape.intmul_log_n, &proof.inner.intmul) {
            let mul_co = sem_mul_co::<BinExt>(&layout, lm)?;
            sv.run_co("intmul", &mul_co, p, &mut t)?;
        }
        for (co, p) in exec_cos.iter().zip(&proof.inner.exec_links) {
            sv.run_co("exec_link", co, p, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&adjacent_co, &proof.inner.adjacent) {
            sv.run_co("adjacent_link", co, p, &mut t)?;
        }
        if let (Some(co), Some(p), Some(adv)) = (&perm_co, &proof.inner.perm, &advice.perm) {
            sv.run_custom(&mut t, |l, tr| co.verify_deferred(l, p, adv, acc, tr))
                .map_err(|e| SemVmError::Rejected { coprocessor: "perm".into(), reason: format!("{e:?}") })?;
        }
        for (c, p) in companions.iter().zip(&proof.inner.companions) {
            sv.run_co("companion", &self.companion_co(&layout, c)?, p, &mut t)?;
        }
        if let (Some(co), Some(p)) = (&aligned_co, &proof.inner.aligned) {
            sv.run_co("aligned_link", co, p, &mut t)?;
        }
        sv.run_co("wiring", &wiring_co, &proof.inner.wiring, &mut t)?;
        for (co, p) in channel_cos.iter().zip(&proof.inner.channels) {
            sv.run_co("channel", co, p, &mut t)?;
        }
        let open_claims = sv
            .opening_claims_deferred(tiling_id, &proof.opening, &advice.tiling, acc, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;
        let aligned_state = *t.state();
        let digest = binpcs_opening_stmt_digest(&pcs_params, &aligned_state, &proof.opening.commitment.root, &open_claims);
        if verify_opening_now {
            let mut t_open = BinTranscript::from_aligned_state(aligned_state);
            dsig_binfield::pcs::verify_bound(
                sv.bound_statement(),
                &proof.opening.commitment,
                &open_claims,
                &proof.opening.pcs,
                &mut t_open,
            )
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;
        }

        let mut oracles: Vec<Box<dyn dsig_slab::carried_public::PublicMatrixOracle + '_>> = Vec::new();
        oracles.push(Box::new(OwnedTilingOracle::new(layout.clone())));
        if perm_co.is_some() {
            oracles.push(Box::new(dsig_slab::carried_public::KeccakThetaRhoPiOracle::new()));
            oracles.push(Box::new(dsig_slab::carried_public::KeccakIotaOracle::new()));
        }
        for r in &regions_co.regions {
            oracles.push(Box::new(dsig_slab::carried_public::WordSystemWiringOracle::new(r.system)));
            oracles.push(Box::new(dsig_slab::carried_public::WordSystemConstOracle::new(r.system)));
        }
        Ok((digest, oracles))
    }

    /// Verify a hiding `SemVmZkProof` inside an active [`dsig_field::duplex::with_duplex_tap`]
    /// session, capturing exact `0x30` word-duplex offsets, multi-coprocessor `HiddenShape` &
    /// `MaskBank` steps, `ClaimBatchProof` sumcheck rounds, `UniformPlan::code_point(rho)`,
    /// aligned 25-word `DuplexState` handoff call index, and `binpcs_opening_stmt_digest` for
    /// `fixed_point_semvm_verifier.sembook`.
    pub(crate) fn verify_zk_and_record(
        &self,
        stmt: &SemVmStatement,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
    ) -> Result<ExtractedChildZkTrace, SemVmError> {
        self.record_zk_child(stmt, profile, proof, None)
    }

    /// Inspect the hidden opening claims after the complete ordinary
    /// child verification succeeds. The callback is diagnostic only.
    /// It cannot change the verifier transcript or authorize a receipt.
    pub fn inspect_zk_opening(
        &self,
        stmt: &SemVmStatement,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
        mut observer: impl FnMut(
            &[(Vec<BinExt>, dsig_slab::hidden::Hid)],
            &[dsig_binfield::zk_masks::SparseQuery],
            &BinTranscript,
        ),
    ) -> Result<(BinExt, Vec<BinExt>), SemVmError> {
        let trace = self.record_zk_child_with_observer(
            stmt, profile, proof, None, Some(&mut observer),
        )?;
        Ok((trace.batch_weight, trace.code_point_rho))
    }

    // A receiver-registered opening book consumes the PCS suffix in its own
    // execution. Only an explicitly supplied advice plan may defer the
    // native PCS decision.
    pub(crate) fn record_zk_child(
        &self,
        stmt: &SemVmStatement,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
        inline: Option<&pcs_advice::PcsAdviceSelection>,
    ) -> Result<ExtractedChildZkTrace, SemVmError> {
        self.record_zk_child_with_observer(stmt, profile, proof, inline, None)
    }

    fn record_zk_child_with_observer(
        &self,
        stmt: &SemVmStatement,
        profile: BinZkProfile,
        proof: &SemVmZkProof,
        inline: Option<&pcs_advice::PcsAdviceSelection>,
        observer: Option<&mut dyn FnMut(
            &[(Vec<BinExt>, dsig_slab::hidden::Hid)],
            &[dsig_binfield::zk_masks::SparseQuery],
            &BinTranscript,
        )>,
    ) -> Result<ExtractedChildZkTrace, SemVmError> {
        let shape = &proof.trace_shape;
        self.validate_shape(shape, true)?;
        let plan = self.build_zk_systems_and_layout(shape, false)?;
        let layout = &plan.layout;

        let cos = self.hidden_coprocessors(&plan, stmt, shape, None)?;
        let shapes = cos.mask_shapes(layout, proof)?;

        let dsig_slab::zk::ZkSlabOpening::Uniform(opening) = &proof.opening;
        if opening.profile != profile {
            return Err(SemVmError::Opening("profile mismatch".into()));
        }
        let cop_slots: usize = shapes.iter().flatten().flatten().map(|d| d + 1).sum();
        let SemOpeningPlan { plan: uplan, reserved, wire, pinned } = SemZkSchedule::standard(profile, Destination::Chain, false).opening_plan(layout, cop_slots)?;
        if pinned.is_some() && inline.is_some() {
            // A registered book that consumes the opening verifies the plan table's shapes only:
            // its children are proved at `Qrom148` (`DagPcdSecurityBudget::node_zk_profile` under
            // `ZERO_LOSS_128_1M`), which has no small-table rows.
            return Err(SemVmError::Opening("a small-table opening has no in-book verifier".into()));
        }
        let num_masks = cop_slots + 2 * uplan.params.bit_vars;
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let stmt_total_words = stmt_bytes.len() / 8;

        let cur_a = |tr: &BinTranscript| dsig_field::duplex::duplex_tap_cursor().0 + tr.pending_len();

        let mut t = BinTranscript::new(PROTOCOL_ZK);
        let mut a_params_off = 0usize;
        let mut a_uniform_off = 0usize;
        let mut a_stmt_hdr_off = 0usize;
        let mut a_profile_off = 0usize;
        let mut a_root_off = 0usize;
        let bound = dsig_binfield::pcs::BoundStatement::bind_with(
            &uplan.params,
            &opening.commitment,
            &mut t,
            b"dsig-spine/zk/statement",
            b"dsig-spine/zk/roots",
            |tr| {
                tr.absorb_header(b"dsig-spine/zk/statement", b"dsig-spine/zk/pcs/uniform/v1");
                a_params_off = cur_a(tr);
            },
            |tr| {
                a_uniform_off = cur_a(tr);
                tr.absorb_words(
                    b"dsig-spine/zk/statement",
                    &[uplan.uniform_rows as u64, uplan.pad_bits as u64, num_masks as u64],
                );
                let mut shape_words = Vec::new();
                shape_words.push(shapes.len() as u64);
                for cop in &shapes {
                    shape_words.push(cop.len() as u64);
                    for degs in cop {
                        shape_words.push(degs.len() as u64);
                        for &d in degs {
                            shape_words.push(d as u64);
                        }
                    }
                }
                tr.absorb_words(b"dsig-spine/zk/statement", &shape_words);
                tr.absorb_words(b"dsig-spine/zk/statement", &layout.descriptor_words());
                a_stmt_hdr_off = cur_a(tr);
                tr.absorb_header(b"dsig-spine/zk/statement", &stmt_bytes);
                a_profile_off = cur_a(tr);
                tr.absorb_small(b"dsig-spine/zk/statement", &[profile.id()]);
                a_root_off = cur_a(tr);
            },
        );

        let mut all_claims: Vec<(Vec<BinExt>, dsig_slab::hidden::Hid)> = Vec::new();
        let mut all_sparse = Vec::new();
        let mut cop_steps = Vec::with_capacity(shapes.len());
        let mut run_counts = Vec::with_capacity(shapes.len());
        let mut mask_base = 0usize;

        #[cfg(test)]
        let bank_start = std::env::var_os("DWW_FP_BANK").filter(|x| x == "1").map(|_| t.clone());
        #[cfg(test)]
        let mut ragged_start = None;
        macro_rules! step_co {
            ($fam:expr, $co:expr, $pf:expr, $label:expr) => {{
                let run_idx = cop_steps.len();
                #[cfg(test)]
                if $fam == 1 {
                    ragged_start = bank_start.as_ref().map(|_| t.clone());
                }
                let a_run_off = cur_a(&t);
                t.absorb_word(b"dsig-spine/zk/coprocessor", run_idx as u64);
                let hs = ($co).hidden_shape(layout);
                let (hid, qs) = dsig_slab::hidden::run_coprocessor_verifier($co, layout, $pf, mask_base, &mut t)
                    .map_err(|e| SemVmError::Rejected { coprocessor: $label.into(), reason: format!("{e:?}") })?;
                let (a_cross_off, seal_squeeze) = if hs.products > 0 {
                    let (_, n_sq, _) = dsig_field::duplex::duplex_tap_cursor();
                    (cur_a(&t) - 10 * hs.products, n_sq - 1)
                } else {
                    (0, 0)
                };
                cop_steps.push(ExtractedCoprocessorStep {
                    family_tag: $fam,
                    sends: hs.sends,
                    products: hs.products,
                    a_run_off,
                    a_cross_off,
                    seal_squeeze,
                });
                run_counts.push((hid.len(), qs.len()));
                mask_base += hs.slots().max(1);
                all_claims.extend(hid);
                all_sparse.extend(qs);
            }};
        }

        visit_hidden!(cos, proof, step_co);
        debug_assert_eq!(mask_base, cop_slots);

        // Record `ClaimBatchProof` rounds synchronously with `verify_claim_batch_hidden`!
        #[cfg(test)]
        let ragged_check = ragged_start.map(|start| (start, t.clone()));
        let a_cb_start = cur_a(&t);
        let (_, sq_before_cb, _) = dsig_field::duplex::duplex_tap_cursor();
        #[cfg(test)]
        let weight_check = std::env::var_os("DREGG_WEIGHT_BOOK").map(|path| (path, t.clone()));
        let observed = observer.as_ref().map(|_| (all_sparse.len(), t.clone()));
        let (reduced, batch_q, _batch_initial, batch_weight) =
            dsig_slab::claim_batch::verify_claim_batch_hidden_with_weights(
                &reserved, &all_claims, mask_base, &opening.batch, &mut t,
            )
            .map_err(|e| SemVmError::Opening(format!("claim batch: {e:?}")))?;
        // `verify_claim_batch_hidden` absorbed: `1` (`claims.len()`), `5 * all_claims.len()` (`h.c`),
        // squeezed `gamma` (`sq_before_cb`), then for round `j = 0..bit_vars`: absorbed `10` words
        // (`sent = [c0, c2]`) and squeezed `rho[j]` (`sq_before_cb + 1 + j` at `pos = 0`), then
        // absorbed `5` words (`opening.batch.value`).
        let a_batch_final_val_off = a_cb_start + 1 + 5 * all_claims.len() + 10 * opening.batch.rounds.len();
        debug_assert_eq!(cur_a(&t), a_batch_final_val_off + 5);
        let first_rho_squeeze = sq_before_cb + 1;
        let (rho, batch_final_val) = reduced;
        #[cfg(test)]
        if let Some((path, pre_batch)) = weight_check {
            fp_weight::check(path.as_ref(), &reserved, &all_claims, pre_batch, &rho, batch_weight)?;
        }
        let batch_offset_c = batch_q.as_ref().map_or(BinExt::ZERO, |q| q.value);

        if let Some(q) = batch_q {
            all_sparse.push(q);
        }
        // Fold bank queries (`lambda = t.challenge_ext()`) and align `t`!
        let word_claim = dsig_slab::zk::fold_bank_queries(&reserved, num_masks, &all_sparse, &mut t)
            .map_err(|e| SemVmError::Opening(format!("bank: {e:?}")))?;
        t.align();
        let (_, _, calls_after_align) = dsig_field::duplex::duplex_tap_cursor();
        let snapshot_call_idx = calls_after_align - 1;
        let aligned_duplex_state = *t.state();
        #[cfg(test)]
        if let Some((start, pre_batch)) = ragged_check {
            crate::fp_ragged::check_child(start, pre_batch, &cos.regions, layout, &proof.regions,
                &all_sparse, &all_claims, &rho, &reserved,
                word_claim.as_ref().expect("batch has an unshared final pad"), aligned_duplex_state);
        }

        let code_point_rho = uplan.code_point(&rho);
        let opening_stmt_digest = binpcs_opening_stmt_digest(
            &uplan.params,
            &aligned_duplex_state,
            &opening.commitment.root,
            &[(code_point_rho.clone(), batch_final_val)],
        );

        let pcs_view = pcs_advice::fp_pcs::prepare(
            &uplan, opening, aligned_duplex_state, &code_point_rho, batch_final_val,
            num_masks, word_claim.as_ref(), inline,
        );
        if inline.is_some() && pcs_view.is_none() {
            return Err(SemVmError::Opening("registered child PCS advice mismatch".into()));
        }

        // The book consumes the aligned prefix. Verify the host-only PCS
        // suffix immediately on this transcript without copying the proof.
        let observe_pcs_tape = observer.is_some();
        let check_opening = || {
            let run = || uplan.verify_bound_encoded(&bound, &opening.commitment, &[(rho, batch_final_val)],
                word_claim.as_ref(), &opening.pcs, wire, &mut t);
            let checked = if observe_pcs_tape { run() }
                else { dsig_field::duplex::without_duplex_tap(run) };
            checked.map_err(|e| SemVmError::Opening(format!("child PCS: {e:?}")))
        };
        if pcs_view.is_none() {
            check_opening()?;
        }

        if let (Some(observer), Some((sparse_len, pre))) = (observer, observed) {
            observer(&all_claims, &all_sparse[..sparse_len], &pre);
        }

        Ok(ExtractedChildZkTrace {
            uniform_plan: uplan,
            stmt_total_words,
            a_params_off,
            a_uniform_off,
            a_stmt_hdr_off,
            a_profile_off,
            a_root_off,
            snapshot_call_idx,
            aligned_duplex_state,
            first_rho_squeeze,
            a_cb_start,
            batch_weight,
            a_batch_final_val_off,
            batch_final_val,
            batch_offset_c,
            code_point_rho,
            opening_stmt_digest,
            coprocessors: cop_steps,
            run_counts,
            pcs_view,
        })
    }
}

/// Owned wrapper around [`dsig_slab::carried_public::ClaimBatchTilingOracle`] so deferred
/// verification helpers can return a boxed oracle without borrowing a transient local [`Layout`].
struct OwnedTilingOracle {
    layout: Layout,
    matrix_id: BinDigest,
}

impl OwnedTilingOracle {
    fn new(layout: Layout) -> Self {
        let matrix_id = dsig_slab::carried_public::PublicMatrixOracle::matrix_id(
            &dsig_slab::carried_public::ClaimBatchTilingOracle::new(&layout),
        );
        Self { layout, matrix_id }
    }
}

impl dsig_slab::carried_public::PublicMatrixOracle for OwnedTilingOracle {
    fn matrix_id(&self) -> BinDigest {
        self.matrix_id
    }

    fn kind(&self) -> dsig_slab::carried_public::PublicMatrixKind {
        dsig_slab::carried_public::ClaimBatchTilingOracle::new(&self.layout).kind()
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        dsig_slab::carried_public::ClaimBatchTilingOracle::new(&self.layout).eval(point)
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        dsig_slab::carried_public::ClaimBatchTilingOracle::new(&self.layout)
            .prove_fold_sumcheck(points, alphas, t)
    }
}

/// Prover-side deferred public-matrix advice for [`SemVmProgram::verify_binpcs_deferred`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmDeferredAdvice {
    pub regions: dsig_slab::word_ops::RaggedDeferredAdvice,
    pub perm: Option<dsig_keccak_gkr::KeccakDeferredAdvice>,
    pub tiling: Vec<BinExt>,
}

#[derive(Clone, Debug)]
pub(crate) struct ExtractedCoprocessorStep {
    pub family_tag: u64,
    pub sends: usize,
    pub products: usize,
    pub a_run_off: usize,
    pub a_cross_off: usize,
    pub seal_squeeze: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct ExtractedChildZkTrace {
    pub uniform_plan: dsig_binfield::pcs::uniform::UniformPlan,
    pub pcs_view: Option<([u64;4], Vec<u64>)>,
    pub stmt_total_words: usize,
    pub a_params_off: usize,
    pub a_uniform_off: usize,
    pub a_stmt_hdr_off: usize,
    pub a_profile_off: usize,
    pub a_root_off: usize,
    pub snapshot_call_idx: usize,
    pub aligned_duplex_state: DuplexState,
    pub first_rho_squeeze: usize,
    pub a_cb_start: usize,
    pub batch_weight: BinExt,
    pub a_batch_final_val_off: usize,
    pub batch_final_val: BinExt,
    pub batch_offset_c: BinExt,
    pub code_point_rho: Vec<BinExt>,
    pub opening_stmt_digest: [u64; 4],
    pub coprocessors: Vec<ExtractedCoprocessorStep>,
    /// Per coprocessor run, how many claims it returned and how many bank queries it stated.
    pub run_counts: Vec<(usize, usize)>,
}

/// The arena as a link target: `2^(log_k - 1)` pair records (cons cells) of two words, entry `p`
/// holding words `2p, 2p + 1`, indexed by the cell number itself, so a port's address must be a
/// cell of the arena.
fn arena_target(seg: SegId, log_k: usize) -> LinkTarget {
    LinkTarget { parts: vec![TargetPart { seg, entry_vars: log_k - 1, slot_vars: 7, columns: vec![0, 64] }], indexed: true }
}

struct ZkPlan {
    entry: EntrySystem,
    layout: Layout,
}

fn pin_entry_statement(
    w: &mut Wiring,
    mut pos: impl FnMut(usize) -> usize,
    entry: &EntrySystem,
    stmt: &SemVmStatement,
    fuel_envelope: Option<u64>,
) {
    w.fix_word(pos(entry.w_en), u64::MAX, 64);
    w.fix_word(pos(entry.w_region), stmt.entry_region, 64);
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
    // A state entry's public argument and output words (their counts are the statement's:
    // `SemVmProgram::check_statement_widths`).
    if let Some(st) = &entry.state {
        for (&word, &v) in st.w_args.iter().zip(&stmt.args).chain(st.w_outs.iter().zip(&stmt.outs)) {
            w.fix_word(pos(word), v, 64);
        }
    }
}

/// Variables of the `intmul` segment for `2^lm` multiplications: four words each.
fn intmul_segment_vars(lm: usize) -> usize {
    6 + 2 + lm
}

/// The multiplication coprocessor of a trace with `2^lm` multiplication slots: slot `x` is the
/// [`MulShape::WORD`] row `[a, b, lo, hi]` of words `4x..4x + 4` of the `intmul` segment, its
/// mask segment `intmulmask`, which is laid out for `GF(2^320)` and of which a narrower field takes
/// the first words. Padding slots are zero words (`0 * 0 = 0`).
fn sem_mul_co<E: MulField>(layout: &Layout, lm: usize) -> Result<IntMulCo<E>, SemVmError> {
    IntMulCo::new(layout, "intmul", "intmulmask", MulShape::WORD, (0..4u32 << lm).collect())
        .map_err(|e| SemVmError::Layout(format!("intmul: {e:?}")))
}

/// Write the operand words `[a, b, lo, hi]` of every multiplication, in slot order, into the
/// `intmul` segment (the rest stays zero).
fn fill_intmul_rows(layout: &Layout, rows: &[u64], words: &mut [u64]) -> Result<(), SemVmError> {
    let seg = layout.id("intmul").ok_or_else(|| SemVmError::Layout("missing intmul seg".into()))?;
    let dst = &mut words[layout.word_range(seg)];
    if rows.len() > dst.len() {
        return Err(SemVmError::Prove("more multiplications than intmul slots".into()));
    }
    dst[..rows.len()].copy_from_slice(rows);
    Ok(())
}

/// Fill the mask segment of the trace's `IntMulCo`, if it has one, from the prover's generator.
fn fill_intmul_mask(layout: &Layout, shape: &SemTraceShape, words: &mut [u64], rng: &mut XofRng) -> Result<(), SemVmError> {
    if let Some(lm) = shape.intmul_log_n {
        sem_mul_co::<BinExt>(layout, lm)?.fill_mask(layout, words, rng);
    }
    Ok(())
}

/// Wire the words of multiplication `m` of a region lane (`word_pos`) to its slot's four words
/// (`slot_word_pos(0..4)`: `a`, `b`, `lo`, `hi`) in the `intmul` segment.
fn wire_intmul_slot(
    w: &mut Wiring,
    mut word_pos: impl FnMut(usize) -> usize,
    mut slot_word_pos: impl FnMut(usize) -> usize,
    m: &WordMulBinding,
) {
    for (k, word) in [m.a_word, m.b_word, m.lo_word, m.hi_word].into_iter().enumerate() {
        w.equal_run(word_pos(word), slot_word_pos(k), 64);
    }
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
    /// Calls and returns through a pointer: every lookup call port of this record width reads the
    /// activation it calls, among the regions whose record has that width (`8` without carried
    /// inputs; the entry's root call is one of those).
    Exec(usize),
}

/// The width of a record without carried inputs.
const RECORD_WORDS: usize = 8;

impl LinkKind {
    /// The prefix of the link's pointer segments.
    fn prefix(self) -> String {
        match self {
            Self::Arena => "p".into(),
            Self::Hash => "q".into(),
            Self::Exec(RECORD_WORDS) => "c".into(),
            Self::Exec(w) => format!("c{w}_"),
        }
    }
}

/// A companion table of an aligned port: region `region`'s port `port`, `2^lane_vars` instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Companion {
    region: usize,
    port: usize,
    lane_vars: usize,
}

impl Companion {
    fn seg(&self) -> String {
        format!("al{}_{}", self.region, self.port)
    }
}

// The checks a test may switch off on both sides, to show a forgery is refused by that check and
// by nothing else (the mutation half of a refusal test).
#[cfg(test)]
thread_local! {
    pub(crate) static SKIP_CHECK: core::cell::Cell<&'static str> = const { core::cell::Cell::new("") };
    /// A test's lie in the native executor: every static read by region `.0` of row `.2` of region
    /// `.1` has word `.3` of its values XORed with `.4`, and the run goes on from there (a forgery
    /// consistent everywhere but at the static links).
    static LOOK_LIE: core::cell::Cell<Option<(usize, usize, usize, usize, u64)>> = const { core::cell::Cell::new(None) };
    /// A test's lie in the native executor: every table read of row `.0` has word `.1` of its
    /// values XORed with `.2`.
    pub(crate) static TABLE_LIE: core::cell::Cell<Option<(usize, usize, u64)>> = const { core::cell::Cell::new(None) };
    /// A test's lie in the native executor: the enabled read number `.2` (from 0) of Twist port
    /// `.1` of region `.0` returns its word XORed with `.3`, and the run goes on from there (a
    /// table whose rows all hold and whose port is not a memory).
    pub(crate) static TWIST_LIE: core::cell::Cell<Option<(usize, usize, usize, u64)>> = const { core::cell::Cell::new(None) };
    /// A test switches off the prover's replay of the Twist ports in table order, to hand the
    /// verifier a table the replay would stop.
    pub(crate) static TWIST_REPLAY_OFF: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

fn skip_check(name: &str) -> bool {
    #[cfg(test)]
    return SKIP_CHECK.with(|s| s.get().split('+').any(|x| x == name));
    #[cfg(not(test))]
    {
        let _ = name;
        false
    }
}

/// One host of a pointer link, by segment name (see [`SemVmProgram::link_hosts`]).
struct LinkHostSpec {
    seg: String,
    ptr_seg: String,
    /// The host region (`None` for the entry).
    region: Option<usize>,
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

/// A challenge field a transparent `BinPcs` proof runs over ([`SemBinPcsPolicy::over`]):
/// `GF(2^320)`, and `GF(2^192)` for a book whose coprocessors all run there.
///
/// The field rows of a book are equations of the proof's field. An execution computes them in
/// `GF(2^320)`; a proof over `GF(2^192)` says that `A * B + C = 0` holds there of each slot's limbs
/// `c_0 .. c_4` read as `sum c_l Y^l` with `Y^3 = Y + 1` ([`dsig_slab::binext_mul::limbs_in`]). The two
/// agree on products of values of degree below three in `Y`, which is what a book proved over
/// `GF(2^192)` multiplies.
pub trait SemField: GkrField + MulField {}
impl SemField for BinExt {}
impl SemField for BinExt192 {}

const ONLY_320: &str = "this coprocessor runs over GF(2^320) only";

/// A region's field rows over the challenge field `E`, or why they have no meaning there.
fn field_over<E: ChallengeField>(co: SimdBinExtMulCo<'_>) -> Result<SimdBinExtMulCo<'_, E>, String> {
    co.over::<E>().map_err(|e| match e {
        BinExtMulError::Field => {
            "a field system with a Frobenius term or a coefficient outside GF(2^64) runs over GF(2^320) only".into()
        }
        e => format!("{e:?}"),
    })
}

/// A transparent opening's prover (`BinPcs` or OuterLab71) as [`SemVmProgram::prove_transparent`]
/// uses it, over the challenge field `E`.
trait TransparentProver<E: ChallengeField = BinExt> {
    fn run_co<C: CoProver<E>>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug;

    /// A coprocessor that runs over `GF(2^320)` only: refused at another field.
    fn run_320<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug;
}

/// A transparent opening's verifier, as [`SemVmProgram::verify_transparent`] uses it.
trait TransparentVerifier<E: ChallengeField = BinExt> {
    fn run_co<C: CoVerifier<E>>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug;

    /// [`TransparentProver::run_320`]'s receiver.
    fn run_320<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug;
}

impl<E: SemField> TransparentProver<E> for SlabProver<E> {
    fn run_co<C: CoProver<E>>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, rng, t).map_err(|e| SemVmError::Prove(format!("{name}: {e:?}")))
    }

    fn run_320<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        match (self as &mut dyn core::any::Any).downcast_mut::<SlabProver>() {
            Some(sp) => sp.run(c, rng, t).map_err(|e| SemVmError::Prove(format!("{name}: {e:?}"))),
            None => Err(SemVmError::Prove(format!("{name}: {ONLY_320}"))),
        }
    }
}

impl TransparentProver for SlabOuterLabProver {
    fn run_co<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, rng, t).map_err(|e| SemVmError::Prove(format!("{name}: {e:?}")))
    }

    fn run_320<C: CoProver>(&mut self, name: &str, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        TransparentProver::run_co(self, name, c, rng, t)
    }
}

/// `SEMVM_EXEC_TRACE=1` prints every activation of a native execution that ends in another
/// outcome than `Ok`, innermost first: the first line names the region whose own row trapped.
fn exec_trace_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SEMVM_EXEC_TRACE").is_some_and(|v| v != "0"))
}

/// `SEMVM_VERIFY_TRACE=1` prints, per coprocessor the transparent verifier runs and for the
/// opening, its operation counts (with `dsig-field/opcount`) and wall time.
fn verify_trace_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SEMVM_VERIFY_TRACE").is_some_and(|v| v != "0"))
}

fn verify_traced<T>(name: &str, f: impl FnOnce() -> T) -> T {
    if !verify_trace_on() {
        return f();
    }
    let (b, t0) = (dsig_field::opcount::snapshot(), std::time::Instant::now());
    let r = f();
    let (a, dt) = (dsig_field::opcount::snapshot(), t0.elapsed());
    let ops: Vec<String> = dsig_field::opcount::OPS.iter().zip(b.iter().zip(a)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect();
    eprintln!("[semvm-verify] {name:<16} {:>9.3} ms {}", dt.as_secs_f64() * 1e3, ops.join(" "));
    r
}

impl<E: SemField> TransparentVerifier<E> for SlabVerifier<E> {
    fn run_co<C: CoVerifier<E>>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        crate::transparent_child::run_starts(name, t, self.collected_claims().len());
        verify_traced(name, || self.run(c, proof, t))
            .map_err(|e| SemVmError::Rejected { coprocessor: name.into(), reason: format!("{e:?}") })?;
        crate::transparent_child::run_ends(self.collected_claims());
        Ok(())
    }

    fn run_320<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        match (self as &mut dyn core::any::Any).downcast_mut::<SlabVerifier>() {
            Some(sv) => TransparentVerifier::run_co(sv, name, c, proof, t),
            None => Err(SemVmError::Rejected { coprocessor: name.into(), reason: ONLY_320.into() }),
        }
    }
}

impl TransparentVerifier for SlabOuterLabVerifier {
    fn run_co<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        self.run(c, proof, t).map_err(|e| SemVmError::Rejected { coprocessor: name.into(), reason: format!("{e:?}") })
    }

    fn run_320<C: CoVerifier>(&mut self, name: &str, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SemVmError>
    where
        C::Error: core::fmt::Debug,
    {
        TransparentVerifier::run_co(self, name, c, proof, t)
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
// Policies, Prover Options & Wire Codecs
// ------------------------------------------------------------------------------------------------

mod backend {
    use super::{SemRandomness, SemVmError, SemVmProgram, SemVmStatement};

    /// What [`SemVmProgram::prove`] and [`SemVmProgram::verify`] ask of a policy. The trait is
    /// public in a private module, so the three policies beside it are its only implementors.
    pub trait Backend {
        /// The proof the backend produces and its receiver checks.
        type Proof;
        /// What the prover starts from.
        type Input<'a>;
        /// The seed of the prover's generator.
        fn seed(&self, randomness: SemRandomness) -> Result<[u8; 32], SemVmError>;
        fn prove(&self, program: &SemVmProgram, input: Self::Input<'_>, seed: [u8; 32]) -> Result<Self::Proof, SemVmError>;
        fn verify(&self, program: &SemVmProgram, stmt: &SemVmStatement, proof: &Self::Proof) -> Result<(), SemVmError>;
    }
}

/// What the prover and the receiver of a proof fix out of band: the opening backend and its
/// parameters. The three policies are [`SemBinPcsPolicy`], [`SemOuterLabPolicy`] and
/// [`SemHidingPolicy`].
///
/// A receiver hands its own value to [`SemVmProgram::verify`]. None of it is read from the proof,
/// so a proof cannot choose its backend, target, encoding, profile, schedule or envelope; and the
/// policy's type fixes the proof's type, so a proof of another backend is not an argument
/// `verify` takes.
pub trait SemVerifyPolicy: backend::Backend + Copy + core::fmt::Debug {}

impl<E: SemField> SemVerifyPolicy for SemBinPcsPolicy<E> {}
impl SemVerifyPolicy for SemOuterLabPolicy {}
impl SemVerifyPolicy for SemHidingPolicy<'_> {}

/// Transparent `BinPcs` (`SPO2` [`SlabOpening`]) at a [`BinTarget`], its Merkle openings in an
/// [`OpeningEncoding`], the proof over the challenge field `E`: the constructors make it over
/// `GF(2^320)` and [`Self::over`] changes the field. Hides nothing.
///
/// The field is the receiver's, as the target is: a proof over another field is not an argument
/// its `verify` takes. A proof over fewer words is shorter and cheaper to check, and its
/// sum-checks' errors are over the smaller field (`2^-192` a root where the other has `2^-320`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemBinPcsPolicy<E: ChallengeField = BinExt> {
    pub target: BinTarget,
    /// Where the proof goes, which picks `target`'s row (`BinPcsParams::for_destination`).
    pub dest: Destination,
    pub encoding: OpeningEncoding,
    shape: Shape,
    field: core::marker::PhantomData<E>,
}

/// Whose shape a policy's opening has, and the hash of its transcript and trees.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    /// The target's row for the destination.
    Row,
    /// Keccak-256 for the transcript and the trees, which a chain computes natively, and a shape of opening whose field work is
    /// small ([`SemBinPcsPolicy::keccak`]).
    Keccak(ChainOpening),
    /// The word duplex and its trees, as a row has, for a table of rows that checks the proof ([`SemBinPcsPolicy::table`]).
    Table(TableOpening),
}

/// The shape of an opening for a proof that a table of rows checks ([`SemBinPcsPolicy::table`]): the code's rate, the variables of the
/// final polynomial, the bits of grinding, the variables of the first fold, and the most a later one has. The later folds are as few as
/// that allows and as even as they can be, the larger first. The queries are the accounting's for the policy's target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableOpening {
    pub log_inv_rate: usize,
    pub final_vars: usize,
    pub grinding: u32,
    pub first_fold: usize,
    pub fold: usize,
}

/// `vars` variables in `trees` folds as even as they can be, the larger first.
fn even_folds(vars: usize, trees: usize) -> impl Iterator<Item = usize> {
    (0..trees).map(move |i| vars / trees + usize::from(i < vars % trees))
}

/// The shape of an opening for a program on a chain ([`SemBinPcsPolicy::keccak`]): the code's rate, the variables of the final
/// polynomial and the bits of grinding. The queries are the accounting's for the policy's target at that rate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainOpening {
    pub log_inv_rate: usize,
    pub final_vars: usize,
    pub grinding: u32,
}

impl ChainOpening {
    /// Rate `2^-4`, a final polynomial of 6 variables, 20 bits of grinding.
    pub const EVEN: Self = Self { log_inv_rate: 4, final_vars: 6, grinding: 20 };
}

impl SemBinPcsPolicy {
    /// `target`'s row for `dest` under [`OpeningEncoding::Merged`], for proofs a native verifier
    /// reads.
    pub fn new(target: BinTarget, dest: Destination) -> Self {
        Self { target, dest, encoding: OpeningEncoding::Merged, shape: Shape::Row, field: core::marker::PhantomData }
    }

    /// For a program on a chain that hashes natively and has no field instructions: `dsig_solana_wire::semvm` checks these proofs. A
    /// receiver of either kind refuses the other.
    pub fn keccak(target: BinTarget) -> Self {
        Self::keccak_shaped(target, ChainOpening::EVEN)
    }

    /// [`Self::keccak`] with an opening of the shape `shape`.
    pub fn keccak_shaped(target: BinTarget, shape: ChainOpening) -> Self {
        Self { shape: Shape::Keccak(shape), ..Self::new(target, Destination::Chain) }
    }

    /// For a table of rows that checks the proof, its hashing included: every permutation is 37 or 38 rows, so the opening's shape is
    /// the caller's, and what is hashed is a function of it alone ([`OpeningEncoding::CanopyPaths`]).
    pub fn table(target: BinTarget, shape: TableOpening) -> Self {
        Self { shape: Shape::Table(shape), encoding: OpeningEncoding::CanopyPaths, ..Self::new(target, Destination::Chain) }
    }
}

impl<E: ChallengeField> SemBinPcsPolicy<E> {
    /// The same policy with the proof over the challenge field `F`.
    pub fn over<F: ChallengeField>(self) -> SemBinPcsPolicy<F> {
        SemBinPcsPolicy { target: self.target, dest: self.dest, encoding: self.encoding, shape: self.shape, field: core::marker::PhantomData }
    }

    /// The same target under `encoding` ([`OpeningEncoding::CanopyPaths`] for proofs a program
    /// verifies). A receiver of one encoding refuses the other.
    pub fn with_encoding(self, encoding: OpeningEncoding) -> Self {
        Self { encoding, ..self }
    }

    fn transcript(&self) -> BinTranscript {
        if matches!(self.shape, Shape::Keccak(_)) { BinTranscript::new_evm(PROTOCOL_KECCAK) } else { BinTranscript::new(PROTOCOL_BINPCS) }
    }

    /// Hashing costs such a verifier next to nothing beside a product, so the final polynomial is small and the trees are many:
    /// folds of 5 and then mostly 3 or 4 variables down to the final polynomial's. The queries are the accounting's for the target.
    fn keccak_params(bit_vars: usize, target: BinTarget, shape: ChainOpening) -> Result<BinPcsParams, String> {
        let left = bit_vars.checked_sub(6 + shape.final_vars + 5 + 2).ok_or("a table too small for a chain's opening")? + 2;
        let trees = (left / 3).max(left.div_ceil(4));
        let folds = [5].into_iter().chain(even_folds(left, trees)).collect();
        BinPcsParams::new_with_schedule(bit_vars, shape.log_inv_rate, folds, shape.final_vars, target, shape.grinding)
            .map(BinPcsParams::with_keccak_merkle)
            .map_err(|e| format!("params: {e:?}"))
    }

    /// The opening parameters of a table of `2^bit_vars` bits under a [`TableOpening`].
    pub fn table_params(bit_vars: usize, target: BinTarget, shape: TableOpening) -> Result<BinPcsParams, String> {
        let left = bit_vars.checked_sub(6 + shape.final_vars + shape.first_fold).ok_or("a table too small for the opening's folds")?;
        if shape.fold == 0 {
            return Err("folds of no variables".into());
        }
        let folds = [shape.first_fold].into_iter().chain(even_folds(left, left.div_ceil(shape.fold))).collect();
        BinPcsParams::new_with_schedule(bit_vars, shape.log_inv_rate, folds, shape.final_vars, target, shape.grinding).map_err(|e| format!("params: {e:?}"))
    }

    /// The opening parameters of a table with this layout.
    /// Ledger openings share the VM policy parameters.
    pub fn params(&self, layout: &Layout) -> Result<BinPcsParams, String> {
        let vars = layout.committed_vars();
        Ok(match self.shape {
            Shape::Keccak(shape) => return Self::keccak_params(vars, self.target, shape),
            Shape::Table(shape) => Self::table_params(vars, self.target, shape)?,
            Shape::Row => BinPcsParams::for_destination(vars, self.target, self.dest).map_err(|e| format!("params: {e:?}"))?,
        }
        .with_encoding(self.encoding))
    }
}

/// Compressed `Ring71` LaBRADOR [`SlabOuterLabProof`] (`SPA1`) at a [`BinTarget`]. Hides nothing.
///
/// The lattice opening has two levels ([`SecurityTier`]) and takes its own from the target
/// ([`dsig_compress::tier_for_target`]): `Standard128` (`delta_0 <= 1.003409`, `145.7`-bit classical
/// / `128.2`-bit quantum Core-SVP, a whole opening below `2^-128`) for every 128-bit target, and
/// `Everyday80` (`delta_0 <= 1.0045`, `97.8` / `86.1` bits, `2^-123.33` a fold round) for
/// [`BinTarget::Everyday80`] alone. The target is the receiver's, as [`SemBinPcsPolicy`]'s is: the
/// tier fixes the shape of the opening and is in the parameters its transcript absorbs, so a
/// receiver at a 128-bit target refuses a proof made at `Everyday80`.
///
/// A table of `2^18` bits opens in 62,826 B at `Standard128` and 51,783 B at `Everyday80`; its
/// [`SemBinPcsPolicy`] opening at `Qrom128` is 63,224 B (the Merkle path book of
/// `tests/sem_vm_v2.rs`, 2026-12-23).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemOuterLabPolicy {
    pub target: BinTarget,
}

impl SemOuterLabPolicy {
    pub fn new(target: BinTarget) -> Self {
        Self { target }
    }

    /// The `Ring71` tier of the policy's target; an error for a target that is not deployable.
    pub fn tier(&self) -> Result<SecurityTier, SemVmError> {
        tier_for_target(self.target)
            .ok_or_else(|| SemVmError::Layout(format!("no OuterLab71 tier for the target {:?}", self.target)))
    }

    /// The opening parameters of a table with this layout.
    pub(crate) fn params(&self, layout: &Layout) -> Result<SlabOuterLabParams, SemVmError> {
        let tier = self.tier()?;
        SlabOuterLabParams::for_layout_with_tier(layout, tier).ok_or_else(|| {
            SemVmError::Layout(format!("unsupported OuterLab71 bit_vars={} at {tier:?}", layout.bit_vars()))
        })
    }
}

/// Hiding zero-knowledge [`ZkSlabProver`] under the uniform opening (`ZKU1`): word rows, field
/// rows, integer multiplications, pointer links, static/adjacent links and wiring all run hiding
/// ([`ZkSlabProver::run_hidden`]).
#[derive(Clone, Copy, Debug)]
pub enum SemHidingPolicy<'a> {
    /// The schedule at `profile`: a table of up to `2^24` bits opens under the first of
    /// [`SMALL_TABLE_ROWS`] that holds it, a larger one under the slab's plan table (at
    /// `Qrom148`, which has no small-table rows, every table does).
    ///
    /// Without an envelope the proof hides the table's contents but publishes its size classes in
    /// [`SemVmZkProof::trace_shape`]: which regions ran and each one's activation count rounded
    /// up to a power of two, and the power-of-two classes of the arena, the hash operations and
    /// the multiplications.
    ///
    /// With an envelope the proof is control-flow oblivious: padded to the public
    /// [`CondSClkEnvelope`], its remaining fuel quantized to the envelope's bucket. Its receiver
    /// verifies against `envelope.quantize_statement(program, &exec.statement)`.
    ///
    /// `dest` picks the plan table's rows for a table that fits no small-table row.
    Standard { profile: BinZkProfile, dest: Destination, envelope: Option<&'a CondSClkEnvelope> },
    /// The compact `Standard128` schedule: the first of [`COMPACT_TABLE_ROWS`] that holds the
    /// table, a code eight times that of [`Self::Standard`] for the fewest proof bytes, under its
    /// own protocol label, so the receiver of one schedule refuses a proof of the other. The data
    /// and the mask bank must fit the largest row's 21,504 words; an oversize execution fails
    /// rather than switching schedules. It has the one profile and no oblivious form.
    Compact,
}

impl<'a> SemHidingPolicy<'a> {
    /// The standard schedule at `profile` for a proof that goes to `dest`, publishing the trace's
    /// size classes.
    pub fn new(profile: BinZkProfile, dest: Destination) -> Self {
        Self::Standard { profile, dest, envelope: None }
    }

    /// The standard schedule at `profile` for a proof that goes to `dest`, padded to the public
    /// `envelope`.
    pub fn oblivious(profile: BinZkProfile, dest: Destination, envelope: &'a CondSClkEnvelope) -> Self {
        Self::Standard { profile, dest, envelope: Some(envelope) }
    }
}

/// What a transparent backend proves from.
pub enum SemProveInput<'a> {
    /// A native execution, whose table the prover assembles.
    Execution(&'a SemExecution),
    /// A table from [`SemVmProgram::assemble_plain_table`], which the caller may have edited
    /// (the checks of what a receiver refuses prove from such tables), with the statement to
    /// prove it against. A table for [`SemOuterLabPolicy`] is assembled with `outerlab = true`.
    PlainTable { statement: &'a SemVmStatement, table: SemPlainTable },
}

impl<'a> From<&'a SemExecution> for SemProveInput<'a> {
    fn from(exec: &'a SemExecution) -> Self {
        Self::Execution(exec)
    }
}

/// The bytes the prover's generator is seeded from.
#[derive(Clone, Copy)]
pub enum SemRandomness {
    /// Bytes from the caller. The hiding backend mixes them with 32 fresh bytes of the operating
    /// system's generator ([`crate::fresh_zk_seed`]; on freestanding `wasm32`, the host's
    /// `getrandom` backend) and refuses to prove where there is none, so two proofs of one
    /// execution differ and hiding never rests on what the caller passes: a constant is safe.
    /// The transparent backends hide nothing and are a function of these bytes.
    CallerEntropy([u8; 32]),
    /// Every mask, pad and blind a function of this seed and the execution alone, so the proof is
    /// reproducible. Anyone who knows the seed can test a guessed witness by proving it again and
    /// comparing bytes: tests and measurements only, and absent from a production build.
    #[cfg(any(test, feature = "deterministic-testing"))]
    FixedSeedForTesting([u8; 32]),
}

impl SemRandomness {
    fn bytes(self) -> [u8; 32] {
        match self {
            Self::CallerEntropy(bytes) => bytes,
            #[cfg(any(test, feature = "deterministic-testing"))]
            Self::FixedSeedForTesting(bytes) => bytes,
        }
    }
}

/// Where the prover's kernels run. The proof bytes do not depend on it.
#[derive(Clone, Default)]
pub enum SemDevice {
    #[default]
    Cpu,
    /// The Vulkan device of this GPU service (`dsig_slab::gpu`), which other provers may share.
    /// `stats` receives what the last proof ran on it, CPU fallbacks included.
    #[cfg(feature = "vulkan")]
    Vulkan {
        device: dsig_slab::gpu::GpuClient,
        stats: std::rc::Rc<std::cell::Cell<dsig_slab::gpu::GpuScopeStats>>,
    },
}

/// Everything [`SemVmProgram::prove`] is told beside its input: the receiver's policy, and the
/// prover's own randomness and device.
#[derive(Clone)]
pub struct SemProveOptions<P> {
    pub policy: P,
    pub randomness: SemRandomness,
    pub device: SemDevice,
}

impl<P: SemVerifyPolicy> SemProveOptions<P> {
    /// Prove for `policy` on the CPU from `caller_entropy` ([`SemRandomness::CallerEntropy`]).
    pub fn new(policy: P, caller_entropy: [u8; 32]) -> Self {
        Self { policy, randomness: SemRandomness::CallerEntropy(caller_entropy), device: SemDevice::Cpu }
    }

    /// Prove for `policy` reproducibly from `seed` ([`SemRandomness::FixedSeedForTesting`]).
    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn with_fixed_seed_for_testing(policy: P, seed: [u8; 32]) -> Self {
        Self { policy, randomness: SemRandomness::FixedSeedForTesting(seed), device: SemDevice::Cpu }
    }

    /// The same options on the Vulkan device of the GPU service `device`.
    #[cfg(feature = "vulkan")]
    pub fn on_vulkan(self, device: dsig_slab::gpu::GpuClient) -> Self {
        Self { device: SemDevice::Vulkan { device, stats: Default::default() }, ..self }
    }

    /// What the last proof under these options ran on their Vulkan device.
    #[cfg(feature = "vulkan")]
    pub fn vulkan_stats(&self) -> Option<dsig_slab::gpu::GpuScopeStats> {
        match &self.device {
            SemDevice::Cpu => None,
            SemDevice::Vulkan { stats, .. } => Some(stats.get()),
        }
    }
}

impl<E: SemField> backend::Backend for SemBinPcsPolicy<E> {
    type Proof = SemVmBinPcsProof<E>;
    type Input<'a> = SemProveInput<'a>;

    fn seed(&self, randomness: SemRandomness) -> Result<[u8; 32], SemVmError> {
        Ok(randomness.bytes())
    }

    fn prove(&self, program: &SemVmProgram, input: SemProveInput<'_>, seed: [u8; 32]) -> Result<SemVmBinPcsProof<E>, SemVmError> {
        let (stmt, table) = program.plain_table_input(input, false)?;
        program.prove_binpcs_table(stmt, table, self, seed)
    }

    fn verify(&self, program: &SemVmProgram, stmt: &SemVmStatement, proof: &SemVmBinPcsProof<E>) -> Result<(), SemVmError> {
        program.verify_binpcs(stmt, self, proof)
    }
}

impl backend::Backend for SemOuterLabPolicy {
    type Proof = SemVmOuterLabProof;
    type Input<'a> = SemProveInput<'a>;

    fn seed(&self, randomness: SemRandomness) -> Result<[u8; 32], SemVmError> {
        Ok(randomness.bytes())
    }

    fn prove(&self, program: &SemVmProgram, input: SemProveInput<'_>, seed: [u8; 32]) -> Result<SemVmOuterLabProof, SemVmError> {
        let (stmt, table) = program.plain_table_input(input, true)?;
        program.prove_outerlab_table(stmt, table, self, seed)
    }

    fn verify(&self, program: &SemVmProgram, stmt: &SemVmStatement, proof: &SemVmOuterLabProof) -> Result<(), SemVmError> {
        program.verify_outerlab(stmt, self, proof)
    }
}

impl backend::Backend for SemHidingPolicy<'_> {
    type Proof = SemVmZkProof;
    type Input<'a> = &'a SemExecution;

    fn seed(&self, randomness: SemRandomness) -> Result<[u8; 32], SemVmError> {
        match randomness {
            SemRandomness::CallerEntropy(entropy) => fresh_zk_seed(entropy),
            #[cfg(any(test, feature = "deterministic-testing"))]
            SemRandomness::FixedSeedForTesting(seed) => Ok(seed),
        }
    }

    fn prove(&self, program: &SemVmProgram, exec: &SemExecution, seed: [u8; 32]) -> Result<SemVmZkProof, SemVmError> {
        program.prove_hiding(exec, self, seed)
    }

    fn verify(&self, program: &SemVmProgram, stmt: &SemVmStatement, proof: &SemVmZkProof) -> Result<(), SemVmError> {
        program.verify_hiding(stmt, self, proof)
    }
}

/// Shared transparent coprocessor proof payload used by both `BinPcs` and `OuterLab71` modes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemTransparentInner<E: ChallengeField = BinExt> {
    /// The entry's rows (region 0) and every active region's rows in one batch ([`RaggedSimdWordAndCo`]).
    pub regions: RaggedSimdWordAndProof<E>,
    /// The field rows of each active region with a field system, in region order ([`SimdBinExtMulCo`]).
    pub fields: Vec<SimdBinExtMulProof<E>>,
    /// The arena lookups of every arena port ([`PointerLinkCo`]).
    pub arena_link: Option<PointerLinkProof<E>>,
    pub keccak: Option<SpongeIoProof<E>>,
    /// The sponge lookups of every hash port ([`PointerLinkCo`]).
    pub hash_link: Option<PointerLinkProof<E>>,
    pub intmul: Option<IntMulProof<E>>,
    /// The call/return lookups of every call port ([`PointerLinkCo`]), one link per record
    /// width, in order of width; none in a book without lookup calls.
    pub exec_links: Vec<PointerLinkProof<E>>,
    /// The shift check of every adjacent call port ([`AdjacentLinkCo`]).
    pub adjacent: Option<AdjacentLinkProof<E>>,
    /// Every permutation port, on the regions' own words ([`KeccakInPlaceCo`]).
    pub perm: Option<KeccakInPlaceProof<E>>,
    /// The companion tables of the aligned sponge ports, in region and port order.
    pub companions: Vec<SpongeIoProof<E>>,
    /// Every aligned port against its companion ([`AlignedLinkCo`]).
    pub aligned: Option<AlignedLinkProof<E>>,
    pub wiring: WiringProof<E>,
    /// Optional zero-column linear capability multiset channels ([`ChannelCo`]).
    pub channels: Vec<ChannelProof>,
    /// The Twist ports of the active regions, in order of region then port id ([`TwistLaneCo`]).
    pub twists: Vec<TwistLaneProof>,
}

impl<E: ChallengeField> SemTransparentInner<E> {
    /// The proofs carried per coprocessor family, in the order the coprocessors run (the wiring,
    /// always one, left out).
    fn components(&self) -> [usize; 13] {
        let Self { regions, fields, arena_link, keccak, hash_link, intmul, exec_links, adjacent, perm, companions, aligned, wiring: _, channels, twists } = self;
        [
            regions.num_regions(),
            fields.len(),
            usize::from(arena_link.is_some()),
            usize::from(keccak.is_some()),
            usize::from(hash_link.is_some()),
            usize::from(intmul.is_some()),
            exec_links.len(),
            usize::from(adjacent.is_some()),
            usize::from(perm.is_some()),
            companions.len(),
            usize::from(aligned.is_some()),
            channels.len(),
            twists.len(),
        ]
    }

    /// The proof carries exactly the coprocessors `expected` that the program and the trace shape
    /// name, in the order of [`Self::components`]: every transparent verifier asks this before it
    /// pairs coprocessors with proofs, since a pairing passes over a coprocessor without one.
    fn check_components(&self, expected: [usize; 13]) -> Result<(), SemVmError> {
        if self.components() != expected {
            return Err(SemVmError::Rejected {
                coprocessor: "shape".into(),
                reason: "proof component presence mismatch".into(),
            });
        }
        Ok(())
    }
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

impl<E: MulField> SemTransparentInner<E> {
    fn write_to(&self, out: &mut Vec<u8>) {
        write_blob(out, &self.regions.to_bytes());
        out.extend_from_slice(&u32::try_from(self.fields.len()).expect("field proofs fit u32").to_le_bytes());
        for f in &self.fields {
            write_blob(out, &f.to_bytes());
        }
        write_opt_blob(out, self.arena_link.as_ref().map(PointerLinkProof::to_bytes));
        write_opt_blob(out, self.keccak.as_ref().map(SpongeIoProof::to_bytes));
        write_opt_blob(out, self.hash_link.as_ref().map(PointerLinkProof::to_bytes));
        write_opt_blob(out, self.intmul.as_ref().map(IntMulProof::to_bytes));
        out.extend_from_slice(&u32::try_from(self.exec_links.len()).expect("links fit u32").to_le_bytes());
        for l in &self.exec_links {
            write_blob(out, &l.to_bytes());
        }
        write_opt_blob(out, self.adjacent.as_ref().map(AdjacentLinkProof::to_bytes));
        write_opt_blob(out, self.perm.as_ref().map(KeccakInPlaceProof::<E>::to_bytes));
        out.extend_from_slice(&u32::try_from(self.companions.len()).expect("companions fit u32").to_le_bytes());
        for c in &self.companions {
            write_blob(out, &c.to_bytes());
        }
        write_opt_blob(out, self.aligned.as_ref().map(AlignedLinkProof::to_bytes));
        write_blob(out, &self.wiring.to_bytes());
        // Two trailing sections, each absent when empty: the channels, then the Twist runs. With
        // Twist runs and no channel, the channels' count is written as zero.
        if !self.channels.is_empty() || !self.twists.is_empty() {
            out.extend_from_slice(&u32::try_from(self.channels.len()).expect("channel proofs fit u32").to_le_bytes());
            for c in &self.channels {
                write_blob(out, &c.to_bytes());
            }
        }
        if !self.twists.is_empty() {
            out.extend_from_slice(&u32::try_from(self.twists.len()).expect("Twist proofs fit u32").to_le_bytes());
            for c in &self.twists {
                write_blob(out, &c.to_bytes());
            }
        }
    }

    fn read_from<'a>(bytes: &'a [u8]) -> Option<(Self, &'a [u8])> {
        let (rb, mut rest) = read_blob(bytes)?;
        let regions = RaggedSimdWordAndProof::<E>::decode(rb)?;
        let (nb, rem) = rest.split_at_checked(4)?;
        rest = rem;
        let n = u32::from_le_bytes(nb.try_into().ok()?) as usize;
        let mut fields = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let (fb, rem) = read_blob(rest)?;
            rest = rem;
            fields.push(SimdBinExtMulProof::<E>::decode(fb)?);
        }
        let (ab, rem) = read_opt_blob(rest)?;
        rest = rem;
        let arena_link = decode_opt(ab, PointerLinkProof::<E>::decode_shared)?;
        let (kb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let keccak = decode_opt(kb, SpongeIoProof::<E>::decode)?;
        let (hpb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let hash_link = decode_opt(hpb, PointerLinkProof::<E>::decode_shared)?;
        let (mb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let intmul = decode_opt(mb, IntMulProof::<E>::from_bytes)?;
        let count = |rest: &mut &'a [u8]| -> Option<usize> {
            let (nb, rem) = rest.split_at_checked(4)?;
            *rest = rem;
            Some(u32::from_le_bytes(nb.try_into().ok()?) as usize)
        };
        let n = count(&mut rest)?;
        let mut exec_links = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let (b, rem) = read_blob(rest)?;
            rest = rem;
            exec_links.push(PointerLinkProof::<E>::decode_shared(b)?);
        }
        let (ab, rem) = read_opt_blob(rest)?;
        rest = rem;
        let adjacent = decode_opt(ab, AdjacentLinkProof::<E>::decode)?;
        let (pb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let perm = decode_opt(pb, KeccakInPlaceProof::<E>::decode)?;
        let n = count(&mut rest)?;
        let mut companions = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let (b, rem) = read_blob(rest)?;
            rest = rem;
            companions.push(SpongeIoProof::<E>::decode(b)?);
        }
        let (alb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let aligned = decode_opt(alb, AlignedLinkProof::<E>::decode)?;
        let (wb, mut rem) = read_blob(rest)?;
        let wiring = WiringProof::<E>::decode(wb)?;
        let (channels, twists) = if rem.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let n = count(&mut rem)?;
            let mut chs = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                let (cb, next) = read_blob(rem)?;
                rem = next;
                chs.push(ChannelProof::from_bytes(cb)?);
            }
            // A zero count of channels is written only before Twist runs.
            let m = if rem.is_empty() { 0 } else { count(&mut rem)? };
            if m == 0 && (n == 0 || !rem.is_empty()) {
                return None;
            }
            let mut tws = Vec::with_capacity(m.min(64));
            for _ in 0..m {
                let (tb, next) = read_blob(rem)?;
                rem = next;
                tws.push(TwistLaneProof::from_bytes(tb)?);
            }
            (chs, tws)
        };
        Some((
            Self {
                regions,
                fields,
                arena_link,
                keccak,
                hash_link,
                intmul,
                exec_links,
                adjacent,
                perm,
                companions,
                aligned,
                wiring,
                channels,
                twists,
            },
            rem,
        ))
    }
}

#[cfg(any(test, feature = "deterministic-testing"))]
thread_local! {
    #[doc(hidden)]
    pub static PLAIN_LAYOUTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Transparent `BinPcs` (`SPO1` [`SlabOpening`]) proof of a [`SemVmProgram`] execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmBinPcsProof<E: ChallengeField = BinExt> {
    pub trace_shape: SemTraceShape,
    pub opening: SlabOpening<E>,
    pub inner: SemTransparentInner<E>,
}

impl<E: MulField> SemVmBinPcsProof<E> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&SEM_BINPCS_PROOF_MAGIC);
        write_blob(&mut out, &self.trace_shape.to_bytes());
        write_blob(&mut out, &self.opening.to_bytes());
        self.inner.write_to(&mut out);
        out
    }

    /// The inverse of [`Self::to_bytes`] over `E`; [`SemVmBinPcsProof::from_bytes`] is its form at
    /// `GF(2^320)`.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(SEM_BINPCS_PROOF_MAGIC.as_slice())?;
        let (sb, rest) = read_blob(rest)?;
        let (trace_shape, s_rem) = SemTraceShape::read_from(sb, true)?;
        if !s_rem.is_empty() {
            return None;
        }
        let (ob, rest) = read_blob(rest)?;
        let opening = SlabOpening::<E>::decode(ob)?;
        let (inner, rem) = SemTransparentInner::<E>::read_from(rest)?;
        if !rem.is_empty() {
            return None;
        }
        Some(Self { trace_shape, opening, inner })
    }
}

impl SemVmBinPcsProof {
    /// [`SemVmBinPcsProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// Compressed `Ring71` [`SlabOuterLabProof`] proof of a [`SemVmProgram`] execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemVmOuterLabProof {
    pub trace_shape: SemTraceShape,
    pub opening: SlabOuterLabProof,
    pub inner: SemTransparentInner,
}

impl SemVmOuterLabProof {
    pub fn to_bytes(&self, params: &SlabOuterLabParams) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&SEM_OUTERLAB_PROOF_MAGIC);
        write_blob(&mut out, &self.trace_shape.to_bytes());
        write_blob(&mut out, &self.opening.to_bytes(params));
        self.inner.write_to(&mut out);
        out
    }

    pub fn from_bytes(program: &SemVmProgram, policy: &SemOuterLabPolicy, bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(SEM_OUTERLAB_PROOF_MAGIC.as_slice())?;
        let (sb, rest) = read_blob(rest)?;
        let (trace_shape, s_rem) = SemTraceShape::read_from(sb, true)?;
        if !s_rem.is_empty() {
            return None;
        }
        let params = program.outerlab_params(&trace_shape, policy).ok()?;
        let (ob, rest) = read_blob(rest)?;
        let opening = SlabOuterLabProof::from_bytes(&params, ob)?;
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
    pub opening: ZkSlabOpening,
    /// The entry's rows (region 0), every active region's rows and, with hashes, the sponge's
    /// rows (one lane per instance) in one batch ([`RaggedSimdWordAndCo`], run hiding).
    pub regions: HiddenProof<RaggedSimdWordAndProof>,
    /// The field rows of each active region with a field system, in region order ([`SimdBinExtMulCo`], run hiding).
    pub fields: Vec<HiddenProof<SimdBinExtMulProof>>,
    /// Optional 64×64 -> 128-bit integer multiplications ([`IntMulCo`], run hiding).
    pub intmul: Option<HiddenProof<IntMulProof>>,
    /// The arena lookups of every arena port ([`PointerLinkCo`], run hiding).
    pub arena_link: Option<HiddenProof<PointerLinkProof>>,
    /// The sponge lookups of every hash port ([`PointerLinkCo`], run hiding).
    pub hash_link: Option<HiddenProof<PointerLinkProof>>,
    /// The call/return lookups of every call port, one link per record width in order of width
    /// ([`PointerLinkCo`], run hiding); none in a book without lookup calls.
    pub exec_links: Vec<HiddenProof<PointerLinkProof>>,
    /// Static links (adjacent calls, static reads, public-table reads) ([`AdjacentLinkCo`], run hiding).
    pub adjacent: Option<HiddenProof<AdjacentLinkProof>>,
    /// In-place Keccak-p permutations ([`KeccakInPlaceCo`], run hiding).
    pub perm: Option<HiddenProof<KeccakInPlaceProof>>,
    /// Aligned companion links ([`AlignedLinkCo`], run hiding).
    pub aligned: Option<HiddenProof<AlignedLinkProof>>,
    /// Statement & bridge wiring ([`Wiring`], run hiding).
    pub wiring: HiddenProof<WiringProof>,
    /// Optional zero-column linear capability multiset channels ([`ChannelCo`], run hiding).
    pub channels: Vec<HiddenProof<ChannelProof>>,
    /// The Twist ports of the active regions, in order of region then port id ([`TwistLaneCo`],
    /// run hiding).
    pub twists: Vec<HiddenProof<TwistLaneProof>>,
}

impl SemVmZkProof {
    /// Exact canonical wire length, including shape, counts, flags and alignment.
    /// This serializes the proof. When transmitting, use the encoded buffer's
    /// length directly so the PCS opening is only encoded once.
    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }

    /// Sum of component payloads for profiling. Excludes outer framing.
    pub fn payload_len(&self) -> usize {
        self.opening.byte_len() + self.body_payload_len()
    }

    fn body_payload_len(&self) -> usize {
        self.regions.inner().byte_len()
            + self.regions.added_bytes()
            + self.fields.iter().map(|f| f.inner().byte_len() + f.added_bytes()).sum::<usize>()
            + self.intmul.as_ref().map_or(0, |m| m.inner().byte_len() + m.added_bytes())
            + self.arena_link.as_ref().map_or(0, |l| l.inner().byte_len() + l.added_bytes())
            + self.hash_link.as_ref().map_or(0, |l| l.inner().byte_len() + l.added_bytes())
            + self.exec_links.iter().map(|l| l.inner().byte_len() + l.added_bytes()).sum::<usize>()
            + self.adjacent.as_ref().map_or(0, |a| a.inner().byte_len() + a.added_bytes())
            + self.perm.as_ref().map_or(0, |p| p.inner().byte_len() + p.added_bytes())
            + self.aligned.as_ref().map_or(0, |a| a.inner().byte_len() + a.added_bytes())
            + self.wiring.inner().byte_len()
            + self.wiring.added_bytes()
            + self.channels.iter().map(|c| c.inner().byte_len() + c.added_bytes()).sum::<usize>()
            + self.twists.iter().map(|c| c.inner().byte_len() + c.added_bytes()).sum::<usize>()
    }

    /// Encode this hiding [`SemVmZkProof`] onto [`dsig_binfield::wire::Writer`] words.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.encode_with_sizes(|_, _| {})
    }

    /// Report exact section lengths including flags, counts and alignment.
    pub fn encode_with_sizes(&self, mut record: impl FnMut(&'static str, usize)) -> Vec<u8> {
        let write_aligned = |w: &mut dsig_binfield::wire::Writer, b: &[u8]| {
            w.count(b.len());
            w.part(b);
            let pad = (8 - (b.len() % 8)) % 8;
            if pad > 0 {
                w.part(&[0u8; 8][..pad]);
            }
        };
        // Opening::byte_len itself serializes the PCS. Size from the actual bytes.
        let ob = self.opening.to_bytes();
        let mut w = dsig_binfield::wire::Writer::with_capacity(ob.len() + self.body_payload_len() + 256);
        let mut offset = 0;
        let mut end = |name, pos| {
            record(name, pos - offset);
            offset = pos;
        };
        w.tag(&SEM_ZK_PROOF_MAGIC);
        w.flag(u8::from(self.trace_shape.tiles.is_some()));
        let sb = self.trace_shape.to_bytes();
        write_aligned(&mut w, &sb);
        end("header_shape", w.len());
        write_aligned(&mut w, &ob);
        end("opening", w.len());
        self.regions.write_with(&mut w, &self.regions.inner().to_bytes());
        end("regions", w.len());
        w.count(self.fields.len());
        for f in &self.fields {
            f.write_with(&mut w, &f.inner().to_bytes());
        }
        end("fields", w.len());
        match &self.intmul {
            None => w.flag(0),
            Some(m) => {
                w.flag(1);
                m.write_with(&mut w, &m.inner().to_bytes());
            }
        }
        end("intmul", w.len());
        match &self.arena_link {
            None => w.flag(0),
            Some(l) => {
                w.flag(1);
                l.write_with(&mut w, &l.inner().to_bytes());
            }
        }
        end("arena_link", w.len());
        match &self.hash_link {
            None => w.flag(0),
            Some(l) => {
                w.flag(1);
                l.write_with(&mut w, &l.inner().to_bytes());
            }
        }
        end("hash_link", w.len());
        w.count(self.exec_links.len());
        for l in &self.exec_links {
            l.write_with(&mut w, &l.inner().to_bytes());
        }
        end("exec_links", w.len());
        match &self.adjacent {
            None => w.flag(0),
            Some(a) => {
                w.flag(1);
                a.write_with(&mut w, &a.inner().to_bytes());
            }
        }
        end("adjacent", w.len());
        match &self.perm {
            None => w.flag(0),
            Some(p) => {
                w.flag(1);
                p.write_with(&mut w, &p.inner().to_bytes());
            }
        }
        end("perm", w.len());
        match &self.aligned {
            None => w.flag(0),
            Some(a) => {
                w.flag(1);
                a.write_with(&mut w, &a.inner().to_bytes());
            }
        }
        end("aligned", w.len());
        self.wiring.write_with(&mut w, &self.wiring.inner().to_bytes());
        end("wiring", w.len());
        // Two trailing sections, each absent when empty: the channels, then the Twist runs. With
        // Twist runs and no channel, the channels' count is written as zero.
        if !self.channels.is_empty() || !self.twists.is_empty() {
            w.count(self.channels.len());
            for c in &self.channels {
                c.write_with(&mut w, &c.inner().to_bytes());
            }
        }
        end("channels", w.len());
        if !self.twists.is_empty() {
            w.count(self.twists.len());
            for c in &self.twists {
                c.write_with(&mut w, &c.inner().to_bytes());
            }
        }
        end("twists", w.len());
        w.finish()
    }

    /// Decode a hiding [`SemVmZkProof`] encoded by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        fn take_aligned<'a>(r: &mut dsig_binfield::wire::Reader<'a>) -> Option<&'a [u8]> {
            let len = r.count_within(usize::MAX, 1)?;
            let b = r.part(len)?;
            let pad = (8 - (len % 8)) % 8;
            if pad > 0 && r.part(pad)?.iter().any(|&x| x != 0) {
                return None;
            }
            Some(b)
        }
        let mut r = dsig_binfield::wire::Reader::new(bytes);
        r.tag(&SEM_ZK_PROOF_MAGIC)?;
        let tiled = match r.flag()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let sb = take_aligned(&mut r)?;
        let (trace_shape, s_rem) = SemTraceShape::read_from(sb, tiled)?;
        if !s_rem.is_empty() {
            return None;
        }
        let ob = take_aligned(&mut r)?;
        let opening = ZkSlabOpening::from_bytes(ob)?;
        let regions = HiddenProof::read_with(&mut r, RaggedSimdWordAndProof::from_bytes)?;
        let n_fields = r.count_within(64, 1)?;
        let mut fields = Vec::with_capacity(n_fields);
        for _ in 0..n_fields {
            fields.push(HiddenProof::read_with(&mut r, SimdBinExtMulProof::from_bytes)?);
        }
        let intmul = match r.flag()? {
            0 => None,
            1 => Some(HiddenProof::read_with(&mut r, IntMulProof::from_bytes)?),
            _ => return None,
        };
        let arena_link = match r.flag()? {
            0 => None,
            1 => Some(HiddenProof::read_with(&mut r, PointerLinkProof::from_bytes_shared)?),
            _ => return None,
        };
        let hash_link = match r.flag()? {
            0 => None,
            1 => Some(HiddenProof::read_with(&mut r, PointerLinkProof::from_bytes_shared)?),
            _ => return None,
        };
        let n_exec = r.count_within(64, 1)?;
        let mut exec_links = Vec::with_capacity(n_exec);
        for _ in 0..n_exec {
            exec_links.push(HiddenProof::read_with(&mut r, PointerLinkProof::from_bytes_shared)?);
        }
        let adjacent = match r.flag()? {
            0 => None,
            1 => Some(HiddenProof::read_with(&mut r, AdjacentLinkProof::from_bytes)?),
            _ => return None,
        };
        let perm = match r.flag()? {
            0 => None,
            1 => Some(HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes)?),
            _ => return None,
        };
        let aligned = match r.flag()? {
            0 => None,
            1 => Some(HiddenProof::read_with(&mut r, AlignedLinkProof::from_bytes)?),
            _ => return None,
        };
        let wiring = HiddenProof::read_with(&mut r, WiringProof::from_bytes)?;
        let (channels, twists) = if r.remaining() == 0 {
            (Vec::new(), Vec::new())
        } else {
            let n_ch = r.count_within(64, 1)?;
            let mut chs = Vec::with_capacity(n_ch);
            for _ in 0..n_ch {
                chs.push(HiddenProof::read_with(&mut r, ChannelProof::from_bytes)?);
            }
            // A zero count of channels is written only before Twist runs.
            let n_tw = if r.remaining() == 0 { 0 } else { r.count_within(64, 1)? };
            if n_tw == 0 && (n_ch == 0 || r.remaining() != 0) {
                return None;
            }
            let mut tws = Vec::with_capacity(n_tw);
            for _ in 0..n_tw {
                tws.push(HiddenProof::read_with(&mut r, TwistLaneProof::from_bytes)?);
            }
            (chs, tws)
        };
        r.finish()?;
        Some(Self {
            trace_shape,
            opening,
            regions,
            fields,
            intmul,
            arena_link,
            hash_link,
            exec_links,
            adjacent,
            perm,
            aligned,
            wiring,
            channels,
            twists,
        })
    }
}

/// Domain bytes absorbed into the parent transcript ahead of each accepted recursive step.
const RECURSIVE_OPENING_STEP_DOMAIN: &[u8] = b"sem-vm/recursive-opening-step/v1";

/// Inputs of [`SemVmProgram::verify_recursive_opening_step`]: the child's statement and
/// transparent `BinPcs` proof under the child receiver's policy (the proof's one opening is
/// handed to the vp book at an aligned in-proof duplex state), and the vp book with its
/// statement, its receiver's policy and its proof of execution.
pub struct RecursiveOpeningStep<'a, P: SemVerifyPolicy> {
    pub child_stmt: &'a SemVmStatement,
    pub child_policy: SemBinPcsPolicy,
    pub child_proof: &'a SemVmBinPcsProof,
    pub vp_book: &'a SemVmProgram,
    pub vp_stmt: &'a SemVmStatement,
    pub vp_policy: P,
    pub vp_proof: &'a P::Proof,
}

impl<P: SemVerifyPolicy> Clone for RecursiveOpeningStep<'_, P> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<P: SemVerifyPolicy> Copy for RecursiveOpeningStep<'_, P> {}

/// TurboSHAKE256 domain separator for `SemVmQueryPhase.paramsDigest` (`0x2D`).
pub const DOMAIN_BINPCS_PARAMS: u8 = 0x2D;

/// Deterministic 32-byte (`4`-word) `BinPcsParams` digest (`SemVmQueryPhase.paramsDigest`),
/// computed as `TurboSHAKE256(LE(params.descriptor_words()), 0x2D, 32)`.
pub fn binpcs_params_digest(params: &BinPcsParams) -> [u64; 4] {
    let bytes: Vec<u8> = params
        .descriptor_words()
        .into_iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    let mut out = [0u8; 32];
    dsig_field::keccak::turboshake256(&bytes, DOMAIN_BINPCS_PARAMS, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

/// `SemVmQueryPhase.stmtDigest` for an in-proof (`.bound`) opening: TurboSHAKE256 (domain
/// [`dsig_field::keccak::DOMAIN_SEM_STATEMENT`], 32 bytes) of the 32-byte [`binpcs_params_digest`],
/// the aligned 25-word starting duplex state, the commitment root's `params.digest_width()` bytes
/// (`8 dw`, no padding), and each claim's `(z, v)` bytes, as four little-endian words. The vp
/// book computes this in-circuit from its compile-time `paramsDigestWords` and settles it as
/// `settled_root`.
pub fn binpcs_opening_stmt_digest(
    params: &BinPcsParams,
    state: &DuplexState,
    root: &BinDigest,
    claims: &[(Vec<BinExt>, BinExt)],
) -> [u64; 4] {
    let mut m: Vec<u8> = binpcs_params_digest(params)
        .into_iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    m.extend(state.iter().flat_map(|w| w.to_le_bytes()));
    m.extend_from_slice(&root[..params.digest_width().bytes()]);
    for (z, v) in claims {
        for e in z {
            m.extend_from_slice(&e.to_bytes());
        }
        m.extend_from_slice(&v.to_bytes());
    }
    let mut out = [0u8; 32];
    dsig_field::keccak::turboshake256(&m, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

#[cfg(test)]
#[path = "sem_vm_transcript_tests.rs"]
mod transcript_tests;

#[path = "sem_vm_pcs_advice.rs"]
pub(crate) mod pcs_advice;


/// The seed a hiding proof's masks, pads and blinds are drawn from: 32 fresh bytes of the
/// operating system's generator mixed with `caller_entropy`. It fails where the operating system
/// gives no entropy; there is no fallback.
///
/// A freestanding `wasm32` module has no operating system to ask, so there the host is the
/// entropy source and `caller_entropy` must be 32 fresh random bytes for every proof.
fn fresh_zk_seed(caller_entropy: [u8; 32]) -> Result<[u8; 32], SemVmError> {
    crate::fresh_zk_seed(b"panzk-zkvm/sem_vm/prove_zk/fresh-seed/v1", caller_entropy)
        .map_err(|e| SemVmError::Prove(format!("operating-system entropy unavailable: {e}")))
}

#[cfg(test)]
#[path = "sem_vm_virtual_calls.rs"]
mod virtual_calls;

#[cfg(test)]
#[path = "sem_vm_twist_tests.rs"]
mod twist_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn butterfly_rows_decode_only_their_terms() {
        let program = SemVmProgram::embedded_fc_butterfly_rows().unwrap();
        let mut rows = 0;
        for region in program.regions() {
            let Some(fb) = &region.field else { continue };
            let words: Vec<_> = (0..fb.slot_base + fb.block_words()).map(|i| i as u64 + 1).collect();
            let blk = &words[fb.slot_base..];
            let slots: Vec<BinExt> = (0..fb.system.num_slots()).map(|s| BinExtSystem::read_slot(blk, s)).collect();
            for row in 0..fb.system.num_rows() {
                let reads = std::cell::Cell::new(0usize);
                let sparse = fb.system.eval_row_with(row, |s| {
                    reads.set(reads.get() + 1);
                    BinExtSystem::read_slot::<BinExt>(blk, s)
                });
                let dense = fb.system.eval_row_slots(row, &slots);
                assert_eq!(sparse, dense);
                assert_eq!(reads.get(), (0..3).map(|i| fb.system.row_terms(row, i).len()).sum::<usize>());
                let [a, b, c] = dense;
                assert_eq!(region.field_value(row, &words).unwrap(), ((a * b) ^ c).0.map(|l| l.0));
                rows += 1;
            }
        }
        assert!(rows > 0);
    }

    /// The cuts of a live range: each commits more than the one before in fewer blocks, a cut
    /// that commits no more than a finer one replaces it, and none passes the range's bound.
    #[test]
    fn a_range_is_cut_at_fewer_blocks_for_more_entries() {
        assert_eq!(cut_ladder(8, 190, 256, false), [190, 192, 256]);
        assert_eq!(cut_ladder(8, 137, 144, false), [137, 144]);
        assert_eq!(cut_ladder(10, 992, 1024, true), [992, 1024]);
        // 31 lanes and the padding lane are the 32 that the whole axis commits in one block.
        assert_eq!(cut_ladder(5, 31, 32, true), [32]);
        // 2304 is as many blocks as 2176 and more lanes: not a cut.
        assert_eq!(cut_ladder(12, 2156, 4096, true), [2156, 2160, 2176, 4096]);
        assert_eq!(cut_ladder(4, 16, 16, false), [16]);
        for (vars, n, limit, repeat) in [(8, 190, 256, false), (12, 2156, 4096, true), (14, 13716, 16384, true), (7, 83, 96, false)] {
            let ladder = cut_ladder(vars, n, limit, repeat);
            assert_eq!(cut_cost(vars, ladder[0], repeat).0, cut_cost(vars, n, repeat).0);
            assert!(ladder.iter().all(|&e| (n..=limit).contains(&e)));
            for w in ladder.windows(2) {
                let ((e0, b0), (e1, b1)) = (cut_cost(vars, w[0], repeat), cut_cost(vars, w[1], repeat));
                assert!(e0 < e1 && b0 > b1, "{w:?}");
            }
        }
    }

    /// Two ranges that do not both fit their coarsest cuts: the one whose finer cut frees the
    /// most for each piece it adds is cut finer, and the other stays coarse.
    #[test]
    fn a_table_without_room_cuts_finer_where_that_frees_most() {
        let cuts = PlainCuts {
            specs: vec![("a".into(), vec![vec![PlainAxis::Zero { vars: 7, range: 0 }]]), ("b".into(), vec![vec![PlainAxis::Zero { vars: 7, range: 1 }]])],
            ladders: vec![cut_ladder(7, 96, 128, false), cut_ladder(7, 31, 128, false)],
        };
        assert_eq!(cuts.ladders, [vec![96, 128], vec![31, 32]]);
        // 127 words fit `2^13` bits and 160 do not: 96 words in two blocks free 32 for one more
        // piece, 31 in five would free one for four.
        let levels = cuts.settle();
        assert_eq!(levels, [0, 1]);
        let (exact, layout) = (cuts.layout(&[0, 0]).unwrap(), cuts.layout(&levels).unwrap());
        assert_eq!((exact.committed_vars(), exact.pieces(), exact.committed_data_bits()), (13, 7, 64 * 127));
        assert_eq!((layout.committed_vars(), layout.pieces(), layout.committed_data_bits()), (13, 3, 64 * 128));
        assert_eq!((layout.axes(SegId(0)), layout.axes(SegId(1))), (&[Axis::zero(7, 96)][..], &[Axis::zero(7, 32)][..]));
        assert!(cuts.layout(&[1, 1]).unwrap().committed_vars() > 13);
    }

    /// A plain table whose counts are cut coarsely is the table of the exact counts in size, in
    /// its logical positions and in what an honest run commits, in no more pieces, and a table
    /// with room is cut in fewer.
    #[test]
    fn a_plain_table_is_cut_in_fewer_pieces_and_no_larger() {
        let skewed = SemVmProgram::embedded_skewed_multi_region().unwrap();
        let branch = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let runs = [
            (&skewed, skewed.execute(0, 0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 500, [0x1010, 0x2020, 0x3030, 0x4040], vec![]).unwrap()),
            (&branch, branch.execute(0, 101, 6, 50, [1, 2, 3, 4], vec![]).unwrap()),
        ];
        let mut fewer = 0;
        for (prog, exec) in &runs {
            let shape = prog.compute_shape(exec, false, false);
            let cuts = prog.plain_cuts(&shape).unwrap();
            let exact = cuts.layout(&vec![0; cuts.ladders.len()]).unwrap();
            let layout = prog.build_plain_layout(&shape).unwrap();
            assert_eq!((layout.committed_vars(), layout.bit_vars()), (exact.committed_vars(), exact.bit_vars()));
            assert_eq!(layout.segments(), exact.segments());
            assert!(layout.pieces() <= exact.pieces() && layout.committed_data_bits() >= exact.committed_data_bits());
            assert!(layout.committed_data_bits() <= 1 << layout.committed_vars());
            fewer += usize::from(layout.pieces() < exact.pieces());
            // Every cut holds its count.
            for (k, lv) in shape.region_lane_vars.iter().enumerate() {
                let Some(seg) = lv.and_then(|_| layout.id(&format!("r{k}"))) else { continue };
                let lanes = layout.parts(seg)[0].last().unwrap();
                assert!(lanes.vars == 0 || exec.activation_counts[k] <= lanes.live, "region {k}");
            }
            // The run's table is committed under the cuts as under the exact counts.
            let table = prog.assemble_plain_table(exec, false).unwrap();
            assert_eq!(table.layout, layout);
        }
        assert!(fewer > 0, "one of the tables has room for a coarser cut");
    }

    #[test]
    fn deferred_opening_encoding_matches_eager_and_discharges_claims() {
        use dsig_slab::carried_public::CarriedMatrixAccumulator;

        let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let exec = program.execute(0, 101, 6, 50, [1, 2, 3, 4], vec![]).unwrap();
        let stmt = &exec.statement;
        let target = BinTarget::Everyday80;
        assert_eq!(stmt.outcome, SemOutcome::Ok);
        for encoding in [OpeningEncoding::Merged, OpeningEncoding::CanopyPaths] {
            let proof = program.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), [29; 32])).unwrap();
            program.verify(stmt, &proof, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding)).unwrap();
            let (params, claims, state) = program.binpcs_opening_input(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof).unwrap();
            let expected = binpcs_opening_stmt_digest(&params, &state, &proof.opening.commitment.root, &claims);
            let (advice, _) = program.collect_binpcs_deferred_advice(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof).unwrap();
            if encoding == OpeningEncoding::Merged {
                assert_eq!(program.collect_binpcs_deferred_advice(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain), &proof).unwrap().0, advice);
            } else {
                assert!(program.collect_binpcs_deferred_advice(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain), &proof).is_err());
            }
            for opening_now in [false, true] {
                let mut acc = CarriedMatrixAccumulator::new();
                let (digest, oracles) = program.verify_binpcs_deferred(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof, &advice, opening_now, &mut acc).unwrap();
                assert_eq!(digest, expected);
                assert!(!acc.is_empty());
                let mut pending = acc.into_grouped_by_matrix();
                for oracle in oracles {
                    if !pending.claims_for(&oracle.matrix_id()).is_empty() {
                        pending.decide(&*oracle).unwrap();
                    }
                }
                assert!(pending.is_empty());
            }
        }
    }

    /// The call effects of a region, in program order.
    fn subcalls(r: &SemRegion) -> Vec<SubcallPort> {
        r.effects.iter().filter_map(|e| if let SemEffect::Call(p) = e { Some(p.clone()) } else { None }).collect()
    }

    #[test]
    fn execution_prefixes_preserve_observables() {
        for prog in [crate::zolean::zklean_semvm_program(), crate::zolean::zkhol_semvm_program()] {
            let mut kept = 0;
            let mut total = 0;
            for r in prog.regions() {
                let mut full = vec![0; r.system.word_count];
                let mut live = full.clone();
                for (j, &word) in r.jit_inputs.iter().enumerate() {
                    full[word] = (j as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15);
                    live[word] = full[word];
                }
                for (stage, &end) in r.execution_ends.iter().enumerate() {
                    r.jit.eval_stage(stage, &mut full);
                    r.jit.eval_prefix(stage, end, &mut live);
                    if let Some(e) = r.effects.get(stage) {
                        for w in e.inputs() {
                            assert_eq!(live[w], full[w], "{} stage {stage} word {w}", r.name);
                        }
                    }
                }
                for &w in &r.record {
                    assert_eq!(live[w], full[w], "{} record word {w}", r.name);
                }
                assert!(r.system.eval_check(&r.jit.eval_1_vec(&r.pad_jit_inputs)));
                kept += r.jit.prefix_step_count(&r.execution_ends);
                total += r.jit.num_steps();
            }
            eprintln!("{}: {kept}/{total} scalar steps across regions", prog.name);
            assert!(kept <= total);
        }
    }

    #[test]
    fn fixed_point_exec_routing_matches_dense_scan() {
        let prog = crate::fixed_point_recursion::fixed_point_semvm_verifier_program().unwrap();
        let widths = prog.exec_widths();
        assert!(widths.len() > 1);
        for period in [1, 2, 3, usize::MAX] {
            let lanes: Vec<_> = (0..prog.regions.len()).map(|k| ((k + 1) % period == 0).then_some(0)).collect();
            let active = prog.active_record_widths(&lanes);
            let absent: Vec<_> = widths.iter().copied().filter(|&w| prog.exec_parts(&lanes, w).is_empty()).collect();
            for r in &prog.regions {
                let actual = SemVmProgram::empty_target_ports(r, &active);
                let expected: Vec<_> = absent.iter().flat_map(|&w| r.exec_ports.iter().filter(move |p| p.val_words.len() == w)).collect();
                let ports: Vec<_> = actual.values().flatten().collect();
                assert_eq!(ports.len(), expected.len());
                for (a, b) in ports.into_iter().zip(expected) {
                    assert_eq!(a.val_words, b.val_words);
                }
            }
        }
    }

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
            let kz = keccak_zk_system(kind);
            let (used, stride_vars) = keccak_zk_instance(kind);
            let mut wit = vec![u64::MAX; msgs.len() << stride_vars];
            fill_keccak_zk_witness(kind, &mut wit, msgs.iter().copied());
            for slot in wit.chunks_exact(1 << stride_vars) {
                assert!(slot[used..].iter().all(|&w| w == 0));
            }
            for i in 0..msgs.len() {
                assert!(kz.eval_check(&wit[i << stride_vars..(i << stride_vars) + kz.word_count]), "{kind:?}: instance {i} satisfies every row");
            }
            let (in_words, out_words) = keccak_zk_record_words(kind);

            let co = dsig_slab::keccak::KeccakSponge1BlockCo::new(kind.variant(), SegId(0), 4, 64, kind.domain_byte()).unwrap();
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
    /// rows and only the link can notice. A forged or swapped return, or a dropped activation, is
    /// rejected; a phantom activation (a valid lane no caller reads) is accepted
    /// (`notes/pointer-link.md`, section 5).
    #[test]
    fn exec_link_rejects_forged_swapped_and_dropped_calls() {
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
            let proof = prog.prove(SemProveInput::PlainTable { statement: &e.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [3; 32])).map_err(|x| format!("{x:?}"))?;
            prog.verify(&e.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).map_err(|x| format!("{x:?}"))
        };
        // The exec links alone on the assembled table (the same table `run` proves).
        let link_only = |e: &SemExecution| -> Result<(), String> {
            let tbl = prog.assemble_plain_table(e, false).map_err(|x| format!("{x:?}"))?;
            let entry = prog.entry_system(false);
            let cos = prog.exec_links(&tbl.layout, &entry, &tbl.shape).map_err(|x| format!("{x:?}"))?;
            assert!(!cos.is_empty());
            let mut t = BinTranscript::new(b"exec-link-only");
            let mut sp = dsig_slab::SlabProver::commit(tbl.layout.clone(), tbl.words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
            let proofs: Vec<_> = cos.iter().map(|co| sp.run(co, &mut XofRng::from_seed([4; 32]), &mut t).unwrap()).collect();
            let opening = sp.open(&mut t).unwrap();
            let mut t = BinTranscript::new(b"exec-link-only");
            let mut sv = dsig_slab::SlabVerifier::new(tbl.layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
            for (co, proof) in cos.iter().zip(&proofs) {
                sv.run(co, proof, &mut t).map_err(|x| format!("{x:?}"))?;
            }
            sv.finish(&opening, &mut t).map_err(|x| format!("{x:?}"))
        };
        // Every lane of the lie still satisfies its region; only the link is left to refuse it.
        let lanes_hold = |e: &SemExecution| {
            for (k, r) in prog.regions.iter().enumerate() {
                for l in &e.region_lane_inputs[k] {
                    assert!(r.system.eval_check(&r.jit.eval_1_vec(l)), "region {k}: a lie that breaks a lane's own rows");
                }
            }
        };
        let rejected = |e: &SemExecution| {
            lanes_hold(e);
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
                for (c, sc) in subcalls(r).iter().enumerate() {
                    if lane_words(k, lane)[sc.en_word] == u64::MAX {
                        calls.push((k, lane, c));
                    }
                }
            }
        }
        assert!(!calls.is_empty());

        // A forged return: the caller lane takes another `ret0` from its subcall.
        let (k, lane, c) = calls[0];
        let mut lie = exec.clone();
        lie.region_lane_inputs[k][lane][input_of(k, subcalls(&prog.regions[k])[c].ret0_word)] ^= 1 << 5;
        rejected(&lie);

        // A swapped return: a lane with two enabled calls of different results exchanges them.
        let (k, lane, c0, c1) = calls
            .iter()
            .find_map(|&(k, lane, c0)| {
                calls.iter().find(|&&(k2, l2, c1)| {
                    let r = &prog.regions[k];
                    let w = lane_words(k, lane);
                    k2 == k && l2 == lane && c1 > c0 && w[subcalls(r)[c0].ret0_word] != w[subcalls(r)[c1].ret0_word]
                })
                .map(|&(_, _, c1)| (k, lane, c0, c1))
            })
            .expect("a lane with two calls of different results");
        // (Only the values: swapping `fuel_out` too would break the caller's own fuel rows.)
        let mut lie = exec.clone();
        let r = &prog.regions[k];
        lie.region_lane_inputs[k][lane].swap(input_of(k, subcalls(r)[c0].ret0_word), input_of(k, subcalls(r)[c1].ret0_word));
        rejected(&lie);

        // A dropped activation: a called lane run again disabled (`en = 0`, so its own effects take
        // their disabled values and it holds its rows), with the record its caller reads otherwise
        // unchanged.
        let (k, lane, c) = calls[0];
        let sc = subcalls(&prog.regions[k])[c].clone();
        let call = lane_words(k, lane);
        let callee = call[sc.callee_word] as usize;
        let cr = &prog.regions[callee];
        let callee_lane = (0..exec.activation_counts[callee])
            .find(|&l| {
                let w = lane_words(callee, l);
                [w[cr.arg0_word], w[cr.arg1_word], w[cr.fuel_in_word]] == [call[sc.arg0_word], call[sc.arg1_word], call[sc.fuel_in_word]]
            })
            .unwrap();
        let cw = lane_words(callee, callee_lane);
        let mut lie = exec.clone();
        lie.region_lane_inputs[callee][callee_lane] =
            cr.disabled_lane_inputs(cw[cr.arg0_word], cw[cr.arg1_word], cw[cr.fuel_in_word]).unwrap();
        rejected(&lie);

        // A phantom activation in a padding lane: a second copy of a valid lane, which no caller
        // needs (its callers' pointers read the first). Accepted.
        let (pk, n) = exec
            .activation_counts
            .iter()
            .enumerate()
            .find(|&(_, &n)| n > 0 && !n.is_power_of_two())
            .map(|(k, &n)| (k, n))
            .expect("a region with a padding lane");
        let mut phantom = exec.clone();
        let extra = exec.region_lane_inputs[pk][n - 1].clone();
        phantom.region_lane_inputs[pk].push(extra);
        run(&phantom).unwrap();
        link_only(&phantom).unwrap();
    }

    /// A pair-record arena port whose cell is outside the arena is refused by the arena link. The
    /// circuit has no range row on a pointer: the link's index column is the cell number, so an
    /// address with a bit past the arena's entry variables matches no entry. The lie is the
    /// aliasing a shifted word address allowed: the root lane reads cell `root | 2^63`, every lane
    /// and the entry agree with it, and the values read are the honest root cell's.
    #[test]
    fn arena_link_refuses_a_cell_outside_the_arena() {
        let prog = SemVmProgram::embedded_recursive_tree().unwrap();
        let mut arena = Vec::new();
        arena.extend([0, 7]);
        let root = (arena.len() / 2) as u64;
        arena.extend([0, 5]);
        let exec = prog.execute(0, root, 0, 1 << 20, [1, 2, 3, 4], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        let honest = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [9; 32])).unwrap();
        prog.verify(&exec.statement, &honest, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();

        // The root activation is lane 0 of region 0 (its chain is laid out first).
        let r0 = &prog.regions[0];
        let root_lane = 0;
        let arg0_input = r0.jit_inputs.iter().position(|&w| w == r0.arg0_word).unwrap();
        let far = root | (1 << 63);
        let mut lie = exec.clone();
        lie.region_lane_inputs[0][root_lane][arg0_input] = far;
        lie.statement.arg0 = far;
        let lane = r0.jit.eval_1_vec(&lie.region_lane_inputs[0][root_lane]);
        assert!(r0.system.eval_check(&lane), "the root lane still holds its rows");
        let port = &r0.arena_ports[0];
        assert_eq!((lane[port.en_word], lane[port.addr_word.unwrap()]), (u64::MAX, far));

        let tbl = prog.assemble_plain_table(&lie, false).unwrap();
        let forged = prog.prove(SemProveInput::PlainTable { statement: &lie.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [9; 32])).unwrap();
        let err = format!("{:?}", prog.verify(&lie.statement, &forged, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap_err());
        assert!(err.contains("arena_link"), "{err}");
    }

    /// A hiding-mode call may only read a lane its region's circuit constrains
    /// (Lean `PanZk.Zkvm.ExecLookup.tooth_unconstrained_lane_forges`). A region's hiding segment
    /// is exactly its `2^lv` constrained lanes, so the words nearest to it that nothing constrains
    /// are the table's padding past the last segment. The forger writes a lane-shaped record
    /// with a return value of its choice there, has the root lane take that value from its call,
    /// and claims the statement that follows. Every region circuit holds; only the call link's
    /// target decides. It must not reach past the constrained lanes.
    #[test]
    fn a_hiding_call_cannot_read_an_unconstrained_lane() {
        let prog = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let exec = prog.execute(0, 100, 1, 50, [1, 2, 3, 4], vec![]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.activation_counts, vec![1, 1, 0, 2]);
        let profile = BinZkProfile::Everyday80;
        let honest = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [5; 32])).unwrap();
        prog.verify(&exec.statement, &honest, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        // The root lane (`dispatch`, region 0) and its call into `branch_even` (region 1): one
        // activation, so the callee's segment is that one lane and holds no other word.
        let (caller, callee) = (&prog.regions[0], &prog.regions[1]);
        let wv = callee.system.transparent_word_vars();
        let zk_layout = prog.zk_layout(&exec).unwrap();
        assert_eq!(zk_layout.segment(zk_layout.id("r1").unwrap()).vars, 6 + wv, "the callee's segment is its one lane");
        let eval = |inputs: &[u64]| {
            let mut lane = vec![0u64; caller.jit.lane_stride()];
            caller.jit.eval_batch(&[inputs], &mut lane);
            lane
        };
        let honest_lane = eval(&exec.region_lane_inputs[0][0]);
        let port = subcalls(caller)
            .into_iter()
            .find(|sc| honest_lane[sc.en_word] == u64::MAX && honest_lane[sc.callee_word] == 1)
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
        let next = subcalls(caller)
            .into_iter()
            .find(|sc| after_branch[sc.en_word] == u64::MAX && after_branch[sc.callee_word] == 3)
            .expect("the root lane calls countdown_loop");
        let rerun = prog
            .execute(3, after_branch[next.arg0_word], after_branch[next.arg1_word], after_branch[next.fuel_in_word], [1, 2, 3, 4], vec![])
            .unwrap();
        assert_eq!(rerun.activation_counts[3], exec.activation_counts[3]);
        lie.region_lane_inputs[3] = rerun.region_lane_inputs[3].clone();
        lie.region_lane_inputs[0][0][input_of(0, next.ret0_word)] = rerun.statement.ret0;
        lie.region_lane_inputs[0][0][input_of(0, next.fuel_out_word)] = rerun.statement.fuel_out;
        lie.region_lane_inputs[0][0][input_of(0, next.status_word)] = rerun.statement.outcome as u64;
        let forged_lane = eval(&lie.region_lane_inputs[0][0]);
        for w in [next.en_word, next.callee_word, next.arg0_word, next.arg1_word, next.fuel_in_word] {
            assert_eq!(forged_lane[w], after_branch[w], "the re-run answers the call the lane makes");
        }
        for (k, r) in prog.regions.iter().enumerate() {
            for l in &lie.region_lane_inputs[k] {
                assert!(r.system.eval_check(&r.jit.eval_1_vec(l)), "region {k}: every lane of the lie holds its rows");
            }
        }
        lie.statement.ret0 = forged_lane[caller.ret0_word];
        lie.statement.fuel_out = forged_lane[caller.fuel_out_word];
        lie.statement.outcome = SemOutcome::from_u64(forged_lane[caller.status_word]).unwrap();
        assert_eq!((prog.root_mode, lie.statement.outcome), (StateRootMode::RetWord, SemOutcome::Ok));
        lie.post_root = [lie.statement.ret0, 0, 0, 0];
        lie.statement.settled_root = lie.post_root;
        assert_ne!(lie.statement.ret0, exec.statement.ret0, "the forged statement is false");

        // The record the forged call reads, written into the table's padding.
        let record = [
            (callee.en_word, forged_lane[port.en_word]),
            (callee.region_id_word, forged_lane[port.callee_word]),
            (callee.arg0_word, forged_lane[port.arg0_word]),
            (callee.arg1_word, forged_lane[port.arg1_word]),
            (callee.fuel_in_word, forged_lane[port.fuel_in_word]),
            (callee.ret0_word, forged_lane[port.ret0_word]),
            (callee.fuel_out_word, forged_lane[port.fuel_out_word]),
            (callee.status_word, forged_lane[port.status_word]),
        ];
        let plant = move |layout: &Layout, words: &mut [u64]| {
            let used: usize = layout.segments().iter().map(|s| 1usize << (s.vars - 6)).sum();
            assert!(used + (1 << wv) <= words.len(), "the table has padding for a lane-shaped record");
            for (w, v) in record {
                words[used + w] = v;
            }
        };
        let shape = prog.compute_shape(&lie, true, false);
        // 1. Planting a forged lane into tail padding is refused immediately by tiled `Uniform`
        //    zero-padding enforcement at commitment time (`Padding`).
        let forged_padded = prog.prove_zk_with_shape(&lie, &lie.statement, shape.clone(), None, SemZkSchedule::standard(profile, Destination::Offchain, false), [6; 32], Some(&plant));
        let err_pad = format!("{:?}", forged_padded.expect_err("a false statement was proved through planted padding"));
        assert!(err_pad.contains("Padding"), "{err_pad}");
        // 2. Without planted padding, `entry` and `regions` pass, and the hiding `exec_link`
        //    (`PointerLinkCo` under `run_hidden`) refuses the table when replaying its checks
        //    against the mask bank.
        let forged = prog.prove_zk_with_shape(&lie, &lie.statement, shape, None, SemZkSchedule::standard(profile, Destination::Offchain, false), [6; 32], None);
        let err = format!("{:?}", forged.expect_err("a false statement was proved through an unconstrained lane"));
        assert!(err.contains("exec_link") && err.contains("Masks"), "{err}");

        // Verifier-side refusal: mutating `exec_link` in the honest hiding proof is refused.
        let mut bad_link = honest.clone();
        bad_link.exec_links[0].tamper_for_test(|inner, _, _, _| inner.rv += BinExt::ONE);
        assert!(prog.verify(&exec.statement, &bad_link, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());
        let mut bad_prod = honest;
        bad_prod.exec_links[0].tamper_for_test(|_, products, _, _| products[0] += BinExt::ONE);
        assert!(prog.verify(&exec.statement, &bad_prod, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());
    }

    /// The word rows of the hiding mode (the entry's, the regions', the sponge's) at the level of
    /// a whole proof. A table with one false row gets no proof from the honest prover: its replay
    /// of the coprocessor's verifier finds the outer final check false of its pads. A proof with
    /// one padded element of the word rows changed is refused: at the opening, where the rows'
    /// checks are discharged, or before it by a later coprocessor whose coins the change moved
    /// and which checks its own final at once. (The check that carries the rows, shown to accept
    /// a false table when both parties skip it, and a prover that goes on regardless:
    /// `dsig_slab::word_ops::tests::a_false_row_is_refused_hiding_and_accepted_without_the_outer_final_check`.)
    #[test]
    fn the_hiding_word_rows_refuse_a_false_row_and_a_changed_proof() {
        let kind = HashSpongeKind::TurboShake12;
        let prog = SemVmProgram::embedded_lazy_merkle_loop(kind).unwrap();
        // A Merkle path of two steps: cell 0, the leaf's hash record, then per step a sibling's
        // hash record, `(side, sibling)` and the list cell.
        let cons = |arena: &mut Vec<u64>, fst: u64, snd: u64| {
            arena.extend([fst, snd]);
            (arena.len() / 2 - 1) as u64
        };
        let hash = |arena: &mut Vec<u64>, h: [u64; 4]| {
            if !(arena.len() / 2).is_multiple_of(2) {
                arena.extend([0, 0]);
            }
            arena.extend(h);
            (arena.len() / 2 - 2) as u64
        };
        let mut arena = Vec::new();
        cons(&mut arena, 0, 0);
        let leaf = hash(&mut arena, [0xAA01, 0xBB02, 0xCC03, 0xDD04]);
        let mut head = 0u64;
        for d in (0..2u64).rev() {
            let sib = hash(&mut arena, [0x1000 + d, 0x2000 + 3 * d, 0x3000 + 7 * d, 0x4000 + 11 * d]);
            let meta = cons(&mut arena, d & 1, sib);
            head = cons(&mut arena, meta, head);
        }
        let exec = prog.execute(0, leaf, head, 1 << 20, [5, 6, 7, 8], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert!(exec.hash_ops.len() >= 2 && exec.activation_counts[0] >= 2);

        let profile = BinZkProfile::Everyday80;
        let shape = prog.compute_shape(&exec, true, false);
        let prove = |tamper: Option<&dyn Fn(&Layout, &mut [u64])>| {
            prog.prove_zk_with_shape(&exec, &exec.statement, shape.clone(), None, SemZkSchedule::standard(profile, Destination::Offchain, false), [7; 32], tamper)
        };
        let honest = prove(None).unwrap();
        prog.verify(&exec.statement, &honest, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();
        // The regions batch holds the entry, the one active region and the sponge's rows.
        assert_eq!(honest.regions.inner().num_regions(), 3);

        // In `words` (one lane, one instance, the entry), the first bit 5 whose flip makes a row
        // of `sys` false: the word to lie about.
        let false_word = |sys: &WordSystem, words: &[u64]| {
            assert!(sys.eval_check(&words[..sys.word_count]));
            (0..sys.word_count)
                .find(|&w| {
                    let mut lie = words[..sys.word_count].to_vec();
                    lie[w] ^= 1 << 5;
                    !sys.eval_check(&lie)
                })
                .expect("some word is bound by a row")
        };
        let entry = prog.entry_system(false);
        let (r0, kz) = (&prog.regions[0], keccak_zk_system(kind));
        let lies: [(&str, &str, &WordSystem, usize); 3] = [
            // The entry's rows are region 0 of the regions batch.
            ("entry", "regions zk", &entry.sys, 0),
            // The second lane of the first region, and the second sponge instance.
            ("r0", "regions zk", &r0.system, 1 << r0.system.transparent_word_vars()),
            // A hiding proof's sponge rows are the last region of the same batch.
            ("keccak", "regions zk", kz, 1 << kz.transparent_word_vars()),
        ];
        for (seg, step, sys, at) in lies {
            let flipped = std::cell::Cell::new(false);
            let lie = |layout: &Layout, words: &mut [u64]| {
                let base = layout.word_range(layout.id(seg).unwrap()).start + at;
                let w = false_word(sys, &words[base..]);
                words[base + w] ^= 1 << 5;
                flipped.set(true);
            };
            let err = format!("{:?}", prove(Some(&lie)).expect_err("a false row was proved"));
            assert!(flipped.get() && err.contains(step) && err.contains("Masks"), "{seg}: {err}");
        }

        let changes: [(&str, &dyn Fn(&mut SemVmZkProof)); 7] = [
            ("the entry's final", &|p| p.regions.tamper_for_test(|inner, _, _, _| inner.finals[0][0] += BinExt::ONE)),
            ("a region's segment value", &|p| p.regions.tamper_for_test(|inner, _, _, _| inner.seg_vals[1] += BinExt::ONE)),
            ("an outer round of the regions", &|p| p.regions.tamper_for_test(|inner, _, _, _| inner.outer[2][0] += BinExt::ONE)),
            ("the sponge's opened product value", &|p| p.regions.tamper_for_test(|_, _, _, opened| *opened.last_mut().unwrap() += BinExt::ONE)),
            ("the arena link's rv", &|p| p.arena_link.as_mut().unwrap().tamper_for_test(|inner, _, _, _| inner.rv += BinExt::ONE)),
            ("the hash link's product", &|p| p.hash_link.as_mut().unwrap().tamper_for_test(|_, products, _, _| products[0] += BinExt::ONE)),
            ("the exec link's host share", &|p| p.exec_links[0].tamper_for_test(|inner, _, _, _| inner.hosts[0].en += BinExt::ONE)),
        ];
        for (what, change) in changes {
            let mut bad = honest.clone();
            change(&mut bad);
            match prog.verify(&exec.statement, &bad, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)) {
                Err(SemVmError::Opening(_)) | Err(SemVmError::Rejected { .. }) => {}
                other => panic!("{what}: {other:?}"),
            }
        }
    }

    /// Prove and verify a transparent `BinPcs` proof of `e` (optionally with one check switched off
    /// on both sides: the mutation half of a refusal test).
    pub(super) fn prove_verify(prog: &SemVmProgram, e: &SemExecution, skip: &'static str) -> Result<(), String> {
        prove_verify_over::<BinExt>(prog, e, skip)
    }

    fn prove_verify_over<E: SemField>(prog: &SemVmProgram, e: &SemExecution, skip: &'static str) -> Result<(), String> {
        let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain).over::<E>();
        SKIP_CHECK.with(|c| c.set(skip));
        let out = (|| {
            let tbl = prog.assemble_plain_table(e, false).map_err(|x| format!("{x:?}"))?;
            let proof = prog.prove(SemProveInput::PlainTable { statement: &e.statement, table: tbl }, &SemProveOptions::new(policy, [7; 32])).map_err(|x| format!("{x:?}"))?;
            let proof = SemVmBinPcsProof::<E>::decode(&proof.to_bytes()).ok_or("codec")?;
            prog.verify(&e.statement, &proof, &policy).map_err(|x| format!("{x:?}"))
        })();
        SKIP_CHECK.with(|c| c.set(""));
        out
    }

    /// The position of word `w` of region `k` among its lanes' inputs.
    fn input_of(prog: &SemVmProgram, k: usize, w: usize) -> usize {
        prog.regions[k].jit_inputs.iter().position(|&x| x == w).expect("an input word")
    }

    /// `Keccak-p[1600, 12]^n` of the zero state.
    fn perm_power(n: usize) -> KeccakState {
        let mut st: KeccakState = [0; 25];
        for _ in 0..n {
            keccak_p(&mut st, 12);
        }
        st
    }

    /// The static-reads book's answer, natively.
    fn static_reads_ref(n: u64, s0: u64) -> u64 {
        let mut s = vec![s0];
        for i in 0..n.saturating_sub(1) {
            let last = *s.last().unwrap();
            s.push(last.rotate_right(7) ^ i.wrapping_add(0x9e37_79b9_7f4a_7c15));
        }
        (0..n).fold(0, |acc, u| acc ^ if u + 1 < n { s[(u + 1) as usize] } else { 0 } ^ (s0 << 3))
    }

    /// Run the static-reads book with a lie in the executor (`LOOK_LIE`).
    fn static_reads_lie(prog: &SemVmProgram, n: u64, s0: u64, lie: (usize, usize, usize, usize, u64)) -> SemExecution {
        LOOK_LIE.with(|l| l.set(Some(lie)));
        let e = prog.execute(0, n, s0, 1 << 30, [0; 4], vec![]);
        LOOK_LIE.with(|l| l.set(None));
        e.unwrap()
    }

    /// Static reads end to end: the reader's row `u` reads row `u + 1` of another region's table and
    /// its row `0`, without a call. The answer is the reference's and it proves; a run whose reads
    /// return another value of the named row (a state word of a shift read, of the broadcast, or
    /// the fuel a read lane ended with), consistent everywhere else, is refused at the static
    /// links and verifies with them switched off.
    #[test]
    fn static_reads_prove_and_refuse_lies_at_the_static_links() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let (n, s0) = (7u64, 0x0123_4567_89ab_cdefu64);
        let exec = prog.execute(0, n, s0, 1 << 30, [0; 4], vec![]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.ret0, static_reads_ref(n, s0));
        assert_eq!(exec.activation_counts, vec![1, n as usize, n as usize]);
        prove_verify(&prog, &exec, "").unwrap();
        let holds = |e: &SemExecution| {
            for (k, r) in prog.regions.iter().enumerate() {
                for (u, l) in e.region_lane_inputs[k].iter().enumerate() {
                    assert!(r.system.eval_check(&r.jit.eval_1_vec(l)), "region {k} lane {u}: the lie keeps every lane's rows");
                }
            }
        };
        holds(&exec);
        // The carried state is word 6 of a read's values; the fuel a lane ended with is word 4.
        for (what, lie) in [("shift", (2, 1, 3, 6, 1u64 << 40)), ("broadcast", (2, 1, 0, 6, 1)), ("fuel_out", (2, 1, 2, 4, 1 << 40))] {
            let e = static_reads_lie(&prog, n, s0, lie);
            assert_eq!(e.statement.outcome, SemOutcome::Ok, "{what}");
            if what != "fuel_out" {
                assert_ne!(e.statement.ret0, exec.statement.ret0, "{what}: the lie changes the answer");
            }
            holds(&e);
            let err = prove_verify(&prog, &e, "").expect_err(what);
            assert!(err.contains("adjacent_link"), "{what}: {err}");
            prove_verify(&prog, &e, "static").unwrap_or_else(|x| panic!("{what}: without the static links the lie verifies: {x}"));
        }
    }

    /// The deferred verifier asks for every coprocessor the program and the trace shape name: the
    /// run of `static_reads_lie`, whose answer is false and which only the static links refuse,
    /// proved without them. The proof carries no adjacent link, and both verifiers refuse it for
    /// that.
    #[test]
    fn a_deferred_proof_without_a_named_coprocessor_is_refused() {
        use dsig_slab::carried_public::CarriedMatrixAccumulator;

        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let (n, s0) = (7u64, 0x0123_4567_89ab_cdefu64);
        let e = static_reads_lie(&prog, n, s0, (2, 1, 3, 6, 1 << 40));
        assert_ne!(e.statement.ret0, static_reads_ref(n, s0), "the answer is false");
        let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
        SKIP_CHECK.with(|c| c.set("static+adjacent+exec+table"));
        let made = (|| {
            let table = prog.assemble_plain_table(&e, false)?;
            let proof = prog.prove(SemProveInput::PlainTable { statement: &e.statement, table }, &SemProveOptions::new(policy, [7; 32]))?;
            let (advice, _) = prog.collect_binpcs_deferred_advice(&e.statement, &policy, &proof)?;
            Ok::<_, SemVmError>((proof, advice))
        })();
        SKIP_CHECK.with(|c| c.set(""));
        let (proof, advice) = made.unwrap();
        assert!(proof.inner.adjacent.is_none());

        let missing = |e: SemVmError| assert!(format!("{e:?}").contains("presence mismatch"), "{e:?}");
        missing(prog.verify(&e.statement, &proof, &policy).expect_err("the eager verifier"));
        missing(prog.collect_binpcs_deferred_advice(&e.statement, &policy, &proof).map(|_| ()).expect_err("the advice"));
        let mut acc = CarriedMatrixAccumulator::new();
        match prog.verify_binpcs_deferred(&e.statement, &policy, &proof, &advice, true, &mut acc) {
            Err(e) => {
                acc.discard_on_error();
                missing(e);
            }
            Ok((_, oracles)) => {
                let mut pending = acc.into_grouped_by_matrix();
                for oracle in oracles {
                    if !pending.claims_for(&oracle.matrix_id()).is_empty() {
                        pending.decide(&*oracle).unwrap();
                    }
                }
                panic!("the deferred verifier accepted a false answer, every carried claim decided: {}", pending.is_empty());
            }
        }
    }

    /// The forgery a read by position invites when its source has free inputs (`ports.md` 13): the
    /// state chain run a second time from another `s0` and laid out first, at rows `0..n`, with
    /// the honest chain after it (which the start's call names). The reader reads rows `u + 1`
    /// and `0`, by position, so it reads the forged states; every lane is a valid run. The
    /// start's own read of row `0` holds the forged head's reply.
    fn static_reads_forged_chain(prog: &SemVmProgram, n: u64, s0: u64, s1: u64) -> SemExecution {
        let honest = prog.execute(0, n, s0, 1 << 30, [0; 4], vec![]).unwrap();
        let forged = prog.execute(0, n, s1, 1 << 30, [0; 4], vec![]).unwrap();
        let mut e = honest.clone();
        e.region_lane_inputs[1] = forged.region_lane_inputs[1].iter().chain(&honest.region_lane_inputs[1]).cloned().collect();
        e.region_lane_inputs[2] = forged.region_lane_inputs[2].clone();
        // the start: its inputs and its call of the chain honest, every later oracle the forged run's
        let (h, f) = (&honest.region_lane_inputs[0][0], &forged.region_lane_inputs[0][0]);
        e.region_lane_inputs[0][0] = h[..7].iter().chain(&f[7..]).copied().collect();
        e.activation_counts[1] = 2 * n as usize;
        e.statement.ret0 = forged.statement.ret0;
        e.statement.settled_root = forged.statement.settled_root;
        e.post_root = forged.post_root;
        e
    }

    /// Both start calls are row-0 anchored (`SP.callRow0`): the producer call pins physical row `0`
    /// of region 1 to `(0, n, s0)` and the reader call pins physical row `0` of region 2 to
    /// `(0, n, 0)`. Replacing the producer head at row `0` is refused by BOTH the row-0 static link
    /// AND the single-chain check (two independent defenses), and verifies only with both off.
    #[test]
    fn a_static_read_trusts_only_a_pinned_row() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let row0_targets: Vec<Option<usize>> = prog.regions[0]
            .effects
            .iter()
            .filter_map(|e| if let SemEffect::Call(c) = e { Some(c.row0) } else { None })
            .collect();
        assert_eq!(row0_targets, vec![Some(1), Some(2)], "start pins both producer and reader row 0 via callRow0");
        assert!(prog.regions[0].exec_ports.is_empty(), "neither chain head uses unanchored ExecLookup");
        let (n, s0, s1) = (5u64, 0x0123_4567_89ab_cdefu64, 0x0bad_0bad_0bad_0badu64);
        let e = static_reads_forged_chain(&prog, n, s0, s1);
        assert_ne!(e.statement.ret0, static_reads_ref(n, s0), "the forged chain changes the answer");
        for (k, r) in prog.regions.iter().enumerate() {
            for l in &e.region_lane_inputs[k] {
                let w = r.jit.eval_1_vec(l);
                assert!(r.system.eval_check(&w), "region {k}: every forged lane is a valid run");
                assert_eq!(w[r.status_word], SemOutcome::Ok as u64, "region {k}: no lane traps");
            }
        }
        for off in ["", "static", "chain"] {
            let err = prove_verify(&prog, &e, off).expect_err("the forged chain is refused");
            assert!(err.contains("adjacent_link"), "with '{off}' off: {err}");
        }
        prove_verify(&prog, &e, "static+chain")
            .unwrap_or_else(|x| panic!("without the static links and the single-chain check the forgery verifies: {x}"));
    }

    /// The forgery of the outside review (`docs/review/2026-12-12-astra/report-t2a-ports-reads.md`,
    /// finding 1, whose construction this is). A read by position is relative to the reader's own
    /// row, and no link holds the called reader to row `0`: the called source chain stays at rows
    /// `0..n` (so the start's keyed read of row `0` holds), a second valid source chain from `s1`
    /// sits at rows `n..2n`, and the start's call lands on a reader chain at rows `n..2n`, whose
    /// shift reads see the second chain while its broadcast sees the pinned head. Every lane is a
    /// valid run and every port holds the record it names. What refuses it is the single-chain
    /// check on the source, a region read by position: row `n` is active and row `n - 1`, the
    /// first chain's last, calls nothing, so there is no second chain; row `j` is then the chain's
    /// `j`-th lane, and the reader's own check `arg0 = u + 1` holds it to row `u`. With that check
    /// off (`skip_check("chain")`) the forgery verifies with the second chain's answer, as it did
    /// before the check existed.
    #[test]
    fn a_reader_at_another_row_finds_no_second_chain() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        assert_eq!(prog.static_reads.iter().map(|r| r.read_by_position).collect::<Vec<_>>(), [false, true, false]);
        let (n, s0, s1) =
            (2u64, 0x0123_4567_89ab_cdefu64, 0x0bad_0bad_0bad_0badu64);

        let honest = prog.execute(0, n, s0, 1 << 30, [0; 4], vec![]).unwrap();

        // Make a valid second reader chain over the s1 source suffix, but give its
        // row-0 broadcasts the record that will really occupy source row 0 (s0).
        let mut other = static_reads_lie(&prog, n, s1, (2, 1, 0, 6, s0 ^ s1));

        // A LookPort links the whole source record, including fields this program
        // does not use. Replace every broadcast field by the actual source-row-0
        // value. The carry was already used while executing `other`, so changing
        // the other (unused) fields does not change its computation.
        let source = &prog.regions[1];
        let source0_words = source.jit.eval_1_vec(&honest.region_lane_inputs[1][0]);
        let source0_vals: Vec<u64> = source
            .record
            .iter()
            .skip(2)
            .map(|&word| source0_words[word])
            .collect();
        let broadcast = prog.regions[2]
            .effects
            .iter()
            .find_map(|e| match e {
                SemEffect::Look(p)
                    if p.src == 1 && p.target == StaticTarget::Row(0) =>
                {
                    Some(p)
                }
                _ => None,
            })
            .expect("the source-row-0 broadcast");
        assert_eq!(broadcast.val_words.len(), source0_vals.len());
        for lane in &mut other.region_lane_inputs[2] {
            for (&word, &value) in broadcast.val_words.iter().zip(&source0_vals) {
                lane[input_of(&prog, 2, word)] = value;
            }
        }

        let mut forged = honest.clone();
        forged.region_lane_inputs[1] = honest.region_lane_inputs[1]
            .iter()
            .chain(other.region_lane_inputs[1].iter())
            .cloned()
            .collect();
        forged.region_lane_inputs[2] = honest.region_lane_inputs[2]
            .iter()
            .chain(other.region_lane_inputs[2].iter())
            .cloned()
            .collect();

        // Keep the source call and the source-row-0 read honest. Only make the
        // entry's second call receive the second reader head's reply.
        let reader_call = prog.regions[0]
            .effects
            .iter()
            .filter_map(|e| match e {
                SemEffect::Call(p) => Some(p),
                _ => None,
            })
            .nth(1)
            .expect("the entry's reader call");
        for word in [
            reader_call.ret0_word,
            reader_call.fuel_out_word,
            reader_call.status_word,
        ] {
            let i = input_of(&prog, 0, word);
            forged.region_lane_inputs[0][0][i] = other.region_lane_inputs[0][0][i];
        }

        forged.activation_counts[1] = (2 * n) as usize;
        forged.activation_counts[2] = (2 * n) as usize;
        forged.statement.ret0 = other.statement.ret0;
        forged.statement.fuel_out = other.statement.fuel_out;
        forged.statement.outcome = other.statement.outcome;
        forged.statement.settled_root = other.statement.settled_root;
        forged.post_root = other.post_root;

        assert_ne!(forged.statement.ret0, static_reads_ref(n, s0));
        for (k, r) in prog.regions.iter().enumerate() {
            for lane in &forged.region_lane_inputs[k] {
                assert!(
                    r.system.eval_check(&r.jit.eval_1_vec(lane)),
                    "region {k}: every row is locally valid"
                );
            }
        }
        let start = &prog.regions[0];
        let words = start.jit.eval_1_vec(&forged.region_lane_inputs[0][0]);
        assert_eq!(words[start.status_word], SemOutcome::Ok as u64);

        // Both the row-0 reader call anchor (static) and the single-chain check (chain) independently
        // refuse the displaced second chain; it only passes when BOTH checks are disabled.
        for off in ["", "chain", "static"] {
            let err = prove_verify(&prog, &forged, off).expect_err("the second chain is refused");
            assert!(err.contains("adjacent_link") && err.contains("ShiftFinal"), "with '{off}' off: {err}");
        }
        prove_verify(&prog, &forged, "static+chain")
            .unwrap_or_else(|x| panic!("without both row-0 static anchor and single-chain check the forgery verifies: {x}"));
        // An honest run proves with both checks on.
        prove_verify(&prog, &honest, "").unwrap();
    }

    /// The spare-row displacement variant of the displaced-reader forgery: `n = 2`, seed `s0 = 5`,
    /// fuel `100`, counts `(1, 3, 3)` (capacities `(1, 4, 4)`), and arbitrary forged word `x`.
    /// Physical producer rows `0, 1` hold the honest chain from `5`, followed by one spare terminal
    /// producer row `2` `(i = 1, carry = x, fuel 98 -> 97)`. Physical reader row `0` is a spare
    /// terminal row `(u = 1, acc = 0, fuel 96 -> 95)` whose shift peek is disabled, while the
    /// start's reader call lands on physical reader row `1` `(u = 0, acc = 0, fuel 97 -> 95)`,
    /// whose `.shift 1` peek reads physical producer row `2` (`i = 1, carry = x`) and whose
    /// adjacent call advances to physical reader row `2` `(u = 1, acc = x ^ 40, fuel 96 -> 95)`.
    /// Every row is locally valid, every fuel descent and static/pointer/adjacent link holds, and
    /// the start's keyed `.row 0` read sees the honest producer head. With `chain` on, the
    /// single-chain check refuses the spare terminal rows; with `skip_check("chain")`, the forged
    /// return `x` verifies.
    #[test]
    fn a_reader_displaced_by_a_spare_row_finds_no_second_chain() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        assert!(prog.static_reads[2].shift_reader && !prog.static_reads[1].shift_reader);
        let (n, s0, fuel, x) = (2u64, 5u64, 100u64, 0xdead_beef_cafe_babeu64);
        let honest = prog.execute(0, n, s0, fuel, [0; 4], vec![]).unwrap();
        assert_eq!(honest.statement.ret0, 10_680_138_878_943_919_125);

        let (start_reg, prod_reg, rd_reg) = (&prog.regions[0], &prog.regions[1], &prog.regions[2]);
        let prod0_words = prod_reg.jit.eval_1_vec(&honest.region_lane_inputs[1][0]);
        let prod0_vals: Vec<u64> = prod_reg.record[2..].iter().map(|&w| prod0_words[w]).collect();

        // Producer row 2: terminal row (i = 1, n = 2, fuel_in = 98, carry = x), callNext disabled.
        let prod2_words = prod_reg
            .run_lane(&[u64::MAX, 1, n, 98, x], |eff, _| {
                Err(SemVmError::Execution(format!("unexpected enabled producer effect: {eff:?}")))
            })
            .unwrap();
        assert_eq!((prod2_words[prod_reg.ret0_word], prod2_words[prod_reg.fuel_out_word], prod2_words[prod_reg.status_word]), (x, 97, 0));
        let prod2_vals: Vec<u64> = prod_reg.record[2..].iter().map(|&w| prod2_words[w]).collect();

        // Reader row 0: spare terminal row (u = 1, n = 2, fuel_in = 96, acc = 0).
        let rd0_words = rd_reg
            .run_lane(&[u64::MAX, 1, n, 96, 0], |eff, _| match eff {
                SemEffect::Look(p) if p.target == StaticTarget::Row(0) => Ok(prod0_vals.clone()),
                _ => Err(SemVmError::Execution(format!("unexpected reader 0 effect: {eff:?}"))),
            })
            .unwrap();
        assert_eq!((rd0_words[rd_reg.ret0_word], rd0_words[rd_reg.fuel_out_word], rd0_words[rd_reg.status_word]), (40, 95, 0));

        // Reader row 2: terminal row (u = 1, n = 2, fuel_in = 96, acc = x ^ 40) returning x.
        let rd2_words = rd_reg
            .run_lane(&[u64::MAX, 1, n, 96, x ^ (s0 << 3)], |eff, _| match eff {
                SemEffect::Look(p) if p.target == StaticTarget::Row(0) => Ok(prod0_vals.clone()),
                _ => Err(SemVmError::Execution(format!("unexpected reader 2 effect: {eff:?}"))),
            })
            .unwrap();
        assert_eq!((rd2_words[rd_reg.ret0_word], rd2_words[rd_reg.fuel_out_word], rd2_words[rd_reg.status_word]), (x, 95, 0));

        // Reader row 1: called head (u = 0, n = 2, fuel_in = 97, acc = 0), shift-reading producer row 2.
        let rd1_words = rd_reg
            .run_lane(&[u64::MAX, 0, n, 97, 0], |eff, _| match eff {
                SemEffect::Look(p) if p.target == StaticTarget::Shift(1) => Ok(prod2_vals.clone()),
                SemEffect::Look(p) if p.target == StaticTarget::Row(0) => Ok(prod0_vals.clone()),
                SemEffect::Call(p) if p.adj => Ok(vec![x, 95, 0]),
                _ => Err(SemVmError::Execution(format!("unexpected reader 1 effect: {eff:?}"))),
            })
            .unwrap();
        assert_eq!((rd1_words[rd_reg.ret0_word], rd1_words[rd_reg.fuel_out_word], rd1_words[rd_reg.status_word]), (x, 95, 0));

        let mut forged = honest.clone();
        forged.region_lane_inputs[1].push(prod_reg.lane_inputs(&prod2_words));
        forged.region_lane_inputs[2] = vec![
            rd_reg.lane_inputs(&rd0_words),
            rd_reg.lane_inputs(&rd1_words),
            rd_reg.lane_inputs(&rd2_words),
        ];
        forged.activation_counts = vec![1, 3, 3];

        let reader_call = start_reg
            .effects
            .iter()
            .filter_map(|e| if let SemEffect::Call(p) = e { Some(p) } else { None })
            .nth(1)
            .expect("the start's reader call");
        forged.region_lane_inputs[0][0][input_of(&prog, 0, reader_call.ret0_word)] = x;
        forged.statement.ret0 = x;
        forged.post_root = [x, 0, 0, 0];
        forged.statement.settled_root = forged.post_root;

        assert_ne!(forged.statement.ret0, static_reads_ref(n, s0));
        for (k, r) in prog.regions.iter().enumerate() {
            for lane in &forged.region_lane_inputs[k] {
                let w = r.jit.eval_1_vec(lane);
                assert!(r.system.eval_check(&w), "region {k}: every row is locally valid");
                assert_eq!(w[r.status_word], SemOutcome::Ok as u64, "region {k}: no row traps");
            }
        }

        // Both the row-0 reader call anchor (static) and the single-chain check (chain) independently
        // refuse the spare-row displacement; only disabling BOTH lets the forged `x` pass.
        for off in ["", "chain", "static"] {
            let err = prove_verify(&prog, &forged, off).expect_err("spare-row displacement is refused");
            assert!(err.contains("adjacent_link") && err.contains("ShiftFinal"), "with '{off}' off: {err}");
        }
        prove_verify(&prog, &forged, "static+chain")
            .unwrap_or_else(|e| panic!("without both row-0 static anchor and single-chain check the spare-row forgery verifies: {e}"));
    }

    /// A read by position is of a single-port chain, and a cross-region unkeyed shift reader must
    /// itself be a single-port chain with a row-0 origin anchor (`callRow0` or keyed `.row 0` pin).
    #[test]
    fn a_read_by_position_of_a_region_that_is_no_chain_is_refused() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        SemVmProgram::check_static_reads(&prog.regions).unwrap();

        let mut zero_adj = prog.regions.clone();
        zero_adj[1].adj_ports.clear();
        let err = format!("{:?}", SemVmProgram::check_static_reads(&zero_adj).unwrap_err());
        assert!(err.contains("static_reads_rd") && err.contains("not a chain"), "{err}");

        let mut two_adj = prog.regions.clone();
        let dup = two_adj[1].adj_ports[0].clone();
        two_adj[1].adj_ports.push(dup);
        let err = format!("{:?}", SemVmProgram::check_static_reads(&two_adj).unwrap_err());
        assert!(err.contains("static_reads_rd") && err.contains("not a chain"), "{err}");

        // Removing the reader's own adjacent chain port is refused.
        let mut no_rd_chain = prog.regions.clone();
        no_rd_chain[2].adj_ports.clear();
        let err = format!("{:?}", SemVmProgram::check_static_reads(&no_rd_chain).unwrap_err());
        assert!(err.contains("static_reads_rd") && err.contains("cross-region shift reader must be a chain"), "{err}");

        // Removing the reader's row-0 origin anchor (turning CallRow0(2) back into ExecLookup) is refused!
        let mut unanchored_rd = prog.regions.clone();
        for e in &mut unanchored_rd[0].effects {
            if let SemEffect::Call(c) = e {
                if c.row0 == Some(2) {
                    c.row0 = None;
                }
            }
        }
        let err = format!("{:?}", SemVmProgram::check_static_reads(&unanchored_rd).unwrap_err());
        assert!(err.contains("static_reads_rd") && err.contains("lacks a live row-0 origin anchor"), "{err}");

        // H-02(a): Removing the `SOp::Peek` PRODUCER's row-0 origin anchor (`CallRow0(1)`) MUST also be refused!
        let mut unanchored_prod = prog.regions.clone();
        for e in &mut unanchored_prod[0].effects {
            if let SemEffect::Call(c) = e {
                if c.row0 == Some(1) {
                    c.row0 = None;
                }
            }
        }
        let err = format!("{:?}", SemVmProgram::check_static_reads(&unanchored_prod).unwrap_err());
        assert!(err.contains("peeked chain producer") && err.contains("lacks a live row-0 origin anchor"), "{err}");

        // H-02(b): A `callRow0` behind a statically dead `en = 0` guard MUST be rejected by `check_static_reads`!
        let mut dead_guard = prog.regions.clone();
        let zero_word = dead_guard[0].system.word_count;
        dead_guard[0].system.word_count += 1;
        dead_guard[0].system.push_lin(
            &dsig_slab::word_ops::WordLin::zero(),
            &dsig_slab::word_ops::WordLin::zero(),
            &dsig_slab::word_ops::WordLin::word(zero_word),
        );
        for e in &mut dead_guard[0].effects {
            if let SemEffect::Call(c) = e {
                if c.row0 == Some(1) {
                    c.en_word = zero_word;
                }
            }
        }
        let err = format!("{:?}", SemVmProgram::check_static_reads(&dead_guard).unwrap_err());
        assert!(err.contains("peeked chain producer") && err.contains("lacks a live row-0 origin anchor"), "{err}");

        // H-02(c): A `SemTraceShape` where the anchor caller is inactive (`None`) while the
        // chained producer (region 1) is active (`Some(0)`) MUST be refused by `validate_shape`!
        // Build a 4-region variant where region 3 (helper caller) owns the sole `callRow0(1)`
        // anchor, while region 0 (entry), region 1 (producer), and region 2 (reader) are active
        // (`Some(0)`) and region 3 is inactive (`None`).
        let mut dead_caller_prog = prog.clone();
        let mut helper_region = dead_caller_prog.regions[0].clone();
        helper_region.region_id = 3;
        helper_region.name = "dead_anchor_caller".into();
        // Keep only the `callRow0(1)` effect on helper region 3 and strip it from entry region 0.
        helper_region.effects.retain(|e| matches!(e, SemEffect::Call(c) if c.row0 == Some(1)));
        dead_caller_prog.regions[0]
            .effects
            .retain(|e| !matches!(e, SemEffect::Call(c) if c.row0 == Some(1)));
        dead_caller_prog.regions.push(helper_region);
        dead_caller_prog.static_reads = SemVmProgram::check_static_reads(&dead_caller_prog.regions)
            .expect("program with helper region 3 anchoring region 1 passes static read check");
        let dead_caller_shape = SemTraceShape {
            region_lane_vars: vec![Some(0), Some(0), Some(0), None],
            arena: None,
            hash_log_instances: None,
            intmul_log_n: None,
            outerlab_pad: false,
            tiles: Some(SemTileCounts { activations: vec![1, 1, 1, 0], arena_words: 0, hash_ops: 0 }),
        };
        let err = format!("{:?}", dead_caller_prog.validate_shape(&dead_caller_shape, false).unwrap_err());
        assert!(err.contains("lacks an active row-0 anchor caller"), "{err}");

        // H-02(d) (multi-lane non-entry anchor caller): region 3 (non-entry) has `lv_c = 1` (2 lanes),
        // so row 0 of chained region 1 cannot be uniquely pinned -> MUST be rejected fail-closed!
        let multi_lane_anchor_shape = SemTraceShape {
            region_lane_vars: vec![Some(0), Some(0), Some(0), Some(1)],
            arena: None,
            hash_log_instances: None,
            intmul_log_n: None,
            outerlab_pad: false,
            tiles: Some(SemTileCounts { activations: vec![1, 1, 1, 2], arena_words: 0, hash_ops: 0 }),
        };
        let err = format!("{:?}", dead_caller_prog.validate_shape(&multi_lane_anchor_shape, false).unwrap_err());
        assert!(err.contains("multi-lane non-entry anchor caller"), "{err}");

        // H-02(e) (two active anchor callers): both region 0 AND region 3 anchor region 1 ->
        // MUST be rejected fail-closed instead of silently omitting origin pinning!
        let mut two_anchor_prog = prog.clone();
        let mut second_anchor = two_anchor_prog.regions[0].clone();
        second_anchor.region_id = 3;
        second_anchor.name = "second_anchor_caller".into();
        second_anchor.effects.retain(|e| matches!(e, SemEffect::Call(c) if c.row0 == Some(1)));
        two_anchor_prog.regions.push(second_anchor);
        two_anchor_prog.static_reads = SemVmProgram::check_static_reads(&two_anchor_prog.regions).unwrap();
        let two_anchor_shape = SemTraceShape {
            region_lane_vars: vec![Some(0), Some(0), Some(0), Some(0)],
            arena: None,
            hash_log_instances: None,
            intmul_log_n: None,
            outerlab_pad: false,
            tiles: Some(SemTileCounts { activations: vec![1, 1, 1, 1], arena_words: 0, hash_ops: 0 }),
        };
        let err = format!("{:?}", two_anchor_prog.validate_shape(&two_anchor_shape, false).unwrap_err());
        assert!(err.contains("active row-0 anchor callers"), "{err}");
    }

    #[test]
    fn static_reads_keep_records_only_for_named_sources() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let mut st = ExecState::new(prog.regions.len(), vec![], None);
        prog.exec_region(0, 4, 5, &[], 100, &mut st).unwrap();
        assert_eq!(st.region_lane_inputs.iter().map(Vec::len).collect::<Vec<_>>(), [1, 4, 4]);
        assert_eq!(st.region_records.iter().map(Vec::len).collect::<Vec<_>>(), [0, 4, 0]);
        let all: usize = prog.regions.iter().zip(&st.region_lane_inputs).map(|(r, inputs)| r.record.len() * inputs.len()).sum();
        let kept: usize = st.region_records.iter().flatten().map(|record| record.len()).sum();
        assert_eq!((all, kept), (80, 36));
        let src = &prog.regions[1];
        for (input, record) in st.region_lane_inputs[1].iter().zip(&st.region_records[1]) {
            let words = src.jit.eval_1_vec(input);
            assert!(record.iter().copied().eq(src.record.iter().map(|&i| words[i])));
        }

        // Keyed reads still need records even when no positional read requires a single chain.
        let mut keyed = prog.clone();
        for effect in keyed.regions.iter_mut().flat_map(|r| &mut r.effects) {
            if let SemEffect::Look(p) = effect {
                p.keyed = true;
            }
        }
        keyed.static_reads = SemVmProgram::check_static_reads(&keyed.regions).unwrap();
        assert!(keyed.static_reads[1].source && !keyed.static_reads[1].needs_chain());
        let mut st = ExecState::new(keyed.regions.len(), vec![], None);
        // Prepend two completed chains before a read fixes row zero.
        for seed in [6, 5] {
            keyed.exec_region(1, 0, 4, &[seed], 100, &mut st).unwrap();
        }
        assert_eq!(st.region_records[1].len(), 8);
        assert_eq!((st.region_records[1][0][8], st.region_records[1][4][8]), (5, 6));
        let rd = &keyed.regions[2];
        let eff = rd.effects.iter().find(|e| matches!(e, SemEffect::Look(p) if p.target == StaticTarget::Row(0))).unwrap();
        let SemEffect::Look(port) = eff else { unreachable!() };
        let mut words = vec![0; rd.system.word_count];
        words[port.val_words[1]] = 4;
        words[port.val_words[6]] = 5;
        assert_eq!(keyed.perform(eff, &words, 0, 2, &mut st).unwrap(), [100, 5, 96, 0]);
        words[port.val_words[6]] = 6;
        assert!(keyed.perform(eff, &words, 0, 2, &mut st).is_err());
    }

    #[test]
    fn static_reads_reject_duplicate_anchor_ports_on_one_caller() {
        let mut prog = SemVmProgram::embedded_static_reads().unwrap();
        let exec = prog.execute(0, 4, 5, 100, [0; 4], vec![]).unwrap();
        let shape = prog.compute_shape(&exec, true, false);
        let layout = prog.build_zk_systems_and_layout(&shape, false).unwrap().layout;
        let port = prog.regions[0].effects.iter().find(|e| matches!(e, SemEffect::Call(c) if c.row0 == Some(1))).unwrap().clone();
        prog.regions[0].effects.push(port);
        prog.static_reads = SemVmProgram::check_static_reads(&prog.regions).unwrap();
        for err in [
            prog.validate_shape(&shape, true).unwrap_err(),
            prog.pin_active_row0_anchors(&layout, &exec.statement, &shape, &mut Wiring::default()).unwrap_err(),
        ] {
            assert!(format!("{err:?}").contains("2 active row-0 anchor callers"), "{err:?}");
        }
    }

    #[test]
    fn exec_state_read_cell_huge_index_returns_error_without_overflow_panic() {
        let mut st = ExecState::new(0, vec![11, 22, 33, 44], None);
        assert_eq!(st.read_cell(0).unwrap(), [11, 22]);
        assert_eq!(st.read_cell(1).unwrap(), [33, 44]);
        // First out-of-range cell:
        assert!(matches!(st.read_cell(2), Err(SemVmError::Execution(_))));
        // Near usize::MAX / 2 (where `cell * 2 == usize::MAX - 1` previously overflowed `a + 2`!):
        assert!(matches!(st.read_cell((usize::MAX / 2) as u64), Err(SemVmError::Execution(_))));
        assert!(matches!(st.read_cell(((usize::MAX / 2) - 1) as u64), Err(SemVmError::Execution(_))));
        assert!(matches!(st.read_cell(u64::MAX), Err(SemVmError::Execution(_))));
    }

    /// Single-chain `[1, 4, 4]` displaced-reader origin anchor tooth + `n = 0` empty-case guard
    /// test; the book runs under a pinned entry, so it has no state interface.
    ///
    /// On a `[1, 4, 4]` single-chain run (`n = 4`, `s0 = 5`), `T[0]->T[1]->T[2]->T[3]` and
    /// `D[0]->D[1]->D[2]->D[3]` are each ONE valid chain passing `AdjacentHost::chain = true`.
    /// Even if a malicious prover shifts `start`'s call output to `D[2]` (which reads `T[2 + 1] = T[3]`
    /// instead of `T[0 + 1] = T[1]`) or perturbs `D[0]`'s initial carry/return while keeping `D` a
    /// single valid chain of length 4, `SP.callRow0` pins `start`'s call directly to `D[0]`'s full
    /// record and rejects even when `AdjacentHost::chain` is completely satisfied (or off!).
    #[test]
    fn static_reads_single_chain_4_origin_anchor_empty_n_trap() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        assert_eq!((prog.root_mode(), prog.state_abi()), (StateRootMode::RetWord, None));

        // n = 0 must cleanly trap (reverting settled_root to pre_root) rather than folding a bogus row 0.
        let pre = [0x1111, 0x2222, 0x3333, 0x4444];
        let empty = prog.execute(0, 0, 5, 100, pre, vec![]).unwrap();
        assert_eq!(empty.statement.outcome, SemOutcome::Trap);
        assert_eq!(empty.statement.settled_root, pre);
        prove_verify(&prog, &empty, "").unwrap();

        // Exact [1, 4, 4] single-chain witness: T[0]->T[1]->T[2]->T[3], D[0]->D[1]->D[2]->D[3].
        let (n, s0, fuel) = (4u64, 5u64, 100u64);
        let honest = prog.execute(0, n, s0, fuel, [0; 4], vec![]).unwrap();
        assert_eq!(honest.activation_counts, vec![1, 4, 4]);
        assert_eq!(honest.statement.ret0, static_reads_ref(n, s0));
        prove_verify(&prog, &honest, "").unwrap();

        // Construct a SINGLE valid 4-row reader chain D'[0]->D'[1]->D'[2]->D'[3] starting from a
        // forged initial carry `acc0 = x != 0` (every row locally valid, single valid chain passing
        // AdjacentHost::chain = true, every shift/broadcast peek holding against honest T[0..4]!).
        // Start attempts to claim D'[0]'s forged return `ret0 ^ x` (or D'[2]'s return); `CallRow0(2)`
        // pins D'[0]'s full record including `carry = 0` and refuses even with `chain` satisfied.
        let x = 0x1234_5678_9abc_def0u64;
        let (start_reg, prod_reg, rd_reg) = (&prog.regions[0], &prog.regions[1], &prog.regions[2]);
        let prod_vals: Vec<Vec<u64>> = (0..4)
            .map(|r| {
                let w = prod_reg.jit.eval_1_vec(&honest.region_lane_inputs[1][r]);
                prod_reg.record[2..].iter().map(|&idx| w[idx]).collect()
            })
            .collect();
        let forged_ret = honest.statement.ret0 ^ x;
        let mut acc = x;
        let mut forged_rd_lanes = Vec::with_capacity(4);
        for u in 0..4usize {
            let f_in = (fuel - 1 - n) - (u as u64);
            let f_out_final = fuel - 1 - 2 * n;
            let next_acc = acc ^ (if u + 1 < 4 { prod_vals[u + 1][6] } else { 0 }) ^ (s0 << 3);
            let words = rd_reg
                .run_lane(&[u64::MAX, u as u64, n, f_in, acc], |eff, _| match eff {
                    SemEffect::Look(p) if p.target == StaticTarget::Shift(1) => Ok(prod_vals[u + 1].clone()),
                    SemEffect::Look(p) if p.target == StaticTarget::Row(0) => Ok(prod_vals[0].clone()),
                    SemEffect::Call(p) if p.adj => Ok(vec![forged_ret, f_out_final, 0]),
                    _ => Err(SemVmError::Execution(format!("unexpected reader effect: {eff:?}"))),
                })
                .unwrap();
            assert_eq!(words[rd_reg.ret0_word], forged_ret);
            assert_eq!(words[rd_reg.status_word], SemOutcome::Ok as u64);
            forged_rd_lanes.push(rd_reg.lane_inputs(&words));
            acc = next_acc;
        }
        let mut forged = honest.clone();
        forged.region_lane_inputs[2] = forged_rd_lanes;
        let reader_call = start_reg
            .effects
            .iter()
            .filter_map(|e| if let SemEffect::Call(p) = e { Some(p) } else { None })
            .nth(1)
            .expect("the start's row-0 reader call");
        forged.region_lane_inputs[0][0][input_of(&prog, 0, reader_call.ret0_word)] = forged_ret;
        forged.statement.ret0 = forged_ret;
        forged.post_root = [forged_ret, 0, 0, 0];
        forged.statement.settled_root = forged.post_root;
        // Every lane is locally valid and both T[0..4] and D'[0..4] are SINGLE valid chains!
        for (k, r) in prog.regions.iter().enumerate() {
            for lane in &forged.region_lane_inputs[k] {
                let w = r.jit.eval_1_vec(lane);
                assert!(r.system.eval_check(&w), "region {k} locally valid");
                assert_eq!(w[r.status_word], SemOutcome::Ok as u64);
            }
        }
        let err = prove_verify(&prog, &forged, "").expect_err("single-chain forged reader head must fail CallRow0(2)");
        assert!(err.contains("adjacent_link") && err.contains("ShiftFinal"), "{err}");
        // Positive mutation tooth: disabling only `chain` STILL rejects because CallRow0(2) anchors D[0];
        // disabling `static` lets the single-chain forgery verify (confirming AdjacentHost::chain passed!).
        assert!(prove_verify(&prog, &forged, "chain").is_err(), "CallRow0(2) alone must refuse even without chain");
        prove_verify(&prog, &forged, "static")
            .unwrap_or_else(|e| panic!("single valid 4-row chain satisfies AdjacentHost::chain and passes without static: {e}"));
    }

    /// A static read names a lane that ran before its reader: a lane whose read claims its source
    /// ended with less fuel than the reader has left (a lane that ran after it) fails its own rows,
    /// so its proof is refused.
    #[test]
    fn a_static_read_names_a_lane_that_ran_before() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        // One row: its shift read is disabled and row 0 of the source exists.
        let one = prog.execute(0, 1, 5, 1 << 30, [0; 4], vec![]).unwrap();
        assert_eq!(one.statement.ret0, static_reads_ref(1, 5));
        prove_verify(&prog, &one, "").unwrap();
        // Lower the fuel row 2 of the source ended with, as row 1 of the reader reads it, below
        // the reader's: bit 29 of `2^30 - k` is set.
        let (n, s0) = (7u64, 9u64);
        let lie = static_reads_lie(&prog, n, s0, (2, 1, 2, 4, 1 << 29));
        let rd = &prog.regions[2];
        assert!(!rd.system.eval_check(&rd.jit.eval_1_vec(&lie.region_lane_inputs[2][1])), "the reader's fuel row refuses it");
        let err = prove_verify(&prog, &lie, "").unwrap_err();
        assert!(!err.contains("adjacent_link"), "{err}");
    }

    /// Phase 1, end to end: a chain of rows carrying a 25-word state by adjacency, each permuting it
    /// by an aligned Keccak-p port. Its statement is right, it proves, and the two lies below are
    /// refused by the new checks and by nothing else (each forgery verifies with its check off).
    #[test]
    fn perm_chain_proves_and_refuses_lies_at_the_new_checks() {
        let prog = SemVmProgram::embedded_perm_chain().unwrap();
        let n = 5usize;
        let exec = prog.execute(0, n as u64, 0, 1 << 20, [0; 4], vec![]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.activation_counts, vec![1, n]);
        assert_eq!(exec.statement.ret0, perm_power(n)[0]);
        // Over each challenge field a permutation port runs over.
        let accepted = |e: &SemExecution, skip: &'static str| {
            prove_verify_over::<BinExt>(&prog, e, skip).unwrap();
            prove_verify_over::<BinExt192>(&prog, e, skip).unwrap();
        };
        let refused = |e: &SemExecution, check: &str, at: &[&str]| {
            for out in [prove_verify_over::<BinExt>(&prog, e, ""), prove_verify_over::<BinExt192>(&prog, e, "")] {
                let err = out.unwrap_err();
                assert!(err.contains(check) && at.iter().any(|x| err.contains(x)), "{err}");
            }
        };
        accepted(&exec, "");

        let chain = &prog.regions[1];
        let calls = subcalls(chain);
        let next = calls.iter().find(|c| c.adj).expect("the adjacent self-call").clone();
        let start_call = subcalls(&prog.regions[0])[0].clone();
        let SemEffect::HashAl { out_words, .. } = chain.effects.iter().find(|e| matches!(e, SemEffect::HashAl { .. })).unwrap()
        else {
            unreachable!()
        };
        let lie_ret = 0xDEAD_BEEFu64;
        let holds = |e: &SemExecution| {
            for (k, r) in prog.regions.iter().enumerate() {
                for l in &e.region_lane_inputs[k] {
                    assert!(r.system.eval_check(&r.jit.eval_1_vec(l)), "region {k}: the lie keeps every lane's rows");
                }
            }
        };
        // Every lane returns `lie_ret`: the `ret0` oracle of each enabled call (rows `0 .. calling`
        // of the chain call the next), and the statement.
        let return_lie = |e: &mut SemExecution, calling: usize| {
            e.region_lane_inputs[0][0][input_of(&prog, 0, start_call.ret0_word)] = lie_ret;
            for l in 0..calling {
                e.region_lane_inputs[1][l][input_of(&prog, 1, next.ret0_word)] = lie_ret;
            }
            e.statement.ret0 = lie_ret;
            e.post_root = [lie_ret, 0, 0, 0];
            e.statement.settled_root = e.post_root;
        };

        // The last row's permutation is another value: word 0 of its output is the lie. Only the
        // permutation check sees that the row's output is not the permutation of its input.
        let mut lie = exec.clone();
        return_lie(&mut lie, n - 1);
        lie.region_lane_inputs[1][n - 1][input_of(&prog, 1, out_words[0])] = lie_ret;
        holds(&lie);
        refused(&lie, "perm", &["Boundary", "BatchFinal"]);
        accepted(&lie, "perm"); // without the permutation check the forgery verifies

        // One row more than there is: every row's count is one higher, so the last row's adjacent
        // call is enabled, with nothing after it (padding). Only the shift check sees it.
        let mut lie = exec.clone();
        lie.statement.arg0 += 1;
        lie.region_lane_inputs[0][0][input_of(&prog, 0, prog.regions[0].arg0_word)] += 1;
        for l in 0..n {
            lie.region_lane_inputs[1][l][input_of(&prog, 1, chain.arg0_word)] += 1;
        }
        let last = chain.jit.eval_1_vec(&lie.region_lane_inputs[1][n - 1]);
        assert_eq!(last[next.en_word], u64::MAX, "the last row's adjacent call is enabled");
        let fuel = last[next.fuel_in_word];
        lie.region_lane_inputs[1][n - 1][input_of(&prog, 1, next.fuel_out_word)] = fuel;
        lie.region_lane_inputs[1][n - 1][input_of(&prog, 1, next.status_word)] = 0;
        return_lie(&mut lie, n);
        holds(&lie);
        refused(&lie, "adjacent_link", &["ShiftFinal"]);
        accepted(&lie, "adjacent"); // without the shift check the forgery verifies

        // A chain whose second row disagrees with the first row's port: row 1 is re-run on another
        // carried state (its own rows and permutation hold, its call answered as before).
        let mut lie = exec.clone();
        let words1 = chain.jit.eval_1_vec(&exec.region_lane_inputs[1][1]);
        let mut inputs: Vec<u64> = vec![u64::MAX, words1[chain.arg0_word], words1[chain.arg1_word], words1[chain.fuel_in_word]];
        inputs.extend(chain.carry_words().iter().map(|&w| words1[w] ^ 1));
        let honest_call = [words1[next.ret0_word], words1[next.fuel_out_word], words1[next.status_word]];
        let w = chain.run_lane(&inputs, |eff, _| match eff {
            SemEffect::Call(_) => Ok(honest_call.to_vec()),
            _ => Err(SemVmError::Execution("unexpected effect".into())),
        })
        .unwrap();
        lie.region_lane_inputs[1][1] = chain.lane_inputs(&w);
        holds(&lie);
        refused(&lie, "adjacent_link", &["ShiftFinal"]);
        accepted(&lie, "adjacent"); // without the shift check the forgery verifies
    }

    #[test]
    fn runtime_envelope_fuel_and_capacity_preflight() {
        let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let mut exec = program.execute(0, 101, 6, 50, [1, 2, 3, 4], vec![]).unwrap();
        let spent = exec.statement.fuel_limit - exec.statement.fuel_out;
        assert!(spent > 0);
        let env = CondSClkEnvelope::new(vec![0, 0, 0, 3], None, None);
        let exact = env.clone().with_fuel_envelope(spent);
        exact.check_execution_fits(&exec).unwrap();
        exact.check_execution_fits_for(&program, &exec).unwrap();
        let short = env.clone().with_fuel_envelope(spent - 1);
        assert!(matches!(short.check_execution_fits(&exec), Err(SemVmError::InvalidStatement(_))));
        assert!(short.check_execution_fits_for(&program, &exec).is_err());
        let mut invalid = env.clone();
        invalid.region_lane_vars[0] = usize::MAX;
        assert!(invalid.check_execution_fits(&exec).is_err());
        invalid = env.clone();
        invalid.hash_log_instances = Some(usize::MAX);
        assert!(invalid.check_execution_fits(&exec).is_err());
        invalid = env.clone();
        invalid.arena = Some(ArenaShape { log_k: usize::MAX });
        assert!(invalid.check_execution_fits(&exec).is_err());

        exec.statement.fuel_limit = env.resolved_fuel_bucket(&program).fuel_envelope;
        exec.statement.fuel_out = 0;
        env.check_execution_fits_for(&program, &exec).unwrap();
        exec.statement.fuel_limit += 1;
        assert!(env.check_execution_fits_for(&program, &exec).is_err());
        exec.statement.fuel_out = exec.statement.fuel_limit + 1;
        assert!(env.check_execution_fits(&exec).is_err());
    }

    #[test]
    fn runtime_trace_capacity_agrees_for_active_and_absent_regions() {
        let bits = usize::BITS as usize;
        assert_eq!(trace_mul_slots([(3, Some(2)), (9, None), (1, Some(0))].into_iter()).unwrap(), 13);
        assert!(trace_capacity(bits).is_err());
        assert!(trace_capacity(usize::MAX).is_err());
        assert!(trace_mul_slots([(2, Some(bits - 1))].into_iter()).is_err());
        assert!(trace_mul_slots([(1, Some(bits - 1)); 2].into_iter()).is_err());
        let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let env = CondSClkEnvelope::new(vec![0, 0, 0, 3], None, None);
        let mut shape = env.to_trace_shape(&program).unwrap();
        shape.region_lane_vars[0] = Some(bits);
        assert!(program.validate_shape(&shape, true).is_err());
        let mut shape = env.to_trace_shape(&program).unwrap();
        shape.intmul_log_n = Some(bits);
        assert!(program.validate_shape(&shape, true).is_err());
    }

    /// A book holds each region's circuit and field system with zero constants and unit
    /// coefficients written as bits (Lean `encodeRegionCircuit`, `encodeFieldSystem`); the
    /// expanders put them back as the `WPRG` v1 and `BXPR` v2 bytes of the same system, and refuse
    /// a second spelling of it: a flagged constant that is zero, a flagged coefficient that is one,
    /// a bitmap bit past the end, trailing bytes.
    #[test]
    fn book_region_encodings_expand_to_the_canonical_systems() {
        let mut c = vec![];
        for v in [4u32, 1, 2, 1, 1, 0, 1] {
            c.extend_from_slice(&v.to_le_bytes());
        }
        c.push(0b010);
        c.extend_from_slice(&7u64.to_le_bytes());
        for v in [0u32, 0, 1, 1] {
            c.extend_from_slice(&v.to_le_bytes());
        }
        c.extend_from_slice(&3u32.to_le_bytes());
        c.extend_from_slice(&[0, 0]);
        let w = region_circuit_wprg(&c).unwrap();
        assert_eq!(&w[..8], b"WPRG\x01\x00\x00\x00");
        assert_eq!(w.len(), 36 + 3 * 8 + 4 * 4 + 6);
        assert_eq!(&w[36..44], &[0u8; 8]);
        assert_eq!(u64::from_le_bytes(w[44..52].try_into().unwrap()), 7);
        let mut past = c.clone();
        past[28] |= 0b1000;
        assert!(region_circuit_wprg(&past).is_err());
        let mut zero = c.clone();
        zero[29..37].copy_from_slice(&0u64.to_le_bytes());
        assert!(region_circuit_wprg(&zero).is_err());
        let mut long = c.clone();
        long.push(0);
        assert!(region_circuit_wprg(&long).is_err());

        let ext = |b: u8| {
            let mut e = [0u8; 40];
            e[0] = b;
            e
        };
        let mut f = vec![];
        for v in [1u32, 1, 2, 0, 1, 1, 2] {
            f.extend_from_slice(&v.to_le_bytes());
        }
        f.push(0b100);
        f.extend_from_slice(&ext(2));
        f.extend_from_slice(&0u32.to_le_bytes());
        f.extend_from_slice(&3u16.to_le_bytes());
        f.extend_from_slice(&1u32.to_le_bytes());
        f.extend_from_slice(&0x8000u16.to_le_bytes());
        f.extend_from_slice(&ext(5));
        let x = field_system_bxpr(&f).unwrap();
        let sys = BinExtSystem::from_bytes(&x).expect("canonical BXPR v2");
        assert_eq!(sys.to_bytes(), x);
        assert_eq!((x[36 + 80], x[36 + 120 + 6], x[36 + 120 + 46 + 6]), (2, 1, 5));
        let mut unit = f.clone();
        let at = f.len() - 40;
        unit[at..].copy_from_slice(&ext(1));
        assert!(field_system_bxpr(&unit).is_err());
        let mut zc = f.clone();
        zc[29..69].copy_from_slice(&ext(0));
        assert!(field_system_bxpr(&zc).is_err());
    }

    /// Every book `scripts/emit-all` writes loads through the one loader: the `.sembook` files
    /// under this crate's `artifacts/` and `tests/`, the zkLean benchmark's, the market reserve
    /// book, the `.semstate` state books and the `.semroot` root-bound books.
    #[test]
    fn every_emitted_book_loads() {
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for e in std::fs::read_dir(dir).unwrap().flatten() {
                let p = e.path();
                if p.is_dir() {
                    walk(&p, out);
                } else if matches!(p.extension().and_then(|x| x.to_str()), Some("sembook" | "semstate" | "semroot")) {
                    out.push(p);
                }
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm");
        let mut books = Vec::new();
        for d in ["artifacts", "tests", "../../benchmarks/zklean_reproducible", "../../../dreggference/crates/dreggference-node/src/market/mandate"] {
            walk(&root.join(d), &mut books);
        }
        assert!(books.len() >= 80, "found {} books", books.len());
        for p in &books {
            let bytes = std::fs::read(p).unwrap();
            let loaded = match p.extension().unwrap().to_str().unwrap() {
                "semstate" => SemVmProgram::from_lean_state_book_bytes(&bytes),
                "semroot" => SemVmProgram::from_lean_root_bound_book_bytes(&bytes),
                _ => SemVmProgram::from_lean_book_bytes(&bytes),
            };
            assert!(loaded.is_ok(), "{} does not load: {:?}", p.display(), loaded.err());
        }
    }

    /// A tree of depth 16 whose leaves are all `leaf`, with one leaf's path in the arena: the
    /// book's reads for key `key`. Returns the arena (`in_ptr = 0`), and the tree's root before and
    /// after `key`'s addition.
    fn tally_arena(leaf: [u64; 8], key: u64) -> (Vec<u64>, [u64; 4], [u64; 4]) {
        const DEPTH: usize = 16;
        let h = |b: [u64; 8]| HashSpongeKind::TurboShake12.hash64(b);
        let join = |l: [u64; 4], r: [u64; 4]| -> [u64; 8] { core::array::from_fn(|i| if i < 4 { l[i] } else { r[i - 4] }) };
        // Every node of one level has the same block; `blocks[d]` is that of a subtree of depth `d`.
        let mut blocks = vec![leaf];
        for d in 0..DEPTH {
            let c = h(blocks[d]);
            blocks.push(join(c, c));
        }
        let mut after = leaf;
        after[0] = after[0].wrapping_add(key >> DEPTH);
        let mut new_root = h(after);
        for d in 0..DEPTH {
            let sib = h(blocks[d]);
            new_root = h(if key >> (DEPTH - 1 - d) & 1 == 1 { join(sib, new_root) } else { join(new_root, sib) });
        }
        let root = h(blocks[DEPTH]);
        // Cells 0..4: the root record, then the root node's pointer. Node `i` from the root is at
        // cell `8 (i + 1)`; both of its child pointers name the next, the other child is not read.
        let mut arena = root.to_vec();
        arena.extend([8, 0, 0, 0]);
        arena.resize(16, 0);
        for i in 0..=DEPTH {
            let next = 8 * (i as u64 + 2);
            arena.extend(blocks[DEPTH - i]);
            arena.extend([next, next, 0, 0, 0, 0, 0, 0]);
        }
        (arena, root, new_root)
    }

    /// `DRIFT_LEDGER` V2-8. A run whose every region lane, hash and call is honest for one tree is
    /// presented as a transition from another `pre_root`. The entry's `pre_root` ports are the only
    /// thing that refuses it: the same table without them (the pinned `ArenaHashPtr` entry over the
    /// same regions, Lean `unbound_entry_ignores_pre_root`) is accepted under any `pre_root`.
    #[test]
    fn forged_pre_root_in_arena_hash_ptr_is_refused() {
        let policy = || SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
        let run = |prog: &SemVmProgram, e: &SemExecution| -> Result<(), String> {
            let proof = prog.prove(e, &SemProveOptions::new(policy(), [7; 32])).map_err(|x| format!("prove: {x:?}"))?;
            prog.verify(&e.statement, &proof, &policy()).map_err(|x| format!("{x:?}"))
        };
        let bound = SemVmProgram::embedded_dag_tally().unwrap();
        assert!(bound.opens_pre_root());
        let mut unbound = bound.clone();
        unbound.own_entries = None;

        let key = 1_000 << 16 | 0b1011_0010_0000_0101;
        let (arena, root, new_root) = tally_arena([5, 1, 2, 3, 4, 5, 6, 7], key);
        let honest = bound.execute(0, 0, key, 64, root, arena.clone()).unwrap();
        assert_eq!((honest.statement.outcome, honest.statement.settled_root), (SemOutcome::Ok, new_root));
        assert_eq!(honest.activation_counts, [1, 17]);
        run(&bound, &honest).unwrap();

        // The forged claim: a transition from the root of a tree this run never opened.
        let (_, foreign, _) = tally_arena([9, 9, 9, 9, 9, 9, 9, 9], key);
        assert!(bound.execute(0, 0, key, 64, foreign, arena.clone()).is_err(), "the native run refuses it");
        let mut forged = honest.clone();
        forged.statement.pre_root = foreign;
        let err = run(&bound, &forged).unwrap_err();
        assert!(!err.starts_with("prove:"), "the verifier refuses it: {err}");
        // Each of the four words is read.
        for j in 0..4 {
            let mut one = honest.clone();
            one.statement.pre_root[j] ^= 1 << (17 * j);
            assert!(run(&bound, &one).is_err(), "pre_root word {j}");
        }
        // The mutation: without the two ports the forged claim is a valid statement.
        assert_eq!(unbound.entry_system(false).arena_ports.len() + 2, bound.entry_system(false).arena_ports.len());
        run(&unbound, &forged).unwrap();

        // A reverted run still starts from a root its arena holds.
        let trapped = bound.execute(0, 0, key, 0, root, arena).unwrap();
        assert_eq!((trapped.statement.outcome, trapped.statement.settled_root), (SemOutcome::OutOfFuel, root));
        run(&bound, &trapped).unwrap();
        let mut elsewhere = trapped.clone();
        (elsewhere.statement.pre_root, elsewhere.statement.settled_root) = (foreign, foreign);
        assert!(run(&bound, &elsewhere).is_err());
        run(&unbound, &elsewhere).unwrap();
    }

    /// The root binds the whole path: with the honest root record in place, a node whose block does
    /// not hash to what its parent holds traps, at every level, and settles `pre_root`.
    #[test]
    fn a_dag_node_that_does_not_open_its_digest_traps() {
        let prog = SemVmProgram::embedded_dag_tally().unwrap();
        let key = 3 << 16 | 0x00ff;
        let (arena, root, new_root) = tally_arena([1; 8], key);
        for node in 0..=16 {
            let mut lie = arena.clone();
            lie[16 * (node + 1) + 5] ^= 1;
            let e = prog.execute(0, 0, key, 64, root, lie).unwrap();
            assert_eq!((e.statement.outcome, e.statement.settled_root), (SemOutcome::Trap, root), "node {node}");
        }
        let e = prog.execute(0, 0, key, 64, root, arena).unwrap();
        assert_eq!((e.statement.outcome, e.statement.settled_root), (SemOutcome::Ok, new_root));
        // The hiding mode runs the oblivious entry; it reads `pre_root` too.
        let policy = SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain);
        let prove = |e: &SemExecution| prog.prove(e, &SemProveOptions::with_fixed_seed_for_testing(policy.clone(), [8; 32]));
        prog.verify(&e.statement, &prove(&e).unwrap(), &policy).unwrap();
        let mut forged = e.clone();
        forged.statement.pre_root[2] ^= 1;
        assert!(prove(&forged).is_err() || prog.verify(&forged.statement, &prove(&forged).unwrap(), &policy).is_err());
    }

    #[test]
    fn root_bound_book_shape_and_digest() {
        let prog = SemVmProgram::embedded_dag_tally().unwrap();
        let hex: String = prog.book_digest().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(include_str!("../../panzk-zkvm/artifacts/sem_vm/root_book_digests.txt").trim_end(), format!("dag_tally.semroot {hex}"));
        assert_eq!(prog.state_abi(), None);
        // The pinned entry's bytes are not a root-bound entry, a root-bound book is not a state
        // book or a plain one, and trailing bytes are refused.
        assert!(decode_root_bound_entry(ENTRY_ARENAHASH_PLAIN_SEMENTRY, false).is_err());
        assert!(SemVmProgram::from_lean_state_book_bytes(DAG_TALLY_SEMROOT).is_err());
        assert!(SemVmProgram::from_lean_book_bytes(DAG_TALLY_SEMROOT).is_err());
        let mut long = DAG_TALLY_SEMROOT.to_vec();
        long.push(0);
        assert!(SemVmProgram::from_lean_root_bound_book_bytes(&long).is_err());
        // An `SVE3` entry without its `pre_root` ports is refused: the four fields before the
        // ports are `SVE1`'s, so splice the pinned entry's body in.
        let mut stripped = b"SVE3\x01\0\0\0\0".to_vec();
        stripped.extend_from_slice(&ENTRY_ARENAHASH_PLAIN_SEMENTRY[10..]);
        assert!(matches!(decode_root_bound_entry(&stripped, false), Err(SemVmError::Codec)));
        assert!(decode_entry_layout(ByteReader { b: &stripped, pos: 9 }, false).is_ok());
    }

    #[test]
    fn runtime_book_truncated_count_headers_return_codec() {
        let mut rd = ByteReader { b: GUARDED_TRAP_SEMBOOK, pos: 0 };
        rd.take(8).unwrap(); // SVB7 magic and version
        rd.bytes().unwrap(); // name
        rd.take(2).unwrap(); // sponge and root mode
        let regions_at = rd.pos;
        assert!(rd.u32().unwrap() > 0);
        rd.u64().unwrap();
        rd.bytes().unwrap();
        rd.u64().unwrap();
        rd.bytes().unwrap(); // WPRG
        let words = rd.u32().unwrap();
        rd.take(words * 4).unwrap();
        let effects_at = rd.pos;
        for offset in [regions_at, effects_at] {
            let mut truncated = GUARDED_TRAP_SEMBOOK[..offset].to_vec();
            truncated.extend_from_slice(&u32::MAX.to_le_bytes());
            assert!(matches!(SemVmProgram::from_lean_book_bytes(&truncated), Err(SemVmError::Codec)));
        }
        SemVmProgram::from_lean_book_bytes(GUARDED_TRAP_SEMBOOK).unwrap();
    }

    #[test]
    fn lean_semvm_artifacts_pin_check_decode_and_reject_tamper() {
        // The infrastructure WPRG artifacts the prover loads pass their SHA-256 pins. A sponge
        // instance is a lane of power-of-two stride (625 -> 1024, 325 -> 512 words).
        for (kind, words, stride) in [(HashSpongeKind::Keccak256, 625, 1024), (HashSpongeKind::TurboShake12, 325, 512)] {
            let kz = keccak_zk_system(kind);
            assert_eq!((kz.word_count, 1usize << kz.transparent_word_vars()), (words, stride));
        }
        for rm in [StateRootMode::RetWord, StateRootMode::ArenaHashPtr] {
            for obl in [false, true] {
                let e = load_entry_system(rm, obl);
                assert!(e.sys.validate().is_ok());
                assert_eq!(e.arena_ports.len(), if rm == StateRootMode::ArenaHashPtr { 2 } else { 0 });
            }
        }
        // An entry artifact read for another mode, or cut short, is refused.
        assert!(decode_entry(ENTRY_RETWORD_PLAIN_SEMENTRY, StateRootMode::ArenaHashPtr, false).is_err());
        assert!(decode_entry(ENTRY_RETWORD_PLAIN_SEMENTRY, StateRootMode::RetWord, true).is_err());
        let n = ENTRY_ARENAHASH_PLAIN_SEMENTRY.len();
        assert!(decode_entry(&ENTRY_ARENAHASH_PLAIN_SEMENTRY[..n - 4], StateRootMode::ArenaHashPtr, false).is_err());
        // A region book whose last hash port is short of a word is refused by its shape.
        // (The region ends with its aligned ports, none, and its field block: slot base `0` and an
        // empty field system.)
        let book = LAZY_MERKLE_LOOP_SEMBOOK;
        let mut cut = book.to_vec();
        let end = cut.len() - 12;
        let k = end - 4 * 12 - 4;
        cut[k..k + 4].copy_from_slice(&11u32.to_le_bytes());
        cut.drain(end - 4..end);
        let err = format!("{:?}", SemVmProgram::from_lean_book_bytes(&cut).unwrap_err());
        assert!(err.contains("hash port of the wrong shape"), "{err}");
        // A field block that is not aligned in the lane, or a field system cut short, is refused.
        // The book ends with its one region's slot base, the length of its field system's book
        // encoding (SVB7: zero constants and unit coefficients as bits, so not the BXPR length)
        // and that encoding.
        let sc = SemVmProgram::embedded_sumcheck_rounds().unwrap();
        assert_eq!(sc.regions.len(), 1);
        let n = SUMCHECK_ROUNDS_SEMBOOK.len();
        let bx_len = (1..n - 8)
            .find(|&l| {
                u32::from_le_bytes(SUMCHECK_ROUNDS_SEMBOOK[n - l - 4..n - l].try_into().unwrap()) as usize == l
                    && field_system_bxpr(&SUMCHECK_ROUNDS_SEMBOOK[n - l..]).is_ok_and(|b| {
                        BinExtSystem::from_bytes(&b).as_ref() == Some(&sc.regions[0].field.as_ref().unwrap().system)
                    })
            })
            .unwrap();
        let base_at = n - bx_len - 8;
        let mut moved = SUMCHECK_ROUNDS_SEMBOOK.to_vec();
        moved[base_at..base_at + 4].copy_from_slice(&72u32.to_le_bytes());
        let err = format!("{:?}", SemVmProgram::from_lean_book_bytes(&moved).unwrap_err());
        assert!(err.contains("slot block not aligned"), "{err}");
        let mut short = SUMCHECK_ROUNDS_SEMBOOK.to_vec();
        short[base_at + 4..base_at + 8].copy_from_slice(&((bx_len - 6) as u32).to_le_bytes());
        short.truncate(short.len() - 6);
        assert!(matches!(SemVmProgram::from_lean_book_bytes(&short), Err(SemVmError::Codec)));
        // Verify all 8 Lean-emitted SVB7 region books load & validate cleanly.
        assert_eq!(SemVmProgram::embedded_recursive_tree().unwrap().regions.len(), 3);
        assert_eq!(SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).unwrap().regions.len(), 1);
        let disp = SemVmProgram::embedded_dynamic_dispatch_book().unwrap();
        assert_eq!(disp.regions.len(), 4);
        assert_eq!(disp.regions[2].muls.len(), 1);
        assert_eq!(SemVmProgram::embedded_guarded_trap().unwrap().regions.len(), 1);
        assert_eq!(SemVmProgram::embedded_skewed_multi_region().unwrap().regions.len(), 6);
        assert_eq!(SemVmProgram::embedded_oblivious_branch_and_loop().unwrap().regions.len(), 4);
        assert_eq!(SemVmProgram::embedded_secret_trip_count_oblivious().unwrap().regions.len(), 2);
        assert_eq!(sc.regions.len(), 1);

        // Negative controls: truncated SVB7, bad magic, and tampered WPRG byte rejected.
        assert!(SemVmProgram::from_lean_book_bytes(&GUARDED_TRAP_SEMBOOK[..GUARDED_TRAP_SEMBOOK.len() - 1]).is_err());
        let mut bad_magic = GUARDED_TRAP_SEMBOOK.to_vec();
        bad_magic[0] ^= 0xFF;
        assert!(SemVmProgram::from_lean_book_bytes(&bad_magic).is_err());
        assert!(SemVmProgram::from_pinned_sembook(&bad_magic, GUARDED_TRAP_SEMBOOK_SHA256, "guarded_trap").is_err());
    }

    /// Both pointer links read a port as enabled when bit 0 of its enable word is set, which
    /// agrees with the regions' own reading only because every enable is a mask (`0` or `!0`):
    /// `SemVmRegionsEmit.EnOk`, proved of every compiled region (`enOk_of`). Here on an honest
    /// table: every enable word is a mask, and a region's system refuses a lane whose enable is
    /// moved to a non-mask with the same bit 0 (`!0 -> 1`, `0 -> 2`).
    #[test]
    fn every_enable_word_is_a_mask_the_region_system_pins() {
        let prog = SemVmProgram::embedded_recursive_tree().unwrap();
        let exec = prog.execute(0, 3, 0, 100, [1, 2, 3, 4], vec![0, 10, 0, 15, 0, 1, 1, 2]).unwrap();
        let tbl = prog.assemble_plain_table(&exec, false).unwrap();
        let (mut on, mut off) = (0, 0);
        for (k, r) in prog.regions.iter().enumerate() {
            let Some(id) = tbl.layout.id(&format!("r{k}")) else { continue };
            let wv = r.system.transparent_word_vars();
            let seg = tbl.layout.word_range(id);
            for lane in 0..exec.activation_counts[k] {
                let lw = &tbl.words[seg.start + (lane << wv)..seg.start + ((lane + 1) << wv)];
                assert!(r.system.eval_check(&lw[..r.system.word_count]), "honest lane r{k}[{lane}]");
                for en in r.effects.iter().filter_map(SemEffect::en_word) {
                    let (v, moved) = match lw[en] {
                        u64::MAX => (&mut on, 1u64),
                        0 => (&mut off, 2u64),
                        x => panic!("r{k}[{lane}] enable word {en} = {x:#x} is not a mask"),
                    };
                    *v += 1;
                    let mut bad = lw[..r.system.word_count].to_vec();
                    bad[en] = moved;
                    assert!(!r.system.eval_check(&bad), "r{k}[{lane}] enable word {en} moved to {moved:#x}");
                }
            }
        }
        assert!(on > 0 && off > 0, "both kinds seen ({on} enabled, {off} disabled)");
    }

    #[test]
    fn zk_prover_rng_stream_matches_flat_trace_at_chunk_boundaries() {
        let prog = SemVmProgram::embedded_recursive_tree().unwrap();
        let mut exec = prog.execute(0, 3, 0, 100, [1, 2, 3, 4], vec![0, 10, 0, 15, 0, 1, 1, 2]).unwrap();
        let shape = prog.compute_shape(&exec, true, false);
        let mut public = exec.statement.clone();
        public.fuel_limit += 1;
        let seed = [0x5e; 32];
        // Original, contiguous serialization. Include both a query and a hash crossing the
        // trailing chunk boundary and vary the length by padding a single activation.
        exec.hash_ops.push(([11; 8], [13; 4]));
        let flat = |e: &SemExecution| {
            let mut words = e.post_root.to_vec();
            words.push(e.activation_counts.len() as u64);
            words.extend(e.activation_counts.iter().map(|&n| n as u64));
            words.push(e.region_lane_inputs.len() as u64);
            for region in &e.region_lane_inputs {
                words.push(region.len() as u64);
                for act in region {
                    words.push(act.len() as u64);
                    words.extend_from_slice(act);
                }
            }
            words.push(e.arena_queries.len() as u64);
            for (cell, pair) in &e.arena_queries {
                words.push(*cell);
                words.extend_from_slice(pair);
            }
            words.push(e.hash_ops.len() as u64);
            for (input, output) in &e.hash_ops {
                words.extend_from_slice(input);
                words.extend_from_slice(output);
            }
            words
        };
        let other = flat(&exec).len() - exec.region_lane_inputs[0][0].len();
        let parts = [prog.statement_bytes(&public, &shape), prog.statement_bytes(&exec.statement, &shape)];
        for n in [1 << 15, 8 << 15] {
            for len in [n - 1, n, n + 1, n + 14, n + 64] {
                exec.region_lane_inputs[0][0].resize(len - other, 23);
                let words = flat(&exec);
                assert_eq!(words.len(), len);
                let fuel = [1u8, 42, 0, 0, 0, 0, 0, 0, 0];
                let mut expected = XofRng::bound(seed, b"panzk-zkvm/sem_vm/prove_zk/rng/v1",
                    &[&parts[0], &parts[1], &fuel], &[&words, &exec.arena_words]);
                let mut actual = prog.zk_prover_rng(&exec, &public, &shape, Some(42), seed);
                // position() includes the four seed words and the byte offset.
                assert_eq!(actual.position(), expected.position(), "words={len}");
                let first = actual.next_u64();
                assert_eq!(first, expected.next_u64());
                exec.hash_ops.last_mut().unwrap().1[3] ^= 1;
                assert_ne!(first, prog.zk_prover_rng(&exec, &public, &shape, Some(42), seed).next_u64());
            }
        }
    }

    /// The hiding prover's generator under one seed: the same for the same execution, unrelated
    /// for two executions of the same shape (whose segment blinds it draws before the table
    /// exists), and the proof it gives is reproducible.
    #[test]
    fn zk_prover_rng_is_bound_to_the_execution() {
        let prog = SemVmProgram::embedded_recursive_tree().unwrap();
        // A depth-1 tree: leaves `(0, leaf)` and `(0, leaf ^ 5)` in cells 0 and 1, their pair in
        // cell 2, the branch `(1, 2)` in cell 3.
        let exec_of = |leaf: u64| prog.execute(0, 3, 0, 100, [1, 2, 3, 4], vec![0, leaf, 0, leaf ^ 5, 0, 1, 1, 2]).unwrap();
        let (a, b) = (exec_of(10), exec_of(11));
        let shape = prog.compute_shape(&a, true, false);
        assert_eq!(shape, prog.compute_shape(&b, true, false), "same shape");
        let seed = [0x5E; 32];
        let first = |e: &SemExecution| prog.zk_prover_rng(e, &e.statement, &shape, None, seed).next_u64();
        assert_eq!(first(&a), first(&a));
        assert_ne!(first(&a), first(&b), "one seed, two executions");
        let pa = prog.prove(&a, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), seed)).unwrap();
        // Fixed-seed proof produced by the original contiguous trace binding.
        assert_eq!(sha256_hex(&pa.to_bytes()), "f200ea1aa29598cf0312be7016c270b6762881525d44efc82d7e74f4c22432d8");
        assert_eq!(
            pa,
            prog.prove(&a, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), seed)).unwrap(),
            "one fixed seed, one execution: one proof"
        );
        // The default entry point draws operating-system entropy: one caller value and one
        // execution give two unrelated proofs, both accepted.
        let (fa, fb) = (
            prog.prove(&a, &SemProveOptions::new(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), seed)).unwrap(),
            prog.prove(&a, &SemProveOptions::new(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), seed)).unwrap(),
        );
        assert_ne!(fa.opening.commitment_root(), fb.opening.commitment_root(), "fresh entropy per proof");
        assert_ne!(fa.opening.commitment_root(), pa.opening.commitment_root(), "never the fixed-seed proof");
        prog.verify(&a.statement, &fa, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
        prog.verify(&a.statement, &fb, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
    }

    /// A statement names its program by the book's digest. A proof made for one book is refused
    /// under another book of the same shape: here the same regions under another name, so that
    /// nothing but the digest tells the two apart and the proof is accepted when the digest is
    /// left out of the transcript on both sides.
    #[test]
    fn a_proof_for_another_book_of_the_same_shape_is_refused() {
        let a = SemVmProgram::embedded_recursive_tree().unwrap();
        // The name is the string after the magic and the version.
        let mut renamed = RECURSIVE_TREE_SEMBOOK.to_vec();
        assert_eq!(&renamed[12..12 + a.name.len()], a.name.as_bytes());
        renamed[12] ^= 1;
        let b = SemVmProgram::from_lean_book_bytes(&renamed).unwrap();
        assert_ne!(a.name, b.name);
        assert_ne!(a.book_digest(), b.book_digest());
        let mut want = [0u8; BIN_DIGEST_BYTES];
        dsig_field::keccak::turboshake256(RECURSIVE_TREE_SEMBOOK, 0x2F, &mut want);
        assert_eq!(a.book_digest(), &want);

        let exec = a.execute(0, 3, 0, 100, [1, 2, 3, 4], vec![0, 10, 0, 15, 0, 1, 1, 2]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        let cross = |skip: &'static str| -> Result<(), String> {
            SKIP_CHECK.with(|c| c.set(skip));
            let out = (|| {
                let tbl = a.assemble_plain_table(&exec, false).map_err(|x| format!("prove: {x:?}"))?;
                let proof = a
                    .prove(SemProveInput::PlainTable { statement: &exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [7; 32]))
                    .map_err(|x| format!("prove: {x:?}"))?;
                a.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).map_err(|x| format!("own book: {x:?}"))?;
                b.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).map_err(|x| format!("{x:?}"))
            })();
            SKIP_CHECK.with(|c| c.set(""));
            out
        };
        let err = cross("").expect_err("a proof for one book verified under another");
        assert!(err.starts_with("Rejected") || err.starts_with("Opening"), "{err}");
        cross("book").expect("without the digest nothing tells the two books apart");

        // The hiding mode binds the program the same way.
        let zk = a.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [8; 32])).unwrap();
        a.verify(&exec.statement, &zk, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
        assert!(b.verify(&exec.statement, &zk, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).is_err());
    }

    /// Rust's digest of every embedded book is the one Lean computes (`SemVmBookDigest.bookDigest`,
    /// written by the emitter into `book_digests.txt`).
    #[test]
    fn book_digests_are_the_lean_ones() {
        let books: [(&str, &[u8]); 17] = [
            ("recursive_tree.sembook", RECURSIVE_TREE_SEMBOOK),
            ("lazy_merkle_loop.sembook", LAZY_MERKLE_LOOP_SEMBOOK),
            ("dynamic_dispatch.sembook", DYNAMIC_DISPATCH_SEMBOOK),
            ("guarded_trap.sembook", GUARDED_TRAP_SEMBOOK),
            ("skewed_multi_region.sembook", SKEWED_MULTI_REGION_SEMBOOK),
            ("oblivious_branch_loop.sembook", OBLIVIOUS_BRANCH_LOOP_SEMBOOK),
            ("secret_trip_count.sembook", SECRET_TRIP_COUNT_SEMBOOK),
            ("sumcheck_rounds.sembook", SUMCHECK_ROUNDS_SEMBOOK),
            ("lazy_merkle_adjacent.sembook", LAZY_MERKLE_ADJACENT_SEMBOOK),
            ("sumcheck_rounds_adjacent.sembook", SUMCHECK_ROUNDS_ADJACENT_SEMBOOK),
            ("perm_chain.sembook", PERM_CHAIN_SEMBOOK),
            ("lazy_merkle_carried.sembook", LAZY_MERKLE_CARRIED_SEMBOOK),
            ("digest50_climb.sembook", DIGEST50_CLIMB_SEMBOOK),
            ("fc_butterfly.sembook", FC_BUTTERFLY_SEMBOOK),
            ("fc_butterfly_rows.sembook", FC_BUTTERFLY_ROWS_SEMBOOK),
            ("static_reads.sembook", STATIC_READS_SEMBOOK),
            ("chacha20_block.sembook", CHACHA20_BLOCK_SEMBOOK),
        ];
        let lean = include_str!("../../panzk-zkvm/artifacts/sem_vm/book_digests.txt");
        let mut seen = 0;
        for line in lean.lines() {
            let (name, hex) = line.split_once(' ').expect("a name and a digest");
            let bytes = books.iter().find(|(n, _)| *n == name).unwrap_or_else(|| panic!("no book {name}")).1;
            let prog = SemVmProgram::from_lean_book_bytes(bytes).unwrap();
            assert_eq!(prog.book_digest().iter().map(|b| format!("{b:02x}")).collect::<String>(), hex, "{name}");
            seen += 1;
        }
        assert_eq!(seen, books.len());
    }

    /// Adjacent ports, static cross-segment shift/broadcast reads, single-chain enforcement, and
    /// carried-input wide exec links in hiding mode (`prove_zk` / `verify_zk`): honest run proves
    /// and verifies, static-read lies and forged second chains are refused at `adjacent_link`,
    /// and tampered hiding adjacent/wide-link proofs are rejected by the verifier.
    #[test]
    fn hiding_static_reads_and_adjacent_chain_prove_and_refuse_lies() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let (n, s0, s1) = (5u64, 0x0123_4567_89ab_cdefu64, 0x0bad_0bad_0bad_0badu64);
        let exec = prog.execute(0, n, s0, 1 << 30, [0; 4], vec![]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.ret0, static_reads_ref(n, s0));

        let profile = BinZkProfile::Everyday80;
        let proof = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x41; 32])).unwrap();
        assert!(proof.adjacent.is_some());
        assert!(proof.exec_links.len() <= 1, "both carried-input chain heads are row-0 anchored in adjacent_link: no lookup of a wider record");
        prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        // Lies consistent with every region's own rows: refused specifically by `adjacent_link`.
        for (what, lie) in [
            ("shift", static_reads_lie(&prog, n, s0, (2, 1, 3, 6, 1u64 << 40))),
            ("broadcast", static_reads_lie(&prog, n, s0, (2, 1, 0, 6, 1))),
            ("forged_chain", static_reads_forged_chain(&prog, n, s0, s1)),
        ] {
            let err = format!("{:?}", prog.prove(&lie, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x42; 32])).expect_err(what));
            assert!(err.contains("adjacent_link") && err.contains("Masks"), "{what}: {err}");
        }

        // Tampered `adjacent` proof rejected by `verify_zk`.
        let mut bad_adj = proof;
        bad_adj.adjacent.as_mut().unwrap().tamper_for_test(|inner, _, _, _| inner.groups[0].shift_vals[0] += BinExt::ONE);
        assert!(prog.verify(&exec.statement, &bad_adj, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());
    }

    /// Public-table reads (`SemEffect::TableRead` -> `AdjacentLinkCo` with `RecordSource::Public`)
    /// in hiding mode (`prove_zk` / `verify_zk`), for both broadcast (`StaticTarget::Row`) and
    /// position-indexed (`StaticTarget::Shift(0)`) public tables: honest runs prove and verify,
    /// wrong table values are refused at `adjacent_link`, and tampered proofs are rejected.
    #[test]
    fn hiding_public_table_read_proves_and_refuses_lie() {
        let profile = BinZkProfile::Everyday80;
        let table = std::sync::Arc::new(PublicTable {
            lane_vars: 1,
            rows: vec![vec![u64::MAX, 0, 55], vec![u64::MAX, 1, 77]],
        });
        for (target, arg0, arg1) in [(StaticTarget::Row(1), 1u64, 77u64), (StaticTarget::Shift(0), 0u64, 55u64)] {
            let mut prog = SemVmProgram::embedded_guarded_trap().unwrap();
            let honest = prog.execute(0, arg0, arg1, 20, [0; 4], vec![]).unwrap();
            let lie = prog.execute(0, arg0, arg1 ^ 1, 20, [0; 4], vec![]).unwrap();
            let (en_word, key_word, val_word) = (prog.regions[0].en_word, prog.regions[0].arg0_word, prog.regions[0].arg1_word);
            prog.regions[0].effects.push(SemEffect::TableRead(TableReadPort {
                en_word,
                key_word,
                val_words: vec![val_word],
                target,
                table: table.clone(),
            }));
            let proof = prog.prove(&honest, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x43; 32])).unwrap();
            assert!(proof.adjacent.is_some());
            prog.verify(&honest.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

            // A lane holding a different `arg1` disagrees with the public table -> refused at `adjacent_link`.
            let err = format!("{:?}", prog.prove(&lie, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x44; 32])).expect_err("wrong public-table value"));
            assert!(err.contains("adjacent_link") && err.contains("Masks"), "{target:?}: {err}");

            // Tampered proof rejected by `verify_zk`.
            let mut bad = proof;
            bad.adjacent.as_mut().unwrap().tamper_for_test(|_, products, _, _| products[0] += BinExt::ONE);
            assert!(prog.verify(&honest.statement, &bad, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());
        }
    }

    /// End-to-end `ZKU1` (`hiding.md` §8 item 5) on `sem_vm`:
    /// - lazy Merkle loop (`entry`, `regions`, `keccak`, `arena_link`, `hash_link`, `exec_link`, `wiring`),
    /// - recursive tree (with public-count tiled hiding layout),
    /// - static reads + carried-input exec links (`adjacent_link` + `exec_links`),
    /// - field rows (`fc_butterfly_rows` with 2-part public-count tiled `FieldBlock`),
    /// - refusal teeth (false witness, tampered proof components, mode/profile mismatch), and
    /// - forced `GeneralPosition` restart from header item #7!
    #[test]
    fn sem_vm_uniform_zkpcs_roundtrip_tiled_refusals_and_gp_restart() {
        let profile = BinZkProfile::Everyday80;

        // 1. Lazy Merkle loop (`TurboShake12`) with all buses (`arena_link`, `hash_link`, `exec_link`, `keccak`, `wiring`).
        let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::TurboShake12).unwrap();
        let cons = |arena: &mut Vec<u64>, fst: u64, snd: u64| {
            arena.extend([fst, snd]);
            (arena.len() / 2 - 1) as u64
        };
        let hash = |arena: &mut Vec<u64>, h: [u64; 4]| {
            if !(arena.len() / 2).is_multiple_of(2) {
                arena.extend([0, 0]);
            }
            arena.extend(h);
            (arena.len() / 2 - 2) as u64
        };
        let mut arena = Vec::new();
        cons(&mut arena, 0, 0);
        let leaf = hash(&mut arena, [0xAA01, 0xBB02, 0xCC03, 0xDD04]);
        let mut head = 0u64;
        for d in (0..2u64).rev() {
            let sib = hash(&mut arena, [0x1000 + d, 0x2000 + 3 * d, 0x3000 + 7 * d, 0x4000 + 11 * d]);
            let meta = cons(&mut arena, d & 1, sib);
            head = cons(&mut arena, meta, head);
        }
        let exec = prog.execute(0, leaf, head, 1 << 20, [5, 6, 7, 8], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);

        // Public-count tiled hiding layout shrinks committed bits without exposing private counts.
        let tiled_layout = prog.zk_layout(&exec).unwrap();
        assert!(tiled_layout.is_tiled());

        let proof = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [0xA1; 32])).unwrap();
        assert_eq!(proof.opening.profile(), profile);

        // Both verifiers must consume exactly the same pre-opening
        // transcript, including every squeeze and full permutation state.
        use dsig_field::duplex::with_duplex_tap;
        let (native, full) = with_duplex_tap(|| prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain)));
        native.unwrap();
        let (recorded, prefix) = with_duplex_tap(|| prog.verify_zk_and_record(&exec.statement, profile, &proof));
        let trace = recorded.unwrap();
        let costs = prog.zk_mask_slots(&exec).unwrap();
        assert_eq!(costs.len(), trace.coprocessors.len());
        for (cost, run) in costs.iter().zip(&trace.coprocessors) {
            assert_eq!(cost.slots, (run.sends + 3 * run.products).max(1));
        }
        assert_eq!(trace.snapshot_call_idx + 1, prefix.calls.len());
        assert!(full.calls.starts_with(&prefix.calls));
        assert!(full.squeezed.starts_with(&prefix.squeezed));
        assert!(full.absorbed.starts_with(&prefix.absorbed));
        let mut missing = proof.clone();
        missing.hash_link = None;
        let mut extra = proof.clone();
        extra.exec_links.push(proof.hash_link.clone().unwrap());
        for wrong_shape in [missing, extra] {
            assert!(matches!(prog.verify(&exec.statement, &wrong_shape, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)),
                Err(SemVmError::Rejected { coprocessor, .. }) if coprocessor == "shape"));
            let (bad, tap) = with_duplex_tap(|| prog.verify_zk_and_record(&exec.statement, profile, &wrong_shape));
            assert!(matches!(bad, Err(SemVmError::Rejected { coprocessor, .. }) if coprocessor == "shape"));
            assert!(tap.calls.is_empty());
        }

        // Profile mismatch refused.
        assert!(prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain)).is_err());
        // Wrong statement refused.
        let mut wrong_stmt = exec.statement.clone();
        wrong_stmt.ret0 ^= 1;
        assert!(prog.verify(&wrong_stmt, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());

        // Tampered proof components refused across coprocessors and opening.
        let changes: [(&str, &dyn Fn(&mut SemVmZkProof)); 6] = [
            ("entry", &|p| p.regions.tamper_for_test(|inner, _, _, _| inner.finals[0][0] += BinExt::ONE)),
            ("regions", &|p| p.regions.tamper_for_test(|inner, _, _, _| inner.seg_vals[1] += BinExt::ONE)),
            ("keccak", &|p| p.regions.tamper_for_test(|_, _, _, opened| *opened.last_mut().unwrap() += BinExt::ONE)),
            ("exec_link", &|p| p.exec_links[0].tamper_for_test(|inner, _, _, _| inner.rv += BinExt::ONE)),
            ("wiring", &|p| p.wiring.tamper_for_test(|inner, _, _, _| inner.parts[0].sum += BinExt::ONE)),
            ("opening", &|p| {
                let ZkSlabOpening::Uniform(u) = &mut p.opening;
                u.batch.value ^= BinExt::ONE;
            }),
        ];
        for (what, change) in changes {
            let mut bad = proof.clone();
            change(&mut bad);
            assert!(prog.verify(&exec.statement, &bad, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err(), "{what} tamper must be refused");
        }

        // False witness row refused by honest prover (`Masks`).
        let shape = prog.compute_shape(&exec, true, false);
        let flip_entry = |layout: &Layout, words: &mut [u64]| {
            let base = layout.word_range(layout.id("entry").unwrap()).start;
            words[base + 1] ^= 1 << 5;
        };
        let err = prog
            .prove_zk_with_shape(&exec, &exec.statement, shape, None, SemZkSchedule::standard(profile, Destination::Offchain, false), [0xA2; 32], Some(&flip_entry))
            .expect_err("false entry row refused");
        assert!(format!("{err:?}").contains("Masks"), "{err:?}");

        // Forced `GeneralPosition` restart: attempt 0 aborts on GP, attempt 1 draws fresh uniform words
        // producing a DIFFERENT commitment root at header item #7 and verifies cleanly!
        dsig_slab::zk::set_force_general_position_fails_for_test(1);
        let restarted = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0xA1; 32])).unwrap();
        assert_ne!(
            restarted.opening.commitment_root(),
            proof.opening.commitment_root(),
            "GP restart draws fresh uniform words -> new root at item #7"
        );
        prog.verify(&exec.statement, &restarted, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        // 2. Field rows (`fc_butterfly_rows` with 2-part tiled `FieldBlock`) + static reads under `Uniform`!
        let fb_prog = SemVmProgram::from_lean_book_bytes(FC_BUTTERFLY_ROWS_SEMBOOK).unwrap();
        let fb_exec = fb_prog.execute(0, 4, 7, 1 << 20, [0; 4], vec![]).unwrap();
        assert_eq!(fb_exec.statement.outcome, SemOutcome::Ok);
        let fb_proof = fb_prog.prove(&fb_exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0xA3; 32])).unwrap();
        assert!(!fb_proof.fields.is_empty());
        fb_prog.verify(&fb_exec.statement, &fb_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        // 3. Static reads (`adjacent_link`) under `Uniform`!
        let sr_prog = SemVmProgram::from_lean_book_bytes(STATIC_READS_SEMBOOK).unwrap();
        let sr_exec = sr_prog.execute(0, 5, 0x1234, 1 << 20, [0; 4], vec![]).unwrap();
        let sr_proof = sr_prog.prove(&sr_exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0xA4; 32])).unwrap();
        assert!(sr_proof.adjacent.is_some());
        sr_prog.verify(&sr_exec.statement, &sr_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();
    }

    /// End-to-end zero-column `ChannelCo` linear capabilities in `SemVmProgram`:
    /// - Pairs `R_3`'s 4 call ports (`64` rows -> `256` emitted `(arg0, arg1)` tuples) against `R_4`'s
    ///   header (`256` rows -> `256` consumed `(arg0, arg1)` tuples), plus untaken `R_5` (`0` rows)
    ///   on both sides to exercise `OnePad_ν` unequal-depth ragged GKR + `ChannelPort::inactive`.
    /// - Asserts **zero** extra committed layout bits in both transparent `BinPcs` and hiding
    ///   `ZKU1`.
    /// - Verifies roundtrip, wire codec, tamper rejection, and unbalanced double-emit rejection.
    #[test]
    fn sem_vm_zero_column_channel_linear_caps_transparent_and_uniform_zk() {
        let base_prog = SemVmProgram::embedded_skewed_multi_region().unwrap();
        let pre_root = [0x1010, 0x2020, 0x3030, 0x4040];
        let exec = base_prog
            .execute(0, 0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 500, pre_root, vec![])
            .unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.activation_counts, vec![1, 4, 16, 64, 256, 0]);

        let r3 = &base_prog.regions()[3];
        let r4 = &base_prog.regions()[4];
        let r5 = &base_prog.regions()[5];
        let mut emit_ports: Vec<SemChannelPort> = r3
            .exec_ports
            .iter()
            .chain(&r3.adj_ports)
            .map(|p| SemChannelPort {
                region: 3,
                en_word: p.en_word,
                tuple_words: vec![p.val_words[2], p.val_words[3]],
            })
            .collect();
        assert_eq!(emit_ports.len(), 4, "R_3 fans out 4 calls per lane to R_4");
        // Untaken region R_5 on both sides exercises `ChannelPort::inactive`.
        emit_ports.push(SemChannelPort::region_header_cap(5, r5));
        let recv_ports = vec![
            SemChannelPort::region_header_cap(4, r4),
            SemChannelPort::region_header_cap(5, r5),
        ];

        let ch_prog = base_prog
            .clone()
            .with_channel(SemChannelSpec {
                name: "r3_to_r4_linear_caps".into(),
                emit: emit_ports.clone(),
                recv: recv_ports.clone(),
            })
            .unwrap();

        // 1. ZERO extra committed layout bits in both transparent and Uniform ZK modes!
        let plain_tbl_base = base_prog.assemble_plain_table(&exec, false).unwrap();
        let plain_tbl_ch = ch_prog.assemble_plain_table(&exec, false).unwrap();
        assert_eq!(plain_tbl_ch.layout.committed_vars(), plain_tbl_base.layout.committed_vars());
        assert_eq!(
            ch_prog.zk_layout(&exec).unwrap().committed_vars(),
            base_prog.zk_layout(&exec).unwrap().committed_vars(),
        );

        // 2. Transparent BinPcs roundtrip + wire codec + tamper rejection.
        let bp = ch_prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0xC1; 32])).unwrap();
        assert_eq!(bp.inner.channels.len(), 1);
        ch_prog.verify(&exec.statement, &bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
        let bp_bytes = bp.to_bytes();
        let bp_dec = SemVmBinPcsProof::from_bytes(&bp_bytes).expect("binpcs channel proof decodes");
        assert_eq!(bp_dec, bp);
        ch_prog.verify(&exec.statement, &bp_dec, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();

        // Tampered channel proof rejected in transparent mode.
        let mut bad_bp = bp.clone();
        bad_bp.inner.channels[0].emit[0].port_prod ^= BinExt::ONE;
        assert!(ch_prog.verify(&exec.statement, &bad_bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).is_err());

        // 3. Hiding `ZKU1` roundtrip + wire codec + tamper rejection.
        let profile = BinZkProfile::Everyday80;
        let zp = ch_prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0xC2; 32])).unwrap();
        assert_eq!(zp.channels.len(), 1);
        ch_prog.verify(&exec.statement, &zp, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();
        let zp_bytes = zp.to_bytes();
        let zp_dec = SemVmZkProof::from_bytes(&zp_bytes).expect("zk channel proof decodes");
        assert_eq!(zp_dec, zp);
        ch_prog.verify(&exec.statement, &zp_dec, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        let mut bad_zp = zp.clone();
        bad_zp.channels[0].tamper_for_test(|inn, _, _, _| inn.emit[0].port_prod ^= BinExt::ONE);
        assert!(ch_prog.verify(&exec.statement, &bad_zp, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());

        // 4. Unbalanced double-emit channel (`5` active emits vs `1` recv) rejected in BOTH modes!
        let mut dbl_emit = emit_ports.clone();
        dbl_emit.push(emit_ports[0].clone());
        let bad_ch_prog = base_prog
            .clone()
            .with_channel(SemChannelSpec {
                name: "unbalanced_double_mint".into(),
                emit: dbl_emit,
                recv: recv_ports,
            })
            .unwrap();
        let unbal_bp = bad_ch_prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0xC3; 32])).unwrap();
        assert!(
            bad_ch_prog.verify(&exec.statement, &unbal_bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).is_err(),
            "unbalanced double-emit channel must be rejected in transparent mode"
        );
        let unbal_zk_err = bad_ch_prog
            .prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0xC4; 32]))
            .expect_err("unbalanced double-emit channel must be refused under Uniform ZK");
        assert!(format!("{unbal_zk_err:?}").contains("Masks"), "{unbal_zk_err:?}");

        // 5. Empty-channel program stays wire-compatible (no trailing channel bytes).
        let base_bp = base_prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0xC5; 32])).unwrap();
        assert!(base_bp.inner.channels.is_empty());
        assert_eq!(SemVmBinPcsProof::from_bytes(&base_bp.to_bytes()).unwrap(), base_bp);
    }
}

/// Diagnostic support for the ledger's ignored room survey.
#[cfg(feature = "deterministic-testing")]
impl SemVmProgram {
    #[doc(hidden)]
    pub fn print_room_cuts(&self, name: &str, counts: &SemTileCounts) {
        let shape = self.shape_in_room(counts);
        let cuts = self.plain_cuts(&shape).unwrap();
        for (how, levels) in [("exact", vec![0; cuts.ladders.len()]), ("cut", cuts.settle())] {
            let layout = cuts.layout(&levels).unwrap();
            println!("ROOM {name} {how}: committed 2^{}, {} bits of data, {} pieces", layout.committed_vars(), layout.committed_data_bits(), layout.pieces());
            println!("SHAPE {name} {how}: {}", layout.tiling_shape().iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        }
    }
}
