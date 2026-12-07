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
//! * **Call/return balance (`ChannelCo` / `ChannelZkCo`):** every region has fuel cost `cost >= 1`
//!   and enforces `c_fuel_out <= c_fuel_in` on enabled child calls, giving a strict well-founded
//!   descent on `fuel_in in N` across the char-2 UFD multiplicative multiset channel (preventing
//!   cycles, return swaps, dropped calls, and phantom activations with zero Twist columns).
//! * **Write-once ADT arena (`SelfShoutCo` / `SelfShoutZkCo`):** immutable `(fst, snd)` cons cells
//!   and 256-bit hash records live in one committed write-once arena segment (`birth_idx == addr`),
//!   bridged to regions through a dedicated query channel with zero Twist columns.
//! * **Lazy Merkle state DAG (`KeccakSponge1BlockCo` + `SelfShoutCo`):** only the `O(visited)`
//!   hash compressions actually executed are committed and verified (transparent / Akita use
//!   `KeccakSponge1BlockCo`; hiding ZK mode verifies the identical Keccak-p sponge in a
//!   [`WordSystem`] via [`WordAndZkCo`]).
//! * **Total fuel & atomic revert ([`SemOutcome`]):** when `fuel_in < cost`, an activation takes
//!   the `OutOfFuel` branch cleanly and the `"entry"` settlement boundary enforces
//!   `settled_root = if outcome == Ok { post_root } else { pre_root }`.
//! * **Three opening backends:** transparent `BinPcs` (`SPO1` [`SlabOpening`]), compressed
//!   [`SlabAkitaProof`] (`dsig_compress::wrap`), and hiding [`ZkSlabProver`] (`SelfShoutZkCo` +
//!   `ChannelZkCo` + `WordAndZkCo`).

use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_compress::{SlabAkitaParams, SlabAkitaProof, SlabAkitaProver, SlabAkitaVerifier};
use dsig_field::keccak::{PI_SRC, RHO, RC, keccak_p, round as keccak_round};
use dsig_field::rng::XofRng;
use dsig_slab::channel::{ChannelCo, ChannelPort, ChannelProof, ChannelZkCo, ChannelZkProof};
use dsig_slab::intmul::{
    IntMulCo, IntMulInstance, IntMulMode, IntMulProof, IntMulZkCo, IntMulZkProof, mul_u64_to_u128,
};
use dsig_slab::keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeProof, State as KeccakState, Variant as KeccakVariant};
use dsig_slab::self_shout::{SelfShoutCo, SelfShoutProof, SelfShoutZkCo, SelfShoutZkProof};
use dsig_slab::shout::ShoutDigitBase;
use dsig_slab::wiring::{Wiring, WiringProof, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{
    BitAndEntry, RaggedRegionSpec, RaggedSimdWordAndCo, RaggedSimdWordAndProof, ShiftOp,
    SimdWordAndCo, SimdWordAndProof, WordAndCo, WordAndProof, WordAndZkCo, WordAndZkProof,
    WordLin, WordSystem,
};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::{Layout, SegId, SlabOpening, SlabProver, SlabVerifier};

use crate::bundle::{INTMUL_OFF_A, INTMUL_OFF_B, INTMUL_OFF_C, WordMulBinding};
use crate::simd_jit::CompiledWordWitness;

const PROTOCOL_BINPCS: &[u8] = b"panzk-zkvm/sem-vm/binpcs/v2";
const PROTOCOL_AKITA: &[u8] = b"panzk-zkvm/sem-vm/akita/v2";
const PROTOCOL_ZK: &[u8] = b"panzk-zkvm/sem-vm/zk/v2";
const PROTOCOL_ZK_OBLIVIOUS: &[u8] = b"panzk-zkvm/sem-vm/zk-oblivious/v2";

/// Canonical magic for serialized transparent `BinPcs` [`SemVmBinPcsProof`].
pub const SEM_BINPCS_PROOF_MAGIC: [u8; 4] = *b"SVM2";
/// Canonical magic for serialized compressed [`SemVmAkitaProof`].
pub const SEM_AKITA_PROOF_MAGIC: [u8; 4] = *b"SVA2";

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
// WordSystem 64-bit arithmetic, tiling, and ZK Keccak-p sponge builders
// ------------------------------------------------------------------------------------------------

fn shift_lin_id(lin: &WordLin, shift: ShiftOp) -> WordLin {
    let mut terms = Vec::with_capacity(lin.terms.len());
    for &(w, op) in &lin.terms {
        assert_eq!(op, ShiftOp::Id, "shift_lin_id expects unshifted WordLin");
        terms.push((w, shift));
    }
    WordLin { terms, constant: shift.apply(lin.constant) }
}

/// Single-row 64-bit wrapping addition `sum = x + y + carry_in` (0 extra carry words).
fn add64_entry(x: &WordLin, y: &WordLin, sum_word: usize, carry_in: bool) -> BitAndEntry {
    let s = WordLin::word(sum_word);
    let xy = x.xor_with(y);
    let xys = xy.xor_with(&s);
    let cin = WordLin::from_const(u64::from(carry_in));
    BitAndEntry {
        a: shift_lin_id(&y.xor_with(&s), ShiftOp::Sll(1)),
        b: shift_lin_id(&x.xor_with(&s), ShiftOp::Sll(1)),
        c: xys.xor_with(&cin).xor_with(&shift_lin_id(&xys, ShiftOp::Sll(1))),
    }
}

/// Single-row unsigned borrow extraction from `diff = x - y = x + !y + 1`:
/// * `mask = true`: sets `dst = if x < y { u64::MAX } else { 0 }` via `Sar(63)`
/// * `mask = false`: sets `dst = if x < y { 1 } else { 0 }` via `Srl(63)`
fn sub64_borrow_entry(x: &WordLin, y: &WordLin, diff_word: usize, dst_word: usize, mask: bool) -> BitAndEntry {
    let ny = y.xor_with(&WordLin::from_const(!0u64));
    let d = WordLin::word(diff_word);
    let sh = if mask { ShiftOp::Sar(63) } else { ShiftOp::Srl(63) };
    let flip = if mask { !0u64 } else { 1u64 };
    BitAndEntry {
        a: shift_lin_id(&ny.xor_with(&d), sh),
        b: shift_lin_id(&x.xor_with(&d), sh),
        c: WordLin::word(dst_word)
            .xor_with(&shift_lin_id(&x.xor_with(&ny).xor_with(&d), sh))
            .xor_with(&WordLin::from_const(flip)),
    }
}

/// Replicate a single-lane [`WordSystem`] across `2^lane_vars` lanes at stride
/// `1 << sys.transparent_word_vars()` for hiding [`WordAndZkCo`] proofs while preserving the
/// exact [`SimdWordAndCo`] bit layout for [`ChannelPort`].
fn tile_word_system(sys: &WordSystem, lane_vars: usize) -> WordSystem {
    let wv = sys.transparent_word_vars();
    let lane_stride = 1usize << wv;
    let num_lanes = 1usize << lane_vars;
    let total_words = num_lanes.checked_mul(lane_stride).expect("tiled word count fits usize");
    let m = sys.num_rows();
    let mut out = WordSystem::with_capacity(
        total_words,
        num_lanes.checked_mul(m).expect("tiled rows fit usize"),
        num_lanes.checked_mul(sys.num_terms()).expect("tiled terms fit usize"),
    );
    for l in 0..num_lanes {
        let off = u32::try_from(l.wrapping_mul(lane_stride)).expect("lane offset fits u32");
        for r in 0..m {
            for side in 0..3 {
                for &t in sys.row_terms(r, side) {
                    out.terms.push(dsig_slab::word_ops::PackedWordTerm {
                        word_idx: t.word_idx.wrapping_add(off),
                        op: t.op,
                    });
                }
                let next_off = u32::try_from(out.terms.len()).expect("tiled term count fits u32");
                out.row_offs.push(next_off);
            }
            out.consts.push(sys.consts[r]);
        }
    }
    out
}

/// Apply `rotate_left(r)` to a Keccak `theta` linear form whose terms only use `Id` or `Rotr64(63)`.
fn keccak_rotl_lin(lin: &WordLin, r: u32) -> WordLin {
    let r = r & 63;
    let mut terms = Vec::with_capacity(lin.terms.len());
    for &(w, op) in &lin.terms {
        let base_rotl: u32 = match op {
            ShiftOp::Id => 0,
            ShiftOp::Rotr64(63) => 1,
            other => panic!("unexpected Keccak theta ShiftOp {other:?}"),
        };
        let tot = (base_rotl + r) & 63;
        let next = if tot == 0 { ShiftOp::Id } else { ShiftOp::Rotr64(((64 - tot) & 63) as u8) };
        terms.push((w, next));
    }
    WordLin { terms, constant: lin.constant.rotate_left(r) }.xor_with(&WordLin::zero())
}

/// Word indices of input/output message and digest words inside a ZK Keccak [`WordSystem`].
struct KeccakZkLayout {
    sys: WordSystem,
    in_words: Vec<[usize; 8]>,
    out_words: Vec<[usize; 4]>,
}

/// Build an exact 64-byte 1-block Keccak-p sponge [`WordSystem`] for `instances` parallel hashes
/// (verifying both the padding/capacity AND every round of `Keccak-p[1600, rounds]`), used in
/// hiding [`ZkSlabProver`] mode via [`WordAndZkCo`].
fn build_keccak_zk_system(kind: HashSpongeKind, instances: usize) -> KeccakZkLayout {
    let rounds = kind.rounds();
    let words_per_inst = 25 * (rounds + 1);
    let mut sys = WordSystem::with_capacity(
        instances * words_per_inst,
        instances * (17 + 25 * rounds),
        instances * (17 + 25 * rounds * 34),
    );
    let mut in_words = Vec::with_capacity(instances);
    let mut out_words = Vec::with_capacity(instances);

    for inst in 0..instances {
        let base = inst * words_per_inst;
        let mut cur: [usize; 25] = core::array::from_fn(|k| base + k);
        in_words.push(core::array::from_fn(|k| cur[k]));

        // Pin words `8..25` to the exact 64-byte domain-separated padding + zero capacity.
        for lane in 8..25usize {
            let expected = match lane {
                8 => kind.domain_byte() as u64,
                16 => 1u64 << 63,
                _ => 0u64,
            };
            sys.push_lin(
                &WordLin::zero(),
                &WordLin::zero(),
                &WordLin::word(cur[lane]).xor_with(&WordLin::from_const(expected)),
            );
        }

        for r_idx in 0..rounds {
            let rc = RC[24 - rounds + r_idx];
            // Theta
            let c: [WordLin; 5] = core::array::from_fn(|x| {
                WordLin::word(cur[x])
                    .xor_with(&WordLin::word(cur[x + 5]))
                    .xor_with(&WordLin::word(cur[x + 10]))
                    .xor_with(&WordLin::word(cur[x + 15]))
                    .xor_with(&WordLin::word(cur[x + 20]))
            });
            let c_rot1: [WordLin; 5] = core::array::from_fn(|x| WordLin {
                terms: c[x].terms.iter().map(|&(w, _)| (w, ShiftOp::Rotr64(63))).collect(),
                constant: 0,
            });
            let d: [WordLin; 5] = core::array::from_fn(|x| c[(x + 4) % 5].xor_with(&c_rot1[(x + 1) % 5]));
            let theta: [WordLin; 25] = core::array::from_fn(|i| WordLin::word(cur[i]).xor_with(&d[i % 5]));

            // Rho + Pi
            let b: [WordLin; 25] = core::array::from_fn(|i| {
                let src = PI_SRC[i];
                keccak_rotl_lin(&theta[src], RHO[src])
            });

            // Chi + Iota (25 BitAnd rows)
            let next: [usize; 25] = core::array::from_fn(|k| base + (r_idx + 1) * 25 + k);
            for y in 0..5usize {
                for x in 0..5usize {
                    let i = x + 5 * y;
                    let i1 = ((x + 1) % 5) + 5 * y;
                    let i2 = ((x + 2) % 5) + 5 * y;
                    let iota = if i == 0 { rc } else { 0 };
                    sys.push_lin(
                        &b[i1].xor_with(&WordLin::from_const(!0u64)),
                        &b[i2],
                        &WordLin::word(next[i]).xor_with(&b[i]).xor_with(&WordLin::from_const(iota)),
                    );
                }
            }
            cur = next;
        }
        out_words.push([cur[0], cur[1], cur[2], cur[3]]);
    }

    KeccakZkLayout { sys, in_words, out_words }
}

fn fill_keccak_zk_witness(kind: HashSpongeKind, msgs: &[[u64; 8]]) -> Vec<u64> {
    let rounds = kind.rounds();
    let words_per_inst = 25 * (rounds + 1);
    let mut words = vec![0u64; msgs.len() * words_per_inst];
    for (inst, &msg) in msgs.iter().enumerate() {
        let base = inst * words_per_inst;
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

/// 1-row `WordSystem` enforcing `en ∈ {0, 1}` on word 0 for bridge segments (`arena_port`, `hash_port`).
fn build_port_bridge_system(word_count: usize) -> WordSystem {
    let mut sys = WordSystem::new(word_count);
    // `en & !1 == 0` forces `en ∈ {0, 1}`.
    sys.push_lin(&WordLin::word(0), &WordLin::from_const(!1u64), &WordLin::zero());
    sys
}

// ------------------------------------------------------------------------------------------------
// Region IR & Builder (`RegionBuilder` / `SemRegion` / `SemVmProgram`)
// ------------------------------------------------------------------------------------------------

/// Handle to a 64-bit word register inside a [`SemRegion`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WordId(pub usize);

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

/// Builder compiling straight-line 64-bit word ops, ADT arena ops, lazy Merkle hashes, and
/// conditional subcalls simultaneously into a flat CSR [`WordSystem`] and native executor.
pub struct RegionBuilder {
    region_id: u64,
    name: String,
    cost: u64,
    next_word: usize,
    entries: Vec<BitAndEntry>,
    oracle_words: Vec<usize>,
    subcalls: Vec<SubcallPort>,
    arena_reads: Vec<ArenaQueryPort>,
    hash_ops: Vec<HashOpPort>,
    muls: Vec<WordMulBinding>,
    body: Vec<BodyOp>,

    w_en: usize,
    w_region_id: usize,
    w_call_id: usize,
    w_arg0: usize,
    w_arg1: usize,
    w_fuel_in: usize,
    w_oof_self_mask: usize,
    cur_fuel: usize,
    cur_ok_bit: usize,
    cur_ok_mask: usize,
    cur_status: usize,
}

impl RegionBuilder {
    /// Start building region `region_id` with fuel cost `cost >= 1`.
    pub fn new(region_id: u64, name: impl Into<String>, cost: u64) -> Self {
        assert!(cost >= 1, "SemRegion fuel cost must be >= 1 for well-founded fuel descent");
        let mut b = Self {
            region_id,
            name: name.into(),
            cost,
            next_word: 0,
            entries: Vec::new(),
            oracle_words: Vec::new(),
            subcalls: Vec::new(),
            arena_reads: Vec::new(),
            hash_ops: Vec::new(),
            muls: Vec::new(),
            body: Vec::new(),
            w_en: 0,
            w_region_id: 0,
            w_call_id: 0,
            w_arg0: 0,
            w_arg1: 0,
            w_fuel_in: 0,
            w_oof_self_mask: 0,
            cur_fuel: 0,
            cur_ok_bit: 0,
            cur_ok_mask: 0,
            cur_status: 0,
        };

        // Allocate activation tuple words.
        b.w_en = b.alloc_word();
        b.w_call_id = b.alloc_word();
        b.w_arg0 = b.alloc_word();
        b.w_arg1 = b.alloc_word();
        b.w_fuel_in = b.alloc_word();
        b.w_region_id = b.alloc_word();

        // Constrain `en ∈ {0, 1}` and `region_id == self.region_id`.
        b.entries.push(BitAndEntry {
            a: WordLin::word(b.w_en),
            b: WordLin::from_const(!1u64),
            c: WordLin::zero(),
        });
        b.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(b.w_region_id).xor_with(&WordLin::from_const(region_id)),
        });

        // `en_mask = 0 - en` (`0` if `en == 0`, `!0` if `en == 1`).
        let en_mask = b.alloc_word();
        b.entries.push(add64_entry(
            &WordLin::zero(),
            &WordLin::word(b.w_en).xor_with(&WordLin::from_const(!0u64)),
            en_mask,
            true,
        ));

        // Fuel check: `fuel_after_self = fuel_in - cost`, `oof_self_mask = (fuel_in < cost ? !0 : 0)`.
        let fuel_after_self = b.alloc_word();
        let cost_lin = WordLin::from_const(cost);
        b.entries.push(add64_entry(
            &WordLin::word(b.w_fuel_in),
            &cost_lin.xor_with(&WordLin::from_const(!0u64)),
            fuel_after_self,
            true,
        ));
        let oof_self_mask = b.alloc_word();
        b.entries.push(sub64_borrow_entry(
            &WordLin::word(b.w_fuel_in),
            &cost_lin,
            fuel_after_self,
            oof_self_mask,
            true,
        ));

        // `exec_mask = en_mask & (!oof_self_mask)`, `exec_en = exec_mask & 1`.
        let exec_mask = b.alloc_word();
        b.entries.push(BitAndEntry {
            a: WordLin::word(en_mask),
            b: WordLin::word(oof_self_mask).xor_with(&WordLin::from_const(!0u64)),
            c: WordLin::word(exec_mask),
        });
        let exec_en = b.alloc_word();
        b.entries.push(BitAndEntry {
            a: WordLin::word(exec_mask),
            b: WordLin::from_const(1),
            c: WordLin::word(exec_en),
        });
        // `cur_status = oof_self_mask & 1` (`1 = OutOfFuel` if `fuel_in < cost`, else `0 = Ok`).
        let init_status = b.alloc_word();
        b.entries.push(BitAndEntry {
            a: WordLin::word(oof_self_mask),
            b: WordLin::from_const(1),
            c: WordLin::word(init_status),
        });

        b.w_oof_self_mask = oof_self_mask;
        b.cur_fuel = fuel_after_self;
        b.cur_ok_bit = exec_en;
        b.cur_ok_mask = exec_mask;
        b.cur_status = init_status;
        b
    }

    fn alloc_word(&mut self) -> usize {
        let id = self.next_word;
        self.next_word += 1;
        id
    }

    fn alloc_oracle(&mut self) -> usize {
        let id = self.alloc_word();
        self.oracle_words.push(id);
        id
    }

    pub fn arg0(&self) -> WordId {
        WordId(self.w_arg0)
    }

    pub fn arg1(&self) -> WordId {
        WordId(self.w_arg1)
    }

    pub fn fuel_in(&self) -> WordId {
        WordId(self.w_fuel_in)
    }

    pub fn call_id(&self) -> WordId {
        WordId(self.w_call_id)
    }

    pub fn cur_fuel(&self) -> WordId {
        WordId(self.cur_fuel)
    }

    pub fn cur_ok_bit(&self) -> WordId {
        WordId(self.cur_ok_bit)
    }

    pub fn cur_ok_mask(&self) -> WordId {
        WordId(self.cur_ok_mask)
    }

    pub fn const_u64(&mut self, val: u64) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(dst).xor_with(&WordLin::from_const(val)),
        });
        self.body.push(BodyOp::Const { dst, val });
        WordId(dst)
    }

    pub fn xor(&mut self, a: WordId, b: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(dst).xor_with(&WordLin::word(a.0)).xor_with(&WordLin::word(b.0)),
        });
        self.body.push(BodyOp::Xor { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    pub fn and(&mut self, a: WordId, b: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(a.0),
            b: WordLin::word(b.0),
            c: WordLin::word(dst),
        });
        self.body.push(BodyOp::And { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    pub fn or(&mut self, a: WordId, b: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(a.0).xor_with(&WordLin::from_const(!0u64)),
            b: WordLin::word(b.0).xor_with(&WordLin::from_const(!0u64)),
            c: WordLin::word(dst).xor_with(&WordLin::from_const(!0u64)),
        });
        self.body.push(BodyOp::Or { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    pub fn not(&mut self, a: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(dst).xor_with(&WordLin::word(a.0)).xor_with(&WordLin::from_const(!0u64)),
        });
        self.body.push(BodyOp::Not { dst, a: a.0 });
        WordId(dst)
    }

    pub fn shift(&mut self, a: WordId, op: ShiftOp) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(dst).xor_with(&WordLin::shifted(a.0, op)),
        });
        self.body.push(BodyOp::Shift { dst, a: a.0, op });
        WordId(dst)
    }

    pub fn shl(&mut self, a: WordId, s: u8) -> WordId {
        self.shift(a, ShiftOp::Sll(s))
    }

    pub fn shr(&mut self, a: WordId, s: u8) -> WordId {
        self.shift(a, ShiftOp::Srl(s))
    }

    pub fn sar(&mut self, a: WordId, s: u8) -> WordId {
        self.shift(a, ShiftOp::Sar(s))
    }

    pub fn rotr64(&mut self, a: WordId, s: u8) -> WordId {
        self.shift(a, ShiftOp::Rotr64(s))
    }

    pub fn add64(&mut self, a: WordId, b: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(add64_entry(&WordLin::word(a.0), &WordLin::word(b.0), dst, false));
        self.body.push(BodyOp::Add64 { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    pub fn add64_const(&mut self, a: WordId, k: u64) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(add64_entry(&WordLin::word(a.0), &WordLin::from_const(k), dst, false));
        self.body.push(BodyOp::Add64Const { dst, a: a.0, k });
        WordId(dst)
    }

    pub fn sub64(&mut self, a: WordId, b: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(a.0),
            &WordLin::word(b.0).xor_with(&WordLin::from_const(!0u64)),
            dst,
            true,
        ));
        self.body.push(BodyOp::Sub64 { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    pub fn sub64_const(&mut self, a: WordId, k: u64) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(a.0),
            &WordLin::from_const(!k),
            dst,
            true,
        ));
        self.body.push(BodyOp::Sub64Const { dst, a: a.0, k });
        WordId(dst)
    }

    /// Returns `u64::MAX` iff `a < b` (unsigned), else `0`.
    pub fn lt_u64_mask(&mut self, a: WordId, b: WordId) -> WordId {
        let diff = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(a.0),
            &WordLin::word(b.0).xor_with(&WordLin::from_const(!0u64)),
            diff,
            true,
        ));
        self.body.push(BodyOp::Sub64 { dst: diff, a: a.0, b: b.0 });
        let dst = self.alloc_word();
        self.entries.push(sub64_borrow_entry(&WordLin::word(a.0), &WordLin::word(b.0), diff, dst, true));
        self.body.push(BodyOp::LtMask { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    /// Returns `1` iff `a < b` (unsigned), else `0`.
    pub fn lt_u64_bit(&mut self, a: WordId, b: WordId) -> WordId {
        let diff = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(a.0),
            &WordLin::word(b.0).xor_with(&WordLin::from_const(!0u64)),
            diff,
            true,
        ));
        self.body.push(BodyOp::Sub64 { dst: diff, a: a.0, b: b.0 });
        let dst = self.alloc_word();
        self.entries.push(sub64_borrow_entry(&WordLin::word(a.0), &WordLin::word(b.0), diff, dst, false));
        self.body.push(BodyOp::LtBit { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    /// Returns `u64::MAX` iff `a == b`, else `0`.
    pub fn eq_u64_mask(&mut self, a: WordId, b: WordId) -> WordId {
        let xor_w = self.xor(a, b);
        let diff = self.sub64_const(xor_w, 1);
        let dst = self.alloc_word();
        self.entries.push(sub64_borrow_entry(
            &WordLin::word(xor_w.0),
            &WordLin::from_const(1),
            diff.0,
            dst,
            true,
        ));
        self.body.push(BodyOp::EqMask { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    /// Returns `1` iff `a == b`, else `0`.
    pub fn eq_u64_bit(&mut self, a: WordId, b: WordId) -> WordId {
        let xor_w = self.xor(a, b);
        let diff = self.sub64_const(xor_w, 1);
        let dst = self.alloc_word();
        self.entries.push(sub64_borrow_entry(
            &WordLin::word(xor_w.0),
            &WordLin::from_const(1),
            diff.0,
            dst,
            false,
        ));
        self.body.push(BodyOp::EqBit { dst, a: a.0, b: b.0 });
        WordId(dst)
    }

    /// Returns `u64::MAX` iff `a == 0`, else `0`.
    pub fn is_zero_mask(&mut self, a: WordId) -> WordId {
        let diff = self.sub64_const(a, 1);
        let dst = self.alloc_word();
        self.entries.push(sub64_borrow_entry(&WordLin::word(a.0), &WordLin::from_const(1), diff.0, dst, true));
        let z = self.const_u64(0);
        self.body.push(BodyOp::EqMask { dst, a: a.0, b: z.0 });
        WordId(dst)
    }

    /// Returns `1` iff `a == 0`, else `0`.
    pub fn is_zero_bit(&mut self, a: WordId) -> WordId {
        let diff = self.sub64_const(a, 1);
        let dst = self.alloc_word();
        self.entries.push(sub64_borrow_entry(&WordLin::word(a.0), &WordLin::from_const(1), diff.0, dst, false));
        let z = self.const_u64(0);
        self.body.push(BodyOp::EqBit { dst, a: a.0, b: z.0 });
        WordId(dst)
    }

    /// Returns `1` iff `a != 0`, else `0`.
    pub fn ne_zero_bit(&mut self, a: WordId) -> WordId {
        let z = self.is_zero_bit(a);
        let one = self.const_u64(1);
        self.xor(z, one)
    }

    /// Broadcast bit 0 of `bit` into a 64-bit mask (`0` or `u64::MAX`).
    pub fn bit0_to_mask(&mut self, bit: WordId) -> WordId {
        let one = self.const_u64(1);
        let b0 = self.and(bit, one);
        let dst = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::zero(),
            &WordLin::word(b0.0).xor_with(&WordLin::from_const(!0u64)),
            dst,
            true,
        ));
        self.body.push(BodyOp::Bit0ToMask { dst, bit: b0.0 });
        WordId(dst)
    }

    /// Bitwise mux: `(mask & when_true) | (!mask & when_false) = (mask & (t ^ f)) ^ f`.
    pub fn mux(&mut self, mask: WordId, when_true: WordId, when_false: WordId) -> WordId {
        let dst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(mask.0),
            b: WordLin::word(when_true.0).xor_with(&WordLin::word(when_false.0)),
            c: WordLin::word(dst).xor_with(&WordLin::word(when_false.0)),
        });
        self.body.push(BodyOp::Mux { dst, mask: mask.0, t: when_true.0, f: when_false.0 });
        WordId(dst)
    }

    /// Exact 64x64->128 unsigned integer multiplication verified by [`IntMulCo`] / [`IntMulZkCo`].
    pub fn mul64(&mut self, a: WordId, b: WordId) -> (WordId, WordId) {
        let lo = self.alloc_oracle();
        let hi = self.alloc_oracle();
        self.muls.push(WordMulBinding { a_word: a.0, b_word: b.0, lo_word: lo, hi_word: hi });
        self.body.push(BodyOp::Mul64 { lo, hi, a: a.0, b: b.0 });
        (WordId(lo), WordId(hi))
    }

    /// Transition to [`SemOutcome::Trap`] if the activation is still `Ok` and `(cond_bit & 1) == 1`.
    pub fn trap_if(&mut self, cond_bit: WordId) {
        let prev_ok_bit = self.cur_ok_bit;
        let prev_status = self.cur_status;
        let trap_en = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(prev_ok_bit),
            b: WordLin::word(cond_bit.0),
            c: WordLin::word(trap_en),
        });
        let trap_mask = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::zero(),
            &WordLin::word(trap_en).xor_with(&WordLin::from_const(!0u64)),
            trap_mask,
            true,
        ));
        let next_status = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(trap_mask),
            b: WordLin::from_const(SemOutcome::Trap as u64).xor_with(&WordLin::word(prev_status)),
            c: WordLin::word(next_status).xor_with(&WordLin::word(prev_status)),
        });
        let next_ok_bit = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(prev_ok_bit),
            b: WordLin::word(trap_en).xor_with(&WordLin::from_const(1)),
            c: WordLin::word(next_ok_bit),
        });
        let next_ok_mask = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::zero(),
            &WordLin::word(next_ok_bit).xor_with(&WordLin::from_const(!0u64)),
            next_ok_mask,
            true,
        ));
        self.body.push(BodyOp::TrapIf {
            cond_bit: cond_bit.0,
            prev_ok_bit,
            prev_status,
            trap_en,
            trap_mask,
            next_status,
            next_ok_bit,
            next_ok_mask,
        });
        self.cur_status = next_status;
        self.cur_ok_bit = next_ok_bit;
        self.cur_ok_mask = next_ok_mask;
    }

    fn emit_op_enable(&mut self, cond_bit: WordId) -> (usize, usize) {
        let op_en = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(self.cur_ok_bit),
            b: WordLin::word(cond_bit.0),
            c: WordLin::word(op_en),
        });
        let op_en_mask = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::zero(),
            &WordLin::word(op_en).xor_with(&WordLin::from_const(!0u64)),
            op_en_mask,
            true,
        ));
        (op_en, op_en_mask)
    }

    /// Allocate a write-once `(fst, snd)` cons cell in the ADT arena (`SelfShoutCo` / `SelfShoutZkCo`)
    /// when `cur_ok && (cond_bit & 1) == 1`. Returns the cell pointer `ptr` (`arena[2*ptr] == fst`,
    /// `arena[2*ptr + 1] == snd`).
    pub fn cons_alloc(&mut self, cond_bit: WordId, fst: WordId, snd: WordId) -> WordId {
        let ok_bit = self.cur_ok_bit;
        let (op_en, op_en_mask) = self.emit_op_enable(cond_bit);
        let ptr = self.alloc_oracle();
        // Prevent high-bit pointer aliasing (`ptr < 2^31` when enabled).
        self.entries.push(BitAndEntry {
            a: WordLin::shifted(ptr, ShiftOp::Srl(31)),
            b: WordLin::word(op_en_mask),
            c: WordLin::zero(),
        });
        let addr_fst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(addr_fst).xor_with(&WordLin::shifted(ptr, ShiftOp::Sll(1))),
        });
        let addr_snd = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(addr_snd)
                .xor_with(&WordLin::word(addr_fst))
                .xor_with(&WordLin::from_const(1)),
        });
        self.arena_reads.push(ArenaQueryPort { en_word: op_en, addr_word: addr_fst, val_word: fst.0 });
        self.arena_reads.push(ArenaQueryPort { en_word: op_en, addr_word: addr_snd, val_word: snd.0 });
        self.body.push(BodyOp::ConsAlloc {
            cond_bit: cond_bit.0,
            ok_bit,
            op_en,
            op_en_mask,
            fst: fst.0,
            snd: snd.0,
            ptr,
            addr_fst,
            addr_snd,
        });
        WordId(ptr)
    }

    /// Read a write-once `(fst, snd)` cons cell from the ADT arena (`SelfShoutCo` / `SelfShoutZkCo`).
    pub fn cons_read(&mut self, cond_bit: WordId, ptr: WordId) -> (WordId, WordId) {
        let ok_bit = self.cur_ok_bit;
        let (op_en, op_en_mask) = self.emit_op_enable(cond_bit);
        self.entries.push(BitAndEntry {
            a: WordLin::shifted(ptr.0, ShiftOp::Srl(31)),
            b: WordLin::word(op_en_mask),
            c: WordLin::zero(),
        });
        let addr_fst = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(addr_fst).xor_with(&WordLin::shifted(ptr.0, ShiftOp::Sll(1))),
        });
        let addr_snd = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(addr_snd)
                .xor_with(&WordLin::word(addr_fst))
                .xor_with(&WordLin::from_const(1)),
        });
        let fst = self.alloc_oracle();
        let snd = self.alloc_oracle();
        self.arena_reads.push(ArenaQueryPort { en_word: op_en, addr_word: addr_fst, val_word: fst });
        self.arena_reads.push(ArenaQueryPort { en_word: op_en, addr_word: addr_snd, val_word: snd });
        self.body.push(BodyOp::ConsRead {
            cond_bit: cond_bit.0,
            ok_bit,
            op_en,
            op_en_mask,
            ptr: ptr.0,
            addr_fst,
            addr_snd,
            fst,
            snd,
        });
        (WordId(fst), WordId(snd))
    }

    /// Allocate a 256-bit hash record `[h0, h1, h2, h3]` as 2 adjacent cons cells (`arena[2*ptr..2*ptr+4]`).
    pub fn hash_alloc(&mut self, cond_bit: WordId, vals: [WordId; 4]) -> WordId {
        let ok_bit = self.cur_ok_bit;
        let (op_en, op_en_mask) = self.emit_op_enable(cond_bit);
        let ptr = self.alloc_oracle();
        self.entries.push(BitAndEntry {
            a: WordLin::shifted(ptr, ShiftOp::Srl(30)),
            b: WordLin::word(op_en_mask),
            c: WordLin::zero(),
        });
        let a0 = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a0).xor_with(&WordLin::shifted(ptr, ShiftOp::Sll(1))),
        });
        let a1 = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a1).xor_with(&WordLin::word(a0)).xor_with(&WordLin::from_const(1)),
        });
        let a2 = self.alloc_word();
        self.entries.push(add64_entry(&WordLin::word(a0), &WordLin::from_const(2), a2, false));
        let a3 = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a3).xor_with(&WordLin::word(a2)).xor_with(&WordLin::from_const(1)),
        });
        let addrs = [a0, a1, a2, a3];
        for i in 0..4 {
            self.arena_reads.push(ArenaQueryPort {
                en_word: op_en,
                addr_word: addrs[i],
                val_word: vals[i].0,
            });
        }
        self.body.push(BodyOp::HashAlloc {
            cond_bit: cond_bit.0,
            ok_bit,
            op_en,
            op_en_mask,
            vals: [vals[0].0, vals[1].0, vals[2].0, vals[3].0],
            ptr,
            addrs,
        });
        WordId(ptr)
    }

    /// Read a 256-bit hash record `[h0, h1, h2, h3]` from `arena[2*ptr..2*ptr+4]`.
    pub fn hash_read(&mut self, cond_bit: WordId, ptr: WordId) -> [WordId; 4] {
        let ok_bit = self.cur_ok_bit;
        let (op_en, op_en_mask) = self.emit_op_enable(cond_bit);
        self.entries.push(BitAndEntry {
            a: WordLin::shifted(ptr.0, ShiftOp::Srl(30)),
            b: WordLin::word(op_en_mask),
            c: WordLin::zero(),
        });
        let a0 = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a0).xor_with(&WordLin::shifted(ptr.0, ShiftOp::Sll(1))),
        });
        let a1 = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a1).xor_with(&WordLin::word(a0)).xor_with(&WordLin::from_const(1)),
        });
        let a2 = self.alloc_word();
        self.entries.push(add64_entry(&WordLin::word(a0), &WordLin::from_const(2), a2, false));
        let a3 = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a3).xor_with(&WordLin::word(a2)).xor_with(&WordLin::from_const(1)),
        });
        let addrs = [a0, a1, a2, a3];
        let vals = [self.alloc_oracle(), self.alloc_oracle(), self.alloc_oracle(), self.alloc_oracle()];
        for i in 0..4 {
            self.arena_reads.push(ArenaQueryPort {
                en_word: op_en,
                addr_word: addrs[i],
                val_word: vals[i],
            });
        }
        self.body.push(BodyOp::HashRead {
            cond_bit: cond_bit.0,
            ok_bit,
            op_en,
            op_en_mask,
            ptr: ptr.0,
            addrs,
            vals,
        });
        [WordId(vals[0]), WordId(vals[1]), WordId(vals[2]), WordId(vals[3])]
    }

    /// Raw single 64-bit word read from the write-once arena at `addr`.
    pub fn arena_read_word(&mut self, cond_bit: WordId, addr: WordId) -> WordId {
        let ok_bit = self.cur_ok_bit;
        let op_en = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(ok_bit),
            b: WordLin::word(cond_bit.0),
            c: WordLin::word(op_en),
        });
        let val = self.alloc_oracle();
        self.arena_reads.push(ArenaQueryPort { en_word: op_en, addr_word: addr.0, val_word: val });
        self.body.push(BodyOp::ArenaReadWord {
            cond_bit: cond_bit.0,
            ok_bit,
            op_en,
            addr: addr.0,
            val,
        });
        WordId(val)
    }

    /// Invoke a 1-block 64-byte sponge hash (`KeccakSponge1BlockCo` / ZK Keccak `WordSystem`) on
    /// `inputs[0..8]` when `cur_ok && (cond_bit & 1) == 1`, returning `[out0..out3]`.
    pub fn hash_64(&mut self, cond_bit: WordId, inputs: [WordId; 8]) -> [WordId; 4] {
        let ok_bit = self.cur_ok_bit;
        let op_en = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(ok_bit),
            b: WordLin::word(cond_bit.0),
            c: WordLin::word(op_en),
        });
        let outputs = [self.alloc_oracle(), self.alloc_oracle(), self.alloc_oracle(), self.alloc_oracle()];
        let in_raw = core::array::from_fn(|i| inputs[i].0);
        self.hash_ops.push(HashOpPort { en_word: op_en, in_words: in_raw, out_words: outputs });
        self.body.push(BodyOp::Hash64 {
            cond_bit: cond_bit.0,
            ok_bit,
            op_en,
            inputs: in_raw,
            outputs,
        });
        [WordId(outputs[0]), WordId(outputs[1]), WordId(outputs[2]), WordId(outputs[3])]
    }

    /// Emit a conditional dynamic subcall `Call(callee_id, arg0, arg1)` over `ChannelCo` / `ChannelZkCo`.
    ///
    /// Automatically enforces:
    /// * `call_en = cur_ok_bit & cond_bit` (disabled on `OutOfFuel` / `Trap` / inactive lanes);
    /// * `c_fuel_out <= cur_fuel` when `call_en == 1` (enforcing strict well-founded fuel descent);
    /// * fuel threading and `OutOfFuel` / `Trap` short-circuit propagation to subsequent ops.
    ///
    /// Returns `(child_ret0, child_status)`.
    pub fn call(
        &mut self,
        cond_bit: WordId,
        callee_id: WordId,
        arg0: WordId,
        arg1: WordId,
    ) -> (WordId, WordId) {
        let prev_ok_bit = self.cur_ok_bit;
        let prev_fuel = self.cur_fuel;
        let prev_status = self.cur_status;
        let (call_en, call_en_mask) = self.emit_op_enable(cond_bit);

        let child_call_id = self.alloc_oracle();
        let ret0 = self.alloc_oracle();
        let fuel_out = self.alloc_oracle();
        let status = self.alloc_oracle();

        // Enforce `fuel_out <= prev_fuel` whenever `call_en == 1` (strict fuel descent!).
        let f_diff = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(prev_fuel),
            &WordLin::word(fuel_out).xor_with(&WordLin::from_const(!0u64)),
            f_diff,
            true,
        ));
        let f_borrow = self.alloc_word();
        self.entries.push(sub64_borrow_entry(
            &WordLin::word(prev_fuel),
            &WordLin::word(fuel_out),
            f_diff,
            f_borrow,
            false,
        ));
        // Assert `f_borrow & call_en == 0`.
        self.entries.push(BitAndEntry {
            a: WordLin::word(f_borrow),
            b: WordLin::word(call_en),
            c: WordLin::zero(),
        });

        // `next_fuel = mux(call_en_mask, fuel_out, prev_fuel)`.
        let next_fuel = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(call_en_mask),
            b: WordLin::word(fuel_out).xor_with(&WordLin::word(prev_fuel)),
            c: WordLin::word(next_fuel).xor_with(&WordLin::word(prev_fuel)),
        });

        // `child_ok_mask = (status == 0 ? !0 : 0)`.
        let st_m1 = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(status),
            &WordLin::from_const(!1u64),
            st_m1,
            true,
        ));
        let child_ok_mask = self.alloc_word();
        self.entries.push(sub64_borrow_entry(
            &WordLin::word(status),
            &WordLin::from_const(1),
            st_m1,
            child_ok_mask,
            true,
        ));
        // `child_fail_mask = call_en_mask & (!child_ok_mask)`.
        let child_fail_mask = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(call_en_mask),
            b: WordLin::word(child_ok_mask).xor_with(&WordLin::from_const(!0u64)),
            c: WordLin::word(child_fail_mask),
        });
        // `next_status = mux(child_fail_mask, status, prev_status)`.
        let next_status = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(child_fail_mask),
            b: WordLin::word(status).xor_with(&WordLin::word(prev_status)),
            c: WordLin::word(next_status).xor_with(&WordLin::word(prev_status)),
        });
        // `next_ok_mask = cur_ok_mask & (!child_fail_mask)`, `next_ok_bit = next_ok_mask & 1`.
        let next_ok_mask = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(self.cur_ok_mask),
            b: WordLin::word(child_fail_mask).xor_with(&WordLin::from_const(!0u64)),
            c: WordLin::word(next_ok_mask),
        });
        let next_ok_bit = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(next_ok_mask),
            b: WordLin::from_const(1),
            c: WordLin::word(next_ok_bit),
        });

        self.subcalls.push(SubcallPort {
            en_word: call_en,
            callee_word: callee_id.0,
            call_id_word: child_call_id,
            arg0_word: arg0.0,
            arg1_word: arg1.0,
            fuel_in_word: prev_fuel,
            ret0_word: ret0,
            fuel_out_word: fuel_out,
            status_word: status,
        });
        self.body.push(BodyOp::Subcall {
            cond_bit: cond_bit.0,
            prev_ok_bit,
            prev_fuel,
            prev_status,
            call_en,
            call_en_mask,
            callee: callee_id.0,
            child_call_id,
            arg0: arg0.0,
            arg1: arg1.0,
            ret0,
            fuel_out,
            status,
            next_fuel,
            next_status,
            next_ok_bit,
            next_ok_mask,
        });

        self.cur_fuel = next_fuel;
        self.cur_status = next_status;
        self.cur_ok_bit = next_ok_bit;
        self.cur_ok_mask = next_ok_mask;
        (WordId(ret0), WordId(status))
    }

    /// Finalize the region returning `ret0` (zeroed automatically on `OutOfFuel` / `Trap`),
    /// compiling both the flat CSR [`WordSystem`] and its 1-pass SIMD witness schedule.
    pub fn finish(mut self, raw_ret0: WordId) -> Result<SemRegion, SemVmError> {
        let epilogue_cur_fuel = self.cur_fuel;
        let epilogue_cur_status = self.cur_status;
        let epilogue_oof_mask = self.w_oof_self_mask;

        // `final_status = cur_status`.
        let status_word = self.cur_status;
        // `final_fuel_out = mux(oof_self_mask, fuel_in, cur_fuel)`.
        let fuel_out_word = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(epilogue_oof_mask),
            b: WordLin::word(self.w_fuel_in).xor_with(&WordLin::word(epilogue_cur_fuel)),
            c: WordLin::word(fuel_out_word).xor_with(&WordLin::word(epilogue_cur_fuel)),
        });
        // `final_ok_mask = (final_status == 0 ? !0 : 0)`.
        let st_m1 = self.alloc_word();
        self.entries.push(add64_entry(
            &WordLin::word(status_word),
            &WordLin::from_const(!1u64),
            st_m1,
            true,
        ));
        let final_ok_mask = self.alloc_word();
        self.entries.push(sub64_borrow_entry(
            &WordLin::word(status_word),
            &WordLin::from_const(1),
            st_m1,
            final_ok_mask,
            true,
        ));
        // `ret0_word = raw_ret0 & final_ok_mask`.
        let ret0_word = self.alloc_word();
        self.entries.push(BitAndEntry {
            a: WordLin::word(raw_ret0.0),
            b: WordLin::word(final_ok_mask),
            c: WordLin::word(ret0_word),
        });

        let system = WordSystem::from_entries(self.next_word, self.entries);
        let mut jit_inputs = vec![self.w_en, self.w_call_id, self.w_arg0, self.w_arg1, self.w_fuel_in];
        jit_inputs.extend_from_slice(&self.oracle_words);
        let jit = CompiledWordWitness::compile(&system, &jit_inputs)
            .map_err(|e| SemVmError::InvalidProgram(format!("region '{}' SIMD JIT compile failed: {e:?}", self.name)))?;

        // Build an exact `en = 0` padding template (`mul64` outputs computed honestly for zero inputs!).
        let pad_jit_inputs = compute_padding_lane_inputs(
            &system,
            &jit,
            &jit_inputs,
            &self.body,
            self.region_id,
            self.cost,
            self.w_en,
            self.w_region_id,
            self.w_call_id,
            self.w_arg0,
            self.w_arg1,
            self.w_fuel_in,
        )?;

        Ok(SemRegion {
            region_id: self.region_id,
            name: self.name,
            cost: self.cost,
            system,
            jit,
            en_word: self.w_en,
            region_id_word: self.w_region_id,
            call_id_word: self.w_call_id,
            arg0_word: self.w_arg0,
            arg1_word: self.w_arg1,
            fuel_in_word: self.w_fuel_in,
            ret0_word,
            fuel_out_word,
            status_word,
            subcalls: self.subcalls,
            arena_reads: self.arena_reads,
            hash_ops: self.hash_ops,
            muls: self.muls,
            jit_inputs,
            body: self.body,
            pad_jit_inputs,
            epilogue_raw_ret0: raw_ret0.0,
            epilogue_cur_fuel,
            epilogue_cur_status,
            epilogue_oof_mask,
        })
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

fn build_entry_system(root_mode: StateRootMode, oblivious: bool) -> EntrySystem {
    let mut next = 0usize;
    let mut alloc = || {
        let id = next;
        next += 1;
        id
    };
    let mut entries = Vec::new();

    let w_en = alloc();
    let w_region = alloc();
    let w_call_id = alloc();
    let w_arg0 = alloc();
    let w_arg1 = alloc();
    let w_fuel_in = alloc();
    let w_ret0 = alloc();
    let w_fuel_out = alloc();
    let w_status = alloc();
    let w_pre_root = [alloc(), alloc(), alloc(), alloc()];
    let w_post_root = [alloc(), alloc(), alloc(), alloc()];
    let w_settled_root = [alloc(), alloc(), alloc(), alloc()];
    let w_fuel_envelope = if oblivious { Some(alloc()) } else { None };

    // `is_ok_mask = (status == 0 ? !0 : 0)`.
    let st_m1 = alloc();
    entries.push(add64_entry(&WordLin::word(w_status), &WordLin::from_const(!1u64), st_m1, true));
    let is_ok_mask = alloc();
    entries.push(sub64_borrow_entry(&WordLin::word(w_status), &WordLin::from_const(1), st_m1, is_ok_mask, true));
    let is_ok_bit = alloc();
    entries.push(BitAndEntry {
        a: WordLin::word(is_ok_mask),
        b: WordLin::from_const(1),
        c: WordLin::word(is_ok_bit),
    });

    // Enforce `status < 3` (valid `SemOutcome ∈ {0, 1, 2}`).
    let st_m3 = alloc();
    entries.push(add64_entry(&WordLin::word(w_status), &WordLin::from_const(!3u64), st_m3, true));
    let lt3_bit = alloc();
    entries.push(sub64_borrow_entry(&WordLin::word(w_status), &WordLin::from_const(3), st_m3, lt3_bit, false));
    entries.push(BitAndEntry {
        a: WordLin::zero(),
        b: WordLin::zero(),
        c: WordLin::word(lt3_bit).xor_with(&WordLin::from_const(1)),
    });

    // Bind `post_root` according to `root_mode`.
    let mut arena_reads = Vec::new();
    match root_mode {
        StateRootMode::RetWord => {
            entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(w_post_root[0]).xor_with(&WordLin::word(w_ret0)),
            });
            for j in 1..4 {
                entries.push(BitAndEntry {
                    a: WordLin::zero(),
                    b: WordLin::zero(),
                    c: WordLin::word(w_post_root[j]),
                });
            }
        }
        StateRootMode::ArenaHashPtr => {
            // Prevent aliasing on `ret0` when `is_ok`.
            entries.push(BitAndEntry {
                a: WordLin::shifted(w_ret0, ShiftOp::Srl(30)),
                b: WordLin::word(is_ok_mask),
                c: WordLin::zero(),
            });
            let a0 = alloc();
            entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(a0).xor_with(&WordLin::shifted(w_ret0, ShiftOp::Sll(1))),
            });
            let a1 = alloc();
            entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(a1).xor_with(&WordLin::word(a0)).xor_with(&WordLin::from_const(1)),
            });
            let a2 = alloc();
            entries.push(add64_entry(&WordLin::word(a0), &WordLin::from_const(2), a2, false));
            let a3 = alloc();
            entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(a3).xor_with(&WordLin::word(a2)).xor_with(&WordLin::from_const(1)),
            });
            for (addr_w, post_w) in [a0, a1, a2, a3].into_iter().zip(w_post_root) {
                arena_reads.push(ArenaQueryPort {
                    en_word: is_ok_bit,
                    addr_word: addr_w,
                    val_word: post_w,
                });
            }
        }
    }

    // Atomic state revert: `settled_root[j] = mux(is_ok_mask, post_root[j], pre_root[j])`.
    for j in 0..4 {
        entries.push(BitAndEntry {
            a: WordLin::word(is_ok_mask),
            b: WordLin::word(w_post_root[j]).xor_with(&WordLin::word(w_pre_root[j])),
            c: WordLin::word(w_settled_root[j]).xor_with(&WordLin::word(w_pre_root[j])),
        });
    }

    // In oblivious ZK mode, `w_fuel_out` remains private in the witness (still bound to the root
    // execution via `EXEC_CHAN`), and we prove in ZK that
    //   `0 <= w_fuel_out <= w_fuel_in`  and  `actual_fuel_spent = w_fuel_in - w_fuel_out <= w_fuel_envelope`
    // over exact unsigned 64-bit arithmetic (zero wraparound).
    if let Some(w_env) = w_fuel_envelope {
        let w_fuel_spent = alloc();
        entries.push(add64_entry(
            &WordLin::word(w_fuel_in),
            &WordLin::word(w_fuel_out).xor_with(&WordLin::from_const(!0u64)),
            w_fuel_spent,
            true,
        ));
        let w_borrow_in = alloc();
        entries.push(sub64_borrow_entry(
            &WordLin::word(w_fuel_in),
            &WordLin::word(w_fuel_out),
            w_fuel_spent,
            w_borrow_in,
            false,
        ));
        entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w_borrow_in),
        });

        let w_slack = alloc();
        entries.push(add64_entry(
            &WordLin::word(w_env),
            &WordLin::word(w_fuel_spent).xor_with(&WordLin::from_const(!0u64)),
            w_slack,
            true,
        ));
        let w_borrow_env = alloc();
        entries.push(sub64_borrow_entry(
            &WordLin::word(w_env),
            &WordLin::word(w_fuel_spent),
            w_slack,
            w_borrow_env,
            false,
        ));
        entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w_borrow_env),
        });
    }

    let sys = WordSystem::from_entries(next, entries);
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
    /// `2^log_k` committed 64-bit arena words (`log_k >= 2`, even, `Base4` SelfShout).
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
/// Untaken branch arms and unused loop iterations pad with `en = 0` (`pad_jit_inputs`), so
/// [`ChannelZkCo::new_oblivious`] evaluates every disabled row to multiplicative factor `1` inside
/// fixed-depth segments without revealing branch choices or loop trip counts.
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

        // Preamble words (matches `RegionBuilder::new` word-for-word).
        let oof_self = fuel_in < region.cost;
        let oof_mask = if oof_self { !0u64 } else { 0u64 };
        let fuel_after_self = fuel_in.wrapping_sub(region.cost);
        let init_ok_mask = !oof_mask;
        let init_ok_bit = u64::from(!oof_self);
        let init_status = u64::from(oof_self);

        // Set preamble derived slots used by `BodyOp`s.
        words[region.epilogue_oof_mask] = oof_mask;
        // Locate initial `cur_fuel`, `cur_ok_bit`, `cur_ok_mask`, `cur_status` (words 7..12 of RegionBuilder::new).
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

        let arena = if exec.arena_queries.is_empty() {
            None
        } else {
            let mut log_k = exec.arena_words.len().max(4).next_power_of_two().trailing_zeros() as usize;
            if !log_k.is_multiple_of(2) {
                log_k += 1;
            }
            let log_n = exec.arena_queries.len().max(2).next_power_of_two().trailing_zeros() as usize;
            Some(ArenaShape { log_k, log_n })
        };

        let hash_log_instances = if exec.hash_ops.is_empty() {
            None
        } else {
            Some(exec.hash_ops.len().next_power_of_two().trailing_zeros() as usize)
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
        let entry = build_entry_system(self.root_mode, false);
        let mut specs: Vec<(String, usize)> = vec![("entry".into(), WordAndCo::segment_vars(&entry.sys))];
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                specs.push((format!("r{k}"), SimdWordAndCo::segment_vars(&self.regions[k].system, lv)));
            }
        }
        if let Some(a) = shape.arena {
            specs.push(("arena".into(), SelfShoutCo::arena_vars(a.log_k, 6)));
            specs.push(("arena_q".into(), SelfShoutCo::query_vars(a.log_k, a.log_n, 6, ShoutDigitBase::Base4)));
            let ap_sys = build_port_bridge_system(3);
            specs.push(("arena_p".into(), SimdWordAndCo::segment_vars(&ap_sys, a.log_n)));
        }
        if let Some(lh) = shape.hash_log_instances {
            specs.push(("keccak".into(), KeccakCo::vars(1usize << lh)));
            let hp_sys = build_port_bridge_system(13);
            specs.push(("hash_p".into(), SimdWordAndCo::segment_vars(&hp_sys, lh)));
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
        let entry = build_entry_system(self.root_mode, oblivious);
        let mut specs: Vec<(String, usize)> = vec![("entry".into(), entry.sys.segment_vars())];
        let mut tiled_regions: Vec<Option<WordSystem>> = Vec::with_capacity(self.regions.len());
        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            if let Some(lv) = *opt_lv {
                let tiled = tile_word_system(&self.regions[k].system, lv);
                specs.push((format!("r{k}"), tiled.segment_vars()));
                tiled_regions.push(Some(tiled));
            } else {
                tiled_regions.push(None);
            }
        }
        let arena_port_tiled = if let Some(a) = shape.arena {
            specs.push(("arena".into(), SelfShoutZkCo::arena_vars(a.log_k, 6)));
            specs.push(("arena_q".into(), SelfShoutZkCo::query_vars(a.log_k, a.log_n, 6, ShoutDigitBase::Base4)));
            let ap_tiled = tile_word_system(&build_port_bridge_system(3), a.log_n);
            specs.push(("arena_p".into(), ap_tiled.segment_vars()));
            Some(ap_tiled)
        } else {
            None
        };
        let (keccak_zk, hash_port_tiled) = if let Some(lh) = shape.hash_log_instances {
            let kz = build_keccak_zk_system(self.hash_kind, 1usize << lh);
            specs.push(("keccak".into(), kz.sys.segment_vars()));
            let hp_tiled = tile_word_system(&build_port_bridge_system(13), lh);
            specs.push(("hash_p".into(), hp_tiled.segment_vars()));
            (Some(kz), Some(hp_tiled))
        } else {
            (None, None)
        };
        if let Some(lm) = shape.intmul_log_n {
            specs.push(("intmul".into(), IntMulMode::General { log_n: lm }.segment_vars()));
        }
        let refs: Vec<(&str, usize)> = specs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&refs).map_err(|e| SemVmError::Layout(format!("{e:?}")))?;
        Ok(ZkPlan {
            entry,
            tiled_regions,
            arena_port_tiled,
            keccak_zk,
            hash_port_tiled,
            layout,
        })
    }

    /// Build the `(exec_chan_ports, arena_chan_ports, hash_chan_ports)` shared identically between
    /// transparent [`ChannelCo`] and hiding [`ChannelZkCo`].
    #[allow(clippy::type_complexity)]
    fn build_channel_ports(
        &self,
        layout: &Layout,
        entry: &EntrySystem,
        shape: &SemTraceShape,
    ) -> Result<
        (
            (Vec<ChannelPort>, Vec<ChannelPort>),
            Option<(Vec<ChannelPort>, Vec<ChannelPort>)>,
            Option<(Vec<ChannelPort>, Vec<ChannelPort>)>,
        ),
        SemVmError,
    > {
        let map_e = |e| SemVmError::Layout(format!("channel port: {e:?}"));
        let entry_seg = layout.id("entry").ok_or_else(|| SemVmError::Layout("missing entry seg".into()))?;
        let entry_wv = entry.sys.transparent_word_vars();

        // 1. EXEC_CHAN: 8-word tuple `(region_id, call_id, arg0, arg1, fuel_in, ret0, fuel_out, status)`.
        let mut exec_emit = vec![ChannelPort::from_word_layout(
            entry_seg,
            1,
            entry_wv,
            entry.w_en,
            0,
            &[
                entry.w_region,
                entry.w_call_id,
                entry.w_arg0,
                entry.w_arg1,
                entry.w_fuel_in,
                entry.w_ret0,
                entry.w_fuel_out,
                entry.w_status,
            ],
        )
        .map_err(map_e)?];
        let mut exec_recv = Vec::new();

        // 2. ARENA_QUERY_CHAN: 2-word tuple `(addr, val)`.
        let mut arena_emit = Vec::new();
        for ar in &entry.arena_reads {
            arena_emit.push(
                ChannelPort::from_word_layout(entry_seg, 1, entry_wv, ar.en_word, 0, &[ar.addr_word, ar.val_word])
                    .map_err(map_e)?,
            );
        }

        // 3. HASH_CHAN: 12-word tuple `(in0..in7, out0..out3)`.
        let mut hash_emit = Vec::new();

        for (k, opt_lv) in shape.region_lane_vars.iter().enumerate() {
            let Some(lv) = *opt_lv else { continue };
            let region = &self.regions[k];
            let seg = layout
                .id(&format!("r{k}"))
                .ok_or_else(|| SemVmError::Layout(format!("missing r{k} seg")))?;
            let num_lanes = 1usize << lv;
            let wv = region.system.transparent_word_vars();

            exec_recv.push(
                ChannelPort::from_word_layout(
                    seg,
                    num_lanes,
                    wv,
                    region.en_word,
                    0,
                    &[
                        region.region_id_word,
                        region.call_id_word,
                        region.arg0_word,
                        region.arg1_word,
                        region.fuel_in_word,
                        region.ret0_word,
                        region.fuel_out_word,
                        region.status_word,
                    ],
                )
                .map_err(map_e)?,
            );

            for sc in &region.subcalls {
                exec_emit.push(
                    ChannelPort::from_word_layout(
                        seg,
                        num_lanes,
                        wv,
                        sc.en_word,
                        0,
                        &[
                            sc.callee_word,
                            sc.call_id_word,
                            sc.arg0_word,
                            sc.arg1_word,
                            sc.fuel_in_word,
                            sc.ret0_word,
                            sc.fuel_out_word,
                            sc.status_word,
                        ],
                    )
                    .map_err(map_e)?,
                );
            }

            for ar in &region.arena_reads {
                arena_emit.push(
                    ChannelPort::from_word_layout(
                        seg,
                        num_lanes,
                        wv,
                        ar.en_word,
                        0,
                        &[ar.addr_word, ar.val_word],
                    )
                    .map_err(map_e)?,
                );
            }

            for ho in &region.hash_ops {
                let mut tuple = [0usize; 12];
                tuple[..8].copy_from_slice(&ho.in_words);
                tuple[8..12].copy_from_slice(&ho.out_words);
                hash_emit.push(
                    ChannelPort::from_word_layout(seg, num_lanes, wv, ho.en_word, 0, &tuple).map_err(map_e)?,
                );
            }
        }

        let arena_chan = if shape.arena.is_some() || !arena_emit.is_empty() {
            let mut arena_recv = Vec::new();
            if let Some(a) = shape.arena {
                let ap_seg = layout.id("arena_p").ok_or_else(|| SemVmError::Layout("missing arena_p".into()))?;
                arena_recv.push(
                    ChannelPort::from_word_layout(ap_seg, 1usize << a.log_n, 2, 0, 0, &[1, 2]).map_err(map_e)?,
                );
            }
            Some((arena_emit, arena_recv))
        } else {
            None
        };

        let hash_chan = if shape.hash_log_instances.is_some() || !hash_emit.is_empty() {
            let mut hash_recv = Vec::new();
            if let Some(lh) = shape.hash_log_instances {
                let hp_seg = layout.id("hash_p").ok_or_else(|| SemVmError::Layout("missing hash_p".into()))?;
                hash_recv.push(
                    ChannelPort::from_word_layout(
                        hp_seg,
                        1usize << lh,
                        4,
                        0,
                        0,
                        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
                    )
                    .map_err(map_e)?,
                );
            }
            Some((hash_emit, hash_recv))
        } else {
            None
        };

        Ok(((exec_emit, exec_recv), arena_chan, hash_chan))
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

        if let Some(a) = shape.arena {
            let shout = SelfShoutCo::new(layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Layout(format!("shout: {e:?}")))?;
            let ap_sys = build_port_bridge_system(3);
            let ap_co = SimdWordAndCo::new(layout, "arena_p", &ap_sys, a.log_n)
                .map_err(|e| SemVmError::Layout(format!("arena_p: {e:?}")))?;
            for i in 0..(1usize << a.log_n) {
                for b in 0..a.log_k {
                    w.equal(ap_co.bit_position(layout, i, 1, b), shout.addr_bit_position(layout, i, b));
                }
                w.fix_word(ap_co.bit_position(layout, i, 1, a.log_k), 0, 64 - a.log_k);
                w.equal_run(ap_co.bit_position(layout, i, 2, 0), shout.val_bit_position(layout, i, 0), 64);
            }
        }

        if let Some(lh) = shape.hash_log_instances {
            let instances = 1usize << lh;
            let kseg = layout.id("keccak").ok_or_else(|| SemVmError::Layout("missing keccak".into()))?;
            let keccak = KeccakSponge1BlockCo::new(
                self.hash_kind.variant(),
                kseg,
                instances,
                64,
                self.hash_kind.domain_byte(),
            )
            .map_err(|e| SemVmError::Layout(format!("keccak: {e:?}")))?;
            let hp_sys = build_port_bridge_system(13);
            let hp_co = SimdWordAndCo::new(layout, "hash_p", &hp_sys, lh)
                .map_err(|e| SemVmError::Layout(format!("hash_p: {e:?}")))?;
            for i in 0..instances {
                for j in 0..8 {
                    w.equal_run(
                        hp_co.bit_position(layout, i, 1 + j, 0),
                        keccak.bit_position(layout, i, j * 64, false),
                        64,
                    );
                }
                for j in 0..4 {
                    w.equal_run(
                        hp_co.bit_position(layout, i, 9 + j, 0),
                        keccak.bit_position(layout, i, j * 64, true),
                        64,
                    );
                }
            }
        }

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

        if let (Some(a), Some(ap_sys)) = (shape.arena, &plan.arena_port_tiled) {
            let shout = SelfShoutZkCo::new(layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Layout(format!("shout zk: {e:?}")))?;
            let ap_co = WordAndZkCo::new(layout, "arena_p", ap_sys)
                .map_err(|e| SemVmError::Layout(format!("arena_p zk: {e:?}")))?;
            for i in 0..(1usize << a.log_n) {
                let base_w = i << 2;
                for b in 0..a.log_k {
                    w.equal(ap_co.bit_position(layout, base_w + 1, b), shout.addr_bit_position(layout, i, b));
                }
                w.fix_word(ap_co.bit_position(layout, base_w + 1, a.log_k), 0, 64 - a.log_k);
                w.equal_run(ap_co.bit_position(layout, base_w + 2, 0), shout.val_bit_position(layout, i, 0), 64);
            }
        }

        if let (Some(lh), Some(kz), Some(hp_sys)) = (shape.hash_log_instances, &plan.keccak_zk, &plan.hash_port_tiled) {
            let instances = 1usize << lh;
            let k_co = WordAndZkCo::new(layout, "keccak", &kz.sys)
                .map_err(|e| SemVmError::Layout(format!("keccak zk: {e:?}")))?;
            let hp_co = WordAndZkCo::new(layout, "hash_p", hp_sys)
                .map_err(|e| SemVmError::Layout(format!("hash_p zk: {e:?}")))?;
            for i in 0..instances {
                let base_w = i << 4;
                for j in 0..8 {
                    w.equal_run(
                        hp_co.bit_position(layout, base_w + 1 + j, 0),
                        k_co.bit_position(layout, kz.in_words[i][j], 0),
                        64,
                    );
                }
                for j in 0..4 {
                    w.equal_run(
                        hp_co.bit_position(layout, base_w + 9 + j, 0),
                        k_co.bit_position(layout, kz.out_words[i][j], 0),
                        64,
                    );
                }
            }
        }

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
        let entry = build_entry_system(self.root_mode, false);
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

        // 3. Write-once ADT arena (`SelfShoutCo`) + `arena_p`.
        if let Some(a) = shape.arena {
            let shout = SelfShoutCo::new(&layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Prove(format!("shout: {e:?}")))?;
            let mut padded_arena = exec.arena_words.clone();
            padded_arena.resize(1usize << a.log_k, 0);
            shout.fill_arena(&layout, &padded_arena, &mut words);

            let n_q = 1usize << a.log_n;
            let mut padded_q = exec.arena_queries.clone();
            padded_q.resize(n_q, (0, padded_arena[0]));
            shout.fill_queries(&layout, &padded_q, &mut words);

            let ap_sys = build_port_bridge_system(3);
            let ap_co = SimdWordAndCo::new(&layout, "arena_p", &ap_sys, a.log_n)
                .map_err(|e| SemVmError::Prove(format!("arena_p: {e:?}")))?;
            let ap_lanes: Vec<[u64; 3]> = (0..n_q)
                .map(|i| {
                    let en = u64::from(i < exec.arena_queries.len());
                    [en, padded_q[i].0 as u64, padded_q[i].1]
                })
                .collect();
            ap_co.fill(&layout, &ap_lanes, &mut words);
        }

        // 4. Lazy Merkle sponge (`KeccakSponge1BlockCo`) + `hash_p`.
        if let Some(lh) = shape.hash_log_instances {
            let instances = 1usize << lh;
            let kseg = layout.id("keccak").expect("keccak seg");
            let keccak = KeccakSponge1BlockCo::new(
                self.hash_kind.variant(),
                kseg,
                instances,
                64,
                self.hash_kind.domain_byte(),
            )
            .map_err(|e| SemVmError::Prove(format!("keccak: {e:?}")))?;
            let zero_out = self.hash_kind.hash64([0u64; 8]);
            let mut msgs: Vec<Vec<u8>> = Vec::with_capacity(instances);
            let mut hp_lanes: Vec<[u64; 13]> = Vec::with_capacity(instances);
            for i in 0..instances {
                let (en, ins, outs) = if i < exec.hash_ops.len() {
                    (1u64, exec.hash_ops[i].0, exec.hash_ops[i].1)
                } else {
                    (0u64, [0u64; 8], zero_out)
                };
                msgs.push(HashSpongeKind::pack_msg_bytes(ins));
                let mut lane = [0u64; 13];
                lane[0] = en;
                lane[1..9].copy_from_slice(&ins);
                lane[9..13].copy_from_slice(&outs);
                hp_lanes.push(lane);
            }
            keccak.fill(&layout, &msgs, &mut words);
            let hp_sys = build_port_bridge_system(13);
            let hp_co = SimdWordAndCo::new(&layout, "hash_p", &hp_sys, lh)
                .map_err(|e| SemVmError::Prove(format!("hash_p: {e:?}")))?;
            hp_co.fill(&layout, &hp_lanes, &mut words);
        }

        // 5. Optional `IntMulCo`.
        if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Prove(format!("intmul: {e:?}")))?;
            mul_instances.resize(1usize << lm, IntMulInstance::from_u64(0, 0));
            mul_co.fill(&layout, &mul_instances, &mut words);
        }

        Ok(SemPlainTable { shape, layout, words })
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
        let entry = build_entry_system(self.root_mode, false);
        let layout = assembled.layout;
        let shape = assembled.shape;
        let entry_co = WordAndCo::new(&layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Prove(format!("entry co: {e:?}")))?;
        let ((ee, er), arena_ports, hash_ports) = self.build_channel_ports(&layout, &entry, &shape)?;
        let exec_chan = ChannelCo::new(ee, er).map_err(|e| SemVmError::Prove(format!("exec chan: {e:?}")))?;
        let arena_chan = arena_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Prove(format!("arena chan: {e:?}")))?;
        let hash_chan = hash_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Prove(format!("hash chan: {e:?}")))?;
        let wiring = self.build_plain_wiring(&layout, &entry, stmt, &shape)?;

        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let stmt_bytes = self.statement_bytes(stmt, &shape);
        let mut sp = SlabProver::commit(layout.clone(), assembled.words, target, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Prove(format!("commit: {e:?}")))?;

        let entry_proof = sp.run(&entry_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("entry: {e:?}")))?;
        let regions_co = self.build_ragged_regions_co(&layout, &shape)?;
        let regions_proof = sp
            .run(&regions_co, &mut rng, &mut t)
            .map_err(|e| SemVmError::Prove(format!("regions: {e:?}")))?;
        let (arena_proof, arena_port_proof) = if let Some(a) = shape.arena {
            let shout = SelfShoutCo::new(&layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Prove(format!("shout: {e:?}")))?;
            let ap_sys = build_port_bridge_system(3);
            let ap_co = SimdWordAndCo::new(&layout, "arena_p", &ap_sys, a.log_n)
                .map_err(|e| SemVmError::Prove(format!("arena_p: {e:?}")))?;
            let sp_sh = sp.run(&shout, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("shout: {e:?}")))?;
            let sp_ap = sp.run(&ap_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_p: {e:?}")))?;
            (Some(sp_sh), Some(sp_ap))
        } else {
            (None, None)
        };
        let (keccak_proof, hash_port_proof) = if let Some(lh) = shape.hash_log_instances {
            let kseg = layout.id("keccak").expect("keccak seg");
            let keccak = KeccakSponge1BlockCo::new(
                self.hash_kind.variant(),
                kseg,
                1usize << lh,
                64,
                self.hash_kind.domain_byte(),
            )
            .map_err(|e| SemVmError::Prove(format!("keccak: {e:?}")))?;
            let hp_sys = build_port_bridge_system(13);
            let hp_co = SimdWordAndCo::new(&layout, "hash_p", &hp_sys, lh)
                .map_err(|e| SemVmError::Prove(format!("hash_p: {e:?}")))?;
            let kp = sp.run(&keccak, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("keccak: {e:?}")))?;
            let hp = sp.run(&hp_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_p: {e:?}")))?;
            (Some(kp), Some(hp))
        } else {
            (None, None)
        };
        let intmul_proof = if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Prove(format!("intmul: {e:?}")))?;
            Some(sp.run(&mul_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("intmul: {e:?}")))?)
        } else {
            None
        };
        let exec_chan_proof = sp.run(&exec_chan, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("exec_chan: {e:?}")))?;
        let arena_chan_proof = arena_chan
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_chan: {e:?}"))))
            .transpose()?;
        let hash_chan_proof = hash_chan
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_chan: {e:?}"))))
            .transpose()?;
        let wiring_proof = sp.run(&wiring, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("wiring: {e:?}")))?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("open: {e:?}")))?;

        Ok(SemVmBinPcsProof {
            trace_shape: shape,
            opening,
            inner: SemTransparentInner {
                entry: entry_proof,
                regions: regions_proof,
                arena: arena_proof,
                arena_port: arena_port_proof,
                keccak: keccak_proof,
                hash_port: hash_port_proof,
                intmul: intmul_proof,
                exec_chan: exec_chan_proof,
                arena_chan: arena_chan_proof,
                hash_chan: hash_chan_proof,
                wiring: wiring_proof,
            },
        })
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
        let entry = build_entry_system(self.root_mode, false);
        let layout = self.build_plain_layout(shape)?;
        let entry_co = WordAndCo::new(&layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry: {e:?}")))?;
        let ((ee, er), arena_ports, hash_ports) = self.build_channel_ports(&layout, &entry, shape)?;
        let exec_chan = ChannelCo::new(ee, er).map_err(|e| SemVmError::Layout(format!("exec_chan: {e:?}")))?;
        let arena_chan = arena_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("arena_chan: {e:?}")))?;
        let hash_chan = hash_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("hash_chan: {e:?}")))?;
        let wiring = self.build_plain_wiring(&layout, &entry, stmt, shape)?;

        let active_regions = shape.region_lane_vars.iter().filter(|x| x.is_some()).count();
        if proof.inner.regions.num_regions() != active_regions
            || proof.inner.arena.is_some() != shape.arena.is_some()
            || proof.inner.arena_port.is_some() != shape.arena.is_some()
            || proof.inner.keccak.is_some() != shape.hash_log_instances.is_some()
            || proof.inner.hash_port.is_some() != shape.hash_log_instances.is_some()
            || proof.inner.intmul.is_some() != shape.intmul_log_n.is_some()
            || proof.inner.arena_chan.is_some() != arena_chan.is_some()
            || proof.inner.hash_chan.is_some() != hash_chan.is_some()
        {
            return Err(SemVmError::Rejected {
                coprocessor: "shape".into(),
                reason: "proof component presence mismatch".into(),
            });
        }

        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabVerifier::new(layout.clone(), &proof.opening.commitment, target, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        sv.run(&entry_co, &proof.inner.entry, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "entry".into(),
            reason: format!("{e:?}"),
        })?;
        let regions_co = self.build_ragged_regions_co(&layout, shape)?;
        sv.run(&regions_co, &proof.inner.regions, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "regions".into(),
            reason: format!("{e:?}"),
        })?;
        if let Some(a) = shape.arena {
            let shout = SelfShoutCo::new(&layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Layout(format!("shout: {e:?}")))?;
            let ap_sys = build_port_bridge_system(3);
            let ap_co = SimdWordAndCo::new(&layout, "arena_p", &ap_sys, a.log_n)
                .map_err(|e| SemVmError::Layout(format!("arena_p: {e:?}")))?;
            sv.run(&shout, proof.inner.arena.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena".into(),
                reason: format!("{e:?}"),
            })?;
            sv.run(&ap_co, proof.inner.arena_port.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_p".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let Some(lh) = shape.hash_log_instances {
            let kseg = layout.id("keccak").expect("keccak seg");
            let keccak = KeccakSponge1BlockCo::new(
                self.hash_kind.variant(),
                kseg,
                1usize << lh,
                64,
                self.hash_kind.domain_byte(),
            )
            .map_err(|e| SemVmError::Layout(format!("keccak: {e:?}")))?;
            let hp_sys = build_port_bridge_system(13);
            let hp_co = SimdWordAndCo::new(&layout, "hash_p", &hp_sys, lh)
                .map_err(|e| SemVmError::Layout(format!("hash_p: {e:?}")))?;
            sv.run(&keccak, proof.inner.keccak.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "keccak".into(),
                reason: format!("{e:?}"),
            })?;
            sv.run(&hp_co, proof.inner.hash_port.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_p".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Layout(format!("intmul: {e:?}")))?;
            sv.run(&mul_co, proof.inner.intmul.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "intmul".into(),
                reason: format!("{e:?}"),
            })?;
        }
        sv.run(&exec_chan, &proof.inner.exec_chan, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "exec_chan".into(),
            reason: format!("{e:?}"),
        })?;
        if let (Some(c), Some(p)) = (&arena_chan, &proof.inner.arena_chan) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_chan".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(c), Some(p)) = (&hash_chan, &proof.inner.hash_chan) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_chan".into(),
                reason: format!("{e:?}"),
            })?;
        }
        sv.run(&wiring, &proof.inner.wiring, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "wiring".into(),
            reason: format!("{e:?}"),
        })?;
        sv.finish(&proof.opening.pcs, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// Prove a compressed [`SlabAkitaProof`] (`~28-38 KiB` table opening) from an assembled table.
    pub fn prove_plain_table_akita(
        &self,
        stmt: &SemVmStatement,
        assembled: SemPlainTable,
        seed: [u8; 32],
    ) -> Result<SemVmAkitaProof, SemVmError> {
        self.validate_shape(&assembled.shape, false)?;
        let entry = build_entry_system(self.root_mode, false);
        let layout = assembled.layout;
        let shape = assembled.shape;
        let params = SlabAkitaParams::for_layout(&layout)
            .ok_or_else(|| SemVmError::Layout(format!("unsupported Akita bit_vars={}", layout.bit_vars())))?;
        let entry_co = WordAndCo::new(&layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Prove(format!("entry co: {e:?}")))?;
        let ((ee, er), arena_ports, hash_ports) = self.build_channel_ports(&layout, &entry, &shape)?;
        let exec_chan = ChannelCo::new(ee, er).map_err(|e| SemVmError::Prove(format!("exec chan: {e:?}")))?;
        let arena_chan = arena_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Prove(format!("arena chan: {e:?}")))?;
        let hash_chan = hash_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Prove(format!("hash chan: {e:?}")))?;
        let wiring = self.build_plain_wiring(&layout, &entry, stmt, &shape)?;

        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL_AKITA);
        let stmt_bytes = self.statement_bytes(stmt, &shape);
        let mut sp = SlabAkitaProver::commit(params, layout.clone(), assembled.words, &stmt_bytes, &mut rng, &mut t)
            .map_err(|e| SemVmError::Prove(format!("akita commit: {e:?}")))?;

        let entry_proof = sp.run(&entry_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("entry: {e:?}")))?;
        let regions_co = self.build_ragged_regions_co(&layout, &shape)?;
        let regions_proof = sp
            .run(&regions_co, &mut rng, &mut t)
            .map_err(|e| SemVmError::Prove(format!("regions: {e:?}")))?;
        let (arena_proof, arena_port_proof) = if let Some(a) = shape.arena {
            let shout = SelfShoutCo::new(&layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Prove(format!("shout: {e:?}")))?;
            let ap_sys = build_port_bridge_system(3);
            let ap_co = SimdWordAndCo::new(&layout, "arena_p", &ap_sys, a.log_n)
                .map_err(|e| SemVmError::Prove(format!("arena_p: {e:?}")))?;
            let sp_sh = sp.run(&shout, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("shout: {e:?}")))?;
            let sp_ap = sp.run(&ap_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_p: {e:?}")))?;
            (Some(sp_sh), Some(sp_ap))
        } else {
            (None, None)
        };
        let (keccak_proof, hash_port_proof) = if let Some(lh) = shape.hash_log_instances {
            let kseg = layout.id("keccak").expect("keccak seg");
            let keccak = KeccakSponge1BlockCo::new(
                self.hash_kind.variant(),
                kseg,
                1usize << lh,
                64,
                self.hash_kind.domain_byte(),
            )
            .map_err(|e| SemVmError::Prove(format!("keccak: {e:?}")))?;
            let hp_sys = build_port_bridge_system(13);
            let hp_co = SimdWordAndCo::new(&layout, "hash_p", &hp_sys, lh)
                .map_err(|e| SemVmError::Prove(format!("hash_p: {e:?}")))?;
            let kp = sp.run(&keccak, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("keccak: {e:?}")))?;
            let hp = sp.run(&hp_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_p: {e:?}")))?;
            (Some(kp), Some(hp))
        } else {
            (None, None)
        };
        let intmul_proof = if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Prove(format!("intmul: {e:?}")))?;
            Some(sp.run(&mul_co, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("intmul: {e:?}")))?)
        } else {
            None
        };
        let exec_chan_proof = sp.run(&exec_chan, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("exec_chan: {e:?}")))?;
        let arena_chan_proof = arena_chan
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_chan: {e:?}"))))
            .transpose()?;
        let hash_chan_proof = hash_chan
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_chan: {e:?}"))))
            .transpose()?;
        let wiring_proof = sp.run(&wiring, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("wiring: {e:?}")))?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("akita open: {e:?}")))?;

        Ok(SemVmAkitaProof {
            trace_shape: shape,
            opening,
            inner: SemTransparentInner {
                entry: entry_proof,
                regions: regions_proof,
                arena: arena_proof,
                arena_port: arena_port_proof,
                keccak: keccak_proof,
                hash_port: hash_port_proof,
                intmul: intmul_proof,
                exec_chan: exec_chan_proof,
                arena_chan: arena_chan_proof,
                hash_chan: hash_chan_proof,
                wiring: wiring_proof,
            },
        })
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
        let entry = build_entry_system(self.root_mode, false);
        let layout = self.build_plain_layout(shape)?;
        let params = SlabAkitaParams::for_layout(&layout)
            .ok_or_else(|| SemVmError::Layout(format!("unsupported Akita bit_vars={}", layout.bit_vars())))?;
        let entry_co = WordAndCo::new(&layout, "entry", &entry.sys)
            .map_err(|e| SemVmError::Layout(format!("entry: {e:?}")))?;
        let ((ee, er), arena_ports, hash_ports) = self.build_channel_ports(&layout, &entry, shape)?;
        let exec_chan = ChannelCo::new(ee, er).map_err(|e| SemVmError::Layout(format!("exec_chan: {e:?}")))?;
        let arena_chan = arena_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("arena_chan: {e:?}")))?;
        let hash_chan = hash_ports
            .map(|(e, r)| ChannelCo::new(e, r))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("hash_chan: {e:?}")))?;
        let wiring = self.build_plain_wiring(&layout, &entry, stmt, shape)?;

        let active_regions = shape.region_lane_vars.iter().filter(|x| x.is_some()).count();
        if proof.inner.regions.num_regions() != active_regions
            || proof.inner.arena.is_some() != shape.arena.is_some()
            || proof.inner.arena_port.is_some() != shape.arena.is_some()
            || proof.inner.keccak.is_some() != shape.hash_log_instances.is_some()
            || proof.inner.hash_port.is_some() != shape.hash_log_instances.is_some()
            || proof.inner.intmul.is_some() != shape.intmul_log_n.is_some()
            || proof.inner.arena_chan.is_some() != arena_chan.is_some()
            || proof.inner.hash_chan.is_some() != hash_chan.is_some()
        {
            return Err(SemVmError::Rejected {
                coprocessor: "shape".into(),
                reason: "proof component presence mismatch".into(),
            });
        }

        let mut t = BinTranscript::new(PROTOCOL_AKITA);
        let stmt_bytes = self.statement_bytes(stmt, shape);
        let mut sv = SlabAkitaVerifier::new(params, layout.clone(), &proof.opening.root, &stmt_bytes, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))?;

        sv.run(&entry_co, &proof.inner.entry, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "entry".into(),
            reason: format!("{e:?}"),
        })?;
        let regions_co = self.build_ragged_regions_co(&layout, shape)?;
        sv.run(&regions_co, &proof.inner.regions, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "regions".into(),
            reason: format!("{e:?}"),
        })?;
        if let Some(a) = shape.arena {
            let shout = SelfShoutCo::new(&layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Layout(format!("shout: {e:?}")))?;
            let ap_sys = build_port_bridge_system(3);
            let ap_co = SimdWordAndCo::new(&layout, "arena_p", &ap_sys, a.log_n)
                .map_err(|e| SemVmError::Layout(format!("arena_p: {e:?}")))?;
            sv.run(&shout, proof.inner.arena.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena".into(),
                reason: format!("{e:?}"),
            })?;
            sv.run(&ap_co, proof.inner.arena_port.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_p".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let Some(lh) = shape.hash_log_instances {
            let kseg = layout.id("keccak").expect("keccak seg");
            let keccak = KeccakSponge1BlockCo::new(
                self.hash_kind.variant(),
                kseg,
                1usize << lh,
                64,
                self.hash_kind.domain_byte(),
            )
            .map_err(|e| SemVmError::Layout(format!("keccak: {e:?}")))?;
            let hp_sys = build_port_bridge_system(13);
            let hp_co = SimdWordAndCo::new(&layout, "hash_p", &hp_sys, lh)
                .map_err(|e| SemVmError::Layout(format!("hash_p: {e:?}")))?;
            sv.run(&keccak, proof.inner.keccak.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "keccak".into(),
                reason: format!("{e:?}"),
            })?;
            sv.run(&hp_co, proof.inner.hash_port.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_p".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let Some(lm) = shape.intmul_log_n {
            let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| SemVmError::Layout(format!("intmul: {e:?}")))?;
            sv.run(&mul_co, proof.inner.intmul.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "intmul".into(),
                reason: format!("{e:?}"),
            })?;
        }
        sv.run(&exec_chan, &proof.inner.exec_chan, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "exec_chan".into(),
            reason: format!("{e:?}"),
        })?;
        if let (Some(c), Some(p)) = (&arena_chan, &proof.inner.arena_chan) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_chan".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(c), Some(p)) = (&hash_chan, &proof.inner.hash_chan) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_chan".into(),
                reason: format!("{e:?}"),
            })?;
        }
        sv.run(&wiring, &proof.inner.wiring, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "wiring".into(),
            reason: format!("{e:?}"),
        })?;
        sv.finish(&proof.opening, &mut t)
            .map_err(|e| SemVmError::Opening(format!("{e:?}")))
    }

    /// Prove a hiding zero-knowledge [`SemVmZkProof`] (`SelfShoutZkCo` + `ChannelZkCo` + `WordAndZkCo`).
    pub fn prove_zk(
        &self,
        exec: &SemExecution,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<SemVmZkProof, SemVmError> {
        let shape = self.compute_shape(exec, true, false);
        self.prove_zk_with_shape(exec, &exec.statement, shape, None, profile, seed)
    }

    /// Prove a control-flow-oblivious hiding zero-knowledge [`SemVmZkProof`] padded to a public
    /// [`CondSClkEnvelope`]. All regions (including untaken `0`-activation branch arms) are padded
    /// with `en = 0` lanes to `1 << envelope.region_lane_vars[k]` and balanced through
    /// [`ChannelZkCo::new_oblivious`], and remaining fuel is quantized to the public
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
        self.prove_zk_with_shape(exec, &pub_stmt, shape, Some(bucket.fuel_envelope), profile, seed)
    }

    fn prove_zk_with_shape(
        &self,
        exec: &SemExecution,
        pub_stmt: &SemVmStatement,
        shape: SemTraceShape,
        fuel_envelope: Option<u64>,
        profile: BinZkProfile,
        seed: [u8; 32],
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

        // 3. Write-once ADT arena (`SelfShoutZkCo`) + `arena_p` (`WordAndZkCo`).
        let (arena_co, arena_p_co) = if let (Some(a), Some(ap_sys)) = (shape.arena, &plan.arena_port_tiled) {
            let shout = SelfShoutZkCo::new(layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                .map_err(|e| SemVmError::Prove(format!("shout zk: {e:?}")))?;
            let mut padded_arena = exec.arena_words.clone();
            padded_arena.resize(1usize << a.log_k, 0);
            shout.fill_arena(layout, &padded_arena, &mut data_words, &mut rng);
            let n_q = 1usize << a.log_n;
            let mut padded_q = exec.arena_queries.clone();
            padded_q.resize(n_q, (0, padded_arena[0]));
            shout.fill_queries(layout, &padded_q, &mut data_words, &mut rng);

            let ap_co = WordAndZkCo::new(layout, "arena_p", ap_sys)
                .map_err(|e| SemVmError::Prove(format!("arena_p zk: {e:?}")))?;
            let mut ap_buf = vec![0u64; n_q * 4];
            for i in 0..n_q {
                ap_buf[i * 4] = u64::from(i < exec.arena_queries.len());
                ap_buf[i * 4 + 1] = padded_q[i].0 as u64;
                ap_buf[i * 4 + 2] = padded_q[i].1;
            }
            ap_co.fill(layout, &ap_buf, &mut data_words, &mut rng);
            (Some(shout), Some(ap_co))
        } else {
            (None, None)
        };

        // 4. ZK Keccak sponge (`WordAndZkCo`) + `hash_p` (`WordAndZkCo`).
        let (keccak_co, hash_p_co) = if let (Some(lh), Some(kz), Some(hp_sys)) =
            (shape.hash_log_instances, &plan.keccak_zk, &plan.hash_port_tiled)
        {
            let instances = 1usize << lh;
            let zero_out = self.hash_kind.hash64([0u64; 8]);
            let mut msgs: Vec<[u64; 8]> = Vec::with_capacity(instances);
            let mut hp_buf = vec![0u64; instances * 16];
            for i in 0..instances {
                let (en, ins, outs) = if i < exec.hash_ops.len() {
                    (1u64, exec.hash_ops[i].0, exec.hash_ops[i].1)
                } else {
                    (0u64, [0u64; 8], zero_out)
                };
                msgs.push(ins);
                let base = i * 16;
                hp_buf[base] = en;
                hp_buf[base + 1..base + 9].copy_from_slice(&ins);
                hp_buf[base + 9..base + 13].copy_from_slice(&outs);
            }
            let kw = fill_keccak_zk_witness(self.hash_kind, &msgs);
            let k_co = WordAndZkCo::new(layout, "keccak", &kz.sys)
                .map_err(|e| SemVmError::Prove(format!("keccak zk: {e:?}")))?;
            k_co.fill(layout, &kw, &mut data_words, &mut rng);
            let hp_co = WordAndZkCo::new(layout, "hash_p", hp_sys)
                .map_err(|e| SemVmError::Prove(format!("hash_p zk: {e:?}")))?;
            hp_co.fill(layout, &hp_buf, &mut data_words, &mut rng);
            (Some(k_co), Some(hp_co))
        } else {
            (None, None)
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

        let ((ee, er), arena_ports, hash_ports) = self.build_channel_ports(layout, &plan.entry, &shape)?;
        let make_chan = |e: Vec<ChannelPort>, r: Vec<ChannelPort>| {
            if oblivious { ChannelZkCo::new_oblivious(e, r) } else { ChannelZkCo::new(e, r) }
        };
        let exec_chan = make_chan(ee, er).map_err(|e| SemVmError::Prove(format!("exec_chan zk: {e:?}")))?;
        let arena_chan = arena_ports
            .map(|(e, r)| make_chan(e, r))
            .transpose()
            .map_err(|e| SemVmError::Prove(format!("arena_chan zk: {e:?}")))?;
        let hash_chan = hash_ports
            .map(|(e, r)| make_chan(e, r))
            .transpose()
            .map_err(|e| SemVmError::Prove(format!("hash_chan zk: {e:?}")))?;
        let wiring = self.build_zk_wiring(&plan, pub_stmt, &shape, fuel_envelope)?;
        let wz = WiringZk(&wiring);

        let mut shapes: Vec<Vec<Vec<usize>>> = vec![entry_co.mask_degrees(layout)];
        for rco in &region_cos {
            shapes.push(rco.mask_degrees(layout));
        }
        if let (Some(sh), Some(ap)) = (&arena_co, &arena_p_co) {
            shapes.push(sh.mask_degrees(layout));
            shapes.push(ap.mask_degrees(layout));
        }
        if let (Some(kc), Some(hp)) = (&keccak_co, &hash_p_co) {
            shapes.push(kc.mask_degrees(layout));
            shapes.push(hp.mask_degrees(layout));
        }
        if let Some(mc) = &mul_co {
            shapes.push(mc.mask_degrees(layout));
        }
        shapes.push(exec_chan.mask_degrees(layout));
        if let Some(ac) = &arena_chan {
            shapes.push(ac.mask_degrees(layout));
        }
        if let Some(hc) = &hash_chan {
            shapes.push(hc.mask_degrees(layout));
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
        let (arena_p, arena_port_p) = match (&arena_co, &arena_p_co) {
            (Some(sh), Some(ap)) => (
                Some(sp.run(sh, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("shout zk: {e:?}")))?),
                Some(sp.run(ap, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_p zk: {e:?}")))?),
            ),
            _ => (None, None),
        };
        let (keccak_p, hash_port_p) = match (&keccak_co, &hash_p_co) {
            (Some(kc), Some(hp)) => (
                Some(sp.run(kc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("keccak zk: {e:?}")))?),
                Some(sp.run(hp, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_p zk: {e:?}")))?),
            ),
            _ => (None, None),
        };
        let intmul_p = mul_co
            .as_ref()
            .map(|mc| sp.run(mc, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("intmul zk: {e:?}"))))
            .transpose()?;
        let exec_chan_p = sp.run(&exec_chan, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("exec_chan zk: {e:?}")))?;
        let arena_chan_p = arena_chan
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("arena_chan zk: {e:?}"))))
            .transpose()?;
        let hash_chan_p = hash_chan
            .as_ref()
            .map(|c| sp.run(c, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("hash_chan zk: {e:?}"))))
            .transpose()?;
        let wiring_p = sp.run(&wz, &mut rng, &mut t).map_err(|e| SemVmError::Prove(format!("wiring zk: {e:?}")))?;
        let opening = sp.open(&mut t).map_err(|e| SemVmError::Prove(format!("zk open: {e:?}")))?;

        Ok(SemVmZkProof {
            trace_shape: shape,
            opening,
            entry: entry_p,
            regions: region_ps,
            arena: arena_p,
            arena_port: arena_port_p,
            keccak: keccak_p,
            hash_port: hash_port_p,
            intmul: intmul_p,
            exec_chan: exec_chan_p,
            arena_chan: arena_chan_p,
            hash_chan: hash_chan_p,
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
        let (arena_co, arena_p_co) = if let (Some(a), Some(ap_sys)) = (shape.arena, &plan.arena_port_tiled) {
            (
                Some(
                    SelfShoutZkCo::new(layout, "arena", "arena_q", a.log_k, a.log_n, 6, ShoutDigitBase::Base4)
                        .map_err(|e| SemVmError::Layout(format!("shout zk: {e:?}")))?,
                ),
                Some(
                    WordAndZkCo::new(layout, "arena_p", ap_sys)
                        .map_err(|e| SemVmError::Layout(format!("arena_p zk: {e:?}")))?,
                ),
            )
        } else {
            (None, None)
        };
        let (keccak_co, hash_p_co) = if let (Some(_), Some(kz), Some(hp_sys)) =
            (shape.hash_log_instances, &plan.keccak_zk, &plan.hash_port_tiled)
        {
            (
                Some(
                    WordAndZkCo::new(layout, "keccak", &kz.sys)
                        .map_err(|e| SemVmError::Layout(format!("keccak zk: {e:?}")))?,
                ),
                Some(
                    WordAndZkCo::new(layout, "hash_p", hp_sys)
                        .map_err(|e| SemVmError::Layout(format!("hash_p zk: {e:?}")))?,
                ),
            )
        } else {
            (None, None)
        };
        let mul_co = shape
            .intmul_log_n
            .map(|lm| IntMulZkCo::new(layout, "intmul", IntMulMode::General { log_n: lm }))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("intmul zk: {e:?}")))?;

        let ((ee, er), arena_ports, hash_ports) = self.build_channel_ports(layout, &plan.entry, shape)?;
        let make_chan = |e: Vec<ChannelPort>, r: Vec<ChannelPort>| {
            if oblivious { ChannelZkCo::new_oblivious(e, r) } else { ChannelZkCo::new(e, r) }
        };
        let exec_chan = make_chan(ee, er).map_err(|e| SemVmError::Layout(format!("exec_chan zk: {e:?}")))?;
        let arena_chan = arena_ports
            .map(|(e, r)| make_chan(e, r))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("arena_chan zk: {e:?}")))?;
        let hash_chan = hash_ports
            .map(|(e, r)| make_chan(e, r))
            .transpose()
            .map_err(|e| SemVmError::Layout(format!("hash_chan zk: {e:?}")))?;
        let wiring = self.build_zk_wiring(&plan, stmt, shape, fuel_envelope)?;
        let wz = WiringZk(&wiring);

        if proof.regions.len() != region_cos.len()
            || proof.arena.is_some() != arena_co.is_some()
            || proof.arena_port.is_some() != arena_p_co.is_some()
            || proof.keccak.is_some() != keccak_co.is_some()
            || proof.hash_port.is_some() != hash_p_co.is_some()
            || proof.intmul.is_some() != mul_co.is_some()
            || proof.arena_chan.is_some() != arena_chan.is_some()
            || proof.hash_chan.is_some() != hash_chan.is_some()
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
        if let (Some(sh), Some(ap)) = (&arena_co, &arena_p_co) {
            shapes.push(sh.mask_degrees(layout));
            shapes.push(ap.mask_degrees(layout));
        }
        if let (Some(kc), Some(hp)) = (&keccak_co, &hash_p_co) {
            shapes.push(kc.mask_degrees(layout));
            shapes.push(hp.mask_degrees(layout));
        }
        if let Some(mc) = &mul_co {
            shapes.push(mc.mask_degrees(layout));
        }
        shapes.push(exec_chan.mask_degrees(layout));
        if let Some(ac) = &arena_chan {
            shapes.push(ac.mask_degrees(layout));
        }
        if let Some(hc) = &hash_chan {
            shapes.push(hc.mask_degrees(layout));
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
        if let (Some(sh), Some(ap)) = (&arena_co, &arena_p_co) {
            sv.run(sh, proof.arena.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena".into(),
                reason: format!("{e:?}"),
            })?;
            sv.run(ap, proof.arena_port.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_p".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(kc), Some(hp)) = (&keccak_co, &hash_p_co) {
            sv.run(kc, proof.keccak.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "keccak".into(),
                reason: format!("{e:?}"),
            })?;
            sv.run(hp, proof.hash_port.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_p".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let Some(mc) = &mul_co {
            sv.run(mc, proof.intmul.as_ref().unwrap(), &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "intmul".into(),
                reason: format!("{e:?}"),
            })?;
        }
        sv.run(&exec_chan, &proof.exec_chan, &mut t).map_err(|e| SemVmError::Rejected {
            coprocessor: "exec_chan".into(),
            reason: format!("{e:?}"),
        })?;
        if let (Some(c), Some(p)) = (&arena_chan, &proof.arena_chan) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "arena_chan".into(),
                reason: format!("{e:?}"),
            })?;
        }
        if let (Some(c), Some(p)) = (&hash_chan, &proof.hash_chan) {
            sv.run(c, p, &mut t).map_err(|e| SemVmError::Rejected {
                coprocessor: "hash_chan".into(),
                reason: format!("{e:?}"),
            })?;
        }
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
    arena_port_tiled: Option<WordSystem>,
    keccak_zk: Option<KeccakZkLayout>,
    hash_port_tiled: Option<WordSystem>,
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

    /// Flip bit `bit` of word `word_idx` inside `arena_p` query bridge lane `row`.
    pub fn flip_arena_port_bit(&mut self, row: usize, word_idx: usize, bit: usize) {
        let seg = self.layout.id("arena_p").expect("arena_p segment");
        let pos = self.layout.position(seg, (row << 8) | (word_idx << 6) | bit);
        self.words[pos / 64] ^= 1u64 << (pos % 64);
    }

    /// Flip bit `bit` of message input word `word_idx` (`0..8`) of hash bridge lane `row`.
    pub fn flip_hash_port_bit(&mut self, row: usize, word_idx: usize, bit: usize) {
        let seg = self.layout.id("hash_p").expect("hash_p segment");
        let pos = self.layout.position(seg, (row << 10) | (word_idx << 6) | bit);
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
    /// Hiding zero-knowledge [`ZkSlabProver`] (`SelfShoutZkCo` + `ChannelZkCo` + `WordAndZkCo`).
    Zk(BinZkProfile),
}

/// Shared transparent coprocessor proof payload used by both `BinPcs` and `Akita` modes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemTransparentInner {
    pub entry: WordAndProof,
    pub regions: RaggedSimdWordAndProof,
    pub arena: Option<SelfShoutProof>,
    pub arena_port: Option<SimdWordAndProof>,
    pub keccak: Option<SpongeProof>,
    pub hash_port: Option<SimdWordAndProof>,
    pub intmul: Option<IntMulProof>,
    pub exec_chan: ChannelProof,
    pub arena_chan: Option<ChannelProof>,
    pub hash_chan: Option<ChannelProof>,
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
        write_opt_blob(out, self.arena.as_ref().map(SelfShoutProof::to_bytes));
        write_opt_blob(out, self.arena_port.as_ref().map(SimdWordAndProof::to_bytes));
        write_opt_blob(out, self.keccak.as_ref().map(SpongeProof::to_bytes));
        write_opt_blob(out, self.hash_port.as_ref().map(SimdWordAndProof::to_bytes));
        write_opt_blob(out, self.intmul.as_ref().map(IntMulProof::to_bytes));
        write_blob(out, &self.exec_chan.to_bytes());
        write_opt_blob(out, self.arena_chan.as_ref().map(ChannelProof::to_bytes));
        write_opt_blob(out, self.hash_chan.as_ref().map(ChannelProof::to_bytes));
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
        let arena = decode_opt(ab, SelfShoutProof::from_bytes)?;
        let (apb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let arena_port = decode_opt(apb, SimdWordAndProof::from_bytes)?;
        let (kb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let keccak = decode_opt(kb, SpongeProof::from_bytes)?;
        let (hpb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let hash_port = decode_opt(hpb, SimdWordAndProof::from_bytes)?;
        let (mb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let intmul = decode_opt(mb, IntMulProof::from_bytes)?;
        let (ecb, rem) = read_blob(rest)?;
        rest = rem;
        let exec_chan = ChannelProof::from_bytes(ecb)?;
        let (acb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let arena_chan = decode_opt(acb, ChannelProof::from_bytes)?;
        let (hcb, rem) = read_opt_blob(rest)?;
        rest = rem;
        let hash_chan = decode_opt(hcb, ChannelProof::from_bytes)?;
        let (wb, rem) = read_blob(rest)?;
        let wiring = WiringProof::from_bytes(wb)?;
        Some((
            Self {
                entry,
                regions,
                arena,
                arena_port,
                keccak,
                hash_port,
                intmul,
                exec_chan,
                arena_chan,
                hash_chan,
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
    pub arena: Option<SelfShoutZkProof>,
    pub arena_port: Option<WordAndZkProof>,
    pub keccak: Option<WordAndZkProof>,
    pub hash_port: Option<WordAndZkProof>,
    pub intmul: Option<IntMulZkProof>,
    pub exec_chan: ChannelZkProof,
    pub arena_chan: Option<ChannelZkProof>,
    pub hash_chan: Option<ChannelZkProof>,
    pub wiring: WiringZkProof,
}

impl SemVmZkProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len()
            + self.entry.byte_len()
            + self.regions.iter().map(WordAndZkProof::byte_len).sum::<usize>()
            + self.arena.as_ref().map_or(0, SelfShoutZkProof::byte_len)
            + self.arena_port.as_ref().map_or(0, WordAndZkProof::byte_len)
            + self.keccak.as_ref().map_or(0, WordAndZkProof::byte_len)
            + self.hash_port.as_ref().map_or(0, WordAndZkProof::byte_len)
            + self.intmul.as_ref().map_or(0, IntMulZkProof::byte_len)
            + self.exec_chan.byte_len()
            + self.arena_chan.as_ref().map_or(0, ChannelZkProof::byte_len)
            + self.hash_chan.as_ref().map_or(0, ChannelZkProof::byte_len)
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
            let kz = build_keccak_zk_system(kind, msgs.len());
            let wit = fill_keccak_zk_witness(kind, &msgs);
            assert!(kz.sys.eval_check(&wit), "{kind:?} WordSystem witness must satisfy all rows");

            let co = KeccakSponge1BlockCo::new(kind.variant(), SegId(0), 4, 64, kind.domain_byte()).unwrap();
            for (i, &m) in msgs.iter().enumerate() {
                let want_hash = kind.hash64(m);
                let ref_state = co.output_state(&HashSpongeKind::pack_msg_bytes(m));
                assert_eq!(want_hash, [ref_state[0], ref_state[1], ref_state[2], ref_state[3]]);
                for j in 0..4 {
                    assert_eq!(wit[kz.out_words[i][j]], want_hash[j]);
                }
            }
        }
    }
}
