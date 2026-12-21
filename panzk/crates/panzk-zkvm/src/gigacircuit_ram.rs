//! Gigacircuit Tree-Cancelled Sparse-Dictionary Mutable `TwistCo` RAM Across Parallel Shards
//! (`PanZk.Zkvm.GigacircuitSparseRam` -> `gigacircuit_sparse_ram_shard.sembook` &
//! `gigacircuit_sparse_ram_merge.sembook`).
//!
//! Eliminates the distributed `(addr, timestamp)` merge-sort wall at Gigacircuit scale:
//! - Each parallel shard `s` executes mutable read/write RAM locally on its touched 64-bit address
//!   set `D_s` (`|D_s| <= shard_steps`) backed in zero-knowledge by hiding `Qrom148` [`UmemTwistCo`]
//!   + `gigacircuit_sparse_ram_shard.sembook`, summarizing its boundary as a strictly sorted sparse
//!   dictionary `(pre_dict_s, post_dict_s)`.
//! - Internal `DagPcd` binary-tree nodes merge `(L, R)` in `O(|D_L| + |D_R|)` linear two-pointer
//!   time (`0` global timestamp sorting, worker memory bounded by touched boundary addresses),
//!   algebraically cancelling internal handoffs `a ∈ post_L ∩ pre_R` (`post_L[a] == pre_R[a]`) in
//!   the `GF(2^320)` (`BinExt`) UFD rational grand-product accumulator `Acc_N = Acc_L * Acc_R`
//!   inside `gigacircuit_sparse_ram_merge.sembook` while trapping on stale reads or duplicate keys.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinExt, BinZkProfile, GF2_64};
use dsig_field::keccak::keccak_p;
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::twist::{
    UmemChainProof, params as twist_params, prove_umem_chain, segments as twist_segments,
    verify_umem_chain,
};
use dsig_twist::{Init, Op as TwistOp, TwistParams, TwistWitness, UmemRoot};

use crate::dag_pcd::{DagPcdError, DagPcdSecurityBudget};
use crate::fixed_point_recursion::{
    ChildTwistTurnInput, ClosedFixedPointProof, ClosedFixedPointRecursiveProver,
    FixedPointChildInput, FixedPointRegistration,
};
use crate::sem_vm::{SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, SemHidingPolicy, SemProveOptions};
use crate::zolean::{BusPortDir, ZoleanBusPort, ZoleanBusWitness};
use crate::{fresh_zk_seed, ts12};

/// Single-source Lean-emitted `gigacircuit_sparse_ram_shard.sembook`.
pub const GIGACIRCUIT_SPARSE_RAM_SHARD_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/gigacircuit_sparse_ram_shard.sembook");

/// Single-source Lean-emitted `gigacircuit_sparse_ram_merge.sembook`.
pub const GIGACIRCUIT_SPARSE_RAM_MERGE_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/gigacircuit_sparse_ram_merge.sembook");

/// Canonical `DRGLINK/BUS/v1` schema `"GIGARAM1"` matching `PanZk.Zkvm.GigacircuitSparseRam.schemaGigaRamBus`.
pub const SCHEMA_GIGA_RAM_BUS: u64 = 0x314D_4152_4147_4947;
/// Domain tag `"GIGASUM1"` matching `PanZk.Zkvm.GigacircuitSparseRam.domGigaSummary`.
pub const DOM_GIGA_SUMMARY: u64 = 0x314D_5553_4147_4947;
/// Domain tag `"GIGAUMEM"` compressing a 48-byte [`UmemRoot`] into a 256-bit shard boundary root.
pub const DOM_GIGA_UMEM_COMPRESS: u64 = 0x4D45_4D55_4147_4947;

pub fn embedded_gigacircuit_shard_program() -> Result<&'static SemVmProgram, SemVmError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let loaded = SemVmProgram::from_lean_book_bytes(GIGACIRCUIT_SPARSE_RAM_SHARD_SEMBOOK)?;
    Ok(PROG.get_or_init(|| loaded))
}

pub fn embedded_gigacircuit_merge_program() -> Result<&'static SemVmProgram, SemVmError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let loaded = SemVmProgram::from_lean_book_bytes(GIGACIRCUIT_SPARSE_RAM_MERGE_SEMBOOK)?;
    Ok(PROG.get_or_init(|| loaded))
}

fn digest48_to_words(d: &BinDigest) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_to_words(e: BinExt) -> [u64; 5] {
    e.0.map(|l| l.0)
}

fn words_to_ext(w: [u64; 5]) -> BinExt {
    BinExt(w.map(GF2_64))
}

/// Compress a 48-byte `UmemTwistCo` [`UmemRoot`] into a canonical 256-bit (`4 × u64`) root.
pub fn compress_giga_umem_root(root: UmemRoot) -> [u64; 4] {
    let mut words = [0u64; 6];
    for (i, chunk) in root.as_bytes().chunks_exact(8).enumerate().take(6) {
        words[i] = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    ts12([
        DOM_GIGA_UMEM_COMPRESS,
        u64::from(root.tag()),
        words[0],
        words[1],
        words[2],
        words[3],
        words[4],
        words[5],
    ])
}

/// Domain-separated per-node seed derivation (closing freestanding wasm entropy-reuse hazards).
fn derive_node_seed(domain: &[u8], node_id: u64, caller_entropy: [u8; 32]) -> Result<[u8; 32], DagPcdError> {
    let mut tag = Vec::with_capacity(domain.len() + 8);
    tag.extend_from_slice(domain);
    tag.extend_from_slice(&node_id.to_le_bytes());
    fresh_zk_seed(&tag, caller_entropy).map_err(|e| DagPcdError::Entropy(e.to_string()))
}

fn sample_node_salt4(domain: &[u8], node_id: u64, caller_entropy: [u8; 32]) -> Result<[u64; 4], DagPcdError> {
    let seed = derive_node_seed(domain, node_id, caller_entropy)?;
    let mut rng = XofRng::from_seed(seed);
    Ok(core::array::from_fn(|_| rng.next_u64()))
}

/// Paired sparse `(addr, pre_val, post_val)` boundary entry for one touched 64-bit address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseBoundarySlot {
    pub addr: u64,
    pub pre_val: u64,
    pub post_val: u64,
}

/// Local mutable RAM operation executed within one parallel shard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SparseRamOp {
    Read { addr: u64, val: u64 },
    Write { addr: u64, val: u64 },
}

/// Specification of one parallel mutable-RAM shard (`|slots| <= shard_steps`, `addr` strictly sorted).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GigacircuitShardSpec {
    pub shard_index: usize,
    pub slots: Vec<SparseBoundarySlot>,
    pub ops: Vec<SparseRamOp>,
}

/// Compute `preDict` and `postDict` 256-bit `TurboSHAKE12` chain digests matching Lean `gigaShardDictRowSrc`
/// and `gigaMergeDigestRowSrc`.
pub fn sparse_dict_digests(slots: &[SparseBoundarySlot]) -> ([u64; 4], [u64; 4]) {
    let mut pre_d = [0u64; 4];
    let mut post_d = [0u64; 4];
    for (idx, s) in slots.iter().enumerate() {
        pre_d = ts12([pre_d[0], pre_d[1], pre_d[2], pre_d[3], s.addr, s.pre_val, idx as u64, 1]);
        post_d = ts12([post_d[0], post_d[1], post_d[2], post_d[3], s.addr, s.post_val, idx as u64, 2]);
    }
    (pre_d, post_d)
}

/// Compute `gigaSummary256(start_idx, end_idx, pre_dig, post_dig)` matching Lean `gigaSummary256SP`.
pub fn giga_summary_256(start_idx: u64, end_idx: u64, pre_d: [u64; 4], post_d: [u64; 4]) -> [u64; 4] {
    let dr = ts12([
        pre_d[0], pre_d[1], pre_d[2], pre_d[3],
        post_d[0], post_d[1], post_d[2], post_d[3],
    ]);
    ts12([DOM_GIGA_SUMMARY, start_idx, end_idx, dr[0], dr[1], dr[2], dr[3], 0])
}

/// Evaluate `γ + α · addr + α² · val` in `GF(2^320)` matching Lean `ramFactorSP`.
#[inline]
pub fn ram_ufd_factor(alpha: BinExt, gamma: BinExt, addr: u64, val: u64) -> BinExt {
    let a2 = alpha * alpha;
    gamma ^ alpha.mul_gf64(GF2_64(addr)) ^ a2.mul_gf64(GF2_64(val))
}

/// Two-pointer `O(|D_L| + |D_R|)` sparse boundary merge with `0` global timestamp sorting
/// (`PanZk.Zkvm.GigacircuitSparseRam.mergeBoundarySlots`).
pub fn merge_sparse_boundaries(
    left: &[SparseBoundarySlot],
    right: &[SparseBoundarySlot],
) -> Result<(Vec<SparseBoundarySlot>, Vec<[u64; 6]>), DagPcdError> {
    for w in left.windows(2) {
        if w[0].addr >= w[1].addr {
            return Err(DagPcdError::ComplianceTrap("duplicate or unsorted address in left shard boundary"));
        }
    }
    for w in right.windows(2) {
        if w[0].addr >= w[1].addr {
            return Err(DagPcdError::ComplianceTrap("duplicate or unsorted address in right shard boundary"));
        }
    }
    let mut merged = Vec::with_capacity(left.len() + right.len());
    let mut rows = Vec::with_capacity(left.len() + right.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < left.len() && j < right.len() {
        let (l, r) = (left[i], right[j]);
        if l.addr < r.addr {
            merged.push(l);
            rows.push([l.addr, 1, l.pre_val, 0, 0, l.post_val]);
            i += 1;
        } else if r.addr < l.addr {
            merged.push(r);
            rows.push([r.addr, 2, r.pre_val, 0, 0, r.post_val]);
            j += 1;
        } else {
            if l.post_val != r.pre_val {
                return Err(DagPcdError::ComplianceTrap(
                    "cross-shard stale read / post_L[addr] != pre_R[addr] failed tree cancellation",
                ));
            }
            merged.push(SparseBoundarySlot {
                addr: l.addr,
                pre_val: l.pre_val,
                post_val: r.post_val,
            });
            rows.push([l.addr, 3, l.pre_val, l.post_val, r.pre_val, r.post_val]);
            i += 1;
            j += 1;
        }
    }
    while i < left.len() {
        let l = left[i];
        merged.push(l);
        rows.push([l.addr, 1, l.pre_val, 0, 0, l.post_val]);
        i += 1;
    }
    while j < right.len() {
        let r = right[j];
        merged.push(r);
        rows.push([r.addr, 2, r.pre_val, 0, 0, r.post_val]);
        j += 1;
    }
    Ok((merged, rows))
}

/// Verified hiding `Qrom148` proof of one parallel mutable-RAM leaf shard (`UmemTwistCo` +
/// `gigacircuit_sparse_ram_shard.sembook`).
#[derive(Clone, Debug)]
pub struct GigacircuitLeafShardProof {
    pub shard_index: usize,
    pub budget: DagPcdSecurityBudget,
    pub log_k: usize,
    pub log_t: usize,
    pub pre_umem_root: UmemRoot,
    pub post_umem_root: UmemRoot,
    pub umem_chain: UmemChainProof,
    pub pre_dict_digest: [u64; 4],
    pub post_dict_digest: [u64; 4],
    pub export_bus_port: ZoleanBusPort,
    pub sem_statement: SemVmStatement,
    pub sem_zk_proof: SemVmZkProof,
}

/// Private witness passed from a leaf or internal merge node to its parent in the `DagPcd` tree.
#[derive(Clone, Debug)]
pub struct GigacircuitNodeWitness {
    pub start_idx: usize,
    pub end_idx: usize,
    pub slots: Vec<SparseBoundarySlot>,
    pub pre_dict_digest: [u64; 4],
    pub post_dict_digest: [u64; 4],
    pub export_salt: [u64; 4],
    pub export_bus_port: ZoleanBusPort,
}

/// Verified hiding `Qrom148` proof of an internal `DagPcd` binary-tree merge node
/// (`gigacircuit_sparse_ram_merge.sembook`).
#[derive(Clone, Debug)]
pub struct GigacircuitMergeNodeProof {
    pub start_idx: usize,
    pub end_idx: usize,
    pub budget: DagPcdSecurityBudget,
    pub left_bus_port: ZoleanBusPort,
    pub right_bus_port: ZoleanBusPort,
    pub export_bus_port: ZoleanBusPort,
    pub pre_dict_digest: [u64; 4],
    pub post_dict_digest: [u64; 4],
    pub sem_statement: SemVmStatement,
    pub sem_zk_proof: SemVmZkProof,
}

/// Complete binary `DagPcd` tree proof of a multi-shard mutable-RAM execution (`0` global timestamp sort!).
#[derive(Clone, Debug)]
pub struct GigacircuitTreeProof {
    pub budget: DagPcdSecurityBudget,
    pub leaves: Vec<GigacircuitLeafShardProof>,
    pub merge_levels: Vec<Vec<GigacircuitMergeNodeProof>>,
    pub root_slots: Vec<SparseBoundarySlot>,
    pub root_pre_dict_digest: [u64; 4],
    pub root_post_dict_digest: [u64; 4],
    pub root_bus_port: ZoleanBusPort,
    /// Opening of the already-public root dictionary only. Internal salts stay private.
    pub root_export_salt: [u64; 4],
}

fn shard_twist_layout(num_slots: usize, num_ops: usize) -> Result<( usize, usize, TwistParams, Layout ), DagPcdError> {
    let log_k = (num_slots.max(16)).next_power_of_two().trailing_zeros() as usize;
    let log_t = (num_ops.max(16)).next_power_of_two().trailing_zeros() as usize;
    let tp = twist_params(log_k, log_t)
        .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("twist params: {e:?}"))))?;
    let segs: Vec<(String, usize)> = twist_segments(&tp)
        .iter()
        .map(|(s, v)| (format!("ram/{s}"), *v))
        .collect();
    let seg_refs: Vec<(&str, usize)> = segs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&seg_refs)
        .map_err(|e| DagPcdError::SemVm(SemVmError::Layout(format!("twist layout: {e:?}"))))?;
    Ok((log_k, log_t, tp, layout))
}

/// The settled root `gigaShardEntrySrc` states: a chain over both compressed memory roots and
/// all six words of the export commitment.
fn shard_settled_root(pre_umem: [u64; 4], post_umem: [u64; 4], bus48: &BinDigest) -> [u64; 4] {
    let bw = digest48_to_words(bus48);
    let um_h = ts12([
        pre_umem[0], pre_umem[1], pre_umem[2], pre_umem[3],
        post_umem[0], post_umem[1], post_umem[2], post_umem[3],
    ]);
    let mid = ts12([um_h[0], um_h[1], um_h[2], um_h[3], bw[0], bw[1], bw[2], bw[3]]);
    ts12([mid[0], mid[1], mid[2], mid[3], bw[4], bw[5], 0, 0])
}

/// The settled root `gigaMergeEntrySrc` states: a chain over the interval and all six words of
/// each of the three commitments. A root over fewer words of a child's commitment would let a
/// merge stand for any child whose commitment agrees on those words.
fn merge_settled_root(
    l_start: u64,
    r_end: u64,
    l_bus: &BinDigest,
    r_bus: &BinDigest,
    out_bus: &BinDigest,
) -> [u64; 4] {
    let lb = digest48_to_words(l_bus);
    let rb = digest48_to_words(r_bus);
    let ob = digest48_to_words(out_bus);
    let b_l = ts12([l_start, r_end, lb[0], lb[1], lb[2], lb[3], lb[4], lb[5]]);
    let b_r = ts12([b_l[0], b_l[1], b_l[2], b_l[3], rb[0], rb[1], rb[2], rb[3]]);
    let b_mid = ts12([b_r[0], b_r[1], b_r[2], b_r[3], rb[4], rb[5], ob[0], ob[1]]);
    ts12([b_mid[0], b_mid[1], b_mid[2], b_mid[3], ob[2], ob[3], ob[4], ob[5]])
}

/// The op records and first-op words of a shard's trace, as `gigaShardOpRowSrc` and
/// `gigaShardDictRowSrc` read them. An op record is `(isW, slot, addr, val, curV, prev1, next1, 0)`:
/// `curV` is the value the address holds before the op, and `prev1` and `next1` are zero at the
/// ends of the slot's chain and otherwise one more than the index of the previous and the next op
/// on the slot. A slot's first-op word is the index of its first op. Refuses a trace that is not a
/// run from the pre values to the post values touching every slot.
fn shard_records(
    slots: &[SparseBoundarySlot],
    ops: &[SparseRamOp],
) -> Result<(Vec<[u64; 8]>, Vec<u64>), DagPcdError> {
    let addr_to_slot: BTreeMap<u64, usize> = slots.iter().enumerate().map(|(i, s)| (s.addr, i)).collect();
    let mut last_op: Vec<Option<usize>> = vec![None; slots.len()];
    let mut first_ops = vec![0u64; slots.len()];
    let mut cur_vals: Vec<u64> = slots.iter().map(|s| s.pre_val).collect();
    let mut records: Vec<[u64; 8]> = Vec::with_capacity(ops.len());
    for (op_idx, op) in ops.iter().enumerate() {
        let (is_w, addr, val) = match *op {
            SparseRamOp::Read { addr, val } => (0, addr, val),
            SparseRamOp::Write { addr, val } => (1, addr, val),
        };
        let &slot = addr_to_slot
            .get(&addr)
            .ok_or(DagPcdError::ComplianceTrap("op address missing from shard slots"))?;
        let cur_v = cur_vals[slot];
        if is_w == 1 {
            cur_vals[slot] = val;
        } else if cur_v != val {
            return Err(DagPcdError::ComplianceTrap("shard read value mismatch"));
        }
        let prev1 = match last_op[slot].replace(op_idx) {
            Some(prev) => {
                records[prev][6] = op_idx as u64 + 1;
                prev as u64 + 1
            }
            None => {
                first_ops[slot] = op_idx as u64;
                0
            }
        };
        records.push([is_w, slot as u64, addr, val, cur_v, prev1, 0, 0]);
    }
    for (slot, s) in slots.iter().enumerate() {
        if last_op[slot].is_none() || cur_vals[slot] != s.post_val {
            return Err(DagPcdError::ComplianceTrap(
                "untouched slot in sparse shard dictionary or post_val mismatch",
            ));
        }
    }
    Ok((records, first_ops))
}

/// The cell of op 0's record in a shard arena: the header, roots, salt, commitment and settled
/// root take cells `0..22`, the challenges `22..27` and the accumulator `27..30`.
const SHARD_P_OPS: usize = 30;

/// A shard book's arena with what its entry region states about it.
struct ShardArena {
    arena: Vec<u64>,
    export_port: ZoleanBusPort,
    settled_root: [u64; 4],
    pre_d: [u64; 4],
    post_d: [u64; 4],
}

/// Lays out the arena `gigaShardEntrySrc` reads: the dictionary `slots` with `first_ops[k]` (the
/// index of the slot's first op) as slot `k`'s fourth word, the op records as given, the challenges `(alpha, gamma)` drawn from the
/// dictionary digests, the accumulator, the salted export commitment and the settled root. The
/// records and `first_ops` are written as they are: the book decides whether they are a trace.
fn shard_arena(
    shard_index: usize,
    slots: &[SparseBoundarySlot],
    op_records: &[[u64; 8]],
    first_ops: &[u64],
    pre_umem: [u64; 4],
    post_umem: [u64; 4],
    export_salt: [u64; 4],
) -> Result<ShardArena, DagPcdError> {
    let (pre_d, post_d) = sparse_dict_digests(slots);
    let mut fs_st = [0u64; 25];
    fs_st[0] = shard_index as u64;
    fs_st[1] = slots.len() as u64;
    fs_st[2..6].copy_from_slice(&pre_umem);
    fs_st[6..10].copy_from_slice(&post_umem);
    fs_st[10..14].copy_from_slice(&pre_d);
    fs_st[14..18].copy_from_slice(&post_d);
    fs_st[18] = 0x1F;
    fs_st[19] = 0x8000_0000_0000_0000;
    keccak_p(&mut fs_st, 12);
    let alpha = words_to_ext(fs_st[0..5].try_into().unwrap());
    let gamma = words_to_ext(fs_st[5..10].try_into().unwrap());

    let mut pre_prod = BinExt::ONE;
    let mut post_prod = BinExt::ONE;
    for s in slots {
        pre_prod *= ram_ufd_factor(alpha, gamma, s.addr, s.pre_val);
        post_prod *= ram_ufd_factor(alpha, gamma, s.addr, s.post_val);
    }
    if pre_prod == BinExt::ZERO {
        return Err(DagPcdError::BoundaryZeroDenominator { shard_index });
    }
    let acc_s = post_prod * pre_prod.inverse();

    let summary = giga_summary_256(shard_index as u64, (shard_index + 1) as u64, pre_d, post_d);
    let export_port = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: SCHEMA_GIGA_RAM_BUS,
        payload_words: summary,
        salt: export_salt,
    }
    .to_public();
    let settled_root = shard_settled_root(pre_umem, post_umem, &export_port.commit);

    // `rootCell = 20`, words `40..44`.
    let mut arena = vec![0u64; 44];
    arena[8..12].copy_from_slice(&pre_umem);
    arena[12..16].copy_from_slice(&post_umem);
    arena[16..20].copy_from_slice(&export_salt);
    arena[20..26].copy_from_slice(&digest48_to_words(&export_port.commit));
    arena[40..44].copy_from_slice(&settled_root);
    let p_chal = arena.len() / 2;
    arena.extend_from_slice(&fs_st[0..10]);
    let p_acc = arena.len() / 2;
    arena.extend_from_slice(&ext_to_words(acc_s));
    arena.push(0);
    let p_ops = arena.len() / 2;
    debug_assert_eq!(p_ops, SHARD_P_OPS);
    for rec in op_records {
        arena.extend_from_slice(rec);
    }
    let p_dict = arena.len() / 2;
    for (s, &first) in slots.iter().zip(first_ops) {
        arena.extend_from_slice(&[s.addr, s.pre_val, s.post_val, first]);
    }
    arena[0..7].copy_from_slice(&[
        shard_index as u64,
        slots.len() as u64,
        p_dict as u64,
        op_records.len() as u64,
        p_ops as u64,
        p_chal as u64,
        p_acc as u64,
    ]);
    arena.resize(arena.len() + 32, 0);
    Ok(ShardArena { arena, export_port, settled_root, pre_d, post_d })
}

/// Gigacircuit Sparse-Dictionary Mutable-RAM Sharder & Binary `DagPcd` Tree-Cancellation Engine.
pub struct GigacircuitSparseRamSharder;

/// The sixteen-operation, four-shard RAM trace whose two leaf shapes the
/// `fp_parallel_q22` grammars register. The registered parallel book accepts
/// leaves of exactly these shapes.
pub fn q22_registered_fixture() -> Vec<GigacircuitShardSpec> {
    use SparseRamOp::{Read, Write};
    let a0 = 0x0000_1000_0000_0040;
    let a1 = 0x0000_7fff_8000_0108;
    let a2 = 0x1234_5678_9abc_def0;
    let a3 = 0xdead_beef_cafe_0008;
    let initial = BTreeMap::from([(a0, 100), (a1, 200)]);
    let ops = [
        Read { addr: a0, val: 100 },
        Write { addr: a0, val: 125 },
        Write { addr: a0, val: 150 },
        Write { addr: a1, val: 250 },
        Read { addr: a0, val: 150 },
        Write { addr: a0, val: 999 },
        Write { addr: a2, val: 777 },
        Read { addr: a2, val: 777 },
        Read { addr: a1, val: 250 },
        Write { addr: a1, val: 500 },
        Read { addr: a2, val: 777 },
        Write { addr: a2, val: 888 },
        Read { addr: a0, val: 999 },
        Read { addr: a1, val: 500 },
        Read { addr: a2, val: 888 },
        Write { addr: a3, val: 2387 },
    ];
    let (specs, final_ram) = GigacircuitSparseRamSharder::partition_ram_trace(&initial, &ops, 4)
        .expect("public fixture partitions");
    assert_eq!(final_ram.get(&a3), Some(&2387));
    specs
}

/// The native execution of leaf `shard_index` of [`q22_registered_fixture`] with the leaf's
/// hiding randomness (the twist turn's seed and the export salt) fixed, so the execution, and
/// any transparent proof of it under a fixed seed, is the same in every process.
/// [`GigacircuitSparseRamSharder::prove_leaf_shard_zk`] draws both fresh.
pub fn q22_registered_leaf_execution(shard_index: usize) -> Result<SemExecution, DagPcdError> {
    let specs = q22_registered_fixture();
    let spec = specs.get(shard_index).ok_or(DagPcdError::EmptyBatch)?;
    let profile = DagPcdSecurityBudget::ZERO_LOSS_128_1M.node_zk_profile()?;
    let salt = core::array::from_fn(|i| 0x7132_3200 + i as u64);
    Ok(GigacircuitSparseRamSharder::leaf_shard_run(spec, profile, [0x42; 32], salt)?.exec)
}

/// What a leaf shard has before its `SemVm` proof ([`GigacircuitSparseRamSharder::leaf_shard_run`]).
struct LeafShardRun {
    log_k: usize,
    log_t: usize,
    umem_chain: UmemChainProof,
    pre_dict_digest: [u64; 4],
    post_dict_digest: [u64; 4],
    export_bus_port: ZoleanBusPort,
    exec: SemExecution,
}

impl GigacircuitSparseRamSharder {
    /// Partition a global mutable-RAM RMW trace into `S = ceil(ops.len() / max_ops_per_shard)`
    /// parallel shards (`0` global `(addr, timestamp)` merge-sort: each shard builds only its own
    /// compact touched-address dictionary `D_s` with `|D_s| <= max_ops_per_shard`!).
    pub fn partition_ram_trace(
        initial_ram: &BTreeMap<u64, u64>,
        ops: &[SparseRamOp],
        max_ops_per_shard: usize,
    ) -> Result<(Vec<GigacircuitShardSpec>, BTreeMap<u64, u64>), DagPcdError> {
        if ops.is_empty() || max_ops_per_shard == 0 {
            return Err(DagPcdError::EmptyBatch);
        }
        let mut live_ram = initial_ram.clone();
        let mut specs = Vec::new();
        for (shard_index, chunk) in ops.chunks(max_ops_per_shard).enumerate() {
            // Locally collect touched addresses `D_s` (`|D_s| <= chunk.len()`, strictly sorted via BTreeMap!).
            let mut local_pre: BTreeMap<u64, u64> = BTreeMap::new();
            let mut local_cur: BTreeMap<u64, u64> = BTreeMap::new();
            for op in chunk {
                match *op {
                    SparseRamOp::Read { addr, val } => {
                        let cur = if let Some(&v) = local_cur.get(&addr) {
                            v
                        } else {
                            let pre = live_ram.get(&addr).copied().unwrap_or(0);
                            local_pre.insert(addr, pre);
                            local_cur.insert(addr, pre);
                            pre
                        };
                        if cur != val {
                            return Err(DagPcdError::ComplianceTrap(
                                "local RAM read observed unexpected/stale value during trace partition",
                            ));
                        }
                    }
                    SparseRamOp::Write { addr, val } => {
                        if !local_pre.contains_key(&addr) {
                            let pre = live_ram.get(&addr).copied().unwrap_or(0);
                            local_pre.insert(addr, pre);
                        }
                        local_cur.insert(addr, val);
                    }
                }
            }
            let mut slots = Vec::with_capacity(local_pre.len());
            for (&addr, &pre_val) in &local_pre {
                let post_val = local_cur[&addr];
                live_ram.insert(addr, post_val);
                slots.push(SparseBoundarySlot { addr, pre_val, post_val });
            }
            specs.push(GigacircuitShardSpec {
                shard_index,
                slots,
                ops: chunk.to_vec(),
            });
        }
        Ok((specs, live_ram))
    }

    /// Prove one parallel mutable-RAM shard in hiding `Qrom148` (or `budget`-certified) ZK:
    /// 1. Proves local mutable RAM execution `(init_local_mem -> final_local_mem)` via hiding
    ///    [`UmemTwistCo`] (`prove_umem_chain` under `ZKU1`),
    /// 2. Proves `gigacircuit_sparse_ram_shard.sembook` in hiding `SemVmZkProof`, enforcing strict
    ///    ascending address order (`prev_addr < addr`), local RMW consistency, `UmemRoot` binding,
    ///    `GF(2^320)` UFD rational accumulator `Acc_s * P_pre == P_post`, and salted 48-byte
    ///    `DRGLINK/BUS/v1` export commitment!
    pub fn prove_leaf_shard_zk(
        spec: &GigacircuitShardSpec,
        budget: DagPcdSecurityBudget,
        caller_entropy: [u8; 32],
    ) -> Result<(GigacircuitLeafShardProof, GigacircuitNodeWitness), DagPcdError> {
        let profile = budget.node_zk_profile()?;
        let twist_seed = derive_node_seed(b"panzk-zkvm/gigacircuit/twist-leaf/v1", spec.shard_index as u64, caller_entropy)?;
        let export_salt = sample_node_salt4(
            b"panzk-zkvm/gigacircuit/leaf-bus-salt/v1",
            spec.shard_index as u64,
            caller_entropy,
        )?;
        let run = Self::leaf_shard_run(spec, profile, twist_seed, export_salt)?;
        let sem_seed = derive_node_seed(b"panzk-zkvm/gigacircuit/leaf-semvm/v1", spec.shard_index as u64, caller_entropy)?;
        let sem_zk_proof = embedded_gigacircuit_shard_program()?.prove(&run.exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), sem_seed))?;

        let wit = GigacircuitNodeWitness {
            start_idx: spec.shard_index,
            end_idx: spec.shard_index + 1,
            slots: spec.slots.clone(),
            pre_dict_digest: run.pre_dict_digest,
            post_dict_digest: run.post_dict_digest,
            export_salt,
            export_bus_port: run.export_bus_port.clone(),
        };
        Ok((
            GigacircuitLeafShardProof {
                shard_index: spec.shard_index,
                budget,
                log_k: run.log_k,
                log_t: run.log_t,
                pre_umem_root: run.umem_chain.roots[0],
                post_umem_root: run.umem_chain.roots[1],
                umem_chain: run.umem_chain,
                pre_dict_digest: run.pre_dict_digest,
                post_dict_digest: run.post_dict_digest,
                export_bus_port: run.export_bus_port,
                sem_statement: run.exec.statement,
                sem_zk_proof,
            },
            wit,
        ))
    }

    /// Everything a leaf shard does before its `SemVm` proof: the hiding [`UmemTwistCo`] turn
    /// drawn from `twist_seed`, and the native execution of
    /// `gigacircuit_sparse_ram_shard.sembook` on the arena built from the turn's roots, the
    /// dictionary and `export_salt`. A function of its arguments.
    fn leaf_shard_run(
        spec: &GigacircuitShardSpec,
        profile: BinZkProfile,
        twist_seed: [u8; 32],
        export_salt: [u64; 4],
    ) -> Result<LeafShardRun, DagPcdError> {
        if spec.slots.is_empty() || spec.ops.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        for w in spec.slots.windows(2) {
            if w[0].addr >= w[1].addr {
                return Err(DagPcdError::ComplianceTrap(
                    "duplicate or unsorted address within shard boundary dictionary",
                ));
            }
        }
        let (log_k, log_t, tp, twist_layout) = shard_twist_layout(spec.slots.len(), spec.ops.len())?;
        let num_cells = 1usize << log_k;
        let num_cycles = 1usize << log_t;

        let mut init_mem = vec![0u64; num_cells];
        let mut final_mem = vec![0u64; num_cells];
        for (idx, s) in spec.slots.iter().enumerate() {
            init_mem[idx] = s.pre_val;
            final_mem[idx] = s.post_val;
        }
        let (op_records, first_ops) = shard_records(&spec.slots, &spec.ops)?;
        let mut twist_ops: Vec<TwistOp> = op_records
            .iter()
            .map(|r| if r[0] == 1 { TwistOp::Write(r[1] as u32, r[3]) } else { TwistOp::Read(r[1] as u32) })
            .collect();
        while twist_ops.len() < num_cycles {
            twist_ops.push(TwistOp::Read(0));
        }

        // 1. Prove hiding `UmemTwistCo` turn (`pre_umem_root -> post_umem_root`)!
        let (twist_wit, twist_post) = TwistWitness::execute_ops(&tp, &Init::Image(init_mem.clone()), &twist_ops)
            .map_err(|e| DagPcdError::SemVm(SemVmError::Prove(format!("Twist trace: {e:?}"))))?;
        debug_assert_eq!(twist_post, final_mem);
        let mut twist_rng = XofRng::from_seed(twist_seed);
        let umem_chain = prove_umem_chain(
            &twist_layout,
            "ram",
            &tp,
            init_mem,
            &[twist_wit],
            vec![final_mem],
            profile,
            dsig_binfield::Destination::Offchain,
            &mut twist_rng,
        )
        .map_err(|e| DagPcdError::SemVm(SemVmError::Prove(format!("UmemTwistCo prove: {e:?}"))))?;
        let pre_umem_root = umem_chain.roots[0];
        let post_umem_root = umem_chain.roots[1];
        let pre_umem = compress_giga_umem_root(pre_umem_root);
        let post_umem = compress_giga_umem_root(post_umem_root);

        // 2. The arena of `gigacircuit_sparse_ram_shard.sembook`.
        let ShardArena { arena, export_port, settled_root, pre_d, post_d } = shard_arena(
            spec.shard_index, &spec.slots, &op_records, &first_ops, pre_umem, post_umem, export_salt,
        )?;

        let prog = embedded_gigacircuit_shard_program()?;
        let exec = prog.execute(0, 0, 0, 1 << 26, [0; 4], arena)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(DagPcdError::ComplianceTrap("gigacircuit_sparse_ram_shard.sembook trapped"));
        }
        debug_assert_eq!(exec.statement.settled_root, settled_root);
        Ok(LeafShardRun {
            log_k,
            log_t,
            umem_chain,
            pre_dict_digest: pre_d,
            post_dict_digest: post_d,
            export_bus_port: export_port,
            exec,
        })
    }

    /// Merge left child `L` and right child `R` in-circuit inside `gigacircuit_sparse_ram_merge.sembook`
    /// under `budget` (`Qrom148`), algebraically cancelling `a ∈ post_L ∩ pre_R` (`post_L[a] == pre_R[a]`)
    /// in `GF(2^320)` with `0` global timestamp sorting!
    pub fn prove_merge_node_zk(
        left: &GigacircuitNodeWitness,
        right: &GigacircuitNodeWitness,
        budget: DagPcdSecurityBudget,
        node_tag: u64,
        caller_entropy: [u8; 32],
    ) -> Result<(GigacircuitMergeNodeProof, GigacircuitNodeWitness), DagPcdError> {
        if left.start_idx >= left.end_idx || left.end_idx != right.start_idx || right.start_idx >= right.end_idx {
            return Err(DagPcdError::StatementMismatch("non-contiguous left/right shard intervals in tree merge"));
        }
        let (merged_slots, merge_rows) = merge_sparse_boundaries(&left.slots, &right.slots)?;
        if merge_rows.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let (out_pre_d, out_post_d) = sparse_dict_digests(&merged_slots);
        let profile = budget.node_zk_profile()?;

        let lb_w = digest48_to_words(&left.export_bus_port.commit);
        let rb_w = digest48_to_words(&right.export_bus_port.commit);
        let mut fs_st = [0u64; 25];
        fs_st[0..6].copy_from_slice(&lb_w);
        fs_st[6..12].copy_from_slice(&rb_w);
        fs_st[12..16].copy_from_slice(&left.pre_dict_digest);
        fs_st[16..20].copy_from_slice(&right.post_dict_digest);
        fs_st[20] = 0x1F;
        fs_st[21] = 0x8000_0000_0000_0000;
        keccak_p(&mut fs_st, 12);
        let alpha = words_to_ext(fs_st[0..5].try_into().unwrap());
        let gamma = words_to_ext(fs_st[5..10].try_into().unwrap());

        let eval_acc = |slots: &[SparseBoundarySlot]| -> Result<BinExt, DagPcdError> {
            let mut pre = BinExt::ONE;
            let mut post = BinExt::ONE;
            for s in slots {
                pre *= ram_ufd_factor(alpha, gamma, s.addr, s.pre_val);
                post *= ram_ufd_factor(alpha, gamma, s.addr, s.post_val);
            }
            if pre == BinExt::ZERO {
                return Err(DagPcdError::BoundaryZeroDenominator { shard_index: left.start_idx });
            }
            Ok(post * pre.inverse())
        };
        let acc_l = eval_acc(&left.slots)?;
        let acc_r = eval_acc(&right.slots)?;
        let acc_n = eval_acc(&merged_slots)?;
        debug_assert_eq!(acc_l * acc_r, acc_n, "UFD tree-cancellation Acc_L * Acc_R == Acc_N");

        let out_salt = sample_node_salt4(b"panzk-zkvm/gigacircuit/merge-bus-salt/v1", node_tag, caller_entropy)?;
        let out_summary = giga_summary_256(left.start_idx as u64, right.end_idx as u64, out_pre_d, out_post_d);
        let out_port = ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: SCHEMA_GIGA_RAM_BUS,
            payload_words: out_summary,
            salt: out_salt,
        }
        .to_public();
        let settled_root = merge_settled_root(
            left.start_idx as u64,
            right.end_idx as u64,
            &left.export_bus_port.commit,
            &right.export_bus_port.commit,
            &out_port.commit,
        );

        // Build arena (`rootCell = 34`, words `68..72`).
        let mut arena = vec![0u64; 72];
        arena[8..12].copy_from_slice(&left.pre_dict_digest);
        arena[12..16].copy_from_slice(&left.post_dict_digest);
        arena[16..20].copy_from_slice(&right.pre_dict_digest);
        arena[20..24].copy_from_slice(&right.post_dict_digest);
        arena[24..28].copy_from_slice(&left.export_salt);
        arena[28..32].copy_from_slice(&right.export_salt);
        arena[32..36].copy_from_slice(&out_salt);
        arena[36..42].copy_from_slice(&lb_w);
        arena[42..48].copy_from_slice(&rb_w);
        arena[48..54].copy_from_slice(&digest48_to_words(&out_port.commit));
        arena[68..72].copy_from_slice(&settled_root);

        let p_chal = arena.len() / 2;
        arena.extend_from_slice(&fs_st[0..10]);
        let p_accs = arena.len() / 2;
        arena.extend_from_slice(&ext_to_words(acc_l));
        arena.extend_from_slice(&ext_to_words(acc_r));
        arena.extend_from_slice(&ext_to_words(acc_n));
        arena.push(0);
        let p_rows = arena.len() / 2;
        for row in &merge_rows {
            arena.extend_from_slice(row);
        }
        arena[0..8].copy_from_slice(&[
            left.start_idx as u64,
            left.end_idx as u64,
            right.start_idx as u64,
            right.end_idx as u64,
            merge_rows.len() as u64,
            p_rows as u64,
            p_chal as u64,
            p_accs as u64,
        ]);
        arena.resize(arena.len() + 32, 0);

        let prog = embedded_gigacircuit_merge_program()?;
        let exec = prog.execute(0, 0, 0, 1 << 26, [0; 4], arena)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(DagPcdError::ComplianceTrap("gigacircuit_sparse_ram_merge.sembook trapped"));
        }
        debug_assert_eq!(exec.statement.settled_root, settled_root);
        let sem_seed = derive_node_seed(b"panzk-zkvm/gigacircuit/merge-semvm/v1", node_tag, caller_entropy)?;
        let sem_zk_proof = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), sem_seed))?;

        let out_wit = GigacircuitNodeWitness {
            start_idx: left.start_idx,
            end_idx: right.end_idx,
            slots: merged_slots,
            pre_dict_digest: out_pre_d,
            post_dict_digest: out_post_d,
            export_salt: out_salt,
            export_bus_port: out_port.clone(),
        };
        Ok((
            GigacircuitMergeNodeProof {
                start_idx: left.start_idx,
                end_idx: right.end_idx,
                budget,
                left_bus_port: left.export_bus_port.clone(),
                right_bus_port: right.export_bus_port.clone(),
                export_bus_port: out_port,
                pre_dict_digest: out_pre_d,
                post_dict_digest: out_post_d,
                sem_statement: exec.statement,
                sem_zk_proof,
            },
            out_wit,
        ))
    }

    /// Prove a complete multi-shard mutable-RAM RMW continuation across a binary `DagPcd` tree
    /// under `budget` (`Qrom148`), with `0` global timestamp sorting!
    pub fn prove_ram_tree_zk(
        specs: &[GigacircuitShardSpec],
        budget: DagPcdSecurityBudget,
        caller_entropy: [u8; 32],
    ) -> Result<GigacircuitTreeProof, DagPcdError> {
        if specs.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let mut leaves = Vec::with_capacity(specs.len());
        let mut cur_wits = Vec::with_capacity(specs.len());
        for (i, spec) in specs.iter().enumerate() {
            if spec.shard_index != i {
                return Err(DagPcdError::StatementMismatch("non-sequential shard_index in prove_ram_tree_zk"));
            }
            let (leaf_pf, wit) = Self::prove_leaf_shard_zk(spec, budget, caller_entropy)?;
            leaves.push(leaf_pf);
            cur_wits.push(wit);
        }

        let mut merge_levels = Vec::new();
        let mut node_tag = 10_000u64;
        while cur_wits.len() > 1 {
            let mut level_pfs = Vec::new();
            let mut next_wits = Vec::with_capacity(cur_wits.len().div_ceil(2));
            for pair in cur_wits.chunks(2) {
                if pair.len() == 2 {
                    let (mpf, mwit) = Self::prove_merge_node_zk(&pair[0], &pair[1], budget, node_tag, caller_entropy)?;
                    node_tag += 1;
                    level_pfs.push(mpf);
                    next_wits.push(mwit);
                } else {
                    next_wits.push(pair[0].clone());
                }
            }
            merge_levels.push(level_pfs);
            cur_wits = next_wits;
        }
        let root = cur_wits.pop().unwrap();
        Ok(GigacircuitTreeProof {
            budget,
            leaves,
            merge_levels,
            root_slots: root.slots,
            root_pre_dict_digest: root.pre_dict_digest,
            root_post_dict_digest: root.post_dict_digest,
            root_bus_port: root.export_bus_port,
            root_export_salt: root.export_salt,
        })
    }

    /// Verify a complete [`GigacircuitTreeProof`] against `expected_budget` (`Qrom148`), enforcing
    /// every leaf's hiding `UmemTwistCo` proof, every leaf's `gigacircuit_sparse_ram_shard.sembook`
    /// proof, every internal node's `gigacircuit_sparse_ram_merge.sembook` proof, and exact
    /// 48-byte `DRGLINK/BUS/v1` commitments up the binary `DagPcd` tree!
    pub fn verify_ram_tree_zk(
        tree: &GigacircuitTreeProof,
        expected_budget: DagPcdSecurityBudget,
    ) -> Result<(), DagPcdError> {
        if tree.leaves.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        if tree.budget != expected_budget {
            return Err(DagPcdError::StatementMismatch("tree security budget mismatch"));
        }
        // Authenticate the published dictionary against the same bus port
        // that the terminal SemVM statement below is required to prove.
        let (pre, post) = sparse_dict_digests(&tree.root_slots);
        let expected = ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: SCHEMA_GIGA_RAM_BUS,
            payload_words: giga_summary_256(0, tree.leaves.len() as u64, pre, post),
            salt: tree.root_export_salt,
        }.to_public();
        let terminal = if tree.leaves.len() == 1 {
            let leaf = &tree.leaves[0];
            (leaf.pre_dict_digest, leaf.post_dict_digest)
        } else {
            let [root] = tree.merge_levels.last().map(Vec::as_slice).unwrap_or_default() else {
                return Err(DagPcdError::StatementMismatch("missing terminal RAM merge"));
            };
            (root.pre_dict_digest, root.post_dict_digest)
        };
        if expected != tree.root_bus_port || terminal != (pre, post)
            || (tree.root_pre_dict_digest, tree.root_post_dict_digest) != (pre, post)
        {
            return Err(DagPcdError::StatementMismatch("root sparse dictionary opening mismatch"));
        }
        let profile = expected_budget.node_zk_profile()?;
        let shard_prog = embedded_gigacircuit_shard_program()?;
        let merge_prog = embedded_gigacircuit_merge_program()?;

        let mut cur_frontier: Vec<(usize, usize, ZoleanBusPort)> = Vec::with_capacity(tree.leaves.len());
        for (i, leaf) in tree.leaves.iter().enumerate() {
            if leaf.shard_index != i || leaf.budget != expected_budget {
                return Err(DagPcdError::StatementMismatch("leaf shard index or budget mismatch"));
            }
            if leaf.export_bus_port.direction != BusPortDir::Export
                || leaf.export_bus_port.schema != SCHEMA_GIGA_RAM_BUS
            {
                return Err(DagPcdError::BusLinkMismatch("invalid leaf GIGARAM1 bus port"));
            }
            let tp = twist_params(leaf.log_k, leaf.log_t)
                .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("{e:?}"))))?;
            let segs: Vec<(String, usize)> = twist_segments(&tp)
                .iter()
                .map(|(s, v)| (format!("ram/{s}"), *v))
                .collect();
            let seg_refs: Vec<(&str, usize)> = segs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
            let layout = Layout::new(&seg_refs)
                .map_err(|e| DagPcdError::SemVm(SemVmError::Layout(format!("{e:?}"))))?;
            verify_umem_chain(&layout, "ram", &tp, &leaf.umem_chain, profile, dsig_binfield::Destination::Offchain)
                .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("UmemTwistCo verify: {e:?}"))))?;
            if leaf.umem_chain.roots.len() != 2
                || leaf.umem_chain.roots[0] != leaf.pre_umem_root
                || leaf.umem_chain.roots[1] != leaf.post_umem_root
            {
                return Err(DagPcdError::BusLinkMismatch("UmemTwistCo roots mismatch leaf shard roots"));
            }
            let pre_umem = compress_giga_umem_root(leaf.pre_umem_root);
            let post_umem = compress_giga_umem_root(leaf.post_umem_root);
            let want_settled = shard_settled_root(pre_umem, post_umem, &leaf.export_bus_port.commit);
            let st = &leaf.sem_statement;
            if st.outcome != SemOutcome::Ok || st.entry_region != 0 || st.arg0 != 0 || st.arg1 != 0 || st.settled_root != want_settled {
                return Err(DagPcdError::StatementMismatch("leaf shard statement pins or settled_root mismatch"));
            }
            shard_prog.verify(st, &leaf.sem_zk_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;
            cur_frontier.push((i, i + 1, leaf.export_bus_port.clone()));
        }

        for level in &tree.merge_levels {
            let mut pf_iter = level.iter();
            let mut next_frontier = Vec::with_capacity(cur_frontier.len().div_ceil(2));
            for pair in cur_frontier.chunks(2) {
                if pair.len() == 2 {
                    let mpf = pf_iter
                        .next()
                        .ok_or(DagPcdError::BusLinkMismatch("missing merge proof at tree level"))?;
                    if mpf.budget != expected_budget
                        || mpf.start_idx != pair[0].0
                        || pair[0].1 != pair[1].0
                        || mpf.end_idx != pair[1].1
                    {
                        return Err(DagPcdError::StatementMismatch("merge node interval or budget mismatch"));
                    }
                    if mpf.left_bus_port != pair[0].2
                        || mpf.right_bus_port != pair[1].2
                        || mpf.export_bus_port.direction != BusPortDir::Export
                        || mpf.export_bus_port.schema != SCHEMA_GIGA_RAM_BUS
                    {
                        return Err(DagPcdError::BusLinkMismatch("merge node DRGLINK/BUS/v1 edge mismatch"));
                    }
                    let want_settled = merge_settled_root(
                        mpf.start_idx as u64,
                        mpf.end_idx as u64,
                        &mpf.left_bus_port.commit,
                        &mpf.right_bus_port.commit,
                        &mpf.export_bus_port.commit,
                    );
                    let st = &mpf.sem_statement;
                    if st.outcome != SemOutcome::Ok || st.entry_region != 0 || st.arg0 != 0 || st.arg1 != 0 || st.settled_root != want_settled {
                        return Err(DagPcdError::StatementMismatch("merge node settled_root mismatch"));
                    }
                    merge_prog.verify(st, &mpf.sem_zk_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;
                    next_frontier.push((mpf.start_idx, mpf.end_idx, mpf.export_bus_port.clone()));
                } else {
                    next_frontier.push(pair[0].clone());
                }
            }
            if pf_iter.next().is_some() {
                return Err(DagPcdError::BusLinkMismatch("extraneous merge proof at tree level"));
            }
            cur_frontier = next_frontier;
        }

        if cur_frontier.len() != 1
            || cur_frontier[0].0 != 0
            || cur_frontier[0].1 != tree.leaves.len()
            || cur_frontier[0].2 != tree.root_bus_port
        {
            return Err(DagPcdError::BusLinkMismatch("tree root frontier mismatch"));
        }
        Ok(())
    }

    /// Fold RAM shards into a fixed-arity parallel frontier. The host checks
    /// the shard and companion Twist proofs. The recursive post-state commits
    /// to ordered child digests, independently of the merged sparse dictionary.
    pub fn fold_leaves_into_closed_fixed_point_zk(
        tree: &GigacircuitTreeProof,
        caller_entropy: [u8; 32],
    ) -> Result<ClosedFixedPointProof, DagPcdError> {
        Self::fold_leaves_with_book(tree, caller_entropy, None)
    }

    /// The registered book itself decides each leaf PCS suffix. The issuer
    /// does not preflight the entire source tree, and the receiver selects
    /// the same book independently from the resulting receipt.
    pub fn fold_leaves_into_closed_fixed_point_zk_registered(
        tree: &GigacircuitTreeProof,
        caller_entropy: [u8; 32],
        registration: &FixedPointRegistration,
    ) -> Result<ClosedFixedPointProof, DagPcdError> {
        Self::fold_leaves_with_book(tree, caller_entropy, Some(registration))
    }

    fn fold_leaves_with_book(
        tree: &GigacircuitTreeProof,
        caller_entropy: [u8; 32],
        registration: Option<&FixedPointRegistration>,
    ) -> Result<ClosedFixedPointProof, DagPcdError> {
        if registration.is_none() { Self::verify_ram_tree_zk(tree, tree.budget)?; }
        let leaf_prog = embedded_gigacircuit_shard_program()?;
        fn prove_node(
            leaf_prog: &SemVmProgram,
            budget: DagPcdSecurityBudget,
            children: &[FixedPointChildInput<'_>],
            seed: [u8; 32],
            registration: Option<&FixedPointRegistration>,
        ) -> Result<ClosedFixedPointProof, DagPcdError> {
            let (proof, _) = if let Some(registration) = registration {
                ClosedFixedPointRecursiveProver::prove_step_zk_registered(
                    leaf_prog, budget, false, children, &[], seed, registration,
                )?
            } else {
                ClosedFixedPointRecursiveProver::prove_step_zk(
                    leaf_prog, budget, false, children, &[], seed,
                )?
            };
            Ok(proof)
        }
        let mid = tree.leaves.len() / 2;
        if mid == 0 {
            let l0 = &tree.leaves[0];
            let c0 = FixedPointChildInput::Leaf {
                program: leaf_prog,
                statement: &l0.sem_statement,
                zk_proof: &l0.sem_zk_proof,
                pre_state: l0.pre_dict_digest,
                post_state: l0.post_dict_digest,
                vp_settled_root: None,
                twist_turn: Some(ChildTwistTurnInput {
                    log_k: l0.log_k,
                    log_t: l0.log_t,
                    turn_idx: 0,
                    turn_proof: &l0.umem_chain.turns[0],
                }),
            };
            return prove_node(leaf_prog, tree.budget, &[c0], caller_entropy, registration);
        }

        fn mk_leaf_inputs<'a>(slice: &'a [GigacircuitLeafShardProof], leaf_prog: &'a SemVmProgram) -> Vec<FixedPointChildInput<'a>> {
            slice
                .iter()
                .map(|l| FixedPointChildInput::Leaf {
                    program: leaf_prog,
                    statement: &l.sem_statement,
                    zk_proof: &l.sem_zk_proof,
                    pre_state: l.pre_dict_digest,
                    post_state: l.post_dict_digest,
                    vp_settled_root: None,
                    twist_turn: Some(ChildTwistTurnInput {
                        log_k: l.log_k,
                        log_t: l.log_t,
                        turn_idx: 0,
                        turn_proof: &l.umem_chain.turns[0],
                    }),
                })
                .collect()
        }

        // The ordinary path checks the full source tree first. The registered
        // path carries leaf PCS evidence into the book; Twist remains a
        // separate native preflight in either path.
        let left_inputs = mk_leaf_inputs(&tree.leaves[..mid], leaf_prog);
        let right_inputs = mk_leaf_inputs(&tree.leaves[mid..], leaf_prog);
        let ent_l = derive_node_seed(b"panzk-zkvm/gigacircuit/fp-left/v1", 1, caller_entropy)?;
        let ent_r = derive_node_seed(b"panzk-zkvm/gigacircuit/fp-right/v1", 2, caller_entropy)?;
        let fp_left = prove_node(leaf_prog, tree.budget, &left_inputs, ent_l, registration)?;
        let fp_right = prove_node(leaf_prog, tree.budget, &right_inputs, ent_r, registration)?;

        #[cfg(test)]
        {
            let v = crate::fixed_point_recursion::FixedPointVerifier::new(leaf_prog)?;
            for (node, shards) in [(&fp_left, &tree.leaves[..mid]), (&fp_right, &tree.leaves[mid..])] {
                let regions: usize = shards.iter().map(|l| l.sem_zk_proof.regions.inner().num_regions()).sum();
                let claims: usize = node.root_matrix_claims.iter().map(|g| g.num_source_claims).sum();
                assert_eq!(claims, 2 * regions);
                eprintln!("depth1 sources={claims} groups={} receipt={}",
                    node.root_matrix_claims.len(), v.encode_receipt(node).unwrap().len());
            }
        }
        // At depth two the inputs are the two folded sets of matrix claims.
        let rec_inputs = [
            FixedPointChildInput::Recursive {
                child_fixed_point: &fp_left,
                vp_settled_root: None,
            },
            FixedPointChildInput::Recursive {
                child_fixed_point: &fp_right,
                vp_settled_root: None,
            },
        ];
        let ent_root = derive_node_seed(b"panzk-zkvm/gigacircuit/fp-root/v1", 3, caller_entropy)?;
        prove_node(leaf_prog, tree.budget, &rec_inputs, ent_root, registration)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fixed_point_recursion::fixed_point_semvm_verifier_program;

    /// The shard book run on an arena laid out from the given dictionary and op records.
    fn shard_outcome(
        slots: &[SparseBoundarySlot],
        ops: &[[u64; 8]],
        first_ops: &[u64],
        patch: impl FnOnce(&mut Vec<u64>),
    ) -> SemOutcome {
        let mut a = shard_arena(0, slots, ops, first_ops, [1, 2, 3, 4], [5, 6, 7, 8], [9; 4]).unwrap();
        patch(&mut a.arena);
        let prog = embedded_gigacircuit_shard_program().unwrap();
        prog.execute(0, 0, 0, 1 << 20, [0; 4], a.arena).unwrap().statement.outcome
    }

    const A0: u64 = 0x1000;
    const A1: u64 = 0x2000;

    /// A three-op trace on one address (100 -> 7 -> 999, the read between the writes) and one
    /// write on a second, with the records the prover lays out for it.
    fn chain_fixture() -> (Vec<SparseBoundarySlot>, Vec<[u64; 8]>, Vec<u64>) {
        use SparseRamOp::{Read, Write};
        let slots = vec![
            SparseBoundarySlot { addr: A0, pre_val: 100, post_val: 999 },
            SparseBoundarySlot { addr: A1, pre_val: 5, post_val: 6 },
        ];
        let trace = [
            Write { addr: A0, val: 7 },
            Write { addr: A1, val: 6 },
            Read { addr: A0, val: 7 },
            Write { addr: A0, val: 999 },
        ];
        let (records, first_ops) = shard_records(&slots, &trace).unwrap();
        (slots, records, first_ops)
    }

    /// The shard book accepts the records of a trace, and traps on each way of presenting ops
    /// that are not one chain per address from its pre value to its post value. Each case changes
    /// the honest records in one place and keeps every other row check satisfied where it can.
    #[test]
    fn shard_book_accepts_a_trace_and_refuses_each_broken_chain() {
        let (slots, records, first_ops) = chain_fixture();
        let run = |slots: &[SparseBoundarySlot], r: &[[u64; 8]], f: &[u64]| shard_outcome(slots, r, f, |_| ());
        assert_eq!(run(&slots, &records, &first_ops), SemOutcome::Ok);
        // (isW, slot, addr, val, curV, prev1, next1): ops 0, 2, 3 are the chain of slot 0.
        assert_eq!(records[2], [0, 0, A0, 7, 7, 1, 4, 0]);
        let with = |edit: &dyn Fn(&mut Vec<[u64; 8]>, &mut Vec<u64>)| {
            let (mut r, mut f) = (records.clone(), first_ops.clone());
            edit(&mut r, &mut f);
            run(&slots, &r, &f)
        };
        let cases: [(&str, &dyn Fn(&mut Vec<[u64; 8]>, &mut Vec<u64>)); 12] = [
            // The next op starts from the forged value, so only the read's own row objects.
            ("a read of a value the address never held", &|r, _| {
                r[2][3] = 5555; r[2][4] = 5555; r[3][4] = 5555;
            }),
            // Two whole chains from the one pre value: op 0 alone, and ops 2 and 3. Every row
            // check passes except that the dictionary names op 0, not op 2, as the first.
            ("a second chain from the pre value", &|r, _| {
                r[0] = [1, 0, A0, 999, 100, 0, 0, 0];
                r[2] = [0, 0, A0, 100, 100, 0, 4, 0];
                r[3] = [1, 0, A0, 999, 100, 3, 0, 0];
            }),
            ("the same two chains with the dictionary naming the second", &|r, f| {
                r[0] = [1, 0, A0, 999, 100, 0, 0, 0];
                r[2] = [0, 0, A0, 100, 100, 0, 4, 0];
                r[3] = [1, 0, A0, 999, 100, 3, 0, 0];
                f[0] = 2;
            }),
            ("two ops after the same op: the last write follows op 0 and skips op 2", &|r, _| {
                r[3][4] = 7; r[3][5] = 1;
            }),
            ("a previous op that comes later", &|r, _| r[2][5] = 4),
            ("a previous op outside the list", &|r, _| r[2][5] = 1000),
            ("a previous op on another address", &|r, _| { r[2][5] = 2; r[2][3] = 6; r[2][4] = 6; }),
            ("a wrong final value behind a next op outside the list", &|r, _| { r[3][3] = 998; r[3][6] = 5; }),
            ("a last op that leaves another value than the post value", &|r, _| r[3][3] = 998),
            ("a chain cut short: op 2 presented as last", &|r, _| r[2][6] = 0),
            ("a first op outside the list", &|_, f| f[1] = 4),
            ("a first op on another address", &|_, f| f[1] = 0),
        ];
        for (name, edit) in cases {
            assert_eq!(with(edit), SemOutcome::Trap, "{name}");
        }
        // The dictionary: one address twice (each copy with a whole chain of its own), then two
        // addresses out of order.
        let twice = [
            SparseBoundarySlot { addr: A0, pre_val: 100, post_val: 125 },
            SparseBoundarySlot { addr: A0, pre_val: 100, post_val: 150 },
        ];
        let two_chains = [[1, 0, A0, 125, 100, 0, 0, 0], [1, 1, A0, 150, 100, 0, 0, 0]];
        assert_eq!(run(&twice, &two_chains, &[0, 1]), SemOutcome::Trap, "one address in two slots");
        let apart = [twice[0], SparseBoundarySlot { addr: A1, ..twice[1] }];
        let mut apart_chains = two_chains;
        apart_chains[1][2] = A1;
        assert_eq!(run(&apart, &apart_chains, &[0, 1]), SemOutcome::Ok);
        let unsorted = [apart[1], apart[0]];
        let mut unsorted_chains = apart_chains;
        (unsorted_chains[0][1], unsorted_chains[1][1]) = (1, 0);
        assert_eq!(run(&unsorted, &unsorted_chains, &[1, 0]), SemOutcome::Trap, "addresses out of order");
    }

    /// Each settled root depends on every word of every commitment it is taken over.
    #[test]
    fn settled_roots_bind_every_commitment_word() {
        let digest = |seed: u8| -> BinDigest { core::array::from_fn(|i| seed.wrapping_mul(31).wrapping_add(i as u8)) };
        let (l, r, o) = (digest(1), digest(2), digest(3));
        let merge = merge_settled_root(4, 9, &l, &r, &o);
        let shard = shard_settled_root([1, 2, 3, 4], [5, 6, 7, 8], &o);
        for byte in 0..48 {
            let flip = |d: &BinDigest| { let mut d = *d; d[byte] ^= 1; d };
            assert_ne!(merge_settled_root(4, 9, &flip(&l), &r, &o), merge, "left byte {byte}");
            assert_ne!(merge_settled_root(4, 9, &l, &flip(&r), &o), merge, "right byte {byte}");
            assert_ne!(merge_settled_root(4, 9, &l, &r, &flip(&o)), merge, "out byte {byte}");
            assert_ne!(shard_settled_root([1, 2, 3, 4], [5, 6, 7, 8], &flip(&o)), shard, "bus byte {byte}");
        }
        for w in 0..4 {
            let mut pre = [1, 2, 3, 4];
            pre[w] ^= 1;
            assert_ne!(shard_settled_root(pre, [5, 6, 7, 8], &o), shard);
            let mut post = [5, 6, 7, 8];
            post[w] ^= 1;
            assert_ne!(shard_settled_root([1, 2, 3, 4], post, &o), shard);
        }
    }

    // Spawned explicitly below. Only the expected public frontier crosses
    // separately from the receipt. The book and budget come from this binary.
    #[test]
    #[ignore = "requires the parent fixture's public frontier and stdin receipt"]
    fn fixed_point_cold_reader() {
        use std::io::Read;
        let expected: Vec<u64> = std::env::var("DREGG_TEST_FRONTIER").unwrap()
            .split(',').map(|w| w.parse().unwrap()).collect();
        let mut wire = Vec::new();
        std::io::stdin().read_to_end(&mut wire).unwrap();
        let start = std::time::Instant::now();
        let book = embedded_gigacircuit_shard_program().unwrap();
        let verifier = crate::fixed_point_recursion::FixedPointVerifier::new(book).unwrap();
        verifier.verify_receipt(
            &wire,
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            expected[..4].try_into().unwrap(),
            expected[4..].try_into().unwrap(),
        ).expect("cold receipt verification");
        eprintln!("cold registry + verify {:?}", start.elapsed());
        println!("cold receipt accepted");
    }

    #[test]
    fn gigacircuit_sparse_ram_qrom148_tree_cancellation_and_depth2_fixed_point_self_recursion() {
        let a0: u64 = 0x0000_1000_0000_0040;
        let a1: u64 = 0x0000_7FFF_8000_0108;
        let a2: u64 = 0x1234_5678_9ABC_DEF0;
        let a3: u64 = 0xDEAD_BEEF_CAFE_0008;

        let mut init_ram = BTreeMap::new();
        init_ram.insert(a0, 100);
        init_ram.insert(a1, 200);

        // 16 RMW operations partitioned across 4 parallel shards (4 ops/shard, 0 global timestamp sort):
        let ops = vec![
            // Shard 0: mutates a0 (100 -> 125 -> 150) and a1 (200 -> 250)
            SparseRamOp::Read { addr: a0, val: 100 },
            SparseRamOp::Write { addr: a0, val: 125 },
            SparseRamOp::Write { addr: a0, val: 150 },
            SparseRamOp::Write { addr: a1, val: 250 },
            // Shard 1: reads a0=150 from Shard 0, writes a0=999, initializes & reads a2=777
            SparseRamOp::Read { addr: a0, val: 150 },
            SparseRamOp::Write { addr: a0, val: 999 },
            SparseRamOp::Write { addr: a2, val: 777 },
            SparseRamOp::Read { addr: a2, val: 777 },
            // Shard 2: reads a1=250 from Shard 0 (untouched by Shard 1!), writes a1=500, mutates a2 (777 -> 888)
            SparseRamOp::Read { addr: a1, val: 250 },
            SparseRamOp::Write { addr: a1, val: 500 },
            SparseRamOp::Read { addr: a2, val: 777 },
            SparseRamOp::Write { addr: a2, val: 888 },
            // Shard 3: reads latest (a0=999, a1=500, a2=888), writes sum 2387 to a3, updates a0
            SparseRamOp::Read { addr: a0, val: 999 },
            SparseRamOp::Read { addr: a1, val: 500 },
            SparseRamOp::Read { addr: a2, val: 888 },
            SparseRamOp::Write { addr: a3, val: 999 + 500 + 888 },
        ];

        let (specs, final_ram) =
            GigacircuitSparseRamSharder::partition_ram_trace(&init_ram, &ops, 4).expect("partition");
        assert_eq!(specs.len(), 4);
        assert_eq!(final_ram[&a0], 999);
        assert_eq!(final_ram[&a1], 500);
        assert_eq!(final_ram[&a2], 888);
        assert_eq!(final_ram[&a3], 2387);

        // 1. Prove & verify 4-shard mutable-RAM binary `DagPcd` tree in hiding `Qrom148` ZK!
        let budget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
        let tree = GigacircuitSparseRamSharder::prove_ram_tree_zk(&specs, budget, [0x42; 32])
            .expect("prove 4-shard Qrom148 Gigacircuit sparse-RAM tree");
        assert_eq!(tree.leaves.len(), 4);
        assert_eq!(tree.merge_levels.len(), 2);
        // Root boundary dictionary contains ONLY the 4 distinct touched addresses (< 16 total ops!):
        assert_eq!(tree.root_slots.len(), 4);
        assert_eq!(
            tree.root_slots,
            vec![
                SparseBoundarySlot { addr: a0, pre_val: 100, post_val: 999 },
                SparseBoundarySlot { addr: a1, pre_val: 200, post_val: 500 },
                SparseBoundarySlot { addr: a2, pre_val: 0, post_val: 888 },
                SparseBoundarySlot { addr: a3, pre_val: 0, post_val: 2387 },
            ]
        );
        let mut changed = tree.clone();
        changed.root_slots[0].post_val ^= 1;
        (changed.root_pre_dict_digest, changed.root_post_dict_digest) = sparse_dict_digests(&changed.root_slots);
        changed.merge_levels.last_mut().unwrap()[0].post_dict_digest = changed.root_post_dict_digest;
        assert!(GigacircuitSparseRamSharder::verify_ram_tree_zk(&changed, budget).is_err());
        drop(changed);
        let mut changed = tree.clone();
        changed.merge_levels.last_mut().unwrap()[0].pre_dict_digest[0] ^= 1;
        assert!(GigacircuitSparseRamSharder::verify_ram_tree_zk(&changed, budget).is_err());
        drop(changed);
        GigacircuitSparseRamSharder::verify_ram_tree_zk(&tree, budget)
            .expect("verify 4-shard Qrom148 Gigacircuit sparse-RAM tree");

        // Bypass the tree convenience verifier for this one control. The
        // parallel fixed-point book must reject a complete child opening
        // whose PCS Merkle sibling changed, after the issuer records its
        // transcript without a native PCS decision.
        if crate::fixed_point_recursion::fixed_point_semvm_verifier_program()
            .unwrap()
            .name()
            == "fixed_point_with_parallel_opening"
        {
            let leaf_prog = embedded_gigacircuit_shard_program().unwrap();
            let mut changed = tree.leaves[0].sem_zk_proof.clone();
            let dsig_slab::zk::ZkSlabOpening::Uniform(op) = &mut changed.opening;
            op.pcs.openings[0].siblings[0][0] ^= 1;
            let inputs = [0usize, 1].map(|i| {
                let leaf = &tree.leaves[i];
                FixedPointChildInput::Leaf {
                    program: leaf_prog,
                    statement: &leaf.sem_statement,
                    zk_proof: if i == 0 { &changed } else { &leaf.sem_zk_proof },
                    pre_state: leaf.pre_dict_digest,
                    post_state: leaf.post_dict_digest,
                    vp_settled_root: None,
                    twist_turn: Some(ChildTwistTurnInput {
                        log_k: leaf.log_k,
                        log_t: leaf.log_t,
                        turn_idx: 0,
                        turn_proof: &leaf.umem_chain.turns[0],
                    }),
                }
            });
            let err = ClosedFixedPointRecursiveProver::prove_step_zk(
                leaf_prog,
                budget,
                false,
                &inputs,
                &[],
                [0x78; 32],
            )
            .err()
            .expect("altered child PCS cannot enter the fixed-point proof");
            assert!(
                matches!(
                    err,
                    DagPcdError::ComplianceTrap(
                        "fixed_point_semvm_verifier.sembook trapped on execution"
                    )
                ),
                "unexpected early rejection {err:?}"
            );
            eprintln!("parallel leaf child opening refused inside emitted book");
        }

        // 2. Fold four host-checked shards through two levels of the fixed-point book.
        let start = std::time::Instant::now();
        let mut fp_root =
            GigacircuitSparseRamSharder::fold_leaves_into_closed_fixed_point_zk(&tree, [0x77; 32])
                .expect("depth-2 closed fixed-point Qrom148 proof");
        let demo = std::env::var_os("DSIG_FP_EVERYDAY80").is_some_and(|v| v == "1");
        eprintln!("depth2 fold tree elapsed {:?} (includes extra terminal demo={demo})", start.elapsed());
        // This parallel tree commits the first pre-state and the ordered
        // binary reduction of all four post-states, not the merged dictionary.
        let combine = |a: [u64; 4], b: [u64; 4]| ts12([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]);
        let pre = tree.leaves[0].pre_dict_digest;
        let post = |i: usize| tree.leaves[i].post_dict_digest;
        let expected = combine(combine(post(0), post(1)), combine(post(2), post(3)));
        drop(tree);
        let mut sizes = Vec::new();
        let wire = fp_root.zk_proof.encode_with_sizes(|name, bytes| sizes.push((name, bytes)));
        assert_eq!(sizes.iter().map(|(_, bytes)| bytes).sum::<usize>(), wire.len());
        eprintln!("depth2 wire sections {sizes:?}");
        let proof = &fp_root.zk_proof;
        let regions = proof.regions.inner();
        eprintln!("depth2 regions={} shared_outer={} inner_rounds={} batch_bytes={}",
            regions.num_regions(), regions.outer.len(),
            regions.inners.iter().map(Vec::len).sum::<usize>(), proof.opening.batch_byte_len());
        for (name, link) in proof.arena_link.iter().map(|l| ("arena", l))
            .chain(proof.exec_links.iter().map(|l| ("exec", l))) {
            let inner = link.inner();
            eprintln!("depth2 {name} sharing {:?}", inner.shared_host_cost());
            eprintln!("depth2 {name} hosts={} target_batches={} payload={} hiding={}",
                inner.hosts.len(), inner.target_batches.len(), inner.byte_len(), link.added_bytes());
        }
        fp_root.zk_proof = SemVmZkProof::from_bytes(&wire).expect("decode the terminal SemVM proof");
        eprintln!("depth2 semvm_wire={} opening={} matrix_groups={}",
            wire.len(), fp_root.zk_proof.opening.byte_len(), fp_root.root_matrix_claims.len());
        let leaf_prog = embedded_gigacircuit_shard_program().unwrap();

        // Confirm `fixed_point_semvm_verifier` itself exercised all multi-coprocessor families
        // (`RaggedSimdWordAnd`, `SimdBinExtMul`, `PointerLink`, `AdjacentLink`, `KeccakInPlace`,
        // `AlignedLink`, `Wiring`, `Channel`; aligned-sponge companions are regions of the batch)!
        assert!(fp_root.zk_proof.regions.inner().num_regions() >= 10);
        assert!(!fp_root.zk_proof.fields.is_empty());
        assert!(fp_root.zk_proof.arena_link.is_some());
        assert!(fp_root.zk_proof.adjacent.is_some());
        assert!(fp_root.zk_proof.perm.is_some());
        let shape = &fp_root.zk_proof.trace_shape;
        assert!(fp_root.zk_proof.regions.inner().num_regions()
            > 1 + shape.region_lane_vars.iter().flatten().count() + usize::from(shape.hash_log_instances.is_some()));
        assert!(fp_root.zk_proof.aligned.is_some());
        assert_eq!(fp_root.zk_proof.channels.len(), 1);

        let verifier = crate::fixed_point_recursion::FixedPointVerifier::new(leaf_prog).unwrap();
        verifier.verify(&fp_root, budget, pre, expected).expect("independent book verification");
        let mut receipt = verifier.encode_receipt(&fp_root).expect("encode public frontier");
        eprintln!("depth2 receipt={} overhead={}", receipt.len(), receipt.len() - wire.len());
        {
            use std::io::Write;
            use std::process::{Command, Stdio};
            let frontier = pre.iter().chain(&expected).map(u64::to_string).collect::<Vec<_>>().join(",");
            let mut reader = Command::new(std::env::current_exe().unwrap())
                .args(["--ignored", "fixed_point_cold_reader", "--nocapture"])
                .env("DREGG_TEST_FRONTIER", frontier)
                .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            reader.stdin.take().unwrap().write_all(&receipt).unwrap();
            let out = reader.wait_with_output().unwrap();
            assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("cold receipt accepted"));
        }
        assert!(verifier.verify_receipt(&receipt[..receipt.len()-1], budget, pre, expected).is_err());
        receipt.push(0);
        assert!(verifier.verify_receipt(&receipt, budget, pre, expected).is_err());
        receipt.pop();
        receipt[8] ^= 1; // registered leaf book
        assert!(verifier.verify_receipt(&receipt, budget, pre, expected).is_err());
        let mut tampered_fp = fp_root.clone();
        tampered_fp.root_matrix_claims[0].root_claim.claimed_val += dsig_binfield::BinExt::ONE;
        let altered = verifier.encode_receipt(&tampered_fp).unwrap();
        assert!(verifier.verify_receipt(&altered, budget, pre, expected).is_err());
        tampered_fp.clone_from(&fp_root);
        tampered_fp.post_state[0] ^= 1;
        assert!(verifier.verify(&tampered_fp, budget, pre, tampered_fp.post_state).is_err());
        assert!(verifier.verify(&fp_root, budget, pre, tampered_fp.post_state).is_err());
        let low_budget = DagPcdSecurityBudget::new(128, 0);
        assert!(verifier.verify(&fp_root, low_budget, pre, expected).is_err());

        // 3. Negative Tooth A: Stale cross-shard read (`Shard 1` reads stale `a0 = 100` after `Shard 0` wrote `a0 = 150`)!
        let stale_right = vec![SparseBoundarySlot { addr: a0, pre_val: 100, post_val: 999 }];
        assert!(
            merge_sparse_boundaries(&specs[0].slots, &stale_right).is_err(),
            "stale cross-shard read must fail merge_sparse_boundaries"
        );
        // Also verify in-circuit `gigacircuit_sparse_ram_merge.sembook` deterministically TRAPS (`SemOutcome::Trap`)
        // when fed a `BothLR` (`prov = 3`) row with `midL = 150 != midR = 100`!
        let merge_prog = embedded_gigacircuit_merge_program().unwrap();
        let mut bad_merge_arena = vec![0u64; 128];
        bad_merge_arena[0..8].copy_from_slice(&[0, 1, 1, 2, 1, 46, 36, 42]);
        // Row at cell 46 (word 92): `[addr=a0, prov=3 (BothLR), preV=100, midL=150, midR=100, postV=999]`
        bad_merge_arena[92..98].copy_from_slice(&[a0, 3, 100, 150, 100, 999]);
        let bad_merge_exec = merge_prog.execute(0, 0, 0, 1 << 20, [0; 4], bad_merge_arena).unwrap();
        assert_eq!(
            bad_merge_exec.statement.outcome,
            SemOutcome::Trap,
            "gigacircuit_sparse_ram_merge.sembook must trap in-circuit on stale read midL != midR"
        );

        // 4. Negative Tooth B: Duplicate address within shard boundary dictionary traps both Rust & in-circuit!
        let dup_spec = GigacircuitShardSpec {
            shard_index: 0,
            slots: vec![
                SparseBoundarySlot { addr: a0, pre_val: 100, post_val: 125 },
                SparseBoundarySlot { addr: a0, pre_val: 125, post_val: 150 },
            ],
            ops: vec![
                SparseRamOp::Write { addr: a0, val: 125 },
                SparseRamOp::Write { addr: a0, val: 150 },
            ],
        };
        assert!(
            GigacircuitSparseRamSharder::prove_leaf_shard_zk(&dup_spec, budget, [0x11; 32]).is_err(),
            "duplicate within-shard boundary address must be rejected"
        );
        // 5. Negative Tooth C: `fixed_point_semvm_verifier.sembook` traps in-circuit on degraded
        //    `Qrom148` budget header (`target=128, headroom=20` with `reqProf=1 (Standard128)` downgrade)!
        let fp_prog = fixed_point_semvm_verifier_program().unwrap();
        let mut bad_fp_arena = vec![0u64; 256];
        // `targetBits=128, headroomBits=20 => reqQrom=148 > 128`, but `reqProf=1, reqTag=1` (downgrade!):
        bad_fp_arena[0..16].copy_from_slice(&[128, 20, 1, 1, 1, 30, 64, 40, 1, 50, 1, 55, 0, 0, 1, 58]);
        // Minimal valid 1-block duplex reset with `FORMAT_WORD` so Region 1 succeeds and Region 0/3 catches downgrade:
        bad_fp_arena[60..64].copy_from_slice(&[1, 1, 0, 0]);
        bad_fp_arena[64] = dsig_binfield::transcript::FORMAT_WORD;
        let bad_fp_exec = fp_prog.execute(0, 0, 0, 1 << 20, [0; 4], bad_fp_arena).unwrap();
        assert_eq!(
            bad_fp_exec.statement.outcome,
            SemOutcome::Trap,
            "fixed_point_semvm_verifier.sembook must trap in-circuit on Qrom148 profile downgrade"
        );
    }
}
