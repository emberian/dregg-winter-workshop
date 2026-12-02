// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Vulkan port of the fused K-loop `dpw_mine` miner for PTQ1_0 ternary weights (`shaders/dpw_mine.comp`).
//!
//! The GPU computes, per prime plane `p` and `128 x 128` output tile `(i, j)`, every slab product
//! `M_{i,l,j} = [A'_l | P_l] [W_l ; F_{R,j}] mod p` with `P_l = A'_l F_{L,l}`, which equals `A'_l B'_l` for the noised
//! weight `B' = W + F_L F_R` without forming `B'`. `W` is read as PTQ1_0 blocks (28 bytes per 128 trits) times an
//! integer group scale `q`, so the weight is uploaded once and shared by every plane. The transcript (sub-tile
//! bytes, tickets, best ticket and its coordinates, winner count, `C'`) is bit-identical to
//! [`crate::cheater::mine_plane_fused`] on `B' = (W mod p) + F_L F_R`.
//!
//! This module holds the host side: the PTQ1_0 codec, the per-plane operands (`A'`, `P`, `F_R`, header midstate,
//! NH key), a CPU model of the kernel's exact dataflow ([`mine_plane_ptq1_cpu`]) and the Vulkan driver
//! ([`VulkanMiner`]).

use crate::cheater::noised_a;
use crate::field::Prime;
use crate::par::par_map;
use crate::pouw::*;
use crate::vulkan_ffi::{GpuBuffer, PipeId, VkCompute};
use crate::xof::{keccak_p12, RATE};

pub const TILE: usize = 128;
pub const TM_VARIANTS: [usize; 4] = [16, 32, 64, 128];
pub const PTQ1_BLOCK_BYTES: usize = 28;
const BINDINGS: u32 = 8;
const PUSH_BYTES: usize = 48;

const F_HASH: u32 = 1;
const F_RUNSUM: u32 = 2;
const F_Q: u32 = 4;
const F_NH: u32 = 8;
const F_WONLY: u32 = 16;

// ---------------------------------------------------------------------------------------------------------
// PTQ1_0 codec (`qs[24]`: 16 bytes x 5 trits, 8 bytes x 5 trits; `qh[2]`: 2 bytes x 4 trits; fp16 `d`)
// ---------------------------------------------------------------------------------------------------------

/// Trit `e` (`0..128`) of a PTQ1_0 block, in `{-1, 0, 1}`.
#[inline]
pub fn ptq1_0_trit(blk: &[u8], e: usize) -> i8 {
    let (b, n) = if e < 80 {
        (blk[e & 15], e >> 4)
    } else if e < 120 {
        (blk[16 + ((e - 80) & 7)], (e - 80) >> 3)
    } else {
        (blk[24 + ((e - 120) & 1)], (e - 120) >> 1)
    };
    const PW: [u32; 5] = [1, 3, 9, 27, 81];
    let q = (b as u32 * PW[n]) & 255;
    ((q * 3) >> 8) as i8 - 1
}

/// `ceil(v * 256 / 243)` for a base-3 number `v < 243` whose first digit is most significant.
#[inline]
fn ptq1_pack(digits: impl Iterator<Item = i8>) -> u8 {
    let v = digits.fold(0u16, |acc, t| acc * 3 + (t + 1) as u16);
    ((v * 256 + 242) / 243) as u8
}

/// Encode 128 trits and an fp16 scale `d` into a PTQ1_0 block (the layout of `quantize_row_ptq1_0_ref`).
pub fn ptq1_0_encode(trits: &[i8; 128], d_f16: u16) -> [u8; PTQ1_BLOCK_BYTES] {
    assert!(trits.iter().all(|&t| (-1..=1).contains(&t)), "PTQ1_0 encodes trits only");
    let mut blk = [0u8; PTQ1_BLOCK_BYTES];
    for m in 0..16 {
        blk[m] = ptq1_pack((0..5).map(|n| trits[m + 16 * n]));
    }
    for m in 0..8 {
        blk[16 + m] = ptq1_pack((0..5).map(|n| trits[80 + m + 8 * n]));
    }
    for h in 0..2 {
        blk[24 + h] = ptq1_pack((0..4).map(|n| trits[120 + h + 2 * n]).chain(std::iter::once(-1)));
    }
    blk[26..28].copy_from_slice(&d_f16.to_le_bytes());
    blk
}

/// Exact fp16 encoding of an integer `1 <= q <= 2048`.
fn f16_of_small_int(q: u32) -> u16 {
    assert!((1..=2048).contains(&q));
    let e = 31 - q.leading_zeros();
    (((e + 15) << 10) | ((q << (10 - e)) & 0x3ff)) as u16
}

/// Integer weight `W_int[k, n] = trit[n, k] * q[n, k / 128]` stored as PTQ1_0 blocks, column-major by output
/// channel: block `(n, l)` holds `W_int[l*128 .. l*128 + 128, n]` and its scale `q[n, l]` (also written as the
/// block's fp16 `d`, so the block dequantizes to `W_int` exactly).
#[derive(Clone)]
pub struct Ptq1Weight {
    pub k: usize,
    pub n: usize,
    pub blocks: Vec<u8>,
    pub q: Vec<i8>,
}

impl Ptq1Weight {
    pub fn kt(&self) -> usize {
        self.k / TILE
    }

    /// Factor an input-major `K x N` integer weight into trits and one positive scale per 128-group.
    /// Refuses any group whose non-zero entries do not share one magnitude (not of the form `trit * q`).
    pub fn from_int_weight(w: &[i8], k: usize, n: usize) -> Result<Self, String> {
        if k % TILE != 0 || w.len() != k * n {
            return Err(format!("weight shape {k} x {n} (len {}) is not a multiple of {TILE} rows", w.len()));
        }
        let kt = k / TILE;
        let cols = par_map(n, |col| -> Result<(Vec<u8>, Vec<i8>), String> {
            let mut blocks = Vec::with_capacity(kt * PTQ1_BLOCK_BYTES);
            let mut qs = Vec::with_capacity(kt);
            for l in 0..kt {
                let mut q = 0u8;
                let mut trits = [0i8; 128];
                for e in 0..TILE {
                    let v = w[(l * TILE + e) * n + col];
                    if v == 0 {
                        continue;
                    }
                    let a = v.unsigned_abs();
                    if q == 0 {
                        q = a;
                    } else if a != q {
                        return Err(format!("column {col} group {l}: magnitudes {q} and {a} are not one ternary scale"));
                    }
                    trits[e] = v.signum();
                }
                if q > 127 {
                    return Err(format!("column {col} group {l}: scale {q} exceeds 127"));
                }
                let q = q.max(1);
                blocks.extend_from_slice(&ptq1_0_encode(&trits, f16_of_small_int(q as u32)));
                qs.push(q as i8);
            }
            Ok((blocks, qs))
        });
        let mut blocks = Vec::with_capacity(n * kt * PTQ1_BLOCK_BYTES);
        let mut q = Vec::with_capacity(n * kt);
        for c in cols {
            let (b, s) = c?;
            blocks.extend_from_slice(&b);
            q.extend_from_slice(&s);
        }
        Ok(Self { k, n, blocks, q })
    }

    /// `W_int[kk, col]` decoded from the blocks.
    #[inline]
    pub fn int_at(&self, kk: usize, col: usize) -> i8 {
        let (l, e) = (kk / TILE, kk % TILE);
        let b = (col * self.kt() + l) * PTQ1_BLOCK_BYTES;
        ptq1_0_trit(&self.blocks[b..b + PTQ1_BLOCK_BYTES], e) * self.q[col * self.kt() + l]
    }

    /// The `K x N` residue plane `W_int mod p` that [`Job::commit`] and the CPU miner use.
    pub fn residue_plane(&self, f: &Prime) -> Vec<u8> {
        let rows = par_map(self.k, |kk| (0..self.n).map(|c| f.from_i64(self.int_at(kk, c) as i64) as u8).collect::<Vec<u8>>());
        rows.concat()
    }
}

// ---------------------------------------------------------------------------------------------------------
// Per-plane operands
// ---------------------------------------------------------------------------------------------------------

/// Keccak state after absorbing the 136-byte header prefix (one full rate block).
pub fn header_midstate(h: &Header) -> [u64; 25] {
    let pre = h.rate_prefix();
    let mut st = [0u64; 25];
    for (lane, c) in st.iter_mut().zip(pre.chunks_exact(8)) {
        *lane = u64::from_le_bytes(c.try_into().unwrap());
    }
    keccak_p12(&mut st);
    st
}

/// Everything the kernel reads for one plane besides the weight.
pub struct PlaneOperands {
    pub t: usize,
    pub p: u32,
    /// `A' = A + E_L E_R mod p` (`M x K`).
    pub a1: Vec<u8>,
    /// `P = [A'_l F_{L,l}]_l mod p` (`M x K`, slab `l` in columns `l*128 ..`).
    pub pl: Vec<u8>,
    /// `F_R` (`r x N`).
    pub fr: Vec<u8>,
    pub mid: [u64; 25],
    pub nh_key: [u32; NH_KEY_WORDS],
}

/// Header-derived noise and the two left operands for plane `t` of an `A` residue plane (`M x K`).
pub fn prepare_plane(a_plane: &[u8], h: &Header, t: usize, d: &Dims, f: &Prime) -> PlaneOperands {
    prepare_plane_opt(Some(a_plane), h, t, d, f)
}

/// Same as [`prepare_plane`] for the legal `A = 0` zero-activation adversary on a registered weight:
/// computes `A' = E_L E_R` directly without reading an activation matrix, `P = A' F_L`, and `F_R`.
pub fn prepare_plane_zero_a(h: &Header, t: usize, d: &Dims, f: &Prime) -> PlaneOperands {
    prepare_plane_opt(None, h, t, d, f)
}

fn prepare_plane_opt(a_plane: Option<&[u8]>, h: &Header, t: usize, d: &Dims, f: &Prime) -> PlaneOperands {
    d.check();
    assert_eq!(d.r, TILE, "the kernel is built for r = {TILE}");
    if let Some(a) = a_plane {
        assert_eq!(a.len(), d.m * d.k);
    }
    let nz = sample_noise(h, t, d, f);
    let a1: Vec<u8> = noised_a(a_plane, &to_i16(&nz.el), &nz.er, d, f).into_iter().map(|v| v as u8).collect();
    let kt = d.k / d.r;
    let slabs = par_map(kt, |l| {
        let mut slab = vec![0u8; d.m * d.r];
        for u in 0..d.m {
            slab[u * d.r..(u + 1) * d.r].copy_from_slice(&a1[u * d.k + l * d.r..u * d.k + (l + 1) * d.r]);
        }
        matmul_mod(&slab, d.m, &nz.fl[l * d.r * d.r..(l + 1) * d.r * d.r], d.r, d.r, f)
    });
    let mut pl = vec![0u8; d.m * d.k];
    for (l, s) in slabs.iter().enumerate() {
        for u in 0..d.m {
            for c in 0..d.r {
                pl[u * d.k + l * d.r + c] = s[u * d.r + c] as u8;
            }
        }
    }
    PlaneOperands {
        t,
        p: f.p,
        a1,
        pl,
        fr: nz.fr.iter().map(|&v| v as u8).collect(),
        mid: header_midstate(h),
        nh_key: h.nh_key(),
    }
}

/// The kernel's ticket construction (midstate plus word-level tail), for [`DigestMode::TurboShake256`] and
/// [`DigestMode::NhUniversalTurboShake`].
pub fn ticket_from_midstate(
    mid: &[u64; 25], nh_key: &[u32; NH_KEY_WORDS], dm: DigestMode, meta: &[u8; 10], sub: &[u8; 256],
) -> u64 {
    let mut a = *mid;
    match dm {
        DigestMode::TurboShake256 => {
            let mut tail = [0u8; 2 * RATE];
            tail[..10].copy_from_slice(meta);
            tail[10..TICKET_TAIL_LEN].copy_from_slice(sub);
            tail[TICKET_TAIL_LEN] = crate::xof::ds::TICKET;
            tail[2 * RATE - 1] ^= 0x80;
            for blk in tail.chunks_exact(RATE) {
                for (lane, c) in a.iter_mut().zip(blk.chunks_exact(8)) {
                    *lane ^= u64::from_le_bytes(c.try_into().unwrap());
                }
                keccak_p12(&mut a);
            }
            a[0]
        }
        DigestMode::NhUniversalTurboShake => {
            let mut tail = [0u8; RATE];
            tail[..NH_TAIL_LEN].copy_from_slice(&pack_nh_tail(meta, &nh_digest(nh_key, sub)));
            tail[NH_TAIL_LEN] = crate::xof::ds::TICKET_NH;
            tail[RATE - 1] ^= 0x80;
            for (lane, c) in a.iter_mut().zip(tail.chunks_exact(8)) {
                *lane ^= u64::from_le_bytes(c.try_into().unwrap());
            }
            keccak_p12(&mut a);
            a[0]
        }
        DigestMode::ArxFold => panic!("the GPU kernel implements the TurboSHAKE and NH ticket modes only"),
    }
}

#[inline]
fn center(v: u8, p: u32) -> i32 {
    if v as u32 > p / 2 {
        v as i32 - p as i32
    } else {
        v as i32
    }
}

fn record(st: &mut MineStats, z: u64, target: u64, at: (u16, u16, u16, u8, u8)) {
    st.subtiles += 1;
    if z < target {
        st.winners += 1;
    }
    if z < st.best {
        st.best = z;
        st.best_at = at;
    }
}

/// CPU model of the kernel: centered int8 operands, the `[A'_l | P_l] [W_l ; F_{R,j}]` product per slab, PTQ1_0
/// decode with integer scales, midstate tickets. Supports any `M` divisible by `SUB_R = 16` (including short last
/// row tiles). Returns `C'` (`M x N`, values `< p`) and the mining statistics.
pub fn mine_plane_ptq1_cpu(
    ops: &PlaneOperands, w: &Ptq1Weight, d: &Dims, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> (Vec<u32>, MineStats) {
    d.check();
    assert_eq!((w.k, w.n, d.r), (d.k, d.n, TILE));
    let (r, p, mt, kt, nt) = (TILE, ops.p, d.row_tiles(), d.k / TILE, d.n / TILE);
    let tiles = par_map(mt * nt, |ij| {
        let (i, j) = (ij / nt, ij % nt);
        let rows = d.rows_in_tile(i);
        let n_su = d.strips_in_tile(i);
        let mut csum = vec![0u32; rows * r];
        let mut bytes = vec![0u8; rows * r];
        let mut st = MineStats { best: u64::MAX, ..Default::default() };
        // W_l and F_{R,j} as centered columns of the right operand.
        let mut rhs = vec![0i32; 2 * r * r];
        for l in 0..kt {
            for dd in 0..r {
                for v in 0..r {
                    rhs[dd * r + v] = w.int_at(l * r + dd, j * r + v) as i32;
                    rhs[(r + dd) * r + v] = center(ops.fr[dd * d.n + j * r + v], p);
                }
            }
            for u in 0..rows {
                let row = (i * r + u) * d.k + l * r;
                let mut acc = [0i32; TILE];
                for dd in 0..r {
                    let a = center(ops.a1[row + dd], p);
                    let b = center(ops.pl[row + dd], p);
                    for v in 0..r {
                        acc[v] += a * rhs[dd * r + v] + b * rhs[(r + dd) * r + v];
                    }
                }
                for v in 0..r {
                    let m = acc[v].rem_euclid(p as i32) as u32;
                    let s = (csum[u * r + v] + m) % p;
                    csum[u * r + v] = s;
                    bytes[u * r + v] = match tm {
                        TranscriptMode::ProductTile => m as u8,
                        TranscriptMode::RunningSum => s as u8,
                    };
                }
            }
            if do_hash {
                for s in 0..(8 * n_su) {
                    let (su, sv) = (s / 8, s % 8);
                    let mut sub = [0u8; 256];
                    for row in 0..SUB_R {
                        let off = (su * SUB_R + row) * r + sv * SUB_R;
                        sub[row * SUB_R..(row + 1) * SUB_R].copy_from_slice(&bytes[off..off + SUB_R]);
                    }
                    let mut tail = [0u8; TICKET_TAIL_LEN];
                    pack_tail(ops.t, i, l, j, su, sv, &sub, &mut tail);
                    let meta: &[u8; 10] = tail[..10].try_into().unwrap();
                    let z = ticket_from_midstate(&ops.mid, &ops.nh_key, dm, meta, &sub);
                    record(&mut st, z, target, (i as u16, l as u16, j as u16, su as u8, sv as u8));
                }
            }
        }
        (csum, st)
    });
    assemble(tiles, d)
}

fn assemble(tiles: Vec<(Vec<u32>, MineStats)>, d: &Dims) -> (Vec<u32>, MineStats) {
    let (r, nt) = (TILE, d.n / TILE);
    let mut c = vec![0u32; d.m * d.n];
    let mut total = MineStats { best: u64::MAX, ..Default::default() };
    for (ij, (ct, st)) in tiles.into_iter().enumerate() {
        let (i, j) = (ij / nt, ij % nt);
        let rows = d.rows_in_tile(i);
        for row in 0..rows {
            c[(i * r + row) * d.n + j * r..(i * r + row) * d.n + (j + 1) * r].copy_from_slice(&ct[row * r..(row + 1) * r]);
        }
        total = total.merge(st);
    }
    (c, total)
}

/// CPU denoise matching the GPU `F_WONLY` formula `C = C' - (A' - A) W - (sum_l P_l) F_R mod p`
/// on the first `n_out` rows (optimal when `n_out < r`, bit-identical to [`crate::cheater::denoise_plane_honest`]).
pub fn denoise_plane_ptq1_short_cpu(
    a_plane: &[u8], ops: &PlaneOperands, w: &Ptq1Weight, d: &Dims, f: &Prime, c_prime: &[u8], n_out: usize,
) -> Vec<u32> {
    assert!(n_out <= d.m && c_prime.len() >= n_out * d.n);
    let kt = d.k / TILE;
    // D = A' - A mod p (`n_out x K`), S = sum_l P_l mod p (`n_out x 128`).
    let mut s_mat = vec![0u8; n_out * TILE];
    for u in 0..n_out {
        for l in 0..kt {
            let off = u * d.k + l * TILE;
            for c in 0..TILE {
                s_mat[u * TILE + c] = f.add(s_mat[u * TILE + c] as u32, ops.pl[off + c] as u32) as u8;
            }
        }
    }
    let sfr = matmul_mod(&s_mat, n_out, &ops.fr, TILE, d.n, f);
    let mut d_mat = vec![0u8; n_out * d.k];
    for idx in 0..n_out * d.k {
        d_mat[idx] = f.sub(ops.a1[idx] as u32, a_plane[idx] as u32) as u8;
    }
    let w_res = w.residue_plane(f);
    let dw = matmul_mod(&d_mat, n_out, &w_res, d.k, d.n, f);
    (0..n_out * d.n)
        .map(|idx| f.sub(f.sub(c_prime[idx] as u32, dw[idx]), sfr[idx]))
        .collect()
}

/// The canonical CPU miner ([`crate::cheater::mine_plane_fused`]) on the same plane: `A'` from `ops`,
/// `B' = (W mod p) + F_L F_R` from the committed weight residue plane. Returns `C'`, the statistics and the
/// mining wall time in milliseconds (noise and `B'` construction excluded).
#[allow(clippy::too_many_arguments)]
pub fn cpu_reference_plane(
    ops: &PlaneOperands, w_residues: &[u8], h: &Header, d: &Dims, f: &Prime, tm: TranscriptMode, dm: DigestMode,
    target: u64,
) -> (Vec<u32>, MineStats, f64) {
    assert_eq!((f.p, w_residues.len()), (ops.p, d.k * d.n));
    let nz = sample_noise(h, ops.t, d, f);
    let a1: Vec<i16> = ops.a1.iter().map(|&v| v as i16).collect();
    let b1 = crate::cheater::noised_b_packed(Some(w_residues), &to_i16(&nz.fl), &nz.fr, d, f);
    let t0 = std::time::Instant::now();
    let (c, st) = crate::cheater::mine_plane_fused(h, ops.t, d, f, &a1, &b1, tm, dm, target, true);
    (c, st, t0.elapsed().as_secs_f64() * 1e3)
}

// ---------------------------------------------------------------------------------------------------------
// Vulkan driver
// ---------------------------------------------------------------------------------------------------------

/// Result of one plane on the GPU.
pub struct GpuPlane {
    /// `C'` rows `0 .. n_out` (`n_out x N` bytes, values `< p`).
    pub c_prime: Vec<u8>,
    pub stats: MineStats,
    /// Submit-to-fence wall time of the mining dispatch.
    pub kernel_ms: f64,
    /// Host-to-device copy time of the plane operands.
    pub upload_ms: f64,
    /// Row-tile variant (`TM in {16, 32, 64, 128}`) dispatched for this call.
    pub tm_used: usize,
}

fn spv_words(spv: &[u8]) -> Result<Vec<u32>, String> {
    if spv.len() % 4 != 0 {
        return Err(format!("SPIR-V length {} is not a multiple of 4", spv.len()));
    }
    Ok(spv.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
}

/// The `dpw_mine` pipeline family (`TM in {16, 32, 64, 128}`) and its device buffers
/// (weights stay resident across planes, `TM` variants, and calls).
pub struct VulkanMiner {
    vk: VkCompute,
    /// Loaded pipelines indexed by `TM_VARIANTS` order (`[16, 32, 64, 128]`).
    pipes: [Option<PipeId>; 4],
    // a1, pl, wb, wq, fr, mid, cout, bout
    bufs: [Option<GpuBuffer>; 8],
    weight: Option<(usize, usize)>,
}

impl VulkanMiner {
    /// Build a single `TM = 128` pipeline from a SPIR-V module compiled from `shaders/dpw_mine.comp`;
    /// `int_dot` must be set for the `-DDPW_DOT4` build (packed int8 dot products).
    pub fn new(spv: &[u8], int_dot: bool) -> Result<Self, String> {
        Self::new_with_variants(&[(TILE, spv)], int_dot)
    }

    /// Build a multi-`TM` miner from `(tm, spv_bytes)` pairs (`tm in {16, 32, 64, 128}`).
    /// Requires at least `tm = 128` so arbitrary `M` multiples of 16 are supported; shorter `TM`
    /// variants (`16, 32, 64`) cut compute and hashing work proportionally for small `M <= 64`.
    pub fn new_with_variants(variants: &[(usize, &[u8])], int_dot: bool) -> Result<Self, String> {
        if !variants.iter().any(|&(tm, _)| tm == TILE) {
            return Err(format!("VulkanMiner::new_with_variants requires a TM = {TILE} SPIR-V variant"));
        }
        let mut vk = VkCompute::open(int_dot)?;
        let mut pipes = [None; 4];
        for &(tm, spv) in variants {
            let slot = TM_VARIANTS
                .iter()
                .position(|&x| x == tm)
                .ok_or_else(|| format!("unsupported TM variant {tm}; expected one of {TM_VARIANTS:?}"))?;
            let words = spv_words(spv)?;
            pipes[slot] = Some(vk.add_pipeline(&words, BINDINGS, PUSH_BYTES as u32)?);
        }
        Ok(Self { vk, pipes, bufs: Default::default(), weight: None })
    }

    /// Picks the smallest loaded `TM` variant that fits `m` rows in a single row tile (`TM >= m`),
    /// or `TM = 128` for `m > 64` or when shorter variants were not loaded.
    pub fn selected_tm(&self, m: usize) -> usize {
        if m <= TILE {
            for (slot, &tm) in TM_VARIANTS.iter().enumerate() {
                if m <= tm && self.pipes[slot].is_some() {
                    return tm;
                }
            }
        }
        TILE
    }

    fn select_pipe(&self, m: usize) -> Result<(usize, PipeId), String> {
        let tm = self.selected_tm(m);
        let slot = TM_VARIANTS.iter().position(|&x| x == tm).unwrap();
        self.pipes[slot]
            .map(|p| (tm, p))
            .ok_or_else(|| format!("TM = {tm} pipeline not loaded"))
    }

    pub fn device_name(&self) -> &str {
        &self.vk.device_name
    }

    pub fn api_version(&self) -> (u32, u32, u32) {
        self.vk.api_version
    }

    fn ensure(&mut self, slot: usize, size: usize) -> Result<(), String> {
        let size = (size.max(4) as u64).div_ceil(4) * 4;
        if self.bufs[slot].as_ref().is_some_and(|b| b.size() >= size) {
            return Ok(());
        }
        if let Some(b) = self.bufs[slot].take() {
            self.vk.free(b);
        }
        self.bufs[slot] = Some(self.vk.alloc(size)?);
        Ok(())
    }

    fn upload(&mut self, slot: usize, data: &[u8]) -> Result<(), String> {
        self.ensure(slot, data.len())?;
        let b = self.bufs[slot].take().unwrap();
        let r = self.vk.upload(&b, data);
        self.bufs[slot] = Some(b);
        r
    }

    /// Upload the PTQ1_0 blocks and group scales once; every later plane and `TM` variant reads them.
    pub fn load_weight(&mut self, w: &Ptq1Weight) -> Result<(), String> {
        self.upload(2, &w.blocks)?;
        let q: Vec<u8> = w.q.iter().map(|&v| v as u8).collect();
        self.upload(3, &q)?;
        self.weight = Some((w.k, w.n));
        Ok(())
    }

    /// Mine one plane (`M` any positive multiple of `SUB_R = 16`). `n_out <= M` rows of `C'` are written back.
    #[allow(clippy::too_many_arguments)]
    pub fn mine_plane(
        &mut self, ops: &PlaneOperands, d: &Dims, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
        n_out: usize,
    ) -> Result<GpuPlane, String> {
        d.check();
        if d.r != TILE {
            return Err(format!("kernel tile is {TILE}, dims ask for r = {}", d.r));
        }
        if self.weight != Some((d.k, d.n)) {
            return Err(format!("loaded weight {:?} does not match K x N = {} x {}", self.weight, d.k, d.n));
        }
        if n_out > d.m || ops.a1.len() != d.m * d.k || ops.pl.len() != d.m * d.k || ops.fr.len() != d.r * d.n {
            return Err("plane operand shapes do not match the dims".into());
        }
        let (mt, nt) = (d.row_tiles(), d.n / TILE);
        if mt > 65535 || nt > 65535 || d.k / TILE > 65535 {
            return Err("grid exceeds the 16-bit tile indices of the ticket".into());
        }
        let (tm_used, pipe) = self.select_pipe(d.m)?;
        let flags = (if do_hash { F_HASH } else { 0 })
            | (if tm == TranscriptMode::RunningSum { F_RUNSUM } else { 0 })
            | F_Q
            | match dm {
                DigestMode::TurboShake256 => 0,
                DigestMode::NhUniversalTurboShake => F_NH,
                DigestMode::ArxFold => return Err("ArxFold has no GPU kernel".into()),
            };
        let t0 = std::time::Instant::now();
        self.upload(0, &ops.a1)?;
        self.upload(1, &ops.pl)?;
        self.upload(4, &ops.fr)?;
        let mut mid = Vec::with_capacity(200 + 4 * NH_KEY_WORDS);
        for lane in &ops.mid {
            mid.extend_from_slice(&lane.to_le_bytes());
        }
        for k in &ops.nh_key {
            mid.extend_from_slice(&k.to_le_bytes());
        }
        self.upload(5, &mid)?;
        let upload_ms = t0.elapsed().as_secs_f64() * 1e3;
        self.ensure(6, (n_out * d.n).max(4))?;
        self.ensure(7, mt * nt * 6 * 4)?;
        let push: [u32; 12] = [
            d.m as u32,
            d.k as u32,
            d.n as u32,
            n_out as u32,
            ops.p,
            ops.t as u32,
            flags,
            (d.k / TILE) as u32,
            target as u32,
            (target >> 32) as u32,
            0,
            0,
        ];
        let push_bytes: Vec<u8> = push.iter().flat_map(|w| w.to_le_bytes()).collect();
        let bufs: Vec<GpuBuffer> = self.bufs.iter_mut().map(|b| b.take().unwrap()).collect();
        let refs: Vec<&GpuBuffer> = bufs.iter().collect();
        let dispatch_res = self.vk.run(pipe, &refs, &push_bytes, [nt as u32, mt as u32, 1]);
        for (slot, b) in bufs.into_iter().enumerate() {
            self.bufs[slot] = Some(b);
        }
        let kernel_ms = dispatch_res?;

        let mut c_prime = vec![0u8; n_out * d.n];
        if n_out > 0 {
            let cb = self.bufs[6].take().unwrap();
            let r = self.vk.download(&cb, &mut c_prime);
            self.bufs[6] = Some(cb);
            r?;
        }
        let mut best_raw = vec![0u8; mt * nt * 24];
        let bb = self.bufs[7].take().unwrap();
        let r = self.vk.download(&bb, &mut best_raw);
        self.bufs[7] = Some(bb);
        r?;
        let word = |idx: usize| u32::from_le_bytes(best_raw[4 * idx..4 * idx + 4].try_into().unwrap());
        let mut stats = MineStats { best: u64::MAX, ..Default::default() };
        for ij in 0..mt * nt {
            let (i, j) = (ij / nt, ij % nt);
            let o = ij * 6;
            let best = word(o) as u64 | ((word(o + 1) as u64) << 32);
            let (l, s) = (word(o + 3), word(o + 4));
            let tile = MineStats {
                subtiles: word(o + 5) as u64,
                winners: word(o + 2) as u64,
                best,
                best_at: if best == u64::MAX { (0, 0, 0, 0, 0) } else { (i as u16, l as u16, j as u16, (s / 8) as u8, (s % 8) as u8) },
            };
            stats = stats.merge(tile);
        }
        Ok(GpuPlane { c_prime, stats, kernel_ms, upload_ms, tm_used })
    }

    /// Plain `A * W mod p` on GPU (`F_WONLY | F_Q`, Half 1 only, no hashing).
    /// `a_mat` has `m_pad * K` bytes (`m_pad % 16 == 0`), returns the first `n_out` rows (`n_out * N` bytes) and kernel ms.
    pub fn mul_weight_only(&mut self, a_mat: &[u8], m_pad: usize, k: usize, n: usize, p: u32, n_out: usize) -> Result<(Vec<u8>, f64), String> {
        if m_pad == 0 || m_pad % SUB_R != 0 || a_mat.len() != m_pad * k || n_out > m_pad {
            return Err("mul_weight_only: invalid shapes".into());
        }
        if self.weight != Some((k, n)) {
            return Err(format!("loaded weight {:?} does not match K x N = {} x {}", self.weight, k, n));
        }
        let mt = m_pad.div_ceil(TILE);
        let nt = n / TILE;
        let (_, pipe) = self.select_pipe(m_pad)?;
        self.upload(0, a_mat)?;
        // Ensure all 8 bindings exist (unused bindings in F_WONLY still need valid descriptors).
        for slot in [1, 4, 5] {
            self.ensure(slot, 16)?;
        }
        self.ensure(6, (n_out * n).max(4))?;
        self.ensure(7, mt * nt * 6 * 4)?;
        let push: [u32; 12] = [
            m_pad as u32,
            k as u32,
            n as u32,
            n_out as u32,
            p,
            0,
            F_Q | F_WONLY,
            (k / TILE) as u32,
            0,
            0,
            0,
            0,
        ];
        let push_bytes: Vec<u8> = push.iter().flat_map(|w| w.to_le_bytes()).collect();
        let bufs: Vec<GpuBuffer> = self.bufs.iter_mut().map(|b| b.take().unwrap()).collect();
        let refs: Vec<&GpuBuffer> = bufs.iter().collect();
        let dispatch_res = self.vk.run(pipe, &refs, &push_bytes, [nt as u32, mt as u32, 1]);
        for (slot, b) in bufs.into_iter().enumerate() {
            self.bufs[slot] = Some(b);
        }
        let kernel_ms = dispatch_res?;
        let mut out = vec![0u8; n_out * n];
        if n_out > 0 {
            let cb = self.bufs[6].take().unwrap();
            let r = self.vk.download(&cb, &mut out);
            self.bufs[6] = Some(cb);
            r?;
        }
        Ok((out, kernel_ms))
    }

    /// GPU-accelerated exact denoising `C = C' - (A' - A) W - (sum_l P_l) F_R mod p` on rows `0..n_out`.
    /// Uses `F_WONLY` on GPU for `(A' - A) W` and one skinny CPU `n_out x 128 x N` product for `(sum_l P_l) F_R`.
    /// Returns denoised `C` (`n_out * N` values `< p`) and GPU kernel time in ms.
    #[allow(clippy::too_many_arguments)]
    pub fn denoise_plane_gpu(
        &mut self, a_plane: &[u8], ops: &PlaneOperands, d: &Dims, f: &Prime, c_prime: &[u8], n_out: usize,
    ) -> Result<(Vec<u32>, f64), String> {
        if n_out == 0 {
            return Ok((Vec::new(), 0.0));
        }
        if n_out > d.m || c_prime.len() < n_out * d.n || a_plane.len() < n_out * d.k {
            return Err("denoise_plane_gpu: shape mismatch".into());
        }
        let m_den = n_out.div_ceil(SUB_R) * SUB_R;
        let mut d_mat = vec![0u8; m_den * d.k];
        for idx in 0..n_out * d.k {
            d_mat[idx] = f.sub(ops.a1[idx] as u32, a_plane[idx] as u32) as u8;
        }
        let (dw, kernel_ms) = self.mul_weight_only(&d_mat, m_den, d.k, d.n, f.p, n_out)?;
        let kt = d.k / TILE;
        let mut s_mat = vec![0u8; n_out * TILE];
        for u in 0..n_out {
            for l in 0..kt {
                let off = u * d.k + l * TILE;
                for c in 0..TILE {
                    s_mat[u * TILE + c] = f.add(s_mat[u * TILE + c] as u32, ops.pl[off + c] as u32) as u8;
                }
            }
        }
        let sfr = matmul_mod(&s_mat, n_out, &ops.fr, TILE, d.n, f);
        let out = (0..n_out * d.n)
            .map(|idx| f.sub(f.sub(c_prime[idx] as u32, dw[idx] as u32), sfr[idx]))
            .collect();
        Ok((out, kernel_ms))
    }
}

impl Drop for VulkanMiner {
    fn drop(&mut self) {
        for b in self.bufs.iter_mut() {
            if let Some(b) = b.take() {
                self.vk.free(b);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cheater::{mine_plane_fused, noised_b_packed};
    use crate::xof::{Ts, ds};

    fn stream_bytes(label: &[u8], len: usize) -> Vec<u8> {
        let mut h = Ts::new(ds::SEED);
        h.absorb(label);
        let mut st = h.reader();
        (0..len).map(|_| st.next_byte()).collect()
    }

    #[test]
    fn ptq1_0_roundtrip_every_trit_pattern() {
        // Every 5-trit pattern in every position class, plus the 4-trit qh bytes.
        for v in 0..243u32 {
            let mut trits = [0i8; 128];
            for (e, t) in trits.iter_mut().enumerate() {
                let digit = (v / 3u32.pow(((e as u32) * 7) % 5)) % 3;
                *t = digit as i8 - 1;
            }
            let blk = ptq1_0_encode(&trits, 0x3c00);
            for (e, &t) in trits.iter().enumerate() {
                assert_eq!(ptq1_0_trit(&blk, e), t, "v={v} e={e}");
            }
        }
    }

    #[test]
    fn ptq1_weight_factors_ternary_times_scale_and_refuses_others() {
        let (k, n) = (256, 128);
        let raw = stream_bytes(b"ptq1-weight", 2 * k * n);
        let mut w = vec![0i8; k * n];
        for kk in 0..k {
            for c in 0..n {
                let q = 1 + (raw[(kk / 128) * n + c] % 127) as i8;
                let t = (raw[k * n + kk * n + c] % 3) as i8 - 1;
                w[kk * n + c] = t * q;
            }
        }
        let pw = Ptq1Weight::from_int_weight(&w, k, n).unwrap();
        for kk in 0..k {
            for c in 0..n {
                assert_eq!(pw.int_at(kk, c), w[kk * n + c]);
            }
        }
        let mut bad = w.clone();
        let idx = (0..k * n).find(|&x| bad[x].unsigned_abs() > 1).unwrap();
        bad[idx] = bad[idx].signum() * (bad[idx].unsigned_abs() as i8 - 1);
        assert!(Ptq1Weight::from_int_weight(&bad, k, n).is_err(), "mixed magnitudes in one group must be refused");
    }

    #[test]
    fn midstate_tickets_match_single_ticket() {
        let h = Header { sigma: [7u8; 32], eta: 11, root: [9u8; 32] };
        let mid = header_midstate(&h);
        let key = h.nh_key();
        let sub_raw = stream_bytes(b"subtile", 256);
        let sub: [u8; 256] = sub_raw.try_into().unwrap();
        for dm in [DigestMode::TurboShake256, DigestMode::NhUniversalTurboShake] {
            let mut tail = [0u8; TICKET_TAIL_LEN];
            pack_tail(3, 1, 4, 2, 5, 6, &sub, &mut tail);
            let meta: &[u8; 10] = tail[..10].try_into().unwrap();
            assert_eq!(ticket_from_midstate(&mid, &key, dm, meta, &sub), single_ticket(&h, 3, 1, 4, 2, 5, 6, &sub, dm));
        }
    }

    #[test]
    fn rejects_nh_ticket_binds_subtile_header_and_index() {
        let h = Header { sigma: [1u8; 32], eta: 2, root: [3u8; 32] };
        let sub: [u8; 256] = stream_bytes(b"nh-sub", 256).try_into().unwrap();
        let base = single_ticket(&h, 0, 0, 0, 0, 0, 0, &sub, DigestMode::NhUniversalTurboShake);
        let mut flipped = sub;
        flipped[255] ^= 1;
        assert_ne!(base, single_ticket(&h, 0, 0, 0, 0, 0, 0, &flipped, DigestMode::NhUniversalTurboShake));
        assert_ne!(base, single_ticket(&h, 0, 0, 1, 0, 0, 0, &sub, DigestMode::NhUniversalTurboShake));
        let h2 = Header { eta: 3, ..h };
        assert_ne!(h.nh_key(), h2.nh_key());
        assert_ne!(base, single_ticket(&h2, 0, 0, 0, 0, 0, 0, &sub, DigestMode::NhUniversalTurboShake));
        assert_ne!(base, single_ticket(&h, 0, 0, 0, 0, 0, 0, &sub, DigestMode::TurboShake256), "modes are domain separated");
    }

    /// The kernel's dataflow (PTQ1_0 blocks with scales, `[A' | P][W ; F_R]`, centered int arithmetic, midstate
    /// tickets) reproduces the canonical fused miner on `B' = (W mod p) + F_L F_R` bit for bit.
    #[test]
    fn ptq1_dataflow_matches_mine_plane_fused() {
        let d = Dims { m: 128, k: 256, n: 256, r: 128 };
        let raw = stream_bytes(b"ptq1-dataflow", d.k * d.n * 2);
        let mut w = vec![0i8; d.k * d.n];
        for kk in 0..d.k {
            for c in 0..d.n {
                let q = 1 + (raw[(kk / 128) * d.n + c] % 127) as i8;
                w[kk * d.n + c] = ((raw[d.k * d.n + kk * d.n + c] % 3) as i8 - 1) * q;
            }
        }
        let pw = Ptq1Weight::from_int_weight(&w, d.k, d.n).unwrap();
        for &p in &[251u32, 229] {
            let f = Prime::new(p);
            let a: Vec<u8> = stream_bytes(&[b'a', p as u8], d.m * d.k).iter().map(|&b| (b as u32 % p) as u8).collect();
            let wres = pw.residue_plane(&f);
            let job = Job::commit(d, vec![f], vec![a.clone()], vec![wres.clone()]);
            let h = Header { sigma: [0x42u8; 32], eta: 5, root: job.root() };
            let ops = prepare_plane(&a, &h, 0, &d, &f);
            let nz = sample_noise(&h, 0, &d, &f);
            let a1_i16: Vec<i16> = ops.a1.iter().map(|&v| v as i16).collect();
            let b1 = noised_b_packed(Some(&wres), &to_i16(&nz.fl), &nz.fr, &d, &f);
            for tm in [TranscriptMode::ProductTile, TranscriptMode::RunningSum] {
                for dm in [DigestMode::TurboShake256, DigestMode::NhUniversalTurboShake] {
                    let target = u64::MAX >> 6;
                    let (c_ref, st_ref) = mine_plane_fused(&h, 0, &d, &f, &a1_i16, &b1, tm, dm, target, true);
                    let (c_gpu_model, st) = mine_plane_ptq1_cpu(&ops, &pw, &d, tm, dm, target, true);
                    assert_eq!(c_gpu_model, c_ref, "C' p={p} {tm:?} {dm:?}");
                    assert_eq!(st, st_ref, "stats p={p} {tm:?} {dm:?}");
                    assert!(st.winners > 0 && st.subtiles == 2 * 2 * 64);
                }
            }
        }
    }

    /// A winning tile mined in NH mode by the kernel's dataflow is a valid `WinningTileProof` under NH mode only;
    /// tampering with the sub-tile or a committed strip is rejected.
    #[test]
    fn rejects_nh_mode_winning_tile_proof_end_to_end() {
        use crate::proof_freivalds::{prove_winning_tile, verify_winning_tile};
        let d = Dims { m: 128, k: 256, n: 128, r: 128 };
        let f = Prime::new(239);
        let raw = stream_bytes(b"nh-proof-w", d.k * d.n);
        let w: Vec<i8> = raw.iter().map(|&b| ((b % 3) as i8 - 1) * 3).collect();
        let pw = Ptq1Weight::from_int_weight(&w, d.k, d.n).unwrap();
        let a: Vec<u8> = stream_bytes(b"nh-proof-a", d.m * d.k).iter().map(|&b| (b as u32 % f.p) as u8).collect();
        let job = Job::commit(d, vec![f], vec![a.clone()], vec![pw.residue_plane(&f)]);
        let h = Header { sigma: [0x33u8; 32], eta: 9, root: job.root() };
        let ops = prepare_plane(&a, &h, 0, &d, &f);
        let (_, st) = mine_plane_ptq1_cpu(&ops, &pw, &d, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, 0, true);
        let (i, l, j, su, sv) = st.best_at;
        let target = st.best + 1;
        let pf = prove_winning_tile(&job, &h, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
        assert!(verify_winning_tile(&h, &d, &[f], &pf, DigestMode::NhUniversalTurboShake, target));
        assert!(!verify_winning_tile(&h, &d, &[f], &pf, DigestMode::TurboShake256, target), "ticket mode must be bound");
        let mut bad = pf.clone();
        bad.m_sub[17] = ((bad.m_sub[17] as u32 + 1) % f.p) as u8;
        assert!(!verify_winning_tile(&h, &d, &[f], &bad, DigestMode::NhUniversalTurboShake, u64::MAX));
        let mut bad = pf.clone();
        bad.a_strip[3] = ((bad.a_strip[3] as u32 + 1) % f.p) as u8;
        assert!(!verify_winning_tile(&h, &d, &[f], &bad, DigestMode::NhUniversalTurboShake, u64::MAX));
    }

    #[test]
    fn rejects_ptq1_dataflow_detects_a_flipped_weight_trit() {
        let d = Dims { m: 128, k: 128, n: 128, r: 128 };
        let raw = stream_bytes(b"ptq1-control", d.k * d.n);
        let w: Vec<i8> = raw.iter().map(|&b| (b % 3) as i8 - 1).collect();
        let f = Prime::new(241);
        let pw = Ptq1Weight::from_int_weight(&w, d.k, d.n).unwrap();
        let a: Vec<u8> = stream_bytes(b"ptq1-control-a", d.m * d.k).iter().map(|&b| (b as u32 % 241) as u8).collect();
        let job = Job::commit(d, vec![f], vec![a.clone()], vec![pw.residue_plane(&f)]);
        let h = Header { sigma: [5u8; 32], eta: 1, root: job.root() };
        let ops = prepare_plane(&a, &h, 0, &d, &f);
        let (c0, s0) = mine_plane_ptq1_cpu(&ops, &pw, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true);
        let mut w2 = w.clone();
        w2[77 * d.n + 5] = if w2[77 * d.n + 5] == 1 { 0 } else { 1 };
        let pw2 = Ptq1Weight::from_int_weight(&w2, d.k, d.n).unwrap();
        let (c1, _) = mine_plane_ptq1_cpu(&ops, &pw2, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true);
        // Only output column 5 reads W[77, 5]; a mis-indexed decode would move the change elsewhere.
        let changed: Vec<usize> = (0..d.m * d.n).filter(|&x| c0[x] != c1[x]).collect();
        assert!(changed.iter().all(|&x| x % d.n == 5), "a change outside column 5");
        assert!(changed.len() > 120, "only {} of 128 rows of column 5 changed", changed.len());
        // With K = 128 the single slab's ProductTile bytes are C' itself: the sub-tiles over column 5 re-hash.
        let ticket_at = |c: &[u32], su: usize| {
            let mut sub = [0u8; 256];
            for row in 0..SUB_R {
                for col in 0..SUB_R {
                    sub[row * SUB_R + col] = c[(su * SUB_R + row) * d.n + col] as u8;
                }
            }
            single_ticket(&h, 0, 0, 0, 0, su, 0, &sub, DigestMode::TurboShake256)
        };
        for su in 0..8 {
            assert_ne!(ticket_at(&c0, su), ticket_at(&c1, su));
        }
        assert_eq!(s0.subtiles, 64);
    }

    #[test]
    fn short_row_tiles_and_gpu_denoise_formula_match_canonical_cpu() {
        use crate::cheater::denoise_plane_honest;
        let (k, n) = (256usize, 256usize);
        let raw = stream_bytes(b"short-tm-w", 2 * k * n);
        let mut w = vec![0i8; k * n];
        for kk in 0..k {
            for c in 0..n {
                let q = 1 + (raw[(kk / 128) * n + c] % 31) as i8;
                w[kk * n + c] = ((raw[k * n + kk * n + c] % 3) as i8 - 1) * q;
            }
        }
        let pw = Ptq1Weight::from_int_weight(&w, k, n).unwrap();
        let f = Prime::new(251);
        let wres = pw.residue_plane(&f);
        for &m in &[16usize, 32, 48, 64, 144] {
            let d = Dims { m, k, n, r: 128 };
            let a: Vec<u8> = stream_bytes(&[b's', m as u8], m * k).iter().map(|&b| (b as u32 % f.p) as u8).collect();
            let job = Job::commit(d, vec![f], vec![a.clone()], vec![wres.clone()]);
            let h = Header { sigma: [0x11; 32], eta: 7, root: job.root() };
            let ops = prepare_plane(&a, &h, 0, &d, &f);
            let (c_ref, st_ref, _) = cpu_reference_plane(&ops, &wres, &h, &d, &f, TranscriptMode::ProductTile, DigestMode::TurboShake256, u64::MAX >> 4);
            let (c_mod, st_mod) = mine_plane_ptq1_cpu(&ops, &pw, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, u64::MAX >> 4, true);
            assert_eq!(c_mod, c_ref, "M={m} C'");
            assert_eq!(st_mod, st_ref, "M={m} stats");
            assert_eq!(st_mod.subtiles, d.transcript_subtiles() as u64);
            // Verify short GPU-style denoise formula equals canonical denoise on active prefix `n_out = 4`.
            let c_bytes: Vec<u8> = c_mod.iter().map(|&v| v as u8).collect();
            let c_den_short = denoise_plane_ptq1_short_cpu(&a, &ops, &pw, &d, &f, &c_bytes, 4);
            let c_den_canon = denoise_plane_honest(&job, &h, 0, c_ref);
            assert_eq!(c_den_short, c_den_canon[..4 * n], "M={m} short denoise");
            let c_bare = bare_plane(&job, 0);
            assert_eq!(c_den_short, c_bare[..4 * n], "M={m} equals A * W mod p");
            // Verify prepare_plane_zero_a matches prepare_plane on zero matrix.
            let z_ops = prepare_plane_zero_a(&h, 0, &d, &f);
            let z_ref = prepare_plane(&vec![0u8; m * k], &h, 0, &d, &f);
            assert_eq!((z_ops.a1, z_ops.pl, z_ops.fr), (z_ref.a1, z_ref.pl, z_ref.fr));
        }
    }
}
