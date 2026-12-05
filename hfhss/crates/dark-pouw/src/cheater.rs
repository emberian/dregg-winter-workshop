// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Honest fused L1/register mining + `4 n^2 r` skinny denoising vs. Naive Zero-Miner (`2 n^2 r`)
//! vs. **Stacked-`H_{i,l}` Cache-Reuse Cheater** (`M_{i,l,j} = H_{i,l} F_{R,j}`, skipping `F_L F_R`
//! and pinning `PackedB(F_R)` in L1/L2 cache across all `(M*K/r)` stacked left blocks!).

use crate::field::Prime;
use crate::gemm::{gemm, kernel_block, PackedB, NR};
use crate::keccak_x4::arx_universal_fold_digest;
use crate::par::{par_chunks_mut, par_map};
use crate::pouw::*;
use crate::xof::{ds, ticket_value, Ts, RATE};

#[derive(Clone, Copy, Debug, Default)]
pub struct PlaneTimings {
    pub noise_ms: f64,
    pub mine_ms: f64,
    pub denoise_ms: f64,
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn digest_tile_subblocks(
    pre: &[u8; RATE],
    fold_keys: &[u64; 4],
    nh_key: &[u32; NH_KEY_WORDS],
    t: usize,
    i: usize,
    l: usize,
    j: usize,
    r: usize,
    n_su: usize,
    tile_bytes: &[u8],
    dm: DigestMode,
    target: u64,
    st: &mut MineStats,
) {
    // `n_su` sub-tile rows (`r / SUB_R` except in a short last row tile) by `r / SUB_R` sub-tile columns.
    let subs = r / SUB_R;
    let total_subs = n_su * subs;
    let mut sub_bufs = [[0u8; 256]; 4];
    let mut full_msgs = [[0u8; RATE + TICKET_TAIL_LEN]; 4];
    for m in &mut full_msgs {
        m[..RATE].copy_from_slice(pre);
    }
    let mut idx = 0;
    while idx < total_subs {
        #[cfg(target_arch = "x86_64")]
        let batch = if dm == DigestMode::TurboShake256 && std::arch::is_x86_feature_detected!("avx2") && idx + 4 <= total_subs {
            4
        } else {
            1
        };
        #[cfg(not(target_arch = "x86_64"))]
        let batch = 1usize;

        for s in 0..batch {
            let (su, sv) = ((idx + s) / subs, (idx + s) % subs);
            for row in 0..SUB_R {
                let off = (su * SUB_R + row) * r + sv * SUB_R;
                sub_bufs[s][row * SUB_R..(row + 1) * SUB_R].copy_from_slice(&tile_bytes[off..off + SUB_R]);
            }
            let tail: &mut [u8; TICKET_TAIL_LEN] = (&mut full_msgs[s][RATE..]).try_into().unwrap();
            pack_tail(t, i, l, j, su, sv, &sub_bufs[s], tail);
        }
        if batch == 4 {
            #[cfg(target_arch = "x86_64")]
            {
                // SAFETY: `avx2` verified above.
                let d4 = unsafe {
                    crate::keccak_x4::turboshake256_x4(
                        [&full_msgs[0], &full_msgs[1], &full_msgs[2], &full_msgs[3]],
                        ds::TICKET,
                    )
                };
                for (s, dg) in d4.iter().enumerate() {
                    let z = ticket_value(dg);
                    let (su, sv) = ((idx + s) / subs, (idx + s) % subs);
                    st.subtiles += 1;
                    if z < target {
                        st.winners += 1;
                    }
                    if z < st.best {
                        st.best = z;
                        st.best_at = (i as u16, l as u16, j as u16, su as u8, sv as u8);
                    }
                }
            }
        } else {
            let z = match dm {
                DigestMode::TurboShake256 => {
                    let mut x = Ts::new(ds::TICKET);
                    x.absorb(&full_msgs[0]);
                    ticket_value(&x.digest())
                }
                DigestMode::ArxFold => {
                    let meta: &[u8; 10] = full_msgs[0][RATE..RATE + 10].try_into().unwrap();
                    ticket_value(&arx_universal_fold_digest(ds::TICKET, fold_keys, meta, &sub_bufs[0]))
                }
                DigestMode::NhUniversalTurboShake => {
                    let meta: &[u8; 10] = full_msgs[0][RATE..RATE + 10].try_into().unwrap();
                    nh_ticket(pre, meta, &nh_digest(nh_key, &sub_bufs[0]))
                }
            };
            let (su, sv) = (idx / subs, idx % subs);
            st.subtiles += 1;
            if z < target {
                st.winners += 1;
            }
            if z < st.best {
                st.best = z;
                st.best_at = (i as u16, l as u16, j as u16, su as u8, sv as u8);
            }
        }
        idx += batch;
    }
}

pub(crate) fn noised_a(a: Option<&[u8]>, el16: &[i16], er: &[u32], d: &Dims, f: &Prime) -> Vec<i16> {
    let erp = PackedB::pack(er, d.r, d.k);
    let mut out = vec![0i16; d.m * d.k];
    par_chunks_mut(&mut out, d.r * d.k, |bi, ob| {
        let rows = d.rows_in_tile(bi);
        let mut tmp = vec![0u32; rows * d.k];
        kernel_block(&el16[bi * d.r * d.r..], d.r, &erp, 0, d.r, 0, rows, d.k, &mut tmp, d.k, false);
        for (idx, (dst, &v)) in ob.iter_mut().zip(&tmp).enumerate() {
            let base = a.map_or(0, |x| x[bi * d.r * d.k + idx] as u32);
            *dst = f.add(base, f.red(v)) as i16;
        }
    });
    out
}

pub(crate) fn noised_b_packed(b: Option<&[u8]>, fl16: &[i16], fr: &[u32], d: &Dims, f: &Prime) -> PackedB {
    let frp = PackedB::pack(fr, d.r, d.n);
    let mut data = vec![0i32; (d.k / 2) * d.n];
    par_chunks_mut(&mut data, (d.k / 2) * NR, |strip, out| {
        let mut tmp = vec![0u32; d.k * NR];
        kernel_block(fl16, d.r, &frp, 0, d.r, strip * NR, d.k, NR, &mut tmp, NR, false);
        for kk in 0..d.k / 2 {
            for jj in 0..NR {
                let col = strip * NR + jj;
                let v0 = f.add(b.map_or(0, |x| x[2 * kk * d.n + col] as u32), f.red(tmp[2 * kk * NR + jj]));
                let v1 = f.add(b.map_or(0, |x| x[(2 * kk + 1) * d.n + col] as u32), f.red(tmp[(2 * kk + 1) * NR + jj]));
                out[kk * NR + jj] = (v0 | (v1 << 16)) as i32;
            }
        }
    });
    PackedB { k: d.k, n: d.n, data }
}

/// Fused L1/register tile mining: never materializes `(n/r)^3` tiles in RAM/HBM!
#[allow(clippy::too_many_arguments)]
pub fn mine_plane_fused(
    h: &Header, t: usize, d: &Dims, f: &Prime, a1: &[i16], b1: &PackedB,
    tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> (Vec<u32>, MineStats) {
    let (r, mt, kt, nt) = (d.r, d.row_tiles(), d.k / d.r, d.n / d.r);
    let pre = h.rate_prefix();
    let fkeys = h.fold_keys();
    let nh_key = h.nh_key();
    let tile_results = par_map(mt * nt, |ij| {
        let (i, j) = (ij / nt, ij % nt);
        let rows = d.rows_in_tile(i);
        let mut ctile = vec![0u32; rows * r];
        let mut tmp = vec![0u32; rows * r];
        let mut bytes = vec![0u8; rows * r];
        let mut st = MineStats { best: u64::MAX, ..Default::default() };
        for l in 0..kt {
            if !do_hash {
                kernel_block(&a1[i * r * d.k + l * r..], d.k, b1, l * r, r, j * r, rows, r, &mut ctile, r, l != 0);
                continue;
            }
            kernel_block(&a1[i * r * d.k + l * r..], d.k, b1, l * r, r, j * r, rows, r, &mut tmp, r, false);
            match tm {
                TranscriptMode::ProductTile => {
                    for ((c, &v), b_out) in ctile.iter_mut().zip(&tmp).zip(&mut bytes) {
                        *c = c.wrapping_add(v);
                        *b_out = f.red(v) as u8;
                    }
                }
                TranscriptMode::RunningSum => {
                    for ((c, &v), b_out) in ctile.iter_mut().zip(&tmp).zip(&mut bytes) {
                        *c = f.add(*c, f.red(v));
                        *b_out = *c as u8;
                    }
                }
            }
            digest_tile_subblocks(&pre, &fkeys, &nh_key, t, i, l, j, r, rows / SUB_R, &bytes, dm, target, &mut st);
        }
        if tm == TranscriptMode::ProductTile || !do_hash {
            for c in &mut ctile {
                *c = f.red(*c);
            }
        }
        (ctile, st)
    });
    let mut c_out = vec![0u32; d.m * d.n];
    let mut total_st = MineStats { best: u64::MAX, ..Default::default() };
    for (ij, (ctile, st)) in tile_results.into_iter().enumerate() {
        let (i, j) = (ij / nt, ij % nt);
        for row in 0..d.rows_in_tile(i) {
            c_out[(i * r + row) * d.n + j * r..(i * r + row) * d.n + (j + 1) * r]
                .copy_from_slice(&ctile[row * r..(row + 1) * r]);
        }
        total_st = total_st.merge(st);
    }
    (c_out, total_st)
}

/// Honest `Solve(sigma, A, B)` on plane `t` with exact `4 n^2 r` skinny denoising `(A F_L) F_R + E_L (E_R B')`:
/// [`mine_plane_honest`] followed by [`denoise_plane_honest`].
pub fn solve_plane_honest(
    job: &Job, h: &Header, t: usize, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> (Vec<u32>, MineStats, PlaneTimings) {
    let (c_prime, st, mut tm_ms) = mine_plane_honest(job, h, t, tm, dm, target, do_hash);
    let clk = std::time::Instant::now();
    let c = denoise_plane_honest(job, h, t, c_prime);
    tm_ms.denoise_ms = clk.elapsed().as_secs_f64() * 1e3;
    (c, st, tm_ms)
}

/// One nonce of honest mining on plane `t`: header noise, `A' = A + E_L E_R`, `B' = B + F_L F_R`, and the fused mined
/// product `C' = A' B'`. This is the per-nonce work; the denoising runs once, on the winning nonce.
pub fn mine_plane_honest(
    job: &Job, h: &Header, t: usize, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> (Vec<u32>, MineStats, PlaneTimings) {
    let clk = std::time::Instant::now();
    let (d, f) = (job.dims, job.primes[t]);
    let nz = sample_noise(h, t, &d, &f);
    let el16 = to_i16(&nz.el);
    let fl16 = to_i16(&nz.fl);
    let a1 = noised_a(Some(&job.a[t]), &el16, &nz.er, &d, &f);
    let b1 = noised_b_packed(Some(&job.b[t]), &fl16, &nz.fr, &d, &f);
    let t_noise = clk.elapsed().as_secs_f64() * 1e3;
    let (c_prime, st) = mine_plane_fused(h, t, &d, &f, &a1, &b1, tm, dm, target, do_hash);
    let t_mine = clk.elapsed().as_secs_f64() * 1e3;
    (c_prime, st, PlaneTimings { noise_ms: t_noise, mine_ms: t_mine - t_noise, denoise_ms: 0.0 })
}

/// One nonce of honest mining without forming `B' = B + F_L F_R`: with `X = A' = A + E_L E_R` and
/// `P_{i,l} = X_{i,l} F_{L,l}`, every tile is `X_{i,l} B_{l,j} + P_{i,l} F_{R,j} = A'_{i,l} B'_{l,j}`, so the transcript,
/// the tickets and `C'` are those of [`mine_plane_honest`] bit for bit. Per nonce it costs `2 M K N + 2 M K r` multiply-adds
/// (`A'`, `P`, the two tile products) against `M K N + K N r + M K r` (`A'`, `B'`, the product): less exactly when
/// `M < N r / (N + r)` (about `4.4x` fewer at `(16, 1024, 3584, 128)`; at `M = 2432` forming `B'` is cheaper).
pub fn mine_plane_honest_reassoc(
    job: &Job, h: &Header, t: usize, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> (Vec<u32>, MineStats, PlaneTimings) {
    let clk = std::time::Instant::now();
    let (d, f) = (job.dims, job.primes[t]);
    let (r, mt, kt, nt) = (d.r, d.row_tiles(), d.k / d.r, d.n / d.r);
    let nz = sample_noise(h, t, &d, &f);
    let x = noised_a(Some(&job.a[t]), &to_i16(&nz.el), &nz.er, &d, &f);
    let fl_packed: Vec<PackedB> = (0..kt).map(|l| PackedB::pack(&nz.fl[l * r * r..(l + 1) * r * r], r, r)).collect();
    let mut p_stack = vec![0i16; d.m * d.k];
    par_chunks_mut(&mut p_stack, r * d.k, |i, pi| {
        let rows = d.rows_in_tile(i);
        let mut tmp = vec![0u32; rows * r];
        for (l, flp) in fl_packed.iter().enumerate() {
            kernel_block(&x[i * r * d.k + l * r..], d.k, flp, 0, r, 0, rows, r, &mut tmp, r, false);
            for row in 0..rows {
                for c in 0..r {
                    pi[row * d.k + l * r + c] = f.red(tmp[row * r + c]) as i16;
                }
            }
        }
    });
    let w_packed = PackedB::pack(&job.b[t], d.k, d.n);
    let fr_packed = PackedB::pack(&nz.fr, r, d.n);
    let t_noise = clk.elapsed().as_secs_f64() * 1e3;
    let pre = h.rate_prefix();
    let fkeys = h.fold_keys();
    let nh_key = h.nh_key();
    let tile_results = par_map(mt * nt, |ij| {
        let (i, j) = (ij / nt, ij % nt);
        let rows = d.rows_in_tile(i);
        let mut ctile = vec![0u32; rows * r];
        let mut tmp = vec![0u32; rows * r];
        let mut bytes = vec![0u8; rows * r];
        let mut st = MineStats { best: u64::MAX, ..Default::default() };
        for l in 0..kt {
            let off = i * r * d.k + l * r;
            kernel_block(&x[off..], d.k, &w_packed, l * r, r, j * r, rows, r, &mut tmp, r, false);
            kernel_block(&p_stack[off..], d.k, &fr_packed, 0, r, j * r, rows, r, &mut tmp, r, true);
            if !do_hash {
                for (c, &v) in ctile.iter_mut().zip(&tmp) {
                    *c = f.add(*c, f.red(v));
                }
                continue;
            }
            match tm {
                TranscriptMode::ProductTile => {
                    for ((c, &v), b_out) in ctile.iter_mut().zip(&tmp).zip(&mut bytes) {
                        let rv = f.red(v);
                        *c = f.add(*c, rv);
                        *b_out = rv as u8;
                    }
                }
                TranscriptMode::RunningSum => {
                    for ((c, &v), b_out) in ctile.iter_mut().zip(&tmp).zip(&mut bytes) {
                        *c = f.add(*c, f.red(v));
                        *b_out = *c as u8;
                    }
                }
            }
            digest_tile_subblocks(&pre, &fkeys, &nh_key, t, i, l, j, r, rows / SUB_R, &bytes, dm, target, &mut st);
        }
        (ctile, st)
    });
    let mut c_out = vec![0u32; d.m * d.n];
    let mut total_st = MineStats { best: u64::MAX, ..Default::default() };
    for (ij, (ctile, st)) in tile_results.into_iter().enumerate() {
        let (i, j) = (ij / nt, ij % nt);
        for row in 0..d.rows_in_tile(i) {
            c_out[(i * r + row) * d.n + j * r..(i * r + row) * d.n + (j + 1) * r].copy_from_slice(&ctile[row * r..(row + 1) * r]);
        }
        total_st = total_st.merge(st);
    }
    let t_mine = clk.elapsed().as_secs_f64() * 1e3;
    (c_out, total_st, PlaneTimings { noise_ms: t_noise, mine_ms: t_mine - t_noise, denoise_ms: 0.0 })
}

/// `C = C' - (A F_L) F_R - E_L (E_R B')` for the header `h` that produced `c_prime` (`4 n^2 r` skinny denoising).
pub fn denoise_plane_honest(job: &Job, h: &Header, t: usize, mut c_prime: Vec<u32>) -> Vec<u32> {
    let (d, f) = (job.dims, job.primes[t]);
    let nz = sample_noise(h, t, &d, &f);
    let el16 = to_i16(&nz.el);
    let fl16 = to_i16(&nz.fl);
    let b1 = noised_b_packed(Some(&job.b[t]), &fl16, &nz.fr, &d, &f);
    let afl = matmul_mod(&job.a[t], d.m, &nz.fl, d.k, d.r, &f); // M x K x r
    let erb: Vec<u32> = gemm(&to_i16(&nz.er), d.r, &b1).into_iter().map(|v| f.red(v)).collect(); // r x K x N
    let mut left2r = vec![0i16; d.m * 2 * d.r];
    for i in 0..d.m {
        for c in 0..d.r {
            left2r[i * 2 * d.r + c] = afl[i * d.r + c] as i16;
            left2r[i * 2 * d.r + d.r + c] = el16[i * d.r + c];
        }
    }
    let mut right2r = vec![0u32; 2 * d.r * d.n];
    right2r[..d.r * d.n].copy_from_slice(&nz.fr);
    right2r[d.r * d.n..].copy_from_slice(&erb);
    let corr = gemm(&left2r, d.m, &PackedB::pack(&right2r, 2 * d.r, d.n)); // (M x 2r) * (2r x N) = 2 M N r
    for (cp, &cv) in c_prime.iter_mut().zip(&corr) {
        *cp = f.sub(*cp, f.red(cv));
    }
    c_prime
}

/// Naive `A = B = 0` zero-miner (`2 n^2 r` setup forming dense `E = E_L E_R` and `F = F_L F_R`).
pub fn solve_plane_naive_zero(
    d: &Dims, f: &Prime, h: &Header, t: usize, tm: TranscriptMode, dm: DigestMode, target: u64,
) -> MineStats {
    let nz = sample_noise(h, t, d, f);
    let a1 = noised_a(None, &to_i16(&nz.el), &nz.er, d, f);
    let b1 = noised_b_packed(None, &to_i16(&nz.fl), &nz.fr, d, f);
    mine_plane_fused(h, t, d, f, &a1, &b1, tm, dm, target, true).1
}

/// **NEW ATTACK**: Stacked-`H_{i,l}` `A = B = 0` Cheater (`M_{i,l,j} = H_{i,l} * F_{R,j}`).
/// Skips `F_L * F_R` (`K*N*r` MACs), skips `4 n^2 r` denoising, and pins `PackedB(F_R)` (`r x N` ONLY!)
/// in L1/L2 cache while streaming a single stacked `((M*K/r) x r)` matrix `H_stack` (including
/// prefix-summed `G^{(l)} = sum_{l'<=l} E_{R,l'} F_{L,l'}` for `TranscriptMode::RunningSum`!).
pub fn solve_plane_stacked_cheater(
    d: &Dims, f: &Prime, h: &Header, t: usize, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> MineStats {
    let (r, mt, kt, nt) = (d.r, d.row_tiles(), d.k / d.r, d.n / d.r);
    let nz = sample_noise(h, t, d, f);
    // 1. G_l = E_{R,l} * F_{L,l} mod p (`kt` tiny `r x r` blocks, total `K * r^2` MACs)
    let mut g_blocks = par_map(kt, |l| {
        let mut er_l = vec![0u32; r * r];
        for row in 0..r {
            er_l[row * r..(row + 1) * r].copy_from_slice(&nz.er[row * d.k + l * r..row * d.k + (l + 1) * r]);
        }
        matmul_mod(&er_l, r, &nz.fl[l * r * r..(l + 1) * r * r], r, r, f)
    });
    if tm == TranscriptMode::RunningSum {
        for l in 1..kt {
            for idx in 0..r * r {
                g_blocks[l][idx] = f.add(g_blocks[l - 1][idx], g_blocks[l][idx]);
            }
        }
    }
    // 2. Stack H_{i,l} = E_{L,i} * G_l mod p into ONE `(mt * kt * r) x r` i16 matrix (`M * K * r` MACs)
    let g_packed: Vec<PackedB> = g_blocks.iter().map(|g| PackedB::pack(g, r, r)).collect();
    let el16 = to_i16(&nz.el);
    let mut h_stack = vec![0i16; mt * kt * r * r];
    par_chunks_mut(&mut h_stack, kt * r * r, |i, hi_slice| {
        let rows = d.rows_in_tile(i);
        let el_i = &el16[i * r * r..i * r * r + rows * r];
        let mut tmp = vec![0u32; rows * r];
        for l in 0..kt {
            kernel_block(el_i, r, &g_packed[l], 0, r, 0, rows, r, &mut tmp, r, false);
            for (dst, &v) in hi_slice[l * r * r..l * r * r + rows * r].iter_mut().zip(&tmp) {
                *dst = f.red(v) as i16;
            }
        }
    });
    // 3. Pack ONLY `F_R` (`r x N`: `K/r` times smaller than `B'` -> L1/L2-cache resident!)
    let fr_packed = PackedB::pack(&nz.fr, r, d.n);
    let pre = h.rate_prefix();
    let fkeys = h.fold_keys();
    let nh_key = h.nh_key();
    // 4. Stream stacked `H_{i,l}` against L1/L2-pinned `fr_packed` with zero `M x N` output matrix!
    let stats_vec = par_map(mt * kt, |il| {
        let (i, l) = (il / kt, il % kt);
        let rows = d.rows_in_tile(i);
        let h_il = &h_stack[il * r * r..il * r * r + rows * r];
        let mut row_panel = vec![0u32; rows * d.n];
        kernel_block(h_il, r, &fr_packed, 0, r, 0, rows, d.n, &mut row_panel, d.n, false);
        let mut st = MineStats { best: u64::MAX, ..Default::default() };
        if !do_hash {
            st.subtiles = (nt * (rows / SUB_R) * (r / SUB_R)) as u64;
            st.best = row_panel[0] as u64;
            return st;
        }
        let mut tile_bytes = vec![0u8; rows * r];
        for j in 0..nt {
            for row in 0..rows {
                let src = &row_panel[row * d.n + j * r..row * d.n + (j + 1) * r];
                for (b_out, &v) in tile_bytes[row * r..(row + 1) * r].iter_mut().zip(src) {
                    *b_out = f.red(v) as u8;
                }
            }
            digest_tile_subblocks(&pre, &fkeys, &nh_key, t, i, l, j, r, rows / SUB_R, &tile_bytes, dm, target, &mut st);
        }
        st
    });
    stats_vec.into_iter().fold(MineStats { best: u64::MAX, ..Default::default() }, MineStats::merge)
}

/// Stacked-`H_{i,l}` `A = B = 0` inadmissible cheater over single-plane `GF(M31)` (`LPN-PoUW`):
/// computes `G_l = E_{R,l} F_{L,l}`, `H_{i,l} = E_{L,i} G_l`, and streams `H_{i,l} F_{R,j} mod M31`
/// with zero `W` reads (100% rejected by `verify_lpn_winning_tile` / `block_admissible_m31`).
pub fn solve_lpn_stacked_cheater(
    d: &Dims, h: &Header, tm: TranscriptMode, dm: DigestMode, target: u64, do_hash: bool,
) -> MineStats {
    use crate::lpn_pouw::{
        add31, lpn_header_midstate, lpn_nh_key, lpn_ticket_from_midstate, matmul_m31, sample_lpn_noise,
    };
    let (r, mt, kt, nt) = (d.r, d.row_tiles(), d.k / d.r, d.n / d.r);
    let nz = sample_lpn_noise(h, d);
    let mut g_blocks = par_map(kt, |l| {
        let mut er_l = vec![0u32; r * r];
        for row in 0..r {
            er_l[row * r..(row + 1) * r].copy_from_slice(&nz.er[row * d.k + l * r..row * d.k + (l + 1) * r]);
        }
        matmul_m31(&er_l, r, &nz.fl[l * r * r..(l + 1) * r * r], r, r)
    });
    if tm == TranscriptMode::RunningSum {
        for l in 1..kt {
            for idx in 0..r * r {
                g_blocks[l][idx] = add31(g_blocks[l - 1][idx], g_blocks[l][idx]);
            }
        }
    }
    let mid = lpn_header_midstate(h);
    let nh_key = lpn_nh_key(h);
    let stats_vec = par_map(mt * kt, |il| {
        let (i, l) = (il / kt, il % kt);
        let rows = d.rows_in_tile(i);
        let el_i = &nz.el[i * r * r..i * r * r + rows * r];
        let h_il = matmul_m31(el_i, rows, &g_blocks[l], r, r);
        let row_panel = matmul_m31(&h_il, rows, &nz.fr, r, d.n);
        let mut st = MineStats { best: u64::MAX, ..Default::default() };
        if !do_hash {
            st.subtiles = (nt * (rows / SUB_R) * (r / SUB_R)) as u64;
            st.best = row_panel[0] as u64;
            return st;
        }
        let n_su = rows / SUB_R;
        let subs = r / SUB_R;
        for j in 0..nt {
            for su in 0..n_su {
                for sv in 0..subs {
                    let mut sub = [0u32; 256];
                    for rr in 0..SUB_R {
                        let off = (su * SUB_R + rr) * d.n + j * r + sv * SUB_R;
                        sub[rr * SUB_R..(rr + 1) * SUB_R].copy_from_slice(&row_panel[off..off + SUB_R]);
                    }
                    let z = lpn_ticket_from_midstate(&mid, &nh_key, dm, i, l, j, su, sv, &sub);
                    st.subtiles += 1;
                    if z < target {
                        st.winners += 1;
                    }
                    if z < st.best {
                        st.best = z;
                        st.best_at = (i as u16, l as u16, j as u16, su as u8, sv as u8);
                    }
                }
            }
        }
        st
    });
    stats_vec.into_iter().fold(MineStats { best: u64::MAX, ..Default::default() }, MineStats::merge)
}

/// Construct a Walsh-Hadamard `H_128`-tiled `PTQ1_0` weight (`K x N`, every `128 x 128` block is `H_128`,
/// which has full rank 128 and off-diagonal 32x32 rank 32, yet Kronecker unfolding rank 1 < 12):
/// used to test structural admissibility rejection of fast-transform structured weights.
pub fn hadamard_ptq1_weight(k: usize, n: usize) -> crate::vulkan_miner::Ptq1Weight {
    assert!(k % 128 == 0 && n % 128 == 0);
    let mut w = vec![0i8; k * n];
    for row in 0..k {
        let r_loc = row & 127;
        for col in 0..n {
            let c_loc = col & 127;
            w[row * n + col] = if (r_loc & c_loc).count_ones() & 1 == 0 { 1 } else { -1 };
        }
    }
    crate::vulkan_miner::Ptq1Weight::from_int_weight(&w, k, n).expect("H_128 is pure ternary")
}
