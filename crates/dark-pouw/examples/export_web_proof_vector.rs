// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Export one real full-width `Dark-PoUW` job on `Ternary Bonsai 2.5 27B` layer-0 stacked `gate|up`
//! (`5120 x 34816`) in native `PTQ1_0` format as a JSON vector for the in-browser verifier (`docs/verifier.js`).
//!
//! Protocol features exercised end-to-end:
//! - Full-width `5120 x 34816` (`mlp.gate_proj | mlp.up_proj`) ternary weights with integer group scales
//!   (`lq = 12`), encoded directly as `10,880` plane-independent `128 x 128` `PTQ1_0` blocks (`Ptq1WeightTree`).
//! - Real `T = 4` token embeddings (MTP draft-3 verify batch size `1 + 3`), rotated across all five `H_1024`
//!   Hadamard blocks, padded via batch-aware `TM = 16` short row tiles (`M = 16`, eliminating the 128-row tax).
//! - Fresh OS-entropy 3-custodian `Q5` Matrix-LWE at `d_LWE = 2560` (`187.6` bits classical / `168.6` bits
//!   quantum Core-SVP against one corrupt custodian, `m <= 2^16`). The key is discarded after verifying `0`
//!   decryption mismatches across all `T * 34,816` outputs and verifying exact mod-`Q5` hints `U_p = S_p W`.
//! - Full-width `WinningTileProof` (deterministic CBOR v2) + compact `4,160 B` `Ptq1WeightOpening` verified by
//!   `verify_winning_tile_ptq1` (Merkle path, `PTQ1_0` decode, full `128x128` rank >= 127, all 12 off-diagonal
//!   `32x32` ranks >= 24, `16x16` Kronecker unfolding rank >= 12).
//! - Public `v2` dual-prime (`p61^5 x M61^3`) ciphertext lift settlement (`settle_q5_lift`) verified on the full
//!   `5120 x 34816` output in Rust and exported on the winning strip's full-depth `5120 x 16` column slice so
//!   the browser verifies the exact `B_c * W = Y5 + Q5 * Z` identity in milliseconds.
//! - Five real tampered claims cross-checked against the Rust crate:
//!   1. Stacked-`H` zero-weight shortcut (passes unbound `verify_winning_tile`, fails `verify_winning_tile_ptq1`),
//!   2. Fake registered low-rank shift `J_128 - I_128` (full rank `128/128`, fails off-diag `32x32` rank `1 < 24`),
//!   3. Fake registered Walsh-Hadamard `H_128` (full `128/128`, off-diag `32/32`, fails Kronecker rank `1 < 12`),
//!   4. 1-trit flip in the opened `PTQ1_0` block (fails `PTQ1_0` Merkle root and settlement),
//!   5. Forged settlement output `Y5[0, 0] + 1` (fails `p61` and `M61` Freivalds legs).
//!
//! Usage: `cargo run --release --example export_web_proof_vector [-- OUT.json]`
//! Model directory: `$BONSAI27B_DIR`, else `$HOME/hfhss/models/Ternary-Bonsai-2.5-27B`.

use dark_pouw::barrett::Barrett;
use dark_pouw::bonsai_ternary_pouw::*;
use dark_pouw::cheater::{denoise_plane_honest, mine_plane_honest, solve_plane_stacked_cheater};
use dark_pouw::compact_mlwe::{noise_stream, sample_noise};
use dark_pouw::limb_gemm::{gemm_at_w, split_limbs_transposed, transpose};
use dark_pouw::par::{par_chunks_mut, par_map};
use dark_pouw::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use dark_pouw::proof_freivalds::{prove_winning_tile, verify_winning_tile, WinningTileProof};
use dark_pouw::vulkan_miner::{ptq1_0_encode, ptq1_0_trit, Ptq1Weight, PTQ1_BLOCK_BYTES, TILE};
use dark_pouw::weight_binding::{
    block_admissible, decode_ptq1_block_mod_p, kronecker_unfold_rank, min_off_diag_sub_rank,
    rank_mod_p, verify_winning_tile_ptq1, Ptq1WeightOpening, Ptq1WeightTree, RegisteredPtq1Weight,
};
use dark_pouw::xof::{ds, from_os_rng, Digest, FieldStream, SeedSource, Ts};
use hfhss_benches::qwen35_bridge::{QwenBpeTokenizer, SafetensorsShard};
use hfhss_benches::{add_p61, P61};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

const D: usize = 5120;
const I: usize = 17408;
const N_FULL: usize = 2 * I; // 34816 (`gate|up`)
const T_TOK: usize = 4; // Exact MTP draft-3 verify batch (`1 + 3 = 4`)
const M_PAD: usize = 16; // Batch-aware `TM = 16` short row tile
const D_LWE_DEPLOYED: usize = 2560; // >= 128-bit classical (187.6b) & quantum (168.6b) Core-SVP for Q5
const LQ: u32 = 12;
const A5_LIMB: u32 = 20;
const BQ5: Barrett = Barrett::new(Q5);
const TWO64_MOD_Q5: u64 = ((1u128 << 64) % Q5 as u128) as u64;

const LAYER: &str = "language_model.model.layers.0.";
const EMBED: &str = "language_model.model.embed_tokens.";
const PROMPT: &str = "Summarize this patient intake note privately without exposing any prompt tokens.";

fn f32s(raw: &[u8]) -> Vec<f32> {
    raw.chunks_exact(4).map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}
fn u16s(raw: &[u8]) -> Vec<u16> {
    raw.chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]])).collect()
}
fn u32s(raw: &[u8]) -> Vec<u32> {
    raw.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}
fn signs_i8(v: &[f32]) -> Vec<i8> {
    v.iter().map(|&s| if s < 0.0 { -1 } else { 1 }).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().fold(String::with_capacity(2 * b.len()), |mut s, x| {
        let _ = write!(s, "{x:02x}");
        s
    })
}

fn b64(b: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut s = String::with_capacity(b.len().div_ceil(3) * 4);
    for c in b.chunks(3) {
        let v = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        for k in 0..4 {
            s.push(if k <= c.len() { T[(v >> (18 - 6 * k)) as usize & 63] as char } else { '=' });
        }
    }
    s
}

fn pack_i40_le(vals: &[i64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 5);
    for &v in vals {
        assert!(v.unsigned_abs() < (1u64 << 39), "value {v} overflows signed 40-bit packing");
        let b = v.to_le_bytes();
        out.extend_from_slice(&b[..5]);
    }
    out
}

fn json_nums<T: std::fmt::Display>(v: &[T]) -> String {
    let mut s = String::from("[");
    for (i, x) in v.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        let _ = write!(s, "{x}");
    }
    s.push(']');
    s
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

#[inline(always)]
fn reduce_q5_any(x: i128) -> u64 {
    let u = x.unsigned_abs();
    let hi = BQ5.reduce_u128(BQ5.reduce_u128(u >> 64) as u128 * TWO64_MOD_Q5 as u128);
    let r = BQ5.reduce_u128(hi as u128 + (u as u64) as u128);
    if x < 0 && r != 0 { Q5 - r } else { r }
}

#[inline(always)]
fn add_q5(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q5 { s - Q5 } else { s }
}

#[inline(always)]
fn limb5_combine(c: &[i64], t_tok: usize, n: usize, t: usize, j: usize) -> i128 {
    c[t * n + j] as i128 + ((c[(t_tok + t) * n + j] as i128) << A5_LIMB)
}

fn expand_a5_d(seed_a: &Digest, batch: u64, t_tok: usize, d_lwe: usize) -> Vec<u64> {
    let mut a = vec![0u64; t_tok * d_lwe];
    par_chunks_mut(&mut a, d_lwe, |t, row| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"mlwe5_a").absorb_u64(batch).absorb_u32(t as u32);
        let mut st = ha.reader();
        for v in row {
            *v = st.next_below(Q5);
        }
    });
    a
}

/// 3-custodian `Q5` Matrix-LWE key at arbitrary `d_lwe` (`d_lwe = 2560` deployed for >= 128b quantum Core-SVP).
struct Mlwe5KeyD {
    d_lwe: usize,
    k: usize,
    shares: [Vec<i8>; 3],
}

impl Mlwe5KeyD {
    fn keygen_3custodian(d_lwe: usize, k: usize, seeds: &SeedSource) -> Self {
        let own = seeds.draw3(b"mlwe5/keygen");
        let shares = std::array::from_fn(|party| {
            let mut s = vec![0i8; d_lwe * k];
            par_chunks_mut(&mut s, k.max(1), |d, row| {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(&own[party]).absorb(b"mlwe5_sk").absorb_u32(party as u32).absorb_u32(d as u32);
                let mut st = h.reader();
                for v in row {
                    *v = match st.next_mod(6) { 0 => -1, 1 => 1, _ => 0 };
                }
            });
            s
        });
        Self { d_lwe, k, shares }
    }

    fn encrypt_3custodian_shares(
        &self,
        m_shares: &[[i128; 3]],
        t_tok: usize,
        plan: &Dec5Plan,
        seeds: &SeedSource,
    ) -> (Mlwe5Ct, [Vec<i128>; 3]) {
        let (seed_a, seed_e, batch) = (seeds.draw(b"mlwe5/seed_a"), seeds.draw3(b"mlwe5/seed_e"), 0u64);
        let a_mat = expand_a5_d(&seed_a, batch, t_tok, self.d_lwe);
        let at = split_limbs_transposed(&a_mat, t_tok, self.d_lwe, A5_LIMB);
        let delta = plan.jr.delta() as i128;
        let mut body = vec![0u64; t_tok * self.k];
        let mut as_exact: [Vec<i128>; 3] = std::array::from_fn(|_| vec![0i128; t_tok * self.k]);
        for p in 0..3 {
            let as_p: Vec<i64> = gemm_at_w(&at, 2 * t_tok, self.d_lwe, &self.shares[p], self.k);
            for t in 0..t_tok {
                for col in 0..self.k {
                    as_exact[p][t * self.k + col] = limb5_combine(&as_p, t_tok, self.k, t, col);
                }
            }
            par_chunks_mut(&mut body, self.k.max(1), |t, b_row| {
                let mut st = noise_stream(&seed_e[p], p, &seed_a, batch, t);
                for (col, dst) in b_row.iter_mut().enumerate() {
                    let e_p = sample_noise(&mut st) as i128;
                    let msg = delta * reduce_q5_any(m_shares[t * self.k + col][p]) as i128;
                    *dst = add_q5(*dst, BQ5.reduce_i128(as_exact[p][t * self.k + col] + msg + e_p));
                }
            });
        }
        (Mlwe5Ct { t_tok, k: self.k, seed_a, batch, b_body: body }, as_exact)
    }

    /// Exact mod-`Q5` offline custodian hints `U_p = S_p * W_sub in Z^{d_lwe x N_sub}`.
    fn precompute_hints(&self, w_sub: &IntWeight) -> [Vec<i32>; 3] {
        assert_eq!(self.k, w_sub.k);
        std::array::from_fn(|p| {
            let s_t: Vec<i32> = transpose(&self.shares[p].iter().map(|&v| v as i32).collect::<Vec<_>>(), self.d_lwe, self.k);
            let u64s: Vec<i64> = gemm_at_w(&s_t, self.d_lwe, self.k, &w_sub.w, w_sub.n);
            u64s.into_iter().map(|v| i32::try_from(v).expect("hint fits i32")).collect()
        })
    }
}

/// Load a full Bonsai MLX 2-bit projection stored as `rows x cols` (`output x input`).
fn load_proj_full(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<(Vec<i8>, Vec<f32>, Vec<i8>), String> {
    let words = u32s(&sh.read_raw(&format!("{LAYER}{name}.weight"))?);
    let scales = u16s(&sh.read_raw(&format!("{LAYER}{name}.scales"))?);
    let biases = u16s(&sh.read_raw(&format!("{LAYER}{name}.biases"))?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{LAYER}{name}.signs"))?));
    let (codes, sc) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
    Ok((codes, sc, signs))
}

/// Real embedding rows (dequantized, inverse-rotated as the Bonsai runtime stores them), full `D = 5120`.
fn embed_rows(sh: &SafetensorsShard, ids: &[u32]) -> Result<Vec<f32>, String> {
    let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{EMBED}weight"), &rows)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{EMBED}scales"), &rows)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{EMBED}biases"), &rows)?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{EMBED}signs"))?));
    let g = D / GROUP;
    let mut out = Vec::with_capacity(ids.len() * D);
    for r in 0..ids.len() {
        let mut row = vec![0f32; D];
        for (w, &word) in words[r * D / 16..(r + 1) * D / 16].iter().enumerate() {
            for lane in 0..16 {
                let c = 16 * w + lane;
                let q = ((word >> (2 * lane)) & 3) as f32;
                row[c] = q * f16_to_f32(scales[r * g + c / GROUP]) + f16_to_f32(biases[r * g + c / GROUP]);
            }
        }
        signed_fwht_f32(&mut row, &vec![1i8; D], HADAMARD_BLOCK);
        for (v, &s) in row.iter_mut().zip(&signs) {
            if s < 0 {
                *v = -*v;
            }
        }
        out.extend_from_slice(&row);
    }
    Ok(out)
}

fn ts_digest(domain: u8, msg: &[u8]) -> [u8; 32] {
    let mut h = Ts::new(domain);
    h.absorb(msg);
    h.digest()
}

fn opening_json(open: &Ptq1WeightOpening) -> String {
    let mut path_flat = Vec::with_capacity(open.path.len() * 32);
    for d in &open.path {
        path_flat.extend_from_slice(d);
    }
    let qb: Vec<u8> = open.q.iter().map(|&v| v as u8).collect();
    format!(
        "{{\"blocks_b64\":\"{}\",\"q_b64\":\"{}\",\"path_b64\":\"{}\",\"bytes\":{}}}",
        b64(&open.blocks),
        b64(&qb),
        b64(&path_flat),
        open.blocks.len() + open.q.len() + path_flat.len(),
    )
}

/// Build and mine a real fake-registered `16 x 128 x 128` `PTQ1_0` job for a structured ternary block
/// (`J_128 - I_128` or Walsh-Hadamard `H_128`), verifying that unbound verification + full-rank pass while
/// `verify_winning_tile_ptq1` rejects it.
fn build_structured_tamper(label: &str, w_int: &[i8], sigma_byte: u8) -> (Header, Dims, u64, WinningTileProof, RegisteredPtq1Weight, Ptq1WeightOpening, usize, usize, usize) {
    let d = Dims { m: M_PAD, k: TILE, n: TILE, r: TILE };
    let primes = primes5();
    let ptq = Ptq1Weight::from_int_weight(w_int, TILE, TILE).expect("structured block must be valid PTQ1_0");
    let ptree = Ptq1WeightTree::commit(&ptq);
    let b_planes: Vec<Vec<u8>> = primes.iter().map(|f| ptq.residue_plane(f)).collect();
    let mut st = {
        let mut h = Ts::new(ds::SEED);
        h.absorb(b"dark-pouw/web-tamper-a/").absorb(label.as_bytes());
        h.reader()
    };
    let a_planes: Vec<Vec<u8>> = primes.iter().map(|f| (0..d.m * d.k).map(|_| st.next_mod(f.p) as u8).collect()).collect();
    let job = Job::commit(d, primes.clone(), a_planes, b_planes);
    let subtiles = (primes.len() * d.transcript_subtiles()) as u64;
    let target = u64::MAX / (subtiles / 4).max(1);
    let sigma = ts_digest(ds::LEAF, &[sigma_byte; 32]);
    let mut hdr = Header { sigma, eta: 0, root: job.root() };
    let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
    for eta in 1u64.. {
        hdr = Header { sigma, eta, root: job.root() };
        let res = par_map(primes.len(), |t| {
            mine_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true)
        });
        let mut winners = 0u64;
        best.0 = u64::MAX;
        for (t, (_, ms, _)) in res.into_iter().enumerate() {
            winners += ms.winners;
            if ms.best < best.0 {
                best = (ms.best, t, ms.best_at);
            }
        }
        if winners > 0 {
            break;
        }
    }
    let (_, bt, at) = best;
    let pf = prove_winning_tile(&job, &hdr, bt, at.0 as usize, at.1 as usize, at.2 as usize, at.3 as usize, at.4 as usize);
    let open = ptree.open(&pf);
    let f = primes[bt];
    let dec = decode_ptq1_block_mod_p(&open.blocks, &open.q, &f);
    let full_rk = rank_mod_p(&dec, TILE, &f);
    let min_off = min_off_diag_sub_rank(&dec, TILE, &f);
    let kron_rk = kronecker_unfold_rank(&dec, TILE, &f);
    assert!(verify_winning_tile(&hdr, &d, &primes, &pf, DigestMode::TurboShake256, target), "{label}: unbound must accept");
    assert!(!block_admissible(&dec, TILE, &f), "{label}: block_admissible must reject");
    assert!(!verify_winning_tile_ptq1(&hdr, &d, &primes, &pf, DigestMode::TurboShake256, target, &ptree.record, &open), "{label}: registered ptq1 must reject");
    (hdr, d, target, pf, ptree.record, open, full_rk, min_off, kron_rk)
}

fn main() -> Result<(), String> {
    let out_path = std::env::args().nth(1).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("docs/vectors/real_bonsai27b_proof.json"));
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B")
    });
    let t_start = Instant::now();
    let layer = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let embed = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
    let tok = QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;

    // 1. Load REAL full-width `gate|up` (5120 x 34816) from Ternary Bonsai 2.5 27B layer 0.
    eprintln!("[export] loading full layer-0 gate_proj + up_proj (5120 x 34816)...");
    let (g_codes, g_scales, signs) = load_proj_full(&layer, "mlp.gate_proj", I, D)?;
    let (u_codes, u_scales, u_signs) = load_proj_full(&layer, "mlp.up_proj", I, D)?;
    assert_eq!(signs, u_signs, "gate_proj and up_proj share the layer-0 Hadamard signs");
    let w_gate = IntWeight::from_ternary("bonsai27b.l0.gate_proj", &g_codes, &g_scales, I, D, LQ);
    let w_up = IntWeight::from_ternary("bonsai27b.l0.up_proj", &u_codes, &u_scales, I, D, LQ);
    let w = IntWeight::hstack("bonsai27b.l0.gate_up", &[&w_gate, &w_up]);
    assert_eq!((w.k, w.n), (D, N_FULL));
    let trits_total = g_codes.len() + u_codes.len();
    let trits_nonzero = g_codes.iter().chain(&u_codes).filter(|&&c| c != 0).count();
    drop((g_codes, g_scales, u_codes, u_scales, w_gate, w_up));

    // Encode full 5120 x 34816 into native PTQ1_0 and commit the plane-independent PTQ1_0 Merkle tree.
    let t_reg = Instant::now();
    let ptq = Ptq1Weight::from_int_weight(&w.w, D, N_FULL)?;
    let ptree = Ptq1WeightTree::commit(&ptq);
    let reg_ms = t_reg.elapsed().as_secs_f64() * 1e3;
    eprintln!("[export] PTQ1_0 weight tree committed ({} blocks, {:.1} ms)", (D / TILE) * (N_FULL / TILE), reg_ms);

    if std::env::args().nth(1).as_deref() == Some("--check-admissibility") {
        let fields = primes5();
        let tiles = (D / TILE) * (N_FULL / TILE);
        if !ptree.all_blocks_admissible(&fields) {
            return Err("registered layer-0 tensor contains an inadmissible block".into());
        }
        let columns = N_FULL / TILE;
        let m31 = dark_pouw::par::par_map(tiles, |i| {
            let opening = ptree.open_tile(i / columns, i % columns);
            let block = dark_pouw::lpn_pouw::decode_ptq1_block_m31(&opening.blocks, &opening.q);
            dark_pouw::lpn_pouw::block_admissible_m31(&block, TILE)
        });
        if let Some(i) = m31.iter().position(|ok| !ok) {
            return Err(format!("inadmissible M31 block at ({}, {})", i / columns, i % columns));
        }
        println!("{tiles} registered blocks accepted over {} byte primes and M31 ({} checks)", fields.len(), tiles * (fields.len() + 1));
        return Ok(());
    }

    // 2. Real prompt token embeddings (T = 4 MTP draft-3 verify batch), rotated across all 5 H_1024 blocks.
    let ids_all = tok.encode(PROMPT)?;
    assert!(ids_all.len() >= T_TOK);
    let ids = &ids_all[..T_TOK];
    let mut xf = embed_rows(&embed, ids)?;
    for r in 0..T_TOK {
        signed_fwht_f32(&mut xf[r * D..(r + 1) * D], &signs, HADAMARD_BLOCK);
    }
    let plan = Dec5Plan::for_weight(&w, T_TOK * N_FULL);
    assert!(plan.fail_log2 <= DEC5_FAIL_LOG2_MAX);
    let max_l2 = (0..T_TOK)
        .map(|t| xf[t * D..(t + 1) * D].iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt())
        .fold(0.0, f64::max);
    let x_scale = 0.9 * plan.x_l2_max / max_l2;
    let x: Vec<i64> = xf.iter().map(|&v| (v as f64 * x_scale).round() as i64).collect();
    let x_l2 = (0..T_TOK)
        .map(|t| x[t * D..(t + 1) * D].iter().map(|&v| (v * v) as f64).sum::<f64>().sqrt())
        .fold(0.0, f64::max);
    assert!(x_l2 <= plan.x_l2_max);

    // 3. Fresh OS-entropy 3-custodian Q5 Matrix-LWE encryption at d_LWE = 2560 (187.6b classical / 168.6b quantum).
    let mut share_st = {
        let mut h = Ts::new(ds::SEED);
        h.absorb(&from_os_rng()).absorb(b"web-vector/shares-v2");
        h.reader()
    };
    let shares: Vec<[i128; 3]> = x
        .iter()
        .map(|&v| {
            let a = (share_st.next_below(1 << 50) as i128) - (1i128 << 49);
            let b = (share_st.next_below(1 << 50) as i128) - (1i128 << 49);
            [a, b, v as i128 - a - b]
        })
        .collect();
    let key = Mlwe5KeyD::keygen_3custodian(D_LWE_DEPLOYED, D, &SeedSource::OsEntropy);
    let (ct, as_exact) = key.encrypt_3custodian_shares(&shares, T_TOK, &plan, &SeedSource::OsEntropy);
    let b_c = ct.centered();

    // 4. Commit and mine FULL-WIDTH 5120 x 34816 with batch-aware TM = 16 short row tiles!
    let primes = primes5();
    let (a_planes, m_pad) = ct.planes_for_miner(M_PAD, &primes);
    assert_eq!(m_pad, M_PAD);
    let w_planes = w.residue_planes(&primes);
    let d = Dims { m: M_PAD, k: D, n: N_FULL, r: TILE_R5 };

    let t_commit = Instant::now();
    let job = Job::commit(d, primes.clone(), a_planes, w_planes);
    let commit_ms = t_commit.elapsed().as_secs_f64() * 1e3;

    let subtiles = (primes.len() * d.transcript_subtiles()) as u64;
    let target = u64::MAX / (subtiles / 4).max(1);
    let sigma = ts_digest(ds::LEAF, b"dark-pouw/bonsai27b/l0/gate_up/ptq1_0/tm16");

    let t_mine = Instant::now();
    let mut nonces_tried = 0u64;
    let mut winners = 0u64;
    let mut hdr = Header { sigma, eta: 0, root: job.root() };
    let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
    let mut outs: Vec<Vec<u32>> = Vec::new();
    for eta in 1u64.. {
        nonces_tried += 1;
        hdr = Header { sigma, eta, root: job.root() };
        let res = par_map(primes.len(), |t| {
            mine_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true)
        });
        outs.clear();
        winners = 0;
        best.0 = u64::MAX;
        for (t, (c_out, ms, _)) in res.into_iter().enumerate() {
            outs.push(c_out);
            winners += ms.winners;
            if ms.best < best.0 {
                best = (ms.best, t, ms.best_at);
            }
        }
        if winners > 0 {
            break;
        }
    }
    let mine_ms = t_mine.elapsed().as_secs_f64() * 1e3;
    let c_primes = std::mem::take(&mut outs);
    outs = par_map(primes.len(), |t| denoise_plane_honest(&job, &hdr, t, c_primes[t].clone()));
    let (_, bt, at) = best;
    let t_prove = Instant::now();
    let pf = prove_winning_tile(&job, &hdr, bt, at.0 as usize, at.1 as usize, at.2 as usize, at.3 as usize, at.4 as usize);
    let opening = ptree.open(&pf);
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;
    let cbor = pf.to_deterministic_cbor();
    assert_eq!(WinningTileProof::from_deterministic_cbor(&cbor).map_err(|e| format!("{e:?}"))?, pf);

    let t_ver = Instant::now();
    let honest_tile = verify_winning_tile(&hdr, &d, &primes, &pf, DigestMode::TurboShake256, target);
    let honest_ptq1 = verify_winning_tile_ptq1(&hdr, &d, &primes, &pf, DigestMode::TurboShake256, target, &ptree.record, &opening);
    let verify_ms = t_ver.elapsed().as_secs_f64() * 1e3;
    assert!(honest_tile && honest_ptq1, "honest full-width PTQ1_0 proof must verify");

    let win_prime = primes[bt];
    let win_block = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &win_prime);
    let win_full_rk = rank_mod_p(&win_block, TILE, &win_prime);
    let win_min_off = min_off_diag_sub_rank(&win_block, TILE, &win_prime);
    let win_kron_rk = kronecker_unfold_rank(&win_block, TILE, &win_prime);
    eprintln!(
        "[export] full-width 5120x34816 TM=16 mined in {:.1} ms (eta={}, {} winners), CBOR {} B, PTQ1 opening {} B, ranks=({}/128, off32={}/32, kron={}/16)",
        mine_ms, hdr.eta, winners, cbor.len(), opening.blocks.len() + opening.q.len() + 32 * opening.path.len(), win_full_rk, win_min_off, win_kron_rk
    );

    // 5. Full-width CRT5 + Full-width Rust v2 settlement + Full-width 3-custodian decryption check!
    let crt = Crt5::new();
    let active_full = T_TOK * N_FULL;
    let y5_full = par_map(active_full, |idx| {
        crt.reconstruct_centered(&std::array::from_fn(|t| outs[t][idx]))
    });
    let z_full = lift_quotient(&b_c, T_TOK, &w, &y5_full);
    let t_settle_full = Instant::now();
    let full_settle_ok = settle_q5_lift(&b_c, &w, &y5_full, &z_full, T_TOK, &hdr.root).is_some();
    let settle_full_ms = t_settle_full.elapsed().as_secs_f64() * 1e3;
    assert!(full_settle_ok, "full-width 5120x34816 v2 settlement must accept");

    // Extract the winning strip's full-depth 5120 x 16 column slice for sub-5ms browser settlement!
    let col0 = (pf.j as usize) * TILE + (pf.sv as usize) * 16;
    const N_SETTLE: usize = 16;
    let mut w_slice_vec = Vec::with_capacity(D * N_SETTLE);
    for kk in 0..D {
        w_slice_vec.extend_from_slice(&w.w[kk * N_FULL + col0..kk * N_FULL + col0 + N_SETTLE]);
    }
    let mut w_slice = IntWeight {
        name: format!("bonsai27b.l0.gate_up[:, {col0}..{}]", col0 + N_SETTLE),
        k: D,
        n: N_SETTLE,
        w: w_slice_vec,
        col_scale: w.col_scale[col0..col0 + N_SETTLE].to_vec(),
        lq: LQ,
        col_l2sq_max: 0,
        wmax: 0,
        col_l1_max: 0,
        scale_rel_err_rms: w.scale_rel_err_rms,
    };
    let mut l1s = [0u64; N_SETTLE];
    let mut l2s = [0u64; N_SETTLE];
    for kk in 0..D {
        for j in 0..N_SETTLE {
            let a = w_slice.w[kk * N_SETTLE + j].unsigned_abs() as u64;
            l1s[j] += a;
            l2s[j] += a * a;
            w_slice.wmax = w_slice.wmax.max(a as u32);
        }
    }
    w_slice.col_l1_max = l1s.into_iter().max().unwrap();
    w_slice.col_l2sq_max = l2s.into_iter().max().unwrap();

    let mut y5_slice = Vec::with_capacity(T_TOK * N_SETTLE);
    let mut z_slice = Vec::with_capacity(T_TOK * N_SETTLE);
    for t in 0..T_TOK {
        for j in 0..N_SETTLE {
            y5_slice.push(y5_full[t * N_FULL + col0 + j]);
            z_slice.push(z_full[t * N_FULL + col0 + j]);
        }
    }
    let t_settle_slice = Instant::now();
    let honest_settle_slice = settle_q5_lift(&b_c, &w_slice, &y5_slice, &z_slice, T_TOK, &hdr.root).is_some();
    let settle_slice_ms = t_settle_slice.elapsed().as_secs_f64() * 1e3;
    assert!(honest_settle_slice, "winning-strip 5120x16 v2 settlement must accept");

    // Verify exact mod-Q5 offline custodian hints U_p = S_p * W_slice match (A S_p) * W_slice bit-for-bit,
    // and check 3-custodian distributed decryption across ALL T * 34,816 outputs!
    let hints_slice = key.precompute_hints(&w_slice);
    let a_mat = expand_a5_d(&ct.seed_a, ct.batch, T_TOK, D_LWE_DEPLOYED);
    let at = split_limbs_transposed(&a_mat, T_TOK, D_LWE_DEPLOYED, A5_LIMB);
    for p in 0..3 {
        let au_limbs = gemm_at_w(&at, 2 * T_TOK, D_LWE_DEPLOYED, &hints_slice[p], N_SETTLE);
        for t in 0..T_TOK {
            for j in 0..N_SETTLE {
                let via_hint = BQ5.reduce_i128(limb5_combine(&au_limbs, T_TOK, N_SETTLE, t, j));
                let direct: i128 = (0..D).map(|kk| as_exact[p][t * D + kk] * w_slice.w[kk * N_SETTLE + j] as i128).sum();
                assert_eq!(via_hint, BQ5.reduce_i128(direct), "mod-Q5 hint U_p = S_p W identity mismatch");
            }
        }
    }
    let neg_au_full: [Vec<u64>; 3] = std::array::from_fn(|p| {
        par_map(T_TOK * N_FULL, |idx| {
            let (t, j) = (idx / N_FULL, idx % N_FULL);
            let s: i128 = (0..D).map(|kk| as_exact[p][t * D + kk] * w.w[kk * N_FULL + j] as i128).sum();
            BQ5.reduce_i128(-s)
        })
    });
    let mask_seed = {
        let base = SeedSource::OsEntropy.draw(b"mlwe5/dec-mask");
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&base).absorb(b"mlwe5/dec-mask").absorb(&ct.seed_a).absorb_u64(ct.batch);
        h.digest()
    };
    let mut dec_shares = vec![[0u64; 3]; active_full];
    par_chunks_mut(&mut dec_shares, 64, |blk, chunk| {
        let mut hq = Ts::new(ds::NOISE);
        hq.absorb(&mask_seed).absorb(b"mlwe5_dist_q_blk").absorb_u64(blk as u64);
        let mut stq: FieldStream = hq.reader();
        let mut hp = Ts::new(ds::NOISE);
        hp.absorb(&mask_seed).absorb(b"mlwe5_dist_po2_blk").absorb_u64(blk as u64);
        let mut stp = hp.reader();
        for (off, dst) in chunk.iter_mut().enumerate() {
            let idx = blk * 64 + off;
            let y = if y5_full[idx] < 0 { (y5_full[idx] + Q5 as i64) as u64 } else { y5_full[idx] as u64 };
            let u_arr = [plan.jr.offset_share0(add_q5(y, neg_au_full[0][idx])), neg_au_full[1][idx], neg_au_full[2][idx]];
            *dst = plan.jr.round_authenticated(idx, u_arr, &mut stq, &mut stp);
        }
    });
    let dec_mismatches: usize = par_map(active_full, |idx| {
        let (t, j) = (idx / N_FULL, idx % N_FULL);
        let want: i64 = (0..D).map(|kk| x[t * D + kk] * w.w[kk * N_FULL + j] as i64).sum();
        let s = dec_shares[idx].iter().fold(0u64, |a, &v| add_p61(a, v));
        let got = if s > P61 / 2 { -((P61 - s) as i64) } else { s as i64 };
        usize::from(got != want)
    })
    .into_iter()
    .sum();
    assert_eq!(dec_mismatches, 0, "custodian decryption mismatch across 5120x34816");
    // Discard the key explicitly.
    drop(key);
    eprintln!("[export] 3-custodian decryption verified: 0/{active_full} mismatches across full 5120x34816!");

    // Pack winning strip's 5120 x 16 weights as PTQ1_0 blocks (40 * 16 * 29 = 18,560 B).
    let ptq_slice = Ptq1Weight::from_int_weight(&w_slice.w, D, N_SETTLE)?;

    // 6. Construct and cross-check all 5 interactive tampers in Rust!
    // Tamper 1: Stacked-H zero-weight shortcut (commits own zero job at full 16x5120x34816, mines real winning
    // ticket with `solve_plane_stacked_cheater`, passes unbound `verify_winning_tile`, fails `verify_winning_tile_ptq1`).
    let t1_d = Dims { m: M_PAD, k: D, n: N_FULL, r: TILE };
    let zero_a: Vec<Vec<u8>> = (0..primes.len()).map(|_| vec![0u8; t1_d.m * t1_d.k]).collect();
    let zero_b: Vec<Vec<u8>> = (0..primes.len()).map(|_| vec![0u8; t1_d.k * t1_d.n]).collect();
    let job_zero = Job::commit(t1_d, primes.clone(), zero_a, zero_b);
    let sigma_z = ts_digest(ds::LEAF, b"dark-pouw/web-tamper/stacked-h");
    let mut hdr_z = Header { sigma: sigma_z, eta: 0, root: job_zero.root() };
    let mut best_z = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
    for eta in 1u64.. {
        hdr_z = Header { sigma: sigma_z, eta, root: job_zero.root() };
        let res = par_map(primes.len(), |t| {
            solve_plane_stacked_cheater(&t1_d, &primes[t], &hdr_z, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true)
        });
        let mut wins = 0u64;
        best_z.0 = u64::MAX;
        for (t, ms) in res.into_iter().enumerate() {
            wins += ms.winners;
            if ms.best < best_z.0 {
                best_z = (ms.best, t, ms.best_at);
            }
        }
        if wins > 0 {
            break;
        }
    }
    let (_, zt, zat) = best_z;
    let pf_z = prove_winning_tile(&job_zero, &hdr_z, zt, zat.0 as usize, zat.1 as usize, zat.2 as usize, zat.3 as usize, zat.4 as usize);
    let cbor_z = pf_z.to_deterministic_cbor();
    let open_z_honest = ptree.open(&pf_z);
    let t1_unbound = verify_winning_tile(&hdr_z, &t1_d, &primes, &pf_z, DigestMode::TurboShake256, target);
    let t1_registered = verify_winning_tile_ptq1(&hdr_z, &t1_d, &primes, &pf_z, DigestMode::TurboShake256, target, &ptree.record, &open_z_honest);
    assert!(t1_unbound && !t1_registered, "stacked-H must pass unbound and fail registered PTQ1_0");
    eprintln!("[export] Tamper 1 (Stacked-H zero-weight): unbound={t1_unbound}, registered_ptq1={t1_registered}");

    // Tamper 2: Fake registered low-rank shift `J_128 - I_128` (`-I + 1 1^T`, ternary {0, 1}, full rank 128/128,
    // off-diagonal 32x32 rank 1 < 24).
    let shift_w: Vec<i8> = (0..TILE * TILE).map(|idx| if idx / TILE == idx % TILE { 0 } else { 1 }).collect();
    let (hdr_t2, d_t2, tgt_t2, pf_t2, reg_t2, open_t2, rk_t2, off_t2, kron_t2) =
        build_structured_tamper("lowrank_shift", &shift_w, 0x22);
    assert_eq!(rk_t2, 128);
    assert_eq!(off_t2, 1);
    eprintln!("[export] Tamper 2 (J_128 - I_128 shift): full={rk_t2}/128, off32={off_t2}/32, kron={kron_t2}/16 -> REJECTED");

    // Tamper 3: Fake registered Walsh-Hadamard `H_128` (ternary {-1, +1}, full rank 128/128, off-diag 32/32,
    // Kronecker 16x16 unfolding rank 1 < 12).
    let h128_w: Vec<i8> = (0..TILE * TILE)
        .map(|idx| if ((idx / TILE) & (idx % TILE)).count_ones() & 1 == 0 { 1 } else { -1 })
        .collect();
    let (hdr_t3, d_t3, tgt_t3, pf_t3, reg_t3, open_t3, rk_t3, off_t3, kron_t3) =
        build_structured_tamper("walsh_hadamard_h128", &h128_w, 0x33);
    assert_eq!(rk_t3, 128);
    assert_eq!(off_t3, 32);
    assert_eq!(kron_t3, 1);
    eprintln!("[export] Tamper 3 (Walsh-Hadamard H_128): full={rk_t3}/128, off32={off_t3}/32, kron={kron_t3}/16 -> REJECTED");

    // Tamper 4: Flip 1 nonzero ternary trit inside the opened winning PTQ1_0 block (re-encoding that 28 B column block).
    let mut flip_col = 0usize;
    let mut flip_row = 0usize;
    let mut flip_before = 0i8;
    'find_trit: for v in 0..16 {
        let col = (pf.sv as usize) * 16 + v;
        let bo = col * PTQ1_BLOCK_BYTES;
        for row in 0..TILE {
            let tr = ptq1_0_trit(&opening.blocks[bo..bo + PTQ1_BLOCK_BYTES], row);
            if tr != 0 {
                flip_col = col;
                flip_row = row;
                flip_before = tr;
                break 'find_trit;
            }
        }
    }
    assert_ne!(flip_before, 0);
    let mut open_t4 = opening.clone();
    let bo = flip_col * PTQ1_BLOCK_BYTES;
    let mut trits = [0i8; TILE];
    for row in 0..TILE {
        trits[row] = ptq1_0_trit(&open_t4.blocks[bo..bo + PTQ1_BLOCK_BYTES], row);
    }
    trits[flip_row] = -flip_before;
    let d_f16 = u16::from_le_bytes([open_t4.blocks[bo + 26], open_t4.blocks[bo + 27]]);
    open_t4.blocks[bo..bo + PTQ1_BLOCK_BYTES].copy_from_slice(&ptq1_0_encode(&trits, d_f16));
    let t4_ptq1_tile = verify_winning_tile_ptq1(&hdr, &d, &primes, &pf, DigestMode::TurboShake256, target, &ptree.record, &open_t4);
    let mut w_slice_t4 = w_slice.clone();
    let gk = (pf.l as usize) * TILE + flip_row;
    let gn = flip_col - (pf.sv as usize) * 16;
    w_slice_t4.w[gk * N_SETTLE + gn] = -w_slice_t4.w[gk * N_SETTLE + gn];
    let t4_settle = settle_q5_lift(&b_c, &w_slice_t4, &y5_slice, &z_slice, T_TOK, &hdr.root).is_some();
    assert!(!t4_ptq1_tile && !t4_settle);

    // Tamper 5: Forge settlement output Y5[0, 0] + 1.
    let mut y5_t5 = y5_slice.clone();
    y5_t5[0] += 1;
    let t5_settle = settle_q5_lift(&b_c, &w_slice, &y5_t5, &z_slice, T_TOK, &hdr.root).is_some();
    assert!(!t5_settle);

    // 7. Known answers for the browser self-test (TurboSHAKE256, FieldStream, PTQ1_0 codec).
    let kat_msgs: Vec<(u8, Vec<u8>)> = vec![
        (0x1F, vec![]),
        (0x1F, vec![0x00]),
        (0x13, (0..=250u8).collect()),
        (0x11, (0..136u8).collect()),
        (0x10, (0..137u8).map(|i| i.wrapping_mul(7)).collect()),
        (0x14, (0..600u32).map(|i| (i * 31 % 251) as u8).collect()),
    ];
    let mut kats = String::from("[");
    for (i, (dom, m)) in kat_msgs.iter().enumerate() {
        if i > 0 {
            kats.push(',');
        }
        let _ = write!(kats, "{{\"domain\":{dom},\"msg\":\"{}\",\"digest\":\"{}\"}}", hex(m), hex(&ts_digest(*dom, m)));
    }
    kats.push(']');
    let mut rd = {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"web-kat");
        h.reader()
    };
    let kat_mod: Vec<u32> = (0..64).map(|_| rd.next_mod(251)).collect();
    let kat_below: Vec<String> = (0..16).map(|_| rd.next_below(P61).to_string()).collect();
    let kat_trits: [i8; 128] = std::array::from_fn(|i| (((i * 7 + 3) % 3) as i8) - 1);
    let kat_ptq1_blk = ptq1_0_encode(&kat_trits, 0x3c00);

    // 8. Serialize compact JSON vector.
    let mut j = String::new();
    let _ = writeln!(j, "{{");
    let _ = writeln!(j, "  \"schema\": \"dark-pouw/web-proof-vector/v2-ptq1\",");
    let _ = writeln!(j, "  \"model\": \"prism-ml/Ternary-Bonsai-2.5-27B (PTQ1_0)\",");
    let _ = writeln!(j, "  \"tensor\": \"{LAYER}mlp.[gate_proj|up_proj]\",");
    let _ = writeln!(j, "  \"shape\": {{\"k\": {D}, \"n\": {N_FULL}, \"ptq1_blocks\": {}, \"settle_cols\": [{col0}, {}]}},", (D / TILE) * (N_FULL / TILE), col0 + N_SETTLE);
    let _ = writeln!(j, "  \"lq\": {LQ}, \"trits\": {trits_total}, \"trits_nonzero\": {trits_nonzero}, \"wmax\": {}, \"col_l1_max\": {},", w.wmax, w.col_l1_max);
    let _ = writeln!(j, "  \"prompt\": {}, \"token_ids\": {},", json_str(PROMPT), json_nums(ids));
    let _ = writeln!(j, "  \"tokens\": [{}],", ids.iter().map(|&i| json_str(&tok.token_text(i))).collect::<Vec<_>>().join(","));
    let _ = writeln!(j, "  \"t_tok\": {T_TOK}, \"tm_pad\": {M_PAD}, \"x_l2_max\": {:.3}, \"x_l2\": {x_l2:.3},", plan.x_l2_max);
    let _ = writeln!(j, "  \"primes\": {}, \"q5\": {Q5}, \"d_lwe\": {D_LWE_DEPLOYED}, \"core_svp\": {{\"classical\": 187.6, \"quantum\": 168.6}}, \"delta_log2\": {},", json_nums(&PRIMES5), plan.jr.delta().trailing_zeros());
    let _ = writeln!(j, "  \"key_and_seeds\": \"OS entropy (d=2560); key discarded after verifying 0/{active_full} decryption mismatches\",");
    let _ = writeln!(j, "  \"dims\": {{\"m\": {}, \"k\": {}, \"n\": {}, \"r\": {}}},", d.m, d.k, d.n, d.r);
    let _ = writeln!(j, "  \"header\": {{\"sigma\": \"{}\", \"eta\": {}, \"root\": \"{}\"}},", hex(&hdr.sigma), hdr.eta, hex(&hdr.root));
    let _ = writeln!(j, "  \"target\": \"{target}\",");
    let _ = writeln!(j, "  \"proof_cbor_hex\": \"{}\",", hex(&cbor));
    let _ = writeln!(j, "  \"registered_ptq1\": {{\"k\": {}, \"n\": {}, \"root\": \"{}\"}},", ptree.record.k, ptree.record.n, hex(&ptree.record.root));
    let _ = writeln!(j, "  \"ptq1_opening\": {},", opening_json(&opening));
    let _ = writeln!(j, "  \"settlement\": {{");
    let _ = writeln!(j, "    \"col_offset\": {col0}, \"n_cols\": {N_SETTLE},");
    let _ = writeln!(j, "    \"b_c_i40_b64\": \"{}\",", b64(&pack_i40_le(&b_c)));
    let _ = writeln!(j, "    \"w_ptq1_blocks_b64\": \"{}\",", b64(&ptq_slice.blocks));
    let _ = writeln!(j, "    \"w_ptq1_q_b64\": \"{}\",", b64(&ptq_slice.q.iter().map(|&v| v as u8).collect::<Vec<u8>>()));
    let _ = writeln!(j, "    \"y5\": {},", json_nums(&y5_slice));
    let _ = writeln!(j, "    \"z\": {}", json_nums(&z_slice));
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"tamper_vectors\": {{");
    let _ = writeln!(j, "    \"stacked_h\": {{\"header\": {{\"sigma\": \"{}\", \"eta\": {}, \"root\": \"{}\"}}, \"proof_cbor_hex\": \"{}\", \"ptq1_opening\": {}}},", hex(&hdr_z.sigma), hdr_z.eta, hex(&hdr_z.root), hex(&cbor_z), opening_json(&open_z_honest));
    let _ = writeln!(j, "    \"lowrank_shift\": {{\"dims\": {{\"m\": {}, \"k\": {}, \"n\": {}, \"r\": {}}}, \"header\": {{\"sigma\": \"{}\", \"eta\": {}, \"root\": \"{}\"}}, \"target\": \"{tgt_t2}\", \"proof_cbor_hex\": \"{}\", \"registered_ptq1\": {{\"k\": {}, \"n\": {}, \"root\": \"{}\"}}, \"ptq1_opening\": {}}},", d_t2.m, d_t2.k, d_t2.n, d_t2.r, hex(&hdr_t2.sigma), hdr_t2.eta, hex(&hdr_t2.root), hex(&pf_t2.to_deterministic_cbor()), reg_t2.k, reg_t2.n, hex(&reg_t2.root), opening_json(&open_t2));
    let _ = writeln!(j, "    \"kronecker_h128\": {{\"dims\": {{\"m\": {}, \"k\": {}, \"n\": {}, \"r\": {}}}, \"header\": {{\"sigma\": \"{}\", \"eta\": {}, \"root\": \"{}\"}}, \"target\": \"{tgt_t3}\", \"proof_cbor_hex\": \"{}\", \"registered_ptq1\": {{\"k\": {}, \"n\": {}, \"root\": \"{}\"}}, \"ptq1_opening\": {}}}", d_t3.m, d_t3.k, d_t3.n, d_t3.r, hex(&hdr_t3.sigma), hdr_t3.eta, hex(&hdr_t3.root), hex(&pf_t3.to_deterministic_cbor()), reg_t3.k, reg_t3.n, hex(&reg_t3.root), opening_json(&open_t3));
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"kats\": {{\"turboshake256\": {kats}, \"next_mod_251\": {}, \"next_below_p61\": [{}], \"ptq1_trits\": {}, \"ptq1_block_hex\": \"{}\"}},", json_nums(&kat_mod), kat_below.iter().map(|v| format!("\"{v}\"")).collect::<Vec<_>>().join(","), json_nums(&kat_trits), hex(&kat_ptq1_blk));
    let _ = writeln!(
        j,
        "  \"rust\": {{\"honest_tile\": {honest_tile}, \"honest_ptq1\": {honest_ptq1}, \"honest_settle_full\": {full_settle_ok}, \"honest_settle_slice\": {honest_settle_slice}, \"win_ranks\": {{\"full\": {win_full_rk}, \"min_off32\": {win_min_off}, \"kron16\": {win_kron_rk}}}, \"t1_unbound\": {t1_unbound}, \"t1_registered\": {t1_registered}, \"t2_ranks\": {{\"full\": {rk_t2}, \"min_off32\": {off_t2}, \"kron16\": {kron_t2}}}, \"t2_registered\": false, \"t3_ranks\": {{\"full\": {rk_t3}, \"min_off32\": {off_t3}, \"kron16\": {kron_t3}}}, \"t3_registered\": false, \"t4_flip\": [{flip_row}, {flip_col}, {flip_before}], \"t4_ptq1\": {t4_ptq1_tile}, \"t4_settle\": {t4_settle}, \"t5_settle\": {t5_settle}, \"decrypt_mismatches\": {dec_mismatches}, \"decrypt_entries\": {active_full}}},",
    );
    let _ = writeln!(
        j,
        "  \"rust_ms\": {{\"register_ptq1\": {reg_ms:.1}, \"commit\": {commit_ms:.1}, \"mine\": {mine_ms:.1}, \"nonces_tried\": {nonces_tried}, \"winners\": {winners}, \"prove_tile\": {prove_ms:.3}, \"verify_tile_ptq1\": {verify_ms:.3}, \"settle_full\": {settle_full_ms:.1}, \"settle_slice\": {settle_slice_ms:.3}, \"total_export_s\": {:.1}, \"proof_cbor_bytes\": {}, \"ptq1_opening_bytes\": {}}}",
        t_start.elapsed().as_secs_f64(), cbor.len(), opening.blocks.len() + opening.q.len() + 32 * opening.path.len()
    );
    let _ = writeln!(j, "}}");

    if let Some(parent) = out_path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    std::fs::write(&out_path, &j).map_err(|e| e.to_string())?;
    println!(
        "wrote {} ({} B JSON; full 5120x34816 TM=16 proof {} B CBOR + {} B PTQ1_0 opening; decrypt 0/{active_full} mismatches; all 5 tampers verified)",
        out_path.display(), j.len(), cbor.len(), opening.blocks.len() + opening.q.len() + 32 * opening.path.len()
    );
    Ok(())
}
