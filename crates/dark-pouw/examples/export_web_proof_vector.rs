// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Export one real `Dark-PoUW` job on `Ternary Bonsai 2.5 27B` layer-0 weights as a JSON vector for the
//! in-browser verifier (`docs/verifier.js`).
//!
//! The job is the `gate_proj` slice `W[0..1024, 0..256]` (input dims = the first `H_1024` rotation block,
//! output channels 0..255) with integer group scales (`lq = 12`), applied to the real embedding rows of the
//! first `T = 8` tokens of a chat-templated prompt, rotated by the layer's own `H_1024` signs. The activations
//! are additively shared three ways, encrypted under a fresh 3-custodian `Q5` Matrix-LWE key drawn from OS
//! entropy (the key is discarded: the exported ciphertext is a real encryption nobody can open), mined with
//! `mine_and_settle5`, decrypted by the custodians and compared against the plaintext product.
//!
//! The vector carries the deterministic-CBOR `WinningTileProof`, the header, the ticket target, the public
//! settlement claim `(B_c, W, Y5, Z)`, TurboSHAKE256 / XOF known answers, and the crate's own verdicts on the
//! honest claim and on four tampered claims, so the browser can be checked against the crate bit for bit.
//!
//! Usage: `cargo run --release --example export_web_proof_vector [-- OUT.json]`
//! Model directory: `$BONSAI27B_DIR`, else `$HOME/hfhss/models/Ternary-Bonsai-2.5-27B`.

use dark_pouw::bonsai_ternary_pouw::*;
use dark_pouw::pouw::{single_ticket, DigestMode, Dims};
use dark_pouw::proof_freivalds::{verify_winning_tile, WinningTileProof};
use dark_pouw::xof::{ds, from_os_rng, SeedSource, Ts};
use hfhss_benches::qwen35_bridge::{QwenBpeTokenizer, SafetensorsShard};
use hfhss_benches::P61;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

const D: usize = 5120;
const I: usize = 17408;
const K_SLICE: usize = 1024;
const N_SLICE: usize = 256;
const T_TOK: usize = 8;
const LQ: u32 = 12;
const LAYER: &str = "language_model.model.layers.0.";
const EMBED: &str = "language_model.model.embed_tokens.";
const PROMPT: &str = "Summarize this patient intake note without letting the model provider see it.";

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

/// Rows `0..rows` and columns `0..cols` of one Bonsai MLX 2-bit projection stored as `full_rows x full_cols`.
fn load_proj_slice(sh: &SafetensorsShard, name: &str, full_cols: usize, rows: usize, cols: usize) -> Result<(Vec<i8>, Vec<f32>, Vec<i8>), String> {
    let row_ids: Vec<usize> = (0..rows).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{LAYER}{name}.weight"), &row_ids)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{LAYER}{name}.scales"), &row_ids)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{LAYER}{name}.biases"), &row_ids)?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{LAYER}{name}.signs"))?));
    let (wpr, gpr) = (full_cols / 16, full_cols / GROUP);
    let (wc, gc) = (cols / 16, cols / GROUP);
    assert_eq!(words.len(), rows * wpr);
    let sw: Vec<u32> = (0..rows).flat_map(|r| words[r * wpr..r * wpr + wc].to_vec()).collect();
    let ss: Vec<u16> = (0..rows).flat_map(|r| scales[r * gpr..r * gpr + gc].to_vec()).collect();
    let sb: Vec<u16> = (0..rows).flat_map(|r| biases[r * gpr..r * gpr + gc].to_vec()).collect();
    let (codes, sc) = BonsaiPacked { rows, cols, words: &sw, scales: &ss, biases: &sb }.ternary()?;
    Ok((codes, sc, signs[..cols].to_vec()))
}

/// Real embedding rows (dequantized, inverse-rotated as the Bonsai runtime stores them), first `cols` dims.
fn embed_rows(sh: &SafetensorsShard, ids: &[u32], cols: usize) -> Result<Vec<f32>, String> {
    let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{EMBED}weight"), &rows)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{EMBED}scales"), &rows)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{EMBED}biases"), &rows)?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{EMBED}signs"))?));
    let g = D / GROUP;
    let mut out = Vec::with_capacity(ids.len() * cols);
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
        out.extend_from_slice(&row[..cols]);
    }
    Ok(out)
}

fn ts_digest(domain: u8, msg: &[u8]) -> [u8; 32] {
    let mut h = Ts::new(domain);
    h.absorb(msg);
    h.digest()
}

fn main() -> Result<(), String> {
    let out_path = std::env::args().nth(1).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("docs/vectors/real_bonsai27b_proof.json"));
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B")
    });
    let layer = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let embed = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
    let tok = QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;

    // Weights: the real gate_proj slice as an integer weight, input-major `K x N`.
    let (codes, scales, signs) = load_proj_slice(&layer, "mlp.gate_proj", D, N_SLICE, K_SLICE)?;
    let _ = I;
    let w = IntWeight::from_ternary("bonsai27b.l0.gate_proj[0:256, 0:1024]", &codes, &scales, N_SLICE, K_SLICE, LQ);
    let trits_nonzero = codes.iter().filter(|&&c| c != 0).count();

    // Activations: real token embeddings, rotated by the layer's H_1024 signs, integerized inside the plan's window.
    let text = format!("<|im_start|>user\n{PROMPT}<|im_end|>\n<|im_start|>assistant\n");
    let ids_all = tok.encode_with_specials(&text)?;
    let ids = &ids_all[..T_TOK];
    let mut xf = embed_rows(&embed, ids, K_SLICE)?;
    for r in 0..T_TOK {
        signed_fwht_f32(&mut xf[r * K_SLICE..(r + 1) * K_SLICE], &signs, HADAMARD_BLOCK);
    }
    let plan = Dec5Plan::for_weight(&w, T_TOK * N_SLICE);
    let max_l2 = (0..T_TOK)
        .map(|t| xf[t * K_SLICE..(t + 1) * K_SLICE].iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt())
        .fold(0.0, f64::max);
    let x_scale = 0.9 * plan.x_l2_max / max_l2;
    let x: Vec<i64> = xf.iter().map(|&v| (v as f64 * x_scale).round() as i64).collect();
    let x_l2 = (0..T_TOK).map(|t| x[t * K_SLICE..(t + 1) * K_SLICE].iter().map(|&v| (v * v) as f64).sum::<f64>().sqrt()).fold(0.0, f64::max);
    assert!(x_l2 <= plan.x_l2_max);

    // Three additive shares from OS entropy, fresh 3-custodian key, real encryption.
    let mut st = {
        let mut h = Ts::new(ds::SEED);
        h.absorb(&from_os_rng()).absorb(b"web-vector/shares");
        h.reader()
    };
    let shares: Vec<[i128; 3]> = x
        .iter()
        .map(|&v| {
            let a = (st.next_below(1 << 50) as i128) - (1i128 << 49);
            let b = (st.next_below(1 << 50) as i128) - (1i128 << 49);
            [a, b, v as i128 - a - b]
        })
        .collect();
    let key = Mlwe5Key::keygen_3custodian(K_SLICE, &SeedSource::OsEntropy);
    let (ct, _) = key.encrypt_3custodian_shares(&shares, T_TOK, &plan.jr, &SeedSource::OsEntropy).map_err(|e| format!("{e:?}"))?;
    let primes = primes5();
    let w_planes = w.residue_planes(&primes);
    let t0 = Instant::now();
    let out = mine_and_settle5(&ct, &w, &w_planes, 1);
    let mine_total_ms = t0.elapsed().as_secs_f64() * 1e3;

    // Custodian decryption against the plaintext product.
    let hints: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key, p, &w));
    let (sh, _, _) = distributed_decrypt5(&ct, &hints, &out.settled, &w, &plan, &SeedSource::OsEntropy)
        .map_err(|e| format!("settlement token refused: {e:?}"))?;
    let y5 = out.settled.value();
    let mut dec_mismatch = 0usize;
    for t in 0..T_TOK {
        for j in 0..N_SLICE {
            let want: i64 = (0..K_SLICE).map(|kk| x[t * K_SLICE + kk] * w.w[kk * N_SLICE + j] as i64).sum();
            let s = sh[t * N_SLICE + j].iter().fold(0u64, |a, &v| hfhss_benches::add_p61(a, v));
            let got = if s > P61 / 2 { -((P61 - s) as i64) } else { s as i64 };
            dec_mismatch += (got != want) as usize;
        }
    }
    assert_eq!(dec_mismatch, 0, "custodian decryption mismatch");

    let b_c = ct.centered();
    let hdr = out.header;
    let target = out.target;
    let d = Dims { m: out.stats.dims.0, k: K_SLICE, n: N_SLICE, r: TILE_R5 };
    let pf = &out.proof;
    let cbor = pf.to_deterministic_cbor();
    assert_eq!(&WinningTileProof::from_deterministic_cbor(&cbor).map_err(|e| format!("{e:?}"))?, pf);

    // Crate verdicts on the honest claim and on the four tampers the page reproduces.
    let honest_tile = verify_winning_tile(&hdr, &d, &primes, pf, DigestMode::TurboShake256, target);
    let honest_settle = settle_q5_lift(&b_c, &w, y5, &out.z, T_TOK, &hdr.root).is_some();

    // Tamper 1: shortcut sub-tile (bare strips, no GL_r noise) ground over two bytes until its ticket wins.
    let p = primes[pf.t as usize].p;
    let mut forged = [0u8; 256];
    for u in 0..16 {
        for v in 0..16 {
            let s: u64 = (0..TILE_R5).map(|k| pf.a_strip[u * TILE_R5 + k] as u64 * pf.b_strip[k * 16 + v] as u64).sum();
            forged[u * 16 + v] = (s % p as u64) as u8;
        }
    }
    let (ti, li, ji, su, sv) = (pf.i as usize, pf.l as usize, pf.j as usize, pf.su as usize, pf.sv as usize);
    let mut grind_tries = 0u64;
    'grind: for a in 0..p {
        for b in 0..p {
            forged[254] = a as u8;
            forged[255] = b as u8;
            grind_tries += 1;
            if single_ticket(&hdr, pf.t as usize, ti, li, ji, su, sv, &forged, DigestMode::TurboShake256) < target {
                break 'grind;
            }
        }
    }
    let ground_ticket_ok = single_ticket(&hdr, pf.t as usize, ti, li, ji, su, sv, &forged, DigestMode::TurboShake256) < target;
    let mut pf1 = pf.clone();
    pf1.m_sub = forged;
    let t1_tile = verify_winning_tile(&hdr, &d, &primes, &pf1, DigestMode::TurboShake256, target);

    // Tamper 2: negate the first nonzero trit inside the opened W strip (public W and its plane residue).
    let c0 = (pf.j as usize) * TILE_R5 + (pf.sv as usize) * 16;
    let (mut fk, mut fn_) = (usize::MAX, usize::MAX);
    'find: for row in 0..TILE_R5 {
        for v in 0..16 {
            let (kk, nn) = ((pf.l as usize) * TILE_R5 + row, c0 + v);
            if w.w[kk * N_SLICE + nn] != 0 {
                (fk, fn_) = (kk, nn);
                break 'find;
            }
        }
    }
    let mut w2 = w.clone();
    w2.w[fk * N_SLICE + fn_] = -w2.w[fk * N_SLICE + fn_];
    let mut pf2 = pf.clone();
    let (row, v) = (fk - (pf.l as usize) * TILE_R5, fn_ - c0);
    pf2.b_strip[row * 16 + v] = primes[pf.t as usize].from_i64(w2.w[fk * N_SLICE + fn_] as i64) as u8;
    let t2_tile = verify_winning_tile(&hdr, &d, &primes, &pf2, DigestMode::TurboShake256, target);
    let t2_settle = settle_q5_lift(&b_c, &w2, y5, &out.z, T_TOK, &hdr.root).is_some();

    // Tamper 3: replay the proof under the next nonce.
    let mut hdr3 = hdr;
    hdr3.eta += 1;
    let t3_tile = verify_winning_tile(&hdr3, &d, &primes, pf, DigestMode::TurboShake256, target);
    let t3_ticket = single_ticket(&hdr3, pf.t as usize, ti, li, ji, su, sv, &pf.m_sub, DigestMode::TurboShake256);

    // Tamper 4: Y[0, 0] + 1.
    let mut y4 = y5.clone();
    y4[0] += 1;
    let t4_settle = settle_q5_lift(&b_c, &w, &y4, &out.z, T_TOK, &hdr.root).is_some();

    assert!(honest_tile && honest_settle && ground_ticket_ok);
    assert!(!t1_tile && !t2_tile && !t2_settle && !t3_tile && !t4_settle);

    // Known answers for the browser self-test.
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

    let s = &out.stats;
    let mut j = String::new();
    let _ = writeln!(j, "{{");
    let _ = writeln!(j, "  \"schema\": \"dark-pouw/web-proof-vector/v1\",");
    let _ = writeln!(j, "  \"model\": \"prism-ml/Ternary-Bonsai-2.5-27B-mlx-2bit\",");
    let _ = writeln!(j, "  \"tensor\": \"{LAYER}mlp.gate_proj\",");
    let _ = writeln!(j, "  \"slice\": {{\"out_channels\": [0, {N_SLICE}], \"in_dims\": [0, {K_SLICE}], \"full_shape\": [{I}, {D}]}},");
    let _ = writeln!(j, "  \"lq\": {LQ}, \"trits\": {}, \"trits_nonzero\": {trits_nonzero}, \"wmax\": {}, \"col_l1_max\": {},", codes.len(), w.wmax, w.col_l1_max);
    let _ = writeln!(j, "  \"prompt\": {}, \"token_ids\": {},", json_str(&text), json_nums(ids));
    let _ = writeln!(j, "  \"tokens\": [{}],", ids.iter().map(|&i| json_str(&tok.token_text(i))).collect::<Vec<_>>().join(","));
    let _ = writeln!(j, "  \"t_tok\": {T_TOK}, \"x_l2_max\": {:.3}, \"x_l2\": {x_l2:.3},", plan.x_l2_max);
    let _ = writeln!(j, "  \"primes\": {}, \"q5\": {Q5}, \"d_lwe\": {D_LWE5}, \"delta_log2\": {},", json_nums(&PRIMES5), plan.jr.delta().trailing_zeros());
    let _ = writeln!(j, "  \"key_and_seeds\": \"OS entropy; key discarded after the decryption check\",");
    let _ = writeln!(j, "  \"dims\": {{\"m\": {}, \"k\": {}, \"n\": {}, \"r\": {}}},", d.m, d.k, d.n, d.r);
    let _ = writeln!(j, "  \"header\": {{\"sigma\": \"{}\", \"eta\": {}, \"root\": \"{}\"}},", hex(&hdr.sigma), hdr.eta, hex(&hdr.root));
    let _ = writeln!(j, "  \"target\": \"{target}\",");
    let _ = writeln!(j, "  \"proof_cbor_hex\": \"{}\",", hex(&cbor));
    let _ = writeln!(j, "  \"settlement\": {{");
    let _ = writeln!(j, "    \"b_c\": {},", json_nums(&b_c));
    let _ = writeln!(j, "    \"w_int8_b64\": \"{}\",", b64(&w.w.iter().map(|&v| v as u8).collect::<Vec<u8>>()));
    let _ = writeln!(j, "    \"y5\": {},", json_nums(y5));
    let _ = writeln!(j, "    \"z\": {}", json_nums(&out.z));
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"kats\": {{\"turboshake256\": {kats}, \"next_mod_251\": {}, \"next_below_p61\": [{}]}},", json_nums(&kat_mod), kat_below.iter().map(|v| format!("\"{v}\"")).collect::<Vec<_>>().join(","));
    let _ = writeln!(
        j,
        "  \"rust\": {{\"honest_tile\": {honest_tile}, \"honest_settle\": {honest_settle}, \"t1_forged_tile_ticket_wins\": {ground_ticket_ok}, \"t1_grind_tries\": {grind_tries}, \"t1_tile\": {t1_tile}, \"t2_flip\": [{fk}, {fn_}], \"t2_tile\": {t2_tile}, \"t2_settle\": {t2_settle}, \"t3_ticket\": \"{t3_ticket}\", \"t3_tile\": {t3_tile}, \"t4_settle\": {t4_settle}, \"decrypt_mismatches\": {dec_mismatch}, \"decrypt_entries\": {}}},",
        T_TOK * N_SLICE
    );
    let _ = writeln!(
        j,
        "  \"rust_ms\": {{\"commit\": {:.3}, \"mine\": {:.3}, \"nonces_tried\": {}, \"winners\": {}, \"prove_tile\": {:.3}, \"verify_tile\": {:.3}, \"lift\": {:.3}, \"settle\": {:.3}, \"mine_and_settle_total\": {mine_total_ms:.1}, \"proof_cbor_bytes\": {}}}",
        s.commit_ms, s.mine_ms, s.nonces_tried, s.winners, s.prove_tile_ms, s.verify_tile_ms, s.lift_ms, s.settle_ms, cbor.len()
    );
    let _ = writeln!(j, "}}");
    if let Some(parent) = out_path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    std::fs::write(&out_path, j).map_err(|e| e.to_string())?;
    println!(
        "wrote {} ({} B proof, eta {}, winners {}, honest tile/settle {honest_tile}/{honest_settle}, tampers rejected, decrypt 0/{} mismatches)",
        out_path.display(), cbor.len(), hdr.eta, s.winners, T_TOK * N_SLICE
    );
    Ok(())
}
