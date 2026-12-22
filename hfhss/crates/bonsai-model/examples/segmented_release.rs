// SPDX-License-Identifier: AGPL-3.0-or-later
//! Measures projection proofs over a release read one tile at a time.
//!
//!   segmented_release gguf <file> [tokens] [layers: all | n,n,..]   every PTQ1_0 projection, tile bytes checked
//!   segmented_release whir <file> <tensor> [tokens]                 one matrix, one WHIR opening per tile
//!   segmented_release zoda <file> <tensor>                          ZODA commitment of one tile's bytes
//!   segmented_release moe <qwen|maverick> [tokens]                  one routed layer at that model's shape
//!
//! Weights come from the file (`gguf`, `whir`, `zoda`) or a generator (`moe`). Activations are
//! generated 8-bit integers and outputs are the exact integer products; the nonlinear steps between
//! projections are not part of these proofs.
use std::borrow::Cow;
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, Read, Seek};
use std::os::unix::fs::FileExt;
use std::time::Instant;

use bonsai_model::four_russians_sumcheck::segmented::*;
use bonsai_model::four_russians_sumcheck::{fp_from_i64, fp_to_centered_i64, Fp, FourRussiansTranscript, PackedFourRussiansTernary, SumcheckVerifyError};
use dsig_binfield::zoda::{sample_zoda_das, verify_zoda_sample, ZodaSecurityTarget};
use dsig_binfield::BinTranscript;

const LOG_CELLS: usize = 22;

fn status_kb(key: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status").ok()
        .and_then(|s| s.lines().find(|l| l.starts_with(key))?.split_whitespace().nth(1)?.parse().ok())
        .unwrap_or(0)
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

fn acts(t: usize, d: usize, seed: u64) -> Vec<Fp> {
    let mut s = seed;
    (0..t * d).map(|_| fp_from_i64((lcg(&mut s) % 255) as i64 - 127)).collect()
}

/// `PTQ1_0` tensors of a GGUF file, read by offset.
struct Gguf {
    file: File,
    at: HashMap<MatrixId, u64>,
    shapes: Vec<(String, MatrixShape)>,
}

const SLOTS: [&str; 11] = ["attn_qkv", "attn_gate", "ssm_out", "attn_q", "attn_k", "attn_v", "attn_output", "ffn_gate", "ffn_up", "ffn_down", "output"];

impl Gguf {
    fn open(path: &str) -> std::io::Result<Self> {
        let mut r = BufReader::new(File::open(path)?);
        fn u32_(r: &mut impl Read) -> std::io::Result<u32> { let mut b = [0; 4]; r.read_exact(&mut b)?; Ok(u32::from_le_bytes(b)) }
        fn u64_(r: &mut impl Read) -> std::io::Result<u64> { let mut b = [0; 8]; r.read_exact(&mut b)?; Ok(u64::from_le_bytes(b)) }
        fn str_(r: &mut impl Read) -> std::io::Result<String> {
            let n = u64_(r)?;
            let mut b = Vec::new();
            r.take(n).read_to_end(&mut b)?;
            Ok(String::from_utf8_lossy(&b).into_owned())
        }
        fn skip(r: &mut impl Read, ty: u32) -> std::io::Result<()> {
            let n = match ty { 0 | 1 | 7 => 1, 2 | 3 => 2, 4..=6 => 4, 10..=12 => 8, 8 => { str_(r)?; return Ok(()) }
                9 => { let t = u32_(r)?; for _ in 0..u64_(r)? { skip(r, t)? } return Ok(()) }
                _ => return Err(std::io::Error::other("GGUF value type")) };
            std::io::copy(&mut r.take(n), &mut std::io::sink()).map(|_| ())
        }
        assert_eq!(u32_(&mut r)?, 0x4655_4747, "GGUF magic");
        u32_(&mut r)?;
        let (tensors, keys) = (u64_(&mut r)?, u64_(&mut r)?);
        let mut align = 32u64;
        for _ in 0..keys {
            let k = str_(&mut r)?;
            let ty = u32_(&mut r)?;
            if k == "general.alignment" { align = u32_(&mut r)?.into() } else { skip(&mut r, ty)? }
        }
        let (mut at, mut shapes) = (HashMap::new(), Vec::new());
        for _ in 0..tensors {
            let name = str_(&mut r)?;
            let n = u32_(&mut r)?;
            let dims = (0..n).map(|_| u64_(&mut r)).collect::<Result<Vec<_>, _>>()?;
            let (ty, off) = (u32_(&mut r)?, u64_(&mut r)?);
            let stem = name.trim_end_matches(".weight");
            let (layer, slot) = match stem.strip_prefix("blk.").and_then(|s| s.split_once('.')) {
                Some((l, s)) => (l.parse().unwrap(), s),
                None => (u32::MAX, stem),
            };
            if let (143, Some(s)) = (ty, SLOTS.iter().position(|&s| s == slot)) {
                let id = MatrixId { layer, slot: s as u32, expert: DENSE };
                at.insert(id, off);
                shapes.push((name, MatrixShape::tiled(id, dims[1] as usize, dims[0] as usize, LOG_CELLS)));
            }
        }
        let data = r.stream_position()?.next_multiple_of(align);
        at.values_mut().for_each(|o| *o += data);
        Ok(Self { file: File::open(path)?, at, shapes })
    }
}

impl BlockSource for Gguf {
    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        let mut b = vec![0; block_bytes(rows, m.cols)];
        self.file.read_exact_at(&mut b, self.at[&m.id] + block_bytes(start, m.cols) as u64)
            .map_err(|e| SumcheckVerifyError::InvalidShape(e.to_string()))?;
        Ok(Cow::Owned(b))
    }
}

/// Generated weights: each tile is a function of its name and rows.
struct Generated;

impl BlockSource for Generated {
    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        let mut b = vec![0; block_bytes(rows, m.cols)];
        for (r, row) in b.chunks_exact_mut(block_bytes(1, m.cols)).enumerate() {
            let mut s = (u64::from(m.id.expert) << 40) ^ (u64::from(m.id.slot) << 32) ^ (start + r) as u64;
            for blk in row.chunks_exact_mut(28) {
                blk[..26].iter_mut().for_each(|x| *x = (lcg(&mut s) % 243) as u8);
                blk[26..].copy_from_slice(&(0x2c00 + (lcg(&mut s) % 0x400) as u16).to_le_bytes());
            }
        }
        Ok(Cow::Owned(b))
    }
}

fn product(src: &impl BlockSource, m: &MatrixShape, x: &[Fp]) -> Vec<Fp> {
    let t = x.len() / m.cols;
    let xi: Vec<i64> = x.iter().map(|&v| fp_to_centered_i64(v)).collect();
    let mut y = vec![Fp::ZERO; t * m.rows];
    for i in 0..m.tiles() {
        let (start, rows) = m.tile(i);
        let w = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, m.cols, &src.read_rows(m, start, rows).unwrap()).unwrap();
        for (j, row) in w.cleartext_gemm_i64(&xi, t).chunks_exact(rows).enumerate() {
            for (d, &v) in y[j * m.rows + start..].iter_mut().zip(row) { *d = fp_from_i64(v) }
        }
    }
    y
}

fn run_segments(src: &impl BlockSource, shapes: &[(String, MatrixShape)], t_tok: usize, auth: TileAuth) {
    let mats: Vec<MatrixShape> = shapes.iter().map(|s| s.1).collect();
    let raw: usize = mats.iter().map(|m| block_bytes(m.rows, m.cols)).sum();
    let t = Instant::now();
    let man = Manifest::build(src, &mats, TileCommitments { whir: auth == TileAuth::Whir, zoda: None }).unwrap();
    let build = ms(t);
    println!("manifest: {} matrices, {} weights, {} block bytes, {} tiles, {build:.0} ms ({:.0} MB/s), VmHWM {} KiB",
        mats.len(), mats.iter().map(|m| m.rows * m.cols).sum::<usize>(), raw, man.entries().len(), raw as f64 / build / 1e3, status_kb("VmHWM"));
    let root = man.root();
    let (mut tp, mut tv) = (FourRussiansTranscript::new(b"release"), FourRussiansTranscript::new(b"release"));
    let (mut prove, mut verify, mut bytes, mut act) = (0.0, 0.0, 0, 0);
    let mut layer: std::collections::BTreeMap<u32, [f64; 3]> = Default::default();
    for (i, (_, m)) in shapes.iter().enumerate() {
        let x = acts(t_tok, m.cols, i as u64 + 1);
        let y = product(src, m, &x);
        let p = Projection { id: m.id, t_tok, x: &x, y: &y };
        let t = Instant::now();
        let pf = prove_segment(&mut tp, &man, src, &p, auth).unwrap();
        let a = ms(t);
        let t = Instant::now();
        verify_segment(&mut tv, &root, (auth == TileAuth::Bytes).then_some(src), &p, auth, &pf).unwrap();
        let b = ms(t);
        let l = layer.entry(m.id.layer).or_default();
        l[0] += a; l[1] += b; l[2] += pf.proof_bytes() as f64;
        prove += a; verify += b; bytes += pf.proof_bytes(); act += 8 * (x.len() + y.len());
    }
    assert_eq!(tp.digest(), tv.digest());
    for (l, v) in layer.iter().filter(|(l, _)| **l < 4 || **l == u32::MAX) {
        println!("layer {}: prove {:.1} ms, verify {:.1} ms, proof {} B", if *l == u32::MAX { "head".into() } else { l.to_string() }, v[0], v[1], v[2]);
    }
    println!("total T={t_tok}: prove {prove:.0} ms, verify {verify:.0} ms, proof {bytes} B, activations {act} B, VmHWM {} KiB, RssAnon {} KiB", status_kb("VmHWM"), status_kb("RssAnon"));
}

fn moe(kind: &str, t_tok: usize) {
    // (hidden, expert width, experts, k, dense shared expert)
    let (d, i, e, k, shared) = match kind { "qwen" => (2048, 768, 128, 8, false), "maverick" => (5120, 8192, 128, 1, true), _ => panic!("qwen or maverick") };
    let mk = |slot, expert, rows| MatrixShape::tiled(MatrixId { layer: 0, slot, expert }, rows, d, LOG_CELLS);
    let router = mk(9, DENSE, e);
    let mut all = vec![router];
    if shared { all.extend([mk(0, DENSE, i), mk(1, DENSE, i)]) }
    for x in 0..e as u32 { all.extend([mk(0, x, i), mk(1, x, i)]) }
    let t = Instant::now();
    let man = Manifest::build(&Generated, &all, TileCommitments::default()).unwrap();
    println!("{kind}: E={e} k={k} d={d} width={i}, {} tiles, manifest {:.0} ms", man.entries().len(), ms(t));
    let root = man.root();
    let x = acts(t_tok, d, 7);
    let logits = product(&Generated, &router, &x);
    let block = MoeBlock { router: router.id, slots: &[0, 1], experts: e, k, t_tok, x: &x, logits: &logits };
    let tr = || FourRussiansTranscript::new(b"moe");
    let outs = |r: &[Route]| -> Vec<ExpertOutput> {
        block.expert_inputs(r).into_iter().map(|(id, _, x)| ExpertOutput { id, y: product(&Generated, &man.find(id).unwrap().1, &x) }).collect()
    };
    let dense: Vec<_> = all.iter().filter(|m| m.id.expert == DENSE && m.id.slot != 9).map(|m| (m.id, product(&Generated, m, &x))).collect();
    let routes = block.routes().unwrap();
    let ys = outs(&routes);
    let (mut tp, mut tv) = (tr(), tr());
    let t = Instant::now();
    let pf = prove_moe(&mut tp, &man, &Generated, &block, routes.clone(), &ys, TileAuth::Bytes).unwrap();
    let ds: Vec<_> = dense.iter().map(|(id, y)| prove_segment(&mut tp, &man, &Generated, &Projection { id: *id, t_tok, x: &x, y }, TileAuth::Bytes).unwrap()).collect();
    let prove = ms(t);
    let t = Instant::now();
    verify_moe(&mut tv, &root, Some(&Generated), &block, &ys, TileAuth::Bytes, &pf).unwrap();
    for ((id, y), p) in dense.iter().zip(&ds) {
        verify_segment(&mut tv, &root, Some(&Generated), &Projection { id: *id, t_tok, x: &x, y }, TileAuth::Bytes, p).unwrap();
    }
    let verify = ms(t);
    println!("routed: {} of {e} experts used by {t_tok} tokens, prove {prove:.1} ms, verify {verify:.1} ms, proof {} B", ys.len() / 2,
        pf.proof_bytes() + ds.iter().map(SegmentProof::proof_bytes).sum::<usize>());
    // The same block with every expert applied to every token.
    let every: Vec<_> = all.iter().map(|m| (m.id, product(&Generated, m, &x))).collect();
    let (mut tp, mut tv) = (tr(), tr());
    let t = Instant::now();
    let pfs: Vec<_> = every.iter().map(|(id, y)| prove_segment(&mut tp, &man, &Generated, &Projection { id: *id, t_tok, x: &x, y }, TileAuth::Bytes).unwrap()).collect();
    let p2 = ms(t);
    let t = Instant::now();
    for ((id, y), p) in every.iter().zip(&pfs) { verify_segment(&mut tv, &root, Some(&Generated), &Projection { id: *id, t_tok, x: &x, y }, TileAuth::Bytes, p).unwrap() }
    let v2 = ms(t);
    println!("all experts: prove {p2:.1} ms, verify {v2:.1} ms, proof {} B; ratio prove {:.1}x verify {:.1}x", pfs.iter().map(SegmentProof::proof_bytes).sum::<usize>(), p2 / prove, v2 / verify);
    // The k-th expert of token 0 exchanged for the next one.
    let row: Vec<i64> = logits[..e].iter().map(|&v| fp_to_centered_i64(v)).collect();
    let next = select_top_k(&row, k + 1).unwrap().threshold;
    let mut bad = routes;
    let kth = bad[0].threshold;
    bad[0].experts.retain(|&x| x != kth);
    bad[0].experts.push(next);
    bad[0].experts.sort_unstable();
    bad[0].threshold = next;
    let ys = outs(&bad);
    let pf = prove_moe(&mut tr(), &man, &Generated, &block, bad, &ys, TileAuth::Bytes).unwrap();
    println!("expert {kth} -> {next}: {:?}; VmHWM {} KiB", verify_moe(&mut tr(), &root, Some(&Generated), &block, &ys, TileAuth::Bytes, &pf).unwrap_err(), status_kb("VmHWM"));
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let arg = |i: usize| a.get(i).map(String::as_str);
    let num = |i: usize| arg(i).map_or(1, |s| s.parse().expect("a token count"));
    let one = |g: &Gguf| g.shapes.iter().find(|s| Some(s.0.as_str()) == arg(2)).expect("tensor").clone();
    match arg(0) {
        Some("gguf") => {
            let g = Gguf::open(&a[1]).unwrap();
            let pick: Option<Vec<u32>> = arg(3).filter(|s| *s != "all").map(|s| s.split(',').map(|n| n.parse().unwrap()).collect());
            let shapes: Vec<_> = g.shapes.iter().filter(|s| pick.as_ref().is_none_or(|p| p.contains(&s.1.id.layer))).cloned().collect();
            run_segments(&g, &shapes, num(2), TileAuth::Bytes);
        }
        Some("whir") => { let g = Gguf::open(&a[1]).unwrap(); let s = one(&g); run_segments(&g, &[s], num(3), TileAuth::Whir) }
        Some("zoda") => {
            let g = Gguf::open(&a[1]).unwrap();
            let m = one(&g).1;
            let raw = g.read_rows(&m, 0, m.tile(0).1).unwrap();
            for target in [ZodaSecurityTarget::Das80, ZodaSecurityTarget::Das128, ZodaSecurityTarget::Qrom128] {
                let t = Instant::now();
                let (c, st) = zoda_commit(&raw, target).unwrap();
                let commit = ms(t);
                let plan = zoda_plan(raw.len(), target).unwrap();
                let (pf, _) = sample_zoda_das(&st, &mut BinTranscript::new(b"z")).unwrap();
                let t = Instant::now();
                verify_zoda_sample(&plan, &c, &pf, &mut BinTranscript::new(b"z")).unwrap();
                println!("{target:?}: tile {} B, commit {commit:.1} ms, {}+{} samples, proof {} B, verify {:.1} ms", raw.len(), plan.sample_rows, plan.sample_cols, pf.byte_len(), ms(t));
            }
        }
        Some("moe") => moe(&a[1], num(2)),
        _ => panic!("gguf | whir | zoda | moe"),
    }
}
