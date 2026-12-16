//! Independent verifier. The admitted statement consists of the fixed job,
//! 65 residual stream digests, one digest of all logits and five token IDs.
//! Only those items are certified. The internal trace TSV is diagnostic.
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::{fs, path::Path, time::Instant};
type Error = Box<dyn std::error::Error>;
const D: usize = 5120;
const N: usize = 248320;
const PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];
const LENGTHS: [usize; 5] = [5, 1, 1, 1, 1];
const QUANT: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
type Hash = [u8; 32];

fn read(t: &Path, n: usize) -> Result<Vec<f32>, Error> {
    let b = fs::read(t)?;
    if b.len() != n * 4 {
        return Err("tensor length".into());
    }
    let v = b
        .chunks_exact(4)
        .map(|x| f32::from_le_bytes(x.try_into().unwrap()))
        .collect::<Vec<_>>();
    if !v.iter().all(|x| x.is_finite()) {
        return Err("nonfinite tensor".into());
    }
    Ok(v)
}
fn digest(x: &[f32]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("epoch27/graph_trace/f32/v1");
    h.update(&(x.len() as u64).to_le_bytes());
    for v in x {
        h.update(&v.to_bits().to_le_bytes());
    }
    h.finalize().into()
}
fn hex(x: Hash) -> String {
    blake3::Hash::from(x).to_hex().to_string()
}
fn root(plan: Hash, graph: Hash, nonce: Hash, record: &[u8]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("epoch27/linked/portable-greedy/v1");
    h.update(&plan);
    h.update(&graph);
    h.update(&nonce);
    for id in PROMPT {
        h.update(&id.to_le_bytes());
    }
    for len in LENGTHS {
        h.update(&(len as u64).to_le_bytes());
    }
    h.update(record);
    h.finalize().into()
}
fn seal(dir: &Path, graph: Hash, nonce: Hash) -> Result<(), Error> {
    let plan: Hash = fs::read(dir.join("plan"))?
        .try_into()
        .map_err(|_| "plan size")?;
    let mut record = Vec::new();
    for i in 0..=64 {
        record.extend(digest(&read(&dir.join(i.to_string()), 9 * D)?));
    }
    record.extend(digest(&read(&dir.join("logits"), 5 * N)?));
    record.extend(fs::read(dir.join("tokens"))?);
    assert_eq!(record.len(), 2132);
    println!("{}", hex(root(plan, graph, nonce, &record)));
    fs::write(dir.join("record"), record)?;
    Ok(())
}

#[derive(Default)]
struct Local {
    ports: Vec<(Hash, Hash)>,
}
impl BonsaiProjectionBackend for Local {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let y = w.apply_col_quant_rows(x, rows, QUANT.0, QUANT.1)?;
        self.ports.push((digest(x), digest(&y)));
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}
fn transition(m: &BonsaiGgufModel, i: usize, x: &[f32]) -> Result<(Vec<f32>, Local), Error> {
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let mut layer = BonsaiLayerReplay::new(m, i, cfg)?;
    let mut b = Local::default();
    let mut y = Vec::with_capacity(9 * D);
    for len in LENGTHS {
        let k = y.len();
        y.extend(layer.advance(&mut b, &x[k..k + len * D])?);
    }
    assert_eq!((y.len(), b.ports.len()), (9 * D, 20));
    Ok((y, b))
}

fn load_record(
    m: &BonsaiGgufModel,
    graph: Hash,
    nonce: Hash,
    dir: &Path,
    expected: &str,
) -> Result<(Vec<Hash>, Vec<u32>), Error> {
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let plan = m.verifiable_model_plan_digest(VerifiableTokenMode::ChunkBuf, cfg, 10, QUANT);
    let r = fs::read(dir.join("record"))?;
    if r.len() != 2132 || hex(root(plan, graph, nonce, &r)) != expected {
        return Err("record binding".into());
    }
    let pins: Vec<Hash> = r[..2112]
        .chunks_exact(32)
        .map(|p| p.try_into().unwrap())
        .collect();
    let tokens = r[2112..]
        .chunks_exact(4)
        .map(|a| u32::from_le_bytes(a.try_into().unwrap()))
        .collect::<Vec<_>>();
    if tokens.iter().any(|&v| v as usize >= N) {
        return Err("invalid ID".into());
    }
    Ok((pins, tokens))
}

// Replay uses NO provider activation data. Export local first-discrepancy
// witness only in this private test directory, for the separate referee.
fn replay(m: &BonsaiGgufModel, dir: &Path, pins: &[Hash], tokens: &[u32]) -> Result<(), Error> {
    let ids = PROMPT
        .into_iter()
        .chain(tokens[..4].iter().copied())
        .collect::<Vec<_>>();
    let mut x = m.embed(&ids)?;
    if digest(&x) != pins[0] {
        return Err("invalid embedding".into());
    }
    let t = Instant::now();
    for i in 0..64 {
        let (y, _) = transition(m, i, &x)?;
        if digest(&y) != pins[i + 1] {
            let pos = x.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>();
            fs::write(dir.join("witness"), pos)?;
            println!("first={i} replay_s={:.6}", t.elapsed().as_secs_f64());
            return Err("wrong transition".into());
        }
        x = y;
    }
    let mut b = Local::default();
    let mut logits = vec![];
    for (j, &claim) in tokens.iter().enumerate() {
        let y = m.lm_head_rows(
            &mut b,
            &x[(4 + j) * D..(5 + j) * D],
            1,
            &m.output_norm,
            true,
            Some(QUANT),
        )?;
        if claim != argmax_f32(&y) {
            return Err("wrong greedy ID".into());
        }
        logits.extend(y);
    }
    if digest(&logits) != pins[65] {
        return Err("wrong logits".into());
    }
    println!("first=none replay_s={:.6}", t.elapsed().as_secs_f64());
    Ok(())
}
fn main() -> Result<(), Error> {
    let a = std::env::args().collect::<Vec<_>>();
    let graph: Hash = blake3::hash(&fs::read(&a[3])?).into();
    let nonce: Hash = blake3::Hash::from_hex(&a[4])?.into();
    let dir = Path::new(&a[5]);
    if a[1] == "seal" {
        return seal(dir, graph, nonce);
    }
    let model = BonsaiGgufModel::load(Path::new(&a[2]), true)?;
    let (pins, tokens) = load_record(&model, graph, nonce, dir, &a[6])?;
    if a[1] == "verify" {
        return replay(&model, dir, &pins, &tokens);
    }
    if a[1] == "edge" {
        let i = a[7].parse::<usize>()?;
        let x = read(Path::new(&a[8]), 9 * D)?;
        if i >= 64 || digest(&x) != pins[i] {
            return Err("unbound witness".into());
        }
        let t = Instant::now();
        let (y, b) = transition(&model, i, &x)?;
        for (j, (u, v)) in b.ports.iter().enumerate() {
            println!(
                "projection {} {} {} {}",
                j / 4,
                4 * i + j % 4,
                hex(*u),
                hex(*v)
            );
        }
        println!(
            "edge={i} matches={} input={} actual={} declared={} wall_s={:.6}",
            digest(&y) == pins[i + 1],
            hex(pins[i]),
            hex(digest(&y)),
            hex(pins[i + 1]),
            t.elapsed().as_secs_f64()
        );
        if digest(&y) != pins[i + 1] {
            return Err("wrong transition".into());
        }
        return Ok(());
    }
    if a[1] == "head" {
        let x = read(&dir.join("64"), 9 * D)?;
        if digest(&x) != pins[64] {
            return Err("unbound readout".into());
        }
        let y = model.lm_head_rows(
            &mut Local::default(),
            &x[4 * D..],
            5,
            &model.output_norm,
            false,
            Some(QUANT),
        )?;
        if digest(&y) != pins[65] || !y.chunks_exact(N).map(argmax_f32).eq(tokens) {
            return Err("bad readout".into());
        }
        println!("head=pass");
        return Ok(());
    }
    Err("unknown mode".into())
}
