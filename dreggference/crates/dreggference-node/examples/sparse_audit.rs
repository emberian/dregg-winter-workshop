//! Sample a whole Bonsai layer over the complete prefix, or settle a disputed
//! edge by replaying it. Local experiment. Run on the pinned 27B GGUF.
//! Provider and referee know the prompt. No signatures, network or payments.
use dreggference_node::{
    bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError,
    verifiable_math::sample_verifiable_token,
};
use rand_core::{OsRng, RngCore};
use std::{path::Path, time::Instant};

const Q: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
const PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];
const STEPS: usize = 5;
const WIDTH: usize = 5120;
const N: usize = 64;
const LEN: usize = WIDTH * (PROMPT.len() + STEPS - 1);
type Hash = [u8; 32];
type ResultOf<T> = Result<T, Box<dyn std::error::Error>>;

#[derive(Clone, Copy, Debug)]
enum Variant {
    Pinned,
    Act8,
    CoarseScales,
    Single,
}
struct Local(Variant);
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
        match self.0 {
            Variant::Pinned => w.apply_col_quant_rows(x, rows, Q.0, Q.1),
            Variant::Act8 => w.apply_col_quant_rows(x, rows, Q.0, 8),
            Variant::CoarseScales => {
                // PTQ1_0 stores a little-endian f16 group scale after 26 trit bytes.
                // Drop five fraction bits of the stored scale, then use normal conversion.
                assert_eq!(w.quant, BonsaiWeightQuant::Ptq1_0);
                let mut changed = w.clone();
                for block in changed.raw_blocks.chunks_exact_mut(28) {
                    block[26] &= 0xe0;
                }
                changed.apply_col_quant_rows(x, rows, Q.0, Q.1)
            }
            Variant::Single => unreachable!(),
        }
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}
fn cfg() -> BonsaiRunConfig {
    BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
}
fn boundary_hasher(i: usize, len: usize) -> blake3::Hasher {
    let mut h = blake3::Hasher::new_derive_key("epoch27/whole-prefix-boundary/v1");
    h.update(&(i as u64).to_le_bytes());
    h.update(&(len as u64).to_le_bytes());
    h
}
fn boundary(i: usize, x: &[f32]) -> Hash {
    let mut h = boundary_hasher(i, x.len());
    for v in x {
        h.update(&v.to_le_bytes());
    }
    h.finalize().into()
}
#[derive(Clone)]
struct Pins {
    answer: [u32; STEPS],
    layers: [Hash; N + 1],
    logits: Hash,
}
impl Pins {
    // The verifier fixes the plan, fixture, draw count, and greedy policy.
    fn root(&self, plan: &Hash) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("epoch27/france5-greedy-audit/v1");
        h.update(plan);
        for t in PROMPT.iter().chain(&self.answer) {
            h.update(&t.to_le_bytes());
        }
        for v in &self.layers {
            h.update(v);
        }
        h.update(&self.logits);
        h.finalize().into()
    }
}
fn readout(m: &BonsaiGgufModel, row: &[f32]) -> ResultOf<Vec<f32>> {
    let y = m.lm_head_rows(
        &mut Local(Variant::Pinned),
        row,
        1,
        &m.output_norm,
        false,
        Some(Q),
    )?;
    if y.len() != m.config.vocab_size || y.iter().any(|v| !v.is_finite()) {
        return Err("invalid logits".into());
    }
    Ok(y)
}
fn head(m: &BonsaiGgufModel, x: &[f32]) -> ResultOf<(Vec<u32>, Hash)> {
    let mut h = blake3::Hasher::new_derive_key("epoch27/readout/v1");
    let mut answer = vec![];
    for (i, row) in x.chunks_exact(WIDTH).enumerate() {
        let y = readout(m, row)?;
        for v in &y {
            h.update(&v.to_le_bytes());
        }
        answer.push(sample_verifiable_token(&y, &[0; 32], i as u64, 0));
    }
    Ok((answer, h.finalize().into()))
}
// Emit each activation while it is live. Slot N+1 is the vocabulary readout.
const READOUT: usize = N + 1;
fn decode(
    m: &BonsaiGgufModel,
    kind: Variant,
    mut record: impl FnMut(usize, &[f32]),
) -> ResultOf<[u32; STEPS]> {
    let mut states = (0..N)
        .map(|i| BonsaiLayerReplay::new(m, i, cfg().chunk_buf_config()))
        .collect::<Result<Vec<_>, _>>()?;

    let mut answer = [0; STEPS];
    let mut input = PROMPT.to_vec();
    for (step, next) in answer.iter_mut().enumerate() {
        let mut x = m.embed(&input)?;
        record(0, &x);
        for (i, state) in states.iter_mut().enumerate() {
            let variant = match kind {
                Variant::Single if i == 37 => Variant::Act8,
                Variant::Single => Variant::Pinned,
                _ => kind,
            };
            x = state.advance(&mut Local(variant), &x)?;
            record(i + 1, &x);
        }
        let y = readout(m, &x[x.len() - WIDTH..])?;
        record(READOUT, &y);
        *next = sample_verifiable_token(&y, &[0; 32], step as u64, 0);
        input = vec![*next];
    }
    Ok(answer)
}

// Hash-only provider for full replay and first-disagreement disputes. An
// arbitrary layer opening would need storage or a rerun. Pin the model once.
fn issue(m: &BonsaiGgufModel, plan: &Hash, path: &Path) -> ResultOf<()> {
    let start = Instant::now();
    let mut layers = std::array::from_fn::<_, { N + 1 }, _>(|i| boundary_hasher(i, LEN));
    let mut logits = blake3::Hasher::new_derive_key("epoch27/readout/v1");
    let mut buf = Vec::new();
    let mut cost = start.elapsed();
    let answer = decode(m, Variant::Pinned, |i, x| {
        let t = Instant::now();
        let h = if i == READOUT {
            &mut logits
        } else {
            &mut layers[i]
        };
        buf.clear();
        buf.extend(x.iter().flat_map(|v| v.to_le_bytes()));
        h.update(&buf);
        cost += t.elapsed();
    })?;
    let t = Instant::now();
    let pins = Pins {
        answer,
        layers: layers.map(|h| h.finalize().into()),
        logits: logits.finalize().into(),
    };
    let provider = pins.root(plan);
    cost += t.elapsed();
    let wall = start.elapsed();
    write_pins(path, &pins)?;
    println!(
        "answer={answer:?} provider={} wall_ms={:.3} commit_ms={:.3}",
        hex(provider),
        wall.as_secs_f64() * 1000.,
        cost.as_secs_f64() * 1000.
    );
    Ok(())
}

fn generate(m: &BonsaiGgufModel, kind: Variant) -> ResultOf<(Pins, Vec<Vec<f32>>)> {
    let mut trace = vec![Vec::with_capacity(LEN); N + 1];
    let answer = decode(m, kind, |i, x| {
        if i != READOUT {
            trace[i].extend_from_slice(x);
        }
    })?;
    let layers = std::array::from_fn(|i| boundary(i, &trace[i]));
    let (tokens, logits) = head(m, &trace[N][LEN - STEPS * WIDTH..])?;
    assert_eq!(answer.as_slice(), tokens);
    Ok((
        Pins {
            answer,
            layers,
            logits,
        },
        trace,
    ))
}
// The referee has only the pinned commitments, the selected index, and one
// opening. It derives the expected output hash with no provider-supplied cache.
fn edge(m: &BonsaiGgufModel, p: &Pins, i: usize, x: &[f32]) -> ResultOf<bool> {
    if i >= N || x.len() != LEN || boundary(i, x) != p.layers[i] {
        return Ok(false);
    }
    let mut state = BonsaiLayerReplay::new(m, i, cfg().try_chunk_buf_config()?)?;
    let mut out = vec![];
    let mut start = 0;
    for step in 0..STEPS {
        let end = (PROMPT.len() + step) * WIDTH;
        out.extend(state.advance(&mut Local(Variant::Pinned), &x[start..end])?);
        start = end;
    }
    Ok(boundary(i + 1, &out) == p.layers[i + 1])
}
fn endpoints(m: &BonsaiGgufModel, p: &Pins, last: &[f32]) -> ResultOf<bool> {
    if p.answer.iter().any(|&v| v as usize >= m.config.vocab_size)
        || last.len() != LEN
        || last.iter().any(|v| !v.is_finite())
        || boundary(N, last) != p.layers[N]
    {
        return Ok(false);
    }
    let ids = [&PROMPT[..], &p.answer[..STEPS - 1]].concat();
    if boundary(0, &m.embed(&ids)?) != p.layers[0] {
        return Ok(false);
    }
    let (tokens, logits) = head(m, &last[LEN - STEPS * WIDTH..])?;
    Ok(p.answer.as_slice() == tokens && p.logits == logits)
}
// The provider and the auditor can make separate statements. A "pass" bit
// claims the committed output equals the pinned layer applied to its input.
// A second verifier can recheck any bit. Independent authentication of both
// roots, the challenge and the model is assumed at this local CLI boundary.
fn report_root(provider: &Hash, passes: u64) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("epoch27/layer-verdicts/v1");
    h.update(provider);
    h.update(&passes.to_le_bytes());
    h.finalize().into()
}
fn hex(d: Hash) -> String {
    blake3::Hash::from(d).to_hex().to_string()
}

fn write_pins(path: &Path, p: &Pins) -> ResultOf<()> {
    use std::io::Write;
    let mut file = vec![];
    for token in p.answer {
        file.extend(token.to_le_bytes());
    }
    for h in p.layers {
        file.extend(h);
    }
    file.extend(p.logits);
    std::fs::File::create_new(path)?.write_all(&file)?;
    Ok(())
}

fn export(dir: &Path, plan: &Hash, p: &Pins, trace: &[Vec<f32>], failed: &[usize]) -> ResultOf<()> {
    use std::fs;
    fs::create_dir(dir)?;
    write_pins(&dir.join("pins"), p)?;
    for (i, x) in trace.iter().enumerate() {
        let data: Vec<u8> = x.iter().flat_map(|v| v.to_le_bytes()).collect();
        fs::write(dir.join(format!("input-{i}")), data)?;
    }
    let provider = p.root(plan);
    let observed = failed.iter().fold(u64::MAX, |v, &i| v & !(1u64 << i));
    println!(
        "archive={} provider={} observed={observed:016x} auditor={} all_pass_auditor={}",
        dir.display(),
        hex(provider),
        hex(report_root(&provider, observed)),
        hex(report_root(&provider, u64::MAX))
    );
    Ok(())
}

fn read_pins(plan: &Hash, provider: &str, pins: &str) -> ResultOf<Pins> {
    use std::{
        fs::File,
        io::{BufReader, Read},
    };
    let mut file = BufReader::new(File::open(pins)?);
    let mut p = Pins {
        answer: [0; STEPS],
        layers: [[0; 32]; N + 1],
        logits: [0; 32],
    };
    for t in &mut p.answer {
        let mut buf = [0; 4];
        file.read_exact(&mut buf)?;
        *t = u32::from_le_bytes(buf);
    }
    for h in &mut p.layers {
        file.read_exact(h)?;
    }
    file.read_exact(&mut p.logits)?;
    let root = p.root(plan);
    if file.read(&mut [0])? != 0 || provider != hex(root) {
        return Err("invalid provider opening".into());
    }
    Ok(p)
}
// An independent challenger needs only the pins and the weights. Recompute the
// claimed prefix in one batch. At the first divergence the PREVIOUS boundary
// matches both parties. The referee can therefore use the challenger's input.
fn locate(m: &BonsaiGgufModel, plan: &Hash, args: &[String]) -> ResultOf<()> {
    let [provider, pins, witness] = args else {
        return Err("locate PROVIDER_ROOT PINS NEW_WITNESS".into());
    };
    let p = read_pins(plan, provider, pins)?;
    replay_pins(m, &p, Some(Path::new(witness)))
}
fn replay_pins(m: &BonsaiGgufModel, p: &Pins, witness: Option<&Path>) -> ResultOf<()> {
    use std::io::Write;
    if p.answer.iter().any(|&v| v as usize >= m.config.vocab_size) {
        return Err("out-of-range answer".into());
    }
    let t = Instant::now();
    let ids = [&PROMPT[..], &p.answer[..STEPS - 1]].concat();
    let mut x = m.embed(&ids)?;
    if boundary(0, &x) != p.layers[0] {
        return Err("wrong embedding".into());
    }
    for i in 0..N {
        let y = BonsaiLayerReplay::new(m, i, cfg().try_chunk_buf_config()?)?
            .advance(&mut Local(Variant::Pinned), &x)?;
        if boundary(i + 1, &y) != p.layers[i + 1] {
            // Do not attribute a batching discrepancy to the provider.
            if edge(m, p, i, &x)? {
                return Err("batch and sequential execution disagree, no verdict".into());
            }
            let Some(witness) = witness else {
                return Err(format!("invalid layer {i}").into());
            };
            let raw: Vec<u8> = x.iter().flat_map(|v| v.to_le_bytes()).collect();
            std::fs::File::create_new(witness)?.write_all(&raw)?;
            println!(
                "first_bad_layer={i} witness_bytes={} replay_ms={:.2}",
                raw.len(),
                t.elapsed().as_secs_f64() * 1000.
            );
            return Err("invalid layer".into());
        }
        x = y;
    }
    if !endpoints(m, p, &x)? {
        return Err("wrong readout or draw".into());
    }
    println!(
        "all_boundaries_and_draws_match replay_ms={:.2}",
        t.elapsed().as_secs_f64() * 1000.
    );
    Ok(())
}
// A trusted verifier selects the plan with `lake exe bonsai-audit-plan` (hfhss/lean)
// after fixing the roots. Never accept a provider-selected plan.
fn screen(m: &BonsaiGgufModel, plan: &Hash, args: &[String]) -> ResultOf<()> {
    let [assignments, base] = args else {
        return Err("screen PRIVATE_PLAN ARCHIVES".into());
    };
    let text = std::fs::read_to_string(assignments)?;
    let mut seen = [[false; N]; 3];
    let mut batch = Vec::new();
    for line in text.lines() {
        let cells: Vec<_> = line.split_whitespace().collect();
        let [slot, provider, index, extra] = cells.as_slice() else {
            return Err("bad assignment".into());
        };
        let row = slot.parse::<usize>()?;
        let i = index.parse::<usize>()?;
        let e = extra.parse::<usize>()?;
        for (set, num) in seen.iter_mut().zip([row, i, e]) {
            if num >= N || std::mem::replace(&mut set[num], true) {
                return Err("invalid permutation".into());
            }
        }
        batch.push((row, *provider, i, e));
    }
    if batch.len() != N {
        return Err("incomplete assignment".into());
    }
    let mut failures = 0;
    for (row, provider, i, e) in batch {
        let dir = Path::new(base).join(row.to_string());
        let pins = dir.join("pins");
        let verdict = (|| -> ResultOf<()> {
            let p = read_pins(plan, provider, pins.to_str().ok_or("invalid path")?)?;
            if e == 0 {
                // The entire trace is derived from pins, with no supplied openings.
                return replay_pins(m, &p, None);
            }
            let end = read_opening(&dir.join(format!("input-{N}")))?;
            if !endpoints(m, &p, &end)? {
                return Err("endpoint mismatch".into());
            }
            let x = read_opening(&dir.join(format!("input-{i}")))?;
            if boundary(i, &x) != p.layers[i] {
                return Err("invalid opening".into());
            }
            if !edge(m, &p, i, &x)? {
                return Err("invalid transition".into());
            }
            Ok(())
        })();
        let audit = if e == 0 { "full" } else { "spot" };
        match verdict {
            Ok(()) => println!("slot={row} provider={provider} audit={audit} index={i} ok"),
            Err(err) => {
                failures += 1;
                eprintln!("slot={row} provider={provider} audit={audit} index={i} unresolved_or_rejected={err}");
            }
        }
    }
    if failures != 0 {
        return Err(format!("{failures} of {N} audits failed").into());
    }
    println!("All scheduled checks passed. Unopened transitions remain unchecked.");
    Ok(())
}
fn read_opening(path: &Path) -> ResultOf<Vec<f32>> {
    use std::{fs::File, io::Read};
    let mut raw = vec![0; LEN * 4];
    let mut file = File::open(path)?;
    file.read_exact(&mut raw)?;
    if file.read(&mut [0])? != 0 {
        return Err("trailing data in opening".into());
    }
    Ok(raw
        .chunks_exact(4)
        .map(|v| f32::from_le_bytes(v.try_into().unwrap()))
        .collect())
}
fn referee(m: &BonsaiGgufModel, plan: &Hash, args: &[String]) -> ResultOf<()> {
    let [provider, auditor, mask, index, pins, input] = args else {
        return Err("referee PROVIDER_ROOT AUDITOR_ROOT HEX_PASS_MASK INDEX PINS INPUT".into());
    };
    let i = index.parse::<usize>()?;
    if i >= N {
        return Err("invalid challenge".into());
    }
    let p = read_pins(plan, provider, pins)?;
    let root = p.root(plan);
    let passes = u64::from_str_radix(mask, 16)?;
    if *auditor != hex(report_root(&root, passes)) {
        return Err("verdict not bound to report".into());
    }
    let x = read_opening(Path::new(input))?;
    if boundary(i, &x) != p.layers[i] {
        return Err("invalid opening, no verdict".into());
    }
    let actual = edge(m, &p, i, &x)?;
    let reported = (passes >> i) & 1 == 1;
    println!(
        "layer={i} transition_valid={actual} auditor_claimed_valid={reported} report_accurate={}",
        actual == reported
    );
    if actual != reported {
        return Err("false audit verdict".into());
    }
    if !actual {
        return Err("invalid transition correctly reported".into());
    }
    Ok(())
}

fn main() -> ResultOf<()> {
    let path = std::env::args().nth(1).ok_or("provide pinned 27B GGUF")?;
    let m = BonsaiGgufModel::load(Path::new(&path), false)?;
    assert_eq!(
        (m.layers.len(), m.config.hidden_size, m.config.vocab_size),
        (N, WIDTH, 248320)
    );
    let plan = m.verifiable_model_plan_digest(
        VerifiableTokenMode::ChunkBuf,
        cfg().try_chunk_buf_config()?,
        10,
        Q,
    );
    let args: Vec<_> = std::env::args().skip(2).collect();
    let archive = match args.as_slice() {
        [] => None,
        [mode,rest @ ..] if mode=="screen"=>return screen(&m,&plan,rest),
        [mode, path] if mode == "issue" => return issue(&m, &plan, Path::new(path)),
        [mode, rest @ ..] if mode == "locate" => return locate(&m, &plan, rest),
        [mode, rest @ ..] if mode == "referee" => return referee(&m, &plan, rest),
        [mode, dir] if mode == "export" => {
            std::fs::create_dir(dir)?;
            Some(Path::new(dir))
        }
        _ => {
            return Err(
                "expected no args, screen PLAN ARCHIVES, issue NEW_PINS, export NEW_DIR, locate ... or referee ..."
                    .into(),
            )
        }
    };
    let mut reference = None::<Pins>;
    for variant in [
        Variant::Pinned,
        Variant::Act8,
        Variant::CoarseScales,
        Variant::Single,
    ] {
        let (p, trace) = generate(&m, variant)?;
        let pinned = p.root(&plan);
        // Uniform because N is 64. This private local draw models a challenge
        // after receipt. Production requires an authenticated non-equivocating pin.
        let sample = OsRng.next_u32() as usize % N;

        let t = Instant::now();
        assert!(endpoints(&m, &p, &trace[N])?);
        let endpoints_ms = t.elapsed().as_secs_f64() * 1000.;
        let t = Instant::now();
        let ok = edge(&m, &p, sample, &trace[sample])?;
        let sampled_ms = t.elapsed().as_secs_f64() * 1000.;
        let mut failures = vec![];
        let mut times = vec![];
        for i in 0..N {
            let t = Instant::now();
            let valid = edge(&m, &p, i, &trace[i])?;
            times.push(t.elapsed().as_secs_f64() * 1000.);
            if i == sample {
                assert_eq!(valid, ok);
            }
            if !valid {
                failures.push(i);
            }
        }
        times.sort_by(f64::total_cmp);
        if matches!(variant, Variant::Pinned) {
            assert!(failures.is_empty());
            assert_eq!(p.answer, [11751, 13, 248046, 198, 248045]);
            let mut changed = trace[63].clone();
            changed[0] = f32::from_bits(changed[0].to_bits() ^ 1);
            assert!(!edge(&m, &p, 63, &changed)?);
            let mut altered = p.clone();
            altered.answer[STEPS - 1] ^= 1;
            assert_ne!(altered.root(&plan), pinned);
            assert!(!endpoints(&m, &altered, &trace[N])?);
            reference = Some(p.clone());
        }
        let r = reference.as_ref().unwrap();
        let agreeing = r
            .answer
            .iter()
            .zip(&p.answer)
            .filter(|(a, b)| a == b)
            .count();
        println!("variant={variant:?} agreeing_tokens={agreeing} identical_logits={} invalid_edges={} first={:?} sample={sample} accepted={ok} sample_ms={sampled_ms:.2} median_ms={:.2} endpoints_ms={endpoints_ms:.2}",p.logits==r.logits,failures.len(),failures.first(),times[N/2]);
        if let Some(dir) = archive {
            export(
                &dir.join(format!("{variant:?}")),
                &plan,
                &p,
                &trace,
                &failures,
            )?;
        }
        if matches!(variant, Variant::Single) {
            assert_eq!(failures, [37]);
            // A challenger who recomputes the prefix identifies the first
            // disagreement. The referee never has to trust the challenger.
            let disputed = (0..N)
                .find(|&i| p.layers[i + 1] != r.layers[i + 1])
                .unwrap();
            assert_eq!(disputed, 37);
            assert_eq!(p.layers[disputed], r.layers[disputed]);
            assert!(!edge(&m, &p, disputed, &trace[disputed])?);
        }
    }
    Ok(())
}
