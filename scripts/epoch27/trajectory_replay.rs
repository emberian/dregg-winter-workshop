//! Compare complete portable 27B trajectories under different schedules.
//! See docs/notes/trajectory-replay.md for build and model identity.
use dreggference_node::{
    bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError,
    verifiable_math::sample_verifiable_token,
};
use std::{
    path::Path,
    time::{Duration, Instant},
};
pub(crate) const Q: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
pub(crate) const PROMPT: &[u32] = &[72240, 279, 21388, 314, 7478, 10482, 13];

#[path = "trajectory_replay.packed.rs"]
mod packed;
pub(crate) use packed::Packed;
#[path = "trajectory_adapter.rs"]
mod trajectory_adapter;
#[path = "trajectory_head.rs"]
mod trajectory_head;
use trajectory_head::{Head, Readout};
#[cfg(history)]
#[path = "trajectory_seam.rs"]
mod trajectory_seam;
struct Backend<'a> {
    weights: &'a [Packed],
    calls: usize,
    hidden: Vec<f32>,
    layers: Vec<Vec<u32>>,
    projection: Duration,
}
impl BonsaiProjectionBackend for Backend<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let j = self.calls % 256;
        self.calls += 1;
        let start = Instant::now();
        let y = if self.weights.is_empty() {
            w.apply_col_quant_rows(x, rows, Q.0, Q.1)?
        } else {
            self.weights[j].project(w, x, rows)
        };
        self.projection += start.elapsed();
        if j % 2 == 1 {
            assert_eq!(self.hidden.len(), y.len());
            for (v, b) in self.hidden.iter_mut().zip(&y) {
                *v += *b;
            }
            if j % 4 == 3 && !self.layers.is_empty() {
                self.layers[j / 4].extend(self.hidden.iter().map(|x| x.to_bits()));
            }
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

struct Trace {
    tokens: Vec<u32>,
    logits: Vec<u32>,
    layers: Vec<Vec<u32>>,
    state: BonsaiModelState,
    digests: Vec<([u8; 32], [u8; 32])>,
}
fn run(
    m: &BonsaiGgufModel,
    n: usize,
    width: usize,
    weights: &[Packed],
    reference: Option<&Trace>,
    claim: Option<&[u32]>,
) -> Result<Trace, Box<dyn std::error::Error>> {
    run_with_policy(m, n, width, weights, reference, claim, true, |row, step| {
        Ok(sample_verifiable_token(row, &[0; 32], step as u64, 0))
    })
}
fn run_with_policy(
    m: &BonsaiGgufModel,
    n: usize,
    width: usize,
    weights: &[Packed],
    reference: Option<&Trace>,
    claim: Option<&[u32]>,
    capture: bool,
    choose: impl FnMut(&[f32], usize) -> Result<u32, Box<dyn std::error::Error>>,
) -> Result<Trace, Box<dyn std::error::Error>> {
    run_head(
        PROMPT,
        m,
        n,
        width,
        weights,
        reference,
        claim,
        capture,
        Head::Local,
        choose,
    )
}

fn run_head(
    prompt: &[u32],
    m: &BonsaiGgufModel,
    n: usize,
    width: usize,
    weights: &[Packed],
    reference: Option<&Trace>,
    claim: Option<&[u32]>,
    capture: bool,
    kernel: Head<'_>,
    mut choose: impl FnMut(&[f32], usize) -> Result<u32, Box<dyn std::error::Error>>,
) -> Result<Trace, Box<dyn std::error::Error>> {
    let start = Instant::now();
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let mut state = BonsaiModelState::new_for_model(m, cfg);
    let trunk = Backend {
        weights,
        calls: 0,
        hidden: vec![],
        layers: if capture { vec![vec![]; 64] } else { vec![] },
        projection: Duration::ZERO,
    };
    let stream = !matches!(kernel, Head::Local);
    let mut b = Readout {
        trunk,
        weight: &m.lm_head,
        kernel,
        elapsed: Duration::ZERO,
        rows: 0,
    };
    let mut tail_s = Duration::ZERO;
    let mut digests = Vec::new();
    let mut tokens = Vec::new();
    let mut logits = Vec::new();
    let h = m.config.hidden_size;
    assert_eq!((m.layers.len(), h, m.lm_head.n), (64, 5120, 248320));
    let requested = reference.map(|r| r.tokens.as_slice()).or(claim);
    if !(1..=n).contains(&width) || (width != 1 && requested.is_none()) {
        return Err("invalid replay width".into());
    }
    if let Some(ids) = requested {
        if ids.len() != n || ids.iter().any(|&id| id as usize >= m.lm_head.n) {
            return Err("invalid claim size or token".into());
        }
    }
    for first in (0..n).step_by(width) {
        let end = n.min(first + width);
        let claim = requested.unwrap_or(&tokens);
        let mut ids = Vec::new();
        if first == 0 {
            ids.extend_from_slice(prompt);
        }
        ids.extend_from_slice(&claim[first.saturating_sub(1)..end - 1]);
        b.trunk.hidden = m.embed(&ids)?;
        let before = b.elapsed;
        let (last, tail, activations, logits_hash) = forward_tokens_verifiable(
            m,
            &mut b,
            &mut state,
            &ids,
            VerifiableTokenMode::ChunkBuf,
            stream,
            Some(Q),
        )?;
        tail_s += b.elapsed - before;
        digests.push((activations, logits_hash));
        let offset = (ids.len() - 1) * h;
        assert!(last
            .iter()
            .map(|v| v.to_bits())
            .eq(b.trunk.hidden[offset..].iter().map(|v| v.to_bits())));
        let earlier = end - first - 1;
        let hidden = std::mem::take(&mut b.trunk.hidden);
        let prev = if earlier == 0 {
            Vec::new()
        } else {
            m.lm_head_rows(
                &mut b,
                &hidden[offset - earlier * h..offset],
                earlier,
                &m.output_norm,
                stream,
                Some(Q),
            )?
        };
        for row in prev
            .chunks_exact(m.lm_head.n)
            .chain(std::iter::once(tail.as_slice()))
        {
            let token = choose(row, tokens.len())?;
            if let Some(ids) = requested {
                if ids[tokens.len()] != token {
                    return Err(format!("rejected at zero-based draw {}", tokens.len()).into());
                }
            }
            tokens.push(token);
            if capture {
                logits.extend(row.iter().map(|v| v.to_bits()));
            }
        }
    }
    let seconds = start.elapsed().as_secs_f64();
    let rows = prompt.len() + n - 1;
    assert_eq!(
        (
            state.pos,
            state.total_gdn_wraps(),
            tokens.len(),
            logits.len()
        ),
        (rows, 0, n, if capture { n * m.lm_head.n } else { 0 })
    );
    assert_eq!(b.trunk.calls, 256 * n.div_ceil(width));
    for row in &b.trunk.layers {
        assert_eq!(row.len(), rows * h);
    }
    if let Some(r) = reference {
        assert!(r.logits == logits);
        assert!(r.layers == b.trunk.layers);
        assert!(r.state.state_bit_eq(&state, true));
    } else if requested.is_none() {
        eprintln!("tokens={tokens:?}");
    }
    if stream {
        assert_eq!(b.rows, n);
        if let Some(r) = reference {
            assert_eq!(r.digests, digests);
        }
        let label = if matches!(kernel, Head::Control) {
            "control"
        } else {
            "fast"
        };
        print!(
            "head={label} head_projection_s={:.6} included_tail_s={:.6} ",
            b.elapsed.as_secs_f64(),
            tail_s.as_secs_f64()
        );
    }
    print!("packed={} ", !weights.is_empty());
    println!("width={width} calls={} elapsed_s={seconds:.6} trunk_projections_s={:.6} compared={} logits={} hidden={}",b.trunk.calls,b.trunk.projection.as_secs_f64(),reference.is_some(),logits.len(),rows*h*b.trunk.layers.len());
    Ok(Trace {
        tokens,
        logits,
        layers: b.trunk.layers,
        digests,
        state,
    })
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    pin_threads();
    let args: Vec<_> = std::env::args().collect();
    let n = args[2].parse::<usize>()?;
    assert!((1..=64).contains(&n));
    let start = Instant::now();
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    println!("load_s={:.6}", start.elapsed().as_secs_f64());
    if matches!(
        args.get(3).map(String::as_str),
        Some("--adapter" | "--produce" | "--features")
    ) {
        if !(5..=6).contains(&args.len()) {
            return Err(
                "expected MODEL 64 (--adapter | --produce | --features) NEW_OUTPUT [PROMPT_CSV]"
                    .into(),
            );
        }
        let prompt = match args.get(5) {
            None => PROMPT.to_vec(),
            Some(s) => s
                .split(',')
                .map(str::parse)
                .collect::<Result<Vec<u32>, _>>()?,
        };
        if !(1..=64).contains(&prompt.len())
            || prompt.iter().any(|&t| t as usize >= model.lm_head.n)
        {
            return Err("invalid public prompt".into());
        }
        return trajectory_adapter::execute(&model, n, &args[3], Path::new(&args[4]), &prompt);
    }
    #[cfg(history)]
    if args.get(3).is_some_and(|a| a == "--seam") {
        assert_eq!(n, 10);
        return trajectory_seam::compare(&model);
    }
    if matches!(
        args.get(3).map(String::as_str),
        Some("--verify" | "--check-head" | "--verify-head")
    ) {
        // The buyer controls the budget and width independently of the claim.
        // Read one ordered little-endian u32 stream, including the final draw.
        use std::io::Read;
        let mut bytes = Vec::new();
        std::io::stdin()
            .take((4 * n + 1) as u64)
            .read_to_end(&mut bytes)?;
        if bytes.len() != 4 * n {
            return Err("invalid claim byte count".into());
        }
        let claim: Vec<_> = bytes
            .chunks_exact(4)
            .map(|a| u32::from_le_bytes(a.try_into().unwrap()))
            .collect();
        let width = args[4].parse()?;
        let weights = pack(&model);
        if args[3] == "--verify" {
            run(&model, n, width, &weights, None, Some(&claim))?;
        } else {
            let greedy = |row: &[f32], step: usize| {
                Ok(sample_verifiable_token(row, &[0; 32], step as u64, 0))
            };
            let check = args[3] == "--check-head";
            let reference = if check {
                Some(run_head(
                    PROMPT,
                    &model,
                    n,
                    width,
                    &weights,
                    None,
                    Some(&claim),
                    true,
                    Head::Control,
                    greedy,
                )?)
            } else {
                None
            };
            let start = Instant::now();
            let packed = Packed::new(&model.lm_head);
            println!(
                "head_pack_s={:.6} bytes={}",
                start.elapsed().as_secs_f64(),
                packed.bytes()
            );
            run_head(
                PROMPT,
                &model,
                n,
                width,
                &weights,
                reference.as_ref(),
                Some(&claim),
                check,
                Head::Fast(&packed),
                greedy,
            )?;
        }
        println!("accepted {n} draws");
        return Ok(());
    }
    let reference = run(&model, n, 1, &[], None, None)?;
    let mut weights = Vec::new();
    for a in &args[3..] {
        if a == "pack" {
            assert!(weights.is_empty());
            weights = pack(&model);
        } else {
            run(&model, n, a.parse()?, &weights, Some(&reference), None)?;
        }
    }
    Ok(())
}

// Keep every member of the engine's reusable pool on a distinct allowed CPU.
pub(crate) fn pin_threads() {
    use dark_3pc_core::par;
    unsafe extern "C" {
        fn sched_setaffinity(pid: i32, size: usize, mask: *const u64) -> i32;
        fn sched_getaffinity(pid: i32, size: usize, mask: *mut u64) -> i32;
    }
    let mut mask = [0u64; 16];
    // SAFETY: Linux, the current thread and an initialized 1024-bit CPU mask.
    assert_eq!(unsafe { sched_getaffinity(0, 128, mask.as_mut_ptr()) }, 0);
    let allowed: Vec<_> = (0..64).filter(|i| mask[0] & (1 << i) != 0).collect();
    assert_eq!(allowed.len(), 6, "assign six CPUs with taskset");
    par::set_num_threads(6);
    let barrier = std::sync::Barrier::new(6);
    let status = par::par_map(6, |i| {
        barrier.wait();
        let bit = 1u64 << allowed[i];
        // SAFETY: the selected CPU is in the original mask.
        unsafe { sched_setaffinity(0, 8, &bit) }
    });
    assert_eq!(status, [0; 6]);
}

fn pack(model: &BonsaiGgufModel) -> Vec<Packed> {
    let start = Instant::now();
    let weights: Vec<_> = model
        .worker_weights(false, false)
        .into_iter()
        .map(Packed::new)
        .collect();
    println!(
        "pack_s={:.6} bytes={}",
        start.elapsed().as_secs_f64(),
        weights.iter().map(Packed::bytes).sum::<usize>()
    );
    weights
}
