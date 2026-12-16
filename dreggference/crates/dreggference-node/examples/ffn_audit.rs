//! One post-mixer residual suffices to audit an FFN at a single position.
//! Local experiment on the pinned 27B France fixture. The root binds a claim
//! about FFN rows. Nothing here authenticates a server or verifies how the
//! mixer produced its residual. Never treat this as a full inference proof.
use dreggference_node::{
    bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError,
    verifiable_math::sample_verifiable_token,
};
use rand_core::{OsRng, RngCore};
use std::{path::Path, time::Instant};

const PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];
const DRAWS: usize = 5;
const ROWS: usize = PROMPT.len() + DRAWS - 1;
const WIDTH: usize = 5120;
const LAYERS: usize = 64;
const COUNT: usize = ROWS * LAYERS;
const BASE: usize = COUNT.next_power_of_two();
const DEPTH: usize = BASE.ilog2() as usize;
const Q: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
type Digest = [u8; 32];
type Check<T> = Result<T, Box<dyn std::error::Error>>;

#[derive(Clone, Copy, Debug)]
enum Mode {
    Pinned,
    Ffn8,
    Mixer8,
}
struct Provider {
    mode: Mode,
    // Projection number within the current layer, in portable engine order.
    calls: usize,
    mid: Vec<f32>,
}
impl BonsaiProjectionBackend for Provider {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let bits = match (self.mode, self.calls) {
            (Mode::Mixer8, 0 | 1) | (Mode::Ffn8, 2 | 3) => 8,
            _ => Q.1,
        };
        let y = w.apply_col_quant_rows(x, rows, Q.0, bits)?;
        if self.calls == 1 {
            assert_eq!(self.mid.len(), y.len());
            for (m, v) in self.mid.iter_mut().zip(&y) {
                *m += *v;
            }
        }
        self.calls += 1;
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

struct Local;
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
        w.apply_col_quant_rows(x, rows, Q.0, Q.1)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn hash_row(row: &[f32]) -> Digest {
    assert_eq!(row.len(), WIDTH);
    let bytes: Vec<u8> = row.iter().flat_map(|v| v.to_le_bytes()).collect();
    blake3::hash(&bytes).into()
}
fn leaf(index: usize, mid: &[f32], end: Digest) -> Digest {
    let mut h = blake3::Hasher::new_derive_key("epoch27/ffn-row/v1");
    h.update(&(index as u64).to_le_bytes());
    h.update(&hash_row(mid));
    h.update(&end);
    h.finalize().into()
}
fn branch(left: Digest, right: Digest) -> Digest {
    let mut h = blake3::Hasher::new_derive_key("epoch27/ffn-node/v1");
    h.update(&left);
    h.update(&right);
    h.finalize().into()
}
fn pin(plan: Digest, job: Digest, tokens: &[u32; DRAWS], root: Digest) -> Digest {
    let mut h = blake3::Hasher::new_derive_key("epoch27/ffn-france5-greedy/v1");
    h.update(&plan);
    h.update(&job);
    for token in PROMPT.iter().chain(tokens) {
        h.update(&token.to_le_bytes());
    }
    h.update(&root);
    h.finalize().into()
}
struct Trace {
    tokens: [u32; DRAWS],
    mid: Vec<Vec<f32>>,
    end: Vec<Digest>,
    nodes: Vec<Digest>,
}

impl Trace {
    fn generate(m: &BonsaiGgufModel, mode: Mode, cfg: &BonsaiRunConfig) -> Check<Self> {
        let mut states = (0..LAYERS)
            .map(|i| BonsaiLayerReplay::new(m, i, cfg.try_chunk_buf_config()?))
            .collect::<Result<Vec<_>, _>>()?;
        let mut trace = Self {
            tokens: [0; DRAWS],
            mid: vec![vec![]; COUNT],
            end: vec![[0; 32]; COUNT],
            nodes: vec![[0; 32]; BASE * 2],
        };
        let mut input = PROMPT.to_vec();
        let mut start = 0;
        for (step, token) in trace.tokens.iter_mut().enumerate() {
            let mut x = m.embed(&input)?;
            for (layer, state) in states.iter_mut().enumerate() {
                let mut provider = Provider {
                    mode,
                    calls: 0,
                    mid: x.clone(),
                };
                x = state.advance(&mut provider, &x)?;
                assert_eq!(provider.calls, 4);
                for (r, (mid, end)) in provider
                    .mid
                    .chunks_exact(WIDTH)
                    .zip(x.chunks_exact(WIDTH))
                    .enumerate()
                {
                    let i = layer * ROWS + start + r;
                    assert!(trace.mid[i].is_empty());
                    trace.mid[i] = mid.to_vec();
                    trace.end[i] = hash_row(end);
                    trace.nodes[BASE + i] = leaf(i, mid, trace.end[i]);
                }
            }
            let y = m.lm_head_rows(
                &mut Local,
                &x[x.len() - WIDTH..],
                1,
                &m.output_norm,
                false,
                Some(Q),
            )?;
            assert_eq!(y.len(), m.config.vocab_size);
            assert!(y.iter().all(|v| v.is_finite()));
            *token = sample_verifiable_token(&y, &[0; 32], step as u64, 0);
            start += input.len();
            input = vec![*token];
        }
        assert!(trace.mid.iter().all(|v| v.len() == WIDTH));
        assert_eq!(start, ROWS);
        for i in (1..BASE).rev() {
            trace.nodes[i] = branch(trace.nodes[2 * i], trace.nodes[2 * i + 1]);
        }
        Ok(trace)
    }

    // The verifier's challenge supplies the index. Only mid, a digest of
    // the alleged result and the siblings need to cross the wire.
    fn open(&self, i: usize) -> Vec<u8> {
        let mut bytes: Vec<_> = self.mid[i].iter().flat_map(|v| v.to_le_bytes()).collect();
        bytes.extend(self.end[i]);
        let mut cursor = BASE + i;
        while cursor > 1 {
            bytes.extend(self.nodes[cursor ^ 1]);
            cursor /= 2;
        }
        bytes
    }
}

#[derive(PartialEq, Debug)]
enum Verdict {
    InvalidOpening,
    WrongFfn,
    ValidFfn,
}
struct Claim {
    plan: Digest,
    job: Digest,
    tokens: [u32; DRAWS],
    pinned: Digest,
}
impl Claim {
    fn verify(&self, m: &BonsaiGgufModel, i: usize, bytes: &[u8]) -> Check<Verdict> {
        if i >= COUNT || bytes.len() != 4 * WIDTH + 32 * (1 + DEPTH) {
            return Ok(Verdict::InvalidOpening);
        }
        let (raw, path) = bytes.split_at(4 * WIDTH);
        let mid: Vec<_> = raw
            .chunks_exact(4)
            .map(|b| f32::from_le_bytes(b.try_into().unwrap()))
            .collect();
        if mid.iter().any(|v| !v.is_finite()) {
            return Ok(Verdict::InvalidOpening);
        }
        let end: Digest = path[..32].try_into().unwrap();
        let mut hash = leaf(i, &mid, end);
        let mut cursor = BASE + i;
        for sibling in path[32..].chunks_exact(32) {
            let sib: Digest = sibling.try_into().unwrap();
            hash = if cursor & 1 == 0 {
                branch(hash, sib)
            } else {
                branch(sib, hash)
            };
            cursor /= 2;
        }
        if pin(self.plan, self.job, &self.tokens, hash) != self.pinned {
            return Ok(Verdict::InvalidOpening);
        }
        let expected = m.replay_ffn_row(&mut Local, i / ROWS, &mid)?;
        Ok(if hash_row(&expected) == end {
            Verdict::ValidFfn
        } else {
            Verdict::WrongFfn
        })
    }
}

fn draw() -> usize {
    let range = COUNT as u32;
    loop {
        let n = OsRng.next_u32();
        if n < u32::MAX - u32::MAX % range {
            return (n % range) as usize;
        }
    }
}

fn main() -> Check<()> {
    let path = std::env::args()
        .nth(1)
        .ok_or("expected a pinned Bonsai 2.5 27B GGUF")?;
    let m = BonsaiGgufModel::load(Path::new(&path), false)?;
    assert_eq!(
        (m.layers.len(), m.config.hidden_size, m.config.vocab_size),
        (LAYERS, WIDTH, 248320)
    );
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let plan = m.verifiable_model_plan_digest(
        VerifiableTokenMode::ChunkBuf,
        cfg.try_chunk_buf_config()?,
        Q.1,
        Q,
    );
    let weights = m.worker_weights(false, false);
    assert_eq!(weights.len(), 4 * LAYERS);
    for group in weights.chunks_exact(4) {
        assert_eq!(
            group[2].raw_blocks.len() + group[3].raw_blocks.len(),
            58_490_880
        );
    }
    let mut reference = vec![];
    let mut reference_tokens = [0; DRAWS];
    for mode in [Mode::Pinned, Mode::Ffn8, Mode::Mixer8] {
        let mut job = [0; 32];
        OsRng.fill_bytes(&mut job);
        let trace = Trace::generate(&m, mode, &cfg)?;
        let claim = Claim {
            plan,
            job,
            tokens: trace.tokens,
            pinned: pin(plan, job, &trace.tokens, trace.nodes[1]),
        };
        let index = draw();
        let bytes = trace.open(index);
        let t = Instant::now();
        let sampled = claim.verify(&m, index, &bytes)?;
        let sample_ms = t.elapsed().as_secs_f64() * 1000.;
        assert_eq!(
            claim.verify(&m, (index + 1) % COUNT, &bytes)?,
            Verdict::InvalidOpening
        );
        assert_eq!(
            claim.verify(&m, index, &bytes[1..])?,
            Verdict::InvalidOpening
        );
        for off in [0, WIDTH * 4, bytes.len() - 1] {
            let mut altered = bytes.clone();
            altered[off] ^= 1;
            assert_eq!(claim.verify(&m, index, &altered)?, Verdict::InvalidOpening);
        }
        let mut misses = 0;
        let mut times = vec![];
        for i in 0..COUNT {
            let opening = trace.open(i);
            let t = Instant::now();
            let answer = claim.verify(&m, i, &opening)?;
            times.push(t.elapsed().as_secs_f64() * 1000.);
            assert_ne!(answer, Verdict::InvalidOpening);
            if i == index {
                assert_eq!(sampled, answer);
            }
            misses += usize::from(answer == Verdict::WrongFfn);
        }
        times.sort_by(f64::total_cmp);
        if matches!(mode, Mode::Pinned) {
            assert_eq!(trace.tokens, [11751, 13, 248046, 198, 248045]);
            reference = trace.end.clone();
            reference_tokens = trace.tokens;
        }
        let changed = trace
            .end
            .iter()
            .zip(&reference)
            .filter(|(x, y)| x != y)
            .count();
        println!("mode={mode:?} checked={COUNT} mismatches={misses} changed_outputs={changed} same_tokens={} opening={} layer={} position={} sample={sampled:?} sample_ms={sample_ms:.3} median_ms={:.3}",trace.tokens==reference_tokens,bytes.len(),index/ROWS,index%ROWS,times[COUNT/2]);
        match mode {
            Mode::Ffn8 => assert!(misses > 0),
            Mode::Mixer8 => {
                assert!(changed > 0);
                assert_eq!(misses, 0);
            }
            Mode::Pinned => assert_eq!(misses, 0),
        }
    }
    Ok(())
}
