//! Offline, open-weight verification of one registered Bonsai prefill per request.
//! All activations are visible to the auditor. This is a joint trace for consenting
//! requests, with no sampling, transaction or payment authority.
//!
//! Each of the 97 frames is a little-endian u32 length followed by OWP1.
//! Prompts are independent trusted inputs, not claims read from the stream.
//! Only rows of a single linear projection are concatenated. Attention, recurrent
//! state, activations and normalization always run separately for each request.

use super::super::{
    activation_transcript, argmax_f32, engine_err, hash_f32_row, pack_stapled_weight,
    quantize_activations_absmax, require_stapled_ptq1, stapled_dequantize_proved_output,
    stapled_projection, verifiable_logit_digest, BonsaiGgufModel, BonsaiLayerReplay,
    BonsaiProjStats, BonsaiProjectionBackend, BonsaiPtq1Weight, InferenceError,
};
use super::open_weight_wire::Shape;
use crate::paid_service::{config, PaidModel, REGISTERED};
use bonsai_model::four_russians_sumcheck::{
    fp_from_i128, fp_from_i64, fp_to_centered_i64, prove_batched_prefill_four_russians_whir,
    verify_batched_prefill_four_russians_open_weight, ActivationBinding, ActivationOpening,
    FourRussiansTranscript, Fp, PackedFourRussiansTernary, PrefillProjection, WeightAuth,
    WhirModelCheckpoint, P61,
};
use dreggference_sdk::provider_market::workshop::BONSAI_PLAN;
use std::io::{Read, Write};

const COUNT: usize = 97;
const HEAD: usize = COUNT - 1;
const BITS: u8 = 10;

/// Portable activation and final-logit digests with the greedy vocabulary index.
#[derive(Debug, PartialEq, Eq)]
pub struct Outcome {
    pub activation_digest: [u8; 32],
    pub logit_digest: [u8; 32],
    pub argmax: u32,
}

fn validate(prompts: &[Vec<u32>], vocab: usize) -> Result<usize, String> {
    if !(1..=4).contains(&prompts.len()) {
        return Err("expected one through four requests".into());
    }
    let mut total = 0;
    for prompt in prompts {
        if prompt.is_empty() || prompt.len() > 8 - total {
            return Err("expected nonempty prompts with at most eight tokens total".into());
        }
        if prompt.iter().any(|&id| id as usize >= vocab) {
            return Err("token outside the registered vocabulary".into());
        }
        total += prompt.len();
    }
    Ok(total)
}

struct Profile<'a> {
    model: &'a BonsaiGgufModel,
    prompts: &'a [Vec<u32>],
    weights: Vec<&'a BonsaiPtq1Weight>,
    shapes: Vec<Shape>,
    total: usize,
    domain: FourRussiansTranscript,
}

impl<'a> Profile<'a> {
    fn new(paid: &'a PaidModel, prompts: &'a [Vec<u32>]) -> Result<Self, String> {
        let model = paid.model();
        let total = validate(prompts, model.config.vocab_size)?;
        if config().act_bits != BITS || paid.verifier()?.plan_digest() != BONSAI_PLAN {
            return Err("open-weight profile requires the registered Bonsai plan".into());
        }
        let weights = model.worker_weights(false, true);
        if weights.len() != COUNT {
            return Err("wrong registered projection count".into());
        }
        let mut shapes = Vec::with_capacity(COUNT);
        for (i, w) in weights.iter().enumerate() {
            require_stapled_ptq1(w).map_err(|e| e.to_string())?;
            let rows = if i == HEAD { prompts.len() } else { total };
            shapes.push(
                Shape::new(1, rows, w.k, w.n)
                    .ok_or_else(|| format!("unsupported projection {i}"))?,
            );
        }
        let mut domain =
            FourRussiansTranscript::new(b"dreggference/open-weight/portable-prefill/OWP1/v1");
        domain.absorb_bytes(b"plan", &BONSAI_PLAN);
        domain.absorb_bytes(b"model", &REGISTERED);
        domain.absorb_u64(b"step", 0);
        domain.absorb_u64(b"requests", prompts.len() as u64);
        for (id, prompt) in prompts.iter().enumerate() {
            domain.absorb_u64(b"request", id as u64);
            domain.absorb_u64(b"length", prompt.len() as u64);
            for &token in prompt {
                domain.absorb_u64(b"token", token as u64);
            }
        }
        Ok(Self {
            model,
            prompts,
            weights,
            shapes,
            total,
            domain,
        })
    }

    fn transcript(&self, i: usize) -> FourRussiansTranscript {
        let mut tr = self.domain.clone();
        tr.absorb_u64(b"projection", i as u64);
        tr.absorb_bytes(b"name", self.weights[i].name.as_bytes());
        tr
    }

    fn write_projection(
        &self,
        i: usize,
        packed: PackedFourRussiansTernary,
        record: &Record,
        out: &mut dyn Write,
    ) -> Result<(), String> {
        let checkpoint =
            WhirModelCheckpoint::new(vec![packed]).map_err(|e| format!("checkpoint {i}: {e:?}"))?;
        let projection = PrefillProjection {
            matrix_idx: 0,
            t_tok: if i == HEAD {
                self.prompts.len()
            } else {
                self.total
            },
            x: &record.x,
            y: &record.y,
        };
        let proof = prove_batched_prefill_four_russians_whir(
            &mut self.transcript(i),
            &checkpoint,
            &[projection],
            WeightAuth::OpenWeight,
            ActivationBinding::Opened,
        )
        .map_err(|e| format!("prove projection {i}: {e:?}"))?;
        let bytes = self.shapes[i]
            .encode(&proof)
            .ok_or_else(|| format!("encode projection {i}"))?;
        let size = u32::try_from(bytes.len()).map_err(|_| "projection exceeds frame length")?;
        out.write_all(&size.to_le_bytes())
            .and_then(|_| out.write_all(&bytes))
            .map_err(|e| e.to_string())
    }

    fn checkpoint(&self, i: usize) -> Result<WhirModelCheckpoint, String> {
        let packed = pack_stapled_weight(self.weights[i]).map_err(|e| e.to_string())?;
        // A field dot product must have a unique integer lift. Each scaled trit
        // contributes at most 511*|scale|, with 128 trits per group.
        let scales = packed
            .group_scales_i64()
            .ok_or("missing registered scales")?;
        for row in scales.chunks_exact(packed.cols() / 128) {
            let bound: u128 = row.iter().map(|s| s.unsigned_abs() as u128).sum();
            if bound * 128 * 511 > (P61 / 2) as u128 {
                return Err(format!("projection {i} exceeds centered field bounds"));
            }
        }
        WhirModelCheckpoint::new(vec![packed]).map_err(|e| format!("checkpoint {i}: {e:?}"))
    }

    fn read_projection(
        &self,
        i: usize,
        input: &mut impl Read,
        shared: &mut Option<WhirModelCheckpoint>,
    ) -> Result<Record, String> {
        let proof = self.shapes[i]
            .read_frame(input)
            .map_err(|e| format!("read projection {i}: {e}"))?;
        // The runner advances all archives in projection order on the same
        // immutable model. Only preparation is common. Every evaluation is
        // still checked at this proof's own transcript challenge.
        let buyer = match shared {
            Some(checkpoint) => checkpoint,
            None => shared.insert(self.checkpoint(i)?),
        };
        verify_batched_prefill_four_russians_open_weight(&mut self.transcript(i), &proof, buyer)
            .map_err(|e| format!("verify projection {i}: {e:?}"))?;
        let ActivationOpening::Opened { mut x, mut y } = proof.activations else {
            return Err("missing activation openings".into());
        };
        Ok(Record {
            x: x.pop().ok_or("missing X")?,
            y: y.pop().ok_or("missing Y")?,
        })
    }

    fn advance(
        &self,
        i: usize,
        ports: &[Port],
        mode: &mut Mode<'_>,
        shared: &mut Option<WhirModelCheckpoint>,
    ) -> Result<(), String> {
        let w = self.weights[i];
        let rows = if i == HEAD {
            self.prompts.len()
        } else {
            self.total
        };
        let mut inputs = Vec::with_capacity(rows * w.k);
        for port in ports {
            let input = port
                .input
                .recv()
                .map_err(|_| format!("forward stopped before projection {i}"))?;
            inputs.extend(input);
        }
        let outputs = match mode {
            Mode::Produce(writer) => {
                let packed = pack_stapled_weight(w).map_err(|e| e.to_string())?;
                // Absmax and dequantization operate on each row.
                // Every request therefore retains its own row scales.
                let p = stapled_projection(&packed, w, &inputs, rows, BITS)
                    .map_err(|e| e.to_string())?;
                if p.y_i128
                    .iter()
                    .any(|&v| i128::from(fp_to_centered_i64(fp_from_i128(v))) != v)
                {
                    return Err("projection exceeds centered field range".into());
                }
                let record = Record {
                    x: p.x_i64.into_iter().map(fp_from_i64).collect(),
                    y: p.y_i128.into_iter().map(fp_from_i128).collect(),
                };
                self.write_projection(i, packed, &record, *writer)?;
                p.proved_out
            }
            Mode::Replay(reader) => {
                let record = self.read_projection(i, reader, shared)?;
                let qa = quantize_activations_absmax(&inputs, rows, w.k, BITS)
                    .map_err(|e| e.to_string())?;
                if !record
                    .x
                    .iter()
                    .copied()
                    .eq(qa.data.iter().map(|&v| fp_from_i64(i64::from(v))))
                {
                    return Err(format!("derived input mismatch at projection {i}"));
                }
                let y: Vec<i128> = record
                    .y
                    .iter()
                    .map(|&v| i128::from(fp_to_centered_i64(v)))
                    .collect();
                stapled_dequantize_proved_output(&y, &qa.act_scales, rows, w.n, true).0
            }
        };
        if outputs.len() != rows * w.n {
            return Err("wrong projection output size".into());
        }
        let mut cursor = 0;
        for (port, prompt) in ports.iter().zip(self.prompts) {
            let n = if i == HEAD { 1 } else { prompt.len() };
            let end = cursor + n * w.n;
            port.output
                .send(outputs[cursor..end].to_vec())
                .map_err(|_| format!("forward stopped during projection {i}"))?;
            cursor = end;
        }

        Ok(())
    }
}

/// Drive one portable forward per sequence. A zero-capacity channel
/// suspends it exactly at its next matrix. The coordinator owns at most
/// one packed matrix and one proof frame, even for unrelated archives.
/// Dropping all ports on error releases every suspended forward.
fn run(
    model: &PaidModel,
    requests: &[&[Vec<u32>]],
    modes: &mut [Mode<'_>],
) -> Result<Vec<Vec<Outcome>>, String> {
    if !(1..=4).contains(&requests.len()) || requests.len() != modes.len() {
        return Err("expected one through four matching archives and prompt sets".into());
    }
    let profiles = requests
        .iter()
        .map(|p| Profile::new(model, p))
        .collect::<Result<Vec<_>, _>>()?;
    std::thread::scope(|scope| {
        let mut groups = Vec::with_capacity(profiles.len());
        for profile in &profiles {
            let mut ports = Vec::with_capacity(profile.prompts.len());
            let mut jobs = Vec::with_capacity(profile.prompts.len());
            for prompt in profile.prompts {
                let (x, input) = std::sync::mpsc::sync_channel(0);
                let (output, y) = std::sync::mpsc::sync_channel(0);
                ports.push(Port { input, output });
                let backend = Backend {
                    weights: &profile.weights,
                    rows: prompt.len(),
                    index: 0,
                    x,
                    y,
                };
                jobs.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || execute(profile.model, prompt, backend))
                        .map_err(|e| e.to_string())?,
                );
            }
            groups.push((ports, jobs));
        }
        for i in 0..COUNT {
            let mut shared = None;
            for (j, (ports, _)) in groups.iter().enumerate() {
                profiles[j]
                    .advance(i, ports, &mut modes[j], &mut shared)
                    .map_err(|e| format!("archive {}: {e}", j + 1))?;
            }
        }
        groups
            .into_iter()
            .map(|(ports, jobs)| {
                drop(ports);
                jobs.into_iter()
                    .map(|job| job.join().map_err(|_| "prefill worker failed")?)
                    .collect()
            })
            .collect()
    })
}

struct Record {
    x: Vec<Fp>,
    y: Vec<Fp>,
}
enum Mode<'a> {
    Produce(&'a mut dyn Write),
    Replay(&'a mut dyn Read),
}
struct Port {
    input: std::sync::mpsc::Receiver<Vec<f32>>,
    output: std::sync::mpsc::SyncSender<Vec<f32>>,
}
struct Backend<'a> {
    weights: &'a [&'a BonsaiPtq1Weight],
    rows: usize,
    index: usize,
    x: std::sync::mpsc::SyncSender<Vec<f32>>,
    y: std::sync::mpsc::Receiver<Vec<f32>>,
}
impl BonsaiProjectionBackend for Backend<'_> {
    fn prepare_weight(&mut self, w: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        require_stapled_ptq1(w)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats {
            projections: self.index,
            ..Default::default()
        }
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.index;
        let expected = if i == HEAD { 1 } else { self.rows };
        if self.weights.get(i).map(|q| q.name.as_str()) != Some(w.name.as_str())
            || rows != expected
            || x.len() != rows * w.k
        {
            return Err(engine_err(format!("projection schedule mismatch at {i}")));
        }
        self.x
            .send(x.to_vec())
            .map_err(|_| engine_err("audit input closed"))?;
        let out = self
            .y
            .recv()
            .map_err(|_| engine_err("audit output closed"))?;
        self.index += 1;
        Ok(out)
    }
}
fn execute(
    model: &BonsaiGgufModel,
    prompt: &[u32],
    mut backend: Backend<'_>,
) -> Result<Outcome, String> {
    // This prefill has no later decode. Release each layer's KV or
    // recurrence state at its last row, before touching the next layer.
    let mut transcript = activation_transcript(prompt);
    let mut x = model.embed(prompt).map_err(|e| e.to_string())?;
    hash_f32_row(&mut transcript, &x);
    for index in 0..model.layers.len() {
        let mut layer = BonsaiLayerReplay::new(model, index, config().chunk_buf_config())
            .map_err(|e| e.to_string())?;
        x = layer.advance(&mut backend, &x).map_err(|e| e.to_string())?;
        hash_f32_row(&mut transcript, &x);
    }
    let last = &x[(prompt.len() - 1) * model.config.hidden_size..];
    let logits = model
        .lm_head_rows(&mut backend, last, 1, &model.output_norm, true, None)
        .map_err(|e| e.to_string())?;
    let activation_digest = transcript.finalize().into();
    let logit_digest = verifiable_logit_digest(&logits);
    if backend.index != COUNT
        || logits.len() != model.config.vocab_size
        || logits.iter().any(|v| !v.is_finite())
    {
        return Err("unexpected projection count or logits".into());
    }
    Ok(Outcome {
        activation_digest,
        logit_digest,
        argmax: argmax_f32(&logits),
    })
}

/// Stream one joint prefill trace. An error can leave complete frames or
/// part of a frame in the writer. Stage output privately, discard it on
/// error and publish only after success, as market-node audit-prove does.
pub fn prove(
    model: &PaidModel,
    prompts: &[Vec<u32>],
    mut out: impl Write,
) -> Result<Vec<Outcome>, String> {
    let mut result = run(model, &[prompts], &mut [Mode::Produce(&mut out)])?;
    out.flush().map_err(|e| e.to_string())?;
    Ok(result.remove(0))
}

/// Replay every transition without recomputing the matrix products.
/// No result is released until every sequence completes and EOF is exact.
pub fn verify(
    model: &PaidModel,
    prompts: &[Vec<u32>],
    mut input: impl Read,
) -> Result<Vec<Outcome>, String> {
    Ok(verify_many(model, &[prompts], std::slice::from_mut(&mut input))?.remove(0))
}

/// Verify up to four independent archives against one registration. Each
/// request list belongs to the input at the same index. No partial result
/// is returned if a single frame or end of stream fails to verify.
pub fn verify_many(
    model: &PaidModel,
    prompts: &[&[Vec<u32>]],
    inputs: &mut [impl Read],
) -> Result<Vec<Vec<Outcome>>, String> {
    if !(1..=4).contains(&inputs.len()) || inputs.len() != prompts.len() {
        return Err("expected one through four matching archives and prompt sets".into());
    }
    let mut modes: Vec<_> = inputs.iter_mut().map(|r| Mode::Replay(r)).collect();
    let results = run(model, prompts, &mut modes)?;
    for (j, input) in inputs.iter_mut().enumerate() {
        let mut extra = Vec::new();
        input
            .take(1)
            .read_to_end(&mut extra)
            .map_err(|e| e.to_string())?;
        if !extra.is_empty() {
            return Err(format!("archive {}: trailing open-weight data", j + 1));
        }
    }
    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_weight_prompt_limits() {
        assert_eq!(
            validate(&[vec![1], vec![2, 3, 4], vec![4, 5], vec![2, 1]], 6),
            Ok(8)
        );
        for bad in [
            vec![],
            vec![vec![]],
            vec![vec![0]; 5],
            vec![vec![1; 7], vec![2, 3]],
            vec![vec![6]],
        ] {
            assert!(validate(&bad, 6).is_err());
        }
    }

    #[test]
    #[ignore = "requires the authenticated DREGG_BONSAI_2B_GGUF"]
    fn open_weight_valid_product_wrong_input() {
        dark_3pc_core::par::set_num_threads(2);
        let path = std::path::PathBuf::from(std::env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
        let model = PaidModel::load(&path).unwrap();
        for prompts in [
            vec![vec![760, 314]],
            vec![vec![760], vec![314, 760], vec![760, 279, 314, 279]],
        ] {
            let profile = Profile::new(&model, &prompts).unwrap();
            let w = profile.weights[0];
            // A real, correct zero product under the requested transcript is
            // still unrelated to this prompt's first rotated activation.
            let wrong = Record {
                x: vec![fp_from_i64(0); profile.total * w.k],
                y: vec![fp_from_i64(0); profile.total * w.n],
            };
            let mut bytes = Vec::new();
            profile
                .write_projection(0, pack_stapled_weight(w).unwrap(), &wrong, &mut bytes)
                .unwrap();
            profile
                .read_projection(0, &mut bytes.as_slice(), &mut None)
                .unwrap();
            let err = verify(&model, &prompts, bytes.as_slice()).unwrap_err();
            assert!(
                err.contains("derived input mismatch at projection 0"),
                "{err}"
            );
        }
    }
}
