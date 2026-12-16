//! One trusted local auditor of consenting requests. Opened activations are
//! visible across a cohort. A changed cohort needs a fresh proof. No voucher,
//! recovery authority or claim of cross-user privacy follows from this test.
use crate::bonsai_engine::meter::open_weight_wire::Shape;

use super::*;
use bonsai_model::four_russians_sumcheck::Fp;
use std::{
    io::{Read, Seek, Write},
    process::Command,
    sync::Arc,
};

const PROMPTS: [[u32; 2]; 4] = [[760, 314], [314, 760], [760, 279], [279, 314]];
const COUNT: usize = 97;

// Store one contiguous X and Y per projection in actual request order.
// No padding between jobs, no cross-request KV state, no rerounding.
#[derive(Default)]
struct Rows {
    t: usize,
    x: Vec<Fp>,
    y: Vec<Fp>,
}

struct Capture<'a> {
    order: &'a [&'a BonsaiPtq1Weight],
    cache: &'a SharedStapledWeightCache,
    records: &'a mut [Rows],
    index: usize,
    request: usize,
    bits: u8,
}

impl BonsaiProjectionBackend for Capture<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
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
        t: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        assert_eq!(self.order[self.index].name, w.name);
        assert_eq!(t, if self.index == COUNT - 1 { 1 } else { 2 });
        let p = stapled_projection(&self.cache[&w.name].0, w, x, t, self.bits)?;
        let record = &mut self.records[self.index];
        if self.request == 0 {
            record.t = t;
            record.x.reserve_exact(PROMPTS.len() * t * w.k);
            record.y.reserve_exact(PROMPTS.len() * t * w.n);
        }
        assert_eq!(record.t, t);
        assert_eq!(record.x.len(), self.request * t * w.k);
        assert_eq!(record.y.len(), self.request * t * w.n);
        record.x.extend(p.x_i64.into_iter().map(fp_from_i64));
        record.y.extend(p.y_i128.into_iter().map(fp_from_i128));
        self.index += 1;
        Ok(p.proved_out)
    }
}

#[derive(Default, Clone, Copy)]
struct Timing {
    prove: u128,
    verify: u128,
    bytes: usize,
    claims: usize,
    raw_xy: usize,
    packed_xy: usize,
    wire_bytes: usize,
    encode_us: u128,
    decode_us: u128,
}

fn context(
    index: usize,
    w: &BonsaiPtq1Weight,
    ids: &[usize],
    rows: usize,
) -> FourRussiansTranscript {
    let mut tr = transcript(index, w);
    tr.absorb_u64(b"cohort-size", ids.len() as u64);
    for &id in ids {
        tr.absorb_u64(b"request", id as u64);
        tr.absorb_u64(b"rows", rows as u64);
        for token in PROMPTS[id] {
            tr.absorb_u64(b"token", token as u64);
        }
    }
    tr
}

struct Pair<'a> {
    index: usize,
    w: &'a BonsaiPtq1Weight,
    rows: Rows,
    prover: WhirModelCheckpoint,
    buyer: WhirModelCheckpoint,
    stream: &'a File,
}

impl Pair<'_> {
    fn run(&self, ids: &[usize], stacked: bool, totals: &mut Timing) {
        // IDs are contiguous in this experiment. A stacked claim is exactly
        // the concatenation of the original integer matrices.
        assert!(!ids.is_empty() && ids.windows(2).all(|p| p[1] == p[0] + 1));
        let t = self.rows.t;
        let width = if stacked { ids.len() } else { 1 };
        let parts: Vec<_> = ids
            .chunks_exact(width)
            .map(|chunk| {
                let start = chunk[0] * t;
                let end = start + width * t;
                PrefillProjection {
                    matrix_idx: 0,
                    t_tok: width * t,
                    x: &self.rows.x[start * self.w.k..end * self.w.k],
                    y: &self.rows.y[start * self.w.n..end * self.w.n],
                }
            })
            .collect();
        let mut pt = context(self.index, self.w, ids, t);
        let mut vt = pt.clone();
        let clock = Instant::now();
        let original = prove_batched_prefill_four_russians_whir(
            &mut pt,
            &self.prover,
            &parts,
            WeightAuth::OpenWeight,
            ActivationBinding::Opened,
        )
        .unwrap();
        totals.prove += clock.elapsed().as_micros();
        totals.bytes += original.proof_bytes();
        totals.claims += parts.len();
        // Only the proof decoded from this complete frame reaches verification.
        let shape = Shape::new(parts.len(), width * t, self.w.k, self.w.n).unwrap();
        let clock = Instant::now();
        let frame = shape.encode(&original).unwrap();
        totals.encode_us += clock.elapsed().as_micros();
        if stacked && ids.len() == 4 {
            let mut stream = self.stream;
            stream
                .write_all(&u32::try_from(frame.len()).unwrap().to_le_bytes())
                .unwrap();
            stream.write_all(&frame).unwrap();
        }
        let clock = Instant::now();
        let mut proof = shape.decode(&frame).unwrap();
        totals.decode_us += clock.elapsed().as_micros();
        assert!(proof == original);
        drop(original);
        assert!(shape.encode(&proof).unwrap() == frame);
        totals.raw_xy += shape.raw_xy_bytes();
        totals.packed_xy += frame.len() - shape.prefix_bytes();
        totals.wire_bytes += frame.len();
        drop(frame);
        let clock = Instant::now();
        assert_eq!(proof.projections.len(), parts.len());
        let ActivationOpening::Opened { x, y } = &proof.activations else {
            panic!("missing openings")
        };
        assert_eq!((x.len(), y.len()), (parts.len(), parts.len()));
        for (j, p) in parts.iter().enumerate() {
            assert_eq!(proof.projections[j].matrix_idx, 0);
            assert_eq!(proof.projections[j].t_tok, p.t_tok);
            assert!(p.x == x[j] && p.y == y[j]);
        }
        verify_batched_prefill_four_russians_open_weight(&mut vt, &proof, &self.buyer).unwrap();
        totals.verify += clock.elapsed().as_micros();
        assert_eq!(pt.digest(), vt.digest());
        assert_eq!(proof.weight_opening_bytes(), 0);
        if stacked && ids.len() == 4 {
            // These checks are excluded from timing. A dropped request cannot
            // be removed or permuted under an already issued proof.
            for bad in [&ids[..3], &[1, 0, 2, 3][..]] {
                let mut wrong = context(self.index, self.w, bad, t);
                assert!(verify_batched_prefill_four_russians_open_weight(
                    &mut wrong,
                    &proof,
                    &self.buyer
                )
                .is_err());
            }
            // These are validly encoded frames. The independent checkpoint
            // and sumcheck verifier must reject their altered contents.
            if self.index == 0 {
                for change_binding in [true, false] {
                    let mut altered = proof.clone();
                    if change_binding {
                        altered.weight_binding[0] ^= 1;
                    } else {
                        let q = &mut altered.projections[0].round_polys[0].0;
                        *q = *q + B61Ext5::ONE;
                    }
                    let bad = shape.decode(&shape.encode(&altered).unwrap()).unwrap();
                    let mut vt = context(self.index, self.w, ids, t);
                    assert!(verify_batched_prefill_four_russians_open_weight(
                        &mut vt,
                        &bad,
                        &self.buyer
                    )
                    .is_err());
                }
            }
            // Same size, one changed job output.
            let ActivationOpening::Opened { y, .. } = &mut proof.activations else {
                unreachable!()
            };
            y[0][2 * t * self.w.n] = y[0][2 * t * self.w.n] + fp_from_i64(1);
            let mut vt = context(self.index, self.w, ids, t);
            assert!(
                verify_batched_prefill_four_russians_open_weight(&mut vt, &proof, &self.buyer)
                    .is_err()
            );
        }
    }
}

#[test]
#[ignore = "requires pinned 2B GGUF and checked worker rows"]
fn registered_shared_auditor_cohort() {
    dark_3pc_core::par::set_num_threads(2);
    let file = File::open(env::var_os("DREGG_OPEN_CACHE").unwrap()).unwrap();
    let path = PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let model = PaidModel::load(&path).unwrap().into_weights();
    let order = model.worker_weights(false, true);
    assert_eq!(order.len(), COUNT);
    let clock = Instant::now();
    let (cache, rebuilt) =
        super::super::weight_cache::load_or_build(&order, REGISTERED, Ok(file)).unwrap();
    assert!(!rebuilt);
    eprintln!("cohort restore_us={}", clock.elapsed().as_micros());
    let cfg = config();
    assert_eq!(cfg.act_bits, 10);
    let mut records: Vec<_> = (0..COUNT).map(|_| Rows::default()).collect();
    let retained: usize = order
        .iter()
        .enumerate()
        .map(|(i, w)| {
            let t = if i == COUNT - 1 { 1 } else { 2 };
            PROMPTS.len() * t * (w.k + w.n) * std::mem::size_of::<Fp>()
        })
        .sum();
    assert!(retained <= 64 << 20);
    for (request, prompt) in PROMPTS.iter().enumerate() {
        let mut capture = Capture {
            order: &order,
            cache: &cache,
            records: &mut records,
            index: 0,
            request,
            bits: cfg.act_bits,
        };
        let clock = Instant::now();
        let mut state = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
        let (_, logits, _, digest) = forward_tokens_verifiable(
            &model,
            &mut capture,
            &mut state,
            prompt,
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )
        .unwrap();
        assert_eq!(capture.index, COUNT);
        assert_eq!(logits.len(), model.config.vocab_size);
        eprintln!(
            "cohort capture request={request} elapsed_us={} digest={digest:02x?}",
            clock.elapsed().as_micros()
        );
    }

    // Consume each checked worker matrix once, moving the weight rather
    // than cloning it. Drop both checkpoints before preparing the next pair.
    let mut packed = Arc::try_unwrap(cache).ok().expect("exclusive worker cache");
    let mut buyer_setup = 0u128;
    let mut prover_setup = 0u128;
    let mut stream = tempfile::tempfile().unwrap();
    let mut costs = [[Timing::default(); 3]; 3];
    for (i, (w, rows)) in order.into_iter().zip(records).enumerate() {
        let (packed_w, _) = packed.remove(&w.name).unwrap();
        let clock = Instant::now();
        let prover = WhirModelCheckpoint::new(vec![Arc::try_unwrap(packed_w).unwrap()]).unwrap();
        prover_setup += clock.elapsed().as_micros();
        let clock = Instant::now();
        let buyer = WhirModelCheckpoint::new(vec![pack_stapled_weight(w).unwrap()]).unwrap();
        buyer_setup += clock.elapsed().as_micros();
        assert_eq!(buyer.open_weight_digest(), prover.open_weight_digest());
        let pair = Pair {
            stream: &stream,
            index: i,
            w,
            rows,
            prover,
            buyer,
        };
        for (j, k) in [1usize, 2, 4].into_iter().enumerate() {
            let ids = &[0, 1, 2, 3][..k];
            // Rotate method order across weights. K=1 has one distinct case.
            for off in 0..if k == 1 { 1 } else { 3 } {
                let mode = if k == 1 { 0 } else { (i + off) % 3 };
                let total = &mut costs[j][mode];
                if mode == 0 {
                    for id in ids {
                        pair.run(std::slice::from_ref(id), false, total);
                    }
                } else {
                    pair.run(ids, mode == 2, total);
                }
            }
        }
    }
    assert!(packed.is_empty());
    // A new process receives just framed proofs and a path to the pinned
    // model. It has no producer cache, packed matrices or proof objects.
    assert_eq!(
        stream.metadata().unwrap().len() as usize,
        costs[2][2].wire_bytes + COUNT * 4
    );
    stream.rewind().unwrap();
    let replay = |file: File| {
        Command::new(env::current_exe().unwrap())
            .env_clear()
            .env(
                "DREGG_BONSAI_2B_GGUF",
                env::var_os("DREGG_BONSAI_2B_GGUF").unwrap(),
            )
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .args([
                "cohort_cold_replay",
                "--ignored",
                "--nocapture",
                "--test-threads=1",
            ])
            .stdin(file)
            .output()
            .unwrap()
    };
    let output = replay(stream.try_clone().unwrap());
    let diagnostics = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && diagnostics.contains("cold verified 97"),
        "{diagnostics}"
    );
    eprintln!("{diagnostics}");
    // Same framing and shape, different binding. Require a fresh process
    // to actually reject in verification, not just fail on missing stdin.
    let offset = std::io::SeekFrom::Start(4 + 20);
    stream.seek(offset).unwrap();
    let mut binding_byte = [0u8];
    stream.read_exact(&mut binding_byte).unwrap();
    stream.seek(offset).unwrap();
    stream.write_all(&[binding_byte[0] ^ 1]).unwrap();
    stream.rewind().unwrap();
    let wrong = replay(stream);
    let refusal = String::from_utf8_lossy(&wrong.stderr);
    assert!(
        !wrong.status.success() && refusal.contains("cold proof refused at 0"),
        "{refusal}"
    );
    eprintln!("cold reader refused changed weight binding on first complete frame");
    eprintln!("cohort retained_xy_bytes={retained} prover_setup_us={prover_setup} buyer_setup_us={buyer_setup}");
    for (j, k) in [1usize, 2, 4].into_iter().enumerate() {
        for (m, mode) in ["single", "list", "stack"].into_iter().enumerate() {
            if k == 1 && m > 0 {
                continue;
            }
            let c = costs[j][m];
            assert_eq!(c.claims, COUNT * if m == 2 { 1 } else { k });
            let rps = 1e6 * k as f64 / c.verify as f64;
            let cold = (buyer_setup + c.verify) / k as u128;
            assert!(c.wire_bytes < c.bytes);
            let decode_verify_rps = 1e6 * k as f64 / (c.verify + c.decode_us) as f64;
            eprintln!("cohort_codec k={k} mode={mode} raw_xy_bytes={} packed_xy_bytes={} wire_bytes={} encode_us={} decode_us={} decode_verify_rps={decode_verify_rps:.3}",
                c.raw_xy, c.packed_xy, c.wire_bytes, c.encode_us, c.decode_us);
            eprintln!("cohort k={k} mode={mode} claims={} prove_us={} verify_us={} bytes={} warm_verify_requests_per_s={rps:.3} amortized_buyer_setup_plus_verify_us={cold}",c.claims,c.prove,c.verify,c.bytes);
        }
    }
}

/// Projection-only audit. The fixed inputs select transcript contexts.
/// This does not establish a complete inference chain or authorize payment.
#[test]
#[ignore = "requires 97 framed proofs on stdin from registered_shared_auditor_cohort"]
fn cohort_cold_replay() {
    dark_3pc_core::par::set_num_threads(2);
    let clock = Instant::now();
    let model = PaidModel::load(&PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").unwrap()))
        .unwrap()
        .into_weights();
    let order = model.worker_weights(false, true);
    assert_eq!(order.len(), COUNT);
    let mut input = std::io::stdin().lock();
    let mut read_us = 0;
    let mut verify_us = 0;
    for (i, w) in order.into_iter().enumerate() {
        let rows = if i == COUNT - 1 { 1 } else { 2 };
        let shape = Shape::new(1, rows * 4, w.k, w.n).unwrap();
        let read = Instant::now();
        let proof = shape.read_frame(&mut input).unwrap();
        read_us += read.elapsed().as_micros();
        let buyer = WhirModelCheckpoint::new(vec![pack_stapled_weight(w).unwrap()]).unwrap();
        let mut vt = context(i, w, &[0, 1, 2, 3], rows);
        let check = Instant::now();
        assert!(
            verify_batched_prefill_four_russians_open_weight(&mut vt, &proof, &buyer).is_ok(),
            "cold proof refused at {i}"
        );
        verify_us += check.elapsed().as_micros();
    }
    assert_eq!(input.read(&mut [0]).unwrap(), 0);
    eprintln!(
        "cold verified {COUNT} full frames read_us={read_us} verify_us={verify_us} total_us={}",
        clock.elapsed().as_micros()
    );
}
