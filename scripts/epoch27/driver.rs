// Local research driver. The pipe joins two halves of the buyer process.
// Plaintext never belongs on a worker transport.
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::{
    io::{BufReader, BufWriter, Read, Write},
    path::Path,
    process::{ChildStdin, ChildStdout, Command, Stdio},
    time::{Duration, Instant},
};
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
struct Pipe {
    tx: BufWriter<ChildStdin>,
    rx: BufReader<ChildStdout>,
}
struct Run {
    names: Vec<String>,
    calls: usize,
    audit: bool,
    checked: Duration,
    remote: Duration,
    pipe: Option<Pipe>,
}
impl BonsaiProjectionBackend for Run {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let index = self.calls % 256;
        assert_eq!(w.name, self.names[index]);
        assert_eq!(x.len(), rows * w.k);
        self.calls += 1;
        let Some(Pipe { tx, rx }) = &mut self.pipe else {
            return w.apply_col_quant_rows(x, rows, MODE, 10);
        };
        let start = Instant::now();
        for n in [index, rows, w.k, w.n] {
            tx.write_all(&(n as u32).to_le_bytes())?;
        }
        for v in x {
            tx.write_all(&v.to_le_bytes())?;
        }
        tx.flush()?;
        let mut bytes = vec![0; 4 * rows * w.n];
        rx.read_exact(&mut bytes)?;
        let result: Vec<_> = bytes
            .chunks_exact(4)
            .map(|b| f32::from_le_bytes(b.try_into().unwrap()))
            .collect();
        self.remote += start.elapsed();
        if self.audit {
            let start = Instant::now();
            let expected = w.apply_col_quant_rows(x, rows, MODE, 10)?;
            assert!(
                result
                    .iter()
                    .map(|v| v.to_bits())
                    .eq(expected.iter().map(|v| v.to_bits())),
                "{} failed",
                w.name
            );
            self.checked += start.elapsed();
        }
        if index == 255 {
            eprintln!(
                "driver projections={} rows={rows} rpc={:.4} audit={:.4}",
                self.calls,
                self.remote.as_secs_f64(),
                self.checked.as_secs_f64()
            );
        }
        Ok(result)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let path = Path::new(&args[1]);
    let now = Instant::now();
    let model = BonsaiGgufModel::load(path, true)?;
    let names: Vec<_> = model
        .worker_weights(false, false)
        .iter()
        .map(|w| w.name.clone())
        .collect();
    assert_eq!(
        (
            model.config.num_layers,
            model.config.hidden_size,
            names.len()
        ),
        (64, 5120, 256)
    );
    eprintln!(
        "loaded {:?} {:.3}s",
        model.config.name,
        now.elapsed().as_secs_f64()
    );
    if args[2] == "index" {
        use dreggference_node::gguf_import::{GgufHeader, GGML_TYPE_PTQ1_0};
        let header = GgufHeader::read(&mut BufReader::new(std::fs::File::open(path)?))?;
        for w in model.worker_weights(false, false) {
            let mut n = 0;
            print!("{}", w.k);
            for name in w.name.split('+') {
                let t = header.find_tensor(name).ok_or("missing projection")?;
                assert_eq!(
                    (t.dims.len(), t.dims[0], t.ggml_type),
                    (2, w.k as u64, GGML_TYPE_PTQ1_0)
                );
                n += t.dims[1];
                print!(
                    " {} {}",
                    header.data_start.checked_add(t.offset).unwrap(),
                    t.dims[1]
                );
            }
            assert_eq!(n, w.n as u64);
            println!();
        }
        return Ok(());
    }
    // A fixed workload keeps all compared arms on the same nine rows.
    let prompt = [760, 6511, 314, 9338, 369];
    let steps = 5;
    let compare = args[3] == "paired";
    if compare {
        assert!(
            args[2] == "france"
                && args.len() == 6
                && args[5] == "paired"
                && std::env::var_os("AUDIT").is_none()
        );
    } else {
        assert_eq!(&args[2..4], ["france", "5"]);
    }
    let mut child = if args.len() > 4 {
        let mut c = Command::new(&args[4])
            .arg(path)
            .args(&args[5..])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut b = [0; 8];
        c.stdout.as_mut().unwrap().read_exact(&mut b)?;
        assert_eq!(&b, b"EPOCH027");
        Some(c)
    } else {
        None
    };
    let mut run = Run {
        names,
        calls: 0,
        audit: std::env::var_os("AUDIT").is_some(),
        remote: Duration::ZERO,
        checked: Duration::ZERO,
        pipe: child.as_mut().map(|c| Pipe {
            tx: BufWriter::new(c.stdin.take().unwrap()),
            rx: BufReader::new(c.stdout.take().unwrap()),
        }),
    };
    if compare {
        paired(&model, &mut run)?;
        drop(run.pipe);
        assert!(child.unwrap().wait()?.success());
        return Ok(());
    }
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let now = Instant::now();
    let r = generate_sampled_verifiable(
        &model,
        &mut run,
        &prompt,
        steps,
        &cfg,
        Some((MODE, 10)),
        VerifiableTokenMode::ChunkBuf,
        [0; 32],
        0,
    )?;
    let total = now.elapsed();
    assert_eq!(run.calls, 256 * steps);
    let digest = r.transcript.verify()?;
    drop(run.pipe);
    if let Some(mut child) = child {
        assert!(child.wait()?.success());
    }
    println!(
        "steps_ms {:?}",
        r.generation
            .steps
            .iter()
            .map(|s| s.wall_ms)
            .collect::<Vec<_>>()
    );
    println!(
        "generation={:.3} audit={:.3} calls={} tokens={:?} text={:?}",
        total.as_secs_f64(),
        run.checked.as_secs_f64(),
        run.calls,
        r.generation.generated_tokens,
        r.generation.text
    );
    println!(
        "transcript {}",
        digest
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    );
    Ok(())
}

include!("matched.rs");

// Measure inference after loading the release and hashing its plan once.
// Both paths use the same portable arithmetic and the same output digests.
fn paired(model: &BonsaiGgufModel, run: &mut Run) -> Result<(), Box<dyn std::error::Error>> {
    let prompt = [760, 6511, 314, 9338, 369];
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let chunk = cfg.try_chunk_buf_config()?;
    let mode = VerifiableTokenMode::ChunkBuf;
    let t = Instant::now();
    let pin = model.verifiable_model_plan_digest(mode, chunk, 10, (MODE, 10));
    eprintln!("pin_s={:.6}", t.elapsed().as_secs_f64());
    let expected = "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691";
    for (trial, checking) in MATCHED.into_iter().enumerate() {
        let start = Instant::now();
        let mut state = BonsaiModelState::new_for_model(model, chunk);
        let mut transcript = VerifiablePassTranscript::new(pin, None, 0);
        let mut ids = prompt.to_vec();
        let mut tokens = vec![];
        let mut times = vec![];
        let before = run.remote;
        for _ in 0..5 {
            let tick = Instant::now();
            let pos = state.pos;
            let (_, logits, a, l) = forward_tokens_verifiable(
                model,
                run,
                &mut state,
                &ids,
                mode,
                false,
                Some((MODE, 10)),
            )?;
            let next = argmax_f32(&logits);
            transcript.push_pass(pos as u64, *ids.last().unwrap(), a, l, next);
            ids = vec![next];
            tokens.push(next);
            times.push(tick.elapsed().as_secs_f64() * 1000.);
        }
        let elapsed = start.elapsed().as_secs_f64() * 1000.;
        let digest = transcript
            .verify()?
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();
        assert_eq!(digest, expected);
        assert_eq!(state.total_gdn_wraps(), 0);
        assert_eq!(run.calls, 1280 * (trial + 1));
        println!("trial={trial} checks={checking} elapsed_ms={elapsed:.3} rpc_ms={:.3} steps_ms={times:?} tokens={tokens:?} transcript={digest}",(run.remote-before).as_secs_f64()*1000.);
    }
    Ok(())
}
