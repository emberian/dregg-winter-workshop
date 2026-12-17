//! Loopback only. Fixture identities. Funded Pool5 or standalone test tab.
//! Replay a completed purchase using private_step verify PATH PINFILE.
//! No prompt RPC.
//! See docs/notes/compute-log.md for setup, modes and disclosure.
//! Compare portable pass digests to an independent local execution. Only
//! the packed checks gate per-query payment. No token proof goes on wire.
#[path = "private_step/adjoint.rs"]
mod adjoint;
#[path = "private_step/delivery.rs"]
mod delivery;
#[path = "../src/market/private_prompt.rs"]
#[allow(dead_code)]
mod private_prompt;

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::{
    bonsai_engine::*,
    channel::{PqTabPayer, PqTabTerms},
    dpw_packed_gpu::*,
    gguf_import::ScaleQuantMode,
    inference::InferenceError,
    paid_service::{config, PaidModel},
    receipt_pq::ReceiptPqKey,
};
use dreggference_wire::tab_voucher::DEFAULT_MAX_STEP_TICKS;
use solana_address::Address;
use std::{
    env, fs,
    path::PathBuf,
    process::{Child, Command},
    time::{Duration, Instant},
};

// Format each short line before writing so worker and controller messages
// cannot interleave with individual fields in a shared stderr pipe.
macro_rules! report {
    ($($arg:tt)*) => {{
        use std::io::Write;
        let mut line = format!($($arg)*);
        line.push('\n');
        std::io::stderr().lock().write_all(line.as_bytes())?;
    }}
}
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
const GROUP: usize = 24;
const DECODE: usize = 4 * GROUP;
const GATE: &str = "blk.0.ffn_gate.weight+blk.0.ffn_up.weight";
struct Worker(Child);
impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Scope {
    Gate,
    Decode,
    All,
}
impl Scope {
    fn includes(self, w: &BonsaiPtq1Weight) -> bool {
        self != Self::Gate || w.name == GATE
    }
}
// The SDK controller passes a live leaf and buyer opening over private stdin.
// No PayWord preimage is sent to the compute process.
struct Purchase {
    payer: dreggference_wire::pool5_payword::ShieldedPayWordPayer,
    native_key: Option<zeroize::Zeroizing<[u8; 32]>>,
    pool_scope: [u8; 32],
    group: Option<dreggference_node::paid_service::r1_group::Buyer>,
    recovering: Option<u32>,
    leaf: [u8; 32],
    mode: String,
    prefix: usize,
    replayed: usize,
    operator: u8,
}
impl Purchase {
    #[cfg(feature = "fault-injection")]
    fn interrupt(&self, at: &str, position: u32) -> std::io::Result<()> {
        if self.mode == "managed"
            && self.recovering.is_none()
            && env::var(at).ok().and_then(|s| s.parse().ok()) == Some(position)
        {
            eprintln!("R1 fault injection {at}={position}");
            // SAFETY: SIGKILL is directed only at the calling test process.
            unsafe {
                libc::raise(libc::SIGKILL);
            }
            return Err(std::io::Error::other("R1 interruption did not fire"));
        }
        Ok(())
    }

    fn open(mode: String) -> std::io::Result<Self> {
        use std::io::Read;
        let mut info = [[0u8; 32]; 6];
        for bytes in &mut info {
            std::io::stdin().read_exact(bytes)?;
        }
        let [seed, scope, leaf, worker, buyer, root] = info;
        let native_key = match env::var_os("DREGG_NATIVE_R1") {
            None => None,
            Some(v) if v == "2" && matches!(mode.as_str(), "managed" | "suffix") => {
                let mut key = zeroize::Zeroizing::new([0;32]);
                std::io::stdin().read_exact(key.as_mut())?;
                if *key == [0;32] || *key == seed {
                    return Err(std::io::Error::other("missing independent R1 owner key"));
                }
                Some(key)
            }
            _ => return Err(std::io::Error::other("expected managed native R1 funding")),
        };
        let recovering = match env::var_os("DREGG_R1_RECOVER") {
            None => None,
            Some(v) if mode == "managed" && native_key.is_some() => {
                let tick = v
                    .to_str()
                    .and_then(|s| s.parse::<u32>().ok())
                    .filter(|i| (1..=4).contains(i))
                    .ok_or_else(|| std::io::Error::other("invalid R1 recovery tick"))?;
                Some(tick)
            }
            _ => return Err(std::io::Error::other("invalid native R1 recovery")),
        };
        let [operator, capacity] = if mode == "suffix" {
            let mut award = [0; 2];
            std::io::stdin().read_exact(&mut award)?;
            if !matches!(award, [46 | 47, 1..=3]) {
                return Err(std::io::Error::other(
                    "invalid successor or remaining groups",
                ));
            }
            award
        } else {
            [46, 5]
        };
        let payer = dreggference_wire::pool5_payword::ShieldedPayWordPayer::new(
            seed,
            scope,
            u64::from(capacity),
            2,
            500,
            worker,
            buyer,
        )
        .unwrap();
        assert_eq!(payer.terms().pay_root, root);
        assert_ne!(leaf, [0; 32]);
        let prefix = if mode == "resume" {
            use dreggference_wire::pool5_payword::ShieldedPayWordVerifier;
            let dir = PathBuf::from(
                env::var_os("BUYER_OUTBOX")
                    .ok_or_else(|| std::io::Error::other("missing outbox"))?,
            );
            let mut v = ShieldedPayWordVerifier::new(*payer.terms(), scope, 5).unwrap();
            v.verify_wire_tick(&fs::read(dir.join("authorized"))?)
                .map_err(|_| std::io::Error::other("bad paid checkpoint"))?;
            assert_eq!(v.current_voucher().tick, 2);
            48
        } else if mode == "suffix" {
            // The controller checked the old checkpoint and reserved only
            // the remainder. This channel starts with zero vouchers.
            DECODE - usize::from(capacity) * GROUP
        } else {
            0
        };
        Ok(Self {
            payer,
            native_key,
            pool_scope: scope,
            group: None,
            recovering,
            leaf,
            mode,
            prefix,
            replayed: 0,
            operator,
        })
    }
    fn pay_after_delivery(&self) -> bool {
        matches!(self.mode.as_str(), "managed" | "suffix")
    }
    fn release(&mut self, completed: usize) -> std::io::Result<()> {
        use std::io::{Read, Write};
        if self.mode == "withhold"
            || (self.mode == "endwithhold" && completed == DECODE)
            || completed % GROUP != 0
        {
            return Ok(());
        }
        let tick = (completed / GROUP) as u32;
        assert!((1..=4).contains(&tick));
        if let Some(group) = &mut self.group {
            if self.recovering.is_none() {
                group.commit(tick).map_err(std::io::Error::other)?;
            } else if self.recovering != Some(tick) {
                return Err(std::io::Error::other("wrong recovery position"));
            }
            group.authorize(tick).map_err(std::io::Error::other)?;
        }
        #[cfg(feature = "fault-injection")]
        if self.group.is_some() {
            self.interrupt("DREGG_R1_CUT_BEFORE_ISSUE", tick)?;
        }
        let wire = self.payer.issue_tick(tick).unwrap().to_wire_bytes();
        let dir = PathBuf::from(
            env::var_os("BUYER_OUTBOX")
                .ok_or_else(|| std::io::Error::other("missing buyer outbox"))?,
        );
        let path = dir.join("authorized");
        if self.recovering.is_none() || !path.try_exists()? || fs::read(&path)? != wire {
            let mut f = tempfile::NamedTempFile::new_in(&dir)?;
            f.write_all(&wire)?;
            f.as_file().sync_all()?;
            f.persist(path)?;
        }
        fs::File::open(&dir)?.sync_all()?;
        #[cfg(feature = "fault-injection")]
        if self.group.is_some() {
            self.interrupt("DREGG_R1_CUT_AFTER_SYNC", tick)?;
        }
        if self.mode == "predelivery" && tick == 2 {
            std::process::exit(77);
        }
        for _ in 0..3 {
            std::io::stdout().write_all(&wire)?;
            std::io::stdout().flush()?;
            let mut ack = [0];
            if let Err(e) = std::io::stdin().read_exact(&mut ack) {
                if self.mode == "lost" && tick == 2 && e.kind() == std::io::ErrorKind::UnexpectedEof
                {
                    return Err(std::io::Error::other("lost second acknowledgement"));
                }
                return Err(e);
            }
            if ack[0] == tick as u8 {
                if self.recovering.is_none() {
                    if let Some(group) = &self.group {
                        group.advance().map_err(std::io::Error::other)?;
                    }
                }
                return Ok(());
            }
            if ack[0] != 0 {
                break;
            }
        }
        Err(std::io::Error::other("missing voucher acknowledgement"))
    }
}
#[path = "../src/market/private_decoder.rs"]
mod private_decoder;
use private_decoder::Decoder;

// The only backend that sees a prompt here has no worker connection.
// Start each encrypted pass with a private copy of the local recurrent
// state. The separate verify process still replays the complete input.
fn continue_once(
    model: &BonsaiGgufModel,
    prompt: &[u32],
    prefetched: &Decoder,
    prefill: BonsaiStepReport,
    run: &mut Run,
) -> Result<VerifiableGenerationResult, InferenceError> {
    let start = Instant::now();
    let mut branch = prefetched.clone();
    let [first] = branch.transcript.passes.as_slice() else {
        return Err(InferenceError::Gguf("expected one prefill pass".into()));
    };
    let input = [first.token_id];
    let logits = branch.step(model, run, &input)?;
    let transcript = branch.transcript;
    let tokens: Vec<_> = transcript.passes.iter().map(|p| p.token_id).collect();
    let stats = run.stats();
    let steps = vec![
        prefill,
        BonsaiStepReport {
            rows: 1,
            emitted: 1,
            wall_ms: start.elapsed().as_secs_f64() * 1e3,
            stats_after: stats,
        },
    ];
    let mut all = prompt.to_vec();
    all.extend_from_slice(&tokens);
    Ok(VerifiableGenerationResult {
        generation: BonsaiGenerationResult {
            prompt_tokens: prompt.to_vec(),
            generated_tokens: tokens,
            final_logits: logits,
            text: model.decode_tokens_lossy(&all),
            stats,
            steps,
        },
        token_proofs: transcript.passes.clone(),
        transcript,
    })
}

struct Run {
    purchase: Option<Purchase>,
    client: Option<DpwPackedGpuClient>,
    scope: Scope,
    remote_calls: usize,
    disconnected: bool,
    staged: bool,
    worker_setup_ms: f64,
    memo_hits: usize,
    memo_dir: Option<PathBuf>,
    audit: bool,
    audit_time: Duration,
}
impl BonsaiProjectionBackend for Run {
    fn prepare_weight(&mut self, w: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if let Some(c) = &mut self.client {
            if self.scope.includes(w) && c.registered_group_ids(&w.name).is_none() {
                let index = c.manifest_idx_for(&w.name);
                let summary = if let Some(dir) = &self.memo_dir {
                    let (summary, hit) = c.register_cached_ptq1(w, index, dir)?;
                    self.memo_hits += usize::from(hit);
                    summary
                } else {
                    c.register_packed_weight(w, u64::from(index), MODE)?
                };
                self.worker_setup_ms += summary.remote_setup_ms;
            }
        }
        Ok(())
    }
    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        if let Some(c) = &mut self.client {
            if self.scope == Scope::Decode {
                if rows != 1 || self.staged {
                    return Err(InferenceError::Gguf(
                        "expected one encrypted continuation step".into(),
                    ));
                }
                self.staged = true;
            }
            let t = Instant::now();
            c.begin_step(rows)?;
            report!("stage rows={rows} {:?}", t.elapsed());
        }
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let t = Instant::now();
        if self.scope == Scope::Decode && self.client.is_some() && (!self.staged || rows != 1) {
            return Err(InferenceError::Gguf("expected one continuation row".into()));
        }
        if let Some(c) = &mut self.client {
            if self.scope.includes(w) {
                if self.purchase.as_ref().is_some_and(|p| p.mode == "cut")
                    && self.remote_calls == 53
                {
                    return Err(InferenceError::Gguf("cut after 53 projections".into()));
                }
                if self.purchase.as_ref().is_some_and(|p| p.mode == "kill")
                    && self.remote_calls == 53
                {
                    use std::io::{Read, Write};
                    std::io::stdout().write_all(&[53]).unwrap();
                    std::io::stdout().flush().unwrap();
                    let mut ack = [0];
                    std::io::stdin().read_exact(&mut ack).unwrap();
                    assert_eq!(ack, [53]);
                }
                // After restart reconstruct the paid state from fixed inputs.
                // Only the remaining matrices have worker registrations.
                if let Some(p) = &mut self.purchase {
                    if p.replayed < p.prefix {
                        p.replayed += 1;
                        return w.apply_col_quant_rows(x, rows, MODE, 10);
                    }
                }
                // Only an interrupted DPW call can trigger automatic recovery.
                // Voucher pipes, cache files and logging also return I/O errors.
                self.disconnected = false;
                let y = c.project_rotated(w, x, rows).inspect_err(|err| {
                    use std::io::ErrorKind::*;
                    self.disconnected = matches!(err, InferenceError::Io(e)
                        if matches!(e.kind(), BrokenPipe | UnexpectedEof | ConnectionReset
                            | ConnectionAborted | NotConnected));
                })?;
                if self.audit {
                    let check = Instant::now();
                    let expected = w.apply_col_quant_rows(x, rows, MODE, 10)?;
                    if !y
                        .iter()
                        .map(|v| v.to_bits())
                        .eq(expected.iter().map(|v| v.to_bits()))
                    {
                        return Err(InferenceError::Gguf(format!(
                            "projection parity failed: {}",
                            w.name
                        )));
                    }
                    self.audit_time += check.elapsed();
                }
                self.remote_calls += 1;
                if let Some(p) = &mut self.purchase {
                    let n = self.remote_calls as u64;
                    assert_eq!(c.stats().verified_receipts, n);
                    assert_eq!(c.stats().compact_stream_receipts, n);
                    assert_eq!(c.stats().sk_reads, n);
                    assert_eq!(c.stats().rejected_queries, 0);
                    if let Some(group) = &p.group {
                        group.accept(c).map_err(InferenceError::Gguf)?;
                        #[cfg(feature = "fault-injection")]
                        p.interrupt("DREGG_R1_CUT_AFTER_PROJECTION", n as u32)?;
                    }
                    if p.pay_after_delivery() {
                        // QAUTH follows the model position. Each channel earns
                        // only its own groups, the last after publication.
                        let remaining = DECODE - p.prefix;
                        if self.remote_calls > remaining {
                            return Err(InferenceError::Gguf("excess channel work".into()));
                        }
                        if self.remote_calls < remaining {
                            p.release(self.remote_calls)
                                .map_err(|e| InferenceError::Gguf(e.to_string()))?;
                        }
                    } else {
                        p.release(p.prefix + self.remote_calls)
                            .map_err(|e| InferenceError::Gguf(e.to_string()))?;
                    }
                }
                report!(
                    "remote {} rows={rows} {:?} cumulative={:?}",
                    w.name,
                    t.elapsed(),
                    c.stats()
                );
                return Ok(y);
            }
        }
        let y = w.apply_col_quant_rows(x, rows, MODE, 10)?;
        if w.name == GATE {
            report!("local gate rows={rows} {:?}", t.elapsed());
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        self.client
            .as_ref()
            .map(BonsaiProjectionBackend::stats)
            .unwrap_or_default()
    }
}
// Recover only explicitly retired records. Other corruption, a changed key
// or different geometry fails closed. Retain original manifest indices even
// though the temporary replacement file contains only a subset of tensors.
fn repair_retired(
    path: &std::path::Path,
    cache: &std::path::Path,
    key: &dreggference_node::dsketch::SketchMacKey,
    spec: &dreggference_node::dsketch::DsketchBuildSpec,
) -> Result<(), Box<dyn std::error::Error>> {
    use dreggference_node::dsketch::{
        build_dsketch_from_gguf, DsketchError, DsketchReader, DsketchWriter,
    };
    let t = Instant::now();
    let mut reader = DsketchReader::open(cache, key)?;
    if reader.provenance().crs != spec.crs
        || reader.provenance().bindings.len() != spec.tensors.len()
    {
        return Err("wrong cache model or profile".into());
    }
    let mut missing = spec.clone();
    missing.tensors.clear();
    for (name, id) in &spec.tensors {
        match reader.load_packed(name) {
            Ok(r)
                if r.layer.base.layer == *id
                    && r.layer.packed_rows == spec.packed_rows
                    && r.layer.base.params == spec.params => {}
            Ok(_) => return Err("wrong cache geometry".into()),
            Err(DsketchError::Retired(_)) => missing.tensors.push((name.clone(), *id)),
            Err(e) => return Err(e.into()),
        }
    }
    if missing.tensors.is_empty() {
        return Ok(());
    }
    let tmp = tempfile::tempdir()?;
    let file = tmp.path().join("fresh");
    build_dsketch_from_gguf(
        path,
        &file,
        key,
        &missing,
        &dark_pouw::xof::SeedSource::OsEntropy,
    )?;
    let mut fresh = DsketchReader::open(&file, key)?;
    let mut writer = DsketchWriter::create(cache, key, &spec.crs)?;
    for (name, id) in &spec.tensors {
        let binding = reader
            .provenance()
            .binding(name)
            .ok_or("missing binding")?
            .clone();
        let r = if missing.tensors.iter().any(|(_, n)| n == id) {
            let mut new = fresh
                .provenance()
                .binding(name)
                .ok_or("missing replacement")?
                .clone();
            new.matrix_idx = binding.matrix_idx;
            if new != binding {
                return Err("replacement tensor changed".into());
            }
            fresh.load_packed(name)?
        } else {
            reader.load_packed(name)?
        };
        writer.append_packed(name, &r, binding)?;
    }
    let bytes = writer.finish()?;
    report!(
        "renewed {} records in {:?}, {} bytes",
        missing.tensors.len(),
        t.elapsed(),
        bytes
    );
    Ok(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").ok_or("missing model")?);
    let t = Instant::now();
    let m = PaidModel::load(&path)?;
    report!("GGUF pin and load {:?}", t.elapsed());
    let model = m.into_weights();
    let custom = env::var_os("DREGG_BUYER_REQUEST");
    let prompt = if let Some(ref file) = custom {
        let (tokens, tag) = private_prompt::reopen(&model, std::path::Path::new(file))?;
        if env::var("DREGG_BUYER_TAG")? != tag {
            return Err("buyer request pin mismatch".into());
        }
        tokens
    } else {
        if env::var_os("DREGG_BUYER_TAG").is_some() {
            return Err("missing private request".into());
        }
        vec![760, 6511, 314, 9338, 369]
    };
    let mode = env::args().nth(1);
    if mode.as_deref() == Some("prepare-vulkan") {
        return adjoint::prepare(&model);
    }
    let scope = match mode.as_deref() {
        Some("all") => Scope::All,
        Some("decode" | "verify") => Scope::Decode,
        Some("gate") => Scope::Gate,
        _ => return Err("expected gate, decode, all or verify PATH PINFILE".into()),
    };
    if custom.is_some() && scope != Scope::Decode {
        return Err("private requests require decode mode".into());
    }
    let cfg_run = config();
    assert_eq!(cfg_run.act_bits, 10);
    let mut local = Run {
        client: None,
        purchase: None,
        scope,
        remote_calls: 0,
        disconnected: false,
        staged: false,
        worker_setup_ms: 0.0,
        memo_hits: 0,
        memo_dir: None,
        audit: env::var_os("AUDIT_PROJECTIONS").is_some(),
        audit_time: Duration::ZERO,
    };
    let prefetched = if mode.as_deref() == Some("decode") {
        let t = Instant::now();
        let decoder = Decoder::prefill(&model, &mut local, &prompt)?;
        let report = BonsaiStepReport {
            rows: prompt.len(),
            emitted: 1,
            wall_ms: t.elapsed().as_secs_f64() * 1e3,
            stats_after: local.stats(),
        };
        Some((decoder, report))
    } else {
        None
    };
    let generate = |run: &mut Run| {
        if let Some((decoder, report)) = &prefetched {
            return continue_once(&model, &prompt, decoder, *report, run);
        }
        generate_sampled_verifiable(
            &model,
            run,
            &prompt,
            2,
            &cfg_run,
            Some((MODE, 10)),
            VerifiableTokenMode::ChunkBuf,
            [0; 32],
            0,
        )
    };
    let reference = generate(&mut local)?;
    let decoded = if custom.is_some() {
        Some(private_prompt::decode(
            &model,
            &reference.generation.generated_tokens,
        )?)
    } else {
        None
    };
    if mode.as_deref() == Some("verify") {
        let mut args = env::args_os().skip(2);
        let path = PathBuf::from(args.next().ok_or("missing result path")?);
        let pin = args.next().ok_or("missing result pin")?;
        if args.next().is_some() {
            return Err("expected verify PATH PINFILE".into());
        }
        delivery::verify(&path, &PathBuf::from(pin), &reference)?;
        let tokens = &reference.generation.generated_tokens;
        if let Some(bytes) = decoded {
            println!("{}", serde_json::to_string(&bytes)?);
            return Ok(());
        }
        let text = model
            .decode_tokens_lossy(tokens)
            .ok_or("missing tokenizer")?;
        println!("Verified continuation {tokens:?} {text:?}");
        return Ok(());
    }
    let packed_rows = env::var("PACKED_ROWS")
        .unwrap_or_else(|_| "1".into())
        .parse::<usize>()?;
    assert!(matches!(packed_rows, 1 | 2 | 4 | 8));
    report!(
        "scope={scope:?} security={:?} packed_rows={packed_rows}",
        cfg_run.security
    );
    report!(
        "local {} ms={:?}",
        if custom.is_some() {
            "private".to_string()
        } else {
            format!("{:?}", reference.generation.generated_tokens)
        },
        reference
            .generation
            .steps
            .iter()
            .map(|s| s.wall_ms)
            .collect::<Vec<_>>()
    );
    let dir = tempfile::tempdir()?;
    let key = dir.path().join("key");
    let port = dir.path().join("port");
    let addr32 = |x| Address::new_from_array([x; 32]);
    let mut purchase = env::var("POOL5_PURCHASE")
        .ok()
        .map(Purchase::open)
        .transpose()?;
    let funded = purchase.is_some();
    let (ed_pin, pq_pin) = if let Some(path) = env::var_os("DPW_ORDER_PIN") {
        if !funded {
            return Err("operator pin requires funded session".into());
        }
        let pin: [u8; 89] = fs::read(path)?
            .try_into()
            .map_err(|_| "expected Ed448 and ML-DSA pin")?;
        (pin[..57].try_into()?, pin[57..].try_into()?)
    } else {
        let seed = [purchase.as_ref().map_or(46, |p| p.operator); 57];
        if !funded {
            fs::write(&key, seed)?;
        }
        let sk = Ed448SigningKey::from_seed(seed);
        (
            sk.verifying_key().0,
            ReceiptPqKey::from_ed448(&sk).pk_hash(),
        )
    };
    if funded {
        assert!(matches!(
            purchase.as_ref().unwrap().mode.as_str(),
            "full"
                | "managed"
                | "fault"
                | "cut"
                | "lost"
                | "withhold"
                | "predelivery"
                | "resume"
                | "kill"
                | "suffix"
                | "endwithhold"
        ));
        assert_eq!(scope, Scope::Decode);
        assert_eq!(packed_rows, 1);
        assert!(env::var_os("REPEAT").is_none() && env::var_os("PREPARE_ONLY").is_none());
    }
    if let Some(buyer) = purchase.as_mut() {
        if let Some(key) = buyer.native_key.take() {
            let outbox = PathBuf::from(env::var_os("BUYER_OUTBOX").ok_or("missing R1 outbox")?);
            let prompt_id =
                dreggference_node::verifiable_math::stapled_prompt_digest_for_tokens(&prompt);
            buyer.group = Some(dreggference_node::paid_service::r1_group::Buyer::open(
                outbox,
                key,
                buyer.pool_scope,
                buyer.leaf,
                *buyer.payer.terms(),
                ed_pin,
                pq_pin,
                prompt_id,
            )?);
            if let Some(tick) = buyer.recovering {
                // Revalidate the selected predecessor chain without reissuing
                // any of its already acknowledged frames.
                for previous in 1..tick {
                    buyer.group.as_mut().unwrap().authorize(previous)?;
                }
                if buyer.group.as_ref().unwrap().incomplete()? {
                    eprintln!("R1 incomplete group {tick}, no new voucher");
                    std::process::exit(79);
                }
                if dreggference_node::paid_service::r1_group::plan(buyer.payer.terms(), tick)?.terminal {
                    let dir = PathBuf::from(env::var_os("BUYER_OUTBOX").unwrap());
                    let pin = env::var_os("BUYER_RESULT_PIN")
                        .map(PathBuf::from)
                        .unwrap_or_else(|| dir.join("result.pin"));
                    delivery::verify(&dir.join("result.bin"), &pin, &reference)?;
                }
                buyer.release(tick as usize * GROUP)?;
                eprintln!("R1 restored {tick} group(s) and delivered exact cumulative voucher");
                std::process::exit(74);
            }
        }
    }
    let session = (!funded).then(|| {
        PqTabPayer::new(
            addr32(3),
            &addr32(4),
            addr32(5),
            PqTabTerms {
                nonce: [9; 32],
                allowance_id: [2; 32],
                max_ticks: 4096,
                unit_price: 100,
                expiry_slot: 10000,
                claim_grace_slots: 300,
                payer_pq_root: [6; 32],
                worker_ed448_id: [7; 32],
                model_id: 1,
                payment_decimals: 9,
            },
            None,
            [8; 32],
        )
        .unwrap()
        .persist_to(&dir.path().join("tab"))
        .unwrap()
    });
    let cfg = DpwPackedGpuConfig {
        packed_rows,
        params: cfg_run.stream_params(),
        crs_seed: cfg_run.crs_seed,
        expected_mldsa44_pk_hash: Some(pq_pin),
        qauth: Some(DpwPackedQAuthConfig {
            channel: purchase
                .as_ref()
                .map(|p| p.leaf)
                .unwrap_or_else(|| session.as_ref().unwrap().tab().to_bytes()),
            model_id: 1,
            fee_per_query: if funded { 0 } else { 100 },
            client_ed448_sk: Ed448SigningKey::from_seed([113; 57]),
            current_slot: if funded { 20 } else { 5000 },
            max_slot_skew: 64,
        }),
        ..Default::default()
    };
    let spec = dreggference_node::dsketch::DsketchBuildSpec {
        params: cfg.params,
        crs: cfg.crs_seed,
        packed_rows,
        tensors: model
            .trunk_only_weights()
            .iter()
            .enumerate()
            .filter(|(_, w)| scope.includes(w))
            .map(|(i, w)| (w.name.clone(), i as u64))
            .collect(),
    };
    assert_eq!(
        spec.tensors.len(),
        if scope == Scope::Gate { 1 } else { 96 }
    );
    let cache_dir = env::var_os("PRIVATE_SKETCH_DIR").map(PathBuf::from);
    // Hold through any in-place retirement and through worker teardown.
    let _guard = if let Some(base) = cache_dir.as_ref() {
        let f = fs::File::options()
            .create(true)
            .write(true)
            .truncate(false)
            .open(base.join("lease.lock"))?;
        f.try_lock()?;
        Some(f)
    } else {
        None
    };
    let prepared = if env::var_os("SPLIT_SETUP").is_none() {
        use dreggference_node::dsketch::{build_dsketch_from_gguf, SketchMacKey};
        let base = cache_dir.as_deref().unwrap_or(dir.path());
        let cache = base.join("packed");
        if cache.exists() {
            let mac = SketchMacKey::load(&base.join("mac"))?;
            repair_retired(&path, &cache, &mac, &spec)?;
            Some((cache, mac))
        } else {
            let mac = SketchMacKey::create(&base.join("mac"))?;
            let t = Instant::now();
            let report = build_dsketch_from_gguf(
                &path,
                &cache,
                &mac,
                &spec,
                &dark_pouw::xof::SeedSource::OsEntropy,
            )?;
            report!("build {:?} bytes={}", t.elapsed(), report.file_bytes);
            Some((cache, mac))
        }
    } else {
        None
    };
    let t = Instant::now();
    if env::var_os("PREPARE_ONLY").is_some() {
        assert!(cache_dir.is_some() && prepared.is_some());
        return Ok(());
    }
    let fault = env::var_os("FAULT_FIRST").is_some();
    let (worker, addr) = if funded {
        let n = env::var("POOL5_PORT")?.parse::<u16>()?;
        (None, format!("127.0.0.1:{n}"))
    } else {
        let mut command = Command::new(env::var_os("DPW_LIVE_WORKER_BIN").ok_or("missing worker")?);
        if env::var_os("CPU_WORKER").is_some() {
            command.arg("--no-gpu");
        }
        if fault {
            command.args(["--inject-fault-call", "1"]);
        }
        let mut worker = Worker(
            command
                .arg("--model")
                .arg(&path)
                .args(["--host", "127.0.0.1", "--port", "0", "--port-file"])
                .arg(&port)
                .arg("--key-file")
                .arg(key)
                .args([
                    "--mode",
                    "stream",
                    "--model-id",
                    "1",
                    "--threads",
                    "2",
                    "--io-timeout-ms",
                    "600000",
                    "--verbose",
                ])
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .spawn()?,
        );
        let addr = loop {
            if let Ok(p) = fs::read_to_string(&port) {
                if let Ok(n) = p.trim().parse::<u16>() {
                    break format!("127.0.0.1:{n}");
                }
            }
            if worker.0.try_wait()?.is_some() || t.elapsed() > Duration::from_secs(60) {
                return Err("worker startup failed".into());
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        (Some(worker), addr)
    };
    let mut c = DpwPackedGpuClient::connect_pinned(&addr, ed_pin, cfg)?;
    if let Some(group) = purchase.as_ref().and_then(|p| p.group.as_ref()) {
        group.attach(&mut c)?;
    }
    if let Some(session) = session {
        let ack = c.attach_tab_payer(
            DpwPackedTabPayer::new(session, 100)?,
            DEFAULT_MAX_STEP_TICKS,
        )?;
        report!("startup {:?} attach={ack:?}", t.elapsed());
        assert_eq!(ack.claim_ticks, 0);
    } else {
        report!("Pool5 startup {:?}", t.elapsed());
    }
    let cached = prepared.is_some();
    if let Some((cache, mac)) = prepared {
        c.load_dsketch(&cache, &mac)?;
    }
    let t = Instant::now();
    let prefix = purchase.as_ref().map_or(0, |p| p.prefix);
    if prefix > 0 {
        c.resume_qauth_seq(prefix as u64 + 1);
    }
    let mut run = Run {
        client: Some(c),
        purchase,
        scope,
        remote_calls: 0,
        disconnected: false,
        staged: false,
        worker_setup_ms: 0.0,
        memo_hits: 0,
        memo_dir: if cached { cache_dir.clone() } else { None },
        audit: env::var_os("AUDIT_PROJECTIONS").is_some(),
        audit_time: Duration::ZERO,
    };
    let weights = model.trunk_only_weights();
    if let Some(dir) = run.memo_dir.as_ref().filter(|_| scope != Scope::Gate) {
        let window = env::var("DPW_REGISTRATION_WINDOW")
            .unwrap_or_else(|_| "16".into())
            .parse()?;
        let registered = run.client.as_mut().unwrap().register_cached_ptq1_batch(
            &weights[prefix..],
            prefix as u32,
            dir,
            window,
        )?;
        for (summary, hit) in registered {
            run.worker_setup_ms += summary.remote_setup_ms;
            run.memo_hits += usize::from(hit);
        }
    } else {
        for (i, w) in weights.iter().enumerate().skip(prefix) {
            run.client
                .as_mut()
                .unwrap()
                .register_manifest_index(&w.name, i as u32);
            run.prepare_weight(w)?;
        }
    }
    report!(
        "prepare {:?} worker_setup_ms={:.2} memo_hits={}",
        t.elapsed(),
        run.worker_setup_ms,
        run.memo_hits
    );
    if cached {
        assert_eq!(
            run.client.as_ref().unwrap().stats().dsketch_hits,
            (spec.tensors.len() - prefix) as u64
        );
    }
    // A new pass starts from the same prompt, with fresh session masks.
    let repeats = if env::var_os("REPEAT").is_some() {
        2
    } else {
        1
    };
    for iteration in 1..=repeats {
        run.staged = false;
        let result = generate(&mut run);
        let c = run.client.as_mut().unwrap();
        if let Some(p) = &run.purchase {
            assert!(c.tab_payer().is_none());
            if p.pay_after_delivery() && run.disconnected && result.is_err() {
                let stats = c.stats();
                assert_eq!(stats.verified_receipts, run.remote_calls as u64);
                assert_eq!(stats.packed_queries, stats.verified_receipts + 1);
                assert_eq!(stats.rejected_queries, 0);
                assert_eq!(stats.rejected_sk_reads, 0);
                assert!(c.pending_slash_evidence().is_empty());
                report!(
                    "worker disconnected after {} verified projections",
                    run.remote_calls
                );
                drop(run);
                drop(worker);
                drop(dir);
                std::process::exit(74);
            }
            if p.mode == "withhold" {
                let err = result.err().ok_or("worker served an unpaid group")?;
                assert!(err.to_string().contains("Pool5 window refused"), "{err}");
                assert_eq!(run.remote_calls, 24);
                assert_eq!(c.stats().verified_receipts, 24);
                assert_eq!(c.stats().sk_reads, 24);
                report!("unpaid 25th refused {err}");
                return Ok(());
            }
            if p.mode == "lost" {
                let err = result.err().ok_or("expected ack loss")?;
                assert!(err.to_string().contains("lost second acknowledgement"));
                assert_eq!(run.remote_calls, 48);
                report!("buyer disconnected {:?} {err}", c.stats());
                drop(worker);
                drop(dir);
                std::process::exit(76);
            }
            if matches!(p.mode.as_str(), "fault" | "cut" | "kill") {
                let err = result.err().ok_or("expected interruption")?;
                assert_eq!(run.remote_calls, 53);
                if p.mode == "fault" {
                    assert_eq!(c.pending_slash_evidence().len(), 1);
                    assert_eq!(c.stats().rejected_queries, 1);
                    assert_eq!(c.stats().rejected_sk_reads, 0);
                } else if p.mode == "kill" {
                    assert_eq!(c.stats().verified_receipts, 53);
                } else {
                    assert!(err.to_string().contains("cut after 53"));
                }
                report!("interrupted {err} {:?}", c.stats());
                return Ok(());
            }
        }
        if fault {
            let err = result.err().ok_or("accepted corrupted answer")?;
            report!("rejected {err} stats={:?}", c.stats());
            assert_eq!(c.stats().rejected_queries, 1);
            assert_eq!(c.stats().tab_ticks_blocked, 1);
            assert_eq!(c.stats().sk_reads, 0);
            assert_eq!(c.stats().rejected_sk_reads, 0);
            assert_eq!(c.pending_slash_evidence().len(), 1);
            assert_eq!(c.tab_payer().unwrap().session().released_ticks(), 0);
            assert_eq!(c.tab_payer().unwrap().confirmed_ticks(), 0);
            return Ok(());
        }
        let got = result?;
        if run.audit {
            report!(
                "CPU bit equality {} projections {:?}",
                run.remote_calls,
                run.audit_time
            );
        }
        if let Some(p) = &run.purchase {
            assert_eq!(p.replayed, p.prefix);
        }
        c.settle_pending_ticks()?;
        assert_eq!(
            run.remote_calls,
            iteration * (spec.tensors.len() - prefix) * if scope == Scope::Decode { 1 } else { 2 }
        );
        let count = iteration
            * (spec.tensors.len() - prefix)
            * (if scope == Scope::Decode {
                1
            } else {
                8 / packed_rows + 1
            });
        assert!(c.stats().packed_queries >= count as u64);
        if let Some(tab) = c.tab_payer() {
            assert_eq!(tab.confirmed_ticks() as u64, c.stats().packed_queries);
        }
        assert_eq!(c.stats().verified_receipts, c.stats().packed_queries);
        assert_eq!(got.transcript.verify()?, reference.transcript.verify()?);
        assert_eq!(got.transcript, reference.transcript);
        assert_eq!(
            got.generation.generated_tokens,
            reference.generation.generated_tokens
        );
        if let Some(p) = &mut run.purchase {
            let dir = PathBuf::from(env::var_os("BUYER_OUTBOX").ok_or("missing buyer outbox")?);
            let pin = env::var_os("BUYER_RESULT_PIN")
                .map(PathBuf::from)
                .unwrap_or_else(|| dir.join("result.pin"));
            if p.pay_after_delivery() {
                assert_eq!(p.replayed + run.remote_calls, DECODE);
                assert_eq!(c.stats().verified_receipts, run.remote_calls as u64);
                assert_eq!(c.stats().packed_queries, run.remote_calls as u64);
                assert_eq!(c.stats().staged_ksks, 1);
            }
            delivery::publish(&dir, &pin, p.leaf, &got)?;
            if p.pay_after_delivery() {
                p.release(run.remote_calls)?;
            }
            report!("private_step verify {:?} {:?}", dir.join("result.bin"), pin);
        }
        report!(
            "iteration {iteration} matched {} ms={:?} tab_confirmed={:?} {:?}",
            if custom.is_some() {
                "private".to_string()
            } else {
                format!("{:?}", got.generation.generated_tokens)
            },
            got.generation
                .steps
                .iter()
                .map(|s| s.wall_ms)
                .collect::<Vec<_>>(),
            c.tab_payer().map(|tab| tab.confirmed_ticks()),
            c.stats()
        );
    }
    Ok(())
}
