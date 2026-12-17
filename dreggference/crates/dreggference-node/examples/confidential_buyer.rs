//! Buyer side of the buy-confidential binary. The local wallet controller owns
//! the bank checks and voucher transport. Only the encrypted DPW stream
//! reaches the compute connection. Stdout carries only DTIK and the local
//! end-of-lease marker during buy.
// Original DRGBUY01 verification only. New writes use immutable prefixes.
#[allow(dead_code)]
#[path = "private_step/delivery.rs"]
mod delivery;
#[path = "../src/paid_service/conditional_request.rs"]
mod conditional_request;
#[path = "conditional/private_resume.rs"]
mod private_resume;
use dreggference_node::dpw_packed_gpu::private_replay;

use dark_pouw::xof::SeedSource;
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey};
use dreggference_node::{
    bonsai_engine::{
        generate_greedy_verifiable, BonsaiGgufModel, BonsaiProjStats, BonsaiProjectionBackend,
        BonsaiPtq1Weight, VerifiablePassTranscript, VerifiableTokenMode,
    },
    dpw_packed_gpu::{DpwPackedGpuClient, DpwPackedGpuConfig, DpwPackedQAuthConfig},
    dsketch::{build_dsketch_from_loaded, DsketchBuildSpec, DsketchReader, SketchMacKey},
    gguf_import::ScaleQuantMode,
    inference::InferenceError,
    paid_service::{config, PaidModel},
    verifiable_math::stapled_prompt_digest_for_tokens,
};
use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
use std::{
    env, fs,
    io::{self, Read, Write},
    net::{Ipv4Addr, TcpStream},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    time::Duration,
};
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const GROUP: u64 = 24;
const TICKS: u64 = 4;
const LEASE_TOKENS: usize = 4;
const MAX_TOKENS: usize = 64;
const PROJECTIONS: u64 = GROUP * TICKS;
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
const USAGE: &str = "confidential_buyer prepare PROMPT [--ids] | buy PROMPT NEW_OUTBOX [--tokens N] [--ids] | resume PROMPT PRIVATE_DIR [--ids] | verify PROMPT OUTBOX [--ids] | verify-result PROMPT RESULT PIN_HEX [--ids]";

fn read_fixed<const N: usize>(r: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    r.read_exact(&mut bytes)?;
    Ok(bytes)
}

struct Lease {
    payer: ShieldedPayWordPayer,
    conditional_payer: Option<ShieldedPayWordPayer>,
    leaf: [u8; 32],
    slot: u64,
    nonce: Zeroizing<[u8; 32]>,
    acknowledged: u64,
}
impl Lease {
    // The first 224 bytes are private inference-tab buyer output. The local
    // launcher appends its fresh 32-byte control/compute session binding.
    fn read(r: &mut impl Read) -> Result<Self> {
        let seed = Zeroizing::new(read_fixed::<32>(r)?);
        let scope = read_fixed(r)?;
        let leaf = read_fixed(r)?;
        let worker = read_fixed(r)?;
        let buyer = read_fixed(r)?;
        let root = read_fixed(r)?;
        let ticks = u64::from_le_bytes(read_fixed(r)?);
        let price = u64::from_le_bytes(read_fixed(r)?);
        let expiry = u64::from_le_bytes(read_fixed(r)?);
        let slot = u64::from_le_bytes(read_fixed(r)?);
        let nonce = Zeroizing::new(read_fixed::<32>(r)?);
        if !matches!(ticks, 4 | 8 | 12 | 16)
            || price != 1
            || slot >= expiry
            || worker == buyer
            || [*seed, scope, leaf, worker, buyer, root, *nonce].contains(&[0; 32])
        {
            return Err("expected a fresh, funded four-tick buyer lease".into());
        }
        let conditional_payer = if env::var_os("DWW_CONDITIONAL_AUTH_SOCK").is_some() {
            Some(ShieldedPayWordPayer::new(*seed, scope, ticks, price, expiry, worker, buyer)
                .map_err(|_| "invalid conditional PayWord terms")?)
        } else {
            None
        };
        let payer = ShieldedPayWordPayer::new(*seed, scope, ticks, price, expiry, worker, buyer)
            .map_err(|_| "invalid funded terms")?;
        if payer.terms().pay_root != root {
            return Err("buyer opening disagrees with funded PayWord root".into());
        }
        Ok(Self {
            payer,
            conditional_payer,
            leaf,
            slot,
            nonce,
            acknowledged: 0,
        })
    }

    // A missing ACK stops work with the exact cumulative frame on disk.
    fn release(
        &mut self,
        verified: u64,
        outbox: &Path,
        replies: &mut impl Read,
        payments: &mut impl Write,
    ) -> io::Result<()> {
        let tick = self.acknowledged + 1;
        if verified != tick * GROUP || tick > self.payer.terms().max_ticks {
            return Err(io::Error::other(
                "incomplete or out-of-order projection group",
            ));
        }
        let wire = Zeroizing::new(
            self.payer
                .issue_tick(tick as u32)
                .map_err(|_| io::Error::other("PayWord refused the next tick"))?
                .to_wire_bytes(),
        );
        let mut staged = tempfile::NamedTempFile::new_in(outbox)?;
        staged.write_all(&wire[..])?;
        staged.as_file().sync_all()?;
        staged.persist(outbox.join("authorized"))?;
        fs::File::open(outbox)?.sync_all()?;
        payments.write_all(&wire[..])?;
        payments.flush()?;
        if read_fixed::<1>(replies)? != [tick as u8] {
            return Err(io::Error::other("wrong voucher acknowledgement"));
        }
        self.acknowledged = tick;
        Ok(())
    }
}

fn pin<const N: usize>(name: &str) -> Result<[u8; N]> {
    let s = env::var(name).map_err(|_| format!("missing {name}"))?;
    parse_pin(name, &s)
}

fn parse_pin<const N: usize>(name: &str, s: &str) -> Result<[u8; N]> {
    if s.len() != N * 2 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("invalid {name}").into());
    }
    let mut pin = [0; N];
    for (i, b) in pin.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)?;
    }
    if pin == [0; N] {
        return Err(format!("zero {name}").into());
    }
    Ok(pin)
}

#[path = "../src/market/private_prompt.rs"]
#[allow(dead_code)]
mod private_prompt;
#[cfg(test)]
use private_prompt::alphabet;
use private_prompt::{decode, prompt};

struct Sketch {
    dir: PathBuf,
    key: SketchMacKey,
    _lock: fs::File,
}
impl Sketch {
    fn open(model: &BonsaiGgufModel, prepare: bool) -> Result<Self> {
        let dir =
            PathBuf::from(env::var_os("PRIVATE_SKETCH_DIR").ok_or("missing PRIVATE_SKETCH_DIR")?);
        let md = fs::symlink_metadata(&dir)?;
        // SAFETY: geteuid takes no arguments.
        if !md.is_dir() || md.mode() & 0o077 != 0 || md.uid() != unsafe { libc::geteuid() } {
            return Err("expected a buyer-owned mode 0700 sketch directory".into());
        }
        let lock = fs::File::options()
            .write(true)
            .create(true)
            .truncate(false)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW)
            .open(dir.join("lease.lock"))?;
        lock.try_lock()?;
        let packed = dir.join("packed");
        let mac = dir.join("mac");
        let weights = model.trunk_only_weights();
        if weights.len() != PROJECTIONS as usize {
            return Err("unexpected trunk geometry".into());
        }
        let cfg = config();
        let key = if prepare && !packed.try_exists()? {
            eprintln!("Preparing 96 private projection checks locally");
            let key = SketchMacKey::create(&mac)?;
            let spec = DsketchBuildSpec {
                params: cfg.stream_params(),
                crs: cfg.crs_seed,
                packed_rows: 1,
                tensors: weights
                    .iter()
                    .enumerate()
                    .map(|(i, w)| (w.name.clone(), i as u64))
                    .collect(),
            };
            build_dsketch_from_loaded(
                model,
                &packed,
                &key,
                &spec,
                &SeedSource::OsEntropy,
                None,
                false,
                Some(&dir),
            )?;
            key
        } else {
            SketchMacKey::load(&mac)?
        };
        if prepare {
            let mut reader = DsketchReader::open(&packed, &key)?;
            for (i, weight) in weights.iter().enumerate() {
                let rec = reader.load_packed(&weight.name)?;
                let base = &rec.layer.base;
                if base.layer != i as u64
                    || base.seed != cfg.crs_seed
                    || base.k != weight.k
                    || base.n_cols != weight.n
                    || base.params != cfg.stream_params()
                    || rec.layer.packed_rows != 1
                {
                    return Err("wrong sketch profile for this purchase".into());
                }
            }
        }
        Ok(Self {
            dir,
            key,
            _lock: lock,
        })
    }
}

struct Service<'a> {
    client: DpwPackedGpuClient,
    trace: Option<private_resume::Trace>,
    lease: Lease,
    conditional_accepted: Option<conditional_request::Accepted>,
    outbox: &'a Path,
    verified: u64,
    session_keys: &'a mut std::collections::HashSet<[u8; 32]>,
}

impl<'a> Service<'a> {
    fn connect(
        model: &BonsaiGgufModel,
        sketch: &Sketch,
        mut lease: Lease,
        session_keys: &'a mut std::collections::HashSet<[u8; 32]>,
        outbox: &'a Path,
        prompt: &[u32],
    ) -> Result<Self> {
        let ed = pin("DPW_WORKER_ED448_PK")?;
        Ed448VerifyingKey::from_bytes(ed).map_err(|_| "invalid worker Ed448 key")?;
        let pq = pin("DPW_WORKER_MLDSA44_HASH")?;
        let port: u16 = env::var("POOL5_PORT")?.parse()?;

        let cfg = DpwPackedGpuConfig {
            packed_rows: 1,
            prestage_next_session: false,
            params: config().stream_params(),
            crs_seed: config().crs_seed,
            expected_mldsa44_pk_hash: Some(pq),
            qauth: Some(DpwPackedQAuthConfig {
                channel: lease.leaf,
                model_id: 1,
                fee_per_query: 0, // Paid in 24-query groups over the separate Pool5 control stream.
                client_ed448_sk: Ed448SigningKey::generate(),
                current_slot: lease.slot,
                max_slot_skew: 64,
            }),
            ..Default::default()
        };
        let timeout = Duration::from_secs(15);
        let mut stream = TcpStream::connect_timeout(&(Ipv4Addr::LOCALHOST, port).into(), timeout)?;
        stream.set_write_timeout(Some(timeout))?;
        stream.write_all(&lease.nonce[..])?;
        let mut client = DpwPackedGpuClient::from_stream_pinned(stream, ed, cfg)?;
        let trace = if env::var_os("DWW_SAVE_PRIVATE").is_some() {
            Some(private_resume::install(&mut client, &lease, prompt, ed, pq)?)
        } else { None };
        let conditional_accepted = if let Some(payer) = lease.conditional_payer.take() {
            let socket = PathBuf::from(
                env::var_os("DWW_CONDITIONAL_AUTH_SOCK").ok_or("missing conditional socket")?);
            let tick = env::var("DWW_CONDITIONAL_AUTH_TICK")
                .map_err(|_| "missing conditional tick")?
                .parse::<u32>()?;
            let accepted = conditional_request::initial();
            let mut authorizer = conditional_request::NativeConditionalRequest::new(
                socket, payer, accepted.clone(), tick)?;
            client.set_before_send(move |opcode, payload| {
                authorizer.before_send(opcode, payload).map_err(InferenceError::Gguf)
            })?;
            Some(accepted)
        } else {
            None
        };
        client.load_dsketch(&sketch.dir.join("packed"), &sketch.key)?;
        client.register_cached_ptq1_batch(&model.trunk_only_weights(), 0, &sketch.dir, 16)?;
        if client.stats().dsketch_hits != PROJECTIONS {
            return Err("incomplete private registration".into());
        }
        Ok(Self {
            client,
            trace,
            lease,
            conditional_accepted,
            outbox,
            verified: 0,
            session_keys,
        })
    }

    fn release(&mut self) -> io::Result<()> {
        self.lease.release(
            self.verified,
            self.outbox,
            &mut io::stdin().lock(),
            &mut io::stdout().lock(),
        )
    }
}

// Local execution never opens a socket. The paid decoder is explicitly
// installed only after the entire prompt has been consumed.
#[derive(Default)]
struct Generation<'a> {
    service: Option<Service<'a>>,
}

impl BonsaiProjectionBackend for Generation<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> std::result::Result<(), InferenceError> {
        Ok(())
    }
    fn begin_step(&mut self, rows: usize) -> std::result::Result<(), InferenceError> {
        if let Some(s) = &mut self.service {
            if rows != 1 || s.verified % PROJECTIONS != 0 {
                return Err(InferenceError::Gguf("unexpected paid forward pass".into()));
            }
            // R1 consumes every slot. Demand a newly generated OS-random
            // session and independently confirmed KSK root for each token.
            let ack = s
                .client
                .begin_packed_step(1)?
                .ok_or_else(|| InferenceError::Gguf("missing fresh session".into()))?;
            if ack.sid != s.verified / PROJECTIONS + 1
                || ack.packed_rows != 1
                || u64::from(ack.staged_groups) != PROJECTIONS
                || !s.session_keys.insert(ack.ksk_root)
            {
                return Err(InferenceError::Gguf(
                    "repeated or incomplete session".into(),
                ));
            }
        }
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> std::result::Result<Vec<f32>, InferenceError> {
        let Some(s) = self.service.as_mut() else {
            return w.apply_col_quant_rows(x, rows, MODE, 10);
        };
        let n = s.verified + 1;
        if let Some(trace) = &s.trace { trace.input(n, x)?; }
        let y = s.client.project_rotated(w, x, rows)?;
        let stats = s.client.stats();
        if rows != 1
            || n > s.lease.payer.terms().max_ticks * GROUP
            || stats.staged_ksks != n.div_ceil(PROJECTIONS)
            || stats.verified_receipts != n
            || stats.compact_stream_receipts != n
            || stats.packed_queries != n
            || stats.sk_reads != n
            || stats.rejected_queries != 0
        {
            return Err(InferenceError::Gguf(
                "missing verified encrypted projection".into(),
            ));
        }
        if let Some(trace) = &s.trace { trace.output(n, &y)?; }
        if let Some(ref accepted) = s.conditional_accepted {
            let receipt = s.client.last_stream_receipt.as_ref()
                .ok_or_else(|| InferenceError::Gguf("missing conditional worker receipt".into()))?;
            conditional_request::record(accepted, n, &receipt.digest())
                .map_err(InferenceError::Gguf)?;
        }
        s.verified = n;
        if n % GROUP == 0 && n % PROJECTIONS != 0 {
            s.release()?;
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        self.service
            .as_ref()
            .map(|s| BonsaiProjectionBackend::stats(&s.client))
            .unwrap_or_default()
    }
}

#[path = "../src/market/private_decoder.rs"]
mod private_decoder;
use private_decoder::Decoder;

#[derive(serde::Serialize, serde::Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Prefix {
    target: usize,
    leaf: [u8; 32],
    previous: [u8; 32],
    prompt: [u8; 32],
    plan: [u8; 32],
    tip: [u8; 32],
    tokens: Vec<u32>,
    text: String,
}

impl Prefix {
    fn create(
        model: &BonsaiGgufModel,
        prompt: &[u32],
        transcript: &VerifiablePassTranscript,
        paid: usize,
        target: usize,
        leaf: [u8; 32],
        previous: [u8; 32],
    ) -> Result<Self> {
        if paid == 0 || paid > target || target > MAX_TOKENS || leaf == [0; 32] {
            return Err("invalid continuation length or lease".into());
        }
        let steps = transcript
            .passes
            .get(..=paid)
            .ok_or("missing verified pass")?;
        let tokens: Vec<_> = steps.iter().map(|p| p.token_id).collect();
        let text = String::from_utf8_lossy(&decode(model, &tokens)?).into_owned();
        Ok(Self {
            target,
            leaf,
            previous,
            prompt: stapled_prompt_digest_for_tokens(prompt),
            plan: transcript.model_plan_digest,
            tip: steps[paid].pass_digest,
            tokens,
            text,
        })
    }

    // Every prefix stands on its own after a cut. Publish the verified
    // continuation before its final payment, even if the ACK never arrives.
    fn save(&self, outbox: &Path) -> Result<[u8; 32]> {
        let paid = self.tokens.len() - 1;
        let data = serde_json::to_vec(self)?;
        let pin = dreggference_wire::receipt::sha256(&[&data]);
        let staged = tempfile::tempdir_in(outbox)?;
        for (name, data) in [
            ("result.json", data.as_slice()),
            ("result.pin", pin.as_slice()),
        ] {
            let mut f = fs::File::options()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(staged.path().join(name))?;
            f.write_all(data)?;
            f.sync_all()?;
        }
        fs::File::open(staged.path())?.sync_all()?;
        fs::rename(staged.path(), outbox.join(format!("step-{paid}")))?;
        fs::File::open(outbox)?.sync_all()?;
        Ok(pin)
    }

    fn read(outbox: &Path, paid: usize) -> Result<(Self, [u8; 32])> {
        let dir = outbox.join(format!("step-{paid}"));
        let mut data = vec![];
        fs::File::open(dir.join("result.json"))?
            .take(65537)
            .read_to_end(&mut data)?;
        let pin = dreggference_wire::receipt::sha256(&[&data]);
        if data.len() > 65536 || fs::read(dir.join("result.pin"))? != pin {
            return Err("invalid continuation pin".into());
        }
        let record = serde_json::from_slice(&data).map_err(|_| "invalid private continuation")?;
        Ok((record, pin))
    }
}

fn verify(
    model: &BonsaiGgufModel,
    prompt: &[u32],
    outbox: &Path,
    pin: Option<[u8; 32]>,
) -> Result<()> {
    let mut count = 0;
    if pin.is_none() {
        for i in 1..=MAX_TOKENS {
            if outbox.join(format!("step-{i}")).try_exists()? {
                count = i;
            }
        }
    }
    let replay = generate_greedy_verifiable(
        model,
        &mut Generation::default(),
        prompt,
        count.max(1) + 1,
        &config(),
        Some((MODE, 10)),
        VerifiableTokenMode::ChunkBuf,
    )?;
    replay.transcript.verify()?;
    let tokens = &replay.generation.generated_tokens;
    if count == 0 {
        // Keep offline replay of original two-token DRGBUY01 records.
        let bytes = decode(model, tokens)?;
        if let Some(pin) = pin {
            delivery::verify_pinned(outbox, pin, &replay)?;
            println!(
                "{}",
                serde_json::json!({"tokens":tokens,"text":std::str::from_utf8(&bytes).ok(),"bytes":bytes})
            );
            return Ok(());
        }
        delivery::verify(
            &outbox.join("result.bin"),
            &outbox.join("result.pin"),
            &replay,
        )?;
        println!(
            "{}",
            serde_json::json!({"tokens":replay.generation.generated_tokens,"text":String::from_utf8_lossy(&bytes)})
        );
        return Ok(());
    }
    let mut previous = [0; 32];
    let mut leaves = Vec::new();
    let mut target = None;
    for i in 1..=count {
        let (record, pin) = Prefix::read(outbox, i)?;
        if (i - 1) % LEASE_TOKENS == 0 {
            if leaves.contains(&record.leaf) {
                return Err("repeated continuation lease".into());
            }
            leaves.push(record.leaf);
        }
        let expected = *target.get_or_insert(record.target);
        let leaf = *leaves.last().ok_or("missing lease")?;
        if record
            != Prefix::create(
                model,
                prompt,
                &replay.transcript,
                i,
                expected,
                leaf,
                previous,
            )?
        {
            return Err("saved prefix disagrees with model replay or prior lease".into());
        }
        previous = pin;
    }
    let text = decode(model, tokens)?;
    println!(
        "{}",
        serde_json::json!({"tokens":tokens,"text":String::from_utf8_lossy(&text),
        "paid_tokens":count,"requested":target,"complete":target == Some(count)})
    );
    Ok(())
}

fn buy(model: &BonsaiGgufModel, prompt: &[u32], outbox: &Path, target: usize) -> Result<()> {
    if env::var_os("DWW_SAVE_PRIVATE").is_some()
        && (target != 1 || env::var("DWW_SAVE_PRIVATE").as_deref() != Ok("1"))
    {
        return Err("private continuation requires one paid token".into());
    }
    let sketch = Sketch::open(model, false)?;
    fs::DirBuilder::new().mode(0o700).create(outbox)?;
    let mut decoder = Decoder::prefill(model, &mut Generation::default(), prompt)?;
    let mut replay = decoder.clone();
    let mut previous = [0; 32];
    let mut sessions = std::collections::HashSet::new();
    let mut leaves = std::collections::HashSet::new();
    for offset in (0..target).step_by(LEASE_TOKENS) {
        let lease = Lease::read(&mut io::stdin().lock())?;
        let n = LEASE_TOKENS.min(target - offset);
        let leaf = lease.leaf;
        if lease.payer.terms().max_ticks != n as u64 * TICKS || !leaves.insert(leaf) {
            return Err("lease does not match remaining paid steps".into());
        }
        let receipts = outbox.join(format!("lease-{}", offset / LEASE_TOKENS + 1));
        fs::DirBuilder::new().mode(0o700).create(&receipts)?;
        fs::File::open(outbox)?.sync_all()?;
        let mut run = Generation {
            service: Some(Service::connect(
                model,
                &sketch,
                lease,
                &mut sessions,
                &receipts,
                prompt,
            )?),
        };
        for i in 1..=n {
            let input = [decoder
                .transcript
                .passes
                .last()
                .ok_or("missing prefill")?
                .token_id];
            decoder.step(model, &mut run, &input)?;
            let service = run.service.as_mut().ok_or("missing funded session")?;
            if service.verified != i as u64 * PROJECTIONS
                || service.lease.acknowledged + 1 != i as u64 * TICKS
            {
                return Err("incomplete remote decode".into());
            }
            replay.step(model, &mut Generation::default(), &input)?;
            if decoder.transcript != replay.transcript {
                return Err("encrypted continuation disagrees with local replay".into());
            }
            decoder.transcript.verify()?;
            previous = Prefix::create(
                model,
                prompt,
                &decoder.transcript,
                offset + i,
                target,
                leaf,
                previous,
            )?
            .save(outbox)?;
            service.release()?;
        }
        drop(run);
        // Local handoff only. The controller must receive this exact marker
        // before it may allocate the next lease.
        io::stdout().write_all(b"LEASEOK1")?;
        io::stdout().flush()?;
    }
    Ok(())
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let mode = args.next().ok_or(USAGE)?;
    let file = PathBuf::from(args.next().ok_or(USAGE)?);
    let outbox = match mode.to_str() {
        Some("prepare") => None,
        Some("buy" | "verify" | "verify-result" | "resume") => Some(PathBuf::from(args.next().ok_or(USAGE)?)),
        _ => return Err(USAGE.into()),
    };
    let pin = if mode == "verify-result" {
        Some(parse_pin(
            "result pin",
            args.next().ok_or(USAGE)?.to_str().ok_or(USAGE)?,
        )?)
    } else {
        None
    };
    let mut ids = false;
    let mut target = None;
    while let Some(s) = args.next() {
        match s.to_str() {
            Some("--ids") if !ids => ids = true,
            Some("--tokens") if mode == "buy" && target.is_none() => {
                let n = args
                    .next()
                    .and_then(|n| n.into_string().ok())
                    .ok_or(USAGE)?
                    .parse::<usize>()?;
                if !(1..=MAX_TOKENS).contains(&n) {
                    return Err("expected 1 to 64 paid tokens".into());
                }
                target = Some(n);
            }
            _ => return Err(USAGE.into()),
        }
    }
    let path =
        PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").ok_or("missing DREGG_BONSAI_2B_GGUF")?);
    let model = PaidModel::load(&path)?.into_weights();
    let prompt = prompt(&model, &file, ids)?;
    match outbox {
        None => {
            Sketch::open(&model, true)?;
            eprintln!("Private projection checks ready");
            Ok(())
        }
        Some(dir) if mode == "resume" => private_resume::resume(&model, &prompt, &dir),
        Some(dir) if mode == "verify" || pin.is_some() => verify(&model, &prompt, &dir, pin),
        Some(dir) => buy(&model, &prompt, &dir, target.unwrap_or(1)),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordVerifier;

    fn handoff() -> Vec<u8> {
        handoff_for(4)
    }

    fn handoff_for(ticks: u64) -> Vec<u8> {
        let payer =
            ShieldedPayWordPayer::new([1; 32], [2; 32], ticks, 1, 500, [4; 32], [5; 32]).unwrap();
        let mut bytes = [
            [1; 32],
            [2; 32],
            [3; 32],
            [4; 32],
            [5; 32],
            payer.terms().pay_root,
        ]
        .concat();
        for n in [ticks, 1, 500, 10] {
            bytes.extend_from_slice(&n.to_le_bytes());
        }
        bytes.extend_from_slice(&[6; 32]);
        bytes
    }

    #[test]
    fn lease_rejects_stale_or_malformed_wallet_input() {
        let good = handoff();
        assert_eq!(good.len(), 256);
        for i in 0..good.len() {
            assert!(Lease::read(&mut &good[..i]).is_err());
        }
        for start in [0, 32, 64, 96, 128, 160, 192, 200, 208, 224] {
            let mut bad = good.clone();
            let width = if (192..224).contains(&start) { 8 } else { 32 };
            bad[start..start + width].fill(0);
            assert!(Lease::read(&mut &bad[..]).is_err());
        }
        let mut bad = good.clone();
        bad[216..224].copy_from_slice(&500u64.to_le_bytes());
        assert!(Lease::read(&mut &bad[..]).is_err());
        bad = good;
        bad[192..200].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(Lease::read(&mut &bad[..]).is_err());
    }

    #[test]
    fn only_complete_groups_release_and_failed_ack_preserves_exact_dtik() -> Result<()> {
        let mut lease = Lease::read(&mut &handoff()[..])?;
        let terms = *lease.payer.terms();
        let mut worker = ShieldedPayWordVerifier::new(terms, [2; 32], 1).unwrap();
        let dir = tempfile::tempdir()?;
        let outbox = dir.path();
        for i in 1..=4 {
            let mut sent = Vec::new();
            for bad in [GROUP * i - 1, GROUP * (i + 1)] {
                assert!(lease
                    .release(bad, outbox, &mut &[i as u8][..], &mut sent)
                    .is_err());
            }
            assert!(sent.is_empty());
            let ack = if i == 4 { 3 } else { i as u8 };
            let outcome = lease.release(GROUP * i, outbox, &mut &[ack][..], &mut sent);
            assert_eq!(outcome.is_ok(), i < 4);
            assert_eq!(sent, fs::read(outbox.join("authorized"))?);
            assert_eq!(sent.len(), 108);
            worker.verify_wire_tick(&sent).unwrap();
            assert_eq!(worker.current_voucher().tick, i as u32);
            assert_eq!(lease.acknowledged, i.min(3));
        }
        Ok(())
    }

    #[test]
    fn byte_alphabet_is_a_bijection() {
        let table = alphabet();
        assert_eq!(table[32], 'Ġ');
        assert_eq!(table[10], 'Ċ');
        assert_eq!(
            table.iter().collect::<std::collections::HashSet<_>>().len(),
            256
        );
    }

    #[test]
    fn funded_length_and_monotone_groups_survive_token_boundaries() -> Result<()> {
        for ticks in 1..=17 {
            let raw = handoff_for(ticks);
            let open = Lease::read(&mut &raw[..]);
            if ticks % 4 != 0 {
                assert!(open.is_err());
                continue;
            }
            let mut lease = open?;
            let mut worker =
                ShieldedPayWordVerifier::new(*lease.payer.terms(), [2; 32], 1).unwrap();
            let dir = tempfile::tempdir()?;
            for tick in 1..=ticks {
                let mut wire = Vec::new();
                lease.release(GROUP * tick, dir.path(), &mut &[tick as u8][..], &mut wire)?;
                worker.verify_wire_tick(&wire).unwrap();
                assert_eq!(worker.current_voucher().tick as u64, tick);
            }
            assert!(lease
                .release(
                    GROUP * (ticks + 1),
                    dir.path(),
                    &mut &[0][..],
                    &mut Vec::new()
                )
                .is_err());
        }
        Ok(())
    }

    #[test]
    fn publication_keeps_prior_verified_steps_after_a_cut() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let out = dir.path();
        let mut p = Prefix {
            target: 4,
            leaf: [2; 32],
            previous: [0; 32],
            prompt: [3; 32],
            plan: [4; 32],
            tip: [5; 32],
            tokens: vec![11751, 13],
            text: " Paris.".into(),
        };
        let first = p.save(out)?;
        assert!(p.save(out).is_err());
        p.previous = first;
        p.tokens.push(198);
        p.text.push('\n');
        p.tip = [6; 32];
        let second = p.save(out)?;
        assert_ne!(first, second);
        let (saved, pin) = Prefix::read(out, 2)?;
        assert!(saved == p && pin == second);
        fs::write(out.join("step-2/result.pin"), first)?;
        assert!(Prefix::read(out, 2).is_err());
        assert_eq!(Prefix::read(out, 1)?.1, first);
        Ok(())
    }
}
