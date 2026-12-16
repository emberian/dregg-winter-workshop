//! Buyer side of scripts/buy-confidential. The local wallet controller owns
//! the bank checks and voucher transport. Only the encrypted DPW stream
//! reaches the compute connection. Stdout is reserved for DTIK during buy.
#[path = "private_step/delivery.rs"]
mod delivery;

use dark_pouw::xof::SeedSource;
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey};
use dreggference_node::{
    bonsai_engine::{
        generate_greedy_verifiable, BonsaiGgufModel, BonsaiProjStats, BonsaiProjectionBackend,
        BonsaiPtq1Weight, VerifiableGenerationResult, VerifiableTokenMode,
    },
    dpw_packed_gpu::{DpwPackedGpuClient, DpwPackedGpuConfig, DpwPackedQAuthConfig},
    dsketch::{build_dsketch_from_loaded, DsketchBuildSpec, DsketchReader, SketchMacKey},
    gguf_import::ScaleQuantMode,
    inference::InferenceError,
    paid_service::{config, PaidModel},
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
const PROJECTIONS: u64 = GROUP * TICKS;
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
const USAGE: &str = "confidential_buyer prepare PROMPT [--ids] | buy PROMPT NEW_OUTBOX [--ids] | verify PROMPT OUTBOX [--ids]";

fn read_fixed<const N: usize>(r: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    r.read_exact(&mut bytes)?;
    Ok(bytes)
}

struct Lease {
    payer: ShieldedPayWordPayer,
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
        if ticks != TICKS
            || slot >= expiry
            || worker == buyer
            || [*seed, scope, leaf, worker, buyer, root, *nonce].contains(&[0; 32])
        {
            return Err("expected a fresh, funded four-tick buyer lease".into());
        }
        let payer = ShieldedPayWordPayer::new(*seed, scope, ticks, price, expiry, worker, buyer)
            .map_err(|_| "invalid funded terms")?;
        if payer.terms().pay_root != root {
            return Err("buyer opening disagrees with funded PayWord root".into());
        }
        Ok(Self {
            payer,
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
        if verified != tick * GROUP || tick > TICKS {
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

// The GGUF uses the GPT-2 byte alphabet. Map bytes before calling its
// longest-vocabulary matcher so UTF-8 survives byte fallback. Exact
// tokenizations from another tokenizer can use --ids instead.
fn alphabet() -> [char; 256] {
    let mut next = 256;
    std::array::from_fn(|b| match b {
        33..=126 | 161..=172 | 174..=255 => b as u8 as char,
        _ => {
            next += 1;
            char::from_u32(next - 1).unwrap()
        }
    })
}

fn decode(model: &BonsaiGgufModel, tokens: &[u32]) -> Result<Vec<u8>> {
    let table = alphabet();
    let vocab = model.tokenizer_tokens.as_ref().ok_or("missing tokenizer")?;
    let mut out = Vec::new();
    for &id in tokens {
        for c in vocab.get(id as usize).ok_or("unknown token")?.chars() {
            out.push(
                table
                    .iter()
                    .position(|&x| x == c)
                    .ok_or("unknown byte token")? as u8,
            );
        }
    }
    Ok(out)
}

fn prompt(model: &BonsaiGgufModel, path: &Path, ids: bool) -> Result<Vec<u32>> {
    let f = fs::File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    if !f.metadata()?.is_file() {
        return Err("expected a local prompt file".into());
    }
    let mut bytes = Zeroizing::new(Vec::new());
    f.take(16_385).read_to_end(&mut bytes)?;
    if bytes.is_empty() || bytes.len() > 16_384 {
        return Err("expected a nonempty prompt file up to 16 KiB".into());
    }
    let tokens = if ids {
        serde_json::from_slice::<Vec<u32>>(&bytes)
            .map_err(|_| "expected a JSON array of token IDs")?
    } else {
        std::str::from_utf8(&bytes).map_err(|_| "expected UTF-8 prompt text")?;
        let table = alphabet();
        let text: String = bytes.iter().map(|&b| table[b as usize]).collect();
        let tokens = model.tokenize_text(&text);
        if decode(model, &tokens)? != *bytes {
            return Err("prompt failed tokenizer round trip, supply exact IDs with --ids".into());
        }
        tokens
    };
    if !(1..=256).contains(&tokens.len())
        || tokens
            .iter()
            .any(|&id| id as usize >= model.config.vocab_size)
    {
        return Err("expected 1 to 256 tokens in the pinned vocabulary".into());
    }
    Ok(tokens)
}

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
    lease: Lease,
    outbox: &'a Path,
    verified: u64,
}

impl<'a> Service<'a> {
    fn connect(model: &BonsaiGgufModel, sketch: &Sketch, outbox: &'a Path) -> Result<Self> {
        let ed = pin("DPW_WORKER_ED448_PK")?;
        Ed448VerifyingKey::from_bytes(ed).map_err(|_| "invalid worker Ed448 key")?;
        let pq = pin("DPW_WORKER_MLDSA44_HASH")?;
        let port: u16 = env::var("POOL5_PORT")?.parse()?;
        let lease = Lease::read(&mut io::stdin().lock())?;
        let cfg = DpwPackedGpuConfig {
            packed_rows: 1,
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
        client.load_dsketch(&sketch.dir.join("packed"), &sketch.key)?;
        for (i, w) in model.trunk_only_weights().iter().enumerate() {
            client.register_manifest_index(&w.name, i as u32);
            client.register_cached_ptq1(w, i as u32, &sketch.dir)?;
        }
        if client.stats().dsketch_hits != PROJECTIONS {
            return Err("incomplete private registration".into());
        }
        Ok(Self {
            client,
            lease,
            outbox,
            verified: 0,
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

// A one-token prompt also has one row, but its entire prefill must stay
// on the buyer. Distinguish passes by order instead of row count.
#[derive(Default)]
struct Generation<'a> {
    service: Option<Service<'a>>,
    pass: usize,
}

impl BonsaiProjectionBackend for Generation<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> std::result::Result<(), InferenceError> {
        Ok(())
    }
    fn begin_step(&mut self, rows: usize) -> std::result::Result<(), InferenceError> {
        self.pass += 1;
        if let Some(s) = &mut self.service {
            match (self.pass, rows) {
                (1, _) => (),
                (2, 1) => s.client.begin_step(1)?,
                _ => return Err(InferenceError::Gguf("unexpected decode shape".into())),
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
        let Some(s) = self.service.as_mut().filter(|_| self.pass == 2) else {
            return w.apply_col_quant_rows(x, rows, MODE, 10);
        };
        let y = s.client.project_rotated(w, x, rows)?;
        let n = s.verified + 1;
        let stats = s.client.stats();
        if rows != 1
            || n > PROJECTIONS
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
        s.verified = n;
        if n % GROUP == 0 && n != PROJECTIONS {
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

fn generate(
    model: &BonsaiGgufModel,
    prompt: &[u32],
    run: &mut Generation<'_>,
) -> Result<VerifiableGenerationResult> {
    Ok(generate_greedy_verifiable(
        model,
        run,
        prompt,
        2,
        &config(),
        Some((MODE, 10)),
        VerifiableTokenMode::ChunkBuf,
    )?)
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let mode = args.next().ok_or(USAGE)?;
    let file = PathBuf::from(args.next().ok_or(USAGE)?);
    let outbox = match mode.to_str() {
        Some("prepare") => None,
        Some("buy" | "verify") => Some(PathBuf::from(args.next().ok_or(USAGE)?)),
        _ => return Err(USAGE.into()),
    };
    let ids = match args.next() {
        None => false,
        Some(s) if s == "--ids" && args.next().is_none() => true,
        _ => return Err(USAGE.into()),
    };
    let path =
        PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").ok_or("missing DREGG_BONSAI_2B_GGUF")?);
    let model = PaidModel::load(&path)?.into_weights();
    let prompt = prompt(&model, &file, ids)?;
    let Some(outbox) = outbox else {
        Sketch::open(&model, true)?;
        eprintln!("Private projection checks ready");
        return Ok(());
    };
    let pin = outbox.join("result.pin");
    if mode == "verify" {
        let replay = generate(&model, &prompt, &mut Generation::default())?;
        delivery::verify(&outbox.join("result.bin"), &pin, &replay)?;
        let tokens = replay.generation.generated_tokens;
        let bytes = decode(&model, &tokens)?;
        println!(
            "{}",
            serde_json::json!({"tokens":tokens,"text":String::from_utf8_lossy(&bytes)})
        );
        return Ok(());
    }

    let sketch = Sketch::open(&model, false)?;
    fs::DirBuilder::new().mode(0o700).create(&outbox)?;
    let mut run = Generation {
        service: Some(Service::connect(&model, &sketch, &outbox)?),
        pass: 0,
    };
    let got = generate(&model, &prompt, &mut run)?;
    let mut service = run.service.take().ok_or("missing funded session")?;
    if service.verified != PROJECTIONS || service.lease.acknowledged != TICKS - 1 {
        return Err("incomplete remote decode".into());
    }
    let replay = generate(&model, &prompt, &mut Generation::default())?;
    if got.transcript != replay.transcript
        || got.generation.generated_tokens != replay.generation.generated_tokens
    {
        return Err("encrypted continuation disagrees with independent local replay".into());
    }
    delivery::publish(&outbox, &pin, service.lease.leaf, &got)?;
    service.release()?;
    eprintln!("Verified 96 encrypted projections and acknowledged four PayWord ticks");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordVerifier;

    fn handoff() -> Vec<u8> {
        let payer =
            ShieldedPayWordPayer::new([1; 32], [2; 32], 4, 1, 500, [4; 32], [5; 32]).unwrap();
        let mut bytes = [
            [1; 32],
            [2; 32],
            [3; 32],
            [4; 32],
            [5; 32],
            payer.terms().pay_root,
        ]
        .concat();
        for n in [4u64, 1, 500, 10] {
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
}
