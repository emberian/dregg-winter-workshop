//! Private, portable open-weight prefill audit. No sampled-token or payment authority.
use super::audit_rpc::BLOCK;
use super::{PaidModel, Result};
use dreggference_node::bonsai_engine::meter::open_weight;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    fs::{File, OpenOptions},
    io::{self, Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
};

const MAX_REQUEST: u64 = 4096;

fn regular(path: &Path, private: bool) -> Result<File> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() || private && (meta.mode() & 0o077 != 0 || meta.nlink() != 1) {
        return Err("expected a regular input and a private, single-link archive".into());
    }
    Ok(file)
}

fn prompts(path: &Path) -> Result<Vec<Vec<u32>>> {
    let mut raw = Vec::new();
    regular(path, false)?
        .take(MAX_REQUEST + 1)
        .read_to_end(&mut raw)?;
    if raw.len() as u64 > MAX_REQUEST {
        return Err("oversized audit request".into());
    }
    let requests: Vec<Vec<u32>> =
        serde_json::from_slice(&raw).map_err(|_| "expected a JSON array of token-ID arrays")?;
    if requests.is_empty()
        || requests.len() > 4
        || requests.iter().any(Vec::is_empty)
        || requests.iter().map(Vec::len).sum::<usize>() > 8
    {
        return Err("use one to four nonempty prompts and up to eight total token IDs".into());
    }
    Ok(requests)
}

// Compute the same archive pin as the sender while processing the bytes.
// No second pass over an independently mutable file.
#[derive(Default)]
struct Pin {
    digest: Sha256,
    block: Sha256,
    hashes: Vec<[u8; 32]>,
    bytes: u64,
}

impl Pin {
    fn update(&mut self, mut bytes: &[u8]) {
        self.digest.update(bytes);
        while !bytes.is_empty() {
            let room = BLOCK - (self.bytes % BLOCK as u64) as usize;
            let n = room.min(bytes.len());
            self.block.update(&bytes[..n]);
            self.bytes += n as u64;
            bytes = &bytes[n..];
            if n == room {
                self.hashes.push(self.block.finalize_reset().into());
            }
        }
    }
    fn manifest(&mut self) -> [u8; 32] {
        if self.bytes % BLOCK as u64 != 0 {
            self.hashes.push(self.block.finalize_reset().into());
        }
        super::audit_rpc::manifest_pin(self.bytes, std::mem::take(&mut self.hashes))
    }
}
struct Stream<T> {
    inner: T,
    pin: Pin,
}
impl<T> Stream<T> {
    fn new(inner: T) -> Self {
        Self {
            inner,
            pin: Pin::default(),
        }
    }
}
impl<T: Write> Write for Stream<T> {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        let n = self.inner.write(b)?;
        self.pin.update(&b[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}
impl<T: Read> Read for Stream<T> {
    fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(b)?;
        self.pin.update(&b[..n]);
        Ok(n)
    }
}
fn id(bytes: impl AsRef<[u8]>) -> String {
    bs58::encode(bytes.as_ref()).into_string()
}

fn report(mut pin: Pin, result: &[open_weight::Outcome]) -> serde_json::Value {
    let manifest = pin.manifest();
    let rows: Vec<_> = result
        .iter()
        .map(|r| {
            json!({"activation_digest":id(r.activation_digest),
               "logit_digest":id(r.logit_digest),
               "argmax":r.argmax})
        })
        .collect();
    json!({
        "profile":"OWP1", "model_plan":id(super::workshop::BONSAI_PLAN),
        "pin": id(manifest), "archive_sha256":id(pin.digest.finalize()), "archive_bytes":pin.bytes,
        "results":rows,
    })
}

fn prove(model: &Path, input: &Path, path: &Path) -> Result<serde_json::Value> {
    let requests = prompts(input)?;
    if path.try_exists()? {
        return Err("audit archive already exists".into());
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut output = Stream::new(tempfile::NamedTempFile::new_in(parent)?);
    let model = PaidModel::load(model)?;
    let result = open_weight::prove(&model, &requests, &mut output)?;
    output.inner.as_file().sync_all()?;
    output.inner.persist_noclobber(path)?;
    File::open(parent)?.sync_all()?;
    Ok(report(output.pin, &result))
}

fn pairs<'a>(action: &str, args: &'a [String]) -> Result<&'a [[String; 2]]> {
    let (pairs, extra) = args.as_chunks::<2>();
    match action {
        "--audit-prove" | "--audit-verify" if pairs.len() == 1 && extra.is_empty() => Ok(pairs),
        "--audit-verify-many" if (1..=4).contains(&pairs.len()) && extra.is_empty() => Ok(pairs),
        "--audit-verify-many" => {
            Err("expected MODEL and one to four REQUESTS_JSON ARCHIVE pairs".into())
        }
        _ => Err("expected audit-prove or audit-verify MODEL REQUESTS_JSON ARCHIVE".into()),
    }
}

pub(super) fn run(args: &[String]) -> Result<()> {
    let [action, model, files @ ..] = args else {
        return Err("expected audit operation, MODEL and REQUESTS_JSON ARCHIVE pairs".into());
    };
    let pairs = pairs(action, files)?;
    let model = Path::new(model);
    // The portable math worker pool has its own concurrency setting.
    dark_3pc_core::par::set_num_threads(2);
    if action == "--audit-prove" {
        let [input, path] = &pairs[0];
        println!("{}", prove(model, Path::new(input), Path::new(path))?);
        return Ok(());
    }

    let mut requests = Vec::with_capacity(pairs.len());
    let mut streams = Vec::with_capacity(pairs.len());
    for [input, path] in pairs {
        requests.push(prompts(Path::new(input))?);
        streams.push(Stream::new(regular(Path::new(path), true)?));
    }
    let batches: Vec<_> = requests.iter().map(Vec::as_slice).collect();
    let model = PaidModel::load(model)?;
    // Each file gets an independent pin. Publish only after all EOF checks.
    let results = open_weight::verify_many(&model, &batches, &mut streams)?;
    if results.len() != pairs.len() {
        return Err("wrong number of verified archives".into());
    }
    let reports: Vec<_> = streams
        .into_iter()
        .zip(results)
        .map(|(stream, result)| report(stream.pin, &result))
        .collect();
    if action == "--audit-verify-many" {
        println!("{}", serde_json::Value::Array(reports));
    } else {
        println!("{}", reports[0]);
    }
    Ok(())
}

#[test]
fn bounded_archive_pairs_require_complete_arguments() {
    let args: Vec<_> = (0..=10).map(|n| n.to_string()).collect();
    for n in 0..=args.len() {
        let files = &args[..n];
        assert_eq!(
            pairs("--audit-verify-many", files).is_ok(),
            matches!(n, 2 | 4 | 6 | 8)
        );
        for action in ["--audit-prove", "--audit-verify"] {
            assert_eq!(pairs(action, files).is_ok(), n == 2);
        }
    }
    assert!(pairs("--unknown", &args[..2]).is_err());
}

#[test]
fn bounded_request_accepts_unequal_prompts_and_rejects_empty_rows() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let f = tmp.path().join("requests");
    for bad in [
        "[]",
        "[[]]",
        "[[1],[]]",
        "[[1,2,3,4,5,6,7,8,9]]",
        "[[1],[2],[3],[4],[5]]",
        "[[1.5]]",
    ] {
        std::fs::write(&f, bad)?;
        assert!(prompts(&f).is_err());
    }
    std::fs::write(&f, "[[1],[2,3],[4,5,6,7]]")?;
    assert_eq!(prompts(&f)?.len(), 3);
    Ok(())
}
