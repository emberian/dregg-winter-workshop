//! One condenser shard of the rival-vendor triad (see `dragons_breath_condenser::condenser_net`).
//!
//! In local testing builds compiled with `--features insecure-synthetic-pki`:
//! `dragon_condenser_shard --vendor snp|tdx|nitro --evidence-pki DIR
//! --pin-anchor snp=ROOT --pin-anchor tdx=ROOT --pin-anchor nitro=ROOT
//! [--listen HOST:PORT] [--sessions N] [--transcript PREFIX] [--pid-file PATH]
//! [--hello-client-pk HEX]...`
//!
//! With `--hello-client-pk` the shard answers only `HELLO`s signed by one of those Ed448 keys; every
//! `HELLO` is rate-limited before a TEE quote is produced.
//!
//! Default production builds refuse synthetic PKI flags and require hardware enclave attestation.

use std::process::ExitCode;

#[cfg(feature = "insecure-synthetic-pki")]
fn run() -> Result<(), String> {
    use std::io::Write;
    use std::net::TcpListener;
    use std::path::PathBuf;

    use std::time::Duration;

    use dragons_breath_condenser::condenser_net::{HelloGate, PkiAttestor, Shard, TEST_BINS};
    use dragons_breath_condenser::net_pool::decode_verifying_key_hex;
    use dragons_breath_condenser::tee_triad::{sha384, TrustAnchors, Vendor};

    fn parse_vendor(value: &str) -> Result<Vendor, String> {
        match value {
            "snp" => Ok(Vendor::AmdSevSnp),
            "tdx" => Ok(Vendor::IntelTdx),
            "nitro" => Ok(Vendor::AwsNitro),
            v => Err(format!("unknown vendor {v}")),
        }
    }

    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut vendor = None;
    let mut pki_dir: Option<PathBuf> = None;
    let mut anchors = TrustAnchors::default();
    let mut listen = "127.0.0.1:0".to_string();
    let mut sessions: Option<usize> = None;
    let mut transcript = None;
    let mut pid_file = None;
    let mut hello_clients = Vec::new();
    let mut it = args.into_iter();
    while let Some(flag) = it.next() {
        let value = it.next().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--vendor" => vendor = Some(parse_vendor(&value)?),
            "--evidence-pki" => pki_dir = Some(PathBuf::from(value)),
            "--pin-anchor" => {
                let (v, path) = value
                    .split_once('=')
                    .ok_or("--pin-anchor expects vendor=path")?;
                let v = parse_vendor(v)?;
                let raw = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
                let der = tee_verify_core::root_certificate(&raw)
                    .map_err(|e| format!("{path}: {e}"))?;
                anchors.insert(v, der);
            }
            "--listen" => listen = value,
            "--sessions" => sessions = Some(value.parse().map_err(|_| "--sessions needs a number")?),
            "--transcript" => transcript = Some(value),
            "--pid-file" => pid_file = Some(value),
            "--hello-client-pk" => hello_clients.push(decode_verifying_key_hex(&value)?),
            f => return Err(format!("unknown flag {f}")),
        }
    }
    let vendor = vendor.ok_or("--vendor is required")?;
    let pki_dir = pki_dir.ok_or("--evidence-pki DIR is required")?;
    let bin_idx = match vendor {
        Vendor::AmdSevSnp => 0,
        Vendor::IntelTdx => 1,
        Vendor::AwsNitro => 2,
    };
    let attestor = PkiAttestor::load(
        vendor,
        &pki_dir,
        sha384(TEST_BINS[bin_idx]),
        anchors,
        PkiAttestor::default_test_measurements(),
    )?;

    let listener = TcpListener::bind(&listen).map_err(|e| format!("bind {listen}: {e}"))?;
    let addr = listener.local_addr().map_err(|e| e.to_string())?;
    if let Some(p) = pid_file {
        std::fs::write(&p, format!("{}\n", std::process::id())).map_err(|e| format!("{p}: {e}"))?;
    }
    println!("LISTENING {addr}");
    std::io::stdout().flush().map_err(|e| e.to_string())?;
    let gate = if hello_clients.is_empty() {
        HelloGate::default()
    } else {
        HelloGate::authenticated(hello_clients, 16, Duration::from_millis(250))
    };
    let mut shard = Shard::new(listener, attestor).with_hello_gate(gate);
    let mut n = 0;
    while sessions.is_none_or(|s| n < s) {
        let file = match &transcript {
            Some(p) => Some(
                std::fs::File::create(format!("{p}.{n}"))
                    .map_err(|e| format!("{p}.{n}: {e}"))?,
            ),
            None => None,
        };
        match shard.serve_session(file) {
            Ok(()) => eprintln!("shard {vendor:?}: session {n} done"),
            Err(e) if sessions.is_some() => return Err(format!("session {n}: {e}")),
            Err(e) => eprintln!("shard {vendor:?}: session {n}: {e}"),
        }
        n += 1;
    }
    Ok(())
}

#[cfg(not(feature = "insecure-synthetic-pki"))]
fn run() -> Result<(), String> {
    Err("dragon_condenser_shard requires hardware enclave attestation in default production builds (rebuild with --features insecure-synthetic-pki for local synthetic PKI testing)".into())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("dragon_condenser_shard: {e}");
            ExitCode::FAILURE
        }
    }
}
