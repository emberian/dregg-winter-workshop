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
//! Default production builds refuse synthetic PKI flags. They can verify a captured Intel TDX
//! quote against operator-supplied signed collateral:
//! `dragon_condenser_shard --verify-tdx-quote QUOTE --tdx-collateral-json COLLATERAL.json`
//! or `--verify-snp-report REPORT --snp-vcek VCEK --snp-ask ASK --snp-ark ARK
//! --snp-crl-der ARK.crl --snp-crl-der ASK.crl`.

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
    use dragons_breath_condenser::tee_triad::{Evidence, TriadPolicy, VerifyTime};

    fn read(path: &str) -> Result<Vec<u8>, String> {
        std::fs::read(path).map_err(|e| format!("{path}: {e}"))
    }
    fn required(path: Option<String>, flag: &str) -> Result<String, String> {
        path.ok_or_else(|| format!("{flag} PATH is required for SNP evidence verification"))
    }

    let mut tdx_quote_path = None;
    let mut collateral_path = None;
    let mut snp_report_path = None;
    let mut snp_vcek_path = None;
    let mut snp_ask_path = None;
    let mut snp_ark_path = None;
    let mut snp_crl_paths = Vec::new();
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let value = it.next().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--verify-tdx-quote" => tdx_quote_path = Some(value),
            "--tdx-collateral-json" => collateral_path = Some(value),
            "--verify-snp-report" => snp_report_path = Some(value),
            "--snp-vcek" => snp_vcek_path = Some(value),
            "--snp-ask" => snp_ask_path = Some(value),
            "--snp-ark" => snp_ark_path = Some(value),
            "--snp-crl-der" => snp_crl_paths.push(value),
            other => return Err(format!("unknown production flag {other}")),
        }
    }
    let mut snp_crls = Vec::with_capacity(snp_crl_paths.len());
    for path in snp_crl_paths {
        snp_crls.push(read(&path)?);
    }
    let time = VerifyTime::now()?;
    let att = match (tdx_quote_path, snp_report_path) {
        (Some(quote_path), None) => {
            if snp_vcek_path.is_some()
                || snp_ask_path.is_some()
                || snp_ark_path.is_some()
                || !snp_crls.is_empty()
            {
                return Err("SNP evidence/CRL flags require --verify-snp-report".into());
            }
            let collateral_path = collateral_path.ok_or(
                "--tdx-collateral-json PATH is required: production TDX never runs without signed collateral",
            )?;
            let collateral_json = std::fs::read_to_string(&collateral_path)
                .map_err(|e| format!("{collateral_path}: {e}"))?;
            let policy = TriadPolicy::production_with_collateral(
                [0u8; 32],
                std::collections::BTreeMap::new(),
                time,
                &collateral_json,
                &[],
            )?;
            policy
                .verify_attestation(&Evidence::Tdx(read(&quote_path)?))
                .map_err(|e| e.to_string())?
        }
        (None, Some(report_path)) => {
            if collateral_path.is_some() {
                return Err("--tdx-collateral-json requires --verify-tdx-quote".into());
            }
            let evidence = Evidence::SevSnp {
                report: read(&report_path)?,
                vcek: read(&required(snp_vcek_path, "--snp-vcek")?)?,
                ask: read(&required(snp_ask_path, "--snp-ask")?)?,
                ark: read(&required(snp_ark_path, "--snp-ark")?)?,
            };
            let mut policy = TriadPolicy::production(
                [0u8; 32],
                std::collections::BTreeMap::new(),
                time,
            );
            policy.anchors.amd_crls = snp_crls;
            policy
                .verify_attestation(&evidence)
                .map_err(|e| e.to_string())?
        }
        _ => {
            return Err(
                "use exactly one of --verify-tdx-quote PATH or --verify-snp-report PATH for the production client verifier"
                    .into(),
            )
        }
    };
    let measurement = att
        .measurement
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    println!(
        "VERIFIED {:?} MEASUREMENT={measurement} TCB={:?}",
        att.vendor, att.tcb
    );
    Ok(())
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
