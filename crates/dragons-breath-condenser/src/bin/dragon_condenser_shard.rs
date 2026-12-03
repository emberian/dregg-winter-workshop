//! One condenser shard of the rival-vendor triad (see `dragons_breath_condenser::condenser_net`).
//!
//! `dragon_condenser_shard --vendor snp|tdx|nitro --attest fixture [--listen HOST:PORT] [--sessions N]
//! [--transcript PREFIX] [--pid-file PATH]`
//!
//! Prints `LISTENING <addr>` once bound. `--attest fixture` is the only evidence source: synthetic reports
//! under published test keys, which prove nothing about hardware. `--transcript PREFIX` writes everything the
//! shard holds or is sent in session `n` to `PREFIX.n`.

use std::io::Write;
use std::net::TcpListener;
use std::process::ExitCode;

use dragons_breath_condenser::condenser_net::{FixtureAttestor, Shard};
use dragons_breath_condenser::tee_triad::Vendor;

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut vendor = None;
    let mut attest = None;
    let mut listen = "127.0.0.1:0".to_string();
    let mut sessions: Option<usize> = None;
    let mut transcript = None;
    let mut pid_file = None;
    let mut it = args.into_iter();
    while let Some(flag) = it.next() {
        let value = it.next().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--vendor" => {
                vendor = Some(match value.as_str() {
                    "snp" => Vendor::AmdSevSnp,
                    "tdx" => Vendor::IntelTdx,
                    "nitro" => Vendor::AwsNitro,
                    v => return Err(format!("unknown vendor {v}")),
                })
            }
            "--attest" => attest = Some(value),
            "--listen" => listen = value,
            "--sessions" => sessions = Some(value.parse().map_err(|_| "--sessions needs a number")?),
            "--transcript" => transcript = Some(value),
            "--pid-file" => pid_file = Some(value),
            f => return Err(format!("unknown flag {f}")),
        }
    }
    let vendor = vendor.ok_or("--vendor is required")?;
    if attest.as_deref() != Some("fixture") {
        return Err("--attest fixture is required: no hardware evidence source is implemented".into());
    }
    let listener = TcpListener::bind(&listen).map_err(|e| format!("bind {listen}: {e}"))?;
    let addr = listener.local_addr().map_err(|e| e.to_string())?;
    if let Some(p) = pid_file {
        std::fs::write(&p, format!("{}\n", std::process::id())).map_err(|e| format!("{p}: {e}"))?;
    }
    println!("LISTENING {addr}");
    std::io::stdout().flush().map_err(|e| e.to_string())?;
    let mut shard = Shard::new(listener, FixtureAttestor(vendor));
    let mut n = 0;
    while sessions.is_none_or(|s| n < s) {
        let file = match &transcript {
            Some(p) => Some(std::fs::File::create(format!("{p}.{n}")).map_err(|e| format!("{p}.{n}: {e}"))?),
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

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("dragon_condenser_shard: {e}");
            ExitCode::FAILURE
        }
    }
}
