//! One strip worker. Holds only the coded strips its operator loads into it, answers `q C_task`,
//! authenticates transport over `DRGNET01` (`X448 + ML-KEM-768 + Ed448`), and signs every answer
//! with its static Ed448 key under `DRGSLSH1`.
//!
//! ```text
//! dragon_worker --task N --operator-pk HEX [--listen ADDR] [--key-seed S] [--max-store-mib M]
//!               [--drop-prob P] [--corrupt-prob P] [--delay-ms MS] [--exit-on-stdin-eof]
//! dragon_worker --task N --insecure-dev-open ...
//! ```
//! `--operator-pk` pins the one client (114-hex Ed448 verifying key, `pq_root = 0`) allowed to
//! open a session, LOAD and QUERY. `--insecure-dev-open` serves any client without
//! authentication, for local experiments only; one of the two is required.
//! Prints `LISTENING <addr> <114-hex-ed448-verifying-key>` on stdout once bound. The fault flags
//! make the worker stay silent, sign corrupted answers or answer late, for adversarial tests.

use std::io::{Read, Write};
use std::net::TcpListener;
use std::time::Duration;

use dragons_breath_condenser::net_pool::{
    decode_verifying_key_hex, encode_verifying_key_hex, serve_unauthenticated_dev,
    serve_with_pinned_client, WorkerConfig,
};
use dregg_id::ed448::{Ed448SigningKey, SECRET_KEY_LEN};
use dregg_id::node::OperatorId;

const USAGE: &str = "usage: dragon_worker --task N (--operator-pk HEX | --insecure-dev-open) [--listen ADDR] [--key-seed S] [--max-store-mib M] [--drop-prob P] [--corrupt-prob P] [--delay-ms MS] [--exit-on-stdin-eof]";

fn run() -> Result<(), String> {
    let (mut task, mut listen) = (None, "127.0.0.1:0".to_string());
    let (mut seed, mut drop_prob, mut corrupt_prob, mut delay_ms) = (None::<u64>, 0.0f64, 0.0f64, 0u64);
    let mut exit_on_eof = false;
    let mut operator = None;
    let mut dev_open = false;
    let mut max_store_mib = None::<usize>;
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut val = |name: &str| it.next().ok_or_else(|| format!("{name} needs a value"));
        let num = |name: &str, v: String| v.parse::<f64>().map_err(|e| format!("{name}: {e}"));
        match flag.as_str() {
            "--task" => task = Some(val("--task")?.parse::<u32>().map_err(|e| format!("--task: {e}"))?),
            "--listen" => listen = val("--listen")?,
            "--key-seed" => seed = Some(val("--key-seed")?.parse().map_err(|e| format!("--key-seed: {e}"))?),
            "--operator-pk" => operator = Some(decode_verifying_key_hex(&val("--operator-pk")?)?),
            "--insecure-dev-open" => dev_open = true,
            "--max-store-mib" => {
                max_store_mib = Some(val("--max-store-mib")?.parse().map_err(|e| format!("--max-store-mib: {e}"))?)
            }
            "--drop-prob" => drop_prob = num("--drop-prob", val("--drop-prob")?)?,
            "--corrupt-prob" => corrupt_prob = num("--corrupt-prob", val("--corrupt-prob")?)?,
            "--delay-ms" => delay_ms = val("--delay-ms")?.parse().map_err(|e| format!("--delay-ms: {e}"))?,
            "--exit-on-stdin-eof" => exit_on_eof = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(());
            }
            other => return Err(format!("unknown argument {other}")),
        }
    }
    let task = task.ok_or("--task is required")?;
    match (&operator, dev_open) {
        (Some(_), true) => return Err("--operator-pk and --insecure-dev-open are exclusive".into()),
        (None, false) => {
            return Err(format!(
                "refusing to serve unauthenticated LOAD/QUERY: pass --operator-pk or --insecure-dev-open\n{USAGE}"
            ))
        }
        _ => {}
    }
    let key = match seed {
        Some(s) => {
            let mut h = blake3::Hasher::new();
            h.update(b"dragon-worker/ed448-seed/v1");
            h.update(&s.to_le_bytes());
            h.update(&task.to_le_bytes());
            let mut key_bytes = [0u8; SECRET_KEY_LEN];
            h.finalize_xof().fill(&mut key_bytes);
            Ed448SigningKey::from_seed(key_bytes)
        }
        None => Ed448SigningKey::generate(),
    };
    let mut cfg = WorkerConfig::new(task, key);
    cfg.drop_prob = drop_prob;
    cfg.corrupt_prob = corrupt_prob;
    cfg.delay = Duration::from_millis(delay_ms);
    if let Some(mib) = max_store_mib {
        cfg.limits.max_store_bytes = mib.checked_mul(1 << 20).ok_or("--max-store-mib overflows")?;
    }

    let listener = TcpListener::bind(&listen).map_err(|e| format!("bind {listen}: {e}"))?;
    let vk_hex = encode_verifying_key_hex(&cfg.key.verifying_key());
    println!("LISTENING {} {}", listener.local_addr().map_err(|e| e.to_string())?, vk_hex);
    std::io::stdout().flush().map_err(|e| e.to_string())?;
    if exit_on_eof {
        // The spawning client holds our stdin; when it goes away, so do we.
        std::thread::spawn(|| {
            let mut sink = [0u8; 64];
            while matches!(std::io::stdin().read(&mut sink), Ok(n) if n > 0) {}
            std::process::exit(0);
        });
    }
    match operator {
        Some(vk) => serve_with_pinned_client(listener, cfg, OperatorId::derive(&vk, &[0u8; 32]), Some(vk)),
        None => serve_unauthenticated_dev(listener, cfg),
    }
    .map_err(|e| e.to_string())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(2);
    }
}
