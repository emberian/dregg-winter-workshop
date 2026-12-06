//! One strip worker. Holds only the coded strips a client loads into it, answers `q C_task` and signs
//! every answer.
//!
//! ```text
//! dragon_worker --task N [--listen ADDR] [--key-seed S] [--drop-prob P] [--corrupt-prob P]
//!               [--delay-ms MS] [--exit-on-stdin-eof]
//! ```
//! Prints `LISTENING <addr> <hex-verifying-key>` on stdout once bound. The fault flags make the
//! worker stay silent, sign corrupted answers or answer late, for adversarial tests.

use std::io::{Read, Write};
use std::net::TcpListener;
use std::time::Duration;

use dragons_breath_condenser::net_pool::{encode_verifying_key_hex, serve, WorkerConfig};
use ed25519_dalek::SigningKey;

fn run() -> Result<(), String> {
    let (mut task, mut listen) = (None, "127.0.0.1:0".to_string());
    let (mut seed, mut drop_prob, mut corrupt_prob, mut delay_ms) = (None::<u64>, 0.0f64, 0.0f64, 0u64);
    let mut exit_on_eof = false;
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut val = |name: &str| it.next().ok_or_else(|| format!("{name} needs a value"));
        let num = |name: &str, v: String| v.parse::<f64>().map_err(|e| format!("{name}: {e}"));
        match flag.as_str() {
            "--task" => task = Some(val("--task")?.parse::<u32>().map_err(|e| format!("--task: {e}"))?),
            "--listen" => listen = val("--listen")?,
            "--key-seed" => seed = Some(val("--key-seed")?.parse().map_err(|e| format!("--key-seed: {e}"))?),
            "--drop-prob" => drop_prob = num("--drop-prob", val("--drop-prob")?)?,
            "--corrupt-prob" => corrupt_prob = num("--corrupt-prob", val("--corrupt-prob")?)?,
            "--delay-ms" => delay_ms = val("--delay-ms")?.parse().map_err(|e| format!("--delay-ms: {e}"))?,
            "--exit-on-stdin-eof" => exit_on_eof = true,
            "-h" | "--help" => {
                println!("usage: dragon_worker --task N [--listen ADDR] [--key-seed S] [--drop-prob P] [--corrupt-prob P] [--delay-ms MS] [--exit-on-stdin-eof]");
                return Ok(());
            }
            other => return Err(format!("unknown argument {other}")),
        }
    }
    let task = task.ok_or("--task is required")?;
    let mut key_bytes = [0u8; 32];
    match seed {
        Some(s) => {
            key_bytes[..8].copy_from_slice(&s.to_le_bytes());
            key_bytes[8..12].copy_from_slice(&task.to_le_bytes());
        }
        None => getrandom::getrandom(&mut key_bytes).map_err(|e| e.to_string())?,
    }
    let cfg = WorkerConfig {
        task,
        key: SigningKey::from_bytes(&key_bytes),
        drop_prob,
        corrupt_prob,
        delay: Duration::from_millis(delay_ms),
    };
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
    serve(listener, cfg).map_err(|e| e.to_string())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(2);
    }
}
