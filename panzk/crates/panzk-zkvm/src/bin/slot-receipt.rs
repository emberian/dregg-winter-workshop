//! `slot-receipt`: one Solana slot's receipt as a file, and its receiver
//! (`panzk_zkvm::solana_slot`; features `full` and `lean-native`, which links the Lean receiver).
//!
//! ```sh
//! slot-receipt prove   --root <repo> --slot 482658308 --carrier 482658310 --bank-dir <dirs> -o <file>
//!                      [--level everyday-80|standard-128] [--deterministic-seed N]
//! slot-receipt receive <file> --root <repo> --slot 482658308 --carrier 482658310 --bank-dir <dirs>
//!                      [--level everyday-80|standard-128] [--repeat N]
//! ```
//!
//! `--level` is the receipt's security level ([`panzk_zkvm::solana_slot::Level`]; `everyday-80`
//! when absent): the prover's and the receiver's must be the same, and a receiver refuses a receipt
//! of the other level. `prove` draws its proofs' randomness from the operating system
//! (`XofRng::from_os`). `--deterministic-seed N` (a byte) replaces that with a fixed seed, so that
//! two runs write the same bytes: for a measurement or a vector, never for a receipt that leaves
//! the prover.
//!
//! `prove` reads the slot's captured data ([`Capture`]) and writes the receipt's bytes
//! ([`SlotReceipt::to_bytes`]). `receive` reads only what a receiver holds from the same capture
//! (the epoch's stake rows and the shred version from the carrier's footer, the parent's bank hash
//! and last blockhash, the slot's bank key) and the file, and prints the statement or the refusal,
//! with the file's bytes and the receive's milliseconds by part. `--repeat` receives the file that
//! many times in one process.
//!
//! One `prove` is one process, so it builds each elliptic-curve FFT domain its sidecar proofs
//! commit on (`dsig_sidecar::field`'s per-process cache: about 1.5 s each for the epoch table's and
//! the Ed25519 batch's at 8 threads, about 3 s of a 16 s receipt on persvati). A long-running
//! prover (the stream harness, the GPU service) builds them once and does not pay that per slot.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
use std::path::PathBuf;
use std::time::Instant;

use dsig_field::rng::XofRng;
use panzk_zkvm::solana_slot::{Capture, Everyday80, Level, ProveMs, Receiver, Standard128};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

struct Args {
    file: Option<PathBuf>,
    capture: Capture,
    repeat: usize,
    /// `Some` only under `--deterministic-seed`.
    seed: Option<u8>,
    standard128: bool,
}

fn args(mut it: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut a = Args {
        file: None,
        capture: Capture { root: PathBuf::from("."), slot: 482_658_308, carrier: 482_658_310, bank_dirs: String::new() },
        repeat: 1,
        seed: None,
        standard128: false,
    };
    while let Some(x) = it.next() {
        let mut val = || it.next().ok_or(format!("{x} wants a value"));
        match x.as_str() {
            "--root" => a.capture.root = PathBuf::from(val()?),
            "--slot" => a.capture.slot = val()?.parse().map_err(|e| format!("--slot: {e}"))?,
            "--carrier" => a.capture.carrier = val()?.parse().map_err(|e| format!("--carrier: {e}"))?,
            "--bank-dir" => a.capture.bank_dirs = val()?,
            "--repeat" => a.repeat = val()?.parse().map_err(|e| format!("--repeat: {e}"))?,
            "--deterministic-seed" => a.seed = Some(val()?.parse().map_err(|e| format!("--deterministic-seed: {e}"))?),
            "--level" => {
                a.standard128 = match val()?.as_str() {
                    "everyday-80" | "80" => false,
                    "standard-128" | "128" => true,
                    l => return Err(format!("--level {l}: everyday-80 or standard-128")),
                }
            }
            "-o" => a.file = Some(PathBuf::from(val()?)),
            f if !f.starts_with('-') && a.file.is_none() => a.file = Some(PathBuf::from(f)),
            f => return Err(format!("unknown argument {f}")),
        }
    }
    Ok(a)
}

fn prove<L: Level>(a: &Args) -> Result<(), String> {
    let c = &a.capture;
    let out = a.file.as_ref().ok_or("prove wants -o <file>")?;
    let t = Instant::now();
    let ranks = c.ranks()?;
    let cert = c.certificate(c.carrier, ranks)?;
    let prover = c.prover::<L>(ranks, &cert, c.bank()?)?;
    let shared = c.shared(&cert, |_, _| ())?;
    let setup = t.elapsed().as_secs_f64();
    let (mut rng, randomness) = match a.seed {
        None => (XofRng::from_os().map_err(|e| format!("the operating system's randomness: {e}"))?, "the operating system's"),
        Some(seed) => (XofRng::from_seed([seed; 32]), "a fixed seed (--deterministic-seed): reproducible, not for a receipt that leaves the prover"),
    };
    let (receipt, ms) = prover.prove(shared, &mut rng)?;
    let bytes = prover.receipt_bytes(&receipt);
    std::fs::write(out, &bytes).map_err(|e| format!("{}: {e}", out.display()))?;
    println!(
        "slot {} proved at {} (layouts and inputs {setup:.1} s), {} bytes written to {}; randomness: {randomness}",
        c.slot,
        L::name(),
        bytes.len(),
        out.display()
    );
    for (n, m) in ProveMs::NAMES.iter().zip(ms.0) {
        println!("  {n:<24} {m:>10.1} ms");
    }
    Ok(())
}

fn receive<L: Level>(a: &Args) -> Result<(), String> {
    let c = &a.capture;
    let file = a.file.as_ref().ok_or("receive wants <file>")?;
    let t = Instant::now();
    let ranks = c.ranks()?;
    let cert = c.certificate(c.carrier, ranks)?;
    let held = c.held(cert.shred_version.into())?;
    let held_bytes = held.byte_len();
    let slcl = c.bank()?.slcl;
    let receiver = Receiver::<L>::new(held, ranks, &slcl)?;
    let setup = t.elapsed().as_secs_f64() * 1e3;
    println!(
        "receiver at {}: {held_bytes} B of schedule and checkpoint ({ranks} ranked voters), the bank key {} B (read from --bank-dir, \
         not derived from the block's shape here); layouts {setup:.0} ms",
        L::name(),
        slcl.len()
    );
    let receipt = std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    for run in 1..=a.repeat {
        match receiver.receive_bytes(&receipt) {
            Err(e) => {
                println!("receive {run}: refused: {e}");
                return Err("refused".into());
            }
            Ok((st, ms, b)) => {
                println!(
                    "receive {run}: slot {} block {} bank {} last {} signatures {}",
                    st.slot,
                    hex(&st.block),
                    hex(&st.bank),
                    hex(&st.last),
                    st.signatures
                );
                println!("  {:<40} {:>10} {:>10} {:>16}", "part", "bytes", "ms", "instructions");
                let i = ms.instructions;
                let rows: [(&str, usize, f64, Option<u64>); 10] = [
                    ("frame (tag, counts, lengths)", b.frame, f64::NAN, None),
                    ("decode (read and decode the proofs)", 0, ms.decode, Some(i[0])),
                    ("certificate and BlockId opening", b.certificate_and_opening, f64::NAN, None),
                    ("entries and transactions", b.entries, f64::NAN, None),
                    ("Lean receive (shared fields)", 0, ms.lean, Some(i[1])),
                    ("epoch key table proof", b.epoch, ms.epoch, Some(i[2])),
                    ("certificate proofs (+ H)", b.certificate, ms.certificate, Some(i[3])),
                    ("Ed25519 batches (+ k)", b.signatures, ms.signatures, Some(i[4])),
                    ("bank step", b.bank, ms.bank, Some(i[5])),
                    ("whole receipt", b.total(), ms.total(), Some(i[..6].iter().sum())),
                ];
                for (part, bytes, m, n) in rows {
                    let n = n.map_or(String::new(), |n| n.to_string());
                    println!("  {part:<40} {bytes:>10} {m:>10.1} {n:>16}");
                }
                println!("  signature batch layouts (not in the total): {:.1} ms, {} instructions", ms.setup, ms.instructions[6]);
            }
        }
    }
    Ok(())
}

fn main() {
    let mut it = std::env::args().skip(1);
    let cmd = it.next().unwrap_or_default();
    let r = args(it).and_then(|a| match (cmd.as_str(), a.standard128) {
        ("prove", false) => prove::<Everyday80>(&a),
        ("prove", true) => prove::<Standard128>(&a),
        ("receive", false) => receive::<Everyday80>(&a),
        ("receive", true) => receive::<Standard128>(&a),
        _ => Err("usage: slot-receipt prove|receive ... (see the module doc)".into()),
    });
    if let Err(e) = r {
        eprintln!("slot-receipt: {e}");
        std::process::exit(1);
    }
}
