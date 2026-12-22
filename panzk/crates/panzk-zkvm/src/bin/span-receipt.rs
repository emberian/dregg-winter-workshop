// SPDX-License-Identifier: AGPL-3.0-or-later
//! `span-receipt`: a span of consecutive Solana slots under one certificate as a file, and its
//! receiver (`panzk_zkvm::solana_slot::span`).
//!
//! ```sh
//! span-receipt prove   --root <repo> --first 482658306 --slots 3 --carrier 482658310 --bank-dir <dirs> -o <file>
//!                      [--level everyday-80|standard-128] [--deterministic-seed N]
//! span-receipt receive <file> --root <repo> --first 482658306 --slots 3 --carrier 482658310
//!                      [--level everyday-80|standard-128] [--threads T] [--repeat N]
//!                      [--emitted-keys --bank-dir <dirs>]
//! ```
//!
//! The span is `--slots` blocks from `--first`; its last block is the one `--carrier`'s footer
//! certifies. `receive` holds the bank hash and last blockhash of the block before `--first` and
//! the epoch's stakes, and computes every block's bank key from the shape the receipt carries.
//! `--emitted-keys` reads the keys from `--bank-dir` instead (the emitter's `SLCL` files): a
//! receiver that does so has checked nothing about the banks, and the option is there to time a
//! receive apart from the keys' computation.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults.
dsig_field::huge_pages_allocator!();
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use dsig_field::rng::XofRng;
use panzk_zkvm::solana_slot::span::{SpanCapture, SpanReceiver, StepKey};
use panzk_zkvm::solana_slot::{Everyday80, Level, Standard128};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

struct Args {
    file: Option<PathBuf>,
    span: SpanCapture,
    repeat: usize,
    threads: usize,
    /// `Some` only under `--deterministic-seed`.
    seed: Option<u8>,
    standard128: bool,
    emitted_keys: bool,
}

fn args(mut it: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut a = Args {
        file: None,
        span: SpanCapture { root: PathBuf::from("."), first: 482_658_306, slots: 3, carrier: 482_658_310, bank_dirs: String::new() },
        repeat: 1,
        threads: 1,
        seed: None,
        standard128: false,
        emitted_keys: false,
    };
    while let Some(x) = it.next() {
        let mut val = || it.next().ok_or(format!("{x} wants a value"));
        match x.as_str() {
            "--root" => a.span.root = PathBuf::from(val()?),
            "--first" => a.span.first = val()?.parse().map_err(|e| format!("--first: {e}"))?,
            "--slots" => a.span.slots = val()?.parse().map_err(|e| format!("--slots: {e}"))?,
            "--carrier" => a.span.carrier = val()?.parse().map_err(|e| format!("--carrier: {e}"))?,
            "--bank-dir" => a.span.bank_dirs = val()?,
            "--repeat" => a.repeat = val()?.parse().map_err(|e| format!("--repeat: {e}"))?,
            "--threads" => a.threads = val()?.parse().map_err(|e| format!("--threads: {e}"))?,
            "--deterministic-seed" => a.seed = Some(val()?.parse().map_err(|e| format!("--deterministic-seed: {e}"))?),
            "--emitted-keys" => a.emitted_keys = true,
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
    if a.span.slots == 0 {
        return Err("--slots: a span has at least its tip".into());
    }
    Ok(a)
}

fn prove<L: Level>(a: &Args) -> Result<(), String> {
    let out = a.file.as_ref().ok_or("prove wants -o <file>")?;
    let t = Instant::now();
    let prover = a.span.prover::<L>()?;
    let setup = t.elapsed().as_secs_f64();
    let (mut rng, randomness) = match a.seed {
        None => (XofRng::from_os().map_err(|e| format!("the operating system's randomness: {e}"))?, "the operating system's"),
        Some(s) => (XofRng::from_seed([s; 32]), "a fixed seed (--deterministic-seed): reproducible, not for a receipt that leaves the prover"),
    };
    let t = Instant::now();
    let (receipt, ms) = prover.prove(&mut rng)?;
    let wall = t.elapsed().as_secs_f64();
    let bytes = prover.receipt_bytes(&receipt);
    std::fs::write(out, &bytes).map_err(|e| format!("{}: {e}", out.display()))?;
    let n = a.span.slots;
    let signatures: usize = prover.sigs.iter().map(|(_, items)| items.len()).sum();
    println!(
        "span {}..={} ({n} blocks, {signatures} signatures in {} batches, certified in {}) proved at {} in {wall:.1} s (layouts and inputs {setup:.1} s), \
         {} bytes written to {}; randomness: {randomness}",
        a.span.first,
        a.span.tip_slot(),
        prover.sigs.len(),
        a.span.carrier,
        L::name(),
        bytes.len(),
        out.display()
    );
    let once = [
        ("epoch table (once)", ms.epoch),
        ("certificate witnesses (once)", ms.certificate_witness),
        ("certificate (once)", ms.certificate),
        ("Ed25519 witnesses", ms.signature_witnesses),
        ("Ed25519", ms.signatures),
    ];
    for (name, m) in once {
        println!("  {name:<30} {m:>10.1} ms");
    }
    println!("  {:<30} {:>10.1} ms", "seam of the records read", ms.seam);
    for (k, (run, step)) in ms.banks.iter().enumerate() {
        println!("  block {:<24} {run:>10.1} ms witness, {step:>10.1} ms bank step", a.span.first + k as u64);
    }
    Ok(())
}

fn receive<L: Level>(a: &Args) -> Result<(), String> {
    let file = a.file.as_ref().ok_or("receive wants <file>")?;
    let t = Instant::now();
    let ranks = a.span.ranks()?;
    let cert = a.span.certificate(ranks)?;
    let held = a.span.held(cert.shred_version.into())?;
    let held_bytes = held.byte_len();
    let receiver = SpanReceiver::<L>::new(held, ranks)?;
    let setup = t.elapsed().as_secs_f64() * 1e3;
    println!(
        "span receiver at {}: {held_bytes} B of schedule and checkpoint ({ranks} ranked voters); layouts {setup:.0} ms; proofs on {} thread{}",
        L::name(),
        a.threads.max(1),
        if a.threads > 1 { "s" } else { "" }
    );
    let emitted: Option<Vec<Arc<StepKey>>> = if a.emitted_keys {
        let keys = (a.span.first..=a.span.tip_slot())
            .map(|slot| {
                let c = panzk_zkvm::solana_slot::Capture { root: a.span.root.clone(), slot, carrier: a.span.carrier, bank_dirs: a.span.bank_dirs.clone() };
                let b = c.bank()?;
                StepKey::emitted(&b.shape, b.slcl).map(Arc::new)
            })
            .collect::<Result<_, String>>()?;
        println!("  bank keys read from --bank-dir (--emitted-keys): NOT computed from the receipt's shapes, so the banks are not checked against the receiver's own keys");
        Some(keys)
    } else {
        None
    };
    let receipt = std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    for run in 1..=a.repeat {
        let received = match &emitted {
            Some(keys) => receiver.receive_bytes_under(&receipt, a.threads, keys),
            None => receiver.receive_bytes(&receipt, a.threads),
        };
        let r = match received {
            Err(e) => {
                println!("receive {run}: refused: {e}");
                return Err("refused".into());
            }
            Ok(r) => r,
        };
        let (st, ms, b) = (&r.statement, &r.ms, &r.bytes);
        let n = st.blocks();
        println!(
            "receive {run}: {n} blocks to slot {} block {} bank {} last {}; {} signatures",
            st.tip.slot,
            hex(&st.tip.block),
            hex(&st.tip.bank),
            hex(&st.tip.last),
            st.items().count()
        );
        for (k, l) in st.links.iter().enumerate() {
            println!("  link {k}: bank {} last {} signatures {}", hex(&l.bank), hex(&l.last), l.signatures);
        }
        println!("  {:<44} {:>10} {:>10}", "part", "bytes", "ms");
        let row = |part: &str, bytes: usize, m: f64| println!("  {part:<44} {bytes:>10} {m:>10.1}");
        row("frame (tag, counts, lengths)", b.frame, f64::NAN);
        row("decode (read and decode the proofs)", 0, ms.decode);
        row("links (claimed bank hashes, entries)", b.links, f64::NAN);
        row("tip (certificate, opening, entries)", b.tip, f64::NAN);
        row("receive (all blocks)", 0, ms.receive);
        row("bank shapes; keys computed from them", b.shapes, ms.keys.iter().sum());
        row("epoch key table proof (once)", b.epoch, ms.epoch);
        row("certificate proofs (+ H) (once)", b.certificate, ms.certificate);
        row("Ed25519 batches (+ k)", b.signatures, ms.signatures);
        row("seam of the records read (once)", b.seam, ms.seam);
        for (k, (bytes, m)) in b.banks.iter().zip(&ms.banks).enumerate() {
            row(&format!("bank step, block {k}"), *bytes, *m);
        }
        row("whole span: work", b.total(), ms.work());
        let keys: f64 = ms.keys.iter().sum();
        println!(
            "  wall {:.1} ms on {} thread{} ({:.1} ms without the keys; {:.1} ms a block), {} instructions; {} bytes a block",
            ms.wall,
            ms.threads,
            if ms.threads > 1 { "s" } else { "" },
            ms.wall - keys,
            (ms.wall - keys) / n as f64,
            ms.instructions,
            b.total() / n
        );
        println!("  signature batch layouts (not in the totals): {:.1} ms", ms.setup);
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
        _ => Err("usage: span-receipt prove|receive ... (see the module's doc)".into()),
    });
    if let Err(e) = r {
        eprintln!("span-receipt: {e}");
        std::process::exit(1);
    }
}
