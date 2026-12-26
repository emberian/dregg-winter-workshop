// SPDX-License-Identifier: AGPL-3.0-or-later
//! `slot-receipt`: one Solana slot's receipt as a file (`prove`, `receive`), consecutive slots
//! proved and received by one process (`stream`), and an account proof checked against a slot's
//! anchor (`verify-account-proof`; the anchor file is trusted, `panzk_zkvm::solana_slot::account_proof`).
//!
//! ```sh
//! slot-receipt prove   --root <repo> --slot 482658308 --carrier 482658310 --bank-dir <dirs> -o <file>
//!                      [--level everyday-80|standard-128] [--deterministic-seed N]
//! slot-receipt receive <file> --root <repo> --slot 482658308 --carrier 482658310
//!                      [--level everyday-80|standard-128] [--repeat N]
//! slot-receipt stream  --root <capture-root> --start-slot 482658247 --slots 5 --bank-dir <dirs>
//!                      [--sbnk-dir <sidecar-dir>] [--out-dir <dir>] [--gpu]
//!                      [--export-account-proof <dir>] [--account SLOT:HEX_PUBKEY]...
//!                      [--level everyday-80|standard-128]
//!                      [--deterministic-seed N]
//!                      (the export has each account's proof at its SLOT, a proof that each later
//!                      slot of the stream did not write it, and `slots.anchors`: together what
//!                      `onion-gateway --verified-slots <dir>/slots.anchors` checks a snapshot with.
//!                      Each slot's anchor is there under its Keccak-256 digest too, so that the
//!                      directory, served, is what a network's relayer has for `anchors_url`)
//! slot-receipt verify-account-proof --anchor <anchor.bin> --proof <proof.bin> [--repeat N]
//! ```

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
use std::path::PathBuf;
use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use panzk_zkvm::solana_slot::account_proof::{AccountInfoProof, BankOpenStructure, LightClientSlotAnchor, SilenceProof};
use panzk_zkvm::solana_squared::market_evidence::Slots;
use panzk_zkvm::solana_slot::stream::{
    WarmChainReceiver, WarmSlotProver, build_rpc_account_proof_from_slot,
};
use panzk_zkvm::solana_slot::{Capture, Everyday80, Level, ProveMs, Received, Receiver, Standard128};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

struct Args {
    file: Option<PathBuf>,
    capture: Capture,
    start_slot: Option<u64>,
    slots: usize,
    carrier_offset: u64,
    sbnk_dir: Option<PathBuf>,
    out_dir: Option<PathBuf>,
    export_account_proof: Option<PathBuf>,
    accounts: Vec<(u64, [u8; 32])>,
    anchor_file: Option<PathBuf>,
    proof_file: Option<PathBuf>,
    gpu: bool,
    repeat: usize,
    /// `Some` only under `--deterministic-seed`.
    seed: Option<u8>,
    standard128: bool,
}

fn args(mut it: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut a = Args {
        file: None,
        capture: Capture {
            root: PathBuf::from("."),
            slot: 482_658_308,
            carrier: 482_658_310,
            bank_dirs: String::new(),
        },
        start_slot: None,
        slots: 1,
        carrier_offset: 1,
        sbnk_dir: None,
        out_dir: None,
        export_account_proof: None,
        accounts: vec![],
        anchor_file: None,
        proof_file: None,
        gpu: false,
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
            "--start-slot" => {
                a.start_slot = Some(val()?.parse().map_err(|e| format!("--start-slot: {e}"))?)
            }
            "--slots" => a.slots = val()?.parse().map_err(|e| format!("--slots: {e}"))?,
            "--carrier-offset" => {
                a.carrier_offset = val()?.parse().map_err(|e| format!("--carrier-offset: {e}"))?
            }
            "--bank-dir" => a.capture.bank_dirs = val()?,
            "--sbnk-dir" => a.sbnk_dir = Some(PathBuf::from(val()?)),
            "--out-dir" => a.out_dir = Some(PathBuf::from(val()?)),
            "--export-account-proof" => a.export_account_proof = Some(PathBuf::from(val()?)),
            "--account" => {
                let input = val()?;
                let (slot, name) = input.split_once(':').ok_or("expected SLOT:HEX_PUBKEY")?;
                if name.len() != 64 || !name.bytes().all(|c| c.is_ascii_hexdigit()) {
                    return Err("account key must be 32 hex-encoded bytes".into());
                }
                let mut key = [0; 32];
                for (i, b) in key.iter_mut().enumerate() {
                    *b = u8::from_str_radix(&name[2*i..2*i+2], 16).map_err(|e| e.to_string())?;
                }
                if a.accounts.iter().any(|(_, k)| *k == key) {
                    return Err("choose a single slot for each account proof".into());
                }
                a.accounts.push((slot.parse().map_err(|_| "expected a slot number")?, key));
            }
            "--anchor" => a.anchor_file = Some(PathBuf::from(val()?)),
            "--proof" => a.proof_file = Some(PathBuf::from(val()?)),
            "--gpu" => a.gpu = true,
            "--repeat" => a.repeat = val()?.parse().map_err(|e| format!("--repeat: {e}"))?,
            "--deterministic-seed" => {
                a.seed = Some(
                    val()?
                        .parse()
                        .map_err(|e| format!("--deterministic-seed: {e}"))?,
                )
            }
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

fn make_rng(seed: Option<u8>) -> Result<(XofRng, &'static str), String> {
    match seed {
        None => Ok((
            XofRng::from_os().map_err(|e| format!("the operating system's randomness: {e}"))?,
            "the operating system's",
        )),
        Some(s) => Ok((
            XofRng::from_seed([s; 32]),
            "a fixed seed (--deterministic-seed): reproducible, not for a receipt that leaves the prover",
        )),
    }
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
    let (mut rng, randomness) = make_rng(a.seed)?;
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
    let receiver = Receiver::<L>::new(held, ranks)?;
    let setup = t.elapsed().as_secs_f64() * 1e3;
    println!(
        "receiver at {}: {held_bytes} B of schedule and checkpoint ({ranks} ranked voters); layouts {setup:.0} ms",
        L::name()
    );
    let receipt = std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    for run in 1..=a.repeat {
        match receiver.receive_bytes_with_partial(&receipt) {
            Err(e) => {
                println!("receive {run}: refused: {e}");
                return Err("refused".into());
            }
            Ok(Received { statement: st, ms, bytes: b, partial: partial_stats, .. }) => {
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
                let rows: [(&str, usize, f64, Option<u64>); 12] = [
                    ("frame (tag, counts, lengths)", b.frame, f64::NAN, None),
                    ("decode (read and decode the proofs)", 0, ms.decode, Some(i[0])),
                    ("certificate and BlockId opening", b.certificate_and_opening, f64::NAN, None),
                    ("entries and transactions", b.entries, f64::NAN, None),
                    ("receive (shared fields)", 0, ms.receive, Some(i[1])),
                    ("epoch key table proof", b.epoch, ms.epoch, Some(i[2])),
                    ("certificate proofs (+ H)", b.certificate, ms.certificate, Some(i[3])),
                    ("Ed25519 batches (+ k)", b.signatures, ms.signatures, Some(i[4])),
                    ("bank step's shape, its key computed", b.shape, ms.key, Some(i[5])),
                    ("bank step", b.bank, ms.bank, Some(i[6])),
                    ("partial-zk conservation (PARTZK02)", b.partial, ms.partial, Some(i[7])),
                    ("whole receipt", b.total(), ms.total(), Some(i[..8].iter().sum())),
                ];
                for (part, bytes, m, n) in rows {
                    let n = n.map_or(String::new(), |n| n.to_string());
                    println!("  {part:<40} {bytes:>10} {m:>10.1} {n:>16}");
                }
                if let Some(ps) = partial_stats {
                    println!("  conservation section: {ps}");
                }
                println!(
                    "  signature batch layouts (not in the total): {:.1} ms, {} instructions",
                    ms.setup, ms.instructions[8]
                );
            }
        }
    }
    Ok(())
}

fn stream<L: Level>(a: &Args) -> Result<(), String> {
    let start_slot = a.start_slot.unwrap_or(a.capture.slot);
    if a.slots == 0 {
        return Err("stream wants --slots >= 1".into());
    }
    let (mut rng, randomness) = make_rng(a.seed)?;
    if !a.accounts.is_empty() {
        if a.export_account_proof.is_none() || a.sbnk_dir.is_none() {
            return Err("--account requires --export-account-proof and --sbnk-dir".into());
        }
        if a.accounts.iter().any(|(slot, _)| *slot < start_slot || *slot - start_slot >= a.slots as u64) {
            return Err("account slot outside the stream".into());
        }
    }
    let first_cap = Capture {
        root: a.capture.root.clone(),
        slot: start_slot,
        carrier: if a.start_slot.is_some() {
            start_slot + a.carrier_offset
        } else {
            a.capture.carrier
        },
        bank_dirs: a.capture.bank_dirs.clone(),
    };

    println!(
        "=== slot-receipt stream ({}, mode={}, slots={}..{}, randomness={}) ===",
        L::name(),
        if a.gpu { "GPU" } else { "CPU" },
        start_slot,
        start_slot + a.slots as u64 - 1,
        randomness
    );

    let mut prover = WarmSlotProver::<L>::initialize(&first_cap, a.gpu, &mut rng)?;
    println!(
        "warm-up (paid once per daemon/epoch): layouts+FFT {:.1} ms, epoch key-table prove {:.1} ms ({} voters)",
        prover.warmup_layout_ms, prover.warmup_epoch_prove_ms, prover.ranks
    );

    let first_cert = first_cap.certificate(first_cap.carrier, prover.ranks)?;
    let initial_held = first_cap.held(first_cert.shred_version.into())?;
    let mut chain_rx = WarmChainReceiver::<L>::new(initial_held, prover.ranks);

    if let Some(od) = &a.out_dir {
        std::fs::create_dir_all(od).map_err(|e| format!("{}: {e}", od.display()))?;
    }
    if let Some(ep) = &a.export_account_proof {
        std::fs::create_dir_all(ep).map_err(|e| format!("{}: {e}", ep.display()))?;
    }

    let mut received = Slots::default();
    for idx in 0..a.slots {
        let slot = start_slot + idx as u64;
        let carrier = if a.start_slot.is_some() {
            slot + a.carrier_offset
        } else {
            a.capture.carrier
        };
        let cap = Capture {
            root: a.capture.root.clone(),
            slot,
            carrier,
            bank_dirs: a.capture.bank_dirs.clone(),
        };
        let sbnk_file = a
            .sbnk_dir
            .as_ref()
            .map(|d| d.join(format!("block-{slot}.bank")));
        let targets = if a.accounts.is_empty() {
            vec![None]
        } else {
            a.accounts.iter().filter(|(at, _)| *at == slot).map(|(_, key)| Some(*key)).collect()
        };
        let earlier: Vec<[u8; 32]> = a.accounts.iter().filter(|(at, _)| *at < slot).map(|(_, key)| *key).collect();
        let retain_rpc = a.export_account_proof.is_some() && !(targets.is_empty() && earlier.is_empty());

        let proved =
            prover.prove_slot(&cap, sbnk_file.as_deref(), retain_rpc, &mut rng)?;
        if let Some(od) = &a.out_dir {
            let rp = od.join(format!("slot-{slot}.slotrcp2"));
            std::fs::write(&rp, &proved.receipt_bytes)
                .map_err(|e| format!("{}: {e}", rp.display()))?;
        }

        let (st, rms, b, pstats, anchor) = chain_rx.receive_next_slot(slot, &proved.receipt_bytes)?;
        received.push(anchor)?;
        let p = proved.prove_ms;
        println!(
            "\nslot {} (carrier {}): bank={} last={} sigs={}",
            st.slot,
            carrier,
            hex(&st.bank),
            hex(&st.last),
            st.signatures
        );
        println!(
            "  prove  (warm): total={:.1} ms (base={:.1} ms: cert_wit={:.1}, cert={:.1}, ed_wit={:.1}, ed={:.1}, bank_wit={:.1}, bank={:.1}; partial_extract={:.1}, partial_zk={:.1})",
            p.total(),
            p.base_total(),
            p.cert_witness,
            p.cert_prove,
            p.ed25519_witness,
            p.ed25519_prove,
            p.bank_witness,
            p.bank_prove,
            p.partial_zk_extract,
            p.partial_zk_prove
        );
        println!(
            "  bytes        : total={} B (frame={}, cert+open={}, entries={}, epoch={}, cert_pf={}, sigs_pf={}, bank_shape={}, bank_pf={}, partial_zk={})",
            b.total(),
            b.frame,
            b.certificate_and_opening,
            b.entries,
            b.epoch,
            b.certificate,
            b.signatures,
            b.shape,
            b.bank,
            b.partial
        );
        println!(
            "  receive      : total={:.2} ms ({} insns) [decode={:.2}, lean={:.2}, epoch={:.2}, cert={:.2}, sigs={:.2}, bank_key={:.2}, bank={:.2}, partial_zk={:.2}]",
            rms.total(),
            rms.instructions[..8].iter().sum::<u64>(),
            rms.decode,
            rms.receive,
            rms.epoch,
            rms.certificate,
            rms.signatures,
            rms.key,
            rms.bank,
            rms.partial
        );
        if let Some(ps) = pstats {
            println!("  conservation : {ps}");
        }

        if let Some(ep_dir) = &a.export_account_proof {
            let mut anchors = vec![];
            received.write(&mut anchors);
            std::fs::write(ep_dir.join("slots.anchors"), anchors).map_err(|e| format!("write slots.anchors: {e}"))?;
            if let Some(newest) = received.iter().last().map(|a| a.to_bytes()) {
                std::fs::write(ep_dir.join(hex(&HostKeccak256.keccak256(&newest))), newest).map_err(|e| format!("write the anchor of slot {slot}: {e}"))?;
            }
            if !earlier.is_empty() {
                let structure = BankOpenStructure::from_circuit(&proved.bank_circuit)?;
                let table = proved.retained_bank_table.as_ref().ok_or("the slot's bank table was not kept")?;
                for key in &earlier {
                    let silent = SilenceProof::prove(slot, &structure, table, *key, &mut rng)
                        .map_err(|e| format!("{} at slot {slot}: {e}; name the last slot that wrote it", hex(key)))?;
                    std::fs::write(ep_dir.join(format!("{}.{slot}.silence", hex(key))), silent.to_bytes())
                        .map_err(|e| format!("write silence: {e}"))?;
                }
            }
        }
        if let (Some(ep_dir), Some(sp)) = (&a.export_account_proof, &sbnk_file) {
            let sbnk_bytes =
                std::fs::read(sp).map_err(|e| format!("{}: {e}", sp.display()))?;
            for target in targets {
                let (rpc_anchor, rpc_proof) =
                    build_rpc_account_proof_from_slot(&proved, &sbnk_bytes, target, &mut rng)?;
                let anchor_bytes = rpc_anchor.to_bytes();
                let proof_bytes = rpc_proof.to_bytes();
                let tv0 = Instant::now();
                rpc_proof.verify(&rpc_anchor)?;
                let v_ms = tv0.elapsed().as_secs_f64() * 1e3;
                std::fs::write(ep_dir.join(format!("slot-{slot}.anchor")), &anchor_bytes)
                    .map_err(|e| format!("write anchor: {e}"))?;
                let stem = target.map_or_else(|| format!("slot-{slot}"), |key| hex(&key));
                std::fs::write(ep_dir.join(format!("{stem}.acctproof")), &proof_bytes)
                    .map_err(|e| format!("write acctproof: {e}"))?;
                println!(
                    "  rpc-proof    : account={} after_idx={} lamports={} data={} B | anchor={} B, proof={} B | light-client verify={:.3} ms",
                    hex(&rpc_proof.account.pubkey),
                    rpc_proof.after_index,
                    rpc_proof.account.lamports,
                    rpc_proof.account.data.len(),
                    anchor_bytes.len(),
                    proof_bytes.len(),
                    v_ms
                );
            }
        }
    }

    println!(
        "\nCHAIN VERIFIED: {} consecutive mainnet slots ({}..{}), final held bank_hash={}",
        chain_rx.verified_slots.len(),
        start_slot,
        start_slot + a.slots as u64 - 1,
        hex(&chain_rx.held.parent)
    );
    Ok(())
}

fn verify_account_proof_cmd(a: &Args) -> Result<(), String> {
    let anchor_path = a
        .anchor_file
        .as_ref()
        .ok_or("verify-account-proof wants --anchor <file>")?;
    let proof_path = a
        .proof_file
        .as_ref()
        .ok_or("verify-account-proof wants --proof <file>")?;
    let anchor_raw =
        std::fs::read(anchor_path).map_err(|e| format!("{}: {e}", anchor_path.display()))?;
    let proof_raw =
        std::fs::read(proof_path).map_err(|e| format!("{}: {e}", proof_path.display()))?;
    let anchor = LightClientSlotAnchor::from_bytes(&anchor_raw)?;
    let proof = AccountInfoProof::from_bytes(&proof_raw)?;

    let mut times_ms = Vec::with_capacity(a.repeat);
    let mut insns = Vec::with_capacity(a.repeat);
    for _ in 0..a.repeat {
        let i0 = dsig_field::traffic::instructions();
        let t0 = Instant::now();
        proof.verify(&anchor)?;
        times_ms.push(t0.elapsed().as_secs_f64() * 1e3);
        insns.push(dsig_field::traffic::instructions().saturating_sub(i0));
    }
    times_ms.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let median_ms = times_ms[times_ms.len() / 2];
    let min_ms = times_ms[0];
    let med_insns = insns[insns.len() / 2];
    println!(
        "verified getAccountInfoWithProof: slot={} pubkey={} owner={} lamports={} data_len={} B after_idx={}/{}",
        proof.slot,
        hex(&proof.account.pubkey),
        hex(&proof.account.owner),
        proof.account.lamports,
        proof.account.data.len(),
        proof.after_index,
        anchor.after_count
    );
    println!(
        "  anchor={} B, proof={} B | runs={}: min={:.3} ms, median={:.3} ms, instructions={}",
        anchor_raw.len(),
        proof_raw.len(),
        a.repeat,
        min_ms,
        median_ms,
        med_insns
    );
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
        ("stream", false) => stream::<Everyday80>(&a),
        ("stream", true) => stream::<Standard128>(&a),
        ("verify-account-proof", _) => verify_account_proof_cmd(&a),
        _ => Err(
            "usage: slot-receipt prove|receive|stream|verify-account-proof ... (see module doc)"
                .into(),
        ),
    });
    if let Err(e) = r {
        eprintln!("slot-receipt: {e}");
        std::process::exit(1);
    }
}
