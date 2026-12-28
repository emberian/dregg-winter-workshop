// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana_squared demo | self-upgrade | slash-demo`: SolanaSquared against its L1 program in LiteSVM
//! (`panzk/docs/SOLANA_SQUARED.md`). Every line is printed as the thing it tells of has happened, and a step that does not go
//! as it should ends the run with status 1.

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::samasika::{Block, Preconf};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::publish;
use panzk_zkvm::solana_squared::devnet::{BOND, Devnet, Dregg, LEASE_SLOTS, Slash, prove_step};
use panzk_zkvm::solana_squared::step::Batch;
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::self_upgrade::{self, Candidates, Operator, hex};
use panzk_zkvm::solana_squared::lifecycle;

// The provers' tables on huge pages, all from one pool (`dsig_field::huge_alloc`).
dsig_field::huge_pages_allocator!();

const USAGE: &str = "usage: solana_squared <demo | self-upgrade | slash-demo> [--gpu] [--root DIR] [--program SO] [--certs DIR]

  demo          an instance's life: deposit, transfers, a post-quantum wallet, a child under a language
                model's gate checked by the committee, proof-settled balances on L1, exits, a light client
  self-upgrade  a treasury replaces its own verifier key by a .zolean proof; the upgrades that must fail do
  slash-demo    L1 slashes conflicting blocks and promises and a broken promise. Absence keeps the bond.

  --gpu         prove on the Vulkan device (a build with --features vulkan); a device that fails ends the run
  --root DIR    the workshop's checkout (default: WORKSHOP_ROOT, or where this was built)
  --program SO  the L1 program (default: SOLANA_SQUARED_SBF_SO, or solana-squared-sbf's target/deploy)
  --certs DIR   where .zolean certificates are kept once made (default: ROOT/target/solana-squared-certs)";

struct Options {
    root: PathBuf,
    program: PathBuf,
    certs: PathBuf,
    gpu: bool,
}

fn options(args: &[String]) -> Result<Options, String> {
    let (mut root, mut program, mut certs, mut gpu) = (None, None, None, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let slot = match a.as_str() {
            "--root" => &mut root,
            "--program" => &mut program,
            "--certs" => &mut certs,
            "--gpu" => {
                gpu = true;
                continue;
            }
            _ => return Err(format!("{a}: not an option\n{USAGE}")),
        };
        *slot = Some(PathBuf::from(it.next().ok_or_else(|| format!("{a} needs a value"))?));
    }
    let env = |k: &str| std::env::var_os(k).map(PathBuf::from);
    let root = root.or_else(|| env("WORKSHOP_ROOT")).unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../..").into());
    let program =
        program.or_else(|| env("SOLANA_SQUARED_SBF_SO")).unwrap_or_else(|| root.join("dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"));
    let certs = certs.unwrap_or_else(|| root.join("target/solana-squared-certs"));
    Ok(Options { root, program, certs, gpu })
}

/// `f` with every proof of this thread made on the Vulkan device.
#[cfg(feature = "vulkan")]
fn on_the_device(f: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    use dsig_slab::gpu::{GpuService, try_with_gpu};
    let device = GpuService::start().map_err(|e| format!("--gpu: {e}"))?;
    println!("proving on {}", device.info().name);
    let (r, stats) = try_with_gpu(&device.client(), f).map_err(|e| format!("--gpu: {e:?}"))?;
    println!("{} tables committed and {} opened on the device", stats.binpcs_commits, stats.binpcs_opens);
    r
}

#[cfg(not(feature = "vulkan"))]
fn on_the_device(_: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    Err("--gpu needs a build with --features vulkan".into())
}

fn say(s: &str) {
    println!("{s}");
}

fn demo(so: &[u8], root: &Path) -> Result<(), String> {
    let r = lifecycle::run(so, root, &mut say)?;
    if r.states.iter().any(|(l1, l2)| l1 != l2) {
        return Err("L1 and L2 disagree on the state".into());
    }
    println!("\nboth vaults hold the state their operators do; L1 paid {} lamports", r.paid.iter().map(|p| p.1).sum::<u64>());
    Ok(())
}

fn upgrade(so: &[u8], o: &Options) -> Result<(), String> {
    println!("the .zolean certificates (each made once, then kept in {})", o.certs.display());
    let c = Candidates::load(&o.root.join("panzk/crates/panzk-zkvm/artifacts"), Some(&o.certs))?;
    for (what, c) in [("v1: 3,000 lamports", &c.v1), ("v2: four payments of up to 5,000", &c.v2), ("one lamport over", &c.over), ("accepts nothing", &c.dead)] {
        let made = c.proving.map_or("kept".into(), |t| format!("proved in {t:.1?}"));
        println!("  {what:<36} {:>9} B  {made}", c.cert.len());
    }
    let r = self_upgrade::run_kept(so, &o.root.join("panzk/crates/panzk-zkvm/artifacts"), &c, Some(&o.certs), &mut say)?;
    let last = r.steps.last().ok_or("no batch")?;
    println!("\nthe treasury's key went from {} to {}", hex(&r.keys[0][..8]), hex(&r.keys[1][..8]));
    println!("its floor is still {}, it has released {} lamports, and {} attempts were refused", hex(&r.floor_digest[..8]), last.released, r.refusals.len());
    if r.l1_state != r.l2_state {
        return Err("L1 and L2 disagree on the state".into());
    }
    Ok(())
}

fn show(what: &str, d: Dregg) {
    println!("  {what:<40} supply {:>5}   bond {:>5}   watchtower {:>4}", d.supply, d.bonded, d.finder);
}

/// The bond went as the court says: nine tenths burnt, one to the finder.
fn taken(before: Dregg, after: Dregg) -> Result<(), String> {
    let (burnt, bounty) = (BOND / 10 * 9, BOND / 10);
    let should = Dregg { supply: before.supply - burnt, bonded: before.bonded - BOND, finder: before.finder + bounty };
    if after == should { Ok(()) } else { Err(format!("the bond went elsewhere: {after:?}")) }
}

fn slash(so: &[u8], root: &Path) -> Result<(), String> {
    // All four cases start at the same genesis. The last two check the same
    // tick independently, once with a late third-party settler and once on time.
    let op = Operator::new(&Devnet::vault_address(), BinZkProfile::Standard128);
    let mut batch = Batch::new(op.of.instance(), &op.ledger);
    batch.tick();
    let data = batch.published();
    let (proof, programs, after) = prove_step(&root.join("panzk/crates/panzk-zkvm/artifacts"), "small", batch)?;
    let verifier = proof.key(&programs).map_err(|e| format!("{e:?}"))?;
    let open = || Devnet::open_step(so, &op.of, &op.ledger, &verifier);
    let settle = |l: &mut Devnet, operator: bool| -> Result<_, String> {
        let (zoda, _) = publish(&data).map_err(|e| format!("{e:?}"))?;
        let h = header_of(&l.place(), l.inbox(), &l.state(), &after.commitment(), &[], &[], zoda).map_err(|e| format!("{e:?}"))?;
        let (check, spent) = l.check_proof(&proof, &programs)?;
        let told = l.tell(&check, &[], &[], &[Devnet::key_digest(&verifier)])?;
        let cert = l.certificate(&h, &[0, 1, 2]);
        if !operator {
            l.warp(10 * LEASE_SLOTS);
        }
        let units = l.settle(&h, &cert, operator, Some(check))?;
        if l.frontier() != (h.seq + 1, after.inbox, after.commitment()) {
            return Err("the vault did not settle the proved tick".into());
        }
        Ok((h, spent.units + told + units))
    };

    println!("equivocation: a staker promises two batches under one number");
    let mut l = open()?;
    let (key, instance) = (l.operator_key(), Devnet::vault_address());
    let promise = |by: &SigningKey, seq, digest| {
        let p = Preconf { instance, slot: seq + 1, seq, digest: [digest; 32] };
        (p, by.sign(&p.to_bytes()).to_bytes())
    };
    let before = l.dregg();
    show("bonded", before);
    let honest = [promise(&key, 4, 1), promise(&key, 5, 2)];
    let why = l.slash(&Slash::Equivocation(honest)).err().ok_or("an honest operator was slashed")?;
    println!("  two promises of two numbers convict nobody: {why}");
    let units = l.slash(&Slash::Equivocation([promise(&key, 5, 2), promise(&key, 5, 9)]))?;
    show(&format!("slashed ({units} units)"), l.dregg());
    taken(before, l.dregg())?;

    println!("two blocks: a staker answers for one slot twice");
    let mut l = open()?;
    let before = l.dregg();
    show("bonded", before);
    let block = |slot, digest| {
        let b = Block { instance, slot, digest: [digest; 32] };
        (b, key.sign(&b.to_bytes()).to_bytes())
    };
    let why = l.slash(&Slash::TwoBlocks([block(4, 1), block(5, 2)])).err().ok_or("a staker with a block for each slot was slashed")?;
    println!("  a block for each of two slots convicts nobody: {why}");
    let units = l.slash(&Slash::TwoBlocks([block(5, 1), block(5, 2)]))?;
    show(&format!("slashed ({units} units)"), l.dregg());
    taken(before, l.dregg())?;

    println!("away: the operator does nothing for {} slots", 10 * LEASE_SLOTS);
    let mut l = open()?;
    let before = l.dregg();
    let (_, units) = settle(&mut l, false)?;
    println!("  another payer checks the proof and settles the batch ({units} units)");
    show("the operator keeps its bond", l.dregg());
    if l.dregg() != before {
        return Err("a staker lost its bond by being away".into());
    }

    println!("broken promise: a staker promises one batch, once, and settles another");
    let mut l = open()?;
    let before = l.dregg();
    let (h, _) = settle(&mut l, true)?;
    let kept = Preconf { instance, slot: h.tip.slot, seq: h.seq, digest: h.digest(&HostKeccak256) };
    let why = l.slash(&Slash::BrokenPreconf((kept, key.sign(&kept.to_bytes()).to_bytes()))).err().ok_or("a kept promise was slashed")?;
    println!("  the promise of what it settled convicts nobody: {why}");
    let units = l.slash(&Slash::BrokenPreconf(promise(&key, h.seq, 2)))?;
    show(&format!("slashed ({units} units)"), l.dregg());
    taken(before, l.dregg())
}

#[test]
fn slashing_and_late_settlement_with_a_checked_proof() {
    let o = options(&[]).unwrap();
    let so = std::fs::read(&o.program).unwrap_or_else(|e| panic!("{}: {e}", o.program.display()));
    slash(&so, &o.root).unwrap();
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let started = Instant::now();
    let run = || -> Result<(), String> {
        let command = args.first().map_or("", String::as_str);
        if !["demo", "self-upgrade", "slash-demo"].contains(&command) {
            return Err(USAGE.into());
        }
        let o = options(&args[1..])?;
        let so = std::fs::read(&o.program)
            .map_err(|e| format!("{}: {e} (cargo build-sbf --arch v3 in dsig-v2/crates/solana-squared-sbf)", o.program.display()))?;
        let run = || match command {
            "demo" => demo(&so, &o.root),
            "self-upgrade" => upgrade(&so, &o),
            _ => slash(&so, &o.root),
        };
        if o.gpu { on_the_device(run) } else { run() }
    };
    match run() {
        Ok(()) => {
            println!("done in {:.1?}", started.elapsed());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
