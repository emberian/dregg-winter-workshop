//! One Solana slot, every proof it needs, in one table: what keeping up with Solana costs.
//!
//! The slot is `$SOLANA_BLOCK_SLOT` (default mainnet 482,658,308, epoch 1117), one of the 200
//! consecutive captured blocks 482,658,242 to 482,658,441 (`consensus/solcap`) whose transactions
//! are tracked as `consensus/solcap/mainnet/block-<slot>.wire`. 482,658,308 and 482,658,395 have
//! their fast finalization certificates captured (in the footers of blocks 482,658,310 and
//! 482,658,396, `consensus/helius/mainnet`); 482,658,242, the first block of the chain, is the one
//! whose change table Svm's replay exports in a form the bank step's emitter accepts. The
//! statement the parts add up to is
//! `SolanaLift.Consensus.Finality.received_roots_are_execution`: when Votor's receiver
//! (`receive (runChecks w)`, the certificate and the BlockId opening) returns a target, a receipt
//! over BLAKE3 root records (what the bank step with tree openings proves,
//! `Solana.OpenStep.stepCircuit_step`) from an opening of the checkpoint that ends at the target's
//! bank hash states exactly the account images Svm's execution of the blocks changed, up to a
//! SHA-256, lattice or BLAKE3 collision, under `alpenglow_safe`'s premises.
//!
//! The same parts as one object per slot, received by one receiver that derives every proof's
//! public input from the receipt's shared fields (the certified bank hash and last blockhash, the
//! block's proof of history, the signatures it mixes in), are `panzk_zkvm::solana_slot` and its
//! test `tests/solana_slot.rs` (`slot_receipt_binds_its_parts`); this file prices each part.
//!
//! Each part runs the prover that exists for it, then a receiver built afresh checks the proof
//! from its own inputs (keys from the epoch's stakes, bits and signature from the footer, `H`
//! hashed by the receiver, the bank's public words). A part is one of:
//!
//! * `PROVED`: the slot's own data, proved and received.
//! * `STAND-IN`: the part's own prover at this slot's size, on inputs that are not the slot's
//!   (named in the row); its time is a measurement of the cost, not a proof of the slot.
//! * `NOT PROVED YET`: no prover runs on this slot; the row carries an estimate and its source.
//!
//! The slot's transactions and signatures are counted from its wire; a part is proved on the slot
//! when its inputs exist:
//!
//! * finality: the epoch's key copies `dsig-sidecar/circuits/alpenglow_keys_1117.wit`
//!   (`scripts/emit-all panzk/alpenglow-cert`) and the carrier's captured footer and stakes; the
//!   certificate's copies are computed from them; for another slot, slot 482,658,308's certificate
//!   over the same 644 voters is the stand-in;
//! * signatures: the slot's wire; each input vector is computed by `ed25519::witness`;
//! * bank: `<dir>/<slot>/solana_bank_step_open.{slcl,vec}` (the tree-opened step,
//!   `Solana.OpenStep.stepCircuit_step`, the one the theorem reads) or
//!   `<dir>/<slot>/solana_bank_step.{slcl,vec}` (whole images, `Solana.Step.stepCircuit_step`) for a
//!   directory of `$SOLANA_BLOCK_DIR` (`:`-separated), written by
//!   `solana-consensus-emit <dir>/<slot> replay block-<slot>.bank` (solana-lift/lean) from the
//!   `SBNK` export of Svm's replay (persvati, `/home/ember/mdpool/solcap/caps/chain2-482658242/banks`;
//!   the export needs the parent's inner hash, SBNK v2, before a step's parent opening holds). Otherwise the bank step with tree openings of
//!   the captured private Agave bank `fill.json` in `$SOLANA_STEP_DIR` (`solana_lattice_term.rs`),
//!   priced per compression and scaled to slot 482,658,242's count.
//!
//! Core-seconds are each part's prove wall time times the process's prover threads
//! (`DSIG_THREADS`; exact at one thread), times the part's share of a slot (the epoch's key table
//! is proved once per 432,000 slots). Blocks prove independently, so a stream of 400 ms slots
//! keeps a finite lag exactly when the cores given to it are at least core-seconds per slot over
//! 0.4 s; the lag is then one slot's latency (its largest part, parts running side by side) plus
//! the join tree above it.
//!
//! ```sh
//! DSIG_THREADS=1 SOLANA_BLOCK_SLOT=482658308 SOLANA_BLOCK_DIR=... SOLANA_STEP_DIR=... cargo test --locked -p panzk-zkvm --test solana_block \
//!     -- --ignored --exact one_slot_every_part --nocapture
//! ```
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::BinTarget;
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::alpenglow::{FastCertificate, rank_map, solcap_rows};
use dsig_sidecar::bls12381::witness::pairing_copy;
use dsig_sidecar::bls12381::{cert_copies as cert_copies_of, BlsCertificate, BlsCertificatePublic, BlsEpoch, G2Coords, parse_witnesses};
use panzk_zkvm::solana_slot::{hash_to_g2, wire_transactions};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, prove_slab_circuit_transparent, verify_slab_circuit_transparent,
};
use panzk_zkvm::simd_jit::CompiledWordWitness;
use std::time::Instant;

// The deployed prover (`slot-receipt`) installs it, so the parts are priced under it.
dsig_field::huge_pages_allocator!();

mod solana_vector;
use solana_vector::placed;

/// Captured fast certificates: (certified slot, the block whose footer carries it).
const CERTIFICATES: [(u64, u64); 2] = [(482_658_308, 482_658_310), (482_658_395, 482_658_396)];
const SLOT_SECONDS: f64 = 0.4;
const EPOCH_SLOTS: f64 = 432_000.0;
const CONTEXT: &[u8] = b"panzk-zkvm/tests/solana_block";

/// Slot 482,658,242's counts that no file of another slot gives (`docs/notes/solana-keep-up.md`,
/// counted by `svmexec` from its capture): sBPF instructions executed, and BLAKE3 compressions of
/// its lattice terms with only the changed chunks opened and with whole images (402,203 in the
/// emitted whole-image step, `XOF` included).
const REF_SLOT: u64 = 482_658_242;
const REF_TRANSACTIONS: usize = 533;
const REF_INSTRUCTIONS: usize = 7_650_624;
const REF_BLAKE3_OPENED: usize = 165_000;
const REF_BLAKE3_WHOLE: usize = 402_203;

fn slot() -> u64 {
    std::env::var("SOLANA_BLOCK_SLOT").ok().and_then(|s| s.replace(['_', ','], "").parse().ok()).unwrap_or(482_658_308)
}

#[derive(Clone, Copy, PartialEq)]
enum Status {
    Proved,
    StandIn,
    NotProved,
    /// Prover work a slot needs that this run does not perform (a witness written by a Lean
    /// emitter), with its time measured where it runs.
    Outside,
}

impl Status {
    fn label(self) -> &'static str {
        match self {
            Status::Proved => "PROVED",
            Status::StandIn => "STAND-IN",
            Status::NotProved => "NOT PROVED YET",
            Status::Outside => "MEASURED ELSEWHERE",
        }
    }
}

/// One line of the table.
struct Row {
    part: &'static str,
    statement: &'static str,
    instances: String,
    status: Status,
    /// Measured on this run: prove wall ms, verify ms, proof bytes, peak resident MB.
    prove_ms: Option<f64>,
    verify_ms: Option<f64>,
    bytes: Option<usize>,
    peak_mb: Option<u64>,
    /// The part's core-seconds per slot.
    core_s: f64,
    note: String,
}

impl Row {
    fn estimate(part: &'static str, statement: &'static str, instances: String, core_s: f64, note: String) -> Self {
        Row { part, statement, instances, status: Status::NotProved, prove_ms: None, verify_ms: None, bytes: None, peak_mb: None, core_s, note }
    }
}

fn threads() -> usize {
    dsig_field::par::threads()
}

/// Reset the process's peak resident set (Linux `clear_refs`) and read it back (`VmHWM`, MB).
fn reset_peak() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn peak_mb() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/self/status").ok()?;
    let kb: u64 = s.lines().find(|l| l.starts_with("VmHWM:"))?[6..].trim().trim_end_matches(" kB").parse().ok()?;
    Some(kb / 1024)
}

fn load() -> String {
    std::fs::read_to_string("/proc/loadavg").map(|l| l.split_whitespace().take(3).collect::<Vec<_>>().join(" ")).unwrap_or_else(|_| "n/a".into())
}

/// This crate's directory: `$CARGO_MANIFEST_DIR` when set at run time (cargo sets it; a built test
/// binary run on another box sets it to that box's tree), else where the binary was built.
fn manifest() -> String {
    std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string())
}

fn repo(path: &str) -> Vec<u8> {
    let p = format!("{}/../../../{path}", manifest());
    std::fs::read(&p).unwrap_or_else(|e| panic!("{p}: {e}"))
}

fn sidecar_circuit(name: &str) -> Vec<u8> {
    std::fs::read(format!("{}/../../../dsig-v2/crates/dsig-sidecar/circuits/{name}", manifest()))
        .unwrap_or_else(|_| panic!("dsig-sidecar/circuits/{name}: run scripts/emit-all panzk/alpenglow-cert"))
}

/// The file `name` from the first directory of the `:`-separated variable `var` that holds it.
fn from_dirs(var: &str, name: &str) -> Option<Vec<u8>> {
    let dirs = std::env::var(var).ok()?;
    dirs.split(':').map(|d| std::path::Path::new(d).join(name)).find(|p| p.is_file()).map(|p| std::fs::read(p).unwrap())
}

/// The epoch's key table and the slot's fast certificate: the epoch proved once on the 644 key
/// copies of the rank map, the certificate on that proof's committed table; a fresh receiver
/// takes the keys from the epoch's stakes in the carrier's `SOLCAP01` sidecar, the bits, signature
/// and payload from the carrier's footer, and hashes `H` itself. A slot without a captured
/// certificate gets slot 482,658,308's, over the same epoch's voters, as a stand-in.
fn finality(slot: u64, rows: &mut Vec<Row>) {
    let own = CERTIFICATES.iter().find(|c| c.0 == slot).copied();
    let (certified, carrier) = own.unwrap_or(CERTIFICATES[0]);
    let (read, stakes) = solcap_rows(&repo(&format!("consensus/helius/mainnet/block-{carrier}.footer.solcap"))).unwrap();
    assert_eq!(read, carrier);
    let table = rank_map(&stakes);
    let n = table.len();
    let footer = String::from_utf8(repo(&format!("consensus/helius/mainnet/block-{carrier}.footer.json"))).unwrap();
    let cert = FastCertificate::from_footer(&footer, n).unwrap();
    assert_eq!(cert.slot, certified, "the carrier's footer certifies the slot");
    assert!(cert.reaches_fast_threshold(&table));
    let signers = cert.bits.iter().filter(|&&b| b).count();

    let profile = CircleP256Profile::Everyday80;
    let mut rng = XofRng::from_seed([0x5b; 32]);
    let t = Instant::now();
    let epoch = BlsEpoch::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let ep_setup = t.elapsed().as_secs_f64() * 1e3;
    let key_copies = parse_witnesses(&sidecar_circuit("alpenglow_keys_1117.wit"), epoch.keys.circuit.in_size).unwrap();
    reset_peak();
    let t = Instant::now();
    let (_, eproof, tstate) = in_sidecar_scope(|| epoch.prove::<FpBls381>(&key_copies, &mut rng).unwrap());
    let (ep_ms, ep_mb) = (t.elapsed().as_secs_f64() * 1e3 + ep_setup, peak_mb());

    let t = Instant::now();
    let prover = BlsCertificate::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let cert_setup = t.elapsed().as_secs_f64() * 1e3;
    // The certificate's input vectors, computed here as a prover would every slot: the copies
    // chained over the epoch's decoded table by the footer's bits (`bls12381::cert_copies`), and
    // the pairing copy for the footer's signature, `H` and the chain's end (`witness::pairing_copy`).
    let t = Instant::now();
    let (cert_copies, end) = cert_copies_of(&key_copies, &cert.bits);
    let pairing_copy = pairing_copy(&cert.sig, &hash_to_g2(&cert.payload()), &[end[1], end[2]]).expect("the signature decodes");
    let cw_ms = t.elapsed().as_secs_f64() * 1e3;
    reset_peak();
    let t = Instant::now();
    let (_, cproof) = in_sidecar_scope(|| prover.prove::<FpBls381>(&tstate, &cert_copies, &pairing_copy, &mut rng).unwrap());
    let (cp_ms, cp_mb) = (t.elapsed().as_secs_f64() * 1e3, peak_mb());

    // The receiver.
    let keys: Vec<[u8; 48]> = table.iter().map(|r| r.0).collect();
    let r_epoch = BlsEpoch::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let t = Instant::now();
    let tc = r_epoch.verify(&keys, &eproof).unwrap();
    let ev_ms = t.elapsed().as_secs_f64() * 1e3;
    let r_cert = BlsCertificate::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let public = BlsCertificatePublic { bits: cert.bits.clone(), sig: cert.sig, h: hash_to_g2(&cert.payload()) };
    let t = Instant::now();
    r_cert.verify(&tc, &public, &cproof).unwrap();
    let cv_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = public.clone();
    let i = other.bits.iter().position(|&b| b).unwrap();
    other.bits[i] = false;
    assert!(r_cert.verify(&tc, &other, &cproof).is_err(), "a certificate proof is for its own bitmap");

    let th = threads() as f64;
    rows.push(Row {
        part: "finality: fast certificate",
        statement: "Dsig.Sidecar.Bls.CertReceived; Solana.AlpenglowBlock.run_finalizes",
        instances: format!("1 certificate, {signers} of {n} voters"),
        status: if own.is_some() { Status::Proved } else { Status::StandIn },
        prove_ms: Some(cp_ms),
        verify_ms: Some(cv_ms),
        bytes: Some(cproof.byte_len(&r_cert)),
        peak_mb: cp_mb,
        core_s: cp_ms / 1e3 * th,
        note: match own {
            Some(_) => format!("the slot's certificate in block {carrier}'s footer, {}", profile.name()),
            None => format!("slot {certified}'s certificate (block {carrier}'s footer), same epoch and voters; this slot's is not captured; {}", profile.name()),
        },
    });
    rows.push(Row {
        part: "finality: epoch key table",
        statement: "Dsig.Sidecar.Bls.EpochReceived",
        instances: format!("{n} keys, once per epoch"),
        status: Status::Proved,
        prove_ms: Some(ep_ms),
        verify_ms: Some(ev_ms),
        bytes: Some(eproof.byte_len(&r_epoch.keys)),
        peak_mb: ep_mb,
        core_s: ep_ms / 1e3 * th / EPOCH_SLOTS,
        note: format!(
            "epoch 1117's rank map from the carrier's epoch stakes; shared by every certificate of the epoch; prove includes setup ({:.1} s); \
             the certificate prover's setup ({:.1} s) is once per epoch too",
            ep_setup / 1e3,
            cert_setup / 1e3
        ),
    });
    rows.push(Row {
        part: "finality: certificate witnesses",
        statement: "Dsig.Sidecar.Bls.Cert.Witness.chain; Dsig.Sidecar.Bls.PairingWitness",
        instances: format!("{n} certificate copies and one pairing copy"),
        status: if own.is_some() { Status::Proved } else { Status::StandIn },
        prove_ms: Some(cw_ms),
        verify_ms: None,
        bytes: None,
        peak_mb: None,
        core_s: cw_ms / 1e3,
        note: "bls12381::cert_copies and witness::pairing_copy on one thread (the epoch's key copies are alpenglow_keys_1117.wit, once per epoch)".into(),
    });
}

/// Every signature of a block in `SVMWIRE1` form, in block order (signer key, signature `R || S`,
/// signed message), and the transaction count: the slot prover's readings of the wire.
fn wire_signatures(b: &[u8]) -> (usize, Vec<([u8; 32], [u8; 64], Vec<u8>)>) {
    (wire_transactions(b).unwrap().len(), dsig_sidecar::ed25519::wire_signatures(b).unwrap())
}

/// The slot's Ed25519 signatures as one batch of the sidecar's circuit
/// (`Dsig.Sidecar.Ed25519.ed25519Sidecar_batch_sound`). Standalone mode: the receiver reads each
/// key, signature and message from the slot's transactions (`block-<slot>.wire`, captured) and
/// computes `k = SHA-512(R || A || M) mod L` itself ([`ed25519::challenge`]); the proof verifies
/// against exactly those, so it gives `verify_strict` of every signature of the slot
/// (`Dsig.Sidecar.Link.public_verifyStrict`). The input vectors are computed from each signature
/// by the circuit's run order (`ed25519::witness`). Returns the transaction and signature counts.
fn signatures(slot: u64, rows: &mut Vec<Row>) -> (usize, usize) {
    let (txs, sigs) = wire_signatures(&repo(&format!("consensus/solcap/mainnet/block-{slot}.wire")));
    let items: Vec<([u8; 32], [u8; 64], [u8; 32])> =
        sigs.iter().map(|(key, sig, msg)| (*key, *sig, ed25519::challenge(key, sig, msg))).collect();
    // The input vectors, from the Lean-emitted run order (`ed25519::witness`, Lean
    // `Dsig.Sidecar.Ed25519Run.run_eq`), on one thread: a prover pays this every slot.
    let t = Instant::now();
    let copies: Vec<Vec<Fp25519>> = sigs.iter().map(|(key, sig, msg)| ed25519::witness(key, sig, msg)).collect();
    let wit_ms = t.elapsed().as_secs_f64() * 1e3;
    let (status, what) = (Status::Proved, format!("the signatures of the slot's {txs} transactions"));
    let n = copies.len();
    assert_eq!(n, items.len(), "one input vector per signature of the slot");
    let profile = CircleP256Profile::Everyday80;
    // One batch holds as many copies as the prover's largest domain allows: split the slot into
    // the fewest equal batches the prover accepts.
    let mut parts = 1;
    while ed25519::batch::<Fp25519>(n.div_ceil(parts), profile, dsig_sidecar::Destination::Offchain).is_err() {
        parts += 1;
        assert!(parts <= n, "no batch size the prover accepts");
    }
    let per = n.div_ceil(parts);
    let (mut p_ms, mut v_ms, mut setup_ms, mut bytes) = (0.0, 0.0, 0.0, 0);
    reset_peak();
    for (b, (copies, items)) in copies.chunks(per).zip(items.chunks(per)).enumerate() {
        let k = copies.len();
        let t = Instant::now();
        let sc = ed25519::batch::<Fp25519>(k, profile, dsig_sidecar::Destination::Offchain).unwrap();
        setup_ms += t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (pubs, proof) = on_sidecar_gpu(|| sc.prove::<Fp25519>(copies, &mut XofRng::from_seed([0x25 + b as u8; 32])).unwrap());
        p_ms += t.elapsed().as_secs_f64() * 1e3;
        let receiver = ed25519::batch::<Fp25519>(k, profile, dsig_sidecar::Destination::Offchain).unwrap();
        let t = Instant::now();
        if status == Status::Proved {
            ed25519::verify_batch(&receiver, items, &proof).unwrap();
            let mut other = items.to_vec();
            other[k / 2].2[0] ^= 1;
            assert!(ed25519::verify_batch(&receiver, &other, &proof).is_err(), "the proof is for the slot's own challenges");
        } else {
            receiver.verify(&pubs, &proof).unwrap();
        }
        v_ms += t.elapsed().as_secs_f64() * 1e3;
        bytes += proof.byte_len(&receiver);
    }
    let mb = peak_mb();
    p_ms += setup_ms;
    let msg_bytes: usize = sigs.iter().map(|s| s.2.len()).sum();
    rows.push(Row {
        part: "signatures: Ed25519 verify_strict",
        statement: "Dsig.Sidecar.Ed25519.ed25519Sidecar_batch_sound; Dsig.Sidecar.Link.public_verifyStrict",
        instances: format!("{n} signatures, {parts} batch(es) of up to {per}"),
        status,
        prove_ms: Some(p_ms),
        verify_ms: Some(v_ms),
        bytes: Some(bytes),
        peak_mb: mb,
        core_s: p_ms / 1e3 * threads() as f64,
        note: format!(
            "{what}; prove includes the batches' setup ({:.1} s); k by the receiver over {msg_bytes} message bytes; {}",
            setup_ms / 1e3,
            profile.name()
        ),
    });
    rows.push(Row {
        part: "signatures: witnesses",
        statement: "Dsig.Sidecar.Ed25519Run.run_eq",
        instances: format!("{n} input vectors of {} elements", ed25519::IN_SIZE),
        status: Status::Proved,
        prove_ms: Some(wit_ms),
        verify_ms: None,
        bytes: None,
        peak_mb: None,
        core_s: wit_ms / 1e3,
        note: format!("ed25519::witness (the Lean-emitted run order ed25519.qrun) on one thread, {:.2} ms a signature", wit_ms / n as f64),
    });
    (txs, n)
}

/// The witness of a slab circuit from the words a vector places (as `solana_lattice_term.rs`):
/// rows, then the compressions, twice, then the rows that read their outputs.
fn solve(circuit: &LoadedSlabCircuit, index: &[usize], values: &[u64]) -> Vec<u64> {
    let arx = circuit.arx_output_words();
    let mut all = index.to_vec();
    all.extend(&arx);
    let mut vals = values.to_vec();
    vals.resize(all.len(), 0);
    let solver = CompiledWordWitness::compile(&circuit.word_system().unrolled(), &all).unwrap();
    let mut witness = solver.eval_1_vec(&vals);
    witness.truncate(circuit.num_words());
    for _ in 0..2 {
        circuit.fill_arx(&mut witness);
        for (k, &i) in arx.iter().enumerate() {
            vals[index.len() + k] = witness[i];
        }
        witness = solver.eval_1_vec(&vals);
        witness.truncate(circuit.num_words());
    }
    witness
}

/// Where the provers run: `SOLANA_BLOCK_GPU=1` on the GPU (a Vulkan scope on one GPU service the
/// whole process shares: [`dsig_slab::gpu::try_with_gpu`] for the binary-field provers,
/// `with_sidecar_service` for the native-field ones), `compare` on both, the CPU first, requiring
/// equal proofs; otherwise on the CPU. Needs the `vulkan` feature.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GpuMode {
    Cpu,
    Gpu,
    Compare,
}

fn gpu_mode() -> GpuMode {
    match std::env::var("SOLANA_BLOCK_GPU").as_deref() {
        Ok("1") => GpuMode::Gpu,
        Ok("compare") => GpuMode::Compare,
        _ => GpuMode::Cpu,
    }
}

#[cfg(feature = "vulkan")]
fn gpu_client() -> &'static dsig_slab::gpu::GpuClient {
    static CLIENT: std::sync::OnceLock<dsig_slab::gpu::GpuClient> = std::sync::OnceLock::new();
    CLIENT.get_or_init(|| {
        dsig_slab::gpu::GpuService::start().expect("a Vulkan device with subgroup-32 compute").detach()
    })
}

/// Run a binary-field prover where [`gpu_mode`] says, printing what ran on the device and the
/// host<->device traffic of the scope (the service's, so with several provers at once it counts
/// theirs too).
fn on_gpu<R>(f: impl FnOnce() -> R) -> R {
    run_on_gpu(true, f)
}

/// [`on_gpu`], printing its line only when `report`.
fn run_on_gpu<R>(report: bool, f: impl FnOnce() -> R) -> R {
    if gpu_mode() == GpuMode::Cpu {
        return on_cpu(f);
    }
    #[cfg(feature = "vulkan")]
    {
        let gpu = gpu_client();
        let before = gpu.transfer_stats();
        let (r, stats) = dsig_slab::gpu::try_with_gpu(gpu, f).expect("a GPU scope");
        let moved = gpu.transfer_stats().since(&before);
        if !report {
            return r;
        }
        println!(
            "  on {}: {} commits, {} opens, pcs kernels {:.1} ms, {} dense sessions ({:.1} ms), {} row sessions ({:.1} ms), \
             {} CPU fallbacks; {} jobs, up {} B, down {} B",
            gpu.info().name,
            stats.binpcs_commits,
            stats.binpcs_opens,
            stats.binpcs_gpu_kernel_ms,
            stats.dense_sessions_started,
            stats.dense_gpu_kernel_ms,
            stats.pointer_link_row_sessions,
            stats.pointer_link_row_gpu_kernel_ms,
            stats.cpu_fallbacks,
            moved.jobs,
            moved.upload_bytes,
            moved.download_bytes,
        );
        r
    }
    #[cfg(not(feature = "vulkan"))]
    {
        let _ = report;
        panic!("SOLANA_BLOCK_GPU needs a build with --features vulkan")
    }
}

/// The GPU service's counters ([`ServiceStats`](dsig_slab::gpu::dsig_vulkan::service::ServiceStats))
/// when the provers run on it, with its peak of device-local bytes started over.
#[cfg(feature = "vulkan")]
fn service_mark() -> Option<dsig_slab::gpu::dsig_vulkan::service::ServiceStats> {
    (gpu_mode() != GpuMode::Cpu).then(|| {
        let gpu = gpu_client();
        gpu.reset_vram_peak();
        gpu.service_stats()
    })
}

#[cfg(not(feature = "vulkan"))]
fn service_mark() -> Option<()> {
    None
}

/// The GPU service's line since `mark`: its thread's busy share, the share of wall time the
/// device's queue held work, jobs and device-local bytes.
#[cfg(feature = "vulkan")]
fn service_since(mark: &Option<dsig_slab::gpu::dsig_vulkan::service::ServiceStats>) -> String {
    mark.as_ref().map_or_else(|| "CPU only".into(), |m| gpu_client().service_stats().since(m).line())
}

#[cfg(not(feature = "vulkan"))]
fn service_since(_: &Option<()>) -> String {
    "CPU only".into()
}

/// Each GPU phase's device-memory reservations so far: their count, largest estimate and peak,
/// and the time they waited for room.
fn print_phases() {
    #[cfg(feature = "vulkan")]
    if gpu_mode() != GpuMode::Cpu {
        for p in gpu_client().phase_stats() {
            println!("  reserved {}", p.line());
        }
    }
}

/// Run a native-field (sidecar) prover where [`gpu_mode`] says: its BaseFold commitments and GKR
/// tables on the GPU service ([`dsig_sidecar::accel`]), printing what ran there. `compare` proves
/// on the CPU first and requires the same result.
/// `f` on the CPU alone, the reference of every comparison here: no automatic GPU dispatch (the
/// slab's policy Off), and the test shows it ran no device job, neither through automatic
/// dispatch on this thread nor on the GPU service the GPU side uses.
fn on_cpu<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(feature = "vulkan")]
    {
        use dsig_slab::gpu::{GpuPolicy, auto_gpu_stats, set_gpu_policy};
        set_gpu_policy(GpuPolicy::Off);
        let auto = auto_gpu_stats();
        let jobs = (gpu_mode() != GpuMode::Cpu).then(|| gpu_client().transfer_stats().jobs);
        let r = f();
        assert_eq!(auto_gpu_stats(), auto, "the CPU reference dispatched no automatic device job");
        if let Some(jobs) = jobs {
            let ran = gpu_client().transfer_stats().jobs - jobs;
            assert_eq!(ran, 0, "the CPU reference ran no job on the GPU service");
            println!("  CPU reference: 0 device jobs");
        }
        r
    }
    #[cfg(not(feature = "vulkan"))]
    f()
}

fn on_sidecar_gpu<R: PartialEq + std::fmt::Debug>(f: impl Fn() -> R) -> R {
    let mode = gpu_mode();
    if mode == GpuMode::Cpu {
        return on_cpu(f);
    }
    let on_cpu = (mode == GpuMode::Compare).then(|| on_cpu(&f));
    #[cfg(feature = "vulkan")]
    {
        let gpu = gpu_client();
        let (bf, gkr) = (gpu.sidecar_stats(), gpu.sidecar_gkr_stats());
        let r = dsig_slab::gpu::dsig_vulkan::service::with_sidecar_service(gpu, f);
        let (bf2, gkr2) = (gpu.sidecar_stats(), gpu.sidecar_gkr_stats());
        println!(
            "  on {}: {} commits ({:.1} ms kernels, {:.1} ms domains), {} GKR sessions ({} jobs, {:.1} ms)",
            gpu.info().name,
            bf2.commits - bf.commits,
            bf2.kernel_ms - bf.kernel_ms,
            bf2.domain_ms - bf.domain_ms,
            gkr2.sessions - gkr.sessions,
            gkr2.jobs - gkr.jobs,
            gkr2.job_ms - gkr.job_ms,
        );
        if let Some(c) = on_cpu {
            assert_eq!(c, r, "the native-field prover's CPU and GPU results");
        }
        r
    }
    #[cfg(not(feature = "vulkan"))]
    {
        let _ = on_cpu;
        panic!("SOLANA_BLOCK_GPU needs a build with --features vulkan")
    }
}

/// Run native-field provers that share one rng (the epoch table and its certificate) in the
/// GPU's sidecar scope when [`gpu_mode`] is not the CPU, without a comparison (the rng's draws
/// are the same on either side, so the proofs are too).
fn in_sidecar_scope<R>(f: impl FnOnce() -> R) -> R {
    if gpu_mode() == GpuMode::Cpu {
        return on_cpu(f);
    }
    #[cfg(feature = "vulkan")]
    {
        dsig_slab::gpu::dsig_vulkan::service::with_sidecar_service(gpu_client(), f)
    }
    #[cfg(not(feature = "vulkan"))]
    panic!("SOLANA_BLOCK_GPU needs a build with --features vulkan")
}

/// A bank step's witness: its run order when given, else the generic solver.
fn bank_witness(circuit: &LoadedSlabCircuit, index: &[usize], values: &[u64], slrn: Option<&[u8]>) -> Vec<u64> {
    match slrn {
        Some(slrn) => circuit.run(slrn, values).unwrap(),
        None => solve(circuit, index, values),
    }
}

/// Solve, prove and receive one bank-step circuit; its output must be the bank hash the vector's
/// trailer records. Chain data is public and the step is only folded, so the proof is the
/// transparent one (`prove_slab_circuit_transparent`, Everyday80's off-chain rows, the claims
/// opened directly). Returns prove ms, verify ms, bytes, peak MB, the instances of each arx block
/// (the lattice terms' BLAKE3, the bank hash's SHA-256, the XOF's BLAKE3), the circuit's words and
/// the witness ms: the step's run order (`{stem}.slrn`, `solana-consensus-emit`, checked by
/// `Circuit.runOkFast`) run on the vector's values when given, else the generic row solver compiled
/// over the unrolled rows.
fn bank_proof(slcl: &[u8], vec: &[u8], slrn: Option<&[u8]>) -> (f64, f64, usize, Option<u64>, Vec<usize>, usize, f64) {
    let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).unwrap();
    let (index, values, frozen) = placed(vec);
    let t = Instant::now();
    let witness = bank_witness(&circuit, &index, &values, slrn);
    let w_ms = t.elapsed().as_secs_f64() * 1e3;
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
    assert_eq!(digest, frozen, "the circuit's output is the recorded bank hash");
    // The prover checks the witness itself (bank_step_prover_names_the_failing_row_and_instance).
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let prove = || prove_slab_circuit_transparent(&circuit, &io, &witness, CONTEXT, target, dest, &mut XofRng::from_seed([0xB5; 32])).unwrap();
    let on_cpu = (gpu_mode() == GpuMode::Compare).then(|| {
        let t = Instant::now();
        (on_cpu(prove), t.elapsed().as_secs_f64() * 1e3)
    });
    reset_peak();
    let t = Instant::now();
    let proof = on_gpu(prove);
    let (p_ms, mb) = (t.elapsed().as_secs_f64() * 1e3, peak_mb());
    if let Some((cpu, cpu_ms)) = on_cpu {
        assert!(cpu == proof, "the GPU bank-step proof differs from the CPU's");
        println!("  bank step: CPU {cpu_ms:.1} ms, GPU {p_ms:.1} ms ({:.2}x), proofs identical (load {})", cpu_ms / p_ms, load());
    }
    // The receiver: the circuit loaded afresh, the public words.
    let receiver = LoadedSlabCircuit::from_slcl_bytes(slcl).unwrap();
    let t = Instant::now();
    verify_slab_circuit_transparent(&receiver, &io, CONTEXT, target, dest, &proof).unwrap();
    let v_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = io.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(verify_slab_circuit_transparent(&receiver, &other, CONTEXT, target, dest, &proof).is_err());
    (p_ms, v_ms, proof.byte_len(), mb, circuit.arx_instances(), circuit.num_words(), w_ms)
}

/// The accounts lattice hash and the bank hash: the slot's own bank step when it is emitted,
/// otherwise the bank step with tree openings of the captured private bank, scaled to slot
/// 482,658,242's compressions by its price per compression.
fn bank(slot: u64, rows: &mut Vec<Row>) {
    let th = threads() as f64;
    let at = |name: &str| from_dirs("SOLANA_BLOCK_DIR", &format!("{slot}/{name}"));
    let own = [("solana_bank_step_open", "Solana.OpenStep.stepCircuit_step", "changed chunks opened"), ("solana_bank_step", "Solana.Step.stepCircuit_step", "every image hashed whole")]
        .into_iter()
        .find_map(|(stem, st, how)| Some((at(&format!("{stem}.slcl"))?, at(&format!("{stem}.vec"))?, at(&format!("{stem}.slrn")), st, how)));
    if let Some((slcl, vec, slrn, statement, how)) = own {
        let (p, v, b, mb, arx, words, w) = bank_proof(&slcl, &vec, slrn.as_deref());
        rows.push(Row {
            part: "bank: lattice hash and bank hash",
            statement,
            instances: format!("{} compressions {arx:?}", arx.iter().sum::<usize>()),
            status: Status::Proved,
            prove_ms: Some(p),
            verify_ms: Some(v),
            bytes: Some(b),
            peak_mb: mb,
            core_s: p / 1e3 * th,
            note: format!("the slot's whole change table from Svm's replay, {how}, {words} words, one transparent proof (Everyday80, off-chain rows)"),
        });
        rows.push(Row {
            part: "bank: witness",
            statement: "-",
            instances: format!("{words} words"),
            status: Status::Proved,
            prove_ms: Some(w),
            verify_ms: None,
            bytes: None,
            peak_mb: None,
            core_s: w / 1e3 * th,
            note: match slrn {
                Some(_) => "the step's run order (solana-consensus-emit .slrn, checked by Circuit.runOkFast) on the vector's values".into(),
                None => "generic solver setup (CompiledWordWitness compiled over the unrolled rows, then run); a run order from the step's definitions removes it".into(),
            },
        });
        return;
    }
    let (Some(slcl), Some(vec)) = (from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.slcl"), from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.vec")) else {
        rows.push(Row::estimate(
            "bank: lattice hash and bank hash",
            "Solana.OpenStep.stepCircuit_step",
            format!("{REF_BLAKE3_OPENED} BLAKE3 compressions (changed chunks opened, slot {REF_SLOT})"),
            REF_BLAKE3_OPENED as f64 * 183e-6,
            "no bank step in SOLANA_BLOCK_DIR or SOLANA_STEP_DIR; 183 us a compression (bank step, 1.10 s for 6,041)".into(),
        ));
        return;
    };
    let slrn = from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.slrn");
    let (p, v, b, mb, arx, _, w) = bank_proof(&slcl, &vec, slrn.as_deref());
    let n: usize = arx.iter().sum();
    let per = p / 1e3 * th / n as f64;
    let wper = w / 1e3 * th / n as f64;
    rows.push(Row {
        part: "bank: lattice hash and bank hash",
        statement: "Solana.OpenStep.stepCircuit_step",
        instances: format!("{REF_BLAKE3_OPENED} BLAKE3 compressions (changed chunks opened, slot {REF_SLOT})"),
        status: Status::StandIn,
        prove_ms: Some(p),
        verify_ms: Some(v),
        bytes: Some(b),
        peak_mb: mb,
        core_s: per * REF_BLAKE3_OPENED as f64,
        note: format!(
            "measured on the private Agave bank fill.json ({arx:?} compressions: {:.0} us each), scaled; whole images would be \
             {REF_BLAKE3_WHOLE} compressions, {:.0} core-s; the slot's bank step is not in SOLANA_BLOCK_DIR",
            per * 1e6,
            per * REF_BLAKE3_WHOLE as f64,
        ),
    });
    rows.push(Row {
        part: "bank: witness",
        statement: "-",
        instances: format!("for {REF_BLAKE3_OPENED} compressions"),
        status: Status::StandIn,
        prove_ms: Some(w),
        verify_ms: None,
        bytes: None,
        peak_mb: None,
        core_s: wper * REF_BLAKE3_OPENED as f64,
        note: format!(
            "{} on the private bank ({:.0} us a compression), scaled; slot 482,658,308's own: 76.6 s by the generic solver, 0.46 s by its run order (solcons, bench core)",
            if slrn.is_some() { "run order" } else { "generic solver" },
            wper * 1e6
        ),
    });
}

/// The parts no prover runs on a real slot yet, with their estimates and sources.
fn estimates(txs: usize, sigs: usize, rows: &mut Vec<Row>) {
    let note = "docs/notes/solana-keep-up.md";
    let instructions = REF_INSTRUCTIONS * txs / REF_TRANSACTIONS;
    rows.push(Row::estimate(
        "execution: every transaction",
        "SolanaLift.Checked.checkedLane_run (TransferChecked only)",
        format!("{txs} transactions, about {instructions} sBPF instructions"),
        instructions as f64 * 1.03e-6,
        format!(
            "a model: no slot's transactions are proved end to end to Svm.executeTxn; instructions at slot {REF_SLOT}'s {:.0} a transaction; \
             1.03 us an instruction, function-path templates (0.67 whole-run, 2.3 segments), {note}; measured on the paths that lift \
             (slot {REF_SLOT}, one bench core, svmexec): 0.40 us an instruction for the failing transactions' template (tests/fail_lanes.rs, \
             Classical128 transparent; 0.52 at Everyday80), 0.18-0.19 for tx 167's SPL Token CPI callee runs (tests/cpi_lanes.rs)",
            REF_INSTRUCTIONS as f64 / REF_TRANSACTIONS as f64
        ),
    ));
    rows.push(Row::estimate(
        "execution: cold tier and read/write table",
        "-",
        "code no template covers; 0.108 table accesses an instruction".into(),
        0.0,
        format!("does not exist; no price; the table's 1.7 core-s is inside the execution row ({note})"),
    ));
    rows.push(Row::estimate(
        "signatures: challenge k = SHA-512(R||A||M)",
        "Dsig.Curves.HashCircuit",
        format!("about {} SHA-512 compressions", 11 * sigs),
        4.9 * sigs as f64 / 554.0,
        format!("the receiver computes k from the messages; in a proof about 0.8 ms a compression ({note})"),
    ));
    rows.push(Row::estimate(
        "signatures: link to the binary side",
        "Dsig.Sidecar.ParityLink",
        format!("{sigs} signatures"),
        sigs as f64 * 0.95e-3,
        "the linked mode (A_enc, R_enc and k by the parity link) costs 44.05 against 43.1 ms a signature standalone for slot \
         482,658,308's 1,110 (Everyday80, rate 1/16; 42.65 against 42.33 at 554; sidecar-ed, one bench core, 1,936-slot circuit, \
         link of 2^24 positions since efba139a0: 8,192 copies a batch)"
            .into(),
    ));
    rows.push(Row::estimate(
        "PoH entries and signature Merkle roots",
        "PanZk.Solana.PohSlab.segCircuit; PanZk.Solana.MerkleSlab",
        format!("about {} SHA-256 compressions (2(2k-1) a k-signature entry, 2 for its mixin)", 4 * sigs),
        4.0 * sigs as f64 * 0.36e-3,
        format!("PohSlab.segCircuit with the mixin in circuit (93ab6bacd), not emitted for a slot; about 0.36 ms a compression ({note})"),
    ));
    rows.push(Row::estimate(
        "finality: BlockId opening to the bank hash",
        "Solana.AlpenglowBlock.opens",
        "about 130 SHA-256 compressions (five shred leaves, their paths, the BlockId tree)".into(),
        130.0 * 0.36e-3,
        "the receiver opens it natively (runChecks; alpenglow-cert-emit runs it on the capture); no circuit".into(),
    ));
    rows.push(Row::estimate(
        "chain receipt: the slot as a join leaf, joins",
        "-",
        "1/3 of a four-child join per slot".into(),
        7.2,
        format!("a slot's proofs as one leaf of the join tree is not built; a four-child join is 5.4 s on 4 threads, 1.8 to 7.2 core-s a slot ({note})"),
    ));
}

fn print_table(slot: u64, txs: usize, sigs: usize, rows: &[Row]) {
    let th = threads();
    println!("\nslot {slot}: every proof it needs ({txs} transactions, {sigs} signatures; prover threads {th}, load {})", load());
    println!("{:<44} {:<15} {:>10} {:>9} {:>9} {:>8} {:>9}  {:<34} {}", "part", "status", "prove ms", "verify ms", "bytes", "peak MB", "core-s", "instances", "statement; note");
    let opt = |x: Option<f64>| x.map_or("-".into(), |v| format!("{v:.1}"));
    for r in rows {
        println!(
            "{:<44} {:<15} {:>10} {:>9} {:>9} {:>8} {:>9.3}  {:<34} {}; {}",
            r.part,
            r.status.label(),
            opt(r.prove_ms),
            opt(r.verify_ms),
            r.bytes.map_or("-".into(), |b| b.to_string()),
            r.peak_mb.map_or("-".into(), |b| b.to_string()),
            r.core_s,
            r.instances,
            r.statement,
            r.note
        );
    }
    let sum = |f: &dyn Fn(&Row) -> bool| rows.iter().filter(|r| f(r)).map(|r| r.core_s).sum::<f64>();
    let proved = sum(&|r| r.status == Status::Proved);
    let stand = sum(&|r| r.status == Status::StandIn);
    let est = sum(&|r| r.status == Status::NotProved);
    let outside = sum(&|r| r.status == Status::Outside);
    let unpriced: Vec<&str> = rows.iter().filter(|r| r.status == Status::NotProved && r.core_s == 0.0).map(|r| r.part).collect();
    let total = proved + stand + est + outside;
    let bytes: usize = rows.iter().filter_map(|r| r.bytes).sum();
    let verify: f64 = rows.iter().filter(|r| r.part != "finality: epoch key table").filter_map(|r| r.verify_ms).sum();
    let latency = rows.iter().filter(|r| r.part != "finality: epoch key table").filter_map(|r| r.prove_ms).fold(0.0f64, f64::max) / 1e3;
    println!(
        "core-seconds per slot: {total:.1} = proved {proved:.1} + stand-in {stand:.1} + measured elsewhere {outside:.1} + estimated {est:.1}; \
         every wall second a prover spends per slot counts, witnesses and setup included; unpriced: {unpriced:?}"
    );
    println!(
        "cores to keep up with {SLOT_SECONDS} s slots: {:.0} (proved parts alone {:.1}); proofs measured {bytes} B, receiver {verify:.1} ms a slot",
        total / SLOT_SECONDS,
        proved / SLOT_SECONDS
    );
    println!(
        "lag with that many cores: one slot's latency, its largest measured part {latency:.1} s at {th} threads (parts side by side), \
         plus the join tree above it (not built: 5.4 s a level, four children); finite because slots prove independently"
    );
}

/// One slot, every part: the proofs that exist run on it and are received; the rest are rows
/// marked NOT PROVED YET with their estimates.
#[test]
#[ignore = "proves the epoch's 644 key copies (about 7 GB) and the slot's parts; needs scripts/emit-all panzk/alpenglow-cert and SOLANA_STEP_DIR"]
fn one_slot_every_part() {
    let slot = slot();
    let mut rows = Vec::new();
    finality(slot, &mut rows);
    let (txs, sigs) = signatures(slot, &mut rows);
    bank(slot, &mut rows);
    estimates(txs, sigs, &mut rows);
    print_table(slot, txs, sigs, &rows);
}

/// One slot's proving work with its inputs loaded: the certificate on the epoch's committed table,
/// the signature batches, and the bank step (the slot's own from `$SOLANA_BLOCK_DIR`, else the
/// private bank's tree-opened step from `$SOLANA_STEP_DIR`), whose witness each proof computes
/// again (its run order when given), since a prover pays it every slot.
struct SlotWork<'a> {
    cert: &'a BlsCertificate,
    table: &'a dsig_sidecar::sidecar::TableState<FpBls381>,
    /// The epoch's key copies and the slot's certificate (bits, signature, `H`), whose input
    /// vectors each proof computes again.
    key_copies: &'a [Vec<FpBls381>],
    cert_bits: Vec<bool>,
    cert_sig: [u8; 96],
    cert_h: G2Coords,
    /// The signature batches: each prover and its signatures (key, signature, message), whose
    /// input vectors each proof computes again.
    sigs: Vec<(dsig_sidecar::sidecar::Sidecar<Fp25519>, Vec<([u8; 32], [u8; 64], Vec<u8>)>)>,
    bank: LoadedSlabCircuit,
    bank_io: Vec<u64>,
    bank_index: Vec<usize>,
    bank_values: Vec<u64>,
    bank_slrn: Option<Vec<u8>>,
}

/// One slot's wall ms by part, in the order [`SlotWork::prove`] runs them: the proofs, then the
/// receivers' checks of the signature batches and the bank step (0 when not received).
#[derive(Clone, Copy, Default)]
struct PartMs([f64; 6]);

impl PartMs {
    const NAMES: [&'static str; 6] = ["certificate", "Ed25519 inputs", "Ed25519 proof", "bank witness", "bank proof", "receive"];

    fn total(&self) -> f64 {
        self.0.iter().sum()
    }

    fn line(&self) -> String {
        Self::NAMES.iter().zip(self.0).map(|(n, ms)| format!("{n} {ms:.0}")).collect::<Vec<_>>().join(", ")
    }

    fn mean(xs: impl Iterator<Item = PartMs>) -> PartMs {
        let (mut sum, mut n) = (PartMs::default(), 0.0);
        for x in xs {
            for (a, b) in sum.0.iter_mut().zip(x.0) {
                *a += b;
            }
            n += 1.0;
        }
        PartMs(sum.0.map(|a| a / f64::max(n, 1.0)))
    }
}

impl SlotWork<'_> {
    /// Prove the three parts one after another on the calling thread, and when `receive` check
    /// the signature batches' and the bank step's proofs by their verifiers. Returns the wall ms
    /// of each part.
    fn prove(&self, seed: u8, receive: bool) -> PartMs {
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut ms = [0.0; 6];
        let mut lap = {
            let mut t = Instant::now();
            move || {
                let e = t.elapsed().as_secs_f64() * 1e3;
                t = Instant::now();
                e
            }
        };
        let (cproof, sproofs) = in_sidecar_scope(|| {
            let (copies, end) = cert_copies_of(self.key_copies, &self.cert_bits);
            let pairing = pairing_copy(&self.cert_sig, &self.cert_h, &[end[1], end[2]]).expect("the signature decodes");
            let (_, cproof) = self.cert.prove::<FpBls381>(self.table, &copies, &pairing, &mut rng).unwrap();
            ms[0] = lap();
            let sproofs: Vec<_> = self
                .sigs
                .iter()
                .map(|(sc, items)| {
                    let copies: Vec<Vec<Fp25519>> = items.iter().map(|(k, s, m)| ed25519::witness(k, s, m)).collect();
                    ms[1] += lap();
                    let p = sc.prove::<Fp25519>(&copies, &mut rng).unwrap();
                    ms[2] += lap();
                    p
                })
                .collect();
            (cproof, sproofs)
        });
        let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
        let witness = bank_witness(&self.bank, &self.bank_index, &self.bank_values, self.bank_slrn.as_deref());
        ms[3] = lap();
        let bproof =
            run_on_gpu(false, || prove_slab_circuit_transparent(&self.bank, &self.bank_io, &witness, CONTEXT, target, dest, &mut rng).unwrap());
        ms[4] = lap();
        assert!(cproof.byte_len(self.cert) > 0);
        if receive {
            for ((sc, _), (pubs, sproof)) in self.sigs.iter().zip(&sproofs) {
                sc.verify(pubs, sproof).unwrap();
            }
            verify_slab_circuit_transparent(&self.bank, &self.bank_io, CONTEXT, target, dest, &bproof).unwrap();
            ms[5] = lap();
        }
        PartMs(ms)
    }
}

/// One slot of a stream: when it arrived, when a worker started it and when its proofs were
/// done (seconds from the stream's start), and its parts' times.
#[derive(Clone, Copy, Default)]
struct Proved {
    arrival: f64,
    start: f64,
    finish: f64,
    parts: PartMs,
}

/// A stream of slots arriving every `interval` seconds (all at once at 0), proved by `workers`
/// threads that each take the next slot that has arrived (and receive it when `receive`).
fn stream(work: &SlotWork, slots: usize, workers: usize, interval: f64, receive: bool) -> Vec<Proved> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let done = Mutex::new(vec![Proved::default(); slots]);
    let t0 = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= slots {
                    return;
                }
                let arrival = i as f64 * interval;
                let now = t0.elapsed().as_secs_f64();
                if arrival > now {
                    std::thread::sleep(std::time::Duration::from_secs_f64(arrival - now));
                }
                let start = t0.elapsed().as_secs_f64();
                let parts = work.prove(i as u8, receive);
                done.lock().unwrap()[i] = Proved { arrival, start, finish: t0.elapsed().as_secs_f64(), parts };
            });
        }
    });
    done.into_inner().unwrap()
}

/// Consecutive slots proved in parallel: a stream of `SOLANA_STREAM_SLOTS` slots (default three
/// per worker), each the slot's work of [`SlotWork`], proved by `SOLANA_STREAM_WORKERS` threads
/// (default 4) that share the process's pool of `DSIG_THREADS` and, with `SOLANA_BLOCK_GPU=1`, one
/// GPU service. One slot alone is measured first. Then the throughput: every slot queued at
/// once, slots per second over the second half of the finishes (the workers are all busy by
/// then), each part's mean time under that load, the GPU service's busy shares and device memory,
/// the process's peak resident set. Then the stream at an interval of 1.25 and 0.8 times one
/// slot per throughput: with the slower arrivals every slot's lag (finish minus arrival) stays
/// about one loaded slot's latency however long the stream runs; with the faster ones it grows
/// with every slot. Keeping up with 400 ms slots takes `2.5 / throughput` copies of this box. The
/// certificate is the slot's when captured, else slot 482,658,308's; the signatures are the slot's.
/// The bank step's prover checks its witness itself, the whole of what `check_witness` checks: a
/// witness with one wrong arx output word, and one with one wrong word of an AND row, make
/// `prove()` return the error `check_witness` returns (`Unsatisfied` at the arx block and
/// instance, at the AND row), on the CPU and, with `SOLANA_BLOCK_GPU` set, inside a GPU
/// scope, where the arx slots are written and compared on the device.
/// The witness check of the slot's bank step (the compiled Lean check, every arx instance's
/// registers computed first) and the location of a refused witness, timed on one thread: what a
/// prover's pre-check costs at this size.
#[test]
#[ignore = "needs the slot's bank step in SOLANA_BLOCK_DIR"]
fn bank_step_witness_check_time() {
    let slot = slot();
    let at = |name: &str| from_dirs("SOLANA_BLOCK_DIR", &format!("{slot}/{name}"));
    let stem = ["solana_bank_step_open", "solana_bank_step"].into_iter().find(|s| at(&format!("{s}.slcl")).is_some()).expect("the slot's bank step");
    let (slcl, vec) = (at(&format!("{stem}.slcl")).unwrap(), at(&format!("{stem}.vec")).unwrap());
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    let (index, values, _) = placed(&vec);
    let good = bank_witness(&circuit, &index, &values, at(&format!("{stem}.slrn")).as_deref());
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| good[i]).collect();
    for _ in 0..3 {
        let t = std::time::Instant::now();
        let regs = circuit.arx_registers(&good);
        let t_regs = t.elapsed();
        let t = std::time::Instant::now();
        assert_eq!(circuit.check_witness(&io, &good), Ok(()));
        println!(
            "  bank step {stem}: {} words, {} bytes, {} registers ({t_regs:?}); check_witness {:?}",
            good.len(),
            slcl.len(),
            regs.len(),
            t.elapsed()
        );
    }
    let mut w = good.clone();
    let i = *circuit.arx_output_words().last().unwrap();
    w[i] ^= 1;
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&k| w[k]).collect();
    let t = std::time::Instant::now();
    let e = circuit.check_witness(&io, &w).unwrap_err();
    println!("  bank step: {e:?} in {:?} (check and locate)", t.elapsed());
}

/// The slot's bank step alone, timed: the circuit loaded, its witness by the run order and its
/// transparent proof, `SOLANA_BANK_REPEAT` (default 3) times in one process, each proof the same
/// bytes, the last one received. Prints the proof's length and BLAKE3, so that a change meant to
/// leave the proof as it was can be compared across builds.
#[test]
#[ignore = "needs the slot's bank step in SOLANA_BLOCK_DIR"]
fn bank_step_prover_time() {
    let slot = slot();
    let at = |name: &str| from_dirs("SOLANA_BLOCK_DIR", &format!("{slot}/solana_bank_step_open.{name}"));
    let (slcl, vec, slrn) = (at("slcl").expect("the slot's bank step"), at("vec").unwrap(), at("slrn"));
    let t = Instant::now();
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    println!("  bank step: {} words, {} bytes, loaded in {:?}", circuit.num_words(), slcl.len(), t.elapsed());
    let (index, values, _) = placed(&vec);
    let repeat: usize = std::env::var("SOLANA_BANK_REPEAT").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let mut last = None;
    for _ in 0..repeat {
        let t = Instant::now();
        let witness = bank_witness(&circuit, &index, &values, slrn.as_deref());
        let t_witness = t.elapsed();
        let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
        let t = Instant::now();
        let proof = prove_slab_circuit_transparent(&circuit, &io, &witness, CONTEXT, target, dest, &mut XofRng::from_seed([0xB5; 32])).unwrap();
        let t_prove = t.elapsed();
        let bytes = proof.to_bytes();
        println!("  bank step: witness {t_witness:?}, prove {t_prove:?}, {} bytes, blake3 {}", bytes.len(), blake3::hash(&bytes).to_hex());
        if let Some((_, _, before)) = &last {
            assert!(*before == bytes, "the same seed gives the same proof");
        }
        last = Some((io, proof, bytes));
    }
    let (io, proof, _) = last.expect("at least one proof");
    let t = Instant::now();
    verify_slab_circuit_transparent(&circuit, &io, CONTEXT, target, dest, &proof).unwrap();
    println!("  bank step: received in {:?}", t.elapsed());
}

#[test]
#[ignore = "needs the slot's bank step in SOLANA_BLOCK_DIR"]
fn bank_step_prover_names_the_failing_row_and_instance() {
    let slot = slot();
    let at = |name: &str| from_dirs("SOLANA_BLOCK_DIR", &format!("{slot}/{name}"));
    let stem = ["solana_bank_step_open", "solana_bank_step"].into_iter().find(|s| at(&format!("{s}.slcl")).is_some()).expect("the slot's bank step");
    let (slcl, vec) = (at(&format!("{stem}.slcl")).unwrap(), at(&format!("{stem}.vec")).unwrap());
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    let (index, values, _) = placed(&vec);
    let good = bank_witness(&circuit, &index, &values, at(&format!("{stem}.slrn")).as_deref());
    let io_of = |w: &[u64]| -> Vec<u64> { circuit.pub_io_words().iter().map(|&i| w[i]).collect() };
    // The first of `candidates` whose bit 0 flipped `check_witness` refuses as `want` says.
    let flipped = |candidates: Vec<usize>, want: fn(&SlabCircuitError) -> bool| -> (Vec<u64>, SlabCircuitError) {
        for i in candidates {
            let mut w = good.clone();
            w[i] ^= 1;
            if let Err(e) = circuit.check_witness(&io_of(&w), &w)
                && want(&e)
            {
                return (w, e);
            }
        }
        panic!("no candidate word gives the wanted error");
    };
    let outputs: Vec<usize> = circuit.arx_output_words().into_iter().rev().step_by(997).collect();
    let arx = flipped(outputs, |e| matches!(e, SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::Arx(..)) }));
    let and = flipped((good.len() / 3..good.len()).step_by(4099).collect(), |e| matches!(e, SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::AndRow(_)) }));
    for (w, want) in [arx, and] {
        let io = io_of(&w);
        let prove = || {
            prove_slab_circuit_transparent(&circuit, &io, &w, CONTEXT, BinTarget::Everyday80, Destination::Offchain, &mut XofRng::from_seed([0xB5; 32]))
                .map(|_| ())
                .unwrap_err()
        };
        assert_eq!(on_cpu(prove), want, "the CPU prover's error");
        if gpu_mode() != GpuMode::Cpu {
            assert_eq!(on_gpu(prove), want, "the GPU prover's error");
        }
        println!("  bank step: {want:?} from the prover (gpu mode {})", std::env::var("SOLANA_BLOCK_GPU").unwrap_or_default());
    }
}

#[test]
#[ignore = "proves the epoch's key table and then a stream of slots on several threads (several GB each)"]
fn consecutive_slots_in_parallel_keep_a_finite_lag() {
    let slot = slot();
    let workers: usize = std::env::var("SOLANA_STREAM_WORKERS").ok().and_then(|s| s.parse().ok()).unwrap_or(4);
    let slots: usize = std::env::var("SOLANA_STREAM_SLOTS").ok().and_then(|s| s.parse().ok()).unwrap_or(3 * workers);
    assert!(slots >= 2, "a throughput needs two slots");

    let (certified, carrier) = CERTIFICATES.iter().find(|c| c.0 == slot).copied().unwrap_or(CERTIFICATES[0]);
    let (_, stakes) = solcap_rows(&repo(&format!("consensus/helius/mainnet/block-{carrier}.footer.solcap"))).unwrap();
    let n = rank_map(&stakes).len();
    let footer = String::from_utf8(repo(&format!("consensus/helius/mainnet/block-{carrier}.footer.json"))).unwrap();
    let fast = FastCertificate::from_footer(&footer, n).unwrap();
    assert_eq!(fast.slot, certified);
    let profile = CircleP256Profile::Everyday80;
    let epoch = BlsEpoch::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let key_copies = parse_witnesses(&sidecar_circuit("alpenglow_keys_1117.wit"), epoch.keys.circuit.in_size).unwrap();
    let (_, _, table) = in_sidecar_scope(|| epoch.prove::<FpBls381>(&key_copies, &mut XofRng::from_seed([0x5b; 32])).unwrap());
    let cert = BlsCertificate::new::<FpBls381>(n, profile, dsig_sidecar::Destination::Offchain).unwrap();

    let (_, sigs) = wire_signatures(&repo(&format!("consensus/solcap/mainnet/block-{slot}.wire")));
    let at = |name: &str| from_dirs("SOLANA_BLOCK_DIR", &format!("{slot}/{name}"));
    let own = ["solana_bank_step_open", "solana_bank_step"]
        .into_iter()
        .find_map(|stem| Some((at(&format!("{stem}.slcl"))?, at(&format!("{stem}.vec"))?, at(&format!("{stem}.slrn")))));
    let (slcl, vec, slrn) = match own {
        Some(sv) => sv,
        None => (
            from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.slcl").expect("a bank step in SOLANA_BLOCK_DIR or SOLANA_STEP_DIR"),
            from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.vec").unwrap(),
            from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.slrn"),
        ),
    };
    let bank = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    let (index, values, _) = placed(&vec);
    let witness = bank_witness(&bank, &index, &values, slrn.as_deref());
    let bank_io = bank.pub_io_words().iter().map(|&i| witness[i]).collect();
    drop(witness);
    let work = SlotWork {
        cert: &cert,
        table: &table,
        key_copies: &key_copies,
        cert_h: hash_to_g2(&fast.payload()),
        cert_bits: fast.bits,
        cert_sig: fast.sig,
        sigs: {
            let mut parts = 1;
            while ed25519::batch::<Fp25519>(sigs.len().div_ceil(parts), profile, dsig_sidecar::Destination::Offchain).is_err() {
                parts += 1;
            }
            sigs
                .chunks(sigs.len().div_ceil(parts))
                .map(|c| (ed25519::batch::<Fp25519>(c.len(), profile, dsig_sidecar::Destination::Offchain).unwrap(), c.to_vec()))
                .collect()
        },
        bank,
        bank_io,
        bank_index: index,
        bank_values: values,
        bank_slrn: slrn,
    };
    work.prove(0xFF, true);
    let alone = work.prove(0xFE, true);
    let c = alone.total() / 1e3;
    let mode = match gpu_mode() {
        GpuMode::Cpu => "CPU".to_string(),
        _ => format!("GPU {}", std::env::var("VK_DRIVER_FILES").map_or("default ICD".into(), |p| p.rsplit('/').next().unwrap_or("").to_string())),
    };
    println!(
        "\nslot {slot}'s work (certificate, {} signatures, bank step) on {mode}: {c:.2} s alone ({}); {workers} workers, {slots} slots, \
         prover threads {}, load {}",
        work.sigs.iter().map(|b| b.1.len()).sum::<usize>(),
        alone.line(),
        threads(),
        load()
    );

    // Slots per second over the last finishes (the workers all busy by then), with each slot received
    // and without; the first sets the lag runs' intervals. The workers finish about together, so what is
    // counted starts and ends at a whole round of them: half a round more counts slots in no time.
    let half = (slots / 2).next_multiple_of(workers);
    assert!(half < slots && slots.is_multiple_of(workers), "two rounds of the {workers} workers at least, and whole ones");
    let throughput = |receive: bool| {
        let mark = service_mark();
        reset_peak();
        let all = stream(&work, slots, workers, 0.0, receive);
        let mut finish: Vec<f64> = all.iter().map(|p| p.finish).collect();
        finish.sort_by(f64::total_cmp);
        let rate = (slots - half) as f64 / (finish[slots - 1] - finish[half - 1]);
        let loaded = PartMs::mean(all.iter().map(|p| p.parts));
        let latency = all.iter().map(|p| p.finish - p.start).sum::<f64>() / slots as f64;
        println!(
            "throughput{}: {rate:.3} slots/s ({:.2} s a slot; {slots} slots in {:.1} s), a slot's latency under load {latency:.2} s ({}); {}; peak RSS {} MB; load {}",
            if receive { " proved and received" } else { " proved only" },
            1.0 / rate,
            finish[slots - 1],
            loaded.line(),
            service_since(&mark),
            peak_mb().map_or("-".into(), |m| m.to_string()),
            load()
        );
        (rate, latency)
    };
    let (rate, latency) = throughput(true);
    throughput(false);
    print_phases();

    for spacing in [1.25, 0.8] {
        let interval = spacing / rate;
        let lags: Vec<f64> = stream(&work, slots, workers, interval, true).iter().map(|p| p.finish - p.arrival).collect();
        let max = |xs: &[f64]| xs.iter().copied().fold(0.0f64, f64::max);
        println!(
            "interval {interval:.2} s ({spacing} / throughput): lag per slot {:?} s; max lag first half {:.1} s, second half {:.1} s",
            lags.iter().map(|l| (l * 10.0).round() / 10.0).collect::<Vec<_>>(),
            max(&lags[..half]),
            max(&lags[half..]),
        );
        if spacing > 1.0 {
            assert!(max(&lags[half..]) < 2.5 * latency.max(c), "with arrivals slower than the throughput the lag stays near one slot's latency");
        }
    }
    println!(
        "at 400 ms slots: {:.1} copies of this setup ({mode}, {workers} workers, {} prover threads) keep a finite lag of about {latency:.1} s \
         (one loaded slot's latency, plus the join tree)",
        0.4f64.recip() / rate,
        threads()
    );
}
