//! One Solana slot, every proof it needs, in one table: what keeping up with Solana costs.
//!
//! The slot is mainnet 482,658,308 (epoch 1117), one of the 200 consecutive captured blocks
//! 482,658,242 to 482,658,441 (`consensus/solcap`), chosen because a later block's footer (block
//! 482,658,310, `consensus/helius/mainnet/block-482658310.footer.json`) carries its fast
//! finalization certificate and its BlockId opening is captured
//! (`consensus/solcap/mainnet/block-482658308.opening.json`). The statement the parts add up to is
//! `SolanaLift.Consensus.Finality.finalized_roots_are_execution`: a receipt over BLAKE3 root records
//! (what the bank step with tree openings proves, `Solana.OpenStep.stepCircuit_step`) from a
//! checkpoint, ending at a bank hash that evidence finalizes (`Solana.AlpenglowBlock.run_finalizes`
//! for a certificate the receiver checks), states exactly the account images Svm's execution of
//! the blocks changed.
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
//! The slot's counts (signatures, compressions, instructions) are [`CENSUS`]; where the slot's
//! own artifacts are present in `$SOLANA_BLOCK_DIR` (`:`-separated directories) a stand-in row
//! becomes a proved one:
//!
//! * `solana_bank_step.{slcl,vec}` and `solana_bank_hash.vec`, written by
//!   `solana-consensus-emit DIR replay block-482658308.sbnk` (solana-lift/lean) from `svm-test
//!   bankchange`'s export of Svm's replay: the bank step of the slot's whole change table and its
//!   bank hash;
//! * `ed25519_482658308.wit`: the Ed25519 sidecar's witnesses of every signature of the slot.
//!
//! Stand-ins read `$SOLANA_STEP_DIR` (the bank step of the captured private Agave bank `fill.json`,
//! `solana_lattice_term.rs`) and `dsig-sidecar/circuits/ed25519_vectors.wit`.
//!
//! Core-seconds are each part's prove wall time times the process's prover threads
//! (`DSIG_THREADS`; exact at one thread), times the part's share of a slot (the epoch's key table
//! is proved once per 432,000 slots). Blocks prove independently, so a stream of 400 ms slots
//! keeps a finite lag exactly when the cores given to it are at least core-seconds per slot over
//! 0.4 s; the lag is then one slot's latency (its largest part, parts running side by side) plus
//! the join tree above it.
//!
//! ```sh
//! DSIG_THREADS=1 SOLANA_STEP_DIR=... cargo test --locked -p panzk-zkvm --test solana_block \
//!     -- --ignored --exact one_slot_every_part --nocapture
//! ```
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::alpenglow::{FastCertificate, rank_map, solcap_rows};
use dsig_sidecar::bls12381::{BlsCertificate, BlsCertificatePublic, BlsEpoch, G2Coords, g2_from_uncompressed, parse_witnesses};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use panzk_zkvm::simd_jit::CompiledWordWitness;
use std::time::Instant;

mod solana_vector;
use solana_vector::placed;

const SLOT: u64 = 482_658_308;
/// The block whose footer carries the slot's finalization certificate.
const CARRIER: u64 = 482_658_310;
const SLOT_SECONDS: f64 = 0.4;
const EPOCH_SLOTS: f64 = 432_000.0;
const CONTEXT: &[u8] = b"panzk-zkvm/tests/solana_block";
const DST_POP: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

/// A slot's counts, the sizes its parts are proved or estimated at.
struct Census {
    slot: u64,
    transactions: usize,
    signatures: usize,
    instructions: usize,
    /// BLAKE3 compressions of the lattice terms with only the changed chunks opened, and with
    /// every image hashed whole.
    blake3_opened: usize,
    blake3_whole: usize,
    source: &'static str,
}

/// The counts of mainnet slot 482,658,242, counted from its capture by `svmexec`. Slot
/// 482,658,308's own counts replace them when its capture is counted.
const CENSUS: Census = Census {
    slot: 482_658_242,
    transactions: 533,
    signatures: 554,
    instructions: 7_650_624,
    blake3_opened: 165_000,
    blake3_whole: 404_790,
    source: "docs/notes/solana-keep-up.md, slot 482,658,242 (the 200 captured slots average 1.3x its transactions)",
};

#[derive(Clone, Copy, PartialEq)]
enum Status {
    Proved,
    StandIn,
    NotProved,
}

impl Status {
    fn label(self) -> &'static str {
        match self {
            Status::Proved => "PROVED",
            Status::StandIn => "STAND-IN",
            Status::NotProved => "NOT PROVED YET",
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

fn repo(path: &str) -> Vec<u8> {
    let p = format!("{}/../../../{path}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&p).unwrap_or_else(|e| panic!("{p}: {e}"))
}

fn sidecar_circuit(name: &str) -> Vec<u8> {
    std::fs::read(format!("{}/../../../dsig-v2/crates/dsig-sidecar/circuits/{name}", env!("CARGO_MANIFEST_DIR")))
        .unwrap_or_else(|_| panic!("dsig-sidecar/circuits/{name}: run scripts/emit-all panzk/alpenglow-cert"))
}

/// The file `name` from the first directory of the `:`-separated variable `var` that holds it.
fn from_dirs(var: &str, name: &str) -> Option<Vec<u8>> {
    let dirs = std::env::var(var).ok()?;
    dirs.split(':').map(|d| std::path::Path::new(d).join(name)).find(|p| p.is_file()).map(|p| std::fs::read(p).unwrap())
}

/// The receiver's own `H = hash_to_curve(m, DST_POP)`.
fn hash_to_g2(msg: &[u8]) -> G2Coords {
    let mut p = blst::blst_p2::default();
    let mut a = blst::blst_p2_affine::default();
    let mut ser = [0u8; 192];
    unsafe {
        blst::blst_hash_to_g2(&mut p, msg.as_ptr(), msg.len(), DST_POP.as_ptr(), DST_POP.len(), core::ptr::null(), 0);
        blst::blst_p2_to_affine(&mut a, &p);
        blst::blst_p2_affine_serialize(ser.as_mut_ptr(), &a);
    }
    g2_from_uncompressed(&ser).unwrap()
}

/// The epoch's key table and the slot's fast certificate: the epoch proved once on the 644 key
/// copies of the rank map, the certificate on that proof's committed table; a fresh receiver
/// takes the keys from the epoch's stakes in the carrier's `SOLCAP01` sidecar, the bits, signature
/// and payload from the carrier's footer, and hashes `H` itself.
fn finality(rows: &mut Vec<Row>) {
    let (carrier, stakes) = solcap_rows(&repo(&format!("consensus/helius/mainnet/block-{CARRIER}.footer.solcap"))).unwrap();
    assert_eq!(carrier, CARRIER);
    let table = rank_map(&stakes);
    let n = table.len();
    let footer = String::from_utf8(repo(&format!("consensus/helius/mainnet/block-{CARRIER}.footer.json"))).unwrap();
    let cert = FastCertificate::from_footer(&footer, n).unwrap();
    assert_eq!(cert.slot, SLOT, "the carrier's footer certifies the slot");
    assert!(cert.reaches_fast_threshold(&table));
    let signers = cert.bits.iter().filter(|&&b| b).count();

    let profile = CircleP256Profile::Everyday80;
    let mut rng = XofRng::from_seed([0x5b; 32]);
    let epoch = BlsEpoch::new::<FpBls381>(n, profile).unwrap();
    let key_copies = parse_witnesses(&sidecar_circuit("alpenglow_keys_1117.wit"), epoch.keys.circuit.in_size).unwrap();
    reset_peak();
    let t = Instant::now();
    let (_, eproof, tstate) = epoch.prove::<FpBls381>(&key_copies, &mut rng).unwrap();
    let (ep_ms, ep_mb) = (t.elapsed().as_secs_f64() * 1e3, peak_mb());

    let prover = BlsCertificate::new::<FpBls381>(n, profile).unwrap();
    let cert_copies =
        parse_witnesses(&sidecar_circuit(&format!("alpenglow_cert_{SLOT}_notarize.wit")), prover.cert.circuit.in_size).unwrap();
    let pairing_copy =
        parse_witnesses(&sidecar_circuit(&format!("alpenglow_pairing_{SLOT}_notarize.wit")), prover.pairing.circuit.in_size)
            .unwrap()
            .remove(0);
    reset_peak();
    let t = Instant::now();
    let (_, cproof) = prover.prove::<FpBls381>(&tstate, &cert_copies, &pairing_copy, &mut rng).unwrap();
    let (cp_ms, cp_mb) = (t.elapsed().as_secs_f64() * 1e3, peak_mb());

    // The receiver.
    let keys: Vec<[u8; 48]> = table.iter().map(|r| r.0).collect();
    let r_epoch = BlsEpoch::new::<FpBls381>(n, profile).unwrap();
    let t = Instant::now();
    let tc = r_epoch.verify(&keys, &eproof).unwrap();
    let ev_ms = t.elapsed().as_secs_f64() * 1e3;
    let r_cert = BlsCertificate::new::<FpBls381>(n, profile).unwrap();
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
        status: Status::Proved,
        prove_ms: Some(cp_ms),
        verify_ms: Some(cv_ms),
        bytes: Some(cproof.byte_len(&r_cert)),
        peak_mb: cp_mb,
        core_s: cp_ms / 1e3 * th,
        note: format!("certificate of slot {SLOT} in block {CARRIER}'s footer, {}", profile.name()),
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
        note: "epoch 1117's rank map from the carrier's epoch stakes; shared by every certificate of the epoch".into(),
    });
}

/// The slot's Ed25519 signatures as one batch of the sidecar's circuit
/// (`Dsig.Sidecar.Ed25519.ed25519Sidecar_batch_sound`); standalone mode, so the receiver supplies
/// each `k = SHA-512(R || A || M) mod L` from the messages.
fn signatures(rows: &mut Vec<Row>) {
    let own = from_dirs("SOLANA_BLOCK_DIR", &format!("ed25519_{SLOT}.wit"));
    let (status, copies, what) = match &own {
        Some(w) => (Status::Proved, ed25519::parse_witnesses(w).unwrap(), format!("the {} signatures of slot {SLOT}", CENSUS.signatures)),
        None => {
            let real = ed25519::parse_witnesses(&sidecar_circuit("ed25519_vectors.wit")).unwrap();
            let copies: Vec<Vec<Fp25519>> = (0..CENSUS.signatures).map(|i| real[i % real.len()].clone()).collect();
            (Status::StandIn, copies, "copies of ed25519_vectors.wit (RFC 8032 and one mainnet signature); the slot's own witnesses are not emitted yet".into())
        }
    };
    let n = copies.len();
    let profile = CircleP256Profile::Everyday80;
    let sc = ed25519::batch::<Fp25519>(n, profile).unwrap();
    let mut rng = XofRng::from_seed([0x25; 32]);
    reset_peak();
    let t = Instant::now();
    let (pubs, proof) = sc.prove::<Fp25519>(&copies, &mut rng).unwrap();
    let (p_ms, mb) = (t.elapsed().as_secs_f64() * 1e3, peak_mb());
    let receiver = ed25519::batch::<Fp25519>(n, profile).unwrap();
    let t = Instant::now();
    receiver.verify(&pubs, &proof).unwrap();
    let v_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = pubs.clone();
    other[ed25519::PUBLIC_BITS + 3] ^= true;
    assert!(receiver.verify(&other, &proof).is_err());
    rows.push(Row {
        part: "signatures: Ed25519 verify_strict",
        statement: "Dsig.Sidecar.Ed25519.ed25519Sidecar_batch_sound; Dsig.Sidecar.Link.public_verifyStrict",
        instances: format!("{n} signatures, one batch"),
        status,
        prove_ms: Some(p_ms),
        verify_ms: Some(v_ms),
        bytes: Some(proof.byte_len(&receiver)),
        peak_mb: mb,
        core_s: p_ms / 1e3 * threads() as f64,
        note: format!("{what}; {}", profile.name()),
    });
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

/// Solve, prove and receive one bank-step circuit; its output must be the bank hash the vector's
/// trailer records. Returns prove ms, verify ms, bytes, peak MB and the BLAKE3 and SHA-256
/// compression counts.
fn bank_proof(slcl: &[u8], vec: &[u8]) -> (f64, f64, usize, Option<u64>, usize, usize) {
    let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).unwrap();
    let (index, values, frozen) = placed(vec);
    let witness = solve(&circuit, &index, &values);
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
    assert_eq!(digest, frozen, "the circuit's output is the recorded bank hash");
    circuit.check_witness(&io, &witness).unwrap();
    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([0xB5; 32]);
    reset_peak();
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, &mut rng).unwrap().to_bytes();
    let (p_ms, mb) = (t.elapsed().as_secs_f64() * 1e3, peak_mb());
    // The receiver: the circuit loaded afresh, the proof from its bytes, the public words.
    let receiver = LoadedSlabCircuit::from_slcl_bytes(slcl).unwrap();
    let decoded = SlabCircuitProof::from_bytes(&proof).unwrap();
    let t = Instant::now();
    verify_slab_circuit(&receiver, &io, CONTEXT, profile, &decoded).unwrap();
    let v_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = io.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(verify_slab_circuit(&receiver, &other, CONTEXT, profile, &decoded).is_err());
    let c = circuit.arx_instances();
    let blake3 = c.first().copied().unwrap_or(0);
    let sha = c.iter().skip(1).sum();
    (p_ms, v_ms, proof.len(), mb, blake3, sha)
}

/// The accounts lattice hash and the bank hash: the slot's own bank step when it is emitted,
/// otherwise the bank step with tree openings of the captured private bank, scaled to the slot's
/// compressions by its price per compression.
fn bank(rows: &mut Vec<Row>) {
    let th = threads() as f64;
    if let (Some(slcl), Some(vec)) = (from_dirs("SOLANA_BLOCK_DIR", "solana_bank_step.slcl"), from_dirs("SOLANA_BLOCK_DIR", "solana_bank_step.vec")) {
        let (p, v, b, mb, blake3, sha) = bank_proof(&slcl, &vec);
        rows.push(Row {
            part: "bank: lattice hash and bank hash",
            statement: "Solana.Step.stepCircuit_step; Solana.BankComplete.bank_iff_key",
            instances: format!("{blake3} BLAKE3, {sha} SHA-256 compressions"),
            status: Status::Proved,
            prove_ms: Some(p),
            verify_ms: Some(v),
            bytes: Some(b),
            peak_mb: mb,
            core_s: p / 1e3 * th,
            note: format!("slot {SLOT}'s whole change table from Svm's replay, Everyday80"),
        });
        return;
    }
    let (Some(slcl), Some(vec)) = (from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.slcl"), from_dirs("SOLANA_STEP_DIR", "solana_bank_step_open.vec")) else {
        rows.push(Row::estimate(
            "bank: lattice hash and bank hash",
            "Solana.OpenStep.stepCircuit_step",
            format!("{} BLAKE3 compressions (changed chunks opened)", CENSUS.blake3_opened),
            CENSUS.blake3_opened as f64 * 183e-6,
            "no bank step in SOLANA_STEP_DIR; 183 us per compression (bank step, 1.10 s for 6,041)".into(),
        ));
        return;
    };
    let (p, v, b, mb, blake3, sha) = bank_proof(&slcl, &vec);
    let per = p / 1e3 * th / (blake3 + sha) as f64;
    rows.push(Row {
        part: "bank: lattice hash and bank hash",
        statement: "Solana.OpenStep.stepCircuit_step",
        instances: format!("{} BLAKE3 compressions (changed chunks opened)", CENSUS.blake3_opened),
        status: Status::StandIn,
        prove_ms: Some(p),
        verify_ms: Some(v),
        bytes: Some(b),
        peak_mb: mb,
        core_s: per * CENSUS.blake3_opened as f64,
        note: format!(
            "measured on the private Agave bank fill.json ({blake3} BLAKE3 + {sha} SHA-256: {:.0} us a compression), scaled to the slot; \
             whole images would be {} compressions, {:.0} core-s; the slot's change table is not emitted yet",
            per * 1e6,
            CENSUS.blake3_whole,
            per * CENSUS.blake3_whole as f64,
        ),
    });
}

/// The parts no prover runs on a real slot yet, with their estimates and sources.
fn estimates(rows: &mut Vec<Row>) {
    let note = "docs/notes/solana-keep-up.md";
    rows.push(Row::estimate(
        "execution: every transaction",
        "SolanaLift.Checked.checkedLane_run (TransferChecked only)",
        format!("{} transactions, {} sBPF instructions", CENSUS.transactions, CENSUS.instructions),
        CENSUS.instructions as f64 * 1.03e-6,
        format!("no transaction of a real slot is proved; 1.03 us an instruction, function-path templates (0.67 whole-run, 2.3 segments), {note}"),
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
        format!("about {} SHA-512 compressions", 11 * CENSUS.signatures),
        4.9,
        format!("the receiver computes k from the messages; in a proof about 0.8 ms a compression ({note})"),
    ));
    rows.push(Row::estimate(
        "signatures: link to the binary side",
        "Dsig.Sidecar.ParityLink",
        format!("{} signatures", CENSUS.signatures),
        0.0,
        format!("not measured for Ed25519; secp256k1's link is 34.0 s against 13.5 s standalone at 320 copies ({note})"),
    ));
    rows.push(Row::estimate(
        "PoH entries and signature Merkle roots",
        "PanZk.Solana.PohSlab.segCircuit; PanZk.Solana.MerkleSlab",
        "about 2,300 SHA-256 compressions".into(),
        0.8,
        format!("circuit in Lean, not emitted for a slot; about 0.36 ms a compression ({note})"),
    ));
    rows.push(Row::estimate(
        "finality: BlockId opening to the bank hash",
        "Solana.AlpenglowBlock.opens",
        "five data shreds and their FEC-set paths".into(),
        0.0,
        "the receiver opens it natively (alpenglow-cert-emit runs Votor.receive (runChecks w)); not in a proof".into(),
    ));
    rows.push(Row::estimate(
        "chain receipt: the slot as a join leaf, joins",
        "-",
        "1/3 of a four-child join per slot".into(),
        7.2,
        format!("a slot's proofs as one leaf of the join tree is not built; a four-child join is 5.4 s on 4 threads, 1.8 to 7.2 core-s a slot ({note})"),
    ));
}

fn print_table(rows: &[Row]) {
    let th = threads();
    println!(
        "\nslot {SLOT}: every proof it needs (counts of slot {}: {}; prover threads {th}, load {})",
        CENSUS.slot,
        CENSUS.source,
        load()
    );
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
    let unpriced: Vec<&str> = rows.iter().filter(|r| r.status == Status::NotProved && r.core_s == 0.0).map(|r| r.part).collect();
    let total = proved + stand + est;
    let bytes: usize = rows.iter().filter_map(|r| r.bytes).sum();
    let verify: f64 = rows.iter().filter(|r| r.part != "finality: epoch key table").filter_map(|r| r.verify_ms).sum();
    let latency = rows.iter().filter(|r| r.part != "finality: epoch key table").filter_map(|r| r.prove_ms).fold(0.0f64, f64::max) / 1e3;
    println!(
        "core-seconds per slot: {total:.1} = proved {proved:.1} + stand-in {stand:.1} + estimated {est:.1}; unpriced: {unpriced:?}"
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
    let mut rows = Vec::new();
    finality(&mut rows);
    signatures(&mut rows);
    bank(&mut rows);
    estimates(&mut rows);
    print_table(&rows);
}
