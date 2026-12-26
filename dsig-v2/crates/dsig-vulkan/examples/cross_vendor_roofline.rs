//! CPU and Vulkan proof-byte differential and BinPcs bandwidth calibration.
//!
//! Run with `--cpu-only` to produce the same digest lines without a Vulkan device.
//! `--bits 20,24,28` selects the BinPcs and Möbius sizes. `--only binpcs,keccak`
//! selects workloads. `--reps N` checks each repetition and reports minimum time.
//! The fixed coins below are public test fixtures. Never reuse them to hide private data.

use std::time::{Duration, Instant};

use dsig_binfield::pcs::prefix::{
    PrefixBinPcs, PrefixBinPcsProof, commit_prefix_hiding, open_prefix_hiding, verify_prefix,
};
use dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128;
use dsig_binfield::pcs::{self, BinPcsParams, BinTarget, TreeOpening};
use dsig_binfield::poly::{mle_eval_bits, mobius_gf64};
use dsig_binfield::wire::Writer;
use dsig_binfield::{BinExt, BinTranscript, Destination, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_slab::gpu::{GpuClient, GpuPolicy, GpuScopeStats, GpuService, set_gpu_policy, try_with_gpu};
use dsig_vulkan::{Device, DeviceInfo};
use sha2::{Digest, Sha256};

const CASES: [&str; 8] = ["binpcs", "prefix", "twist", "shout", "pointer_link", "skew_mosaic", "keccak", "mobius"];
const PREFIX_BITS: usize = 24;
const DATA_ROWS: usize = 20;
const KECCAK_STATES: usize = 1024;

fn point(rng: &mut SplitMix64, bits: usize) -> Vec<BinExt> {
    (0..bits).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect()
}

fn fixture(bits: usize) -> Vec<u64> {
    let mut rng = SplitMix64::new(0x5e17_0000 + bits as u64);
    (0..1usize << (bits - 6)).map(|_| rng.next_u64()).collect()
}

fn binpcs(bits: usize) -> (Duration, Vec<u8>) {
    let params = BinPcsParams::for_target(bits, BinTarget::Classical128).unwrap();
    let words = fixture(bits);
    let z = point(&mut SplitMix64::new(0xbee5), bits);
    let claims = [(z.clone(), mle_eval_bits(&words, &z))];
    let tx = || BinTranscript::new(b"cross-vendor/binpcs/v1");
    let start = Instant::now();
    let (root, state) = pcs::commit(&params, &words);
    let proof = pcs::open(&params, &state, &claims, &mut tx()).unwrap();
    let elapsed = start.elapsed();
    pcs::verify(&params, &root, &claims, &proof, &mut tx()).unwrap();
    (elapsed, proof.to_bytes())
}

// PrefixBinPcsProof exposes a byte count but no encoder. This benchmark format
// uses the crate's wire primitives, the same empty canopy count as BinPcs and
// the one-byte presence marker counted by PrefixBinPcsProof::byte_len.
fn prefix_bytes(proof: &PrefixBinPcsProof) -> Vec<u8> {
    fn tree(w: &mut Writer, op: &TreeOpening) {
        w.count(op.base_fibers.len());
        w.gf64s(&op.base_fibers);
        w.count(op.ext_fibers.len());
        w.exts(&op.ext_fibers);
        w.count(op.siblings.len());
        w.digests(&op.siblings);
    }
    let mut w = Writer::with_capacity(proof.byte_len());
    w.count(proof.lane_evals.len());
    for lane in &proof.lane_evals {
        w.exts(lane);
    }
    for rounds in [&proof.stage0_sumcheck, &proof.col_sumcheck, &proof.fold_terms] {
        w.count(rounds.len());
        for round in rounds {
            w.exts(round);
        }
    }
    w.count(proof.inner_roots.len());
    w.digests(&proof.inner_roots);
    w.count(proof.final_coeffs.len());
    w.exts(&proof.final_coeffs);
    w.count(proof.openings.len());
    for op in &proof.openings {
        tree(&mut w, op);
    }
    w.word(proof.pow_nonce);
    w.count(0);
    let blind = proof.zk_blind.as_ref().expect("PadCouplingZk witness");
    w.part(&[1]);
    w.digest(&blind.blind_root);
    w.count(blind.u_trace.len());
    w.gf64s(&blind.u_trace);
    w.ext(blind.a_trace);
    w.ext(blind.c_data_masked);
    w.ext(blind.sc_mask_sum);
    w.count(blind.unif_sumcheck.len());
    for round in &blind.unif_sumcheck {
        w.exts(round);
    }
    w.ext(blind.m_stage1_eval);
    tree(&mut w, &blind.blind_opening);
    assert_eq!(w.len(), proof.byte_len());
    w.finish()
}

fn prefix(plan: &PrefixBinPcs) -> (Duration, Vec<u8>) {
    let mut rng = SplitMix64::new(0x1100);
    let data: Vec<_> = (0..plan.live_data_words()).map(|_| rng.next_u64()).collect();
    let coins = || SplitMix64::new(0x22cc_3344);
    // Replay the same pad tape in honest table order outside the timer.
    let mut tape = coins();
    let mut full = vec![0; 1 << plan.params().word_vars];
    for (&row, src) in plan.data_rows().iter().zip(data.chunks_exact(plan.row_words())) {
        let offset = row * plan.row_words();
        full[offset..offset + src.len()].copy_from_slice(src);
    }
    for (i, word) in full.iter_mut().enumerate() {
        if plan.is_uniform_word(i) {
            *word = tape.next_u64();
        }
    }
    let z = point(&mut rng, PREFIX_BITS);
    let claims = [(z.clone(), mle_eval_bits(&full, &z))];
    let tx = || BinTranscript::new(b"cross-vendor/prefix/v1");
    let mut tape = coins();
    let start = Instant::now();
    let (root, state) = commit_prefix_hiding(plan, &data, || tape.next_u64()).unwrap();
    let (proof, _) = open_prefix_hiding(&state, &claims, None, &mut tx()).unwrap();
    let elapsed = start.elapsed();
    verify_prefix(plan, &root, &claims, &proof, &mut tx()).unwrap();
    (elapsed, prefix_bytes(&proof))
}

fn keccak() -> (Duration, Vec<u8>) {
    use dsig_keccak_gkr::{State, Variant, prove_committed, verify_committed_with_target};
    let mut rng = SplitMix64::new(0x1600_0024);
    let inputs: Vec<State> = (0..KECCAK_STATES).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
    let tx = || BinTranscript::new(b"cross-vendor/keccak/v1");
    let (v, target, dest) = (Variant::Keccak24, BinTarget::Classical128, Destination::Offchain);
    let start = Instant::now();
    let (outputs, proof) = prove_committed(v, &inputs, target, dest, &mut tx()).unwrap();
    let elapsed = start.elapsed();
    verify_committed_with_target(v, inputs.len(), target, dest, &proof.commitment, &proof, &mut tx()).unwrap();
    assert_eq!(inputs.len(), outputs.len());
    for (mut input, output) in inputs.into_iter().zip(outputs) {
        dsig_field::keccak::keccak_f(&mut input);
        assert_eq!(input, output);
    }
    (elapsed, proof.to_bytes())
}

// The byte denominator is the packed input table, including its high zero padding.
// The transparent Twist argument runs on the host; its PCS commit and opening use the active service.
fn twist() -> (std::time::Duration, Vec<u8>) {
    use dsig_binfield::{BinTarget, Destination};
    use dsig_field::rng::SplitMix64;
    use dsig_twist::{Cycle, Init, TwistParams, TwistWitness, layout};

    let params = TwistParams::new(10, 12, 2).unwrap();
    let mut rng = SplitMix64::new(0x7715_7715);
    let trace: Vec<_> = (0..4096).map(|_| Cycle {
        ra: (rng.next_u64() & 1023) as u32,
        wa: (rng.next_u64() & 1023) as u32,
        wv: rng.next_u64(),
    }).collect();
    let (witness, _) = TwistWitness::execute(&params, &Init::Zero, &trace).unwrap();
    assert_eq!(layout::Layout::new(&params).bit_vars, 21);
    let (target, dest) = (BinTarget::Classical128, Destination::Offchain);
    let start = std::time::Instant::now();
    let state = layout::commit(&params, &witness, target, dest).unwrap();
    let (proof, external) = layout::prove_committed(&params, &Init::Zero, &witness, &state).unwrap();
    let elapsed = start.elapsed();
    assert!(external.is_empty());
    assert!(layout::verify_committed(&params, &Init::Zero, state.commitment(), &proof, target, dest).unwrap().is_empty());
    // CommittedProof::size_bytes counts the two wire components in this order.
    let mut wire = proof.twist.to_bytes();
    wire.extend(proof.opening.to_bytes());
    (elapsed, wire)
}

// Indexed one-word lookups as in dsig-slab/tests/key_table_cost.rs. With K >= 2^16,
// even the folded index table reaches the 2^15 element GPU BatchProduct threshold.
fn indexed_reads(log_k: usize, log_n: usize) -> (dsig_slab::Layout, dsig_slab::PointerLinkCo, Vec<u64>) {
    use dsig_slab::{Layout, LinkHost, LinkPort, LinkTarget, PointerLinkCo};
    let layout = Layout::new(&[("arena", log_k + 6), ("host", log_n + 8), ("ptr", log_n + 6)]).unwrap();
    let id = |s: &str| layout.id(s).unwrap();
    let host = LinkHost {
        seg: id("host"), lane_vars: log_n, stride_vars: 8, ptr_seg: id("ptr"),
        ports: vec![LinkPort::indexed(0, 1, 2)],
    };
    let co = PointerLinkCo::new(&layout, LinkTarget::words(id("arena"), log_k), vec![host]).unwrap();
    let mut rng = dsig_field::rng::SplitMix64::new(0x5100_0017);
    let arena: Vec<_> = (0..1usize << log_k).map(|_| rng.next_u64()).collect();
    let mut words = vec![0u64; layout.words()];
    assert_eq!(words.len() * 8, 1 << 21);
    words[layout.word_range(id("arena"))].copy_from_slice(&arena);
    for row in words[layout.word_range(id("host"))].chunks_exact_mut(4) {
        let a = rng.next_u64() as usize & (arena.len() - 1);
        row[..3].copy_from_slice(&[1, a as u64, arena[a]]);
    }
    co.fill_pointers(&layout, &mut words);
    (layout, co, words)
}

fn shout() -> (std::time::Duration, Vec<u8>) {
    use dsig_binfield::{BinTarget, BinTranscript, Destination};
    use dsig_field::rng::XofRng;
    use dsig_slab::{SlabProver, SlabVerifier};
    let (layout, co, words) = indexed_reads(16, 14);
    let (target, dest) = (BinTarget::Classical128, Destination::Offchain);
    let tx = || BinTranscript::new(b"cross-vendor/shout/v1");
    let mut t = tx();
    let mut rng = XofRng::from_seed([0x51; 32]);
    let start = std::time::Instant::now();
    let mut p = SlabProver::commit(layout.clone(), words, target, dest, b"reads", &mut t).unwrap();
    let proof = p.run(&co, &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    let elapsed = start.elapsed();
    let mut t = tx();
    let mut v = SlabVerifier::new(layout, &opening.commitment, target, dest, b"reads", &mut t).unwrap();
    v.run(&co, &proof, &mut t).unwrap();
    v.finish(&opening, &mut t).unwrap();
    let mut wire = proof.to_bytes();
    wire.extend(opening.to_bytes());
    (elapsed, wire)
}

// Shared batch products and row reduction in isolation, without a PCS. Discharge the
// reduction's claims by evaluating the table independently after timing.
fn pointer_link() -> (std::time::Duration, Vec<u8>) {
    use dsig_binfield::{BinTranscript, poly::mle_eval_bits};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, CoProver, CoVerifier};
    let (layout, co, words) = indexed_reads(17, 12);
    let co = co.shared_batches();
    let table = Bits { layout: &layout, words: &words };
    let tx = || BinTranscript::new(b"cross-vendor/pointer-link/v1");
    let mut rng = XofRng::from_seed([0x52; 32]);
    let start = std::time::Instant::now();
    let (proof, claims) = co.prove(&table, &mut rng, &mut tx()).unwrap();
    let elapsed = start.elapsed();
    assert_eq!(co.verify(&layout, &proof, &mut tx()).unwrap(), claims);
    for (point, value) in claims {
        assert_eq!(mle_eval_bits(&words, &point), value);
    }
    (elapsed, proof.to_bytes())
}

// Prove the two regions and the continuation with the book's native wire format.
// SKWMOSW1 is a private witness and is never included in the measured proof.
fn skew_mosaic() -> (Duration, Vec<u8>) {
    use dsig_field::rng::XofRng;
    use dsig_slab::LoadedSlabCircuit;
    use dsig_slab::skew_mosaic::{
        Memory, Region, SkewMode, SkewMosaicBook, SkewShape, Statement, Step, Tier,
        prove_skew_mosaic_book, verify_skew_mosaic_book,
    };
    use dsig_slab::virtual_mosaic::{Owner, Segment};

    // Two registered AND rows per lane, one on entry and one on exit.
    let mut slbc = b"SLBC".to_vec();
    for n in [1u32, 8, 0, 2, 0, 0, 0] {
        slbc.extend(n.to_le_bytes());
    }
    for index in [2u32, 3, 6, 4, 5, 7] {
        slbc.extend(0u64.to_le_bytes());
        slbc.extend(1u32.to_le_bytes());
        slbc.extend(index.to_le_bytes());
        slbc.extend([0, 0]);
    }
    let region = |tier| Region {
        tier, circuit: LoadedSlabCircuit::from_slbc_bytes(&slbc).unwrap(),
        segments: vec![Segment { words: 4, owner: Owner::Direct }; 2],
        active: 0, continues: 1, entry: vec![2, 3], exit: vec![4, 5], ports: vec![],
    };
    let book = SkewMosaicBook {
        continuation_arity: 2, pc: 0, clock: 1, text: vec![], rodata: vec![],
        regions: vec![region(Tier::Fast), region(Tier::Fallback)],
    };
    let statement = Statement {
        entry: vec![17, 0], exit: vec![17 + 3072, 3072],
        initial: Memory::new(), final_memory: Memory::new(), tape: vec![],
    };
    let steps: Vec<_> = (0..3072u64).map(|i| Step {
        region: usize::from(i >= 2048),
        direct: vec![1, u64::from(i < 3071), 17 + i, i, 18 + i, i + 1, (17 + i) & i, (18 + i) & (i + 1)],
    }).collect();
    let witness = book.witness_bytes(&steps).unwrap();
    let shape = SkewShape { lanes: vec![2048, 1024] };
    // The input denominator is the packed region data, before proof bookkeeping.
    let packed = book.prepare(&statement, &witness).unwrap();
    assert_eq!(packed.active, shape.lanes);
    assert_eq!(packed.words.len() * 8, 1 << 18);
    drop(packed);
    let mode = SkewMode::Transparent(BinTarget::Classical128);
    let mut rng = XofRng::from_seed([0x53; 32]);
    let start = Instant::now();
    let proof = prove_skew_mosaic_book(&book, &statement, &witness, &shape, mode, &mut rng).unwrap();
    let elapsed = start.elapsed();
    verify_skew_mosaic_book(&book, &statement, &shape, mode, &proof).unwrap();
    (elapsed, proof)
}

fn check_backend(name: &str, stats: &GpuScopeStats, traces: usize) {
    assert_eq!((stats.cpu_fallbacks, stats.tables_too_long), (0, 0), "{name} {stats:?}");
    match name {
        "prefix" => assert!(stats.prefix_commits > 0 && stats.prefix_opens > 0, "{stats:?}"),
        "pointer_link" => {} // isolated reduction
        _ => assert!(stats.binpcs_commits > 0 && stats.binpcs_opens > 0, "{name} {stats:?}"),
    }
    if matches!(name, "shout" | "pointer_link") {
        assert!(stats.pointer_link_batch_sessions > 0 && stats.pointer_link_row_sessions > 0, "{name} {stats:?}");
    }
    if name == "keccak" {
        assert!(traces > 0, "missing GPU Keccak trace");
    }
}

fn run(name: &str, input_bytes: usize, reps: usize, gpu: Option<&GpuClient>, prove: impl Fn() -> (Duration, Vec<u8>)) {
    let mut reference = None;
    for backend in ["cpu", "gpu"] {
        let mut best = Duration::MAX;
        for _ in 0..reps {
            let (elapsed, proof) = if backend == "cpu" {
                prove()
            } else {
                let client = gpu.unwrap();
                let before = client.keccak_gkr_stats().traces;
                let (result, stats) = try_with_gpu(client, &prove).expect("GPU scope");
                check_backend(name, &stats, client.keccak_gkr_stats().traces - before);
                result
            };
            let expected: &Vec<u8> = reference.get_or_insert_with(|| proof.clone());
            if proof != *expected {
                let at = expected.iter().zip(&proof).position(|(a, b)| a != b).unwrap_or(expected.len().min(proof.len()));
                panic!("{name} {backend} proof differs at byte {at}, expected {} bytes, got {}", expected.len(), proof.len());
            }
            best = best.min(elapsed);
        }
        let proof = reference.as_ref().unwrap();
        let ms = best.as_secs_f64() * 1e3;
        let rate = input_bytes as f64 / ms / 1e6;
        println!("proof {name} input_B={input_bytes} backend={backend} wall_ms={ms:.4} effective_GB_s={rate:.6} proof_B={} sha256={:x}",
            proof.len(), Sha256::digest(proof));
        if gpu.is_none() {
            break;
        }
    }
    let proof = reference.unwrap();
    println!("digest {name} input_B={input_bytes} proof_B={} sha256={:x}", proof.len(), Sha256::digest(&proof));
}

fn peak(info: &DeviceInfo, requested: Option<f64>) -> Option<f64> {
    requested.or_else(|| {
        if info.name.contains("RTX 3080") && !info.name.contains("Ti") && info.device_local_bytes < 11 << 30 {
            Some(760.0)
        } else if info.name.contains("6750 XT") {
            Some(432.0)
        } else {
            None
        }
    })
}

fn describe(d: &DeviceInfo, target: Option<f64>) {
    println!("device name={:?} driver={:#010x} vendor={:#06x} device={:#06x} api={:?} subgroup={} min={} max={} full32={} grid=({},{},{}) binding_limit_B={} vram_B={} nominal_GB_s={}",
        d.name, d.driver_version, d.vendor_id, d.device_id, d.api_version, d.subgroup_size, d.min_subgroup_size,
        d.max_subgroup_size, d.has_subgroup_size_control_32, d.max_work_group_count_x, d.max_work_group_count_y,
        d.max_work_group_count_z, d.max_storage_buffer_range, d.device_local_bytes,
        peak(d, target).map_or_else(|| "unknown".into(), |n| n.to_string()));
}

// One read and one write per word for the shared-memory pass and each group
// of up to four subsequent layers. This counts logical storage traffic.
// Timestamps exclude the upload and readback. Caches can exceed nominal DRAM GB/s.
fn roofline(dev: &Device, bits: usize, reps: usize, target: Option<f64>) {
    let input = fixture(bits);
    let mut expected: Vec<_> = input.iter().copied().map(GF2_64).collect();
    mobius_gf64(&mut expected);
    let passes = 1 + (bits - 6).saturating_sub(11).div_ceil(4);
    let traffic = 16 * input.len() * passes;
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let actual = dev.binpcs_mobius_gf64(&input).unwrap();
        assert!(actual == expected, "GPU Möbius mismatch at 2^{bits} bits");
        if let Some(ms) = dev.last_kernel_ms().filter(|&ms| ms > 0.0) {
            best = best.min(ms);
        }
    }
    if best.is_finite() {
        let rate = traffic as f64 / best / 1e6;
        let frac = peak(dev.info(), target).map_or_else(|| "unknown".into(), |p| format!("{:.2}", 100.0 * rate / p));
        println!("kernel mobius bits_log2={bits} traffic_B={traffic} gpu_ms={best:.5} effective_GB_s={rate:.3} nominal_pct={frac}");
    } else {
        println!("kernel mobius bits_log2={bits} traffic_B={traffic} gpu_ms=unavailable");
    }
}

fn main() {
    let mut bits: Vec<usize> = (20..=28).collect();
    let mut cases = CASES.join(",");
    let mut reps = 1usize;
    let mut cpu_only = false;
    let mut target = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--cpu-only" => cpu_only = true,
            "--bits" => bits = args.next().expect("bit exponents").split(',').map(|b| b.parse().unwrap()).collect(),
            "--only" => cases = args.next().expect("case names"),
            "--reps" => reps = args.next().expect("repetitions").parse().unwrap(),
            "--peak" => target = Some(args.next().expect("GB/s").parse::<f64>().unwrap()),
            "--help" | "-h" => {
                println!("cross_vendor_roofline [--cpu-only] [--bits 20,24,28] [--reps N] [--peak GB/s] [--only {}]", CASES.join(","));
                return;
            }
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    assert!(reps > 0 && target.is_none_or(|p| p.is_finite() && p > 0.0));
    assert!(bits.iter().all(|b| (20..=28).contains(b)), "expected exponents 20 through 28");
    assert!(cases.split(',').all(|c| CASES.contains(&c)), "available cases {CASES:?}");
    let selected = |name| cases.split(',').any(|c| c == name);
    assert!(!cpu_only || CASES[..7].iter().any(|&c| selected(c)), "mobius measures GPU timestamps");
    set_gpu_policy(GpuPolicy::Off);
    let cpu = std::env::var("PROCESSOR_IDENTIFIER").ok().or_else(|| {
        let info = std::fs::read_to_string("/proc/cpuinfo").ok()?;
        Some(info.lines().find(|l| l.starts_with("model name"))?.split_once(':')?.1.trim().to_owned())
    });
    println!("suite cross_vendor_v1 cpu={:?} threads={} reps={reps} statistic=min", cpu.as_deref().unwrap_or(std::env::consts::ARCH), dsig_field::par::threads());
    if selected("mobius") && !cpu_only {
        let dev = Device::open().expect("Vulkan device for bandwidth calibration");
        describe(dev.info(), target);
        for &b in &bits {
            roofline(&dev, b, reps, target);
        }
        if !CASES[..7].iter().any(|&c| selected(c)) {
            return;
        }
    }
    let service = (!cpu_only).then(|| GpuService::start().expect("Vulkan prover with full 32-lane subgroups"));
    let client = service.as_ref().map(GpuService::client);
    if let Some(s) = &service {
        describe(s.info(), target);
    }
    let gpu = client.as_ref();
    if selected("binpcs") {
        for &b in &bits {
            run("binpcs", 1 << (b - 3), reps, gpu, || binpcs(b));
        }
    }
    if selected("prefix") {
        let params = BinPcsParams::for_target(PREFIX_BITS, BinTarget::Classical128).unwrap();
        let plan = PrefixBinPcs::new_hiding(params, DATA_ROWS, MIN_UNIFORM_ROWS_128).unwrap();
        run("prefix", plan.live_data_words() * 8, reps, gpu, || prefix(&plan));
    }
    type Case = (&'static str, usize, fn() -> (Duration, Vec<u8>));
    let other: [Case; 5] = [
        ("twist", 1 << 18, twist),
        ("shout", 1 << 21, shout),
        ("pointer_link", 1 << 21, pointer_link),
        ("skew_mosaic", 1 << 18, skew_mosaic),
        ("keccak", KECCAK_STATES * 200, keccak),
    ];
    for (name, bytes, case) in other {
        if selected(name) {
            run(name, bytes, reps, gpu, case);
        }
    }
}
