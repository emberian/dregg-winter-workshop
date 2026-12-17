//! The general recursive cycle, end to end, on a Lean-emitted program.
//!
//! A leaf states the first state of the mixer relation and the cycle
//! continues it, one application per receipt, with the message word of
//! each step published and bound by the rolling digest.
//! `PanZk.Zkvm.TransitionExamples.mixer_iff` characterises the registered
//! rows. `mix` below is that characterisation evaluated natively.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p dsig-sheetpan --test cycle -- --nocapture
//! ```
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Accepted, Count, Cycle, Ports, Program, Size, Start};
use dsig_sheetpan::transition::State;
use dsig_slab::word_ops::WordCircuitBundle;
use std::time::Instant;

const MIX: &[u8] = include_bytes!("../descriptors/transition_mixer.wprg");
const STORE: &[u8] = include_bytes!("../descriptors/transition_store.wprg");
const INITIAL: State = [1, 17, 23, 41];

fn mix([a, b, c, d]: State, message: u64) -> State {
    [b, c, d, a ^ message ^ (b & c)]
}

// Witness words of the nine-word circuit: old state, new state, message.
fn trace(s: State, message: u64) -> Vec<u64> {
    let mut w = s.to_vec();
    w.extend(mix(s, message));
    w.push(message);
    w
}

// One message word per step is public. The four state words are ports.
fn program(bytes: &[u8]) -> Program {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(bytes).unwrap();
    let ports = Ports {
        state_in: (0..4).collect(),
        state_out: (4..8).collect(),
        public: vec![8],
        fixed: vec![],
    };
    Program::from_bundle(bundle, ports, &[]).unwrap()
}

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A 64-bit FNV-1a checksum of a receipt, printed so that a change to the prover that should
/// leave every proof byte in place can be compared before and after. Not pinned.
fn checksum(bytes: &[u8]) -> String {
    let sum = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    format!("{sum:016x}")
}

/// Registration alone, without proving. Prints the Base and Step key
/// digests of both table sizes, so a change to how the verifier's rows are
/// produced can be compared before and after in about a second. The
/// values are deliberately not pinned here.
#[test]
fn mixer_cycle_registration_digests() {
    for (name, size) in [("leaf", Size::Compact), ("wide leaf", Size::Wide)] {
        let leaf = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
        let again = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
        assert_eq!(leaf.key_digests(), again.key_digests());
        let [base, step] = leaf.key_digests();
        println!("{name} base {} step {}", hex(&base), hex(&step));
        println!(
            "{name} dimensions {:?}, links {:?}, free hash rows {}, free table bits {}",
            leaf.dimensions(),
            leaf.link_dimensions(),
            leaf.free_hash_instances(),
            leaf.free_table_bits()
        );
        println!(
            "{name} Keccak rows [all, paths, transcript, program]: leaf key {:?}, step key {:?}; segments {:?}",
            leaf.hash_rows(0).unwrap(),
            leaf.hash_rows(1).unwrap(),
            leaf.segments()
        );
    }
}

/// A leaf that verifies no child fixes the first state, and three steps
/// follow. A receiver registers from the descriptor bytes and the first
/// state alone.
#[test]
fn mixer_cycle_from_constant_leaf() {
    constant_leaf(Size::Compact, 300_000..340_000);
}

/// Leaves that state their start. A `Start::Stated` registration proves a
/// leaf at any first state under one Base key and binds the state through
/// the leaf digest, which a Step continues; a `Start::Checkpoint`
/// registration proves only leaves whose leaf digest is the checkpoint; a
/// constant registration only its constant.
#[test]
fn mixer_cycle_from_stated_leaves() {
    let other: State = [2, 17, 23, 41];
    let register = |start: Start| Cycle::register_sized(program(MIX), start, Size::Compact).unwrap();
    let stated = register(Start::Stated);
    let p = stated.program().clone();
    let leaves = [INITIAL, other].map(|s| stated.leaf_at(&s, [9; 32]).unwrap());
    let receiver = register(Start::Stated);
    assert_eq!(receiver.key_digests(), stated.key_digests());
    for (s, leaf) in [INITIAL, other].iter().zip(&leaves) {
        let accepted = receiver.verify(count(0), leaf).unwrap();
        assert_eq!((&accepted.state[..], accepted.digest), (&s[..], p.leaf_digest(s).unwrap()));
    }
    let m = 0xfeed;
    let step = stated.advance(count(0), &leaves[1], &trace(other, m), [10; 32]).unwrap();
    let next = mix(other, m);
    let accepted = receiver.verify(count(1), &step).unwrap();
    assert_eq!(accepted.state, next.to_vec());
    assert_eq!(accepted.digest, p.digest(p.leaf_digest(&other).unwrap(), &[m], &next).unwrap());
    // Word 6 is the first state word of the statement.
    let mut changed = leaves[0].clone();
    changed[8 * 6] ^= 1;
    assert!(receiver.verify(count(0), &changed).is_err());

    let checkpoint = p.leaf_digest(&INITIAL).unwrap();
    let at = register(Start::Checkpoint(checkpoint));
    assert_ne!(at.key_digests()[0], stated.key_digests()[0]);
    let leaf = at.leaf_at(&INITIAL, [11; 32]).unwrap();
    assert_eq!(at.verify(count(0), &leaf).unwrap().digest, checkpoint);
    assert!(at.leaf_at(&other, [12; 32]).is_err());
    assert!(at.verify(count(0), &leaves[1]).is_err());

    let constant = register(Start::Constant(INITIAL.to_vec()));
    assert!(constant.leaf_at(&other, [13; 32]).is_err());
    assert!(constant.verify(count(0), &leaves[1]).is_err());
}

/// The same history over the 28-variable table with 16,384 Keccak rows,
/// the table of a registration whose keys verify two children.
#[test]
fn mixer_cycle_from_constant_leaf_wide() {
    constant_leaf(Size::Wide, 300_000..420_000);
}

/// One Step of the compact cycle proved on the CPU and then inside a Vulkan scope
/// ([`dsig_slab::gpu`]), where the table's commitment, its opening and the dense sum-checks run on
/// the GPU: every byte of each GPU receipt is the CPU receipt's. Prints both times and what ran
/// on the device (`CYCLE_GPU_REPS` GPU steps, default 3; the first includes pipeline creation).
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs a Vulkan GPU"]
fn mixer_cycle_step_on_vulkan_has_the_cpu_receipt_bytes() {
    use dsig_slab::gpu::{GpuPolicy, GpuService, set_gpu_policy, try_with_gpu};
    set_gpu_policy(GpuPolicy::Off);
    let issuer = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), Size::Compact).unwrap();
    let leaf = issuer.leaf([7; 32]).unwrap();
    let step = || {
        let t = Instant::now();
        let receipt = issuer.advance(count(0), &leaf, &trace(INITIAL, 3), [8; 32]).unwrap();
        (receipt, t.elapsed().as_secs_f64() * 1e3)
    };
    let (cpu, cpu_ms) = step();
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let gpu = service.client();
    println!("cycle step on {} ({}): CPU {cpu_ms:.1} ms, receipt {} B {}", gpu.info().name, gpu.info().device_type, cpu.len(), checksum(&cpu));
    let reps: usize = std::env::var("CYCLE_GPU_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    for rep in 0..reps {
        let transfers = gpu.transfer_stats();
        let keccak = gpu.keccak_gkr_stats();
        let ((receipt, gpu_ms), stats) = try_with_gpu(&gpu, step).expect("a GPU scope");
        let moved = gpu.transfer_stats().since(&transfers);
        let keccak_now = gpu.keccak_gkr_stats();
        assert!(receipt == cpu, "GPU receipt bytes differ from the CPU receipt's");
        println!(
            "  GPU step {rep}: Keccak GKR traces {}, layers on the GPU {}",
            keccak_now.traces - keccak.traces,
            keccak_now.grid_calls - keccak.grid_calls
        );
        println!(
            "  GPU step {rep}: {gpu_ms:.1} ms, bytes identical; device: {} commits, {} opens, pcs kernels {:.1} ms, \
             {} dense sessions ({:.1} ms), {} pow grinds ({:.1} ms), {} CPU fallbacks; {} jobs, {} uploads {} B, {} downloads {} B",
            stats.binpcs_commits,
            stats.binpcs_opens,
            stats.binpcs_gpu_kernel_ms,
            stats.dense_sessions_started,
            stats.dense_gpu_kernel_ms,
            stats.pow_grinds,
            stats.pow_gpu_kernel_ms,
            stats.cpu_fallbacks,
            moved.jobs,
            moved.uploads,
            moved.upload_bytes,
            moved.downloads,
            moved.download_bytes,
        );
    }
    issuer.verify(count(1), &cpu).unwrap();
}

/// A queue of cycle Steps shared by CPU and GPU provers: `CYCLE_QUEUE_STEPS` Steps (default 8)
/// taken one at a time by `c` threads proving on the CPU alone and `g` threads that share one
/// GPU service ([`dsig_slab::gpu::GpuService`]: one device, its jobs queued from every GPU
/// prover), for every `c:g` in `CYCLE_QUEUE_MIX` (default `1:0,2:0,0:1,0:2,1:1,2:1`). All of them
/// share the CPU worker pool, and each registers its own issuer before the clock starts. Every receipt's bytes are the first CPU receipt's. Prints Steps
/// per second and how many Steps each kind of prover took.
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs a Vulkan GPU"]
fn mixer_cycle_step_queue_on_cpu_and_vulkan() {
    use dsig_slab::gpu::{GpuPolicy, GpuService, set_gpu_policy, try_with_gpu};
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicUsize, Ordering};
    set_gpu_policy(GpuPolicy::Off);
    let register = || Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), Size::Compact).unwrap();
    let issuer = register();
    let leaf = issuer.leaf([7; 32]).unwrap();
    let witness = trace(INITIAL, 3);
    let reference = issuer.advance(count(0), &leaf, &witness, [8; 32]).unwrap();
    drop(issuer);
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let total: usize = std::env::var("CYCLE_QUEUE_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(8);
    let mixes = std::env::var("CYCLE_QUEUE_MIX").unwrap_or_else(|_| "1:0,2:0,0:1,0:2,1:1,2:1".into());
    for mix in mixes.split(',') {
        let (c, g) = mix.split_once(':').map(|(c, g)| (c.parse::<usize>().unwrap(), g.parse::<usize>().unwrap())).unwrap();
        let next = AtomicUsize::new(0);
        let start = Barrier::new(c + g + 1);
        let (taken, secs) = std::thread::scope(|s| {
            let provers: Vec<_> = (0..c + g)
                .map(|i| {
                    let (next, start, leaf, witness, reference) = (&next, &start, &leaf, &witness, &reference);
                    let gpu = (i >= c).then(|| service.client());
                    s.spawn(move || {
                        let issuer = register();
                        let step = || issuer.advance(count(0), leaf, witness, [8; 32]).unwrap();
                        start.wait();
                        let mut n = 0;
                        while next.fetch_add(1, Ordering::Relaxed) < total {
                            let receipt = match &gpu {
                                Some(gpu) => try_with_gpu(gpu, step).expect("a GPU scope").0,
                                None => step(),
                            };
                            assert!(receipt == *reference, "a queued receipt's bytes differ from the CPU receipt's");
                            n += 1;
                        }
                        n
                    })
                })
                .collect();
            start.wait();
            let t = Instant::now();
            let taken: Vec<usize> = provers.into_iter().map(|h| h.join().unwrap()).collect();
            (taken, t.elapsed().as_secs_f64())
        });
        println!(
            "cycle step queue, {c} CPU + {g} GPU provers: {total} Steps in {secs:.2} s, {:.2} Steps/s, {:.0} ms each; \
             CPU provers took {}, GPU provers took {}, bytes identical (DSIG_THREADS {:?})",
            total as f64 / secs,
            secs * 1e3 / total as f64,
            taken[..c].iter().sum::<usize>(),
            taken[c..].iter().sum::<usize>(),
            std::env::var("DSIG_THREADS").ok(),
        );
    }
}

fn constant_leaf(size: Size, bytes: std::ops::Range<usize>) {
    let register = || Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
    let started = Instant::now();
    let issuer = register();
    let registered = started.elapsed();
    let messages = [3, 0xfeed, u64::MAX];
    let t = Instant::now();
    let mut receipts = vec![issuer.leaf([7; 32]).unwrap()];
    let leaf = t.elapsed();
    let mut expected = vec![(INITIAL, issuer.program().leaf_digest(&INITIAL).unwrap())];
    let mut steps = vec![];
    for (i, &m) in messages.iter().enumerate() {
        let (state, digest) = *expected.last().unwrap();
        let t = Instant::now();
        let receipt = issuer
            .advance(count(i as u64), receipts.last().unwrap(), &trace(state, m), [8 + i as u8; 32])
            .unwrap();
        steps.push(t.elapsed());
        let next = mix(state, m);
        expected.push((next, issuer.program().digest(digest, &[m], &next).unwrap()));
        receipts.push(receipt);
    }
    // The issuer does not spend a proof on an assignment outside the
    // relation, nor on one that does not start at the predecessor state.
    let (state, _) = expected[3];
    let mut outside = trace(state, 9);
    outside[7] ^= 1;
    assert!(matches!(
        issuer.advance(count(3), &receipts[3], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    assert!(matches!(
        issuer.advance(count(3), &receipts[3], &trace(INITIAL, 9), [0; 32]),
        Err(StepError::BadStatement("witness does not start at the old state"))
    ));
    // Candidates the receiver decides: the same two assignments proved
    // without the issuer's check, and a satisfying assignment with a zero
    // line quotient.
    let honest = |old: &_, fresh: &_, out: &mut _| issuer.quotient(old, fresh, out);
    let unsatisfied = issuer
        .advance_with_quotient(count(3), &receipts[3], &outside, [60; 32], honest)
        .unwrap();
    let detached = issuer
        .advance_with_quotient(count(3), &receipts[3], &trace(INITIAL, 9), [61; 32], honest)
        .unwrap();
    let no_quotient = issuer
        .advance_with_quotient(count(3), &receipts[3], &trace(state, 9), [62; 32], |_, _, _| Ok(()))
        .unwrap();
    let digests = issuer.key_digests();
    drop(issuer);

    let receiver = register();
    assert_eq!(receiver.key_digests(), digests);
    let t = Instant::now();
    for n in (0..receipts.len()).rev() {
        let (state, digest) = expected[n];
        assert_eq!(
            receiver.verify(count(n as u64), &receipts[n]).unwrap(),
            Accepted {
                state: state.to_vec(),
                public: vec![if n == 0 { 0 } else { messages[n - 1] }],
                digest,
            }
        );
    }
    let verified = t.elapsed() / receipts.len() as u32;
    let sizes: Vec<_> = receipts.iter().map(Vec::len).collect();
    assert!(sizes.iter().all(|n| bytes.contains(n)), "{sizes:?}");
    // Candidates outside the relation reach the proof and fail there.
    for (name, bytes) in [("unsatisfied", &unsatisfied), ("detached", &detached)] {
        assert!(matches!(receiver.verify(count(4), bytes), Err(StepError::Verifier(_))), "{name}");
    }
    assert!(matches!(
        receiver.verify(count(4), &no_quotient),
        Err(StepError::Verifier(e)) if e == "cycle terminal scalar"
    ));

    // The statement checks a receiver relies on. Word offsets: tag, five
    // count words, then state, public and digest.
    let last = &receipts[3];
    for wrong in [count(2), count(4), count(0)] {
        assert!(matches!(
            receiver.verify(wrong, last),
            Err(StepError::BadStatement("wrong cycle count"))
        ));
    }
    for word in [1, 6, 9, 10, 11, 14] {
        let mut changed = last.clone();
        changed[8 * word] ^= 1;
        assert!(receiver.verify(count(3), &changed).is_err(), "word {word}");
    }
    let mut changed = last.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(count(3), &changed).is_err());
    // The leaf receipt is not a Step receipt, and the reverse.
    let mut as_step = receipts[0].clone();
    as_step[8] = 1;
    assert!(receiver.verify(count(1), &as_step).is_err());
    let mut as_leaf = receipts[1].clone();
    as_leaf[8] = 0;
    assert!(receiver.verify(count(0), &as_leaf).is_err());
    // Another first state is another registration: its keys accept none
    // of these receipts.
    let other = Cycle::register_sized(program(MIX), Start::Constant(vec![2, 17, 23, 41]), size).unwrap();
    assert_ne!(other.key_digests()[0], digests[0]);
    assert!(other.verify(count(0), &receipts[0]).is_err());
    assert!(other.verify(count(3), last).is_err());
    // So is another program.
    let store = Cycle::register_sized(program(STORE), Start::Constant(INITIAL.to_vec()), size).unwrap();
    assert!(store.verify(count(0), &receipts[0]).is_err());
    assert!(store.verify(count(3), last).is_err());
    // So is the same program over the other table.
    let resized = match size {
        Size::Compact => Size::Wide,
        Size::Wide => Size::Compact,
    };
    let resized = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), resized).unwrap();
    assert_ne!(resized.key_digests(), digests);
    assert!(resized.verify(count(0), &receipts[0]).is_err());
    assert!(resized.verify(count(3), last).is_err());

    eprintln!(
        "{size:?}: registration {registered:?}, leaf {leaf:?}, steps {steps:?}, mean verification {verified:?}, receipts {sizes:?}, total {:?}",
        started.elapsed()
    );
    eprintln!("{size:?}: receipt checksums {:?}", receipts.iter().map(|r| checksum(r)).collect::<Vec<_>>());
}
