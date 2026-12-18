//! A queue of committed Keccak batch proofs ([`dsig_keccak_gkr::prove_committed`]) shared by
//! provers on the CPU alone and provers whose commitment, opening and grinds run on one
//! [`GpuService`] (one device, its jobs queued from every GPU prover). Every proof's bytes must
//! equal the first CPU proof's; the run stops otherwise.
//!
//! `cargo run -p dsig-vulkan --example keccak_batch_queue_bench -- [log2 instances] [proofs] [c:g,...]`
//! (default `16 8 1:0,2:0,0:1,0:2,1:1,2:1`). Prints proofs per second per mix of `c` CPU
//! provers and `g` service-backed provers, how many proofs each kind took, and the device's
//! host<->device traffic per GPU proof. All provers share the CPU worker pool (`DSIG_THREADS`).

use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{State, Variant, prove_committed};
use dsig_vulkan::service::{GpuService, with_service};

fn states(count: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let log: usize = args.first().and_then(|a| a.parse().ok()).unwrap_or(16);
    let total: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(8);
    let mixes = args.get(2).cloned().unwrap_or_else(|| "1:0,2:0,0:1,0:2,1:1,2:1".into());
    let target = BinTarget::Classical128;
    let inputs = states(1 << log, log as u64);
    let prove = || {
        let (_, proof) =
            prove_committed(Variant::Keccak24, &inputs, target, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"gkr-bench")).expect("prove");
        proof.to_bytes()
    };
    let reference = prove();
    let opened = Instant::now();
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let open_ms = opened.elapsed().as_secs_f64() * 1e3;
    let gpu = service.client();
    let before = gpu.transfer_stats();
    let (warm, _) = with_service(&gpu, prove).expect("a GPU scope");
    assert!(warm == reference, "GPU proof bytes differ from the CPU proof's");
    let moved = gpu.transfer_stats().since(&before);
    println!(
        "committed Keccak24 batch of 2^{log}, {target:?}, on {} ({}), device and pipelines opened in {open_ms:.0} ms, \
         CPU threads {}; one GPU proof moves {} jobs, {} uploads {} B, {} downloads {} B; proof {} B",
        gpu.info().name,
        gpu.info().device_type,
        dsig_field::par::threads(),
        moved.jobs,
        moved.uploads,
        moved.upload_bytes,
        moved.downloads,
        moved.download_bytes,
        reference.len(),
    );
    for mix in mixes.split(',') {
        let (c, g) = mix.split_once(':').map(|(c, g)| (c.parse::<usize>().unwrap(), g.parse::<usize>().unwrap())).unwrap();
        let next = AtomicUsize::new(0);
        let start = Barrier::new(c + g + 1);
        let (taken, secs) = std::thread::scope(|s| {
            let provers: Vec<_> = (0..c + g)
                .map(|i| {
                    let (next, start, prove, reference) = (&next, &start, &prove, &reference);
                    let gpu = (i >= c).then(|| service.client());
                    s.spawn(move || {
                        start.wait();
                        let mut n = 0;
                        while next.fetch_add(1, Ordering::Relaxed) < total {
                            let bytes = match &gpu {
                                Some(gpu) => with_service(gpu, prove).expect("a GPU scope").0,
                                None => prove(),
                            };
                            assert!(bytes == *reference, "a queued proof's bytes differ from the CPU proof's");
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
            "Keccak batch queue, {c} CPU + {g} GPU provers: {total} proofs in {secs:.2} s, {:.2} proofs/s, {:.0} ms each; \
             CPU provers took {}, GPU provers took {}, bytes identical",
            total as f64 / secs,
            secs * 1e3 / total as f64,
            taken[..c].iter().sum::<usize>(),
            taken[c..].iter().sum::<usize>(),
        );
    }
}
