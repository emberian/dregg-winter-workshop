//! What a verification costs, coprocessor by coprocessor: the multiplier (`IntMulCo`) at both
//! challenge fields, the arx programs (`ArxCo`), and whole transparent and hiding circuit proofs
//! that run them. Each line is the median wall time of a verification, the fastest one, and the
//! heap allocations and bytes one verification makes; for deterministic counts run one case under
//! `perf stat -e instructions:u,cycles:u` at two run counts and take the difference.
//!
//! `verify_rates <case> <n> [runs]`, the cases:
//! * `mul320`, `mul192`: `2^n` listed `64 x 64 -> 128` rows in consecutive words;
//! * `mulmix320`, `mulmix192`: the same with the rows' words permuted;
//! * `blake3`, `sha256`, `sha512`: `2^n` instances of the compression;
//! * `circuit`, `circuit-hiding`: the one-block SHA-256 circuit's proof (`n` ignored).

use std::alloc::{GlobalAlloc, Layout as MemLayout, System};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinExt, BinExt192, BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::arx::{ArxCo, ArxProgram};
use dsig_slab::intmul::{IntMulCo, MulField, MulShape};
use dsig_slab::layout::Layout;
use dsig_slab::slab::{Bits, CoProver, CoVerifier};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, prove_slab_circuit, prove_slab_circuit_transparent, verify_slab_circuit, verify_slab_circuit_transparent,
};

struct Counting;
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

// SAFETY: every call is `System`'s; the counters are the only addition.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: MemLayout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(l.size() as u64, Relaxed);
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: MemLayout) {
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static HEAP: Counting = Counting;

fn report(case: &str, runs: usize, mut verify: impl FnMut()) {
    // The first verification builds the process's tables.
    verify();
    let (a0, b0) = (ALLOCS.load(Relaxed), BYTES.load(Relaxed));
    verify();
    let (allocs, bytes) = (ALLOCS.load(Relaxed) - a0, BYTES.load(Relaxed) - b0);
    let mut us: Vec<f64> = (0..runs)
        .map(|_| {
            let t0 = Instant::now();
            verify();
            t0.elapsed().as_secs_f64() * 1e6
        })
        .collect();
    us.sort_by(f64::total_cmp);
    println!(
        "{case}: threads {} runs {runs} verify_us median {:.1} min {:.1} allocs {allocs} alloc_bytes {bytes}",
        dsig_field::par::threads(),
        us[us.len() / 2],
        us[0]
    );
}

fn multiplier<E: MulField>(case: &str, n: usize, runs: usize, mixed: bool) {
    let shape = MulShape::WORD;
    let rows = 1usize << n;
    let layout = Layout::new(&[("w", 8 + n), ("mask", shape.mask_segment_vars_in::<E>())]).unwrap();
    // An odd multiplier permutes the words of the segment.
    let at = |k: usize| if mixed { k.wrapping_mul(0x9e37_79b1) & (4 * rows - 1) } else { k };
    let co = IntMulCo::<E>::new(&layout, "w", "mask", shape, (0..4 * rows).map(|k| at(k) as u32).collect()).unwrap();
    let mut rng = XofRng::from_seed([0x5e; 32]);
    let mut words = vec![0u64; layout.words()];
    let base = layout.word_range(co.seg).start;
    for x in 0..rows {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let c = u128::from(a) * u128::from(b);
        for (k, v) in [a, b, c as u64, (c >> 64) as u64].into_iter().enumerate() {
            words[base + at(4 * x + k)] = v;
        }
    }
    co.fill_mask(&layout, &mut words, &mut rng);
    let mut t = BinTranscript::new(b"verify-rates");
    let bits = Bits { layout: &layout, words: &words };
    let (proof, claims) = CoProver::<E>::prove(&co, &bits, &mut rng, &mut t).unwrap();
    report(&format!("{case} 2^{n}"), runs, || {
        let mut t = BinTranscript::new(b"verify-rates");
        assert_eq!(CoVerifier::<E>::verify(&co, &layout, &proof, &mut t).unwrap(), claims);
    });
}

fn arx(case: &str, bytes: &[u8], n: usize, runs: usize) {
    let p = ArxProgram::from_bytes(bytes).unwrap();
    let count = 1usize << n;
    let segments = ArxCo::segments(&p, "arx", count);
    let named: Vec<(&str, usize)> = segments.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    let layout = Layout::new(&named).unwrap();
    let co = ArxCo::in_layout(&p, &layout, "arx", count).unwrap();
    let mut rng = XofRng::from_seed([0x5f; 32]);
    let mask = if p.width == 64 { u64::MAX } else { (1 << p.width) - 1 };
    let ins: Vec<Vec<u64>> = (0..count).map(|_| (0..p.inputs).map(|_| rng.next_u64() & mask).collect()).collect();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &ins, &mut words);
    let mut t = BinTranscript::new(b"verify-rates");
    let (proof, claims) = co.prove(&Bits { layout: &layout, words: &words }, &mut rng, &mut t).unwrap();
    report(&format!("{case} 2^{n}"), runs, || {
        let mut t = BinTranscript::new(b"verify-rates");
        assert_eq!(co.verify(&layout, &proof, &mut t).unwrap(), claims);
    });
}

fn circuit(hiding: bool, runs: usize) {
    const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let c = LoadedSlabCircuit::from_slcl_bytes(include_bytes!("../descriptors/sha256_one_block.slcl")).unwrap();
    let mut w = vec![0u64; c.num_words()];
    w[..8].copy_from_slice(&IV);
    (w[8], w[23]) = (0x61626380, 0x18);
    c.fill_arx(&mut w);
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    let mut rng = XofRng::from_seed([0x60; 32]);
    let dest = Destination::Offchain;
    if hiding {
        let proof = prove_slab_circuit(&c, &io, &w, b"rates", BinZkProfile::Everyday80, dest, &mut rng).unwrap();
        report("circuit-hiding", runs, || verify_slab_circuit(&c, &io, b"rates", BinZkProfile::Everyday80, dest, &proof).unwrap());
    } else {
        let proof = prove_slab_circuit_transparent(&c, &io, &w, b"rates", BinTarget::Everyday80, dest, &mut rng).unwrap();
        report("circuit", runs, || verify_slab_circuit_transparent(&c, &io, b"rates", BinTarget::Everyday80, dest, &proof).unwrap());
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: verify_rates <case> <n> [runs]";
    let case = args.get(1).expect(usage).as_str();
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).expect(usage);
    let runs: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(21).max(1);
    match case {
        "mul320" => multiplier::<BinExt>(case, n, runs, false),
        "mul192" => multiplier::<BinExt192>(case, n, runs, false),
        "mulmix320" => multiplier::<BinExt>(case, n, runs, true),
        "mulmix192" => multiplier::<BinExt192>(case, n, runs, true),
        "blake3" => arx(case, include_bytes!("../descriptors/blake3_compress.arxp"), n, runs),
        "sha256" => arx(case, include_bytes!("../descriptors/sha256_compress.arxp"), n, runs),
        "sha512" => arx(case, include_bytes!("../descriptors/sha512_compress.arxp"), n, runs),
        "circuit" => circuit(false, runs),
        "circuit-hiding" => circuit(true, runs),
        _ => panic!("{usage}"),
    }
}
