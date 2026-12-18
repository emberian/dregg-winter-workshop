//! Lane-V measurement: prover cost of `GF(2^320)` multiplications as `BinExtMulCo` rows on a slab,
//! with the table's commit and opening, and the verifier's operations.
//!
//! Kept beside `dsig-v2/notes/recursion.md`, not built: copy it to
//! `dsig-v2/crates/dsig-slab/examples/`. Build without `opcount` for times (the counters are
//! atomics on every multiplication).
//!
//! `cargo run --release -p dsig-slab --features dsig-field/opcount --example binext_mul_cost [slot_vars...]`

use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::opcount::{OPS, snapshot};
use dsig_field::rng::XofRng;
use dsig_slab::binext_mul::{BinExtLin, BinExtMulCo, BinExtSystem};
use dsig_slab::{Layout, SlabProver, SlabVerifier};

fn main() {
    let sizes: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
    for s in if sizes.is_empty() { vec![12, 14, 16] } else { sizes } {
        let n = 1usize << s;
        let mut rng = XofRng::from_seed([7; 32]);
        let mut sys = BinExtSystem::new(s);
        let mut vals = vec![BinExt::ZERO; n];
        vals[0] = rng.challenge_like();
        vals[1] = rng.challenge_like();
        for i in 2..n {
            vals[i] = vals[i - 2] * vals[i - 1];
            sys.push_mul_eq(BinExtLin::slot((i - 2) as u32), BinExtLin::slot((i - 1) as u32), BinExtLin::slot(i as u32));
        }
        sys.pad_to_power_of_two();
        let seg_vars = BinExtMulCo::segment_vars(&sys);
        let layout = Layout::new(&[("m", seg_vars)]).expect("layout");
        let mut words = vec![0u64; layout.words()];
        {
            let seg = layout.id("m").unwrap();
            let r = layout.word_range(seg);
            for (i, v) in vals.iter().enumerate() {
                BinExtSystem::write_slot(&mut words[r.clone()], i, *v);
            }
        }
        let co = BinExtMulCo::new(&layout, "m", &sys).expect("co");
        let target = BinTarget::Classical128;
        let t_all = Instant::now();
        let mut t = BinTranscript::new(b"binext-mul-cost");
        let t0 = Instant::now();
        let mut sp = SlabProver::commit(layout.clone(), words, target, dsig_binfield::Destination::Offchain, b"stmt", &mut t).expect("commit");
        let commit_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t1 = Instant::now();
        let mut prng = XofRng::from_seed([9; 32]);
        let proof = sp.run(&co, &mut prng, &mut t).expect("prove co");
        let co_ms = t1.elapsed().as_secs_f64() * 1e3;
        let t2 = Instant::now();
        let opening = sp.open(&mut t).expect("open");
        let open_ms = t2.elapsed().as_secs_f64() * 1e3;
        let total_ms = t_all.elapsed().as_secs_f64() * 1e3;
        let mut vt = BinTranscript::new(b"binext-mul-cost");
        let before = snapshot();
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Offchain, b"stmt", &mut vt).expect("sv");
        sv.run(&co, &proof, &mut vt).expect("verify co");
        sv.finish(&opening, &mut vt).expect("finish");
        let after = snapshot();
        let ops: Vec<String> = OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect();
        println!(
            "slots 2^{s} ({} mul rows), table 2^{} bits: commit {commit_ms:.1} ms, coprocessor {co_ms:.1} ms, open {open_ms:.1} ms, total {total_ms:.1} ms = {:.2} us/mul; co proof {} B, opening {} B; verify {}",
            n - 2,
            layout.bit_vars(),
            total_ms * 1e3 / (n - 2) as f64,
            proof.byte_len(),
            opening.to_bytes().len(),
            ops.join(" ")
        );
    }
}

trait ChallengeLike {
    fn challenge_like(&mut self) -> BinExt;
}

impl ChallengeLike for XofRng {
    fn challenge_like(&mut self) -> BinExt {
        let mut t = BinTranscript::new(b"seed");
        t.absorb(b"x", &self.next_u64().to_le_bytes());
        t.challenge_ext()
    }
}
