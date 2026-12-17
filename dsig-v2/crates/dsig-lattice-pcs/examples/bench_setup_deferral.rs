//! Paired native timings on one unchanged proof per row. Excludes setup and proving.
use dsig_field::{rng::SplitMix64, transcript::Transcript};
use dsig_lattice_pcs::{
    commit::commit_bits_packed,
    params::{OuterLab71Params, ColumnKind},
    prover::prove_open,
    ring71::{Ring71Ntt, SecurityTier},
    verifier::{verify_open, verify_open_deferred},
};
use std::time::Instant;

fn main() {
    println!(
        "tier logN rounds root_B proof_B packed_B matrix_B state_B direct_us inner_us decide_us total_us"
    );
    for (tier, nv) in [
        (SecurityTier::Everyday80, 14),
        (SecurityTier::Everyday80, 16),
        (SecurityTier::Everyday80, 20),
        (SecurityTier::Standard128, 20),
    ] {
        let p = OuterLab71Params::setup_norm1_for_tier(nv, tier, [42; 32]).unwrap();
        let mut rng = SplitMix64::new(500 + nv as u64);
        let point: Vec<_> = (0..nv).map(|_| rng.ext5()).collect();
        let fresh = || Transcript::new(b"bench-setup-deferral");
        let (root, v, pf) = {
            let words: Vec<_> = (0..p.shape.num_rings()).map(|_| rng.next_u64()).collect();
            let st = commit_bits_packed(&p, &words, [12; 32]);
            let (v, pf) = prove_open(&p, &st, &point, &mut fresh()).unwrap();
            (st.root, v, pf)
        };
        let direct = || {
            let mut tr = fresh();
            let start = Instant::now();
            verify_open(&p, &root, &point, v, ColumnKind::Bit, None, &pf, &mut tr).unwrap();
            (start.elapsed(), tr.challenge_bytes32())
        };
        let split = || {
            let mut tr = fresh();
            let start = Instant::now();
            let pending =
                verify_open_deferred(&p, &root, &point, v, ColumnKind::Bit, None, &pf, &mut tr)
                    .unwrap();
            let inner = start.elapsed();
            let bytes = (
                pending.matrix_terms() * size_of::<Ring71Ntt>(),
                pending.state_bytes(),
            );
            let check = Instant::now();
            pending.decide().unwrap();
            (inner, check.elapsed(), tr.challenge_bytes32(), bytes)
        };
        let (_, _, digest, (matrix, state)) = split();
        assert_eq!(direct().1, digest);
        let mut samples = [[0u128; 9]; 4];
        for i in 0..9 {
            let ((d, x), (a, b, y, _)) = if i % 2 == 0 {
                (direct(), split())
            } else {
                let s = split();
                (direct(), s)
            };
            assert_eq!(x, y);
            for (row, dt) in samples.iter_mut().zip([d, a, b, a + b]) {
                row[i] = dt.as_micros();
            }
        }
        let [d, a, b, total] = samples.map(|mut row| {
            row.sort_unstable();
            row[4]
        });
        println!(
            "{tier:?} {nv} {} {} {} {} {matrix} {state} {d} {a} {b} {total}",
            pf.outer_lab.rounds.len(),
            root.wire_bytes(),
            pf.wire_bytes(),
            pf.outer_lab.final_witness.len()
        );
    }
}
