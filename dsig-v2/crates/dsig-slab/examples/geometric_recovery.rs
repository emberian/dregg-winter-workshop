//! Check a full recovery set of coded public strips with one bit-table PCS claim.
//! Run: cargo run --offline --profile test -p dsig-slab --example geometric_recovery
//!
//! Assumes a fixed table commitment and exactly K complete public responses at
//! distinct GF64 coordinates. Both are absorbed before sampling the point. The
//! verifier sees all response bytes. This does not prove network availability,
//! hide the data or provide a Fiat–Shamir security analysis for the composition.

use dsig_binfield::{
    BinExt, GF2_64,
    geometric::{geometric_strip, geometric_strip_claim},
    pcs::{self, BinCommitment, BinPcsParams, BinTarget},
    poly::{mle_eval_bits, mle_eval_gf64},
    transcript::BinTranscript,
};
use dsig_slab::claim_batch::{prove_claim_batch, verify_claim_batch};

const STRIPS: usize = 16;
const LOG_WIDTH: usize = 9;
const WIDTH: usize = 1 << LOG_WIDTH;
type Response = (GF2_64, Vec<GF2_64>);
type Claim = (Vec<BinExt>, BinExt);

// Project each response along its within-strip coordinates, then evaluate
// the unique degree < K interpolant at z. Only the denominators need inverses,
// all in the base field. The verifier never expands the original K strips.
fn interpolate(parts: &[Response], r: &[BinExt], z: BinExt) -> Option<BinExt> {
    let mut value = BinExt::ZERO;
    for (i, (x, row)) in parts.iter().enumerate() {
        let mut numerator = BinExt::ONE;
        let mut denominator = GF2_64(1);
        for (j, (y, _)) in parts.iter().enumerate() {
            if i != j {
                numerator *= z ^ BinExt::from_gf64(*y);
                denominator *= *x ^ *y;
            }
        }
        if denominator == GF2_64(0) {
            return None;
        }
        value ^= (mle_eval_gf64(row, r) * numerator).mul_gf64(denominator.inverse());
    }
    Some(value)
}

fn claims(
    root: &BinCommitment,
    parts: &[Response],
    combined: bool,
) -> Option<(BinTranscript, Vec<Claim>)> {
    if parts.len() != STRIPS || parts.iter().any(|(_, row)| row.len() != WIDTH) {
        return None;
    }
    let mut t = BinTranscript::new(b"example/geometric-recovery/v1");
    t.absorb_words(b"shape", &[STRIPS as u64, WIDTH as u64, combined as u64]);
    t.absorb_digest(b"source", &root.root);
    for (x, row) in parts {
        t.absorb_gf64(b"x", &[*x]);
        t.absorb_gf64(b"row", row);
    }
    let r = t.challenge_exts(LOG_WIDTH);
    let z = t.challenge_ext();
    let value = interpolate(parts, &r, z)?;
    let claims = if combined {
        vec![geometric_strip_claim(STRIPS, z, &r, value).ok()?]
    } else {
        // Fair control: the existing PCS can already batch K individual claims.
        parts
            .iter()
            .map(|(x, row)| {
                geometric_strip_claim(STRIPS, BinExt::from_gf64(*x), &r, mle_eval_gf64(row, &r))
                    .ok()
            })
            .collect::<Option<Vec<_>>>()?
    };
    Some((t, claims))
}

fn main() {
    let words: Vec<u64> = (0..(STRIPS * WIDTH) as u64)
        .map(|i| {
            i.wrapping_mul(0xd3a2646cab3487)
                .rotate_left((i % 63) as u32)
        })
        .collect();
    let params = BinPcsParams::for_target(19, BinTarget::Qrom128).unwrap();
    let (root, state) = pcs::commit(&params, &words);
    // Pretend only these 16 workers from a larger pool answered.
    let mut parts: Vec<Response> = (0..STRIPS)
        .map(|i| {
            let x = GF2_64((3 * i + 2) as u64);
            (x, geometric_strip(&words, STRIPS, x).unwrap())
        })
        .collect();
    assert!(claims(&root, &parts[1..], true).is_none());
    let mut repeated = parts.clone();
    repeated[1] = repeated[0].clone();
    assert!(claims(&root, &repeated, true).is_none());

    for combined in [false, true] {
        let (mut t, assertions) = claims(&root, &parts, combined).unwrap();
        for (point, value) in &assertions {
            assert_eq!(mle_eval_bits(&words, point), *value);
        }
        if !combined {
            // In normal slab use a degree-two sumcheck already reduces the
            // sixteen claims to one. Count its messages and final opening.
            let mut st = t.clone();
            let (batch, point) = prove_claim_batch(&words, &assertions, &mut st).unwrap();
            let final_claim = (point, batch.value);
            let opening = pcs::open(&params, &state, &[final_claim], &mut st).unwrap();
            let (mut sv, checks) = claims(&root, &parts, false).unwrap();
            let reduced = verify_claim_batch(&checks, &batch, &mut sv).unwrap();
            pcs::verify(&params, &root, &[reduced], &opening, &mut sv).unwrap();
            println!(
                "Slab control: {} B claim reduction + {} B opening = {} B",
                batch.byte_len(),
                opening.to_bytes().len(),
                batch.byte_len() + opening.to_bytes().len()
            );
        }
        let proof = pcs::open(&params, &state, &assertions, &mut t).unwrap();
        let (mut vt, checks) = claims(&root, &parts, combined).unwrap();
        pcs::verify(&params, &root, &checks, &proof, &mut vt).unwrap();
        println!(
            "{} claims: {} proof B, {} response B plus {} coordinates",
            checks.len(),
            proof.to_bytes().len(),
            STRIPS * WIDTH * 8,
            STRIPS
        );
        // Change one response and check the projected equation independently
        // of transcript binding, then check rejection by the original verifier.
        parts[5].1[37] ^= GF2_64(1);
        let (mut bad_t, bad) = claims(&root, &parts, combined).unwrap();
        assert!(
            bad.iter()
                .any(|(point, value)| mle_eval_bits(&words, point) != *value)
        );
        assert!(pcs::verify(&params, &root, &bad, &proof, &mut bad_t).is_err());
        parts[5].1[37] ^= GF2_64(1);
    }
}
