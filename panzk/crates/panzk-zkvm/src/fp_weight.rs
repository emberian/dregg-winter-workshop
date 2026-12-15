//! Arithmetic differential check for the ClaimBatch weight walker.
//! The host still selects and expands logical claim points using ReservedLayout.
//! To exercise the emitted book during the actual child verifier replay:
//!
//! ```sh
//! out=$(mktemp -d)
//! (cd panzk/lean && LEAN_NUM_THREADS=2 lake env lean -j2 --run PanZk/Zkvm/FpWeight.lean "$out/weight.sembook")
//! DSIG_THREADS=2 DREGG_WEIGHT_BOOK="$out/weight.sembook" cargo test --locked --offline -j2 -p panzk-zkvm --lib -- weight_padding_claim sequential_receipt_survives_prover_exit --nocapture --test-threads=1
//! ```
use crate::sem_vm::{SemOutcome, SemVmError, SemVmProgram};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_slab::{claim_batch::ClaimView, hidden::Hid, layout::ReservedLayout};

fn limbs(x: BinExt) -> [u64; 5] {
    x.0.map(|a| a.0)
}

/// One logical point per claim and one ten-word record per term.
/// The six lane coordinates map back to z. Remaining coordinates are
/// selected from z or fixed by placement to zero or one. Equal coordinates
/// use the first matching index, so these are arithmetic views only.
fn encode(layout: &ReservedLayout, claims: &[(Vec<BinExt>, Hid)]) -> Result<Vec<u64>, SemVmError> {
    let n = layout.committed_vars();
    let bad = || SemVmError::Layout("invalid reserved-layout weight term".into());
    if !(7..=40).contains(&n) || !(7..=40).contains(&layout.claim_vars()) || claims.is_empty() {
        return Err(bad());
    }
    let mut tape = vec![0, layout.claim_vars() as u64];
    for (z, _) in claims.iter().rev() {
        if z.len() != layout.claim_vars() {
            return Err(bad());
        }
        let terms = layout.terms(z);
        // Even a point off the entire layout consumes one power of γ.
        if terms.is_empty() {
            tape.extend([1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            tape.extend(z.iter().copied().flat_map(limbs));
            tape[0] += 1;
        }
        for (j, term) in terms.into_iter().enumerate() {
            if term.point.len() + 6 != n || term.lane.iter().any(|[a, b]| *a ^ *b != BinExt::ONE) {
                return Err(bad());
            }
            tape.push(u64::from(j == 0));
            tape.extend(limbs(term.coef));
            let mut codes = [0u64; 4];
            for (i, v) in term
                .lane
                .into_iter()
                .map(|[_, b]| b)
                .chain(term.point)
                .enumerate()
            {
                let code = if v == BinExt::ZERO {
                    0
                } else if v == BinExt::ONE {
                    1
                } else {
                    2 + z.iter().position(|x| *x == v).ok_or_else(bad)? as u64
                };
                codes[i / 10] |= code << (6 * (i % 10));
            }
            tape.extend(codes);
            if j == 0 {
                tape.extend(z.iter().copied().flat_map(limbs));
            }
            tape[0] += 1;
        }
    }
    Ok(tape)
}

pub(crate) fn check(
    book_path: &std::path::Path,
    layout: &ReservedLayout,
    claims: &[(Vec<BinExt>, Hid)],
    mut pre_batch: BinTranscript,
    rho: &[BinExt],
    weight: BinExt,
) -> Result<(), SemVmError> {
    let gamma = dsig_field::duplex::without_duplex_tap(|| {
        pre_batch.absorb_count(b"dsig-slab/claim-batch/v1", claims.len());
        for (_, h) in claims {
            pre_batch.absorb_ext(b"dsig-slab/claim-batch/value", &[h.c]);
        }
        pre_batch.challenge_ext()
    });
    let tape = encode(layout, claims)?;
    let mut arena = vec![claims.len() as u64, rho.len() as u64];
    arena.extend(limbs(weight));
    arena.extend(limbs(gamma));
    for &r in rho {
        arena.extend(limbs(r));
        arena.push(0);
    }
    let start = arena.len();
    eprintln!(
        "weight claims={} terms={} vars={} rows={} tape_words={}",
        claims.len(),
        tape[0],
        rho.len(),
        (rho.len() + 1) * tape[0] as usize,
        tape.len()
    );
    arena.extend(tape);
    if arena.len() % 2 != 0 {
        arena.push(0);
    }
    let bytes = std::fs::read(book_path)
        .map_err(|e| SemVmError::Execution(format!("read weight harness: {e}")))?;
    let book = SemVmProgram::from_lean_book_bytes(&bytes)?;
    let run = |a| book.execute(0, 0, 0, 1 << 30, [0; 4], a);
    let now = std::time::Instant::now();
    let exec = run(arena.clone())?;
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    eprintln!(
        "weight check {:?}, calls={:?}, reads={}",
        now.elapsed(),
        exec.activation_counts,
        exec.arena_queries.len()
    );
    drop(exec);
    if claims.len() < 64 {
        for (word, delta) in [
            (2, 1),
            (start + 2, 1),
            (start + 8, 0x3f),
            (start + 11, 1 << 60),
        ] {
            let mut changed = arena.clone();
            if word == start + 8 {
                changed[word] |= delta;
            } else {
                changed[word] ^= delta;
            }
            assert_eq!(run(changed)?.statement.outcome, SemOutcome::Trap);
        }
    }
    Ok(())
}

#[test]
fn weight_padding_claim_retains_its_gamma_power_at_max_width() {
    // Only the highest committed half is available. The last code must
    // therefore be one, crossing all three ten-coordinate boundaries.
    let logical = dsig_slab::Layout::new(&[("tiny", 7)]).unwrap();
    let layout = logical
        .place_with_reserved(40, &[(0, 1 << 33)], 0, 1)
        .unwrap();
    let live = vec![BinExt::ZERO; logical.bit_vars()];
    let tail = vec![BinExt::ONE; logical.bit_vars()];
    let claims = vec![
        (live.clone(), Hid::from(BinExt::ZERO)),
        (tail, Hid::from(BinExt::ZERO)),
        (live, Hid::from(BinExt::ZERO)),
    ];
    let tape = encode(&layout, &claims).unwrap();
    let stride = 10 + 5 * logical.bit_vars();
    assert_eq!(tape.len(), 2 + 3 * stride);
    assert_eq!(tape[0], 3);
    assert_eq!(tape[2 + 9], 1 << 54);
    assert_eq!(&tape[2 + stride..2 + stride + 6], &[1, 0, 0, 0, 0, 0]);

    if let Some(path) = std::env::var_os("DREGG_WEIGHT_BOOK") {
        let t = BinTranscript::new(b"fp-weight/empty-middle");
        let mut challenge = t.clone();
        challenge.absorb_count(b"dsig-slab/claim-batch/v1", 3);
        for _ in 0..3 {
            challenge.absorb_ext(b"dsig-slab/claim-batch/value", &[BinExt::ZERO]);
        }
        let gamma = challenge.challenge_ext();
        let mut rho = [BinExt::ZERO; 40];
        rho[39] = BinExt::ONE;
        check(
            path.as_ref(),
            &layout,
            &claims,
            t,
            &rho,
            BinExt::ONE ^ gamma * gamma,
        )
        .unwrap();
    }
}
