//! Diagnostic assembly of the public functional after five row folds.
//! No change to proof acceptance, transcript, or the release verifier.
use super::{COLS, E, PhiLut, ROWS, WordClaim, eq_table, physical, powers_alpha, table_index};

pub(super) fn compare(z: &[E], bank: &WordClaim, (eta, alpha): (E, E), r: &[E], dense: &[E]) {
    let row = eq_table(&z[9..]);
    let col = eq_table(&z[..9]);
    let lambda = eq_table(r);
    let powers = powers_alpha(alpha);
    let phi = PhiLut::new(&powers);
    // Classify the operands on the actual multiply schedule, including the
    // intermediate levels of eq_table. Do not infer subfield membership
    // from a sparse storage layout or a zero high bit.
    let mut classes = [0usize; 4];
    let mut classify = |a: E, b: E| {
        let base = |x: E| x.0[1..].iter().all(|w| w.0 == 0);
        let cost = if [a, b].iter().any(|&x| x == E::ZERO || x == E::ONE) {
            0
        } else {
            3 - usize::from(base(a)) - usize::from(base(b))
        };
        classes[cost] += 1;
    };
    for coords in [&z[..9], &z[9..], r] {
        for (i, &x) in coords.iter().enumerate() {
            if x != E::ZERO {
                for y in eq_table(&coords[..i]) {
                    classify(x, y);
                }
            }
        }
    }
    let mut products = 0;
    let mut mul = |a: E, b: E| {
        classify(a, b);
        products += 1;
        a * b
    };
    // X^64 = X^4 + X^3 + X + 1. Each limb overflowing during
    // multiplication by X contributes alpha^(64*l) times this residue.
    let residue = powers[64] ^ powers[4] ^ powers[3] ^ powers[1] ^ powers[0];
    let corrections: [E; 5] = std::array::from_fn(|l| mul(residue, powers[64 * l]));
    let carry: [[E; 5]; ROWS] = std::array::from_fn(|i| corrections.map(|c| mul(lambda[i], c)));
    let mut basis = [E::ZERO; 320];
    let mut seed = std::array::from_fn::<_, ROWS, _>(|i| row[table_index(i, 0) >> 9]);
    let mut xors = 0;
    for block in basis.chunks_exact_mut(64) {
        let mut words = seed;
        for i in 0..ROWS {
            block[0] ^= mul(lambda[i], phi.apply(seed[i]));
            seed[i] = seed[i].mul_y();
        }
        for bit in 1..64 {
            let mut next = mul(alpha, block[bit - 1]);
            for (word, shifts) in words.iter_mut().zip(&carry) {
                for (limb, &c) in word.0.iter().zip(shifts) {
                    if limb.0 >> 63 != 0 {
                        next ^= c;
                        xors += 1;
                    }
                }
                *word = word.mul_x();
            }
            block[bit] = next;
        }
    }
    let map = PhiLut::new(&basis);
    let mut h = [E::ZERO; COLS];
    for (j, v) in h.iter_mut().enumerate() {
        *v = map.apply(col[table_index(0, j)]);
    }
    let scale = lambda.iter().map(|&l| mul(eta, l)).collect::<Vec<_>>();
    // Coefficients within a bank slot are successive powers of Y. Reuse
    // a product only if both its scaled row and that recurrence agree.
    let mut last = None;
    let mut runs = 0;
    for &(idx, weight) in &bank.terms {
        let k = physical(idx);
        let i = k / COLS;
        let term = match last {
            Some((prev, want, next)) if prev == i && want == weight => next,
            _ => {
                runs += 1;
                mul(scale[i], weight)
            }
        };
        h[k % COLS] ^= term;
        last = Some((i, weight.mul_y(), term.mul_y()));
    }
    assert_eq!(dense, h);
    // eq_table uses one product per internal node for nonzero coordinates.
    let nodes = |v: &[E]| -> usize {
        v.iter()
            .enumerate()
            .filter(|(_, x)| **x != E::ZERO)
            .map(|(i, _)| 1usize << i)
            .sum()
    };
    let before = nodes(z) + bank.terms.len() + (ROWS - 1) * COLS;
    let after = nodes(&z[..9]) + nodes(&z[9..]) + nodes(r) + products;
    assert_eq!(products, 640 + ROWS + runs);
    assert!(after < before);
    assert_eq!(classes.iter().sum::<usize>(), after);
    let [trivial, kk, ek, ee] = classes;
    eprintln!("row_h operands: trivial={trivial} K*K={kk} E*K={ek} E*E={ee}");
    eprintln!(
        "row_h: terms={} runs={runs} dense_mul={before} factored_mul={after} dense_maps={} factored_maps={} carry_xors={xors}",
        bank.terms.len(),
        ROWS * COLS,
        5 * ROWS + COLS
    );
}

#[test]
fn factored_matches_dense() {
    use super::{BinTranscript, bind, fold};
    let mut t = BinTranscript::new_evm(b"row-h-comparison");
    let mut z = t.challenge_exts(20);
    let mut terms = Vec::new();
    for s in 0..578 {
        let mut v = t.challenge_ext();
        for l in 0..5 {
            let k = 5 * s + l;
            terms.push((256 * (k / 192) + 64 + k % 192, v));
            v = v.mul_y();
        }
    }
    let mut bank = WordClaim {
        terms,
        value: E::ZERO,
    };
    for case in 0..3 {
        if case == 1 {
            bank.terms.push(bank.terms[0]);
            bank.terms.push((48 * 256 - 1, E::ONE));
        }
        if case == 2 {
            z.fill(E::ZERO);
        }
        let claim = bind(&(z.clone(), E::ZERO), &bank, &[E::ZERO; 64], &mut t).unwrap();
        let mut dense = claim.w;
        let mut r = t.challenge_exts(super::ROUNDS);
        if case == 2 {
            r.fill(E::ONE);
        }
        for &x in &r {
            fold(&mut dense, x);
        }
        compare(&z[6..], &bank, claim.coins, &r, &dense);
    }
}
