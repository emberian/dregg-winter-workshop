//! Fixed-coin comparison at the scalar-only PCS boundary. No commitment.
#[path = "no_y_masks/bivariate.rs"]
mod bivariate;
use dsig_binfield::{BinExt as E, BinTranscript, poly::eq_table};
use dsig_field::rng::SplitMix64;
use dsig_slab::{
    claim_batch::{ClaimView, Term, prove_claim_batch_hidden},
    hidden::Hid,
    layout::Layout,
};

// Find a right inverse on one aligned 256-word block. Each control bit
// changes the final bit evaluation by its 20-variable equality weight.
fn compensate(point: &[E], mut target: E) -> [u64; 56] {
    let lanes = eq_table(&point[..6]);
    let words = eq_table(&point[6..]);
    let mut basis = vec![(E::ZERO, [0u64; 56]); 320];
    let pivot = |x: E| {
        x.0.iter()
            .enumerate()
            .find(|(_, k)| k.0 != 0)
            .map(|(i, k)| 64 * i + k.0.trailing_zeros() as usize)
    };
    for (j, &w) in words[200..256].iter().enumerate() {
        for (b, &a) in lanes.iter().enumerate() {
            let mut x = a * w;
            let mut v = [0; 56];
            v[j] = 1u64 << b;
            while let Some(i) = pivot(x) {
                if basis[i].0 == E::ZERO {
                    basis[i] = (x, v);
                    break;
                }
                x ^= basis[i].0;
                for (t, d) in v.iter_mut().zip(basis[i].1) {
                    *t ^= d;
                }
            }
        }
    }
    assert!(basis.iter().all(|(x, _)| *x != E::ZERO));
    let mut out = [0; 56];
    while let Some(i) = pivot(target) {
        target ^= basis[i].0;
        for (t, d) in out.iter_mut().zip(basis[i].1) {
            *t ^= d;
        }
    }
    out
}

#[test]
fn scalar_only_replays_hidden_batch() {
    // Synthetic segments of the real total size. Allocate batch slots first.
    let layout = Layout::new(&[("a", 18), ("b", 17), ("c", 11)]).unwrap();
    let view = layout
        .place_with_reserved(20, &[(200, 64)], 2890, 1)
        .unwrap();
    assert_eq!(view.bank_ranges(), &[0..200, 264..2954]);
    let mut rng = SplitMix64::new(23);
    let mut trace = vec![0; layout.words()];
    for word in &mut trace[..6176] {
        *word = rng.next_u64();
    }
    let z = BinTranscript::new(b"no-y/claim").challenge_exts(layout.bit_vars());
    let claims = [(z.clone(), Hid::padded(E::ZERO, 40))];
    let prove = |table: &[u64], bank: &[E]| {
        prove_claim_batch_hidden(
            &view,
            table,
            &claims,
            0,
            &bank[..40],
            &mut BinTranscript::new(b"no-y/batch"),
        )
        .unwrap()
    };
    let mut table = vec![0; view.committed_words()];
    let mut bank = vec![E::ZERO; 578];
    let (reference, point, query) = prove(&table, &bank);
    bank[40..].copy_from_slice(&BinTranscript::new(b"no-y/bank").challenge_exts(538));
    bank[40] = Term::eq(E::ONE, &z).eval(&trace);
    view.fill_committed_table(&trace, &bank, &mut table)
        .unwrap();
    assert_eq!(
        view.terms(&z)
            .iter()
            .fold(E::ZERO, |s, t| s ^ t.eval(&table)),
        bank[40]
    );
    let eval = Term::eq(E::ONE, &point);
    let shift = compensate(&point, eval.eval(&table));
    table[200..256].copy_from_slice(&shift);
    assert_eq!(eval.eval(&table), E::ZERO);

    // Replay up to the next pair using the real prover. Keep the bank's
    // physical batch words zero until all clear round differences are known.
    for i in 0..20 {
        let (proof, _, _) = prove(&table, &bank);
        assert_eq!(&proof.rounds[..i], &reference.rounds[..i]);
        bank[2 * i..2 * i + 2].copy_from_slice(&proof.rounds[i]);
    }
    view.fill_committed_table(&trace, &bank, &mut table)
        .unwrap();
    let correction = compensate(&point, eval.eval(&table));
    for (t, d) in table[200..256].iter_mut().zip(correction) {
        *t ^= d;
    }
    let (proof, actual_point, actual_query) = prove(&table, &bank);
    assert_eq!(proof, reference);
    assert_eq!(actual_point, point);
    assert_eq!(actual_query, query);
    let q = actual_query.unwrap();
    assert_eq!(
        q.terms.iter().fold(E::ZERO, |v, &(i, c)| v ^ c * bank[i]),
        q.value
    );

    // Pull P and V back to the *same* physical bits. No GF64 lane
    // evaluations are public. Fixed mixing coin for this arithmetic control.
    let mix = BinTranscript::new(b"no-y/mix").challenge_exts(1)[0];
    let mut bank_weights = vec![E::ZERO; table.len()];
    for &(slot, c) in &q.terms {
        for limb in 0..5 {
            bank_weights[view.bank_word_index(5 * slot + limb)] ^= mix * c * E::basis(64 * limb);
        }
    }
    let lanes = eq_table(&point[..6]);
    let words = eq_table(&point[6..]);
    let parity = |table: &[u64], target: E| {
        let mut counts = [0u32; 320];
        for (j, &word) in table.iter().enumerate() {
            let mut masks = [[0u64; 64]; 5];
            for (i, &lane) in lanes.iter().enumerate() {
                let weight =
                    words[j] * lane ^ bank_weights[j].mul_gf64(dsig_binfield::GF2_64(1 << i));
                for (m, x) in masks.iter_mut().zip(weight.0) {
                    m[i] = x.0;
                }
            }
            for (m, chunk) in masks.iter_mut().zip(counts.chunks_exact_mut(64)) {
                dsig_binfield::poly::transpose64(m);
                for (&mask, n) in m.iter().zip(chunk) {
                    *n += (word & mask).count_ones();
                }
            }
        }
        for (i, n) in counts.into_iter().enumerate() {
            assert!(n / 2 < 1 << 19);
            assert_eq!(n, 2 * (n / 2) + target.bit(i) as u32);
        }
    };
    let target = eval.eval(&table) ^ (mix * q.value);
    parity(&table, target);
    bivariate::check(&view, &table, &point, &q.terms, mix, target);
    // Independent nonzero control for bit order and the relocated bank.
    bank[40] ^= E::basis(157);
    view.fill_committed_table(&trace, &bank, &mut table)
        .unwrap();
    let v = q.terms.iter().fold(E::ZERO, |s, &(i, c)| s ^ c * bank[i]);
    assert_ne!(v, q.value);
    let changed = eval.eval(&table) ^ (mix * v);
    assert_ne!(changed, E::ZERO);
    parity(&table, changed);
    bivariate::check(&view, &table, &point, &q.terms, mix, changed);
}
