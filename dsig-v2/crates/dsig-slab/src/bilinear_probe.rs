//! Experimental reduction *before* ring switching or encoding. No message
//! leaves this module. The real prover and verifier still use BinPcs.
use super::{BinExt, GF2_64, UniformProverState, WordClaim};
use dsig_binfield::poly::{WordBitMap, eq_table};

/// Binary rank in the polynomial basis of the extension. A full span for
/// the column weights lets one free bit lane add an arbitrary field value.
fn binary_rank(weights: impl Iterator<Item = BinExt>) -> usize {
    let mut basis = vec![BinExt::ZERO; 320];
    let mut rank = 0;
    for mut x in weights {
        while let Some((i, limb)) = x.0.iter().enumerate().find(|(_, v)| v.0 != 0) {
            let p = 64 * i + limb.0.trailing_zeros() as usize;
            if basis[p] == BinExt::ZERO {
                basis[p] = x;
                rank += 1;
                break;
            }
            x ^= basis[p];
        }
        if rank == basis.len() {
            break;
        }
    }
    rank
}

pub(super) fn check(state: &UniformProverState, eval: &(Vec<BinExt>, BinExt), bank: &WordClaim) {
    let words = &state.committed_table;
    let a: [BinExt; 64] = eq_table(&eval.0[..6]).try_into().unwrap();
    let b = core::array::from_fn::<_, 64, _>(|i| BinExt::from_gf64(GF2_64(1u64 << i)));
    let t = eq_table(&eval.0[6..]);
    let mut v = vec![BinExt::ZERO; words.len()];
    for &(index, weight) in &bank.terms {
        assert!(!state.plan.is_uniform(index));
        v[index] ^= weight;
    }
    // M has one bit per entry. Its columns are the 64-bit words.
    let contract = |row: &[BinExt; 64], col: &[BinExt]| {
        let map = WordBitMap::new(row);
        assert_eq!(col.len(), words.len());
        words.iter().zip(col).fold(BinExt::ZERO, |out, (&word, &w)| out ^ map.eval(word) * w)
    };
    assert!(contract(&a, &t) == eval.1);
    assert!(contract(&b, &v) == bank.value);
    let mixed = contract(&a, &v) ^ contract(&b, &t);
    // Fixed test scalars only. In a protocol, absorb the mixed value
    // BEFORE drawing a fresh independent field challenge.
    for c in [BinExt::ONE, BinExt::ONE.mul_y(), BinExt::ONE.mul_y().mul_y()] {
        let left = core::array::from_fn(|i| a[i] ^ c * b[i]);
        let right: Vec<_> = t.iter().zip(&v).map(|(&t, &v)| t ^ c * v).collect();
        let observed = contract(&left, &right);
        let predicted = eval.1 ^ c * (mixed ^ c * bank.value);
        assert!(observed == predicted);
        assert!(observed != predicted ^ c);
    }
    // On uniform columns v vanishes. Independent a,b and full binary
    // span of t imply joint surjectivity onto (eval, mixed) at fixed
    // coins, before conditioning on commitments or a new opening.
    let independent = (1..64).any(|i| a[0] * b[i] != a[i] * b[0]);
    let span = binary_rank(t.iter().enumerate().filter_map(|(i, &x)| state.plan.is_uniform(i).then_some(x)));
    eprintln!(
        "bilinear probe: 64 x {} bits, {} bank terms, independent lanes={independent}, uniform span={span}/320",
        words.len(), bank.terms.len()
    );
    if state.plan.params.bit_vars == 20 && bank.terms.len() == 2890 {
        assert!(independent && span == 320);
    }
}
