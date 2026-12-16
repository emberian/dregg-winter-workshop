//! Unmasked packing cost probe for synthetic tables. No spend authority.
//! Each x = a * (3-b)/2 encodes signs a,b as +/-1 or +/-2. The decoder
//! defines two field values for every x, even outside the honest alphabet.
//! Validity of the decoded signs belongs to the outer gate checks.
use dsig_field::{
    Ext5 as E, Fp, WordChannel,
    poly::{eq_eval, eq_table, fold, mle_eval_base},
};
use dsig_whir::{Commitment, Keccak256, evm::KeccakChannel};

pub fn pack(signs: &[u8]) -> Vec<Fp> {
    assert!([1 << 20, 1 << 21].contains(&signs.len()));
    signs
        .chunks_exact(2)
        .map(|p| {
            assert!(p[0] < 2 && p[1] < 2);
            let x = Fp::new(1 + p[1] as u64);
            if p[0] == 0 { x } else { -x }
        })
        .collect()
}

fn bytes(xs: &[E]) -> Vec<u8> {
    xs.iter()
        .flat_map(|x| x.to_raw_u64s().into_iter().flat_map(u64::to_be_bytes))
        .collect()
}

pub fn reduce(c: &Commitment<Keccak256>, packed: &[Fp], signs: &[u8]) -> (Vec<E>, Vec<u8>) {
    let n = packed.len().ilog2() as usize;
    assert!(matches!(n, 19 | 20) && packed.len() == 1 << n && signs.len() == 2 << n);
    let mut fs = KeccakChannel::evm();
    fs.absorb(
        if n == 19 {
            b"sign-pairs/v1"
        } else {
            b"sign-pairs/v2"
        },
        &[c.root, c.tree_nonce.unwrap()].concat(),
    );
    let v: Vec<E> = (0..=n).map(|_| fs.challenge()).collect();
    let logical: Vec<_> = signs
        .iter()
        .map(|&b| if b == 0 { Fp::ONE } else { -Fp::ONE })
        .collect();
    let mut claim = mle_eval_base(&logical, &v);
    if n == 20 {
        // The most significant coordinate interpolates the two logical readings.
        let (lo, hi) = logical.split_at(1 << n);
        let l = mle_eval_base(lo, &v[..n]);
        let h = mle_eval_base(hi, &v[..n]);
        assert_ne!(l, h);
        assert_eq!(claim, l + v[n] * (h - l));
    }
    let mut proof = bytes(&[claim]);
    fs.absorb(b"sign-value", &proof);
    // D(x) = (1-v0)(7x-x^3)/6 + v0(5-2x^2)/3.
    let u = (E::ONE - v[0]).mul_base(Fp::new(6).inverse());
    let w = v[0].mul_base(Fp::new(3).inverse());
    let d = [w.mul_base_u64(5), u.mul_base_u64(7), -w.mul_base_u64(2), -u];
    let mut values: Vec<_> = packed.iter().copied().map(E::from_base).collect();
    let mut weights = eq_table(&v[1..]);
    let mut point = Vec::new();
    for _ in 0..n {
        let mut h = [E::ZERO; 5];
        for (pair, eq) in values.chunks_exact(2).zip(weights.chunks_exact(2)) {
            let a = pair[0];
            let b = pair[1] - a;
            let aa = a * a;
            let bb = b * b;
            let p = [
                d[0] + a * (d[1] + a * d[2] + aa * d[3]),
                b * (d[1] + a * d[2].mul_base_u64(2) + aa * d[3].mul_base_u64(3)),
                bb * (d[2] + a * d[3].mul_base_u64(3)),
                b * bb * d[3],
            ];
            for j in 0..4 {
                h[j] += eq[0] * p[j];
                h[j + 1] += (eq[1] - eq[0]) * p[j];
            }
        }
        assert_eq!(h[0] + h.iter().copied().fold(E::ZERO, |a, b| a + b), claim);
        let msg = bytes(&[h[0], h[2], h[3], h[4]]);
        fs.absorb(b"sign-round", &msg);
        proof.extend(msg);
        let r: E = fs.challenge();
        claim = h.into_iter().rev().fold(E::ZERO, |a, b| a * r + b);
        point.push(r);
        values = fold(&values, r);
        weights = fold(&weights, r);
    }
    let x = mle_eval_base(packed, &point);
    assert_eq!(
        claim,
        eq_eval(&v[1..], &point) * d.into_iter().rev().fold(E::ZERO, |a, b| a * x + b)
    );
    (point, proof)
}
