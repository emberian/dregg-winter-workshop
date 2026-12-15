//! Isolated public differential experiment for R026-2, using the existing GF320 code.
use dsig_binfield::{
    ext::dot,
    pcs::{powers_alpha, RingFrobCoeffs},
    poly::eq_table,
    BinExt as E, GF2_64,
};
use std::{hint::black_box, time::Instant};
type Row = (Vec<E>, E);
fn phi(x: E, powers: &[E; 320]) -> E {
    let mut a = E::ZERO;
    for (i, p) in powers.iter().enumerate() {
        if (x.0[i / 64].0 >> (i % 64)) & 1 == 1 {
            a ^= *p
        }
    }
    a
}
fn dense(powers: &[E; 320], r: &[E], claims: &[Row]) -> E {
    let er = eq_table(r);
    let mut s = E::ZERO;
    for (z, w) in claims {
        for (&a, b) in er.iter().zip(eq_table(z)) {
            s ^= a * phi(b * *w, powers);
        }
    }
    s
}
fn direct(f: &RingFrobCoeffs, r: &[E], claims: &[Row]) -> E {
    claims
        .iter()
        .fold(E::ZERO, |s, (z, w)| s ^ f.eval(r, z, *w))
}
fn combined(f: &RingFrobCoeffs, r: &[E], claims: &[Row]) -> E {
    if claims.is_empty() {
        return E::ZERO;
    }
    assert!(claims.iter().all(|(z, _)| z.len() == r.len()));
    let mut common = vec![];
    let mut other = vec![];
    for (i, &x) in r.iter().enumerate() {
        if claims.iter().all(|(z, _)| z[i] == claims[0].0[i]) {
            common.push((E::ONE ^ x, claims[0].0[i]));
        } else {
            other.push((i, E::ONE ^ x))
        }
    }
    if other.is_empty() {
        let w = claims.iter().fold(E::ZERO, |a, (_, b)| a ^ *b);
        return f.eval(r, &claims[0].0, w);
    }
    let mut prods = [E::ZERO; 320];
    let mut diff = Vec::with_capacity(other.len());
    for (z, w) in claims {
        if *w == E::ZERO {
            continue;
        }
        diff.clear();
        diff.extend(other.iter().map(|&(i, x)| (x, z[i])));
        let mut t = *w;
        for p in &mut prods {
            let mut v = t;
            for (x, y) in &mut diff {
                v *= *x ^ *y;
                *y = y.square()
            }
            *p ^= v;
            t = t.square();
        }
    }
    for p in &mut prods {
        for (x, y) in &mut common {
            *p *= *x ^ *y;
            *y = y.square()
        }
    }
    dot(&prods, f.coeffs())
}
fn median(mut run: impl FnMut() -> E, want: E) -> u128 {
    let mut times = [0; 9];
    for t in &mut times {
        let start = Instant::now();
        let got = black_box(run());
        *t = start.elapsed().as_nanos();
        assert_eq!(got, want);
    }
    times.sort_unstable();
    times[4]
}
fn main() {
    let mut seed = 131u64;
    let mut random = || {
        E(std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            GF2_64(seed)
        }))
    };
    let p = powers_alpha(random());
    let f = RingFrobCoeffs::new(&p);
    let mut cases = 0;
    for k in [0, 1, 2, 4, 6, 14, 22] {
        let r: Vec<_> = (0..k).map(|_| random()).collect();
        let template: Vec<_> = (0..k).map(|_| random()).collect();
        for n in [0, 1, 2, 16] {
            for shared in 0..=k {
                let mut rows: Vec<Row> = (0..n)
                    .map(|_| {
                        (
                            (0..k)
                                .map(|i| if i < shared { template[i] } else { random() })
                                .collect(),
                            random(),
                        )
                    })
                    .collect();
                let want = direct(&f, &r, &rows);
                assert_eq!(combined(&f, &r, &rows), want);
                if k <= 6 {
                    assert_eq!(dense(&p, &r, &rows), want)
                }
                if n == 16 && k == 22 && [0, 1, 8, 16, 21, 22].contains(&shared) {
                    let old = median(|| direct(&f, &r, &rows), want);
                    let new = median(|| combined(&f, &r, &rows), want);
                    println!("shared={shared} direct_ns={old} combined_ns={new}");
                }
                if n > 0 {
                    // Move common coordinates away from the prefix in lockstep.
                    let mut reversed = r.clone();
                    reversed.reverse();
                    for (z, _) in &mut rows {
                        z.reverse();
                    }
                    assert_eq!(combined(&f, &reversed, &rows), want);
                    for (z, _) in &mut rows {
                        z.reverse();
                    }
                    rows[0].1 = E::ZERO;
                    let rest = direct(&f, &r, &rows[1..]);
                    assert_eq!(combined(&f, &r, &rows), rest);
                    rows.push((rows[0].0.clone(), E::ONE));
                    rows.push((rows[0].0.clone(), E::ONE));
                    assert_eq!(combined(&f, &r, &rows), rest);
                }
                cases += 1;
            }
        }
    }
    // Treating a binary-linear operator as extension-linear gives a wrong answer.
    let w = random();
    assert_ne!(f.eval(&[], &[], w), w * f.eval(&[], &[], E::ONE));
    println!(
        "{cases} base cases plus zero and cancellation checks passed; extension-linearity refused"
    );
}
