//! Sumcheck for `sum_x f(T_0(x), ..., T_{k-1}(x))` over multilinear tables `T_i`, `f` of
//! total degree `degree`. Variable 0 is bound first (adjacent pairs fold). A round message is
//! `p(0), p(2), ..., p(degree)`; the verifier derives `p(1) = claim - p(0)`.

use crate::proof::{Reader, Writer};
use crate::verifier::VerifyError;
use dsig_field::{Ext5, Transcript, par, poly};

const LABEL: &[u8] = b"dsig-piop/sumcheck";

struct Scratch {
    acc: Vec<Ext5>,
    cur: Vec<Ext5>,
    step: Vec<Ext5>,
}

/// Run the prover; returns the challenge point and the tables' values at it.
pub(crate) fn prove(
    mut tables: Vec<Vec<Ext5>>,
    degree: usize,
    f: impl Fn(&[Ext5]) -> Ext5 + Sync,
    w: &mut Writer,
    t: &mut Transcript,
) -> (Vec<Ext5>, Vec<Ext5>) {
    assert!(degree >= 1 && !tables.is_empty());
    let k = tables.len();
    let rounds = tables[0].len().trailing_zeros() as usize;
    assert!(tables.iter().all(|tab| tab.len() == 1 << rounds));
    let mut point = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let half = tables[0].len() / 2;
        let tabs = &tables;
        let evals = par::fold_range(
            half,
            512,
            || Scratch { acc: vec![Ext5::ZERO; degree + 1], cur: vec![Ext5::ZERO; k], step: vec![Ext5::ZERO; k] },
            |mut s, j| {
                for (i, tab) in tabs.iter().enumerate() {
                    s.cur[i] = tab[2 * j];
                    s.step[i] = tab[2 * j + 1] - tab[2 * j];
                }
                for x in 0..=degree {
                    if x != 1 {
                        s.acc[x] += f(&s.cur);
                    }
                    for i in 0..k {
                        s.cur[i] += s.step[i];
                    }
                }
                s
            },
            |mut a, b| {
                for (x, y) in a.acc.iter_mut().zip(b.acc) {
                    *x += y;
                }
                a
            },
        )
        .acc;
        let mut msg = Vec::with_capacity(degree);
        msg.push(evals[0]);
        msg.extend_from_slice(&evals[2..]);
        w.exts(t, LABEL, &msg);
        let r = t.challenge_ext();
        for tab in tables.iter_mut() {
            *tab = poly::fold(tab, r);
        }
        point.push(r);
    }
    (point, tables.iter().map(|tab| tab[0]).collect())
}

/// Replay `rounds` rounds against `claim`; returns the point and the reduced claim.
pub(crate) fn verify(
    rounds: usize,
    degree: usize,
    mut claim: Ext5,
    r: &mut Reader,
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Ext5), VerifyError> {
    let mut point = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let msg = r.exts(t, LABEL, degree)?;
        let mut evals = Vec::with_capacity(degree + 1);
        evals.push(msg[0]);
        evals.push(claim - msg[0]);
        evals.extend_from_slice(&msg[1..]);
        let c = t.challenge_ext();
        claim = poly::interpolate_at(&evals, c);
        point.push(c);
    }
    Ok((point, claim))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn product(v: &[Ext5]) -> Ext5 {
        v[0] * v[1] * v[2] + v[1]
    }

    #[test]
    fn honest_sum_verifies_and_wrong_sum_fails() {
        let mut rng = SplitMix64::new(1);
        let tables: Vec<Vec<Ext5>> = (0..3).map(|_| (0..32).map(|_| rng.ext5()).collect()).collect();
        let sum: Ext5 = (0..32).map(|x| product(&[tables[0][x], tables[1][x], tables[2][x]])).sum();
        let mut w = Writer::default();
        let mut tp = Transcript::new(b"test");
        let (point, finals) = prove(tables.clone(), 3, product, &mut w, &mut tp);
        let proof = w.finish();

        let mut tv = Transcript::new(b"test");
        let mut rd = Reader::new(&proof);
        let (vpoint, claim) = verify(5, 3, sum, &mut rd, &mut tv).unwrap();
        rd.finish().unwrap();
        assert_eq!(vpoint, point);
        assert_eq!(claim, product(&finals));
        for (tab, fin) in tables.iter().zip(&finals) {
            assert_eq!(poly::mle_eval(tab, &point), *fin);
        }

        let mut tv = Transcript::new(b"test");
        let mut rd = Reader::new(&proof);
        let (_, bad) = verify(5, 3, sum + Ext5::ONE, &mut rd, &mut tv).unwrap();
        assert_ne!(bad, product(&finals));
    }
}
