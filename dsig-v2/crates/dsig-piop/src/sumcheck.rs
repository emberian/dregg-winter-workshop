//! The proof-stream channel of [`dsig_field::sumcheck`] for `sum_x f(T_0(x), ..., T_{k-1}(x))`,
//! `f` of total degree `degree`. Variable 0 is bound first (adjacent pairs fold). A round message is
//! `p(0), p(2), ..., p(degree)`; the verifier derives `p(1) = claim - p(0)`.

use crate::proof::{Reader, Writer};
use crate::verifier::VerifyError;
use dsig_field::sumcheck::{prove_multivariate_with, reduce_round};
use dsig_field::{Ext5, WordChannel};

const LABEL: &[u8] = b"dsig-piop/sumcheck";

/// Run the prover, writing every round to `w`; returns the challenge point and the tables'
/// values at it.
pub(crate) fn prove<T: WordChannel>(
    tables: Vec<Vec<Ext5>>,
    degree: usize,
    f: impl Fn(&[Ext5]) -> Ext5 + Sync,
    w: &mut Writer,
    t: &mut T,
) -> (Vec<Ext5>, Vec<Ext5>) {
    prove_multivariate_with(tables, degree, f, |msg| {
        w.exts(t, LABEL, msg);
        t.challenge::<Ext5>()
    })
}

/// Replay `rounds` rounds against `claim`; returns the point and the reduced claim.
pub(crate) fn verify<T: WordChannel>(
    rounds: usize,
    degree: usize,
    mut claim: Ext5,
    r: &mut Reader,
    t: &mut T,
) -> Result<(Vec<Ext5>, Ext5), VerifyError> {
    assert!(degree >= 1, "a sumcheck round has degree at least 1");
    let mut point = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let msg = r.exts(t, LABEL, degree)?;
        let c: Ext5 = t.challenge();
        claim = reduce_round(claim, &msg, degree, c).expect("Reader::exts returned `degree` values");
        point.push(c);
    }
    Ok((point, claim))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::{Transcript, poly};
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

