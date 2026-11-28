//! `R_p = F_p[X]/(X^64 + 1)` on the GPU: batched width-64 negacyclic NTTs and the Akita tier-1
//! leaf commitment of `commit_fp` (balanced decomposition, NTT, `A_2` Ajtai accumulate),
//! bit-identical to [`dsig_lattice_pcs::ring64`] and [`dsig_lattice_pcs::commit`]. Inputs are
//! validated on the device: a word `>= p` makes the call return [`Error::NonCanonical`].

use dsig_field::fp::Fp;
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS, SIS_RANK};
use dsig_lattice_pcs::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt};

use crate::{Device, ERR_FLAG_INIT, Error, Kernel, Step, bytes_to_words, check_err_flag, words_to_bytes};

/// `psi_pow[64] | inv_psi_scaled[64] | omega_stages[6][32]`, the tables of `ring64`.
pub fn ntt_tables() -> Vec<u64> {
    let psi = Fp::two_adic_generator(7);
    let psi_inv = psi.inverse();
    let inv_n = Fp::new(RING_DIM as u64).inverse();
    let mut out = Vec::with_capacity(128 + 6 * 32);
    let mut cur = Fp::ONE;
    for _ in 0..RING_DIM {
        out.push(cur.value());
        cur *= psi;
    }
    let mut cur = inv_n;
    for _ in 0..RING_DIM {
        out.push(cur.value());
        cur *= psi_inv;
    }
    for s in 0..6 {
        let half = 1usize << s;
        let w_len = Fp::two_adic_generator(s + 1);
        let mut w = Fp::ONE;
        for j in 0..32 {
            out.push(if j < half { w.value() } else { 1 });
            w *= w_len;
        }
    }
    out
}

pub(crate) fn check_akita_shape(params: &AkitaParams, evals: usize) -> Result<(), Error> {
    let s = params.shape;
    if s.leaf_limbs != GENERAL_LIMBS {
        return Err(Error::Shape("general Fp columns need AkitaParams::setup (6 leaf limbs)".into()));
    }
    if evals != s.num_scalars() {
        return Err(Error::Shape(format!("{evals} evaluations, parameters expect {}", s.num_scalars())));
    }
    Ok(())
}

impl Device {
    /// Batched forward (`to_ntt`) or inverse (`to_coeff`) transform of rings of 64 words.
    pub fn ring_ntt_words(&self, words: &[u64], inverse: bool) -> Result<Vec<u64>, Error> {
        if !words.len().is_multiple_of(RING_DIM) || words.is_empty() {
            return Err(Error::Shape(format!("{} words is not a positive number of rings", words.len())));
        }
        let rings = words.len() / RING_DIM;
        let in_bytes = words_to_bytes(words);
        let tab = words_to_bytes(&ntt_tables());
        let inp = self.buffer(in_bytes.len() as u64)?;
        let outp = self.buffer(in_bytes.len() as u64)?;
        let tbuf = self.buffer(tab.len() as u64)?;
        let err = self.buffer(8)?;
        let groups = crate::to_u32(rings.div_ceil(2), "workgroups")?;
        let dl = self.run(&[
            Step::Upload(&inp, &in_bytes),
            Step::Upload(&tbuf, &tab),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(Kernel::RingNtt, vec![&inp, &outp, &tbuf, &err], [crate::to_u32(rings, "rings")?, inverse as u32, 0, 0], groups),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
            Step::Download(&outp, 0, in_bytes.len() as u64),
        ])?;
        check_err_flag(&dl[0])?;
        Ok(bytes_to_words(&dl[1]))
    }

    /// `Ring64Coeff::to_ntt` for every ring.
    pub fn ring_to_ntt(&self, rings: &[Ring64Coeff]) -> Result<Vec<Ring64Ntt>, Error> {
        let words: Vec<u64> = rings.iter().flat_map(|r| r.0.map(Fp::value)).collect();
        let out = self.ring_ntt_words(&words, false)?;
        Ok(out.chunks_exact(RING_DIM).map(|c| Ring64Ntt(core::array::from_fn(|i| Fp::from_canonical(c[i]).expect("device output is canonical")))).collect())
    }

    /// Tier-1 leaf commitments of `commit_fp` over raw evaluation words (validated on device).
    pub fn akita_tier1_words(&self, params: &AkitaParams, evals: &[u64]) -> Result<Vec<[Ring64Ntt; SIS_RANK]>, Error> {
        check_akita_shape(params, evals.len())?;
        let shape = params.shape;
        let (d2, slices) = (shape.d2, shape.d0 * shape.d1);
        let rings = evals.len() / RING_DIM;
        let cols = GENERAL_LIMBS * d2;
        let mut mat = Vec::with_capacity(SIS_RANK * cols * RING_DIM);
        for r in 0..SIS_RANK {
            for c in 0..cols {
                mat.extend(params.a2_ntt[r][c].0.iter().map(|f| f.value()));
            }
        }
        let in_bytes = words_to_bytes(evals);
        let mat_bytes = words_to_bytes(&mat);
        let tab = words_to_bytes(&ntt_tables());
        let ebuf = self.buffer(in_bytes.len() as u64)?;
        let limbs = self.buffer((rings * GENERAL_LIMBS * RING_DIM * 8) as u64)?;
        let tbuf = self.buffer(tab.len() as u64)?;
        let err = self.buffer(8)?;
        let mbuf = self.buffer(mat_bytes.len() as u64)?;
        let out_len = (slices * SIS_RANK * RING_DIM * 8) as u64;
        let obuf = self.buffer(out_len)?;
        let dl = self.run(&[
            Step::Upload(&ebuf, &in_bytes),
            Step::Upload(&tbuf, &tab),
            Step::Upload(&mbuf, &mat_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(Kernel::AkitaDecomposeNtt, vec![&ebuf, &limbs, &tbuf, &err], [crate::to_u32(rings, "rings")?, d2 as u32, 0, 0], crate::to_u32(rings, "rings")?),
            Step::Dispatch(Kernel::AkitaAjtai, vec![&mbuf, &limbs, &obuf], [crate::to_u32(slices, "slices")?, crate::to_u32(cols, "cols")?, 0, 0], crate::to_u32(slices, "slices")?),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
            Step::Download(&obuf, 0, out_len),
        ])?;
        check_err_flag(&dl[0])?;
        let w = bytes_to_words(&dl[1]);
        Ok(w.chunks_exact(SIS_RANK * RING_DIM)
            .map(|s| core::array::from_fn(|r| Ring64Ntt(core::array::from_fn(|k| Fp::from_canonical(s[r * RING_DIM + k]).expect("device output is canonical")))))
            .collect())
    }

    /// Tier-1 leaf commitments of `commit_fp` (`AkitaProverState::tier1`).
    pub fn akita_tier1(&self, params: &AkitaParams, evals: &[Fp]) -> Result<Vec<[Ring64Ntt; SIS_RANK]>, Error> {
        let words: Vec<u64> = evals.iter().map(|f| f.value()).collect();
        self.akita_tier1_words(params, &words)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_reproduce_ring64_forward_transform() {
        // A direct CPU evaluation of the shader's algorithm from these tables matches to_ntt.
        let tab = ntt_tables();
        let mut rng = dsig_field::rng::SplitMix64::new(1);
        let c: [Fp; RING_DIM] = core::array::from_fn(|_| rng.fp());
        let mut a = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            a[(i.reverse_bits() >> (usize::BITS - 6)) as usize] = c[i] * Fp::new(tab[i]);
        }
        for s in 0..6 {
            let half = 1usize << s;
            for b in 0..32 {
                let base = (b / half) * 2 * half;
                let j = b % half;
                let u = a[base + j];
                let v = a[base + j + half] * Fp::new(tab[128 + 32 * s + j]);
                a[base + j] = u + v;
                a[base + j + half] = u - v;
            }
        }
        assert_eq!(a, Ring64Coeff(c).to_ntt().0);
        let mut back = [Fp::ZERO; RING_DIM];
        let n = Ring64Coeff(c).to_ntt();
        let mut b2 = n.0;
        let mut t2 = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            t2[(i.reverse_bits() >> (usize::BITS - 6)) as usize] = b2[i];
        }
        b2 = t2;
        for s in 0..6 {
            let half = 1usize << s;
            for b in 0..32 {
                let base = (b / half) * 2 * half;
                let j = b % half;
                let u = b2[base + j];
                let v = b2[base + j + half] * Fp::new(tab[128 + 32 * s + j]);
                b2[base + j] = u + v;
                b2[base + j + half] = u - v;
            }
        }
        for i in 0..RING_DIM {
            back[i] = b2[(64 - i) % 64] * Fp::new(tab[64 + i]);
        }
        assert_eq!(back, c);
    }
}
