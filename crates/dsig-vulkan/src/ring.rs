//! `Ring71 = Z_{p61}[X] / Phi_71(X)` on the GPU: batched 144-slot CRT forward transforms and
//! Akita tier-1 leaf commitments of `commit_fp` (balanced base-`2^11` decomposition, CRT NTT,
//! dynamic-rank `A_ntt` Ajtai accumulate), bit-identical to [`dsig_lattice_pcs::ring71`] and
//! [`dsig_lattice_pcs::commit::commit_fp`]. Inputs are validated on the device: a word `>= p`
//! makes the call return [`Error::NonCanonical`].
//!
//! [`GpuCrs`] caches the flattened `A_ntt` Ajtai matrix in VRAM across commitments so provers
//! never re-flatten or re-upload the CRS per witness column.

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS, LEAF_SCALARS_PER_RING};
use dsig_lattice_pcs::ring71::{CRT71_HI, CRT71_LEN, DEG71, Ring71Acc, Ring71Coeff, Ring71Ntt};

use crate::{
    Buffer, Device, ERR_FLAG_INIT, Error, Kernel, Step, check_err_flag, copy_bytes_to_words, words_as_bytes,
};

/// `c_pow[16] | g_pow[16] | omega_stages[7][64]`, the CRT forward tables of `ring71`.
pub fn ntt_tables() -> Vec<u64> {
    let g = Fp::two_adic_generator(11);
    let c = g.pow(CRT71_HI as u64);
    let mut out = vec![0u64; 16 + 16 + 7 * 64];
    let mut cur = Fp::ONE;
    for k in 0..8 {
        out[k] = cur.value();
        cur *= c;
    }
    let mut cur = Fp::ONE;
    for j in 0..CRT71_HI {
        out[16 + j] = cur.value();
        cur *= g;
    }
    for s in 0..7 {
        let half = 1usize << s;
        let w_len = Fp::two_adic_generator(s + 1);
        let mut w = Fp::ONE;
        for j in 0..64 {
            out[32 + 64 * s + j] = if j < half { w.value() } else { 1 };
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

/// Pre-uploaded `Ring71` Akita tier-1 Ajtai CRS matrix `A_ntt` resident in VRAM.
pub struct GpuCrs {
    pub(crate) a_buf: Buffer,
    pub m_rows: usize,
    pub n_col: usize,
    pub kappa_1: usize,
    pub rings: usize,
    pub cols: usize,
    pub num_scalars: usize,
}

fn decode_tier1_rows(bytes: &[u8], m_rows: usize, kappa_1: usize) -> Vec<Vec<Ring71Coeff>> {
    let words = copy_bytes_to_words(bytes);
    debug_assert_eq!(words.len(), m_rows * kappa_1 * CRT71_LEN);
    par::map_range(m_rows, 1, |row| {
        (0..kappa_1)
            .map(|r| {
                let base = (row * kappa_1 + r) * CRT71_LEN;
                let acc = Ring71Acc(core::array::from_fn(|k| {
                    Fp::from_canonical(words[base + k]).expect("device CRT slot is canonical")
                }));
                acc.reduce()
            })
            .collect()
    })
}

impl Device {
    /// Batched forward `Ring71` CRT transform (`70` coeff words -> `144` CRT slot words per ring).
    pub fn ring_ntt_words(&self, words: &[u64]) -> Result<Vec<u64>, Error> {
        if !words.len().is_multiple_of(DEG71) || words.is_empty() {
            return Err(Error::Shape(format!("{} words is not a positive multiple of {DEG71}", words.len())));
        }
        let rings = words.len() / DEG71;
        let in_bytes = words_as_bytes(words);
        let out_bytes = (rings * CRT71_LEN * 8) as u64;
        let tbuf = self.ntt_tables_buffer()?;
        let inp = self.buffer(in_bytes.len() as u64)?;
        let outp = self.buffer(out_bytes)?;
        let err = self.buffer(8)?;
        let groups = crate::to_u32(rings, "rings")?;
        let steps = [
            Step::Upload(&inp, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(Kernel::RingNtt, vec![&inp, &outp, tbuf, &err], [groups, 0, 0, 0], groups),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
            Step::Download(&outp, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| {
            check_err_flag(slices[0])?;
            Ok(copy_bytes_to_words(slices[1]))
        })?
    }

    /// Batched forward `Ring71` CRT transform keeping the `144`-slot transformed rings resident in
    /// VRAM (validating canonical `< p` via an 8-byte flag readback).
    pub fn ring_ntt_resident(&self, words: &[u64]) -> Result<Buffer, Error> {
        if !words.len().is_multiple_of(DEG71) || words.is_empty() {
            return Err(Error::Shape(format!("{} words is not a positive multiple of {DEG71}", words.len())));
        }
        let rings = words.len() / DEG71;
        let in_bytes = words_as_bytes(words);
        let out_bytes = (rings * CRT71_LEN * 8) as u64;
        let tbuf = self.ntt_tables_buffer()?;
        let inp = self.buffer(in_bytes.len() as u64)?;
        let outp = self.buffer(out_bytes)?;
        let err = self.buffer(8)?;
        let groups = crate::to_u32(rings, "rings")?;
        let steps = [
            Step::Upload(&inp, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(Kernel::RingNtt, vec![&inp, &outp, tbuf, &err], [groups, 0, 0, 0], groups),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
        ];
        self.run_with(&steps, |slices| check_err_flag(slices[0]))??;
        Ok(outp)
    }

    /// `Ring71Coeff::to_ntt` for every ring.
    pub fn ring_to_ntt(&self, rings: &[Ring71Coeff]) -> Result<Vec<Ring71Ntt>, Error> {
        let mut words = Vec::with_capacity(rings.len() * DEG71);
        for r in rings {
            words.extend_from_slice(&r.0.map(Fp::value));
        }
        let out = self.ring_ntt_words(&words)?;
        Ok(out
            .chunks_exact(CRT71_LEN)
            .map(|c| Ring71Ntt(core::array::from_fn(|i| Fp::from_canonical(c[i]).expect("device output is canonical"))))
            .collect())
    }

    /// Upload `params.a_ntt` to VRAM once as a reusable [`GpuCrs`].
    pub fn upload_akita_crs(&self, params: &AkitaParams) -> Result<GpuCrs, Error> {
        let shape = params.shape;
        if shape.leaf_limbs != GENERAL_LIMBS {
            return Err(Error::Shape("general Fp columns need AkitaParams::setup (6 leaf limbs)".into()));
        }
        let num_scalars = shape.num_scalars();
        let m_rows = shape.m_rows;
        let n_col = shape.n_col;
        let kappa_1 = shape.kappa_1;
        let rings = num_scalars / LEAF_SCALARS_PER_RING;
        let cols = GENERAL_LIMBS * n_col;
        let mut mat = Vec::with_capacity(kappa_1 * cols * CRT71_LEN);
        for r in 0..kappa_1 {
            for c in 0..cols {
                mat.extend_from_slice(&params.a_ntt[r][c].0.map(Fp::value));
            }
        }
        let mat_bytes = words_as_bytes(&mat);
        let a_buf = self.buffer(mat_bytes.len() as u64)?;
        self.run_with(&[Step::Upload(&a_buf, mat_bytes)], |_| ())?;
        Ok(GpuCrs { a_buf, m_rows, n_col, kappa_1, rings, cols, num_scalars })
    }

    /// Tier-1 leaf commitments over raw evaluation words using a VRAM-cached [`GpuCrs`],
    /// bit-identical to `dsig_lattice_pcs::commit::commit_fp(&params, evals, ...).tier1`.
    pub fn akita_tier1_with_crs_words(&self, crs: &GpuCrs, evals: &[u64]) -> Result<Vec<Vec<Ring71Coeff>>, Error> {
        if evals.len() != crs.num_scalars {
            return Err(Error::Shape(format!("{} evaluations, CRS expects {}", evals.len(), crs.num_scalars)));
        }
        let in_bytes = words_as_bytes(evals);
        let tbuf = self.ntt_tables_buffer()?;
        let ebuf = self.buffer(in_bytes.len() as u64)?;
        let limbs = self.buffer((crs.rings * GENERAL_LIMBS * CRT71_LEN * 8) as u64)?;
        let err = self.buffer(8)?;
        let out_len = (crs.m_rows * crs.kappa_1 * CRT71_LEN * 8) as u64;
        let obuf = self.buffer(out_len)?;
        // akita_ajtai.comp: 2 ranks per workgroup, one workgroup per 64-slot CRT chunk (3 per rank group).
        let groups_per_row = crs.kappa_1.div_ceil(2);
        let steps = [
            Step::Upload(&ebuf, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::AkitaDecomposeNtt,
                vec![&ebuf, &limbs, tbuf, &err],
                [crate::to_u32(crs.rings, "rings")?, crate::to_u32(crs.n_col, "n_col")?, 0, 0],
                crate::to_u32(crs.rings, "rings")?,
            ),
            Step::Dispatch(
                Kernel::AkitaAjtai,
                vec![&crs.a_buf, &limbs, &obuf],
                [
                    crate::to_u32(crs.m_rows, "m_rows")?,
                    crate::to_u32(crs.cols, "cols")?,
                    crate::to_u32(crs.kappa_1, "kappa_1")?,
                    crate::to_u32(groups_per_row, "groups_per_row")?,
                ],
                crate::to_u32(crs.m_rows * groups_per_row * 3, "ajtai workgroups")?,
            ),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
            Step::Download(&obuf, 0, out_len),
        ];
        self.run_with(&steps, |slices| {
            check_err_flag(slices[0])?;
            Ok(decode_tier1_rows(slices[1], crs.m_rows, crs.kappa_1))
        })?
    }

    /// Tier-1 leaf commitments of `commit_fp` using a VRAM-cached [`GpuCrs`].
    pub fn akita_tier1_with_crs(&self, crs: &GpuCrs, evals: &[Fp]) -> Result<Vec<Vec<Ring71Coeff>>, Error> {
        self.with_fp_words(evals, |words| self.akita_tier1_with_crs_words(crs, words))
    }

    /// Tier-1 leaf commitments of `commit_fp` over raw evaluation words (validated on device).
    pub fn akita_tier1_words(&self, params: &AkitaParams, evals: &[u64]) -> Result<Vec<Vec<Ring71Coeff>>, Error> {
        check_akita_shape(params, evals.len())?;
        let crs = self.upload_akita_crs(params)?;
        self.akita_tier1_with_crs_words(&crs, evals)
    }

    /// Tier-1 leaf commitments of `commit_fp` (`AkitaProverState::tier1`).
    pub fn akita_tier1(&self, params: &AkitaParams, evals: &[Fp]) -> Result<Vec<Vec<Ring71Coeff>>, Error> {
        check_akita_shape(params, evals.len())?;
        let crs = self.upload_akita_crs(params)?;
        self.akita_tier1_with_crs(&crs, evals)
    }

    /// End-to-end GPU-accelerated `Ring71` `commit_fp` using a VRAM-cached [`GpuCrs`], returning a
    /// full [`dsig_lattice_pcs::commit::AkitaProverState`] ready for `prove_open` / `verify_open`.
    pub fn commit_fp_with_crs(
        &self,
        crs: &GpuCrs,
        params: &AkitaParams,
        evals: &[Fp],
        blinder_seed: [u8; 32],
    ) -> Result<dsig_lattice_pcs::commit::AkitaProverState, Error> {
        check_akita_shape(params, evals.len())?;
        let tier1 = self.akita_tier1_with_crs(crs, evals)?;
        Ok(dsig_lattice_pcs::commit::commit_fp_with_tier1(params, evals, tier1, blinder_seed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_reproduce_ring71_crt_forward_transform() {
        let tab = ntt_tables();
        let mut rng = dsig_field::rng::SplitMix64::new(1);
        let raw: [Fp; DEG71] = core::array::from_fn(|_| rng.fp());
        let mut lo = [Fp::ZERO; 128];
        for i in 0..DEG71 {
            lo[i.reverse_bits() >> (usize::BITS - 7)] = raw[i];
        }
        for s in 0..7 {
            let half = 1usize << s;
            for b in 0..64 {
                let base = (b / half) * 2 * half;
                let j = b % half;
                let u = lo[base + j];
                let v = lo[base + j + half] * Fp::new(tab[32 + 64 * s + j]);
                lo[base + j] = u + v;
                lo[base + j + half] = u - v;
            }
        }
        let mut hi = [Fp::ZERO; 16];
        for t in 0..16 {
            let mut acc = raw[t]
                + raw[16 + t] * Fp::new(tab[1])
                + raw[32 + t] * Fp::new(tab[2])
                + raw[48 + t] * Fp::new(tab[3]);
            if t < 6 {
                acc += raw[64 + t] * Fp::new(tab[4]);
            }
            hi[t.reverse_bits() >> (usize::BITS - 4)] = acc * Fp::new(tab[16 + t]);
        }
        for s in 0..4 {
            let half = 1usize << s;
            for b in 0..8 {
                let base = (b / half) * 2 * half;
                let j = b % half;
                let u = hi[base + j];
                let v = hi[base + j + half] * Fp::new(tab[32 + 64 * s + j]);
                hi[base + j] = u + v;
                hi[base + j + half] = u - v;
            }
        }
        let mut out = [Fp::ZERO; CRT71_LEN];
        out[..128].copy_from_slice(&lo);
        out[128..].copy_from_slice(&hi);
        assert_eq!(out, Ring71Coeff(raw).to_ntt().0);
    }
}