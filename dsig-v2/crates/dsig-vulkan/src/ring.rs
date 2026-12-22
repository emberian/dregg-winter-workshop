//! `Ring71 = Z_{p61}[X] / Phi_71(X)` on the GPU: batched 144-slot CRT forward transforms and
//! OuterLab71 tier-1 leaf commitments, bit-identical to `dsig_lattice_pcs::ring71` and
//! `dsig_lattice_pcs::commit`: general `Fp` columns of `commit_fp` (balanced base-`2^11`
//! decomposition into six limbs, CRT NTT, dynamic-rank `A_ntt` Ajtai accumulate) and packed
//! `{0, 1}` columns of `commit_bits_packed` (one limb: a 64-bit word is a leaf ring, so the
//! Ajtai matrix has a sixth of the columns). Field inputs are validated on the device: a word
//! `>= p` makes the call return [`Error::NonCanonical`].
//!
//! [`GpuCrs`] caches the flattened `A_ntt` Ajtai matrix in VRAM across commitments so provers
//! never re-flatten or re-upload the CRS per witness column.

use dsig_field::fp::Fp;

use crate::{
    Buffer, Device, ERR_FLAG_INIT, Error, Kernel, Step, check_err_flag, copy_bytes_to_words, words_as_bytes,
};

/// Degree of `Phi_71(X) = 1 + X + ... + X^70`.
pub const DEG71: usize = 70;
/// Number of CRT evaluation slots (`128 + 16 = 144`) per transformed `Ring71` element.
pub const CRT71_LEN: usize = 144;
/// Upper CRT lane count (`16`) per transformed `Ring71` element.
pub const CRT71_HI: usize = 16;
/// Balanced base-`2^11` leaf limbs for general `Fp61` OuterLab71 commitments.
pub const GENERAL_LIMBS: usize = 6;
/// Base-field scalars packed into one `Ring71` leaf polynomial.
pub const LEAF_SCALARS_PER_RING: usize = 64;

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

/// Pre-uploaded `Ring71` OuterLab71 tier-1 Ajtai CRS matrix `A_ntt` resident in VRAM.
pub struct GpuCrs {
    pub(crate) a_buf: Buffer,
    pub m_rows: usize,
    pub n_col: usize,
    pub kappa_1: usize,
    /// Leaf limbs per leaf ring: [`GENERAL_LIMBS`] for general `Fp` columns, `1` for bit columns.
    pub leaf_limbs: usize,
    pub rings: usize,
    pub cols: usize,
    pub num_scalars: usize,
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
            Step::Dispatch(Kernel::RingNtt, vec![&inp, &outp, tbuf, &err], [groups, 0, 0, 0], groups.min(65_535)),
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
            Step::Dispatch(Kernel::RingNtt, vec![&inp, &outp, tbuf, &err], [groups, 0, 0, 0], groups.min(65_535)),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
        ];
        self.run_with(&steps, |slices| check_err_flag(slices[0]))??;
        Ok(outp)
    }

    /// Upload a flattened `kappa_1 x (leaf_limbs * n_col) x CRT71_LEN` `A_ntt` matrix to VRAM
    /// once as a reusable [`GpuCrs`] (`leaf_limbs` is [`GENERAL_LIMBS`] or `1`).
    pub fn upload_outerlab_crs_raw(
        &self,
        m_rows: usize,
        n_col: usize,
        kappa_1: usize,
        leaf_limbs: usize,
        a_ntt_words: &[u64],
    ) -> Result<GpuCrs, Error> {
        if m_rows == 0 || n_col == 0 || kappa_1 == 0 {
            return Err(Error::Shape("OuterLab71 CRS dimensions must be positive".into()));
        }
        if leaf_limbs != 1 && leaf_limbs != GENERAL_LIMBS {
            return Err(Error::Shape(format!("{leaf_limbs} leaf limbs: OuterLab71 has 1 (bits) or {GENERAL_LIMBS}")));
        }
        let rings = m_rows.checked_mul(n_col).ok_or_else(|| Error::Shape("OuterLab71 rings overflow".into()))?;
        let cols = leaf_limbs.checked_mul(n_col).ok_or_else(|| Error::Shape("OuterLab71 cols overflow".into()))?;
        let num_scalars = rings
            .checked_mul(LEAF_SCALARS_PER_RING)
            .ok_or_else(|| Error::Shape("OuterLab71 scalars overflow".into()))?;
        let expected_words = kappa_1
            .checked_mul(cols)
            .and_then(|x| x.checked_mul(CRT71_LEN))
            .ok_or_else(|| Error::Shape("OuterLab71 matrix size overflow".into()))?;
        if a_ntt_words.len() != expected_words {
            return Err(Error::Shape(format!(
                "A_ntt matrix has {} words, expected {expected_words}",
                a_ntt_words.len()
            )));
        }
        let mat_bytes = words_as_bytes(a_ntt_words);
        let a_buf = self.buffer(mat_bytes.len() as u64)?;
        self.run_with(&[Step::Upload(&a_buf, mat_bytes)], |_| ())?;
        Ok(GpuCrs { a_buf, m_rows, n_col, kappa_1, leaf_limbs, rings, cols, num_scalars })
    }

    /// Tier-1 leaf commitments over raw evaluation words using a VRAM-cached [`GpuCrs`],
    /// returning `m_rows * kappa_1 * CRT71_LEN` canonical CRT evaluation words (`Ring71Acc` slots).
    pub fn outerlab_tier1_crt_words(&self, crs: &GpuCrs, evals: &[u64]) -> Result<Vec<u64>, Error> {
        if crs.leaf_limbs != GENERAL_LIMBS {
            return Err(Error::Shape(format!(
                "a general Fp column needs a CRS of {GENERAL_LIMBS} leaf limbs, this one has {}",
                crs.leaf_limbs
            )));
        }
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
        // outerlab_ajtai.comp: 2 ranks per workgroup, one workgroup per 64-slot CRT chunk (3 per rank group).
        let groups_per_row = crs.kappa_1.div_ceil(2);
        let steps = [
            Step::Upload(&ebuf, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::OuterLab71DecomposeNtt,
                vec![&ebuf, &limbs, tbuf, &err],
                [crate::to_u32(crs.rings, "rings")?, crate::to_u32(crs.n_col, "n_col")?, 0, 0],
                // The shader strides over the rings, so the dispatch stays within 65535 groups.
                crate::to_u32(crs.rings, "rings")?.min(65_535),
            ),
            Step::Dispatch(
                Kernel::OuterLab71Ajtai,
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
            Ok(copy_bytes_to_words(slices[1]))
        })?
    }

    /// [`Self::outerlab_tier1_crt_words`] over canonical `Fp` evaluations.
    pub fn outerlab_tier1_crt_fp(&self, crs: &GpuCrs, evals: &[Fp]) -> Result<Vec<u64>, Error> {
        self.with_fp_words(evals, |words| self.outerlab_tier1_crt_words(crs, words))
    }

    /// Tier-1 leaf commitments of a packed `{0, 1}` column (`words[q]` bit `k` is scalar
    /// `64 q + k`) using a one-limb [`GpuCrs`]: each word becomes a leaf ring and its CRT image
    /// on the device, then the Ajtai accumulate of [`Self::outerlab_tier1_crt_words`] over
    /// `n_col` columns. Returns `m_rows * kappa_1 * CRT71_LEN` canonical CRT words.
    pub fn outerlab_tier1_crt_bits(&self, crs: &GpuCrs, words: &[u64]) -> Result<Vec<u64>, Error> {
        if crs.leaf_limbs != 1 {
            return Err(Error::Shape(format!(
                "a bit column needs a CRS of one leaf limb, this one has {}",
                crs.leaf_limbs
            )));
        }
        if words.len() != crs.rings {
            return Err(Error::Shape(format!("{} bit words, CRS expects {}", words.len(), crs.rings)));
        }
        let in_bytes = words_as_bytes(words);
        let tbuf = self.ntt_tables_buffer()?;
        let wbuf = self.buffer(in_bytes.len() as u64)?;
        let leaves = self.buffer((crs.rings * CRT71_LEN * 8) as u64)?;
        let out_len = (crs.m_rows * crs.kappa_1 * CRT71_LEN * 8) as u64;
        let obuf = self.buffer(out_len)?;
        let rings = crate::to_u32(crs.rings, "rings")?;
        // outerlab_bits_ntt.comp strides over the words, so the dispatch stays within 65535 groups.
        let ntt_groups = rings.min(65_535);
        let groups_per_row = crs.kappa_1.div_ceil(2);
        let steps = [
            Step::Upload(&wbuf, in_bytes),
            Step::TimerStart,
            Step::Dispatch(Kernel::OuterLab71BitsNtt, vec![&wbuf, &leaves, tbuf], [rings, 0, 0, 0], ntt_groups),
            Step::Dispatch(
                Kernel::OuterLab71Ajtai,
                vec![&crs.a_buf, &leaves, &obuf],
                [
                    crate::to_u32(crs.m_rows, "m_rows")?,
                    crate::to_u32(crs.cols, "cols")?,
                    crate::to_u32(crs.kappa_1, "kappa_1")?,
                    crate::to_u32(groups_per_row, "groups_per_row")?,
                ],
                crate::to_u32(crs.m_rows * groups_per_row * 3, "ajtai workgroups")?,
            ),
            Step::TimerStop,
            Step::Download(&obuf, 0, out_len),
        ];
        self.run_with(&steps, |slices| copy_bytes_to_words(slices[0]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_lattice_pcs::ring71::Ring71Coeff;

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
