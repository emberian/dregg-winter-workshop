//! Optional Vulkan GPU backend for `dsig-lattice-pcs` (`--features vulkan`).
//!
//! Caches the `Ring71` OuterLab71 tier-1 Ajtai CRS (`A_ntt`) in VRAM via [`GpuOuterLabCrs`] and runs
//! balanced base-`2^11` decomposition, 144-slot CRT NTT, and dynamic-rank Ajtai accumulation on
//! the GPU via `dsig-vulkan`, returning a standard [`OuterLab71ProverState`] bit-identical to
//! [`crate::commit::commit_fp`].

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_vulkan::ring::GpuCrs;

use crate::commit::{OuterLab71ProverState, commit_fp_with_tier1};
use crate::params::{OuterLab71Params, GENERAL_LIMBS};
use crate::ring71::{CRT71_LEN, DEG71, Ring71Acc, Ring71Coeff, Ring71Ntt};

/// Pre-uploaded `Ring71` OuterLab71 tier-1 Ajtai CRS matrix resident in VRAM.
pub struct GpuOuterLabCrs {
    inner: GpuCrs,
}

impl GpuOuterLabCrs {
    pub fn inner(&self) -> &GpuCrs {
        &self.inner
    }
}

/// Upload `params.a_ntt` to VRAM once as a reusable [`GpuOuterLabCrs`].
pub fn upload_crs(dev: &dsig_vulkan::Device, params: &OuterLab71Params) -> Result<GpuOuterLabCrs, dsig_vulkan::Error> {
    let s = params.shape;
    if s.leaf_limbs != GENERAL_LIMBS {
        return Err(dsig_vulkan::Error::Shape(
            "general Fp columns need OuterLab71Params::setup (6 leaf limbs)".into(),
        ));
    }
    let cols = GENERAL_LIMBS * s.n_col;
    let mut mat = Vec::with_capacity(s.kappa_1 * cols * CRT71_LEN);
    for r in 0..s.kappa_1 {
        for c in 0..cols {
            mat.extend_from_slice(&params.a_ntt[r][c].0.map(Fp::value));
        }
    }
    let inner = dev.upload_outerlab_crs_raw(s.m_rows, s.n_col, s.kappa_1, &mat)?;
    Ok(GpuOuterLabCrs { inner })
}

fn reduce_tier1_crt(words: &[u64], m_rows: usize, kappa_1: usize) -> Vec<Vec<Ring71Coeff>> {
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

/// Compute Tier-1 `Ring71` row commitments on the GPU using a VRAM-cached [`GpuOuterLabCrs`],
/// bit-identical to [`crate::commit::commit_fp`].
pub fn outerlab_tier1_gpu(
    dev: &dsig_vulkan::Device,
    crs: &GpuOuterLabCrs,
    evals: &[Fp],
) -> Result<Vec<Vec<Ring71Coeff>>, dsig_vulkan::Error> {
    let crt = dev.outerlab_tier1_crt_fp(&crs.inner, evals)?;
    Ok(reduce_tier1_crt(&crt, crs.inner.m_rows, crs.inner.kappa_1))
}

/// End-to-end GPU-accelerated general `Fp61` commitment using a VRAM-cached [`GpuOuterLabCrs`],
/// returning a full [`OuterLab71ProverState`] ready for [`crate::prover::prove_open`].
pub fn commit_fp_gpu(
    dev: &dsig_vulkan::Device,
    crs: &GpuOuterLabCrs,
    params: &OuterLab71Params,
    evals: &[Fp],
    blinder_seed: [u8; 32],
) -> Result<OuterLab71ProverState, dsig_vulkan::Error> {
    if params.shape.leaf_limbs != GENERAL_LIMBS {
        return Err(dsig_vulkan::Error::Shape(
            "general Fp columns need OuterLab71Params::setup (6 leaf limbs)".into(),
        ));
    }
    if evals.len() != params.shape.num_scalars() {
        return Err(dsig_vulkan::Error::Shape(format!(
            "{} evaluations, parameters expect {}",
            evals.len(),
            params.shape.num_scalars()
        )));
    }
    let tier1 = outerlab_tier1_gpu(dev, crs, evals)?;
    Ok(commit_fp_with_tier1(params, evals, tier1, blinder_seed))
}

/// Batched GPU `Ring71Coeff::to_ntt`.
pub fn ring_to_ntt_gpu(
    dev: &dsig_vulkan::Device,
    rings: &[Ring71Coeff],
) -> Result<Vec<Ring71Ntt>, dsig_vulkan::Error> {
    let mut words = Vec::with_capacity(rings.len() * DEG71);
    for r in rings {
        words.extend_from_slice(&r.0.map(Fp::value));
    }
    let out = dev.ring_ntt_words(&words)?;
    Ok(out
        .chunks_exact(CRT71_LEN)
        .map(|c| {
            Ring71Ntt(core::array::from_fn(|i| {
                Fp::from_canonical(c[i]).expect("device CRT output is canonical")
            }))
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commit::commit_fp;
    use crate::params::ColumnKind;
    use crate::prover::prove_open;
    use crate::verifier::verify_open;
    use dsig_field::ext5::Ext5;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    #[test]
    fn vulkan_cpu_ring_ntt_reference_matches_ring71() {
        let mut rng = SplitMix64::new(17);
        let rings: Vec<Ring71Coeff> = (0..8)
            .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())))
            .collect();
        let mut words = Vec::with_capacity(rings.len() * DEG71);
        for r in &rings {
            words.extend_from_slice(&r.0.map(Fp::value));
        }
        let got = dsig_vulkan::cpu::ring_ntt_words(&words).unwrap();
        for (idx, ring) in rings.iter().enumerate() {
            let want = ring.to_ntt().0.map(Fp::value);
            assert_eq!(&got[idx * CRT71_LEN..(idx + 1) * CRT71_LEN], &want);
        }
    }

    #[test]
    fn gpu_commit_fp_matches_cpu_and_verifies_opening() {
        let Ok(dev) = dsig_vulkan::Device::open() else {
            return;
        };
        let params = OuterLab71Params::setup(12, [0x22; 32]).unwrap();
        let crs = upload_crs(&dev, &params).unwrap();
        let mut rng = SplitMix64::new(99);
        let evals: Vec<Fp> = (0..1 << 12).map(|_| rng.fp()).collect();
        let cpu_st = commit_fp(&params, &evals, [0x77; 32]);
        let gpu_st = commit_fp_gpu(&dev, &crs, &params, &evals, [0x77; 32]).unwrap();
        assert_eq!(gpu_st.tier1, cpu_st.tier1);
        assert_eq!(gpu_st.root, cpu_st.root);
        let z: Vec<Ext5> = (0..12).map(|_| rng.ext5()).collect();
        let (val, proof) = prove_open(&params, &gpu_st, &z, &mut Transcript::new(b"gpu-outerlab")).unwrap();
        verify_open(
            &params,
            &gpu_st.root,
            &z,
            val,
            ColumnKind::GeneralFp,
            None,
            &proof,
            &mut Transcript::new(b"gpu-outerlab"),
        )
        .unwrap();
    }
}
