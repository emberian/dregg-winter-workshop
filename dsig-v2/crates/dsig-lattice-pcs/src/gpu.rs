//! Optional Vulkan GPU backend for `dsig-lattice-pcs` (`--features vulkan`).
//!
//! Caches the `Ring71` OuterLab71 tier-1 Ajtai CRS (`A_ntt`) in VRAM via [`GpuOuterLabCrs`] and runs
//! the tier-1 leaf commitment on the GPU via `dsig-vulkan`, returning a standard
//! [`OuterLab71ProverState`]:
//!
//! * general `Fp` columns ([`commit_fp_gpu`], parameters of [`OuterLab71Params::setup`]): balanced
//!   base-`2^11` decomposition into six limbs, 144-slot CRT NTT, Ajtai accumulate, equal to
//!   [`crate::commit::commit_fp`];
//! * packed `{0, 1}` columns ([`commit_bits_packed_gpu`], parameters of
//!   [`OuterLab71Params::setup_norm1`]): each 64-bit word is one leaf ring, transformed and
//!   accumulated against the one-limb `A` (a sixth of the general matrix), equal to
//!   [`crate::commit::commit_bits_packed`].

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_vulkan::ring::GpuCrs;

use crate::commit::{OuterLab71ProverState, commit_bits_packed_with_tier1, commit_fp_with_tier1};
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

/// Upload `params.a_ntt` to VRAM once as a reusable [`GpuOuterLabCrs`]: six leaf limbs a column
/// for [`OuterLab71Params::setup`], one for [`OuterLab71Params::setup_norm1`].
pub fn upload_crs(dev: &dsig_vulkan::Device, params: &OuterLab71Params) -> Result<GpuOuterLabCrs, dsig_vulkan::Error> {
    let s = params.shape;
    let cols = s.leaf_limbs * s.n_col;
    let mut mat = Vec::with_capacity(s.kappa_1 * cols * CRT71_LEN);
    for r in 0..s.kappa_1 {
        for c in 0..cols {
            mat.extend_from_slice(&params.a_ntt[r][c].0.map(Fp::value));
        }
    }
    let inner = dev.upload_outerlab_crs_raw(s.m_rows, s.n_col, s.kappa_1, s.leaf_limbs, &mat)?;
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
    if crs.inner.leaf_limbs != GENERAL_LIMBS
        || crs.inner.m_rows != params.shape.m_rows
        || crs.inner.n_col != params.shape.n_col
        || crs.inner.kappa_1 != params.shape.kappa_1
    {
        return Err(dsig_vulkan::Error::Shape("the GPU CRS was uploaded from other parameters".into()));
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

/// Tier-1 `Ring71` row commitments of a packed bit column on the GPU, equal to those of
/// [`crate::commit::commit_bits_packed`].
pub fn outerlab_tier1_bits_gpu(
    dev: &dsig_vulkan::Device,
    crs: &GpuOuterLabCrs,
    words: &[u64],
) -> Result<Vec<Vec<Ring71Coeff>>, dsig_vulkan::Error> {
    let crt = dev.outerlab_tier1_crt_bits(&crs.inner, words)?;
    Ok(reduce_tier1_crt(&crt, crs.inner.m_rows, crs.inner.kappa_1))
}

/// [`crate::commit::commit_bits_packed`] with its tier-1 on the GPU (a one-limb
/// [`GpuOuterLabCrs`] of the same parameters), returning the same [`OuterLab71ProverState`].
pub fn commit_bits_packed_gpu(
    dev: &dsig_vulkan::Device,
    crs: &GpuOuterLabCrs,
    params: &OuterLab71Params,
    words: &[u64],
    blinder_seed: [u8; 32],
) -> Result<OuterLab71ProverState, dsig_vulkan::Error> {
    let s = params.shape;
    if s.leaf_limbs != 1 || s.mask_counts != 0 {
        return Err(dsig_vulkan::Error::Shape(
            "packed bit columns need OuterLab71Params::setup_norm1 (one leaf limb, no bridge mask)".into(),
        ));
    }
    if crs.inner.leaf_limbs != 1 || crs.inner.m_rows != s.m_rows || crs.inner.n_col != s.n_col || crs.inner.kappa_1 != s.kappa_1 {
        return Err(dsig_vulkan::Error::Shape("the GPU CRS was uploaded from other parameters".into()));
    }
    if words.len() != s.num_rings() {
        return Err(dsig_vulkan::Error::Shape(format!("{} bit words, parameters expect {}", words.len(), s.num_rings())));
    }
    let tier1 = outerlab_tier1_bits_gpu(dev, crs, words)?;
    Ok(commit_bits_packed_with_tier1(params, words, tier1, blinder_seed))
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
    use crate::ring71::SecurityTier;
    use crate::verifier::verify_open;
    use dsig_field::ext5::Ext5;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    /// The Vulkan device, or `None` (the test returns) when there is none; with
    /// `DSIG_VULKAN_REQUIRE_GPU=1` a missing device fails the test instead.
    pub(crate) fn device(test: &str) -> Option<dsig_vulkan::Device> {
        match dsig_vulkan::Device::open() {
            Ok(dev) => Some(dev),
            Err(e) => {
                assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: GPU required but unavailable: {e}");
                eprintln!("{test}: skipped, no Vulkan device ({e})");
                None
            }
        }
    }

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
        let Some(dev) = device("gpu_commit_fp_matches_cpu_and_verifies_opening") else {
            return;
        };
        let params = OuterLab71Params::setup_for_tier(12, SecurityTier::Everyday80, [0x22; 32]).unwrap();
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

    /// Past one dispatch's 65,535 workgroups (`2^22` general scalars are 65,536 leaf rings, and
    /// a batch of 65,537 rings): the striding kernels still match the CPU.
    #[test]
    fn gpu_ring_kernels_stride_past_one_dispatch() {
        let Some(dev) = device("gpu_ring_kernels_stride_past_one_dispatch") else {
            return;
        };
        let mut rng = SplitMix64::new(101);
        let rings: Vec<Ring71Coeff> = (0..65_537).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp()))).collect();
        let got = ring_to_ntt_gpu(&dev, &rings).unwrap();
        let want = par::map_range(rings.len(), 256, |i| rings[i].to_ntt());
        assert!(got == want, "ring NTT past 65,535 groups");
        let params = OuterLab71Params::setup_for_tier(22, SecurityTier::Everyday80, [0x23; 32]).unwrap();
        let crs = upload_crs(&dev, &params).unwrap();
        let evals: Vec<Fp> = (0..1 << 22).map(|_| rng.fp()).collect();
        let gpu_st = commit_fp_gpu(&dev, &crs, &params, &evals, [0x78; 32]).unwrap();
        assert_eq!(gpu_st.tier1, commit_fp(&params, &evals, [0x78; 32]).tier1, "general tier-1 at 2^22");
    }

    /// The GPU bit commitment equals `commit_bits_packed` (tier-1 rows and root) from `2^12` to
    /// `2^22` (65,536 words, past one dispatch's 65,535 workgroups), on random, empty, full and
    /// single-bit columns; the state opens and verifies; a general-column CRS is refused for bits
    /// and the other way.
    #[test]
    fn gpu_commit_bits_packed_matches_cpu_and_verifies_opening() {
        use crate::commit::commit_bits_packed;
        let Some(dev) = device("gpu_commit_bits_packed_matches_cpu_and_verifies_opening") else {
            return;
        };
        let mut rng = SplitMix64::new(5);
        for nv in [12usize, 13, 14, 16, 18, 20, 22] {
            let params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [0x31; 32]).unwrap();
            let crs = upload_crs(&dev, &params).unwrap();
            let n_words = params.shape.num_rings();
            let mut single = vec![0u64; n_words];
            single[n_words / 3] = 1 << 63;
            let columns = [
                (0..n_words).map(|_| rng.next_u64()).collect::<Vec<_>>(),
                vec![0u64; n_words],
                vec![u64::MAX; n_words],
                single,
            ];
            for words in &columns {
                let cpu = commit_bits_packed(&params, words, [0x41; 32]);
                let gpu = commit_bits_packed_gpu(&dev, &crs, &params, words, [0x41; 32]).unwrap();
                assert_eq!(gpu.tier1, cpu.tier1, "tier-1 at 2^{nv}");
                assert_eq!(gpu.root, cpu.root, "root at 2^{nv}");
                assert_eq!(gpu.leaf_limbs, cpu.leaf_limbs);
                assert_eq!(gpu.evals, cpu.evals);
                assert_eq!(gpu.packed, cpu.packed);
            }
            if nv == 14 {
                let st = commit_bits_packed_gpu(&dev, &crs, &params, &columns[0], [0x42; 32]).unwrap();
                let z: Vec<Ext5> = (0..nv).map(|_| rng.ext5()).collect();
                let (val, proof) = prove_open(&params, &st, &z, &mut Transcript::new(b"gpu-bits")).unwrap();
                verify_open(&params, &st.root, &z, val, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"gpu-bits"))
                    .unwrap();
                let general = OuterLab71Params::setup_for_tier(nv, SecurityTier::Everyday80, [0x31; 32]).unwrap();
                let general_crs = upload_crs(&dev, &general).unwrap();
                assert!(commit_bits_packed_gpu(&dev, &general_crs, &params, &columns[0], [0x42; 32]).is_err());
                let evals: Vec<Fp> = (0..1usize << nv).map(|_| rng.fp()).collect();
                assert!(commit_fp_gpu(&dev, &crs, &general, &evals, [0x42; 32]).is_err());
                assert!(dev.outerlab_tier1_crt_bits(&general_crs.inner, &columns[0]).is_err());
            }
        }
    }
}
