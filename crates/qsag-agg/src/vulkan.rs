//! Canonical field encodings shared by the GPU prover paths.
use super::field::Goldilocks as F;
use crate::zk_hem::v2::{
    field5::Fp5,
    hash::{CanopyHash, CanopyTree},
};
use alloc::vec::Vec;
use qsag_accel::vulkan::{CanopyProfile, PublicVulkanFp5Session, VulkanError, VulkanFp5Session};
use qsag_core::wipe::SecretBuffer;

pub(crate) fn unpack(words: [u64; 5]) -> Fp5 {
    Fp5(words.map(F::from_u64_reduced))
}

pub(crate) fn base_words(values: &[F]) -> SecretBuffer<Vec<[u64; 1]>> {
    SecretBuffer::new(values.iter().map(|x| [x.to_canonical_u64()]).collect())
}
pub(crate) fn ext_words(values: &[Fp5]) -> SecretBuffer<Vec<[u64; 5]>> {
    SecretBuffer::new(
        values
            .iter()
            .map(|x| x.0.map(F::to_canonical_u64))
            .collect(),
    )
}

#[allow(dead_code)]
pub(crate) fn encode_base(
    gpu: &VulkanFp5Session<'_>,
    values: &[F],
    log: usize,
) -> Result<Vec<F>, VulkanError> {
    let words = SecretBuffer::new(gpu.coset_lde(
        &base_words(values),
        1 << log,
        F::NON_RESIDUE.to_canonical_u64(),
    )?);
    Ok(words.iter().map(|x| F::from_u64_reduced(x[0])).collect())
}

#[allow(dead_code)]
pub(crate) fn encode_ext(
    gpu: &VulkanFp5Session<'_>,
    values: &[Fp5],
    log: usize,
    shift: F,
) -> Result<Vec<Fp5>, VulkanError> {
    let words =
        SecretBuffer::new(gpu.coset_lde(&ext_words(values), 1 << log, shift.to_canonical_u64())?);
    Ok(words
        .iter()
        .map(|x| Fp5(x.map(F::from_u64_reduced)))
        .collect())
}

fn heap_to_tree<const N: usize>(
    hasher: impl CanopyHash<N>,
    stage: u8,
    heap: &[[u64; 7]],
) -> CanopyTree<N> {
    const { assert!(N <= 56) };
    let mut nodes = Vec::with_capacity(heap.len());
    for limbs in heap {
        let mut raw = [0u8; 56];
        for (dst, &w) in raw.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
            *dst = w.to_le_bytes();
        }
        let mut node = [0u8; N];
        node.copy_from_slice(&raw[..N]);
        nodes.push(node);
    }
    CanopyTree::from_heap(hasher, stage, nodes)
}

#[allow(dead_code)]
pub(crate) fn tree<const N: usize, const L: usize>(
    gpu: &VulkanFp5Session<'_>,
    hasher: impl CanopyHash<N>,
    profile: CanopyProfile<'_>,
    stage: u8,
    arity: usize,
    code: &[[u64; L]],
) -> Result<CanopyTree<N>, VulkanError> {
    let heap = gpu.canopy(profile, stage, arity, code)?;
    Ok(heap_to_tree(hasher, stage, &heap))
}

/// VRAM-resident base-field `coset_lde -> canopy` returning raw canonical codeword words
/// directly (eliminating both the PCIe codeword re-upload and full-codeword CPU unpack).
pub(crate) fn commit_base_words<const N: usize>(
    gpu: &PublicVulkanFp5Session<'_>,
    hasher: impl CanopyHash<N>,
    values: &[F],
    log: usize,
    profile: CanopyProfile<'_>,
    stage: u8,
    arity: usize,
) -> Result<(Vec<[u64; 1]>, CanopyTree<N>), VulkanError> {
    let coeffs = base_words(values);
    let (code, heap) = gpu.coset_lde_and_canopy(
        &coeffs,
        1 << log,
        F::NON_RESIDUE.to_canonical_u64(),
        profile,
        stage,
        arity,
    )?;
    Ok((code, heap_to_tree(hasher, stage, &heap)))
}

/// VRAM-resident quintic `coset_lde -> canopy` returning raw canonical codeword words
/// directly (eliminating both the PCIe codeword re-upload and full-codeword CPU unpack).
#[allow(clippy::too_many_arguments)]
pub(crate) fn commit_ext_words<const N: usize>(
    gpu: &PublicVulkanFp5Session<'_>,
    hasher: impl CanopyHash<N>,
    values: &[Fp5],
    log: usize,
    shift: F,
    profile: CanopyProfile<'_>,
    stage: u8,
    arity: usize,
) -> Result<(Vec<[u64; 5]>, CanopyTree<N>), VulkanError> {
    let coeffs = ext_words(values);
    let (code, heap) = gpu.coset_lde_and_canopy(
        &coeffs,
        1 << log,
        shift.to_canonical_u64(),
        profile,
        stage,
        arity,
    )?;
    Ok((code, heap_to_tree(hasher, stage, &heap)))
}

/// VRAM-resident quintic `coset_lde -> canopy` with `SecretBuffer` zeroization for zk-Hem v2.
#[allow(clippy::too_many_arguments)]
pub(crate) fn commit_ext<const N: usize>(
    gpu: &VulkanFp5Session<'_>,
    hasher: impl CanopyHash<N>,
    values: &[Fp5],
    log: usize,
    shift: F,
    profile: CanopyProfile<'_>,
    stage: u8,
    arity: usize,
) -> Result<(Vec<Fp5>, CanopyTree<N>), VulkanError> {
    let coeffs = ext_words(values);
    let (words, heap) = gpu.coset_lde_and_canopy(
        &coeffs,
        1 << log,
        shift.to_canonical_u64(),
        profile,
        stage,
        arity,
    )?;
    let words = SecretBuffer::new(words);
    let code = words
        .iter()
        .map(|x| Fp5(x.map(F::from_u64_reduced)))
        .collect();
    Ok((code, heap_to_tree(hasher, stage, &heap)))
}

/// Guard the first codeword while the second dispatch can still fail.
#[allow(dead_code)]
type Stage0Code = (SecretBuffer<Vec<F>>, SecretBuffer<Vec<Fp5>>);
#[allow(dead_code)]
pub(crate) fn encode_stage0(
    gpu: &VulkanFp5Session<'_>,
    coeffs: &[F],
    mask: &[Fp5],
    log: usize,
    step: usize,
) -> Result<Stage0Code, VulkanError> {
    let z = SecretBuffer::new(encode_base(gpu, coeffs, log)?);
    let r = SecretBuffer::new(encode_ext(
        gpu,
        mask,
        log - step,
        F::NON_RESIDUE.pow(1 << step),
    )?);
    Ok((z, r))
}

/// Single-submission VRAM-resident Stage-0 commitment for zk-Hem v2: evaluates both `z_code`
/// and `r_code` and hashes the full Stage-0 Canopy tree without any PCIe codeword round-trip.
type Stage0Commit<const N: usize> = (SecretBuffer<Vec<F>>, SecretBuffer<Vec<Fp5>>, CanopyTree<N>);
#[allow(clippy::too_many_arguments)]
pub(crate) fn commit_stage0<const N: usize>(
    gpu: &VulkanFp5Session<'_>,
    hasher: impl CanopyHash<N>,
    midstate: &[u64; 25],
    turbo: bool,
    coeffs: &[F],
    mask: &[Fp5],
    log: usize,
    step: usize,
    salt_seed: &[u8; 32],
    tree_nonce: &[u8; 32],
) -> Result<Stage0Commit<N>, VulkanError> {
    let word4 = |bytes: &[u8; 32]| {
        core::array::from_fn(|i| u64::from_le_bytes(bytes.as_chunks::<8>().0[i]))
    };
    let z_coeffs = base_words(coeffs);
    let r_coeffs = ext_words(mask);
    let (z_words, r_words, heap) = gpu.coset_lde_stage0_and_canopy(
        &z_coeffs,
        1 << log,
        F::NON_RESIDUE.to_canonical_u64(),
        &r_coeffs,
        F::NON_RESIDUE.pow(1 << step).to_canonical_u64(),
        1 << step,
        midstate,
        turbo,
        word4(salt_seed),
        word4(tree_nonce),
    )?;
    let z_words = SecretBuffer::new(z_words);
    let r_words = SecretBuffer::new(r_words);
    let z_code = SecretBuffer::new(z_words.iter().map(|x| F::from_u64_reduced(x[0])).collect());
    let r_code = SecretBuffer::new(
        r_words
            .iter()
            .map(|x| Fp5(x.map(F::from_u64_reduced)))
            .collect(),
    );
    Ok((z_code, r_code, heap_to_tree(hasher, 0, &heap)))
}
