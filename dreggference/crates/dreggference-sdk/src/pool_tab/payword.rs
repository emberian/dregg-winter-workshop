//! D12 PayWord prover matching the Solana frozen-key transcript.
use dreggference_wire::{pool5::POOL5_QUAD_DEPTH, pool5_payword::*};
use dsig_solana_wire::{pcs::SolanaSecurityTier, prover::ProvedSlab};
/// Pool and receipt pin for the actual OP_FREEZE_VK program. The D12
/// payload is too large for the monolithic host transcript digest.
pub fn sbf_key_digest() -> [u8; 32] {
    use dsig_solana_wire::keccak::{sbf_vk_digest, HostKeccak256};
    static PIN: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new();
    *PIN.get_or_init(|| sbf_vk_digest(&HostKeccak256, &pool5_payword_d12_vk().0))
}

pub fn prove_sbf(
    w: &Pool5PayWordSettleWitness,
    tier: SolanaSecurityTier,
) -> Result<(Pool5PayWordSettlePublic, ProvedSlab), Pool5PayWordError> {
    if w.depth != POOL5_QUAD_DEPTH
        || w.max_steps != POOL5_PAYWORD_DEFAULT_MAX_STEPS
        || !matches!(
            tier,
            SolanaSecurityTier::Everyday80 | SolanaSecurityTier::Standard128
        )
    {
        return Err(Pool5PayWordError::InvalidTerms);
    }
    let (p, trace) = synthesize_pool5_payword_witness(w)?;
    let words: Vec<_> = p
        .public_words()
        .into_iter()
        .enumerate()
        .map(|(i, v)| (i as u16, v))
        .collect();
    let seed = crate::dreggfi_router::draw_os_bytes::<32>()
        .map_err(|_| Pool5PayWordError::VerificationFailed)?;
    let (vk, _) = pool5_payword_d12_vk();
    let proof = dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf(
        vk,
        &[&trace],
        &[&words],
        tier,
        &seed,
    );
    if proof.vk_digest != sbf_key_digest() || proof.statements_root != p.statements_root() {
        return Err(Pool5PayWordError::VerificationFailed);
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, &proof, tier)
        .map_err(|_| Pool5PayWordError::VerificationFailed)?;
    Ok((p, proof))
}
