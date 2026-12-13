//! Zero-alloc `#![no_std]` Solana SBF adapters for `TTRP-PikkuFold` (`PKF1`/`PKA1`) and
//! `Ring71 OuterLab` (`OLB1`, `SLBZ` v2 core), emitting canonical `80 B` `PQVERF02` receipts
//! compatible with `DRGPOOL5`, `CoReceiptFill`, `ZkSpineVault`, and `PQMMRA02`.

use dsig_lattice_pcs::outer_lab_nostd::{
    OLAB_STATE_BYTES, OLB_PLAN_BYTES_MAX, OlabError, OlabRoundPlanPod,
    encode_plan_transcript_bytes, olab_lane_tail_bytes,
};
#[cfg(target_os = "solana")]
use dsig_lattice_pcs::pikkufold::Hash32;
use dsig_lattice_pcs::pikkufold::{
    PIKKUFOLD_SCRATCH_BYTES, PikkuFoldError, PikkuFoldParams,
};
use dsig_lattice_pcs::ring71::{Ring71Coeff, SecurityTier};

use crate::keccak::{Digest, Keccak256Oracle};
use crate::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
use crate::wire::*;

/// Payload offset inside a `STAGE_KIND_PIKKUFOLD` `StageBuffer`:
/// `[0..168]` fixed header + `[168..STAGE_PKF_PAYLOAD_OFF]` `PikkuFoldScratch` (`17,248 B`).
pub const STAGE_PKF_PAYLOAD_OFF: usize = STAGE_STATE_OFF + PIKKUFOLD_SCRATCH_BYTES;

/// Payload offset inside a `STAGE_KIND_OUTERLAB` `StageBuffer`:
/// `[0..168]` fixed header + `[168..STAGE_OLAB_PAYLOAD_OFF]` `OlabState`.
pub const STAGE_OLAB_PAYLOAD_OFF: usize = STAGE_STATE_OFF + OLAB_STATE_BYTES;

/// Maximum `OLB1` proof payload length accepted on-chain (`256 KiB`).
pub const MAX_OLAB_PROOF_BYTES: usize = 262_144;

/// Maximum `Ring71Ntt` lane elements allocated in an `OuterLab` `StageBuffer` scratch tail
/// (`8,192 * 1,152 B = 9.43 MiB`, safely under Solana's `10 MiB` PDA limit).
pub const MAX_OLAB_LANE_RINGS: usize = 8_192;

const _: () = {
    assert!(STAGE_PKF_PAYLOAD_OFF % 8 == 0);
    assert!(STAGE_OLAB_PAYLOAD_OFF % 8 == 0);
};

/// Map Solana wire security tier (`1` = `Everyday80`, `2` = `Standard128`) to lattice `SecurityTier`.
#[inline]
pub const fn solana_tier_to_lattice(tier: u8) -> Option<SecurityTier> {
    match tier {
        TIER_EVERYDAY80 => Some(SecurityTier::Everyday80),
        TIER_STANDARD128 => Some(SecurityTier::Standard128),
        _ => None,
    }
}

/// Map lattice `SecurityTier` to Solana wire security tier (`1` = `Everyday80`, `2` = `Standard128`).
#[inline]
pub const fn lattice_tier_to_solana(tier: SecurityTier) -> u8 {
    match tier {
        SecurityTier::Everyday80 => TIER_EVERYDAY80,
        SecurityTier::Standard128 => TIER_STANDARD128,
    }
}

/// 8-byte aligned offset of the `Ring71Ntt` lane scratch tail inside a `STAGE_KIND_OUTERLAB` stage.
#[inline]
pub const fn olab_lane_offset(proof_len: usize) -> usize {
    let raw = STAGE_OLAB_PAYLOAD_OFF + proof_len;
    (raw + 7) & !7
}

/// Exact `STAGE_TAIL_LEN` (alignment padding + `Ring71Ntt` lane bytes) for an `OuterLab` stage.
#[inline]
pub const fn olab_stage_tail_len(proof_len: usize, max_lane_rings: usize) -> usize {
    let pad = olab_lane_offset(proof_len) - (STAGE_OLAB_PAYLOAD_OFF + proof_len);
    pad + olab_lane_tail_bytes(max_lane_rings)
}

/// Exact `payload_off` inside `StageBuffer` for `(stage_kind, tier)`.
#[inline]
pub const fn stage_payload_off_for_kind_and_tier(kind: u8, tier: u8) -> Option<usize> {
    match kind {
        STAGE_KIND_SLAB => stage_payload_off_for_tier(tier),
        STAGE_KIND_PIKKUFOLD => match tier {
            TIER_EVERYDAY80 | TIER_STANDARD128 => Some(STAGE_PKF_PAYLOAD_OFF),
            _ => None,
        },
        STAGE_KIND_OUTERLAB => match tier {
            TIER_EVERYDAY80 | TIER_STANDARD128 => Some(STAGE_OLAB_PAYLOAD_OFF),
            _ => None,
        },
        _ => None,
    }
}

/// Domain-separated canonical `vk_digest` pinning a `TTRP-PikkuFold` `PKA1` accumulator PDA,
/// its `crs_seed`, and its exact `(tier, proj_mode, v_rings, kappa, g_groups, n_trace, t_max, b_fresh)`.
#[inline(never)]
pub fn pkf_vk_digest<K: Keccak256Oracle>(
    keccak: &K,
    pka_address: &[u8; 32],
    crs_seed: &[u8; 32],
    params: &PikkuFoldParams,
) -> Digest {
    let desc = params.descriptor_bytes();
    keccak.keccak256_slices(&[b"PQPKF1/VK/v1", pka_address, crs_seed, &desc])
}

/// Domain-separated canonical `statements_root` committing to the verified post-fold `PKA1`
/// accumulator state (`epoch_after`, `b_acc_after`, `cm_acc_digest`, `u_acc_digest`, `bps2_bind`).
#[inline(never)]
pub fn pkf_statements_root<K: Keccak256Oracle>(
    keccak: &K,
    epoch_after: u32,
    b_acc_after: u64,
    cm_acc_digest: &[u8; 32],
    u_acc_digest: &[u8; 32],
    bps2_bind_digest: &[u8; 32],
) -> Digest {
    let ep_b = epoch_after.to_le_bytes();
    let ba_b = b_acc_after.to_le_bytes();
    keccak.keccak256_slices(&[
        b"PQPKF1/STMT/v1",
        &ep_b,
        &ba_b,
        cm_acc_digest,
        u_acc_digest,
        bps2_bind_digest,
    ])
}

/// Domain-separated canonical `vk_digest` pinning a `Ring71 OuterLab` (`OLB1`) plan, tier,
/// `crs_seed`, and `lane_seed`.
#[inline(never)]
pub fn olab_vk_digest<K: Keccak256Oracle>(
    keccak: &K,
    tier: SecurityTier,
    n0: usize,
    in_bound_sq: u128,
    rounds: &[OlabRoundPlanPod],
    crs_seed: &[u8; 32],
    lane_seed: &[u8; 32],
) -> Digest {
    let mut plan_buf = [0u8; OLB_PLAN_BYTES_MAX];
    let plen = encode_plan_transcript_bytes(tier, n0, in_bound_sq, rounds, &mut plan_buf);
    let tier_tag = [lattice_tier_to_solana(tier)];
    keccak.keccak256_slices(&[b"PQOLB1/VK/v1", &tier_tag, &plan_buf[..plen], crs_seed, lane_seed])
}

/// Domain-separated canonical `statements_root` committing to `(statement_digest, rhs)` of a
/// verified `Ring71 OuterLab` (`OLB1`) proof.
#[inline(never)]
pub fn olab_statements_root<K: Keccak256Oracle>(
    keccak: &K,
    statement_digest: &[u8; 32],
    rhs: &Ring71Coeff,
) -> Digest {
    let rhs_b = rhs.to_wire_bytes();
    keccak.keccak256_slices(&[b"PQOLB1/STMT/v1", statement_digest, &rhs_b])
}

/// Map `PikkuFoldError` onto canonical `dsig-solana-sbf` custom error codes.
#[inline]
pub const fn map_pkf_err(e: PikkuFoldError) -> u32 {
    match e {
        PikkuFoldError::AccountTooSmall | PikkuFoldError::CorruptState => ERR_INVALID_VK,
        PikkuFoldError::InvalidParams
        | PikkuFoldError::InvalidProof
        | PikkuFoldError::NonCanonicalField => ERR_PROOF_FORMAT,
        PikkuFoldError::CmFreshDigestMismatch
        | PikkuFoldError::EpochMismatch
        | PikkuFoldError::EpochCapExceeded
        | PikkuFoldError::DeciderDigestMismatch => ERR_PUBLIC_IO_MISMATCH,
        PikkuFoldError::JlNormExceeded | PikkuFoldError::ChallengeOpNormExceeded => {
            ERR_FINAL_POLY_FAILED
        }
        PikkuFoldError::TraceConstantMismatch | PikkuFoldError::SumcheckBoundaryMismatch => {
            ERR_OUTER_SUMCHECK
        }
    }
}

/// Map `OlabError` onto canonical `dsig-solana-sbf` custom error codes.
#[inline]
pub const fn map_olab_err(e: OlabError) -> u32 {
    match e {
        OlabError::TierDowngrade => ERR_TIER_DOWNGRADE,
        OlabError::Shape | OlabError::NonCanonicalField | OlabError::ScratchTooSmall => {
            ERR_PROOF_FORMAT
        }
        OlabError::JlProjectionBound | OlabError::JlTraceMismatch => ERR_OUTER_SUMCHECK,
        OlabError::FinalL2Bound | OlabError::LinearLane => ERR_FINAL_POLY_FAILED,
        OlabError::AjtaiCommitment => ERR_MERKLE_FAILED,
    }
}

/// Native Solana `sol_sha256` syscall implementation of [`Hash32`] for `TTRP-PikkuFold` on SBF
/// (~100 CU per call vs software SHA-256).
#[cfg(target_os = "solana")]
pub struct SolSha256;

#[cfg(target_os = "solana")]
#[derive(Clone, Copy)]
#[repr(C)]
struct SolShaSlice {
    ptr: *const u8,
    len: u64,
}

#[cfg(target_os = "solana")]
impl Hash32 for SolSha256 {
    #[inline(never)]
    fn hash_slices(slices: &[&[u8]]) -> [u8; 32] {
        const MAX_SLICES: usize = 8;
        assert!(slices.len() <= MAX_SLICES);
        let mut descs = [SolShaSlice { ptr: core::ptr::null(), len: 0 }; MAX_SLICES];
        let mut i = 0usize;
        while i < slices.len() {
            descs[i] = SolShaSlice { ptr: slices[i].as_ptr(), len: slices[i].len() as u64 };
            i += 1;
        }
        let mut out = core::mem::MaybeUninit::<[u8; 32]>::uninit();
        // SAFETY: `descs[..slices.len()]` holds valid `VmSlice<u8>` descriptors and `out` is 32 bytes.
        unsafe {
            pinocchio::syscalls::sol_sha256(
                descs.as_ptr().cast::<u8>(),
                slices.len() as u64,
                out.as_mut_ptr().cast::<u8>(),
            );
            out.assume_init()
        }
    }
}

/// Encode `[cm_fresh_packed || bps2_bind_digest (32 B) || pkf1_proof]` for `OP_INIT_PKF_STAGE`.
#[cfg(feature = "std")]
pub fn encode_pkf_stage_payload(
    cm_fresh_packed: &[u8],
    bps2_bind_digest: &[u8; 32],
    pkf1_proof: &[u8],
) -> alloc::vec::Vec<u8> {
    let mut out = alloc::vec::Vec::with_capacity(cm_fresh_packed.len() + 32 + pkf1_proof.len());
    out.extend_from_slice(cm_fresh_packed);
    out.extend_from_slice(bps2_bind_digest);
    out.extend_from_slice(pkf1_proof);
    out
}

/// Extract `(vk_digest, statements_root, solana_tier, max_lane_rings)` from a canonical `OLB1`
/// proof payload for `OP_INIT_OLAB_STAGE`.
#[cfg(feature = "std")]
pub fn olab_stage_meta_from_payload(
    olb1: &[u8],
) -> Result<(Digest, Digest, u8, usize), OlabError> {
    use crate::keccak::HostKeccak256;
    let (hdr, _) = dsig_lattice_pcs::outer_lab_nostd::parse_olb_header(olb1)?;
    let vk_d = olab_vk_digest(
        &HostKeccak256,
        hdr.tier,
        hdr.n0,
        hdr.in_bound_sq,
        &hdr.rounds[..hdr.num_rounds],
        &hdr.crs_seed,
        &hdr.lane_seed,
    );
    let st_r = olab_statements_root(&HostKeccak256, &hdr.statement_digest, &hdr.rhs);
    Ok((vk_d, st_r, lattice_tier_to_solana(hdr.tier), hdr.max_lane_rings))
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use dsig_lattice_pcs::outer_lab::{OuterLabPlan, prove_outer_lab_seeded};
    use dsig_lattice_pcs::ring71::Ring71Coeff;

    #[test]
    fn olab_stage_meta_handles_four_round_standard128_plan() {
        let n0 = 256usize;
        let spec = [
            (4usize, true, true, 16u32),
            (4, true, true, 16),
            (4, true, false, 16),
            (2, false, false, 0),
        ];
        let witness = alloc::vec![Ring71Coeff::from_signed(&[1i64; 70]); n0];
        let plan = OuterLabPlan::from_schedule_for_tier(
            n0,
            (n0 * 70) as u128,
            &spec,
            SecurityTier::Standard128,
        )
        .expect("4-round Standard128 plan");
        let (_, _, olb1) = prove_outer_lab_seeded(
            &plan,
            [0x11; 32],
            [0x22; 32],
            [0x33; 32],
            witness,
        )
        .expect("4-round proof");
        let (vk_d, st_r, sol_tier, max_lanes) =
            olab_stage_meta_from_payload(&olb1).expect("4-round stage meta");
        assert_ne!(vk_d, [0u8; 32]);
        assert_ne!(st_r, [0u8; 32]);
        assert_eq!(sol_tier, TIER_STANDARD128);
        assert!(max_lanes > 0);
    }
}
