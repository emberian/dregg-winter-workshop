//! Offline workshop claim replay. There is no trusted slot or nullifier set here.
use dreggference_wire::{
    pool5::pool5_scope,
    pool5_discovery::{TREE_POOL5_L1, V3_FRAME_LEN, v3_envelope},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{Pool5PayWordSettlePublic, pool5_payword_binding},
};
use dsig_solana_wire::{
    keccak::host_keccak256,
    prover::{ProvedSlab, encode_slbc_vk_payload, verify_solana_slab_host},
};

// keccak256 of the raw SLBC of the banked depth-12 PayWord key (Lean
// `PoolBanked.pool5PayWordBanked 12 16`, `pool5_payword_banked_d12_s16.slbc`). The key payload is
// lowered here from those bytes; its digest is the one the claim names.
const PAYWORD_D12_SLBC: [u8; 32] = [
    0x48, 0x0d, 0x65, 0xfb, 0xbd, 0x97, 0x65, 0xf2, 0x4d, 0x42, 0x84, 0x6b, 0x07, 0x8e, 0xd8, 0x8d,
    0x7e, 0xbd, 0xbe, 0x01, 0x90, 0x97, 0xaa, 0x93, 0x74, 0x01, 0x99, 0x59, 0xa5, 0xad, 0x7e, 0x94,
];

fn field<'a>(rest: &mut &'a [u8]) -> Result<&'a [u8], i32> {
    let (len, bytes) = rest.split_first_chunk::<4>().ok_or(-1)?;
    let (value, tail) = bytes
        .split_at_checked(u32::from_le_bytes(*len) as usize)
        .ok_or(-1)?;
    *rest = tail;
    Ok(value)
}

pub(super) fn verify(input: &[u8], slbc: &[u8]) -> Result<(), i32> {
    let (b, mut rest) = input.split_first_chunk::<275>().ok_or(-1)?;
    if b[272..] != [1, 0, 1] {
        return Err(-2);
    }
    let s = Pool5PayWordSettlePublic {
        pool_root: b[..32].try_into().unwrap(),
        pool_scope: b[32..64].try_into().unwrap(),
        nf: b[64..96].try_into().unwrap(),
        payee_proceeds_cm: b[96..128].try_into().unwrap(),
        payer_refund_cm: b[128..160].try_into().unwrap(),
        expiry_slot: u64::from_le_bytes(b[160..168].try_into().unwrap()),
        settle_mode: u64::from_le_bytes(b[168..176].try_into().unwrap()),
        binding: b[176..208].try_into().unwrap(),
    };
    // Check shape at expiry. This cannot establish that expiry has passed.
    if s.pool_scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
        || s.expiry_slot != 500
        || s.check_onchain_invariants(s.expiry_slot).is_err()
        || s.statements_root() != b[240..272]
    {
        return Err(-3);
    }
    let proof = field(&mut rest)?;
    if !(44..=655360).contains(&proof.len()) {
        return Err(-1);
    }
    let first = field(&mut rest)?;
    let hash = if s.payee_proceeds_cm != [0; 32] && s.payer_refund_cm != [0; 32] {
        let second = field(&mut rest)?;
        v3_envelope(first, TREE_POOL5_L1, 0).ok_or(-4)?;
        v3_envelope(second, TREE_POOL5_L1, 1).ok_or(-4)?;
        pool5_joinsplit_memo_hash(&[first, second])
    } else {
        if first.len() != V3_FRAME_LEN - 10
            || &first[..8] != b"DRGDISC2"
            || first[first.len() - 516..first.len() - 512] != 512u32.to_le_bytes()
        {
            return Err(-4);
        }
        pool5_joinsplit_memo_hash(&[first])
    };
    if !rest.is_empty()
        || s.binding
            != pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &s.pool_scope,
                s.expiry_slot,
                s.settle_mode,
                &[79; 32],
                &[80; 32],
                &hash,
            )
    {
        return Err(-4);
    }
    if host_keccak256(slbc) != PAYWORD_D12_SLBC {
        return Err(-5);
    }
    let (vk, vk_digest) = encode_slbc_vk_payload(slbc).map_err(|_| -5)?;
    if b[208..240] != vk_digest {
        return Err(-2);
    }
    let slab = ProvedSlab {
        proof_bytes: proof.to_vec(),
        vk_digest,
        statements_root: b[240..272].try_into().unwrap(),
        batch_count: 1,
        security_tier: 1,
    };
    verify_solana_slab_host(&vk, &slab).map_err(|code| code.max(1) as i32)
}
