// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builders, the native association key, and the prover for the on-chain association check of a
//! `Pool5JoinSplit` ([`dreggference_wire::pool5_association`]).
//!
//! A wallet proves its two association statements (one per JoinSplit input link) as one batch for
//! the `dsig_solana_sbf` verifier with [`prove_pool5_association_sbf`]. The relay stages that
//! proof like any other and sends [`ix_verify_pool5_association`] in the transaction of the
//! JoinSplit's `EXECUTE_POOL5_JOINSPLIT`. The roots it names must be in the publisher's account,
//! written by [`ix_publish_pool5_association_roots`].

use std::sync::OnceLock;

use dreggference_wire::pool5_association::{
    accounts as acc, association_public_words, association_statements_root, encode_publish,
    poi_sbf_vk_admitted, VerifyAssociationArgs, SEED_POOL5_ASSOCIATION,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{
    encode_slbc_vk_payload_for_sbf, extend_slbc_witness, prove_solana_slab_batch_for_sbf,
    verify_solana_slab_host_min_tier, ProvedSlab,
};
use panzk_zkvm::pool5_joinsplit_poi::{
    PoiMode, Pool5PoiWitness, POOL5_POI_D12_SLBC, POOL5_POI_D2_SLBC, POOL5_POI_D6_SLBC,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

/// `[SEED_POOL5_ASSOCIATION, pool_id, publisher]`.
pub fn pool5_association_pda(program: &Address, pool_id: &[u8; 32], publisher: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL5_ASSOCIATION, pool_id, publisher.as_ref()], program)
}

/// `PUBLISH_POOL5_ASSOCIATION_ROOTS` (`120`): `[publisher (signer, w), pool5, roots (w), system]`.
pub fn ix_publish_pool5_association_roots(
    program: &Address,
    publisher: &Address,
    pool5: &Address,
    pool_id: &[u8; 32],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
) -> Instruction {
    let roots = pool5_association_pda(program, pool_id, publisher).0;
    let mut accounts = vec![AccountMeta::new(Address::default(), false); acc::PUBLISH_LEN];
    accounts[acc::PUBLISH_PUBLISHER] = AccountMeta::new(*publisher, true);
    accounts[acc::PUBLISH_POOL5] = AccountMeta::new_readonly(*pool5, false);
    accounts[acc::PUBLISH_ROOTS] = AccountMeta::new(roots, false);
    accounts[acc::PUBLISH_SYSTEM] = AccountMeta::new_readonly(system_program::ID, false);
    Instruction { program_id: *program, accounts, data: encode_publish(clean_root, bad_gap_root).to_vec() }
}

/// `VERIFY_POOL5_ASSOCIATION` (`121`): `[writer (signer, w), zk_stage (w), pool5, roots,
/// zk_verifier, instructions sysvar]`. Send it in the transaction of the `EXECUTE_POOL5_JOINSPLIT`
/// whose links `args.links` are.
#[allow(clippy::too_many_arguments)]
pub fn ix_verify_pool5_association(
    program: &Address,
    writer: &Address,
    zk_stage: &Address,
    pool5: &Address,
    roots: &Address,
    verifier: &Address,
    args: &VerifyAssociationArgs,
) -> Instruction {
    let mut accounts = vec![AccountMeta::new(Address::default(), false); acc::VERIFY_LEN];
    accounts[acc::VERIFY_WRITER] = AccountMeta::new(*writer, true);
    accounts[acc::VERIFY_ZK_STAGE] = AccountMeta::new(*zk_stage, false);
    accounts[acc::VERIFY_POOL5] = AccountMeta::new_readonly(*pool5, false);
    accounts[acc::VERIFY_ROOTS] = AccountMeta::new_readonly(*roots, false);
    accounts[acc::VERIFY_ZK_VERIFIER] = AccountMeta::new_readonly(*verifier, false);
    accounts[acc::VERIFY_INSTRUCTIONS] = AccountMeta::new_readonly(crate::instructions_sysvar_address(), false);
    Instruction { program_id: *program, accounts, data: args.encode().to_vec() }
}

type CachedVk = OnceLock<(Vec<u8>, [u8; 32])>;
static POI_SBF_VK: [CachedVk; 3] = [CachedVk::new(), CachedVk::new(), CachedVk::new()];

/// The association circuit at `depth` (2, 6 or 12) lowered for the `dsig_solana_sbf` verifier:
/// `(vk_payload, native digest)`. The digest is one of
/// [`dreggference_wire::pool5_association::POOL5_POI_SBF_VK_DIGESTS`].
pub fn pool5_association_sbf_vk(depth: usize) -> Option<(&'static [u8], [u8; 32])> {
    let (slot, slbc) = match depth {
        2 => (0, POOL5_POI_D2_SLBC),
        6 => (1, POOL5_POI_D6_SLBC),
        12 => (2, POOL5_POI_D12_SLBC),
        _ => return None,
    };
    let (payload, digest) = POI_SBF_VK[slot].get_or_init(|| {
        encode_slbc_vk_payload_for_sbf(slbc).expect("the Lean association circuit lowers for the SBF verifier")
    });
    Some((payload.as_slice(), *digest))
}

/// Prove the two association statements of one JoinSplit, input 0 then input 1, as a batch for the
/// SBF verifier. Both witnesses must be mode `Both` for the same depth, scope and roots; the
/// receipt's statements root is [`association_statements_root`] of their links.
pub fn prove_pool5_association_sbf(
    witnesses: [&Pool5PoiWitness; 2],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<ProvedSlab, String> {
    let [w0, w1] = witnesses;
    if w0.mode != PoiMode::Both
        || w1.mode != PoiMode::Both
        || (w0.depth, w0.pool_scope, w0.clean_assoc_root, w0.bad_gap_root)
            != (w1.depth, w1.pool_scope, w1.clean_assoc_root, w1.bad_gap_root)
    {
        return Err("both association witnesses must be mode Both for one depth, scope and root pair".into());
    }
    if *entropy == [0u8; 32] {
        return Err("association proving needs nonzero entropy".into());
    }
    let (vk, _) = pool5_association_sbf_vk(w0.depth).ok_or("no association circuit at this depth")?;
    let slbc = match w0.depth {
        2 => POOL5_POI_D2_SLBC,
        6 => POOL5_POI_D6_SLBC,
        _ => POOL5_POI_D12_SLBC,
    };
    let mut traces = Vec::with_capacity(2);
    let mut words = Vec::with_capacity(2);
    for w in [w0, w1] {
        let (stmt, lean) = w.build_statement_and_trace().map_err(|e| format!("association witness: {e:?}"))?;
        traces.push(extend_slbc_witness(slbc, &lean).map_err(|e| format!("association trace: {e:?}"))?);
        words.push(
            stmt.public_words().iter().enumerate().map(|(i, &v)| (i as u16, v)).collect::<Vec<_>>(),
        );
    }
    let trace_refs: Vec<&[u64]> = traces.iter().map(Vec::as_slice).collect();
    let word_refs: Vec<&[(u16, u64)]> = words.iter().map(Vec::as_slice).collect();
    Ok(prove_solana_slab_batch_for_sbf(vk, &trace_refs, &word_refs, tier, entropy))
}

/// What the program checks of an association receipt, on the host: an admitted key, two members,
/// the statements root of `(pool_scope, links, roots)`, and the proof at `min_tier` or above.
pub fn verify_pool5_association_sbf(
    depth: usize,
    pool_scope: &[u8; 32],
    links: &[[u8; 32]; 2],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
    min_tier: SolanaSecurityTier,
    proved: &ProvedSlab,
) -> Result<(), String> {
    let (vk, digest) = pool5_association_sbf_vk(depth).ok_or("no association circuit at this depth")?;
    if !poi_sbf_vk_admitted(&digest) || proved.vk_digest != digest || proved.batch_count != 2 {
        return Err("association receipt is not a two-member batch under the admitted key".into());
    }
    if proved.statements_root != association_statements_root(pool_scope, links, clean_root, bad_gap_root) {
        return Err("association receipt names another scope, link or root pair".into());
    }
    verify_solana_slab_host_min_tier(vk, proved, min_tier)
        .map(|_| ())
        .map_err(|e| format!("association proof refused by the verifier (code {e})"))
}

/// The public words the circuit publishes for one link, as the program rebuilds them.
pub fn association_words(
    pool_scope: &[u8; 32],
    link: &[u8; 32],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
) -> [u64; dreggference_wire::pool5_joinsplit::POOL5_POI_PUB_WORDS] {
    association_public_words(pool_scope, link, clean_root, bad_gap_root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_association::POOL5_POI_SBF_VK_DIGESTS;
    use panzk_zkvm::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree, Pool5PoiPublic};

    #[test]
    fn pinned_association_keys_are_the_lowered_lean_circuits() {
        for (depth, pinned) in POOL5_POI_SBF_VK_DIGESTS {
            let (_, digest) = pool5_association_sbf_vk(depth).unwrap();
            assert_eq!(digest, pinned, "depth {depth}: lowered digest {}", hex::encode(digest));
        }
    }

    #[test]
    fn program_statement_words_are_the_circuit_public_words() {
        let stmt = Pool5PoiPublic {
            pool_scope: [3; 32],
            bus_schema: dreggference_wire::pool5_joinsplit::POOL5_POI_BUS_SCHEMA_V1,
            poi_link_commit: [4; 32],
            clean_assoc_root: [5; 32],
            bad_gap_root: [6; 32],
            mode: PoiMode::Both,
        };
        assert_eq!(association_words(&[3; 32], &[4; 32], &[5; 32], &[6; 32]), stmt.public_words());
    }

    #[test]
    fn association_batch_proves_and_verifies_for_its_links_only() {
        let depth = 6;
        let clean = CleanAssociationTree::new(depth).unwrap().root();
        let bad = BadDepositGapTree::new(depth).unwrap().root();
        let scope = [0x5c; 32];
        let wit = |salt: u8| {
            Pool5PoiWitness::dummy_for_joinsplit(depth, scope, clean, bad, PoiMode::Both, [salt; 32], 0, [salt; 32])
        };
        let (w0, w1) = (wit(1), wit(2));
        let links = [w0.build_statement_and_trace().unwrap().0.poi_link_commit,
            w1.build_statement_and_trace().unwrap().0.poi_link_commit];
        let tier = SolanaSecurityTier::Everyday80;
        let proved = prove_pool5_association_sbf([&w0, &w1], tier, &[7; 32]).unwrap();
        verify_pool5_association_sbf(depth, &scope, &links, &clean, &bad, tier, &proved).unwrap();
        let swapped = [links[1], links[0]];
        assert!(verify_pool5_association_sbf(depth, &scope, &swapped, &clean, &bad, tier, &proved).is_err());
        assert!(verify_pool5_association_sbf(depth, &[0x5d; 32], &links, &clean, &bad, tier, &proved).is_err());
    }
}
