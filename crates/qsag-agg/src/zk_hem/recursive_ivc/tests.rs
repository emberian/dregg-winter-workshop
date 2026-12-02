use super::*;
use crate::zk_hem::multisig::MultisigParams;
use crate::zk_hem::relation::{ConstraintSystem, Lc};

fn bitmap(indices: &[usize]) -> [u8; IVC_BITMAP_BYTES] {
    let mut bitmap = [0; IVC_BITMAP_BYTES];
    for &i in indices {
        bitmap[i / 8] |= 1 << (i % 8);
    }
    bitmap
}

#[test]
fn poseidon2_gl24_permutation_matches_native() {
    let mut cs = ConstraintSystem::new();
    let mut st = core::array::from_fn(|i| f(i as u64 * 71));
    let mut state = st.map(|x| Backend::alloc(&mut cs, x));
    cs.perm_w24(&mut state);
    let mut quadratic = ConstraintSystem::new();
    let mut qc = st.map(|v| Backend::alloc(&mut quadratic, v));
    crate::zk_hem::relation::poseidon2_gl24_perm_quadratic(&mut quadratic, &mut qc);
    Native::default().perm_w24(&mut st);
    assert_eq!(quadratic.num_rows(), 944);
    assert_eq!(qc.map(|x| quadratic.eval(&x)), st);
    let (shape, z) = quadratic.finish();
    assert!(shape.is_satisfied(&z));
    assert_eq!(st, state.map(|v| cs.eval(&v)));
    let (shape, z) = cs.finish();
    assert!(shape.is_satisfied(&z));
}

#[test]
fn tooth_leaf_canonical_u64_bits_rejects_mod_p_registry_and_message_alias() {
    // Goldilocks prime p = 2^64 - 2^32 + 1 = 0xFFFF_FFFF_0000_0001 allows
    // `alias = v + p < 2^64` for every `v in [0, 2^32 - 2]`. Without the canonical `< p`
    // (`!(hi32 == 0xFFFF_FFFF && lo32 != 0)`) constraint inside `bits_canonical_u64`, a
    // single field wire `x = f(42)` could decompose to the 64 Boolean bits of `42 + p`,
    // forging distinct 32-byte registry roots or signed message bytes in `leaf.rs`.
    let val_u64 = 42u64;
    let alias_u64 = val_u64 + crate::field::GOLDILOCKS_PRIME;
    assert_eq!(alias_u64, 0xFFFF_FFFF_0000_002B);
    assert_eq!(f(alias_u64), f(val_u64));

    // Native backend accepts canonical decomposition without setting `failed`.
    let mut native = Native::default();
    let _ = bits_canonical_u64(&mut native, &f(val_u64));
    assert!(!native.failed);

    // 1. Confirm a naive 64-bit Boolean + mod-p sum gadget WOULD accept the `42 + p` alias.
    let mut naive = ConstraintSystem::new();
    let pub_naive: Lc = naive.public_input(f(val_u64)).into();
    let zero = Lc::zero();
    let one = <ConstraintSystem as Backend>::W::constant(F::ONE);
    let mut acc = zero.clone();
    for i in 0..64 {
        let bit = <ConstraintSystem as Backend>::alloc(&mut naive, f((alias_u64 >> i) & 1));
        <ConstraintSystem as Backend>::product(&mut naive, &bit, &one.minus(&bit), &zero);
        acc = acc.plus(&bit.scaled(f(1u64 << i)));
    }
    naive.enforce_equal(&pub_naive, &acc);
    let (naive_shape, naive_z) = naive.finish();
    assert!(
        naive_shape.is_satisfied(&naive_z),
        "sanity check: unconstrained 64-bit mod-p sum accepts the v + p alias"
    );

    // 2. Confirm `bits_canonical_u64` accepts canonical `val_u64 = 42`...
    let mut cs = ConstraintSystem::new();
    let pub_x: Lc = cs.public_input(f(val_u64)).into();
    let _ = bits_canonical_u64(&mut cs, &pub_x);
    let (shape, mut z) = cs.finish();
    assert!(shape.is_satisfied(&z));
    // Layout: z[0] = 1, z[1] = pub_x, z[2..66] = 64 bit wires, z[66..97] = 31 high-AND wires,
    // z[97..109] = 12 trailing padding slots added by `finish()`.
    assert_eq!(z.len(), 2 + 64 + 31 + 12);

    // 3. ...and REJECTS a malicious witness substituting the 64 bits of `alias_u64 = 42 + p`
    // (even when all 31 intermediate `high` AND-chain wires are consistently set to 1).
    let mut mod_p_sum = F::ZERO;
    for i in 0..64 {
        let b_val = f((alias_u64 >> i) & 1);
        z[2 + i] = b_val;
        mod_p_sum += b_val * f(1u64 << i);
    }
    assert_eq!(mod_p_sum, z[1]);
    for slot in &mut z[66..97] {
        *slot = F::ONE;
    }
    assert!(
        !shape.is_satisfied(&z),
        "bits_canonical_u64 must reject u64 >= GOLDILOCKS_PRIME witness alias"
    );
}

#[test]
fn tooth_statement_merge_deduplicates_and_rejects_under_threshold_gaps_and_overflow() {
    let first = IvcSubtreeStatement {
        policy_registry_root: [3; 32],
        shard_lo: u32::MAX as u64,
        shard_hi: 1 << 32,
        total_signers: 2,
        shard_threshold: 2,
        signer_bitmap: bitmap(&[0, 255]),
        message_digest: [8; 32],
    };
    let overlap = IvcSubtreeStatement {
        total_signers: 2,
        signer_bitmap: bitmap(&[255, 7]),
        ..first.clone()
    };
    let merged_same = IvcSubtreeStatement::merge(&first, &overlap).unwrap();
    assert_eq!(merged_same.signer_bitmap, bitmap(&[0, 7, 255]));
    assert_eq!(merged_same.total_signers, 3);
    assert_eq!(merged_same.completed_shards(), 1);

    let second = IvcSubtreeStatement {
        shard_lo: first.shard_hi,
        shard_hi: first.shard_hi + 1,
        ..first.clone()
    };
    let parent = IvcSubtreeStatement::merge(&first, &second).unwrap();
    assert_eq!(
        (parent.shard_lo, parent.shard_hi),
        (u32::MAX as u64, (1 << 32) + 1)
    );
    assert_eq!(parent.completed_shards(), 2);
    assert_eq!(parent.total_signers, 4);
    assert_eq!(parent.shard_threshold, 0);
    assert_eq!(parent.signer_bitmap, [0; IVC_BITMAP_BYTES]);

    // Under-threshold single shard cannot merge across shard boundary.
    let mut under = first.clone();
    under.signer_bitmap = bitmap(&[0]);
    under.total_signers = 1;
    assert!(IvcSubtreeStatement::merge(&under, &second).is_none());

    // Gap, mismatched registry root, mismatched message digest, and u64 total_signers overflow fail.
    let mut gap = second.clone();
    gap.shard_lo += 1;
    gap.shard_hi += 1;
    assert!(IvcSubtreeStatement::merge(&first, &gap).is_none());

    let mut wrong_root = second.clone();
    wrong_root.policy_registry_root[0] ^= 1;
    assert!(IvcSubtreeStatement::merge(&first, &wrong_root).is_none());

    let mut wrong_msg = second.clone();
    wrong_msg.message_digest[0] ^= 1;
    assert!(IvcSubtreeStatement::merge(&first, &wrong_msg).is_none());

    let hi_interval = IvcSubtreeStatement {
        policy_registry_root: [3; 32],
        shard_lo: 10,
        shard_hi: 12,
        total_signers: u64::MAX,
        shard_threshold: 0,
        signer_bitmap: [0; IVC_BITMAP_BYTES],
        message_digest: [8; 32],
    };
    let next_interval = IvcSubtreeStatement {
        shard_lo: 12,
        shard_hi: 14,
        total_signers: 1,
        ..hi_interval.clone()
    };
    assert!(IvcSubtreeStatement::merge(&hi_interval, &next_interval).is_none());
}

#[test]
fn leaf_binds_bitmap_positions_policy_threshold_and_signature_chain() {
    use crate::sig::{AggSigProfile, ValidatorKeypair};
    use crate::zk_hem::multisig::{MultisigSigner, Policy};
    let committee = MultisigParams {
        capacity: 1,
        depth: 1,
    };
    let mut signer =
        ValidatorKeypair::keygen_deterministic(AggSigProfile::JortsPoseidon2, &[42; 32], 1);
    let other = ValidatorKeypair::keygen_deterministic(AggSigProfile::JortsPoseidon2, &[42; 32], 0);
    let policy = Policy::new(vec![other.pk, signer.pk], 2, 1).unwrap();
    let registry = IvcPolicyRegistry::with_committee(committee, &[(7, policy.clone())]).unwrap();
    let mut stmt = IvcSubtreeStatement {
        policy_registry_root: registry.root(),
        message_digest: [7; 32],
        shard_lo: 7,
        shard_hi: 8,
        total_signers: 1,
        shard_threshold: 2,
        signer_bitmap: bitmap(&[1]),
    };
    let message = ivc_signing_message(registry.root(), 7, stmt.message_digest);
    let signers = [MultisigSigner {
        member_index: 1,
        signature: signer.sign_stateful_for_unit_test(&message, 0).unwrap(),
    }];
    let witness = leaf::Witness::new(
        &registry,
        &stmt,
        &IvcShard {
            shard_id: 7,
            policy: &policy,
            signers: &signers,
        },
    )
    .unwrap();
    let mut cs = ConstraintSystem::new();
    let inputs: Vec<Lc> = stmt
        .public_inputs()
        .map(|v| cs.public_input(v).into())
        .to_vec();
    leaf::populate_signature(&mut cs, &inputs, &witness);
    let (shape, assignment) = cs.finish();
    assert!(shape.is_satisfied(&assignment));

    // Corrupting the signature chain directly in the witness must fail satisfaction.
    let mut corrupt = leaf::Witness::new(
        &registry,
        &stmt,
        &IvcShard {
            shard_id: 7,
            policy: &policy,
            signers: &signers,
        },
    )
    .unwrap();
    corrupt.corrupt_chain();
    let mut cs = ConstraintSystem::witness_only();
    let inputs: Vec<Lc> = stmt
        .public_inputs()
        .map(|v| cs.public_input(v).into())
        .to_vec();
    leaf::populate_signature(&mut cs, &inputs, &corrupt);
    let bad_assignment = cs.finish_assignment(&shape).unwrap();
    assert!(!shape.is_satisfied(&bad_assignment));

    for (bitmap, count, threshold) in [
        (bitmap(&[0]), 1, 2),
        (bitmap(&[1, 2]), 2, 2),
        (bitmap(&[1]), 1, 1),
    ] {
        stmt.signer_bitmap = bitmap;
        stmt.total_signers = count;
        stmt.shard_threshold = threshold;
        let mut cs = ConstraintSystem::witness_only();
        let inputs: Vec<Lc> = stmt
            .public_inputs()
            .map(|v| cs.public_input(v).into())
            .to_vec();
        leaf::populate_signature(&mut cs, &inputs, &witness);
        let assignment = cs.finish_assignment(&shape).unwrap();
        assert!(!shape.is_satisfied(&assignment));
    }
}
