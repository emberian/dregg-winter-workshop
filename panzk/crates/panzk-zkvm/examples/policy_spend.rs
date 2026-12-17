//! Profile the standalone fill policy. The combined spend size is a capacity screen.
#[cfg(feature = "full")]
fn main() {
    use panzk_zkvm::defeasible_intent::*;
    use panzk_zkvm::sem_vm::{SemHidingPolicy, SemProveOptions};
    let facts = PolicyFactInput {
        base_facts: (bit_of(ATOM_KYC_TIER2)
            | bit_of(ATOM_QUOTE_FRESH)
            | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
        observed_slippage_bps: 30,
        max_slippage_bps: 50,
        now_slot_low: 100,
    };
    let window = PolicyWindowInput {
        expiry_slot_low: 200,
        fill_amount: 100,
        max_fill_amount: 500,
    };
    let program = pinned_defeasible_policy_program().unwrap();
    #[cfg(feature = "policy-spend")]
    let (payment, bus_salt) = {
        let witness = funded::payment();
        let (public, _, _) = witness.build_quarter_trace().unwrap();
        (witness, funded::context(&public))
    };
    #[cfg(not(feature = "policy-spend"))]
    let bus_salt = [1, 2, 3, 4];
    let exec =
        execute_raw_defeasible_policy(facts.pack(), window.pack(), bus_salt, [0; 4]).unwrap();
    let layout = program.zk_layout(&exec).unwrap();
    let mut live = 0;
    for seg in layout.segments() {
        let bits = layout.segment_data_bits(layout.id(&seg.name).unwrap());
        assert_eq!(bits % 64, 0);
        println!("{} {} words", seg.name, bits / 64);
        live += bits / 64;
    }
    let proof = program.prove(&exec, &SemProveOptions::new(SemHidingPolicy::Compact20, [0x77; 32])).unwrap();
    program
        .verify(&exec.statement, &proof, &SemHidingPolicy::Compact20)
        .unwrap();
    println!(
        "{} live words, {} bytes, {} outside opening",
        live,
        proof.byte_len(),
        proof.byte_len() - proof.opening.byte_len()
    );

    #[cfg(feature = "policy-spend")]
    funded::exercise(payment, facts, window, &exec.statement, &proof);

    use dsig_binfield::{
        BinPcsParams, BinZkProfile,
        pcs::{
            WORD_CLAIM_INDEX_BITS,
            uniform::{MIN_UNIFORM_ROWS_128, UniformPlan},
        },
    };
    use dsig_slab::{Axis, Layout, zk::uniform_target};
    let words = [Axis::zero(13, 6176)];
    let mut parts = vec![("words", vec![words.as_slice()])];
    for seg in layout.segments() {
        let id = layout.id(&seg.name).unwrap();
        parts.push((
            seg.name.as_str(),
            layout.parts(id).iter().map(Vec::as_slice).collect(),
        ));
    }
    let specs: Vec<_> = parts
        .iter()
        .map(|(name, axes)| (*name, axes.as_slice()))
        .collect();
    let combined = Layout::tiled_parts(&specs).unwrap();
    // Standalone slots before batch masks. Reprice after lowering a joint circuit.
    let slots = 538 + (59 + 87 + 85 + 147 + 122 + 103 + 24);
    for bits in [20, 21] {
        let params = BinPcsParams::new_with_schedule(
            bits,
            9,
            vec![6],
            bits - 12,
            uniform_target(BinZkProfile::Standard128),
            18,
        )
        .unwrap();
        let plan = UniformPlan::from_params(params, MIN_UNIFORM_ROWS_128).unwrap();
        let placed = combined.place_with_reserved(
            bits,
            &plan.reserved_blocks(),
            5 * (slots + 2 * bits),
            1 << plan.pad_bits,
        );
        let fits = placed.is_ok_and(|r| r.bank_index_mask().count_ones() <= WORD_CLAIM_INDEX_BITS);
        assert_eq!(fits, bits == 21);
        // Full-fiber estimator less five recovered words per distinct leaf.
        // Add ZKU1 header, batch vector length, two fields per round and final value.
        let p = &plan.params;
        let bytes = p.expected_proof_bytes(1);
        let opening =
            bytes.total() - bytes.fibers[0] * 5.0 / 64.0 + (64 + 8 + 80 * bits + 40) as f64;
        println!(
            "bits={bits} fits={fits} queries={} expected opening={opening:.1} B",
            p.queries
        );
    }
}
#[cfg(not(feature = "full"))]
fn main() {
    panic!("enable the full feature");
}

/// Two proofs and a verifier with the recipient's invoice. Test keys and salts only.
#[cfg(feature = "policy-spend")]
mod funded {
    use dreggference_wire::{
        evm_joinsplit::{Schedule, prove_with_entropy, verify_with_schedule},
        pool5::{pool5_owner_root, pool5_pk_prf},
        pool5_joinsplit_evm::{
            EvmNote, Pool5JoinSplitEvmInput, Pool5JoinSplitEvmPublic as Public,
            Pool5JoinSplitEvmWitness as Witness, evm_pool_scope, evm_tree_paths,
        },
    };
    use dsig_field::{keccak::keccak256, rng::XofRng};
    use panzk_zkvm::{
        defeasible_intent::*,
        sem_vm::{SemOutcome, SemVmStatement, SemVmZkProof},
    };

    const ASSET: [u8; 32] = [8; 32];

    fn invoice() -> EvmNote {
        let recipient = pool5_owner_root(&pool5_pk_prf(&[9; 32]), &[10; 32]);
        EvmNote::standard(ASSET, 100, recipient, [3; 24])
    }

    pub(super) fn payment() -> Witness {
        let key = [1; 32];
        let guardian = [2; 32];
        let owner = pool5_owner_root(&pool5_pk_prf(&key), &guardian);
        let note = |value, salt| EvmNote::standard(ASSET, value, owner, [salt; 24]);
        let inputs = [note(70, 1), note(50, 2)];
        let (pool_root, paths) = evm_tree_paths(16, &inputs.map(|n| n.commitment()));
        Witness {
            depth: 16,
            pool_scope: evm_pool_scope(1, &[7; 20], &[9; 32]),
            pool_root,
            tx_asset: ASSET,
            inputs: std::array::from_fn(|i| Pool5JoinSplitEvmInput {
                is_dummy: false,
                sk_spend: key,
                guardian_policy_root: guardian,
                note: inputs[i],
                leaf_idx: i as u64,
                path: paths[i].clone(),
            }),
            outputs: [
                invoice(),
                note(19, 4),
                EvmNote::standard(ASSET, 1, [4; 32], [5; 24]),
            ],
            pub_out: 0,
            recipient: [0; 20],
            memo_hash: [6; 32],
        }
    }

    // This fixture's bus payload is public. Use the salt position for public context.
    pub(super) fn context(public: &Public) -> [u64; 4] {
        let mut message = b"policy-spend/quarter/invoice-0/v1".to_vec();
        message.extend(public.vault_spend_digest());
        let hash = keccak256(&message);
        std::array::from_fn(|i| u64::from_le_bytes(hash[8 * i..8 * i + 8].try_into().unwrap()))
    }

    pub(super) fn exercise(
        payment: Witness,
        facts: PolicyFactInput,
        window: PolicyWindowInput,
        stmt: &SemVmStatement,
        proof: &SemVmZkProof,
    ) {
        // The verifier starts with the test deposits, order and policy arguments.
        let trusted_root = payment.pool_root;
        let expected = invoice();
        let (supported, possible) = wf_bits(&policy_program(facts.pack(), window.pack()));
        assert_eq!(
            status_bits((supported, possible), ATOM_FILL_AUTHORIZED),
            WfStatus::Supported
        );
        assert_eq!(stmt.outcome, SemOutcome::Ok);
        assert_eq!(
            (stmt.entry_region, stmt.arg0, stmt.arg1),
            (0, facts.pack(), window.pack())
        );
        assert_eq!(u128::from(window.fill_amount), expected.amount);
        // The pinned Compact20 proof was verified by main. Check each candidate
        // independently before comparing its effects to the approved invoice.
        let check = |candidate: &Witness| {
            let mut seed = [0; 32];
            XofRng::from_os().unwrap().fill(&mut seed);
            let (public, wire) = prove_with_entropy(candidate, Schedule::Quarter, seed).unwrap();
            assert!(verify_with_schedule(&public, &wire, Schedule::Quarter));
            assert_eq!(public.pool_root, trusted_root);
            assert_eq!(public.pool_scope, evm_pool_scope(1, &[7; 20], &[9; 32]));
            assert_eq!((public.pub_out, public.recipient), (0, [0; 20]));
            let linked = bus_port_commit_256(
                SCHEMA_DEFEASIBLE_POLICY_V1,
                [facts.pack(), window.pack(), supported, possible],
                context(&public),
            );
            (
                public.cm_out[0] == expected.commitment(),
                stmt.settled_root == linked,
                wire.len(),
            )
        };
        let (paid, bound, bytes) = check(&payment);
        assert!(paid && bound);
        let mut short = payment.clone();
        short.outputs[0].amount -= 1;
        short.outputs[1].amount += 1;
        let mut redirected = payment.clone();
        redirected.outputs[0].owner_root = payment.outputs[1].owner_root;
        for other in [&short, &redirected] {
            let (paid, bound, _) = check(other);
            assert!(!paid && !bound);
        }
        let mut replaced = payment;
        replaced.memo_hash[0] ^= 1;
        let (paid, bound, _) = check(&replaced);
        assert!(paid && !bound);
        println!(
            "70 + 50 -> 100 recipient + 19 change + 1 fee, Quarter {bytes} B, two proofs {} B. Rejected short payment, redirection and memo substitution.",
            bytes + proof.byte_len()
        );
    }
}
