//! One ordered proof authorizes two separately owned withdrawals. All
//! effects must be atomic, including the four nullifiers and proof stage.
use super::*;
use dreggference_sdk::coreceipt_flash::{
    ix_execute_pool5_joinsplit_pair, pool5_token_vault_pda, JoinSplitPairSplAccounts,
};
use dreggference_sdk::pool_tab::zk_batch_packets_v1;
use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
use dreggference_wire::pool5_joinsplit::{
    ExecutePool5JoinSplitArgs, Pool5JoinSplitInput, Pool5JoinSplitRelayerTerms,
    Pool5JoinSplitWitness,
};
use dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf;

pub(super) struct Pair<'a> {
    pub program: Address,
    pub verifier: Address,
    pub vk: Address,
    pub payload: &'a [u8],
    pub pool_id: [u8; 32],
    pub depositor: &'a Keypair,
    pub depositor_tok: Address,
    pub relayer: &'a Keypair,
    pub relayer_tok: Address,
    pub first_tok: Address,
}

impl Pair<'_> {
    pub(super) fn exercise(
        self,
        svm: &mut LiteSVM,
        mut tree: SparsePool5Tree,
        mut first: Pool5JoinSplitWitness,
    ) {
        let Self {
            program,
            verifier,
            vk,
            payload,
            pool_id,
            depositor,
            depositor_tok,
            relayer,
            relayer_tok,
            first_tok,
        } = self;
        let payer = relayer.pubkey();
        let token = token_2022_program_address();
        let asset = first.tx_asset_id;
        let mint = Address::new_from_array(asset);
        let recipients = [
            Address::new_from_array(first.relayer_terms.recipient),
            Address::new_unique(),
        ];
        let second_tok = create_token22_account(svm, mint, recipients[1], 0);
        let sk = [0x92; 32];
        let guard = [0x93; 32];
        let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
        let notes = [
            DrgPool5Note::standard(asset, 610, owner, [0x81; 24]),
            DrgPool5Note::standard(asset, 490, owner, [0x82; 24]),
        ];
        for note in notes {
            send_meta(
                svm,
                &[ix_deposit_pool5_note(
                    &program,
                    &depositor.pubkey(),
                    &pool_id,
                    &DepositPool5NoteArgs { note, decimals: 6 },
                    Some((&depositor_tok, &token)),
                )],
                depositor,
                &[depositor],
            );
            tree.insert(note.commitment()).unwrap();
        }
        first.pool_root = tree.root();
        for input in &mut first.inputs {
            input.path = tree.opening(input.leaf_idx as u32).unwrap().0;
        }
        let second = Pool5JoinSplitWitness {
            depth: 2,
            pool_scope: first.pool_scope,
            pool_root: tree.root(),
            tx_asset_id: asset,
            inputs: core::array::from_fn(|i| Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: sk,
                guardian_policy_root: guard,
                note: notes[i],
                leaf_idx: (2 + i) as u64,
                path: tree.opening((2 + i) as u32).unwrap().0,
                bus_salt: [0x40 + i as u8; 32],
            }),
            out_note0: DrgPool5Note::standard(asset, 625, owner, [0x83; 24]),
            out_note1: DrgPool5Note::standard(asset, 315, owner, [0x84; 24]),
            relayer_terms: Pool5JoinSplitRelayerTerms {
                recipient: recipients[1].to_bytes(),
                relayer: payer.to_bytes(),
                relayer_fee: 30,
                public_withdraw_amount: 130,
                target_chain_scope: first.pool_scope,
                memo_hash: [0x85; 32],
            },
        };
        let (a, _, trace_a) = first.build_statement_and_trace().unwrap();
        let (b, _, trace_b) = second.build_statement_and_trace().unwrap();
        let args = [
            ExecutePool5JoinSplitArgs::from_public(&a, first.relayer_terms.memo_hash, 6),
            ExecutePool5JoinSplitArgs::from_public(&b, second.relayer_terms.memo_hash, 6),
        ];
        let public = [a.public_words(), b.public_words()].map(|w| {
            w.into_iter()
                .enumerate()
                .map(|(i, v)| (i as u16, v))
                .collect::<Vec<_>>()
        });
        let words = [public[0].as_slice(), public[1].as_slice()];
        let tier = SolanaSecurityTier::Everyday80;
        let mut entropy = [0; 32];
        dsig_field::rng::XofRng::from_os()
            .unwrap()
            .fill(&mut entropy);
        let proof =
            prove_solana_slab_batch_for_sbf(payload, &[&trace_a, &trace_b], &words, tier, &entropy);
        let tail = VkView::parse(payload)
            .unwrap()
            .wprg
            .scratch_tail_bytes_for_tier(tier.tag());
        let stage_proof = |vm: &mut LiteSVM, salt: [u8; 32]| {
            let stage = zk_stage_pda(&verifier, &payer, &salt);
            let packets = zk_batch_packets_v1(
                &verifier,
                &payer,
                &vk,
                &salt,
                &words,
                tier.tag(),
                &proof.proof_bytes,
                tail,
                1,
            )
            .unwrap();
            run_packets(
                vm,
                &verifier,
                relayer,
                &vk,
                stage,
                packets,
                tier.tag(),
                proof.proof_bytes.len(),
                tail,
                90,
            )
        };
        drop((trace_a, trace_b));
        let stage = stage_proof(svm, [0xB4; 32]);
        let pair_to = |stage: &Address,
                       order: [usize; 2],
                       second_recipient: Address,
                       destination: Address| {
            let wallets = [recipients[0], second_recipient];
            let tokens = [first_tok, destination];
            ix_execute_pool5_joinsplit_pair(
                &program,
                &payer,
                &verifier,
                stage,
                &pool_id,
                order.map(|i| &wallets[i]),
                order.map(|i| &args[i]),
                Some(JoinSplitPairSplAccounts {
                    recipient_toks: order.map(|i| &tokens[i]),
                    relayer_tok: &relayer_tok,
                    token_program: &token,
                }),
            )
        };
        let ix = |stage: &Address, order: [usize; 2], second_recipient: Address| {
            pair_to(stage, order, second_recipient, second_tok)
        };
        assert!(ix(&stage, [0, 0], recipients[1]).is_none());
        let settle = ix(&stage, [0, 1], recipients[1]).unwrap();
        let mut redistributed = settle.clone();
        let mut shifted = args;
        shifted[0].relayer_fee += 1;
        shifted[1].relayer_fee -= 1;
        redistributed.data = shifted[0].encode_bytes().to_vec();
        redistributed
            .data
            .extend_from_slice(&shifted[1].encode_bytes()[1..]);
        let mut duplicate = settle.clone();
        let mut repeated = args[1];
        repeated.nf0 = args[0].nf1;
        duplicate.data[1 + ExecutePool5JoinSplitArgs::BODY_LEN..]
            .copy_from_slice(&repeated.encode_bytes()[1..]);
        // The second leg is admitted with the first leg's nullifiers counted as spent
        // (the compiled D12 admission, 7416c7303).
        expect_custom(
            &send_err(svm, &[duplicate], relayer, &[relayer]),
            DreggError::NullifierAlreadySpent as u32,
            "cross-leg duplicate nullifier",
        );
        for bad in [
            redistributed,
            ix(&stage, [1, 0], recipients[1]).unwrap(),
            ix(&stage, [0, 1], Address::new_unique()).unwrap(),
        ] {
            let failed = send_err(svm, &[bad], relayer, &[relayer]);
            expect_custom(
                &failed,
                DreggError::AnonPoolUnprovenOpen as u32,
                "pair binding",
            );
        }
        let pool = pool5_pda(&program, &pool_id).0;
        let vault = pool5_asset_vault_pda(&program, &pool_id, &asset).0;
        let vault_tok = pool5_token_vault_pda(&program, &pool_id, &asset).0;
        let nullifiers =
            [a.nf0, a.nf1, b.nf0, b.nf1].map(|nf| pool5_nullifier_pda(&program, &pool_id, &nf).0);
        let balances = |vm: &LiteSVM| {
            [first_tok, second_tok, relayer_tok, vault_tok].map(|key| token22_balance(vm, &key))
        };
        assert_eq!(balances(svm), [0, 0, 0, 2300]);
        // Preserve the bound key, owner and mint. The second token CPI
        // fails after a successful transfer on the first leg.
        let live = svm.get_account(&second_tok).unwrap();
        let mut frozen = live.clone();
        let mut state = TokenAccountState::unpack(&frozen.data).unwrap();
        state.state = AccountState::Frozen;
        TokenAccountState::pack(state, &mut frozen.data).unwrap();
        svm.set_account(second_tok, frozen).unwrap();
        let snapshot = |vm: &LiteSVM| [pool, vault, stage].map(|key| vm.get_account(&key).unwrap());
        let before = snapshot(svm);
        let failed = send_err(svm, std::slice::from_ref(&settle), relayer, &[relayer]);
        let success = format!("Program {token} success");
        let rejected = format!("Program {token} failed");
        let logs = &failed.meta.logs;
        let stop = logs
            .iter()
            .position(|s| s.starts_with(&rejected))
            .expect("token CPI failed");
        assert_eq!(
            logs[..stop].iter().filter(|s| **s == success).count(),
            2,
            "first payout and fee must complete before leg two fails: {logs:?}"
        );
        assert!(snapshot(svm) == before);
        assert_eq!(balances(svm), [0, 0, 0, 2300]);
        for key in nullifiers {
            assert!(svm.get_account(&key).is_none());
        }
        // A live sponsor can use the same stage without a thaw. The
        // statement commits to the recipient key, not a single SPL account.
        let mut rerouted = svm.clone();
        let replacement = create_token22_account(&mut rerouted, mint, recipients[1], 0);
        let retry = pair_to(&stage, [0, 1], recipients[1], replacement).unwrap();
        eprintln!("same-owner replacement, existing stage");
        send_meta(&mut rerouted, &[retry], relayer, &[relayer]);
        assert_eq!(balances(&rerouted), [80, 0, 50, 2040]);
        assert_eq!(token22_balance(&rerouted, &replacement), 130);
        assert!(rerouted.get_account(&stage).is_none());
        for key in nullifiers {
            assert!(rerouted.get_account(&key).is_some());
        }

        // The failed pair has reserved nothing. Run both senders in a
        // second history with no help from the original gas sponsor.
        // Keep the second token account frozen throughout this branch.
        let mut solo = svm.clone();
        let redeem = |vm: &mut LiteSVM,
                      mut wit: Pool5JoinSplitWitness,
                      to: Address,
                      token_account: Address,
                      leg: usize| {
            use dreggference_sdk::coreceipt_flash::{
                ix_execute_pool5_joinsplit, JoinSplitSplAccounts,
            };
            use dreggference_wire::pool5_joinsplit::prove_pool5_joinsplit_sbf;
            let own = Keypair::new();
            vm.airdrop(&own.pubkey(), 10 * SOL).unwrap();
            let fee_account = create_token22_account(vm, mint, own.pubkey(), 0);
            wit.relayer_terms.relayer = own.pubkey().to_bytes();
            let mut entropy = [0; 32];
            dsig_field::rng::XofRng::from_os()
                .unwrap()
                .fill(&mut entropy);
            let (statement, _, proof) =
                prove_pool5_joinsplit_sbf(&wit, Pool5JoinSplitForm::Flat, tier, &entropy).unwrap();
            let single =
                ExecutePool5JoinSplitArgs::from_public(&statement, wit.relayer_terms.memo_hash, 6);
            assert_eq!([single.nf0, single.nf1], [args[leg].nf0, args[leg].nf1]);
            eprintln!("independent JoinSplit leg {leg}");
            let single_stage = stage_and_crank_proof(
                vm,
                &verifier,
                &own,
                &vk,
                payload,
                &[0xA1; 32],
                &proof.statements_root,
                tier.tag(),
                &proof.proof_bytes,
                51,
            );
            let single_ix = ix_execute_pool5_joinsplit(
                &program,
                &own.pubkey(),
                &verifier,
                &single_stage,
                &pool_id,
                &to,
                &single,
                Some(JoinSplitSplAccounts {
                    recipient_tok: &token_account,
                    relayer_tok: &fee_account,
                    token_program: &token,
                }),
            );
            send_meta(vm, &[single_ix], &own, &[&own]);
            assert!(vm.get_account(&single_stage).is_none());
            assert_eq!(token22_balance(vm, &fee_account), single.relayer_fee);
            assert_eq!(
                token22_balance(vm, &token_account),
                single.public_withdraw_amount
            );
        };
        redeem(&mut solo, first, recipients[0], first_tok, 0);
        assert_eq!(balances(&solo), [80, 0, 0, 2200]);
        assert!(solo.get_account(&nullifiers[2]).is_none());
        assert!(solo.get_account(&nullifiers[3]).is_none());
        // Even if the old sponsor returns, the first sender's solo
        // nullifiers prevent the ordered pair from settling again.
        let obsolete = send_err(
            &mut solo.clone(),
            std::slice::from_ref(&settle),
            relayer,
            &[relayer],
        );
        expect_custom(
            &obsolete,
            DreggError::NullifierAlreadySpent as u32,
            "superseded batch",
        );
        let alternate = create_token22_account(&mut solo, mint, recipients[1], 0);
        redeem(&mut solo, second, recipients[1], alternate, 1);
        assert_eq!(balances(&solo), [80, 0, 0, 2040]);
        assert!(zk_stage_verified(&solo.get_account(&stage).unwrap().data));

        svm.set_account(second_tok, live).unwrap();
        send_meta(svm, &[settle], relayer, &[relayer]);
        assert_eq!(balances(svm), [80, 130, 50, 2040]);
        assert!(svm.get_account(&stage).is_none());
        for key in nullifiers {
            assert!(svm.get_account(&key).is_some());
        }
        for arg in args {
            tree.insert(arg.cm_out0).unwrap();
            tree.insert(arg.cm_out1).unwrap();
        }
        let account = svm.get_account(&pool).unwrap();
        let ledger = Pool5State::load(account.data.as_slice()).unwrap();
        assert_eq!(ledger.current_root(), tree.root());
        assert_eq!(ledger.next_leaf_index(), 8);
        assert_eq!(
            svm.get_account(&pool).unwrap().data,
            rerouted.get_account(&pool).unwrap().data
        );
        assert_eq!(
            svm.get_account(&vault).unwrap().data,
            rerouted.get_account(&vault).unwrap().data
        );
        assert_eq!(
            svm.get_account(&pool).unwrap().data,
            solo.get_account(&pool).unwrap().data
        );
        assert_eq!(
            svm.get_account(&vault).unwrap().data,
            solo.get_account(&vault).unwrap().data
        );
        assert_eq!(
            Pool5AssetVault::unpack(&svm.get_account(&vault).unwrap().data)
                .unwrap()
                .liability,
            2040
        );
        let again = stage_proof(svm, [0xB5; 32]);
        let replay = send_err(
            svm,
            &[ix(&again, [0, 1], recipients[1]).unwrap()],
            relayer,
            &[relayer],
        );
        expect_custom(
            &replay,
            DreggError::NullifierAlreadySpent as u32,
            "pair replay",
        );
        assert_eq!(balances(svm), [80, 130, 50, 2040]);
        assert!(zk_stage_verified(&svm.get_account(&again).unwrap().data));
        send_meta(
            svm,
            &[dreggference_sdk::pool_tab::ix_zk_close_stage(
                &verifier, &payer, &again,
            )],
            relayer,
            &[relayer],
        );
    }
}
