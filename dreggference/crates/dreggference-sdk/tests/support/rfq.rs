// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Separate custody, one sponsor. After settlement only local sealed backups,
//! the authenticated append positions, and a fresh PRF unlock reach each wallet.
use super::*;
use dreggference_sdk::{
    coreceipt_flash::{ix_execute_pool5_joinsplit, JoinSplitSplAccounts},
    dreggfi_router::{
        draw_os_bytes,
        rfq::{Draft, Funding},
        DreggFiClientWallet as Wallet,
    },
    pool_tab::ix_zk_close_stage,
};
use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;
use dsig_solana_wire::prover::ProvedSlab;
use std::{fs, io::Write};

#[path = "rfq_consume.rs"]
mod rfq_consume;

#[path = "pool5_short.rs"]
mod pool5_short;

const EXPIRY: u64 = 500;
const TIER: SolanaSecurityTier = SolanaSecurityTier::Everyday80;
const DEPOSITS: [u64; 2] = [125, 300];
const PRICES: [u64; 2] = [100, 250];

pub(super) struct Fixture<'a> {
    pub program: Address,
    pub verifier: Address,
    pub vk: Address,
    pub payload: &'a [u8],
    pub pool_id: [u8; 32],
    pub scope: [u8; 32],
    pub writer: &'a Keypair,
    pub budget: usize,
}

struct Backup(PathBuf);

impl Backup {
    fn release(draft: Draft) -> (Self, ProvedSlab) {
        let review = draft.review(200).unwrap().clone();
        let path = std::env::temp_dir().join(format!("rfq-{:x?}", review.args.memo_hash));
        let mut file = fs::File::create_new(&path).unwrap();
        let backup = Self(path);
        file.write_all(draft.backup()).unwrap();
        file.sync_all().unwrap();
        drop(file);
        let stored = fs::read(&backup.0).unwrap();
        (backup, draft.approve(&review, &stored, 200, TIER).unwrap())
    }
}
impl Drop for Backup {
    fn drop(&mut self) {
        fs::remove_file(&self.0).unwrap();
    }
}

struct Exit {
    cost: Cost,
    stage: Address,
    ix: Instruction,
    args: ExecutePool5JoinSplitArgs,
    destination: Address,
}

impl Fixture<'_> {
    fn check_root(&self, svm: &LiteSVM, tree: &SparsePool5Tree) {
        let address = pool5_pda(&self.program, &self.pool_id).0;
        let data = svm.get_account(&address).unwrap().data;
        assert_eq!(Pool5State::load(data).unwrap().current_root(), tree.root());
    }

    fn stage(&self, svm: &mut LiteSVM, proof: ProvedSlab, shrink: bool) -> (Address, Cost, u64) {
        assert_eq!(proof.batch_count, 1);
        assert_eq!(proof.security_tier, ZK_RECEIPT_TIER);
        let key = VkView::parse(self.payload).unwrap();
        let (stage, mut cost) = compact::compare(
            svm,
            &self.verifier,
            self.writer,
            &self.vk,
            &draw_os_bytes().unwrap(),
            &proof.statements_root,
            &proof.proof_bytes,
            dsig_solana_wire::wire::compact_tail_len(&key),
            if shrink {
                Cranks::Fuse(self.budget)
            } else {
                Cranks::Stream(self.budget)
            },
            false,
        );
        let rent = svm.get_balance(&stage).unwrap();
        if shrink {
            rfq_consume::shrink(
                svm,
                &self.verifier,
                self.writer,
                &stage,
                &proof.proof_bytes,
                &mut cost,
            );
        }
        (stage, cost, rent)
    }

    fn fund(
        &self,
        svm: &mut LiteSVM,
        tree: &mut SparsePool5Tree,
        asset: Address,
        wallet: &Wallet,
        amount: u64,
    ) -> Funding {
        let depositor = Keypair::new();
        svm.airdrop(&depositor.pubkey(), SOL).unwrap();
        if svm.get_account(&asset).is_none() {
            set_token22_mint(svm, asset, 6);
        }
        let source = create_token22_account(svm, asset, depositor.pubkey(), amount);
        let note = DrgPool5Note::standard(
            asset.to_bytes(),
            amount,
            wallet.owner_root(),
            draw_os_bytes().unwrap(),
        );
        let ix = ix_deposit_pool5_note(
            &self.program,
            &depositor.pubkey(),
            &self.pool_id,
            &DepositPool5NoteArgs { note, decimals: 6 },
            Some((&source, &token_2022_program_address())),
        );
        send_meta(svm, &[ix], &depositor, &[&depositor]);
        assert_eq!(token22_balance(svm, &source), 0);
        let index = tree.insert(note.commitment()).unwrap().0;
        self.check_root(svm, tree);
        Funding { note, index }
    }

    fn exit(
        &self,
        svm: &mut LiteSVM,
        tree: &SparsePool5Tree,
        wallet: &Wallet,
        funding: Funding,
    ) -> Exit {
        let mint = Address::new_from_array(funding.note.asset_id);
        let recipient = Address::new_unique();
        let writer = self.writer.pubkey();
        let destination = create_token22_account(svm, mint, recipient, 0);
        let fee = create_token22_account(svm, mint, writer, 0);
        let (args, proof) = wallet
            .prove_d12_exit(
                self.scope,
                tree,
                funding,
                recipient.to_bytes(),
                writer.to_bytes(),
                6,
                TIER,
            )
            .unwrap();
        let (stage, cost, _) = self.stage(svm, proof, false);
        let ix = ix_execute_pool5_joinsplit(
            &self.program,
            &writer,
            &self.verifier,
            &stage,
            &self.pool_id,
            &recipient,
            &args,
            Some(JoinSplitSplAccounts {
                recipient_tok: &destination,
                relayer_tok: &fee,
                token_program: &token_2022_program_address(),
            }),
        );
        Exit {
            cost,
            stage,
            ix,
            args,
            destination,
        }
    }

    fn trade(
        &self,
        svm: &mut LiteSVM,
        tree: &mut SparsePool5Tree,
        assets: [Address; 2],
        seeds: [[u8; 32]; 2],
    ) -> ([ExecutePool5JoinSplitArgs; 2], [Backup; 2]) {
        let [alice, bob] = seeds.map(|s| Wallet::from_webauthn_prf(s, None).unwrap());
        let a = self.fund(svm, tree, assets[0], &alice, DEPOSITS[0]);
        let b = self.fund(svm, tree, assets[1], &bob, DEPOSITS[1]);
        let to_bob = bob
            .rfq_invoice(self.scope, a.note.asset_id, PRICES[0])
            .unwrap();
        let to_alice = alice
            .rfq_invoice(self.scope, b.note.asset_id, PRICES[1])
            .unwrap();
        let left = |tree: &SparsePool5Tree, funding| {
            alice
                .draft_rfq(
                    self.scope,
                    tree,
                    funding,
                    &bob.descriptor(),
                    to_bob,
                    to_alice,
                    0,
                    EXPIRY,
                )
                .unwrap()
        };
        let right = |tree: &SparsePool5Tree, funding| {
            bob.draft_rfq(
                self.scope,
                tree,
                funding,
                &alice.descriptor(),
                to_alice,
                to_bob,
                1,
                EXPIRY,
            )
            .unwrap()
        };

        let draft = left(tree, a);
        let qa = draft.review(200).unwrap().clone();
        assert_eq!(
            (qa.pay, qa.receive, qa.change),
            (to_bob.note, to_alice.note, 25)
        );
        assert!(draft.review(EXPIRY + 1).is_err());
        let (ba, proof_a) = Backup::release(draft);
        let (first, mut cost, rent_a) = self.stage(svm, proof_a, true);
        // Alice's receipt already exists when Bob chooses his funding.
        let draft = right(tree, b);
        let qb = draft.review(200).unwrap().clone();
        assert_eq!(qa.quote, qb.quote);
        assert_eq!(
            (qb.pay, qb.receive, qb.change),
            (to_alice.note, to_bob.note, 50)
        );
        let (bb, proof_b) = Backup::release(draft);
        let (second, cost_b, rent_b) = self.stage(svm, proof_b, false);
        let peak = rent_a.max(svm.get_balance(&first).unwrap() + rent_b);
        eprintln!("RFQ first={cost:?} second={cost_b:?} peak_stage_rent={peak}");
        cost += cost_b;

        // Both fresh real notes are independently spendable. Execute A1+B2,
        // then attempt A2+B1: the old order nullifiers alone forbid replay.
        {
            let mut fork = svm.clone();
            use dreggference_sdk::root_refresh::refresh_rfq;
            let mut ledger = tree.clone();
            let old = ledger.len();
            // Both stages outlive their roots. Keep Alice's receipt unchanged
            // while Bob changes funding and proves against the latest tree.
            let src = create_token22_account(&mut fork, assets[0], self.writer.pubkey(), 500);
            evict_root(
                &mut fork,
                &mut ledger,
                self.program,
                self.pool_id,
                assets[0],
                self.writer,
                src,
            );
            self.check_root(&fork, &ledger);
            let a2 = self.fund(&mut fork, &mut ledger, assets[0], &alice, 135);
            let b2 = self.fund(&mut fork, &mut ledger, assets[1], &bob, 310);
            let fresh_a = left(&ledger, a2);
            let fresh_b = right(&ledger, b2);
            let revisions = [&fresh_a, &fresh_b].map(|draft| draft.review(200).unwrap().clone());
            for (old, new) in [&qa, &qb].iter().zip(&revisions) {
                assert_eq!(old.quote, new.quote);
                assert_eq!(old.args.nf1, new.args.nf1);
                assert_ne!(old.args.nf0, new.args.nf0);
                assert_ne!(old.args.cm_out1, new.args.cm_out1);
                assert_ne!(old.args.pool_root, new.args.pool_root);
            }
            let denied = right(&ledger, b2);
            let stored = denied.backup().to_vec();
            assert!(denied.approve(&qb, &stored, 200, TIER).is_err());
            let (_ba2, proof) = Backup::release(fresh_a);
            let sa2 = self.stage(&mut fork, proof, false).0;
            let (bb2, proof) = Backup::release(fresh_b);
            let sb2 = self.stage(&mut fork, proof, false).0;
            let winning = [qa.args, revisions[1].args];
            let ix = |stages, legs| {
                dreggference_sdk::coreceipt_flash::ix_execute_pool5_rfq(
                    &self.program,
                    &self.writer.pubkey(),
                    &self.verifier,
                    stages,
                    &self.pool_id,
                    EXPIRY,
                    &legs,
                )
                .unwrap()
            };
            let mut retry = ix([sa2, second], [revisions[0].args, qb.args]);
            refresh_rfq(&mut retry, &ledger, [None, Some(old)]).unwrap();
            let mut alternate = fork.clone();
            send_meta(
                &mut alternate,
                std::slice::from_ref(&retry),
                self.writer,
                &[self.writer],
            );
            // Same stale root shares one proof. Age the second root too
            // to measure the upper bound with two independent witnesses.
            {
                let mut shared = ix([first, second], [qa.args, qb.args]);
                refresh_rfq(&mut shared, &ledger, [Some(old); 2]).unwrap();
                let mut same = Cost::default();
                same.send(&mut fork.clone(), self.writer, &[shared]);
                let mut aged = fork.clone();
                let mut mirror = ledger.clone();
                let new = ledger.len();
                evict_root(
                    &mut aged,
                    &mut mirror,
                    self.program,
                    self.pool_id,
                    assets[0],
                    self.writer,
                    src,
                );
                self.check_root(&aged, &mirror);
                let mut both = ix([first, sb2], winning);
                refresh_rfq(&mut both, &mirror, [Some(old), Some(new)]).unwrap();
                let mut distinct = Cost::default();
                distinct.send(&mut aged, self.writer, &[both]);
                assert_eq!(
                    distinct.bytes - same.bytes,
                    dreggference_wire::pool5::refresh::PREFIX_PROOF_BYTES
                );
                eprintln!("RFQ delayed shared={same:?} distinct={distinct:?}");
            }
            let mut delayed = ix([first, sb2], winning);
            let retained = fork.get_account(&first).unwrap();
            let missing = send_err(
                &mut fork,
                std::slice::from_ref(&delayed),
                self.writer,
                &[self.writer],
            );
            expect_custom(
                &missing,
                DreggError::AnonPoolUnknownRoot as u32,
                "old Alice root",
            );
            refresh_rfq(&mut delayed, &ledger, [Some(old), None]).unwrap();
            let mut corrupt = delayed.clone();
            *corrupt.data.last_mut().unwrap() ^= 1;
            let err = send_err(&mut fork, &[corrupt], self.writer, &[self.writer]);
            expect_custom(
                &err,
                DreggError::AnonPoolUnknownRoot as u32,
                "wrong Alice prefix",
            );
            assert_eq!(fork.get_account(&first).unwrap(), retained);
            let mut delayed_cost = Cost::default();
            delayed_cost.send(&mut fork, self.writer, &[delayed]);
            eprintln!(
                "RFQ delayed old={old} new={} mixed={delayed_cost:?}",
                ledger.len()
            );
            let start = ledger.len();
            for leg in winning {
                ledger.insert(leg.cm_out0).unwrap();
                ledger.insert(leg.cm_out1).unwrap();
            }
            self.check_root(&fork, &ledger);
            assert!(bob
                .recover_rfq(
                    self.scope,
                    &ledger,
                    EXPIRY,
                    &winning,
                    start,
                    &fs::read(&bb.0).unwrap()
                )
                .is_err());
            let recovered = bob
                .recover_rfq(
                    self.scope,
                    &ledger,
                    EXPIRY,
                    &winning,
                    start,
                    &fs::read(&bb2.0).unwrap(),
                )
                .unwrap();
            assert_eq!(recovered[1].note.amount, 60);
            let keys = [sa2, second, pool5_pda(&self.program, &self.pool_id).0];
            let before = keys.map(|key| fork.get_account(&key));
            let failed = send_err(&mut fork, &[retry], self.writer, &[self.writer]);
            expect_custom(
                &failed,
                DreggError::NullifierAlreadySpent as u32,
                "replacement replay",
            );
            assert_eq!(before, keys.map(|key| fork.get_account(&key)));
            for nf in [revisions[0].args.nf0, qb.args.nf0] {
                assert!(fork
                    .get_account(&pool5_nullifier_pda(&self.program, &self.pool_id, &nf).0)
                    .is_none());
            }
        }
        let legs = [qa.args, qb.args];
        let rival = self.exit(svm, tree, &bob, b);
        assert_eq!(rival.args.nf0, qb.args.nf0);
        let mut settlement = Cost::default();
        rfq_consume::settle(
            svm,
            self.program,
            self.verifier,
            self.writer,
            [first, second],
            self.pool_id,
            EXPIRY,
            &legs,
            rival.stage,
            rival.ix,
            &mut settlement,
        );
        cost += settlement;
        eprintln!("RFQ settle={settlement:?} total={cost:?}");
        send_meta(
            svm,
            &[ix_zk_close_stage(
                &self.verifier,
                &self.writer.pubkey(),
                &rival.stage,
            )],
            self.writer,
            &[self.writer],
        );
        assert_eq!(token22_balance(svm, &rival.destination), 0);
        for p in &legs {
            tree.insert(p.cm_out0).unwrap();
            tree.insert(p.cm_out1).unwrap();
        }
        self.check_root(svm, tree);
        (legs, [ba, bb])
    }

    pub(super) fn exercise(&self, svm: &mut LiteSVM) {
        let mut tree = SparsePool5Tree::new(12).unwrap();
        let seeds = [draw_os_bytes().unwrap(), draw_os_bytes().unwrap()];
        let assets = [Address::new_unique(), Address::new_unique()];
        let mut cost = Cost::default();
        let start = tree.len() + 2;
        let (legs, backups) = self.trade(svm, &mut tree, assets, seeds);
        for (side, seed) in seeds.into_iter().enumerate() {
            let wallet = Wallet::from_webauthn_prf(seed, None).unwrap();
            let stored = fs::read(&backups[side].0).unwrap();
            assert!(wallet
                .recover_rfq(self.scope, &tree, EXPIRY, &legs, start + 1, &stored)
                .is_err());
            let funds = wallet
                .recover_rfq(self.scope, &tree, EXPIRY, &legs, start, &stored)
                .unwrap();
            for (i, funding) in funds.into_iter().enumerate() {
                let change = i == 1;
                let leg = if change { side } else { 1 - side };
                let expected = if change {
                    DEPOSITS[leg] - PRICES[leg]
                } else {
                    PRICES[leg]
                };
                assert_eq!(funding.note.amount, expected);
                assert_eq!(funding.note.asset_id, assets[leg].to_bytes());
                let exit = self.exit(svm, &tree, &wallet, funding);
                cost += exit.cost;
                cost.send(svm, self.writer, &[exit.ix]);
                assert_eq!(token22_balance(svm, &exit.destination), expected);
                assert!(svm.get_account(&exit.stage).is_none());
                tree.insert(exit.args.cm_out0).unwrap();
                tree.insert(exit.args.cm_out1).unwrap();
                self.check_root(svm, &tree);
                eprintln!(
                    "RFQ cold exit wallet={side} asset={leg} amount={expected} change={change}"
                );
            }
        }
        eprintln!("RFQ four optional cold exits={cost:?}");
        for (i, asset) in assets.iter().enumerate() {
            let addr = pool5_asset_vault_pda(&self.program, &self.pool_id, &asset.to_bytes()).0;
            let vault = Pool5AssetVault::unpack(&svm.get_account(&addr).unwrap().data).unwrap();
            assert_eq!(
                (vault.liability, vault.total_inflow, vault.total_outflow),
                (0, DEPOSITS[i], DEPOSITS[i])
            );
        }
    }
}

#[test]
fn canonical_rfq_quote() {
    use dreggference_wire::pool5_joinsplit::rfq::{capsule, quote};
    let body = |i: u8| ExecutePool5JoinSplitArgs {
        pool_root: [i; 32],
        nf0: [i + 1; 32],
        nf1: [i + 2; 32],
        cm_out0: [i + 3; 32],
        cm_out1: [i + 4; 32],
        pub_asset: [0; 32],
        public_withdraw_amount: 0,
        relayer_fee: 0,
        poi_link_commit0: [i + 5; 32],
        poi_link_commit1: [i + 6; 32],
        memo_hash: [i + 7; 32],
        decimals: 0,
    };
    let a = body(1);
    let b = body(9);
    let legs = [capsule(&a).unwrap(), capsule(&b).unwrap()];
    let expiry = 0x1122334455667788;
    // Independently assembled v2 payment/order pairs, LE expiry and cast keccak.
    let expected = [
        146, 191, 148, 47, 171, 215, 0, 46, 208, 136, 173, 8, 121, 90, 151, 47, 26, 89, 80, 8, 26,
        78, 219, 23, 153, 109, 19, 27, 200, 232, 230, 48,
    ];
    assert_eq!(quote(&[42; 32], expiry, &legs), Some(expected));
    assert_ne!(
        quote(&[42; 32], expiry, &[legs[1], legs[0]]),
        Some(expected)
    );
    assert_ne!(quote(&[43; 32], expiry, &legs), Some(expected));
    assert_ne!(quote(&[42; 32], expiry - 1, &legs), Some(expected));
    assert!(quote(&[42; 32], 0, &legs).is_none());
    assert!(quote(&[42; 32], expiry, &[legs[0]; 2]).is_none());
    for bad in [
        ExecutePool5JoinSplitArgs {
            relayer_fee: 1,
            ..a
        },
        ExecutePool5JoinSplitArgs {
            public_withdraw_amount: 1,
            ..a
        },
        ExecutePool5JoinSplitArgs {
            pub_asset: [1; 32],
            ..a
        },
        ExecutePool5JoinSplitArgs { decimals: 1, ..a },
        ExecutePool5JoinSplitArgs { nf1: a.nf0, ..a },
        ExecutePool5JoinSplitArgs {
            cm_out0: [0; 32],
            ..a
        },
    ] {
        assert!(capsule(&bad).is_none());
    }
}
