// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Opt-in public lock. The close has no verifier. Subsequent exits still pay
//! for ordinary private proofs under the fixture's banked JoinSplit key.
use super::*;
use dreggference_sdk::pool5_short::{
    ix_close, recover_outputs, ShortClose, ShortLease, WorkerLocks,
};
use dreggference_wire::anon_pool::PoolNullifierRecord;

impl Fixture<'_> {
    pub(crate) fn exercise_short(&self, svm: &mut LiteSVM) {
        let seeds = [draw_os_bytes().unwrap(), draw_os_bytes().unwrap()];
        let [worker, buyer] = seeds.map(|s| Wallet::from_webauthn_prf(s, None).unwrap());
        let mut payer = ShieldedPayWordPayer::new(
            draw_os_bytes().unwrap(),
            self.scope,
            12,
            1_000,
            EXPIRY,
            worker.owner_root(),
            buyer.owner_root(),
        )
        .unwrap();
        let terms = *payer.terms();
        let salt = draw_os_bytes().unwrap();
        let worker_seed = draw_os_bytes().unwrap();
        let refund_seed = draw_os_bytes().unwrap();
        let mint = Address::new_unique();
        let asset = mint.to_bytes();
        let locks = WorkerLocks::derive(&self.scope, &terms, &salt, &worker_seed);
        let buyer_lease =
            ShortLease::new(self.scope, asset, terms, salt, &locks, &refund_seed).unwrap();
        let note = buyer_lease.note();
        assert!(!note.is_standard());
        assert_ne!(note.app_tag, terms.app_tag());
        assert_ne!(note.owner_root, buyer.owner_root());
        assert_ne!(note.owner_root, worker.owner_root());

        let mut tree = SparsePool5Tree::new(12).unwrap();
        let depositor = Keypair::new();
        svm.airdrop(&depositor.pubkey(), SOL).unwrap();
        set_token22_mint(svm, mint, 6);
        let source = create_token22_account(svm, mint, depositor.pubkey(), 12_000);
        let deposit = ix_deposit_pool5_note(
            &self.program,
            &depositor.pubkey(),
            &self.pool_id,
            &DepositPool5NoteArgs { note, decimals: 6 },
            Some((&source, &token_2022_program_address())),
        );
        send_meta(svm, &[deposit], &depositor, &[&depositor]);
        assert_eq!(token22_balance(svm, &source), 0);
        let (index, _) = tree.insert(note.commitment()).unwrap();
        self.check_root(svm, &tree);
        let vault = pool5_asset_vault_pda(&self.program, &self.pool_id, &asset).0;
        let liability = |svm: &LiteSVM| {
            Pool5AssetVault::unpack(&svm.get_account(&vault).unwrap().data)
                .unwrap()
                .liability
        };
        assert_eq!(liability(svm), 12_000);
        let nf = buyer_lease.nullifier(index);
        let marker = pool5_nullifier_pda(&self.program, &self.pool_id, &nf).0;
        assert!(svm.get_account(&marker).is_none());
        let path = tree.opening(index).unwrap().0;
        // No buyer timeout opening or spend credential goes to the worker.
        let worker_lease = ShortLease::from_locks(
            self.scope,
            asset,
            terms,
            salt,
            &locks,
            buyer_lease.refund_lock(),
        )
        .unwrap();
        assert_eq!(worker_lease.note(), note);
        for wallet in [&worker, &buyer] {
            assert!(
                wallet
                    .prove_d12_exit(
                        self.scope,
                        &tree,
                        Funding { note, index },
                        Address::new_unique().to_bytes(),
                        self.writer.pubkey().to_bytes(),
                        6,
                        TIER,
                    )
                    .is_err(),
                "typed funding lock is not a standard exit"
            );
        }
        drop((worker, buyer));

        let mut verifier = ShieldedPayWordVerifier::new(terms, self.scope, 16).unwrap();
        let earlier = payer.issue_tick(4).unwrap();
        let earned = payer.issue_tick(5).unwrap();
        assert_eq!(
            verifier.verify_wire_tick(&earned.to_wire_bytes()).unwrap(),
            5
        );
        let claim = worker_lease
            .collect(index, &path, 5, earned.preimage, &worker_seed)
            .unwrap();
        let timeout = buyer_lease.refund(index, &path, refund_seed).unwrap();
        let packet = |args: &ShortClose<'_>| {
            ix_close(&self.program, &self.writer.pubkey(), &self.pool_id, args)
        };
        let payment = packet(&claim);
        let refund = packet(&timeout);
        assert_eq!(payment.accounts, refund.accounts);
        assert_eq!(payment.accounts[2].pubkey, marker);
        assert_eq!(payment.accounts.len(), 4);
        let refuse = |svm: &mut LiteSVM, ix: &Instruction| {
            let pool = pool5_pda(&self.program, &self.pool_id).0;
            let before = [pool, marker, vault].map(|a| svm.get_account(&a));
            let failed = send_err(svm, std::slice::from_ref(ix), self.writer, &[self.writer]);
            assert_eq!(before, [pool, marker, vault].map(|a| svm.get_account(&a)));
            failed
        };
        // Buyer has every PayWord, including the earlier valid tick. The
        // disclosed worker opening authorizes only the frozen terminal tick.
        let mut stale = claim;
        stale.tick = 4;
        stale.tick_preimage = earlier.preimage;
        expect_custom(
            &refuse(svm, &packet(&stale)),
            DreggError::Pool5Invalid as u32,
            "earlier tick",
        );
        let mut bad_path = payment.clone();
        *bad_path.data.last_mut().unwrap() ^= 1;
        expect_custom(
            &refuse(svm, &bad_path),
            DreggError::AnonPoolUnknownRoot as u32,
            "unrecognized membership path",
        );
        let mut wrong_marker = payment.clone();
        wrong_marker.accounts[2].pubkey = Address::new_unique();
        expect_custom(
            &refuse(svm, &wrong_marker),
            DreggError::InvalidPda as u32,
            "wrong marker",
        );
        warp_slot(svm, EXPIRY - 1);
        expect_custom(
            &refuse(svm, &refund),
            DreggError::Pool5Invalid as u32,
            "early timeout",
        );

        // Race both orders from the same funded snapshot. A timeout at the
        // deadline can still beat a worker that already delivered service.
        warp_slot(svm, EXPIRY);
        let mut other = svm.clone();
        let mut refund_cost = Cost::default();
        refund_cost.send(&mut other, self.writer, std::slice::from_ref(&refund));
        let [None, Some(full)] = timeout.outputs().unwrap() else {
            panic!("timeout outputs")
        };
        assert_eq!(full.amount, 12_000);
        let mut other_tree = tree.clone();
        let first = other_tree.insert(full.commitment()).unwrap().0;
        self.check_root(&other, &other_tree);
        assert_eq!(
            recover_outputs(
                &buyer_lease,
                index,
                EXPIRY,
                &refund.data,
                first,
                &other_tree
            ),
            Some([None, Some((first, full))])
        );
        expect_custom(
            &refuse(&mut other, &payment),
            DreggError::NullifierAlreadySpent as u32,
            "late worker",
        );
        let timeout_marker = other.get_account(&marker).unwrap();
        let timeout_first = first;
        drop(other);

        let mut cost = Cost::default();
        let sponsor_before = svm.get_balance(&self.writer.pubkey()).unwrap();
        cost.send(svm, self.writer, std::slice::from_ref(&payment));
        let marker_acc = svm.get_account(&marker).unwrap();
        assert_eq!(marker_acc.owner, self.program);
        let record = PoolNullifierRecord::unpack(&marker_acc.data).unwrap();
        assert_eq!(
            (record.pool_id, record.nullifier, record.spent_slot),
            (self.pool_id, nf, EXPIRY)
        );
        let charged = sponsor_before - svm.get_balance(&self.writer.pubkey()).unwrap();
        assert_eq!(charged, cost.fees + marker_acc.lamports);
        eprintln!(
            "public D12 collection {cost:?} marker={} fee={} timeout {refund_cost:?}",
            marker_acc.lamports,
            charged - marker_acc.lamports
        );
        assert_eq!(liability(svm), 12_000);
        for ix in [&payment, &refund] {
            expect_custom(
                &refuse(svm, ix),
                DreggError::NullifierAlreadySpent as u32,
                "second close",
            );
        }

        // Recover from the public instruction alone, without discovery memos.
        // The mirror's independently computed root must match the bank.
        let observed = ShortClose::decode(&payment.data[1..]).unwrap();
        assert_eq!(observed.check(&self.scope, EXPIRY).unwrap().nullifier, nf);
        let outputs = observed.outputs().unwrap().map(Option::unwrap);
        let first = tree.len();
        for note in outputs {
            tree.insert(note.commitment()).unwrap();
        }
        self.check_root(svm, &tree);
        // A spent marker alone cannot reconstruct this close. At the
        // same slot the two forks burn the same input, but their actual
        // append roots distinguish collection from a full refund.
        assert_eq!(first, timeout_first);
        assert_ne!(tree.root(), other_tree.root());
        eprintln!(
            "short close slot={EXPIRY} same_marker={} distinct_roots=true",
            marker_acc == timeout_marker
        );
        for (packet, wrong_tree) in [(&payment, &other_tree), (&refund, &tree)] {
            assert!(
                recover_outputs(&buyer_lease, index, EXPIRY, &packet.data, first, wrong_tree)
                    .is_none()
            );
        }
        let funding = recover_outputs(&buyer_lease, index, EXPIRY, &payment.data, first, &tree)
            .unwrap()
            .map(|hit| {
                let (index, note) = hit.unwrap();
                Funding { note, index }
            });
        let mut left = 12_000;
        for ((seed, input), amount) in seeds.into_iter().zip(funding).zip([5_000, 7_000]) {
            let wallet = Wallet::from_webauthn_prf(seed, None).unwrap();
            assert_eq!(input.note.owner_root, wallet.owner_root());
            assert_eq!(input.note.amount, amount);
            let mut exit = self.exit(svm, &tree, &wallet, input);
            exit.cost.send(svm, self.writer, &[exit.ix]);
            assert_eq!(token22_balance(svm, &exit.destination), amount);
            assert!(svm.get_account(&exit.stage).is_none());
            tree.insert(exit.args.cm_out0).unwrap();
            tree.insert(exit.args.cm_out1).unwrap();
            self.check_root(svm, &tree);
            left -= amount;
            assert_eq!(liability(svm), left);
            eprintln!(
                "public lease D12 exit {amount} liability={left} {:?}",
                exit.cost
            );
        }
        assert_eq!(left, 0);
    }
}
