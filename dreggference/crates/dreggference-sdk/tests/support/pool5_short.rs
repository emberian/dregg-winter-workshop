// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Opt-in public lock. The close has no verifier. Subsequent exits still pay
//! for ordinary private proofs under the fixture's banked JoinSplit key.
use super::*;
use dreggference_sdk::pool5_short::{
    ix_close, recover_outputs, ClosedLease, ShortClose, ShortLease, WorkerLocks,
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

        let live_root = |vm: &LiteSVM| {
            let pool = vm
                .get_account(&pool5_pda(&self.program, &self.pool_id).0)
                .unwrap();
            assert_eq!(pool.owner, self.program);
            Pool5State::load(pool.data).unwrap().current_root()
        };
        // A third party duplicates a possible public output before the
        // close. The commitment alone now points at two positions.
        let mut drift = svm.clone();
        let mut mirror = tree.clone();
        let dupe = buyer_lease.outputs_at(index, 5).unwrap()[0].unwrap();
        let dupe_source = create_token22_account(&mut drift, mint, depositor.pubkey(), dupe.amount);
        let copy = ix_deposit_pool5_note(
            &self.program,
            &depositor.pubkey(),
            &self.pool_id,
            &DepositPool5NoteArgs {
                note: dupe,
                decimals: 6,
            },
            Some((&dupe_source, &token_2022_program_address())),
        );
        send_meta(&mut drift, &[copy], &depositor, &[&depositor]);
        let earlier_index = mirror.insert(dupe.commitment()).unwrap().0;
        // Original close uses a still-recognized, older root.
        send_meta(
            &mut drift,
            std::slice::from_ref(&payment),
            self.writer,
            &[self.writer],
        );
        let acc = drift.get_account(&marker).unwrap();
        let drift_close = ClosedLease::observe(
            &worker_lease,
            index,
            &self.program,
            &[0x72; 32],
            &self.pool_id,
            (&marker, &acc.owner, &acc.data),
        )
        .unwrap();
        assert!(drift_close
            .restore_tree(tree.clone(), &live_root(&drift))
            .is_none());
        let mirror = drift_close
            .restore_tree(mirror, &live_root(&drift))
            .unwrap();
        self.check_root(&drift, &mirror);
        assert_eq!(drift_close.first_output(), earlier_index + 1);
        assert_eq!(
            drift_close.locate(&mirror.root(), &mirror).unwrap()[0],
            Some((earlier_index + 1, dupe))
        );
        drop(drift);

        // Race both orders from the same funded snapshot. A timeout at the
        // deadline can still beat a worker that already delivered service.
        warp_slot(svm, EXPIRY);
        // A second close in the same packet fails after the first has
        // written the marker. Neither the journal nor the pool may advance.
        let pool = pool5_pda(&self.program, &self.pool_id).0;
        let prior = [pool, marker, vault].map(|key| svm.get_account(&key));
        let late = send_err(
            svm,
            &[payment.clone(), refund.clone()],
            self.writer,
            &[self.writer],
        );
        expect_custom(
            &late,
            DreggError::NullifierAlreadySpent as u32,
            "late failure",
        );
        assert_eq!(
            [pool, marker, vault].map(|key| svm.get_account(&key)),
            prior
        );
        let mut other = svm.clone();
        let mut refund_cost = Cost::default();
        refund_cost.send(&mut other, self.writer, std::slice::from_ref(&refund));
        let read = |address: &Address, owner: &Address, data: &[u8]| {
            ClosedLease::observe(
                &worker_lease,
                index,
                &self.program,
                &[0x72; 32],
                &self.pool_id,
                (address, owner, data),
            )
        };
        let timeout_marker = other.get_account(&marker).unwrap();
        let expired = read(&marker, &timeout_marker.owner, &timeout_marker.data).unwrap();
        let mut other_tree = expired
            .restore_tree(tree.clone(), &live_root(&other))
            .unwrap();
        expect_custom(
            &refuse(&mut other, &payment),
            DreggError::NullifierAlreadySpent as u32,
            "late worker",
        );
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

        // Rebuild the mirror from the marker without either transaction.
        // The legacy packet reader below is only a differential control.
        let first = tree.len();
        let earned = read(&marker, &marker_acc.owner, &marker_acc.data).unwrap();
        assert!(earned
            .restore_tree(tree.clone(), &live_root(&other))
            .is_none());
        let mut tree = earned.restore_tree(tree, &live_root(svm)).unwrap();
        // The spent prefix cannot distinguish competing outcomes. The
        // opcode-specific suffix is authenticated by the same bank read.
        assert_ne!(tree.root(), other_tree.root());
        assert_eq!(marker_acc.data.len(), 152);
        assert_eq!(&marker_acc.data[..145], &timeout_marker.data[..145]);
        assert_ne!(marker_acc.data[145..], timeout_marker.data[145..]);
        assert_eq!(
            (earned.tick(), expired.tick(), earned.slot(), expired.slot()),
            (5, 0, EXPIRY, EXPIRY)
        );
        assert_eq!(earned.first_output(), first);
        assert_eq!(expired.first_output(), first);
        assert!(read(&Address::new_unique(), &marker_acc.owner, &marker_acc.data).is_none());
        assert!(read(&marker, &Address::new_unique(), &marker_acc.data).is_none());
        let mut old = marker_acc.data.clone();
        old[145..].fill(0);
        assert!(read(&marker, &marker_acc.owner, &old).is_none());
        let mut early = timeout_marker.data.clone();
        early[136..144].copy_from_slice(&(EXPIRY - 1).to_le_bytes());
        assert!(read(&marker, &timeout_marker.owner, &early).is_none());
        for offset in [0, 8, 40, 72, 104, 144, 145, 146, 147, 151] {
            let mut bad = marker_acc.data.clone();
            bad[offset] ^= 0x80;
            assert!(read(&marker, &marker_acc.owner, &bad).is_none());
        }
        for (receipt, packet, right, wrong) in [
            (earned, &payment, &tree, &other_tree),
            (expired, &refund, &other_tree, &tree),
        ] {
            assert!(receipt.locate(&right.root(), wrong).is_none());
            assert!(receipt.locate(&wrong.root(), wrong).is_none());
            assert!(
                recover_outputs(&buyer_lease, index, EXPIRY, &packet.data, first, wrong).is_none()
            );
            let from_marker = receipt.locate(&right.root(), right).unwrap();
            assert_eq!(
                Some(from_marker),
                recover_outputs(&buyer_lease, index, EXPIRY, &packet.data, first, right)
            );
        }
        drop((payment, refund));
        // The closing sponsor is gone. Each owner can start a new wallet
        // and choose a different fee payer without the successful packet.
        self.cold_exit(
            &mut other,
            &mut other_tree,
            &buyer_lease,
            index,
            1,
            seeds[1],
            12_000,
        );
        assert_eq!(liability(&other), 0);
        self.cold_exit(svm, &mut tree, &worker_lease, index, 0, seeds[0], 5_000);
        assert_eq!(liability(svm), 7_000);
        self.cold_exit(svm, &mut tree, &buyer_lease, index, 1, seeds[1], 7_000);
        assert_eq!(liability(svm), 0);
    }

    fn cold_exit(
        &self,
        svm: &mut LiteSVM,
        tree: &mut SparsePool5Tree,
        lease: &ShortLease,
        index: u32,
        role: usize,
        seed: [u8; 32],
        expected: u64,
    ) {
        let marker = pool5_nullifier_pda(&self.program, &self.pool_id, &lease.nullifier(index)).0;
        let account = svm.get_account(&marker).unwrap();
        assert!(!account.executable && account.lamports > 0);
        let close = ClosedLease::observe(
            lease,
            index,
            &self.program,
            &[0x72; 32],
            &self.pool_id,
            (&marker, &account.owner, &account.data),
        )
        .unwrap();
        let pool = svm
            .get_account(&pool5_pda(&self.program, &self.pool_id).0)
            .unwrap();
        assert_eq!(pool.owner, self.program);
        let root = Pool5State::load(pool.data).unwrap().current_root();
        use dreggference_sdk::pool5_short::LeaseRole;
        let wallet = Wallet::from_webauthn_prf(seed, None).unwrap();
        let who = if role == 0 {
            LeaseRole::Worker
        } else {
            LeaseRole::Buyer
        };
        assert!(close
            .spendable(who, &wallet, &root, tree, |_| None)
            .is_none());
        let (index, note) = close
            .spendable(who, &wallet, &root, tree, |k| {
                Some(svm.get_account(k).is_some())
            })
            .unwrap();
        assert_eq!(note.owner_root, wallet.owner_root());
        assert_eq!(note.amount, expected);
        let nf = wallet.compute_nullifier(&note.commitment(), u64::from(index), &self.scope);
        let spent = pool5_nullifier_pda(&self.program, &self.pool_id, &nf).0;
        assert!(svm.get_account(&spent).is_none());
        let sponsor = Keypair::new();
        svm.airdrop(&sponsor.pubkey(), 10 * SOL).unwrap();
        let replacement = Fixture {
            writer: &sponsor,
            ..*self
        };
        let mut exit = replacement.exit(svm, tree, &wallet, Funding { note, index });
        exit.cost.send(svm, &sponsor, &[exit.ix]);
        assert_eq!(token22_balance(svm, &exit.destination), expected);
        assert!(svm.get_account(&exit.stage).is_none());
        assert_eq!(svm.get_account(&spent).unwrap().owner, self.program);
        tree.insert(exit.args.cm_out0).unwrap();
        tree.insert(exit.args.cm_out1).unwrap();
        self.check_root(svm, tree);
        // Membership persists after unrelated appends and a successful spend.
        assert_eq!(
            close.locate(&tree.root(), tree).unwrap()[role],
            Some((index, note))
        );
        assert!(close
            .spendable(who, &wallet, &tree.root(), tree, |k| Some(
                svm.get_account(k).is_some()
            ))
            .is_none());
        eprintln!(
            "cold public lease exit {expected} tick={} first={} {:?}",
            close.tick(),
            close.first_output(),
            exit.cost
        );
    }
}
