// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Separate custody, one sponsor. After settlement only the encrypted proposals,
//! the authenticated append positions, and a fresh PRF unlock reach each wallet.
use super::*;
use dreggference_sdk::{
    coreceipt_flash::{ix_execute_pool5_joinsplit, JoinSplitSplAccounts},
    dreggfi_router::{
        draw_os_bytes,
        rfq::{Funding, Proposal},
        DreggFiClientWallet as Wallet,
    },
    pool_tab::ix_zk_close_stage,
};
use dreggference_wire::{
    pool5_discovery::TREE_POOL5_L1 as TREE,
    pool5_joinsplit::{pool5_joinsplit_memo_hash, ExecutePool5JoinSplitArgs},
};
use dsig_solana_wire::prover::ProvedSlab;
use panzk_passkey_wasm::pool5::WasmPool5Vault;

#[path = "rfq_consume.rs"]
mod rfq_consume;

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

struct Exit {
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

    fn stage(&self, svm: &mut LiteSVM, proof: ProvedSlab, shrink: bool) -> Address {
        assert_eq!(proof.batch_count, 1);
        assert_eq!(proof.security_tier, ZK_RECEIPT_TIER);
        let key = VkView::parse(self.payload).unwrap();
        let stage = compact::compare(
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
        if shrink {
            rfq_consume::shrink(svm, &self.verifier, self.writer, &stage, &proof.proof_bytes);
        }
        stage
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
        set_token22_mint(svm, asset, 6);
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
        let stage = self.stage(svm, proof, false);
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
    ) -> [Proposal; 2] {
        let [alice, bob] = seeds.map(|s| Wallet::from_webauthn_prf(s, None).unwrap());
        let a = self.fund(svm, tree, assets[0], &alice, DEPOSITS[0]);
        let b = self.fund(svm, tree, assets[1], &bob, DEPOSITS[1]);
        let to_bob = DrgPool5Note::standard(
            a.note.asset_id,
            PRICES[0],
            bob.owner_root(),
            draw_os_bytes().unwrap(),
        );
        let to_alice = DrgPool5Note::standard(
            b.note.asset_id,
            PRICES[1],
            alice.owner_root(),
            draw_os_bytes().unwrap(),
        );
        let left = alice
            .draft_rfq(
                self.scope,
                tree,
                a,
                &bob.descriptor(),
                to_bob,
                to_alice,
                0,
                EXPIRY,
            )
            .unwrap();
        let right = bob
            .draft_rfq(
                self.scope,
                tree,
                b,
                &alice.descriptor(),
                to_alice,
                to_bob,
                1,
                EXPIRY,
            )
            .unwrap();
        let proposals = [left.proposal().clone(), right.proposal().clone()];
        let [pa, pb] = &proposals;
        let qa = left.review(pb, 200).unwrap();
        let qb = right.review(pa, 200).unwrap();
        assert_eq!(qa.digest, qb.digest);
        assert_eq!((qa.pay, qa.receive, qa.change), (to_bob, to_alice, 25));
        assert_eq!((qb.pay, qb.receive, qb.change), (to_alice, to_bob, 50));
        assert!(left.review(pb, EXPIRY + 1).is_err());
        assert!(left.review(pa, 200).is_err());
        let mut forged = pb.clone();
        forged.envelopes[0][100] ^= 1;
        forged.args.memo_hash = pool5_joinsplit_memo_hash(&forged.frames());
        assert!(left.review(&forged, 200).is_err());
        let mut altered = pb.clone();
        altered.args.poi_link_commit1[0] ^= 1;
        assert_ne!(left.review(&altered, 200).unwrap().digest, qa.digest);
        let first = self.stage(svm, left.approve(pb, &qa.digest, 200, TIER).unwrap(), true);
        let second = self.stage(
            svm,
            right.approve(pa, &qb.digest, 200, TIER).unwrap(),
            false,
        );
        let rival = self.exit(svm, tree, &bob, b);
        assert_eq!(rival.args.nf0, pb.args.nf0);
        drop((alice, bob));
        rfq_consume::settle(
            svm,
            self.program,
            self.verifier,
            self.writer,
            [first, second],
            self.pool_id,
            EXPIRY,
            &[pa.args, pb.args],
            rival.stage,
            rival.ix,
        );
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
        for p in &proposals {
            tree.insert(p.args.cm_out0).unwrap();
            tree.insert(p.args.cm_out1).unwrap();
        }
        self.check_root(svm, tree);
        proposals
    }

    pub(super) fn exercise(&self, svm: &mut LiteSVM) {
        let mut tree = SparsePool5Tree::new(12).unwrap();
        let seeds = [draw_os_bytes().unwrap(), draw_os_bytes().unwrap()];
        let assets = [Address::new_unique(), Address::new_unique()];
        let proposals = self.trade(svm, &mut tree, assets, seeds);
        for (side, seed) in seeds.into_iter().enumerate() {
            let wallet = Wallet::from_webauthn_prf(seed, None).unwrap();
            let wasm = WasmPool5Vault::open(seed, None).unwrap();
            for (leg, p) in proposals.iter().enumerate() {
                let first = 2 + 2 * leg as u32;
                let cm = [p.args.cm_out0, p.args.cm_out1];
                let a = tree.opening(first).unwrap().0;
                let b = tree.opening(first + 1).unwrap().0;
                let paths = [&a[..], &b[..]];
                let found = wallet
                    .scan_joinsplit_memos(
                        &self.scope,
                        TREE,
                        &tree.root(),
                        first.into(),
                        &cm,
                        paths,
                        &p.args.memo_hash,
                        p.frames(),
                    )
                    .unwrap();
                let other = wasm
                    .scan_pool5_joinsplit_memos(
                        &self.scope,
                        TREE,
                        &tree.root(),
                        first.into(),
                        &cm,
                        paths,
                        &p.args.memo_hash,
                        p.frames(),
                    )
                    .unwrap();
                assert_eq!((found.len(), other.len()), (1, 1));
                let item = &found[0];
                assert_eq!(item.nullifier, other[0].nullifier);
                assert_eq!(item.note, other[0].note);
                let change = side == leg;
                assert_eq!(item.leaf_idx, u64::from(first) + u64::from(change));
                let expected = if change {
                    DEPOSITS[leg] - PRICES[leg]
                } else {
                    PRICES[leg]
                };
                assert_eq!(item.note.amount, expected);
                assert_eq!(item.note.asset_id, assets[leg].to_bytes());
                let funding = Funding {
                    note: item.note,
                    index: item.leaf_idx.try_into().unwrap(),
                };
                let exit = self.exit(svm, &tree, &wallet, funding);
                assert_eq!(exit.args.nf0, item.nullifier);
                send_meta(svm, &[exit.ix], self.writer, &[self.writer]);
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
    // Independently assembled 305-byte bodies, LE expiry and cast keccak.
    let expected = [
        23, 209, 2, 23, 35, 222, 246, 72, 86, 127, 173, 15, 126, 75, 83, 72, 145, 50, 248, 225,
        187, 38, 62, 45, 211, 30, 54, 242, 157, 150, 218, 98,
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
