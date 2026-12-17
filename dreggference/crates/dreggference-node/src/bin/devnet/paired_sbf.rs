// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local signed execution for paired browser captures. The pool's program
//! and genesis arguments match the browser's domain, on an isolated bank.
use super::super::{confirmed_joinsplit_event, JoinSplitRequest};
use dreggference_sdk::{
    coreceipt_flash::{
        ix_deposit_pool5_note, ix_execute_pool5_joinsplit, ix_init_pool5, pool5_asset_vault_pda,
        pool5_nullifier_pda, pool5_pda, pool5_token_vault_pda,
    },
    dregg_mint_address, ix_init_config, loader_program_address,
    pool_tab::{
        ix_zk_freeze_vk, ix_zk_verify_crank_auto, payword::sbf_key_digest, zk_stage_packets_v1,
        zk_stage_pda, zk_stage_verified, zk_vk_frozen, zk_vk_packets_v1, zk_vk_pda,
    },
    program_data_address, token_2022_program_address,
};
use dreggference_wire::{
    anon_pool::ZK_RECEIPT_TIER,
    coreceipt_flash::{coreceipt_fill_d12_vk, DepositPool5NoteArgs, InitPool5Args},
    pool5::{pool5_scope, DrgPool5Note, Pool5AssetVault, Pool5State},
    pool5_joinsplit::{pool5_joinsplit_sbf_vk, ExecutePool5JoinSplitArgs},
    protocol::{InitConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS},
};
use dsig_solana_wire::wprg::VkView;
use litesvm::LiteSVM;
use panzk_passkey_wasm::pool5::{pool5_spend_vk, Pool5DepthMode};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::str::FromStr;
#[path = "../../../../dreggference-sdk/tests/support/mint22.rs"]
mod mint22;
#[path = "../../../../dreggference-sdk/tests/support/v1.rs"]
mod v1;
use mint22::{create_token22_account, set_token22_mint, token22_balance};
use v1::Cost;

const SOL: u64 = 1_000_000_000;
pub(super) struct Bank {
    svm: LiteSVM,
    program: Address,
    verifier: Address,
    pool: [u8; 32],
    relayer: Keypair,
    vk: Address,
    note: DrgPool5Note,
}

impl Bank {
    pub(super) fn funded(deposit: &[u8], scope: [u8; 32]) -> Self {
        let note = DrgPool5Note::from_preimage(deposit.try_into().unwrap()).unwrap();
        assert_eq!(note.amount, 25_000_000);
        assert_eq!(note.asset_id, [3; 32]);
        let program = Address::from_str("4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a").unwrap();
        let verifier = Address::from_str("BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS").unwrap();
        let cluster_genesis = Address::from_str("EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG")
            .unwrap()
            .to_bytes();
        let pool = super::super::hex_decode_fixed::<32>(
            "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a",
        )
        .unwrap();
        assert_eq!(
            pool5_scope(program.as_array(), &cluster_genesis, &pool),
            scope
        );
        let mut svm = LiteSVM::new();
        for (addr, var) in [
            (program, "DREGG_PROGRAM_SO"),
            (verifier, "DSIG_SOLANA_SBF_SO"),
        ] {
            svm.add_program_from_file(addr, std::env::var_os(var).expect(var))
                .unwrap();
        }
        let mut clock = svm.get_sysvar::<Clock>();
        clock.slot = 200;
        svm.set_sysvar(&clock);
        let authority = Keypair::new();
        let relayer = Keypair::new_from_array([7; 32]);
        let depositor = Keypair::new();
        for kp in [&authority, &relayer, &depositor] {
            svm.airdrop(&kp.pubkey(), 200 * SOL).unwrap();
        }
        // Only the genesis mint and loader accounts are supplied by the test.
        let mut data = vec![0; 45];
        data[..4].copy_from_slice(&3u32.to_le_bytes());
        data[12] = 1;
        data[13..].copy_from_slice(authority.pubkey().as_ref());
        svm.set_account(
            program_data_address(&program),
            Account {
                lamports: 10_000_000,
                data,
                owner: loader_program_address(),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let dregg = dregg_mint_address();
        set_token22_mint(&mut svm, dregg, 6);
        let mint = Address::new_from_array(note.asset_id);
        set_token22_mint(&mut svm, mint, 6);
        let source = create_token22_account(&mut svm, mint, depositor.pubkey(), note.amount);
        let treasury = Address::new_unique();
        svm.airdrop(&treasury, SOL).unwrap();
        let mut cost = Cost::default();
        cost.send(
            &mut svm,
            &authority,
            &[ix_init_config(
                &program,
                &authority.pubkey(),
                &InitConfigArgs {
                    col_dispute_program_id: verifier.to_bytes(),
                    dregg_mint: dregg.to_bytes(),
                    builder_treasury: treasury.to_bytes(),
                    treasury_bps: DEFAULT_TREASURY_BPS,
                    slash_bps: DEFAULT_SLASH_BPS,
                    unbond_slots: MIN_UNBOND_SLOTS,
                    challenge_window_slots: 16,
                    max_bond_cap: 100 * SOL,
                    min_operator_bond: SOL,
                    dregg_decimals: 6,
                },
            )],
        );
        let (payload, digest) = pool5_joinsplit_sbf_vk(12, dreggference_wire::pool5_joinsplit::POOL5_JOINSPLIT_SOLANA_FORM).unwrap();
        let salt = [0xd1; 32];
        let vk = zk_vk_pda(&verifier, &authority.pubkey(), &salt);
        for packet in zk_vk_packets_v1(&verifier, &authority.pubkey(), &salt, payload).unwrap() {
            cost.send(&mut svm, &authority, &packet);
        }
        for _ in 0..32 {
            if zk_vk_frozen(&svm.get_account(&vk).unwrap().data) {
                break;
            }
            cost.send(
                &mut svm,
                &authority,
                &[ix_zk_freeze_vk(&verifier, &authority.pubkey(), &salt)],
            );
        }
        assert!(zk_vk_frozen(&svm.get_account(&vk).unwrap().data));
        cost.send(
            &mut svm,
            &authority,
            &[ix_init_pool5(
                &program,
                &authority.pubkey(),
                &InitPool5Args {
                    pool_id: pool,
                    cluster_genesis,
                    verifier_program: verifier.to_bytes(),
                    spend_vk_digest: pool5_spend_vk(Pool5DepthMode::ProductionD12).1,
                    coreceipt_fill_vk_digest: coreceipt_fill_d12_vk().1,
                    payword_vk_digest: sbf_key_digest(),
                    joinsplit_vk_digest: digest,
                    association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(6).unwrap().1,
                    depth: 12,
                    min_security_tier: ZK_RECEIPT_TIER,
                },
            )],
        );
        eprintln!("D12 setup {cost:?}");
        let mut cost = Cost::default();
        cost.send(
            &mut svm,
            &depositor,
            &[ix_deposit_pool5_note(
                &program,
                &depositor.pubkey(),
                &pool,
                &DepositPool5NoteArgs { note, decimals: 6 },
                Some((&source, &token_2022_program_address())),
            )],
        );
        assert_eq!(token22_balance(&svm, &source), 0);
        eprintln!("D12 deposit {cost:?}");
        let bank = Self {
            svm,
            program,
            verifier,
            pool,
            relayer,
            vk,
            note,
        };
        bank.check_backing();
        bank
    }

    fn check_backing(&self) {
        let token = pool5_token_vault_pda(&self.program, &self.pool, &self.note.asset_id).0;
        let vault = pool5_asset_vault_pda(&self.program, &self.pool, &self.note.asset_id).0;
        assert_eq!(token22_balance(&self.svm, &token), self.note.amount);
        assert_eq!(
            Pool5AssetVault::unpack(&self.svm.get_account(&vault).unwrap().data)
                .unwrap()
                .liability,
            self.note.amount
        );
    }

    pub(super) fn execute(&mut self, req: &JoinSplitRequest, first: u32) -> ([u8; 32], String) {
        let pool = pool5_pda(&self.program, &self.pool).0;
        let before = self.svm.get_account(&pool).unwrap();
        let previous = Pool5State::load(before.data.as_slice()).unwrap();
        assert_eq!(previous.current_root(), req.stmt.pool_root);
        assert_eq!(previous.next_leaf_index(), first);
        assert_eq!(req.stmt.public_withdraw_amount, 0);
        assert_eq!(req.stmt.relayer_fee, 0);
        let sender = self.relayer.pubkey();
        assert_eq!(req.recipient, sender.to_bytes());
        let mut cost = Cost::default();
        let (payload, digest) = pool5_joinsplit_sbf_vk(12, dreggference_wire::pool5_joinsplit::POOL5_JOINSPLIT_SOLANA_FORM).unwrap();
        assert_eq!(req.proved.vk_digest, digest);
        let tail = VkView::parse(payload)
            .unwrap()
            .wprg
            .scratch_tail_bytes_for_tier(req.tier.tag());
        let salt = req.proved.statements_root;
        let stage = zk_stage_pda(&self.verifier, &sender, &salt);
        for packet in zk_stage_packets_v1(
            &self.verifier,
            &sender,
            &self.vk,
            &salt,
            &req.proved.statements_root,
            req.tier.tag(),
            &req.proved.proof_bytes,
            tail,
            1,
        )
        .unwrap()
        {
            cost.send(&mut self.svm, &self.relayer, &packet);
        }
        let uploads = cost.packets;
        for _ in 0..128 {
            let account = self.svm.get_account(&stage).unwrap();
            if zk_stage_verified(&account.data) {
                break;
            }
            let ix = ix_zk_verify_crank_auto(&self.verifier, &self.vk, &stage);
            cost.send(&mut self.svm, &self.relayer, &[ix]);
        }
        assert!(zk_stage_verified(
            &self.svm.get_account(&stage).unwrap().data
        ));
        let markers = [req.stmt.nf0, req.stmt.nf1]
            .map(|nf| pool5_nullifier_pda(&self.program, &self.pool, &nf).0);
        assert!(markers.iter().all(|nf| self.svm.get_account(nf).is_none()));
        let args = ExecutePool5JoinSplitArgs::from_public(&req.stmt, req.memo_hash, 0);
        let ix = ix_execute_pool5_joinsplit(
            &self.program,
            &sender,
            &self.verifier,
            &stage,
            &self.pool,
            &sender,
            &args,
            None,
        );
        let tx = cost.send_meta(&mut self.svm, &self.relayer, &[ix]);
        assert!(confirmed_joinsplit_event(
            &tx.logs,
            &self.program,
            first,
            &req.stmt,
            &req.memo_hash
        )
        .unwrap());
        assert!(self.svm.get_account(&stage).is_none());
        assert!(markers.iter().all(|nf| self.svm.get_account(nf).is_some()));
        let final_state = self.svm.get_account(&pool).unwrap();
        let final_pool = Pool5State::load(final_state.data.as_slice()).unwrap();
        assert_eq!(final_pool.next_leaf_index(), first + 2);
        self.check_backing();
        eprintln!(
            "D12 opcode 103 uploads={uploads} cranks={} {cost:?}",
            cost.packets - uploads - 1
        );
        (final_pool.current_root(), tx.signature.to_string())
    }
}
