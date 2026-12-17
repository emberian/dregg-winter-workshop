// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Devnet core-program upgrade, replayed over the live accounts.
//!
//! `fixtures/devnet-upgrade/live.json` is the state the wallet journeys read, recorded read-only
//! from Devnet by `dreggfi-devnetd upgrade-fixtures` (see
//! `dreggference_node::program_upgrade`). The test places every recorded account at its live
//! address, the image in `DREGG_PROGRAM_SO` at the live core program id and the live verifier
//! image (`DSIG_SOLANA_SBF_SO`, checked against the SHA-256 read from the cluster) at the live
//! verifier id, sets the clock to the recorded slot, and then runs the journeys against that
//! state with proofs from the repository's provers:
//!
//! 1. `DEPOSIT_POOL5_NOTE` (97) of live Devnet USDC into the live pool, through its live asset and
//!    token vaults;
//! 2. `EXECUTE_POOL5_JOINSPLIT` (103) spending that note against the live tree, verified by the
//!    live verifier under the live frozen JoinSplit key, paying a public withdrawal and the relayer
//!    fee out of the live token vault;
//! 3. `SETTLE_OR_REFUND_POOL5_PAYWORD` (102) closing a freshly deposited channel at five ticks under
//!    the live frozen PayWord key;
//! 4. `ASSERT_SPINE_TIP` (81) on the live Spine vault;
//! 5. the way back: the saved pre-upgrade image (`DREGG_PROGRAM_LIVE_SO`) put back over the state
//!    the new image wrote, taking one more deposit.
//!
//! Every live account each instruction reads must parse under the new image for these to pass; a
//! layout change would surface here as a refusal of the live bytes.
//!
//! `built_image_answers_the_recorded_arms` reads the built image's answer to one empty instruction
//! per opcode, the table `dreggfi-devnetd program-arms` compares the deployed program with.

use std::path::PathBuf;

use dreggference_node::chain::derive_ata;
use dreggference_node::program_upgrade::{
    format_arms, recorded_images, registered_key, sha256_hex, LiveFixture, EXPECTED_ARMS,
};
use dreggference_sdk::coreceipt_flash::{
    ix_deposit_pool5_note, ix_execute_pool5_joinsplit, ix_settle_or_refund_pool5_payword,
    pool5_asset_vault_pda, pool5_nullifier_pda, pool5_token_vault_pda, JoinSplitSplAccounts,
};
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, ix_zk_verify_crank_auto, zk_stage_packets_v1, zk_stage_pda, zk_stage_verified,
};
use dreggference_sdk::spine_vault::{ix_assert_spine_tip, spine_tip_pda, SpineOutbox};
use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
use dreggference_wire::coreceipt_flash::{DepositPool5NoteArgs, SettleOrRefundPool5PayWordArgs};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_off, pool5_owner_root, pool5_pk_prf, DrgPool5Note, Pool5AssetVault,
    Pool5State, POOL5_QUAD_ZERO_HASHES,
};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_memo_hash, prove_pool5_joinsplit_sbf, ExecutePool5JoinSplitArgs,
    Pool5JoinSplitForm, Pool5JoinSplitInput, Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
};
use dreggference_wire::pool5_payword::{
    pool5_payword_binding, Pool5PayWordSettleWitness, ShieldedPayWordPayer,
    ShieldedPayWordVerifier, PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
};
use dreggference_wire::pool_spend::{quad_path_root, QuadStep};
use dreggference_wire::spine_vault::{SpineBlock, SpineNftTree, SpineObject, ZkSpineVault};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::wprg::VkView;
use litesvm::types::TransactionMetadata;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use spl_token_interface::state::{Account as TokenAccount, AccountState, Mint};

const SOL: u64 = 1_000_000_000;

fn fixture() -> LiveFixture {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/devnet-upgrade/live.json");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).unwrap()
}

/// The image in `var`, required to be the recorded one: the built core image, or the live verifier.
fn image(var: &str) -> (PathBuf, Vec<u8>) {
    let path = PathBuf::from(std::env::var_os(var).unwrap_or_else(|| panic!("set {var}")));
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    (path, bytes)
}

fn built_core() -> PathBuf {
    let (path, bytes) = image("DREGG_PROGRAM_SO");
    let (sha, len, _) = recorded_images()
        .into_iter()
        .find(|(_, _, name)| *name == "dreggference_program.so")
        .expect("deploy/SHA256SUMS records the built image");
    assert_eq!(
        (sha256_hex(&bytes).as_str(), bytes.len()),
        (sha, len),
        "{} is not the image recorded in dreggference-program/deploy/SHA256SUMS",
        path.display()
    );
    path
}

fn send(svm: &mut LiteSVM, payer: &Keypair, signers: &[&Keypair], ixs: &[Instruction]) -> TransactionMetadata {
    svm.expire_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), signers, svm.latest_blockhash(), Some(1_400_000)).unwrap();
    assert!(tx.message.serialize().len() + 64 * tx.signatures.len() <= 4096);
    svm.send_transaction(tx).unwrap_or_else(|e| {
        panic!("opcode {} failed: {:?}\n{}", ixs.last().unwrap().data[0], e.err, e.meta.logs.join("\n"))
    })
}

#[test]
fn built_image_answers_the_recorded_arms() {
    let program = Address::new_from_array([0x4d; 32]);
    let mut svm = LiteSVM::new();
    svm.add_program_from_file(program, built_core()).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), SOL).unwrap();
    let answers: Vec<String> = (0..=255u8)
        .map(|op| {
            svm.expire_blockhash();
            let ix = dreggference_node::program_upgrade::arm_probe(&program, op);
            let tx = build_zk_tx_v1(&[ix], &payer.pubkey(), &[&payer], svm.latest_blockhash(), None).unwrap();
            match svm.send_transaction(tx) {
                Ok(_) => "ok".to_owned(),
                Err(e) => {
                    let shown = format!("{:?}", e.err);
                    match shown.strip_prefix("InstructionError(0, ").and_then(|s| s.strip_suffix(')')) {
                        Some(inner) => inner.to_owned(),
                        None => shown,
                    }
                }
            }
        })
        .collect();
    let table = format_arms(&answers);
    assert!(
        table == EXPECTED_ARMS,
        "dreggference-program/deploy/arms.tsv differs from the built image; the image answers:\n{table}"
    );
}

/// The opening of the last leaf the pool inserted, read off its frontier: at every level the
/// siblings to the left are the frontier's, those to the right are empty subtrees.
fn last_leaf_opening(pool: &Pool5State<Vec<u8>>, leaf: &[u8; 32]) -> (u32, Vec<QuadStep>) {
    let b = pool.as_bytes();
    let idx = pool.next_leaf_index() - 1;
    let path: Vec<QuadStep> = (0..usize::from(pool.depth()))
        .map(|lvl| {
            let position = ((idx >> (2 * lvl)) & 3) as u8;
            let f = pool5_off::FRONTIER + lvl * 96;
            let mut siblings = [POOL5_QUAD_ZERO_HASHES[lvl]; 3];
            for (s, i) in (0..4u8).filter(|i| *i != position).enumerate() {
                if i < position {
                    siblings[s] = b[f + 32 * usize::from(i)..f + 32 * usize::from(i) + 32].try_into().unwrap();
                }
            }
            QuadStep { position, siblings }
        })
        .collect();
    assert_eq!(quad_path_root(leaf, &path), pool.current_root(), "frontier opening of leaf {idx}");
    (idx, path)
}

struct Live {
    svm: LiteSVM,
    fx: LiveFixture,
    program: Address,
    verifier: Address,
    pool_id: [u8; 32],
    pool: Address,
    scope: [u8; 32],
}

impl Live {
    fn load() -> Self {
        let fx = fixture();
        let program: Address = fx.program.parse().unwrap();
        let verifier: Address = fx.verifier.parse().unwrap();
        let (vpath, vbytes) = image("DSIG_SOLANA_SBF_SO");
        assert_eq!(
            (sha256_hex(&vbytes), vbytes.len()),
            (fx.verifier_sha256.clone(), fx.verifier_len),
            "{} is not the live verifier image",
            vpath.display()
        );
        let mut svm = LiteSVM::new();
        svm.add_program_from_file(program, built_core()).unwrap();
        svm.add_program_from_file(verifier, vpath).unwrap();
        for a in &fx.accounts {
            let account = Account {
                lamports: a.lamports,
                data: a.bytes().unwrap(),
                owner: a.owner().unwrap(),
                executable: a.executable,
                rent_epoch: a.rent_epoch,
            };
            svm.set_account(a.address().unwrap(), account).unwrap();
        }
        let mut clock = svm.get_sysvar::<Clock>();
        clock.slot = fx.slot;
        clock.epoch = fx.epoch;
        clock.unix_timestamp = fx.unix_timestamp;
        svm.set_sysvar::<Clock>(&clock);
        let pool: Address = fx.account("pool").unwrap().address().unwrap();
        let mut pool_id = [0u8; 32];
        hex::decode_to_slice(&fx.pool_id, &mut pool_id).unwrap();
        let state = Pool5State::load(svm.get_account(&pool).unwrap().data).expect("live pool parses");
        assert_eq!(state.pool_id(), &pool_id);
        assert_eq!(state.verifier_program(), verifier.as_array());
        let scope = state.pool_scope(program.as_array());
        Self { svm, fx, program, verifier, pool_id, pool, scope }
    }

    fn pool(&self) -> Pool5State<Vec<u8>> {
        Pool5State::load(self.svm.get_account(&self.pool).unwrap().data).expect("pool parses")
    }

    fn vault(&self, mint: &Address) -> Pool5AssetVault {
        let (addr, _) = pool5_asset_vault_pda(&self.program, &self.pool_id, mint.as_array());
        Pool5AssetVault::unpack(&self.svm.get_account(&addr).unwrap().data).expect("live vault parses")
    }

    fn token_balance(&self, addr: &Address) -> u64 {
        TokenAccount::unpack(&self.svm.get_account(addr).unwrap().data).unwrap().amount
    }

    fn token_account(&mut self, mint: &Address, owner: &Address, token_program: &Address, amount: u64) -> Address {
        let addr = derive_ata(owner, mint, token_program);
        let state = TokenAccount {
            mint: *mint,
            owner: *owner,
            amount,
            delegate: COption::None,
            state: AccountState::Initialized,
            is_native: COption::None,
            delegated_amount: 0,
            close_authority: COption::None,
        };
        let mut data = vec![0u8; TokenAccount::LEN];
        TokenAccount::pack(state, &mut data).unwrap();
        let lamports = self.svm.minimum_balance_for_rent_exemption(TokenAccount::LEN);
        self.svm
            .set_account(addr, Account { lamports, data, owner: *token_program, executable: false, rent_epoch: 0 })
            .unwrap();
        addr
    }

    /// Stage `proof` under the live frozen key `name` and crank it to verified, as the relay does.
    fn stage(&mut self, writer: &Keypair, name: &str, statements_root: &[u8; 32], proof: &[u8]) -> Address {
        let vk = self.fx.account(&format!("key:{name}")).unwrap().address().unwrap();
        let (payload, _) = registered_key(name).unwrap();
        let tail = VkView::parse(payload).unwrap().wprg.scratch_tail_bytes_for_tier(ZK_RECEIPT_TIER);
        let salt = [name.len() as u8 ^ 0x5a; 32];
        let stage = zk_stage_pda(&self.verifier, &writer.pubkey(), &salt);
        let packets = zk_stage_packets_v1(
            &self.verifier, &writer.pubkey(), &vk, &salt, statements_root, ZK_RECEIPT_TIER, proof, tail, 1,
        )
        .unwrap();
        for ixs in &packets {
            send(&mut self.svm, writer, &[writer], ixs);
        }
        let mut cranks = 0;
        while !zk_stage_verified(&self.svm.get_account(&stage).unwrap().data) {
            let data = self.svm.get_account(&stage).unwrap().data;
            send(&mut self.svm, writer, &[writer], &[ix_zk_verify_crank_auto(&self.verifier, &vk, &stage, &data)]);
            cranks += 1;
            assert!(cranks < 200, "{name} stage did not verify");
        }
        eprintln!("{name}: {} upload packets, {cranks} cranks", packets.len());
        stage
    }
}

#[test]
fn live_accounts_replay_under_the_new_image() {
    let mut live = Live::load();
    let (program, verifier, pool_id, scope) = (live.program, live.verifier, live.pool_id, live.scope);
    let usdc: Address = live
        .fx
        .accounts
        .iter()
        .find_map(|a| a.role.strip_prefix("mint:").filter(|m| !m.starts_with("So111")))
        .expect("a live USDC mint")
        .parse()
        .unwrap();
    let mint_account = live.svm.get_account(&usdc).unwrap();
    let token_program = mint_account.owner;
    let decimals = Mint::unpack(&mint_account.data).unwrap().decimals;
    let (token_vault, _) = pool5_token_vault_pda(&program, &pool_id, usdc.as_array());

    // Every other live account the journeys read parses under the new layouts.
    let spine_addr = live.fx.account("spine_vault").unwrap().address().unwrap();
    let spine = ZkSpineVault::unpack(&live.svm.get_account(&spine_addr).unwrap().data).expect("live Spine vault parses");
    for a in live.fx.accounts.iter().filter(|a| a.role.starts_with("vault:")) {
        Pool5AssetVault::unpack(&a.bytes().unwrap()).unwrap_or_else(|| panic!("{} parses", a.role));
    }

    let relayer = Keypair::new();
    let depositor = Keypair::new();
    for kp in [&relayer, &depositor] {
        live.svm.airdrop(&kp.pubkey(), 50 * SOL).unwrap();
    }
    let depositor_tok = live.token_account(&usdc, &depositor.pubkey(), &token_program, 10_000_000);

    // 1. DEPOSIT_POOL5_NOTE (97) into the live pool.
    let sk = [0x41u8; 32];
    let guard = [0x52u8; 32];
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let note = DrgPool5Note::standard(usdc.to_bytes(), 3_000_000, owner, [0x11; 24]);
    let before = (live.pool(), live.vault(&usdc), live.token_balance(&token_vault));
    send(&mut live.svm, &depositor, &[&depositor], &[ix_deposit_pool5_note(
        &program, &depositor.pubkey(), &pool_id,
        &DepositPool5NoteArgs { note, decimals }, Some((&depositor_tok, &token_program)),
    )]);
    let pool = live.pool();
    assert_eq!(pool.next_leaf_index(), before.0.next_leaf_index() + 1);
    assert_eq!(live.vault(&usdc).liability, before.1.liability + 3_000_000);
    assert_eq!(live.token_balance(&token_vault), before.2 + 3_000_000);
    let (idx, path) = last_leaf_opening(&pool, &note.commitment());

    // 2. EXECUTE_POOL5_JOINSPLIT (103) spending it: 500,000 to a public recipient, 100,000 fee.
    let recipient = Address::new_unique();
    let recipient_tok = live.token_account(&usdc, &recipient, &token_program, 0);
    let relayer_tok = live.token_account(&usdc, &relayer.pubkey(), &token_program, 0);
    let memo_hash = pool5_joinsplit_memo_hash(&[&[0xA0u8; 64], &[0xA1u8; 64]]);
    let depth = usize::from(pool.depth());
    let out0 = DrgPool5Note::standard(usdc.to_bytes(), 2_000_000, owner, [0x33; 24]);
    let out1 = DrgPool5Note::standard(usdc.to_bytes(), 400_000, owner, [0x44; 24]);
    let wit = Pool5JoinSplitWitness {
        depth,
        pool_root: pool.current_root(),
        pool_scope: scope,
        tx_asset_id: usdc.to_bytes(),
        inputs: [
            Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: sk,
                guardian_policy_root: guard,
                note,
                leaf_idx: u64::from(idx),
                path,
                bus_salt: [0xB1; 32],
            },
            Pool5JoinSplitInput::dummy_with_salts(depth, sk, guard, usdc.to_bytes(), [0x22; 24], [0xB2; 32]),
        ],
        out_note0: out0,
        out_note1: out1,
        relayer_terms: Pool5JoinSplitRelayerTerms {
            recipient: recipient.to_bytes(),
            relayer: relayer.pubkey().to_bytes(),
            relayer_fee: 100_000,
            public_withdraw_amount: 500_000,
            target_chain_scope: scope,
            memo_hash,
        },
    };
    let (stmt, _, proved) =
        prove_pool5_joinsplit_sbf(&wit, Pool5JoinSplitForm::Flat, SolanaSecurityTier::Everyday80, &[0x6b; 32]).unwrap();
    let stage = live.stage(&relayer, "joinsplit", &proved.statements_root, &proved.proof_bytes);
    let args = ExecutePool5JoinSplitArgs::from_public(&stmt, memo_hash, decimals);
    let mut expected = pool.clone();
    expected.insert_leaf(stmt.cm_out0).unwrap();
    expected.insert_leaf(stmt.cm_out1).unwrap();
    send(&mut live.svm, &relayer, &[&relayer], &[ix_execute_pool5_joinsplit(
        &program, &relayer.pubkey(), &verifier, &stage, &pool_id, &recipient, &args,
        Some(JoinSplitSplAccounts { recipient_tok: &recipient_tok, relayer_tok: &relayer_tok, token_program: &token_program }),
    )]);
    assert_eq!(live.token_balance(&recipient_tok), 500_000);
    assert_eq!(live.token_balance(&relayer_tok), 100_000);
    assert_eq!(live.token_balance(&token_vault), before.2 + 2_400_000);
    assert_eq!(live.vault(&usdc).liability, before.1.liability + 2_400_000);
    assert_eq!(live.pool().current_root(), expected.current_root());
    for nf in [stmt.nf0, stmt.nf1] {
        assert!(live.svm.get_account(&pool5_nullifier_pda(&program, &pool_id, &nf).0).is_some());
    }
    assert!(live.svm.get_account(&stage).is_none(), "the stage is closed");

    // 3. SETTLE_OR_REFUND_POOL5_PAYWORD (102): a 12-tick channel closed at five ticks.
    let payee_sk = [0x42u8; 32];
    let payee_guard = [0x32u8; 32];
    let payee_wallet = Address::new_unique();
    let payee_tok = live.token_account(&usdc, &payee_wallet, &token_program, 0);
    let expiry = live.fx.slot + 100_000;
    let mut payer = ShieldedPayWordPayer::new(
        [0x71; 32], scope, 12, 1_000, expiry,
        pool5_owner_root(&pool5_pk_prf(&payee_sk), &payee_guard), owner,
    )
    .unwrap();
    let terms = *payer.terms();
    let mut checker = ShieldedPayWordVerifier::new(terms, scope, 16).unwrap();
    for t in 1..=5 {
        checker.verify_wire_tick(&payer.issue_tick(t).unwrap().to_wire_bytes()).unwrap();
    }
    let chan_secret = [0x72; 32];
    let channel = terms.channel_note(usdc.to_bytes(), 12_000, &chan_secret, [0x73; 24]);
    send(&mut live.svm, &depositor, &[&depositor], &[ix_deposit_pool5_note(
        &program, &depositor.pubkey(), &pool_id,
        &DepositPool5NoteArgs { note: channel, decimals }, Some((&depositor_tok, &token_program)),
    )]);
    let pool = live.pool();
    let (idx, path) = last_leaf_opening(&pool, &channel.commitment());
    let memo = [0x91; 32];
    let settle = Pool5PayWordSettleWitness {
        depth,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: pool.current_root(),
        pool_scope: scope,
        asset_id: usdc.to_bytes(),
        deposit_amt: 12_000,
        salt_in: [0x73; 24],
        leaf_idx: u64::from(idx),
        chan_secret,
        terms,
        path,
        k: 5,
        tick_preimage: checker.current_voucher().preimage,
        payee_salt: [0x74; 24],
        auth_sk: payee_sk,
        auth_guardian_policy_root: payee_guard,
        binding: pool5_payword_binding(
            program.as_array(), &pool_id, &scope, expiry, PAYWORD_SETTLE_MODE_TICKS,
            payee_wallet.as_array(), payee_tok.as_array(), &memo,
        ),
    };
    let (pw, pw_proof) = dreggference_sdk::pool_tab::payword::prove_sbf(&settle, SolanaSecurityTier::Everyday80).unwrap();
    let stage = live.stage(&relayer, "payword", &pw_proof.statements_root, &pw_proof.proof_bytes);
    let leaves = pool.next_leaf_index();
    let liability = live.vault(&usdc).liability;
    send(&mut live.svm, &relayer, &[&relayer], &[ix_settle_or_refund_pool5_payword(
        &program, &relayer.pubkey(), &verifier, &stage, &pool_id, &payee_wallet,
        &SettleOrRefundPool5PayWordArgs {
            pool_root: pw.pool_root,
            nullifier: pw.nf,
            payee_proceeds_cm: pw.payee_proceeds_cm,
            payer_refund_cm: pw.payer_refund_cm,
            expiry_slot: expiry,
            settle_mode: PAYWORD_SETTLE_MODE_TICKS,
            memo_hash: memo,
        },
        Some(&payee_tok),
    )]);
    assert!(live.svm.get_account(&pool5_nullifier_pda(&program, &pool_id, &pw.nf).0).is_some());
    let pool = live.pool();
    assert!(pool.next_leaf_index() > leaves, "the proceeds and refund notes are appended");
    assert_eq!(live.vault(&usdc).liability, liability, "the close moves value only inside the pool");

    // 4. ASSERT_SPINE_TIP (81) on the live Spine vault: one lane committing the JoinSplit
    //    change note's nullifier, the agent state moving to the pool's current root.
    let asserter = Keypair::new();
    live.svm.airdrop(&asserter.pubkey(), 10 * SOL).unwrap();
    let change_nf = pool5_nullifier(&sk, &stmt.cm_out1, u64::from(before.0.next_leaf_index()) + 2, &scope);
    let objects = [SpineObject {
        vk_digest: spine.rules.outbox_vk_digest,
        nullifier: change_nf,
        post_agent_state: pool.current_root(),
        payout: None,
    }];
    let block = SpineBlock::build(
        spine_addr.as_array(), &spine, &objects, &[0u8; 32],
        &mut SpineNftTree::new(), &mut SpineOutbox::new(&spine_addr),
    )
    .expect("a block over the live genesis vault");
    send(&mut live.svm, &asserter, &[&asserter], &[ix_assert_spine_tip(
        &program, &asserter.pubkey(), &spine_addr, spine.next_tip_seq, &block.fields,
    )]);
    let after = ZkSpineVault::unpack(&live.svm.get_account(&spine_addr).unwrap().data).unwrap();
    assert_eq!((after.pending_tip_seq, after.next_tip_seq), (spine.next_tip_seq, spine.next_tip_seq + 1));
    assert!(live.svm.get_account(&spine_tip_pda(&program, &spine_addr, spine.next_tip_seq).0).is_some());

    // The way back: the image deployed before the upgrade (`DREGG_PROGRAM_LIVE_SO`, checked against
    // the live SHA-256) over the state the new image wrote still takes a deposit into the pool.
    let (old_path, old) = image("DREGG_PROGRAM_LIVE_SO");
    assert_eq!(
        (sha256_hex(&old), old.len()),
        (live.fx.program_sha256.clone(), live.fx.program_len),
        "{} is not the live core image",
        old_path.display()
    );
    live.svm.add_program_from_file(program, old_path).unwrap();
    let (leaves, liability) = (live.pool().next_leaf_index(), live.vault(&usdc).liability);
    let back = DrgPool5Note::standard(usdc.to_bytes(), 1_000, owner, [0x55; 24]);
    send(&mut live.svm, &depositor, &[&depositor], &[ix_deposit_pool5_note(
        &program, &depositor.pubkey(), &pool_id,
        &DepositPool5NoteArgs { note: back, decimals }, Some((&depositor_tok, &token_program)),
    )]);
    let pool = live.pool();
    assert_eq!(pool.next_leaf_index(), leaves + 1);
    assert_eq!(live.vault(&usdc).liability, liability + 1_000);
    last_leaf_opening(&pool, &back.commitment());
}
