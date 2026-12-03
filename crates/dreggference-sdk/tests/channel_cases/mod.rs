//! `DRGCHN01` channels against the compiled SBF program and `PTJ1` court.

use super::*;
use dreggference_node::channel::{
    AttestedResponse, ChannelSessionError, ColumnWatcher, Conviction, Evidence, LocalSigner,
    StateSigner, UserChannel, WorkerChannel,
};
use dreggference_node::inference::{
    ptj1_dot_q5, CustodianProbeVerifier, Ptq1MatrixWorker, ThinClientHint, PTJ1_Q5,
    STANDARD128_LWE_DIM,
};
use dreggference_node::wan_pipeline::{CohortBatcher, StageSettledVerifier, TenantRequest};
use dreggference_sdk::channel::{
    dispute_record_pda, ix_channel_signatures, ix_checkpoint_channel, ix_dispute_channel,
    ix_ed25519, ix_force_close_finalize, ix_force_close_init, ix_open_channel,
    ix_release_channel_dispute, ix_slash_channel_dispute, slashed_pda, ChannelKeys, ChannelToken,
    Payees,
};
use dreggference_wire::channel::{
    attest_message, case_len, layer_tree, layered_receipt_leaf, sha256, statement_digest, Channel,
    ChannelState, DisputeArgs, DisputedReceipt, Projection, ReceiptMmr, ReceiptSource,
    OPEN_WINDOW_SLOTS,
};
use dreggference_wire::protocol::{DreggError, COLUMN_BOND_LAMPORTS, COLUMN_REVIEW_SLOTS};

const MODEL: u64 = 91;
const N: usize = 128;
const FEE: u64 = 5_000;
const ROW_BYTES: usize = 5 * 5120;

fn register(env: &mut TestEnv, model_id: u64, k: u32, root: [u8; 32]) {
    let creator = env.treasury_pk;
    let ix = ix_register_model(
        &env.program_id,
        &env.authority.pubkey(),
        &RegisterModelArgs {
            model_id,
            ptq1_merkle_root: root,
            batch_sumcheck_weight_root: [0; 32],
            dim_m: 1,
            dim_k: k,
            dim_n: N as u32,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: creator.to_bytes(),
            royalty_bps: 0,
        },
    );
    send_tx(&mut env.svm, &[ix], &env.authority, &[&env.authority]);
}

fn weights() -> Ptq1MatrixWorker {
    Ptq1MatrixWorker::new(1, N as u32)
        .unwrap()
        .with_weight_tiles(bonsai_column::packed_weights())
        .unwrap()
}

fn watcher() -> ColumnWatcher {
    let watcher = ColumnWatcher::new(5120, N as u32, bonsai_column::packed_weights()).unwrap();
    assert_eq!(watcher.weight_root(), bonsai_column::ROOT);
    watcher
}

/// A uniform-looking ciphertext row.
fn masked_row(tag: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(ROW_BYTES);
    let mut block = [0u8; 32];
    for k in 0..5120u64 {
        if k % 4 == 0 {
            block = sha256(&[b"test-row", &tag.to_le_bytes(), &k.to_le_bytes()]);
        }
        let at = (k % 4) as usize * 8;
        let word = u64::from_le_bytes(block[at..at + 8].try_into().unwrap());
        let value = (word % PTJ1_Q5 as u64) as i64 - PTJ1_Q5 / 2;
        out.extend_from_slice(&value.to_le_bytes()[..5]);
    }
    out
}

struct Open {
    keys: ChannelKeys,
    owner: Keypair,
    worker: Keypair,
    user_key: SigningKey,
}

fn worker_key(worker: &Keypair) -> SigningKey {
    kp_signing_key(worker)
}

fn current_slot(env: &TestEnv) -> u64 {
    env.svm.get_sysvar::<Clock>().slot
}

fn advance(env: &mut TestEnv, slots: u64) {
    let slot = current_slot(env) + slots;
    warp_slot(&mut env.svm, slot);
}

fn open_sol(env: &mut TestEnv, operator: usize, deposit: u64, seed: u8) -> (Open, u64) {
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    // The user key signs states only; it never holds an account.
    let user_key = SigningKey::from_bytes(&[seed; 32]);
    let worker = env.operators[operator].0.insecure_clone();
    let keys = ChannelKeys::new(
        env.program_id,
        Address::new_from_array(user_key.verifying_key().to_bytes()),
        worker.pubkey(),
        owner.pubkey(),
        MODEL,
        current_slot(env),
    );
    let cu = send_tx(
        &mut env.svm,
        &[ix_open_channel(&keys, deposit, None)],
        &owner,
        &[&owner],
    );
    (
        Open {
            keys,
            owner,
            worker,
            user_key,
        },
        cu,
    )
}

fn sol_payees(env: &TestEnv, open: &Open) -> Payees {
    Payees {
        worker: open.keys.worker,
        treasury: env.treasury_pk,
        royalty: env.treasury_pk,
        token: None,
    }
}

fn read_channel(env: &TestEnv, keys: &ChannelKeys) -> Option<Channel> {
    let account = env.svm.get_account(&keys.address())?;
    Channel::unpack(&account.data)
}

fn lamports(env: &TestEnv, key: &Address) -> u64 {
    env.svm.get_account(key).map_or(0, |a| a.lamports)
}

fn cosign(open: &Open, state: ChannelState) -> ([u8; 64], [u8; 64]) {
    let message = state.message(open.keys.address().as_array());
    (
        ed25519_dalek::Signer::sign(&open.user_key, &message).to_bytes(),
        ed25519_dalek::Signer::sign(&worker_key(&open.worker), &message).to_bytes(),
    )
}

fn checkpoint_ixs(
    env: &TestEnv,
    open: &Open,
    state: ChannelState,
    signatures: ([u8; 64], [u8; 64]),
    close: bool,
) -> [Instruction; 2] {
    [
        ix_channel_signatures(&open.keys, &state, &signatures.0, &signatures.1),
        ix_checkpoint_channel(&open.keys, &state, &sol_payees(env, open), close, None),
    ]
}

fn expect_error(failed: &litesvm::types::FailedTransactionMetadata, error: DreggError) {
    let shown = format!("{:?}", failed.err);
    assert!(
        shown.contains(&format!("Custom({})", error as u32)),
        "expected {error:?}, got {shown}\n{}",
        failed.meta.logs.join("\n")
    );
}

struct Sessions {
    user: UserChannel<LocalSigner>,
    worker: WorkerChannel,
    verifier: StageSettledVerifier,
    batcher: CohortBatcher,
}

fn sessions(open: &Open, deposit: u64) -> Sessions {
    let address = open.keys.address().to_bytes();
    let signer = LocalSigner(open.user_key.clone());
    let user_pk = signer.public_key();
    Sessions {
        user: UserChannel::new(address, open.keys.worker.to_bytes(), MODEL, FEE, signer),
        worker: WorkerChannel::new(address, user_pk, MODEL, deposit, worker_key(&open.worker)),
        verifier: StageSettledVerifier::precompute(0, open.keys.worker.to_bytes(), &weights())
            .unwrap(),
        batcher: CohortBatcher::new(
            1,
            64,
            std::time::Duration::ZERO,
            bonsai_column::packed_weights(),
            N as u32,
        )
        .unwrap(),
    }
}

impl Sessions {
    fn evaluate(&self, b: &[u8]) -> (Vec<u64>, Vec<i64>) {
        let (mut out, _) = self
            .batcher
            .execute_coalesced_batch(&[TenantRequest {
                tenant_id: 0,
                token_rows: b.len() / ROW_BYTES,
                public_b_i40: b.to_vec(),
            }])
            .unwrap();
        let response = out.pop().unwrap();
        (response.masked_y_q5, response.z_wrap)
    }

    fn respond(&mut self, b: &[u8], forge: Option<usize>) -> AttestedResponse {
        let (mut y, z) = self.evaluate(b);
        if let Some(cell) = forge {
            // One trit of one column's contribution.
            y[cell] = (y[cell] + 1) % PTJ1_Q5 as u64;
        }
        let seq = self.user.next_seq();
        self.worker.attest(seq, b, y, z, N, FEE).unwrap()
    }

    fn pay(&mut self, b: &[u8], response: &AttestedResponse) {
        let ack = self.user.accept(b, &self.verifier, response).unwrap();
        self.worker.countersign(&ack).unwrap();
    }
}

struct Case {
    case: Keypair,
    opener: Keypair,
    statement: [u8; 32],
}

fn create_court_account(env: &mut TestEnv, payer: &Keypair, size: usize) -> Keypair {
    let account = Keypair::new();
    let rent = env.svm.minimum_balance_for_rent_exemption(size);
    let ix = solana_system_interface::instruction::create_account(
        &payer.pubkey(),
        &account.pubkey(),
        rent,
        size as u64,
        &env.court_id,
    );
    send_tx(&mut env.svm, &[ix], payer, &[payer, &account]);
    account
}

fn dispute_ixs(
    env: &TestEnv,
    open: &Open,
    conviction: &Conviction,
    args: &DisputeArgs,
    opener: &Address,
    case: &Address,
) -> Vec<Instruction> {
    let dispute = ix_dispute_channel(
        &env.program_id,
        opener,
        &open.keys.address(),
        &open.keys.worker,
        &env.court_id,
        case,
        args,
    );
    match args.source {
        ReceiptSource::Attested { .. } => vec![
            ix_ed25519(&[(
                open.keys.worker.as_array(),
                &conviction.attestation,
                &conviction.attest_message,
            )]),
            dispute,
        ],
        ReceiptSource::Settled { .. } => vec![dispute],
    }
}

/// Open the case on chain; returns it with the dispute's CU.
fn open_case(
    env: &mut TestEnv,
    open: &Open,
    conviction: &Conviction,
    args: &DisputeArgs,
    k: u32,
    model_root: [u8; 32],
) -> (Case, u64) {
    let opener = Keypair::new();
    env.svm.airdrop(&opener.pubkey(), 2_000_000_000).unwrap();
    let case = create_court_account(env, &opener, case_len(k));
    let ixs = dispute_ixs(
        env,
        open,
        conviction,
        args,
        &opener.pubkey(),
        &case.pubkey(),
    );
    let cu = send_tx(&mut env.svm, &ixs, &opener, &[&opener, &case]);
    let p = args.receipt.projection();
    let statement = statement_digest(
        sha256,
        &model_root,
        p.n,
        p.m,
        &p.prompt_root,
        &p.response_root,
        k,
    );
    (
        Case {
            case,
            opener,
            statement,
        },
        cu,
    )
}

fn court_buffer(env: &mut TestEnv, data: Vec<u8>) -> Address {
    let address = Keypair::new().pubkey();
    env.svm
        .set_account(
            address,
            Account {
                lamports: 1_000_000_000,
                data,
                owner: env.court_id,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
    address
}

/// Run the court over `conviction`'s column; returns the verdict bytes and the
/// resolve CU.
fn judge(
    env: &mut TestEnv,
    case: &Case,
    conviction: &Conviction,
    k: u32,
    model_root: [u8; 32],
    col: u32,
) -> ([u8; 2], u64) {
    let groups = k as usize / 128;
    let cache = create_court_account(env, &case.opener, 45 + groups * 29);
    let mut data = vec![2u8];
    data.extend_from_slice(&model_root);
    data.extend_from_slice(&(N as u32).to_le_bytes());
    data.extend_from_slice(&col.to_le_bytes());
    let init = Instruction {
        program_id: env.court_id,
        accounts: vec![AccountMeta::new(cache.pubkey(), true)],
        data,
    };
    send_tx(&mut env.svm, &[init], &case.opener, &[&case.opener, &cache]);
    let tiles = court_buffer(env, conviction.column_witness.clone());
    for group in 0..groups {
        let mut data = vec![3u8];
        data.extend_from_slice(&((group * conviction.column_record_len) as u32).to_le_bytes());
        let mut ixs = compute_budget_ixs(450_000, 32_768).to_vec();
        ixs.push(Instruction {
            program_id: env.court_id,
            accounts: vec![
                AccountMeta::new(cache.pubkey(), false),
                AccountMeta::new_readonly(tiles, false),
            ],
            data,
        });
        send_tx(&mut env.svm, &ixs, &case.opener, &[&case.opener]);
    }
    let witness = court_buffer(env, conviction.resolve_witness.clone());
    let mut data = vec![4u8];
    data.extend_from_slice(&0u32.to_le_bytes());
    data.extend_from_slice(&conviction.row.to_le_bytes());
    let mut ixs = compute_budget_ixs(1_400_000, 32_768).to_vec();
    ixs.push(Instruction {
        program_id: env.court_id,
        accounts: vec![
            AccountMeta::new(case.case.pubkey(), false),
            AccountMeta::new_readonly(cache.pubkey(), false),
            AccountMeta::new_readonly(witness, false),
        ],
        data,
    });
    let cu = send_tx(&mut env.svm, &ixs, &case.opener, &[&case.opener]);
    let verdict = env.svm.get_account(&case.case.pubkey()).unwrap().data[140..142]
        .try_into()
        .unwrap();
    (verdict, cu)
}

fn slash_ix(env: &mut TestEnv, open: &Open, case: &Case) -> (Instruction, Address) {
    let bounty = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        case.opener.pubkey(),
        0,
    );
    let ix = ix_slash_channel_dispute(
        &env.program_id,
        &case.opener.pubkey(),
        &open.keys.address(),
        &open.keys.worker,
        &case.case.pubkey(),
        &case.statement,
        &case.opener.pubkey(),
        &bounty,
        &env.treasury_dregg_ta,
    );
    (ix, bounty)
}

#[test]
fn channel_settles_ten_thousand_prompts_in_two_transactions() {
    const PROMPTS: u64 = 10_000;
    let mut env = setup_env();
    register(&mut env, MODEL, 5120, bonsai_column::ROOT);
    let deposit = PROMPTS * FEE + 1_000_000;

    // Transaction 1.
    let (open, open_cu) = open_sol(&mut env, 1, deposit, 0x51);
    let mut s = sessions(&open, deposit);

    // The first prompts are real thin-client LWE ciphertexts at `d = 2560`,
    // unmasked after payment with zero-weight probes.
    let mut client = ThinClientHint::precompute(&weights(), STANDARD128_LWE_DIM).unwrap();
    let probes = CustodianProbeVerifier::precompute(&weights()).unwrap();
    let int_weights = weights().decode_int_weights().unwrap();
    for round in 0..2i8 {
        let x: Vec<i8> = (0..5120).map(|i| ((i % 7) as i8) - 3 + round).collect();
        let (masked, handle) = client.mask_int8_rows(&x, 1).unwrap();
        let b = masked.public_b_i40;
        let response = s.respond(&b, None);
        s.pay(&b, &response);
        let certificate = probes
            .certify_output(
                bonsai_column::ROOT,
                masked.input_root,
                response.projection.response_root,
                &b,
                &response.y_q5,
            )
            .expect("honest output certifies");
        let product = client.unmask(&handle, &certificate).unwrap();
        for c in 0..N {
            let want: i64 = (0..5120)
                .map(|k| i64::from(x[k]) * i64::from(int_weights[k * N + c]))
                .sum();
            assert_eq!(product[c], want, "column {c}");
        }
    }

    let started = std::time::Instant::now();
    while s.user.next_seq() <= PROMPTS {
        let rows: Vec<Vec<u8>> = (0..64.min(PROMPTS + 1 - s.user.next_seq()))
            .map(|i| masked_row(s.user.next_seq() + i))
            .collect();
        for b in rows {
            let response = s.respond(&b, None);
            s.pay(&b, &response);
        }
    }
    println!(
        "[channel] {} prompts off chain in {:?}",
        PROMPTS - 2,
        started.elapsed()
    );
    let paid = *s.worker.latest().unwrap();
    assert_eq!(paid.state.seq, PROMPTS);
    assert_eq!(paid.state.cum_fee, PROMPTS * FEE);

    // Transaction 2: the worker settles everything and closes.
    advance(&mut env, OPEN_WINDOW_SLOTS + 1);
    let before = (
        lamports(&env, &open.keys.worker),
        lamports(&env, &env.treasury_pk),
        lamports(&env, &open.keys.owner),
        lamports(&env, &open.keys.address()),
    );
    let ixs = checkpoint_ixs(
        &env,
        &open,
        paid.state,
        (paid.user_signature, paid.worker_signature),
        true,
    );
    let close_cu = send_tx(&mut env.svm, &ixs, &open.worker, &[&open.worker]);
    println!("[CU] OPEN_CHANNEL: {open_cu}");
    println!("[CU] CHECKPOINT_OR_CLOSE_CHANNEL (settle 10,000 + close, SOL): {close_cu}");

    let total = PROMPTS * FEE;
    let treasury_cut = total * 15 / 100;
    // The worker paid the fee of this transaction: 3 signatures.
    assert_eq!(
        lamports(&env, &open.keys.worker),
        before.0 + total - treasury_cut - 15_000
    );
    assert_eq!(lamports(&env, &env.treasury_pk), before.1 + treasury_cut);
    assert_eq!(
        lamports(&env, &open.keys.owner),
        before.2 + before.3 - total
    );
    assert!(read_channel(&env, &open.keys).is_none());
    assert_eq!(lamports(&env, &open.keys.user), 0);

    // A deleted channel cannot be reopened, so its signed states stay dead.
    let again = send_tx_err(
        &mut env.svm,
        &[ix_open_channel(&open.keys, deposit, None)],
        &open.owner,
        &[&open.owner],
    );
    expect_error(&again, DreggError::ChannelWindow);
}

#[test]
fn watcher_convicts_one_forged_trit_and_the_bond_is_slashed_once() {
    let mut env = setup_env();
    register(&mut env, MODEL, 5120, bonsai_column::ROOT);
    let (open, _) = open_sol(&mut env, 2, 1_000_000, 0x52);
    let mut s = sessions(&open, 1_000_000);

    let b = masked_row(1);
    let response = s.respond(&b, None);
    s.pay(&b, &response);

    let b = masked_row(2);
    let forged = s.respond(&b, Some(17));
    let evidence = match s.user.accept(&b, &s.verifier, &forged) {
        Err(ChannelSessionError::Unsettled(evidence)) => *evidence,
        other => panic!("a forged cell must fail Settled, got {other:?}"),
    };
    // Nothing was paid, and the worker serves nothing more until it is.
    assert_eq!(s.user.last_state().seq, 1);
    assert!(matches!(
        s.worker
            .attest(3, &b, forged.y_q5.clone(), forged.z_wrap.clone(), N, FEE),
        Err(ChannelSessionError::AwaitingPayment)
    ));

    // The watcher gets one ciphertext row and finds the column.
    assert_eq!(evidence.row_b.len(), ROW_BYTES);
    let watcher = watcher();
    let conviction = watcher
        .convict(&open.keys.worker.to_bytes(), &evidence)
        .unwrap();
    assert_eq!((conviction.row, conviction.col), (0, 17));
    let mut altered = evidence.clone();
    altered.row_y[17] = conviction.actual;
    assert!(matches!(
        watcher.convict(&open.keys.worker.to_bytes(), &altered),
        Err(ChannelSessionError::BadEvidence(_))
    ));

    // An attestation for another channel does not open a dispute here.
    let mut elsewhere = dispute_ixs(
        &env,
        &open,
        &conviction,
        &DisputeArgs {
            source: ReceiptSource::Attested { seq: 9 },
            receipt: conviction.dispute.receipt.clone(),
        },
        &open.owner.pubkey(),
        &Keypair::new().pubkey(),
    );
    let stray = create_court_account(&mut env, &open.owner, 198);
    elsewhere[1].accounts[4].pubkey = stray.pubkey();
    elsewhere[1].accounts[6].pubkey = dispute_record_pda(&env.program_id, &stray.pubkey());
    let refused = send_tx_err(
        &mut env.svm,
        &elsewhere,
        &open.owner,
        &[&open.owner, &stray],
    );
    expect_error(&refused, DreggError::Unauthorized);

    let (first, dispute_cu) = open_case(
        &mut env,
        &open,
        &conviction,
        &conviction.dispute,
        5120,
        bonsai_column::ROOT,
    );
    println!("[CU] DISPUTE_CHANNEL_PROJECTION (attested, PTJ1 CPI): {dispute_cu}");
    // A second case on the same statement is allowed; only one can slash.
    let (second, _) = open_case(
        &mut env,
        &open,
        &conviction,
        &conviction.dispute,
        5120,
        bonsai_column::ROOT,
    );
    assert_eq!(
        read_member(&env, open.keys.worker.as_array()).active_challenges,
        2
    );

    // Unproven cases can neither be slashed nor released early.
    let (early, _) = slash_ix(&mut env, &open, &first);
    let refused = send_tx_err(&mut env.svm, &[early], &first.opener, &[&first.opener]);
    expect_error(&refused, DreggError::TileDisputeFailed);
    let release = |env: &TestEnv, case: &Case| {
        ix_release_channel_dispute(
            &env.program_id,
            &open.keys.address(),
            &open.keys.worker,
            &case.case.pubkey(),
            &case.statement,
            &case.opener.pubkey(),
        )
    };
    let ix = release(&env, &first);
    let refused = send_tx_err(&mut env.svm, &[ix], &first.opener, &[&first.opener]);
    expect_error(&refused, DreggError::ChallengeWindowActive);

    let (verdict, verdict_cu) = judge(
        &mut env,
        &first,
        &conviction,
        5120,
        bonsai_column::ROOT,
        conviction.col,
    );
    assert_eq!(verdict, [2, 3]);
    println!("[CU] PTJ1 resolve (K=5120): {verdict_cu}");

    let bond_before = read_member(&env, open.keys.worker.as_array()).bonded_amount;
    let (ix, bounty) = slash_ix(&mut env, &open, &first);
    let slash_cu = send_tx(&mut env.svm, &[ix], &first.opener, &[&first.opener]);
    println!("[CU] SLASH_FROM_CHANNEL_DISPUTE: {slash_cu}");
    let bond = read_member(&env, open.keys.worker.as_array());
    assert_eq!(bond.bonded_amount, bond_before / 2);
    assert_eq!(bond.slashed_count, 1);
    assert_eq!(bond.active_challenges, 1);
    assert_eq!(token_balance(&env.svm, &bounty), bond_before / 4);

    // The same statement cannot be slashed again, and its other case releases.
    judge(
        &mut env,
        &second,
        &conviction,
        5120,
        bonsai_column::ROOT,
        conviction.col,
    );
    let (again, _) = slash_ix(&mut env, &open, &second);
    send_tx_err(&mut env.svm, &[again], &second.opener, &[&second.opener]);
    assert_eq!(
        read_member(&env, open.keys.worker.as_array()).slashed_count,
        1
    );
    assert!(env
        .svm
        .get_account(&slashed_pda(
            &env.program_id,
            &open.keys.address(),
            &second.statement
        ))
        .is_some());
    let opener_before = lamports(&env, &second.opener.pubkey());
    let ix = release(&env, &second);
    send_tx(&mut env.svm, &[ix], &open.owner, &[&open.owner]);
    assert!(lamports(&env, &second.opener.pubkey()) >= opener_before + COLUMN_BOND_LAMPORTS);
    assert_eq!(
        read_member(&env, open.keys.worker.as_array()).active_challenges,
        0
    );
}

#[test]
fn a_case_against_an_honest_cell_expires_in_the_workers_favour() {
    let mut env = setup_env();
    register(&mut env, MODEL, 5120, bonsai_column::ROOT);
    let (open, _) = open_sol(&mut env, 1, 1_000_000, 0x53);
    let mut s = sessions(&open, 1_000_000);
    let b = masked_row(3);
    let honest = s.respond(&b, None);
    let receipt = DisputedReceipt::Flat {
        projection: honest.projection,
        fee: honest.fee,
        aux_tag: honest.aux_tag,
    };
    let evidence = Evidence::for_row(
        open.keys.address().to_bytes(),
        honest.seq,
        receipt,
        honest.attestation,
        &b,
        &honest.y_q5,
        0,
    )
    .unwrap();
    assert!(matches!(
        watcher().convict(&open.keys.worker.to_bytes(), &evidence),
        Err(ChannelSessionError::NoFalseCell)
    ));

    // Force the case anyway: take the column witness cut for a forged copy and
    // swap in the honest receipt, value and output path.
    let mut forged_y = honest.y_q5.clone();
    forged_y[0] ^= 1;
    let mut worker = WorkerChannel::new(
        open.keys.address().to_bytes(),
        open.keys.user.to_bytes(),
        MODEL,
        1_000_000,
        worker_key(&open.worker),
    );
    let forged = worker
        .attest(1, &b, forged_y, honest.z_wrap.clone(), N, FEE)
        .unwrap();
    let template = watcher()
        .convict(
            &open.keys.worker.to_bytes(),
            &Evidence::for_row(
                open.keys.address().to_bytes(),
                1,
                DisputedReceipt::Flat {
                    projection: forged.projection,
                    fee: FEE,
                    aux_tag: [0; 32],
                },
                forged.attestation,
                &b,
                &forged.y_q5,
                0,
            )
            .unwrap(),
        )
        .unwrap();
    let leaf = evidence.receipt.leaf(sha256).unwrap();
    let mut accusation = template.clone();
    accusation.attestation = honest.attestation;
    accusation.attest_message =
        attest_message(open.keys.address().as_array(), honest.seq, &leaf).to_vec();
    accusation.dispute = DisputeArgs {
        source: ReceiptSource::Attested { seq: honest.seq },
        receipt: evidence.receipt.clone(),
    };
    // Honest claimed value and honest output path.
    let mut resolve = b.clone();
    resolve.extend_from_slice(&honest.y_q5[0].to_le_bytes());
    let outputs: Vec<[u8; 32]> = honest
        .y_q5
        .iter()
        .enumerate()
        .map(|(c, v)| {
            sha256(&[
                b"dreggference/Yq5/v1",
                &0u32.to_le_bytes(),
                &(c as u32).to_le_bytes(),
                &v.to_le_bytes(),
            ])
        })
        .collect();
    let mut level = outputs;
    while level.len() > 1 {
        resolve.extend_from_slice(&level[1]);
        level = level
            .chunks_exact(2)
            .map(|p| sha256(&[b"dreggference/matrix-node/v1", &p[0], &p[1]]))
            .collect();
    }
    accusation.resolve_witness = resolve;

    let (case, _) = open_case(
        &mut env,
        &open,
        &accusation,
        &accusation.dispute,
        5120,
        bonsai_column::ROOT,
    );
    let (verdict, _) = judge(&mut env, &case, &accusation, 5120, bonsai_column::ROOT, 0);
    assert_eq!(verdict, [1, 2], "the honest cell must stand");
    let (ix, _) = slash_ix(&mut env, &open, &case);
    send_tx_err(&mut env.svm, &[ix], &case.opener, &[&case.opener]);

    advance(&mut env, COLUMN_REVIEW_SLOTS);
    let worker_before = lamports(&env, &open.keys.worker);
    let ix = ix_release_channel_dispute(
        &env.program_id,
        &open.keys.address(),
        &open.keys.worker,
        &case.case.pubkey(),
        &case.statement,
        &case.opener.pubkey(),
    );
    send_tx(&mut env.svm, &[ix], &open.owner, &[&open.owner]);
    assert_eq!(
        lamports(&env, &open.keys.worker),
        worker_before + COLUMN_BOND_LAMPORTS
    );
    let bond = read_member(&env, open.keys.worker.as_array());
    assert_eq!((bond.active_challenges, bond.slashed_count), (0, 0));
}

#[test]
fn rejects_stale_overdrawn_and_one_sided_states_and_force_closes() {
    let mut env = setup_env();
    register(&mut env, MODEL, 5120, bonsai_column::ROOT);
    let deposit = 1_000_000;
    let (open, _) = open_sol(&mut env, 1, deposit, 0x54);
    let state = |seq, cum_fee| ChannelState {
        seq,
        cum_fee,
        settled_mmr_root: [seq as u8; 32],
        receipt_leaf: [9; 32],
    };
    let checkpoint = |env: &mut TestEnv, s: ChannelState| {
        let ixs = checkpoint_ixs(env, &open, s, cosign(&open, s), false);
        send_tx(&mut env.svm, &ixs, &open.owner, &[&open.owner])
    };
    let cu = checkpoint(&mut env, state(5, 100_000));
    println!("[CU] CHECKPOINT_CHANNEL (SOL): {cu}");
    assert_eq!(
        read_channel(&env, &open.keys).unwrap().settled_cum_fee,
        100_000
    );

    for bad in [
        state(5, 200_000),
        state(4, 200_000),
        state(6, 99_999),
        state(6, deposit + 1),
    ] {
        let ixs = checkpoint_ixs(&env, &open, bad, cosign(&open, bad), false);
        let refused = send_tx_err(&mut env.svm, &ixs, &open.owner, &[&open.owner]);
        expect_error(&refused, DreggError::ChannelStateInvalid);
    }
    // The user signature twice is not two parties.
    let next = state(6, 200_000);
    let (user_signature, _) = cosign(&open, next);
    let message = next.message(open.keys.address().as_array());
    let one_sided = [
        ix_ed25519(&[
            (open.keys.user.as_array(), &user_signature, &message),
            (open.keys.user.as_array(), &user_signature, &message),
        ]),
        ix_checkpoint_channel(&open.keys, &next, &sol_payees(&env, &open), false, None),
    ];
    let refused = send_tx_err(&mut env.svm, &one_sided, &open.owner, &[&open.owner]);
    expect_error(&refused, DreggError::Unauthorized);

    // Only the worker can close at once: anyone else could close on a stale
    // state and strand the worker's newer ones.
    advance(&mut env, OPEN_WINDOW_SLOTS + 1);
    let mut ixs = checkpoint_ixs(&env, &open, next, cosign(&open, next), true);
    for meta in &mut ixs[1].accounts {
        if meta.pubkey == open.keys.worker {
            meta.is_signer = false;
        }
    }
    send_tx_err(&mut env.svm, &ixs, &open.owner, &[&open.owner]);

    // The owner force-closes without a new state; the worker supersedes.
    let init = ix_force_close_init(&open.keys, &open.owner.pubkey(), None);
    let cu = send_tx(
        &mut env.svm,
        std::slice::from_ref(&init),
        &open.owner,
        &[&open.owner],
    );
    println!("[CU] FORCE_CLOSE_INIT (no state): {cu}");
    send_tx_err(&mut env.svm, &[init], &open.owner, &[&open.owner]);
    let finalize = ix_force_close_finalize(&open.keys, None);
    let refused = send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&finalize),
        &open.owner,
        &[&open.owner],
    );
    expect_error(&refused, DreggError::ChallengeWindowActive);
    checkpoint(&mut env, state(7, 300_000));
    let deadline = read_channel(&env, &open.keys).unwrap().close_deadline_slot;
    warp_slot(&mut env.svm, deadline);
    let held = lamports(&env, &open.keys.address());
    let owner_before = lamports(&env, &open.keys.owner);
    let cu = send_tx(&mut env.svm, &[finalize], &open.worker, &[&open.worker]);
    println!("[CU] FORCE_CLOSE_FINALIZE (SOL): {cu}");
    assert_eq!(lamports(&env, &open.keys.owner), owner_before + held);
    assert!(read_channel(&env, &open.keys).is_none());
}

#[test]
fn dregg_channel_compounds_into_the_bond_and_force_closes_with_a_state() {
    let mut env = setup_env();
    register(&mut env, MODEL, 5120, bonsai_column::ROOT);
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let owner_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        owner.pubkey(),
        10_000_000,
    );
    let user_key = SigningKey::from_bytes(&[0x55; 32]);
    // Operator 0 auto-compounds.
    let worker = env.operators[0].0.insecure_clone();
    let keys = ChannelKeys::new(
        env.program_id,
        Address::new_from_array(user_key.verifying_key().to_bytes()),
        worker.pubkey(),
        owner.pubkey(),
        MODEL,
        current_slot(&env),
    );
    let token = ChannelToken {
        mint: env.dregg_mint,
        token_program: token_2022_program_address(),
    };
    let cu = send_tx(
        &mut env.svm,
        &[ix_open_channel(
            &keys,
            4_000_000,
            Some((token, owner_dregg, DREGG_DECIMALS)),
        )],
        &owner,
        &[&owner],
    );
    println!("[CU] OPEN_CHANNEL ($DREGG): {cu}");
    assert_eq!(token_balance(&env.svm, &keys.escrow()), 4_000_000);
    let open = Open {
        keys,
        owner,
        worker,
        user_key,
    };
    let bond_before = read_member(&env, keys.worker.as_array());
    let payees = Payees {
        worker: Address::new_from_array(bond_before.vault),
        treasury: env.treasury_dregg_ta,
        royalty: env.treasury_dregg_ta,
        token: Some(token),
    };
    let treasury_before = token_balance(&env.svm, &env.treasury_dregg_ta);
    let state = ChannelState {
        seq: 3,
        cum_fee: 1_500_000,
        settled_mmr_root: [1; 32],
        receipt_leaf: [2; 32],
    };
    let signatures = cosign(&open, state);
    let ixs = [
        ix_channel_signatures(&keys, &state, &signatures.0, &signatures.1),
        ix_force_close_init(&keys, &open.worker.pubkey(), Some((&state, &payees))),
    ];
    let cu = send_tx(&mut env.svm, &ixs, &open.worker, &[&open.worker]);
    println!("[CU] FORCE_CLOSE_INIT (with state, $DREGG compound): {cu}");
    assert_eq!(
        read_member(&env, keys.worker.as_array()).bonded_amount,
        bond_before.bonded_amount + 1_500_000
    );
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg_ta),
        treasury_before
    );
    let deadline = read_channel(&env, &keys).unwrap().close_deadline_slot;
    let past_window = current_slot(&env) + OPEN_WINDOW_SLOTS + 1;
    warp_slot(&mut env.svm, deadline.max(past_window));
    let finalize = ix_force_close_finalize(&keys, Some((token, owner_dregg)));
    send_tx(&mut env.svm, &[finalize], &open.owner, &[&open.owner]);
    assert_eq!(token_balance(&env.svm, &owner_dregg), 8_500_000);
    assert!(env
        .svm
        .get_account(&keys.escrow())
        .is_none_or(|a| a.lamports == 0));
}

/// 48 tiles of arbitrary packed trits: a `K = 6144` weight matrix.
fn wide_tiles() -> Vec<u8> {
    (0..48u64 * 3712 / 32)
        .flat_map(|i| sha256(&[b"wide-tiles", &i.to_le_bytes()]))
        .collect()
}

#[test]
fn settled_receipts_and_wide_layers_are_disputable() {
    const WIDE: u64 = 92;
    const K: usize = 6144;
    let mut env = setup_env();
    register(&mut env, MODEL, 5120, bonsai_column::ROOT);
    let wide = ColumnWatcher::new(K as u32, N as u32, wide_tiles()).unwrap();
    register(&mut env, WIDE, K as u32, wide.weight_root());
    let (open, _) = open_sol(&mut env, 1, 1_000_000, 0x56);
    let channel = open.keys.address().to_bytes();

    // Layer 2 of a 64-layer pass runs on the wide model; its output is forged.
    let b: Vec<u8> = masked_row(7)
        .into_iter()
        .chain(masked_row(8))
        .take(5 * K)
        .collect();
    let tiles = wide_tiles();
    let mut y: Vec<u64> = (0..N)
        .map(|c| {
            let mut column = Vec::new();
            for bl in 0..K / 128 {
                let tile = &tiles[bl * 3712..][..3712];
                column.extend_from_slice(&tile[c * 28..(c + 1) * 28]);
                column.push(tile[128 * 28 + c]);
            }
            ptj1_dot_q5(&b, &column)
        })
        .collect();
    y[99] = (y[99] + 1) % PTJ1_Q5 as u64;

    // Ask a throwaway worker session to commit the roots of this projection.
    let mut commit = WorkerChannel::new(
        channel,
        open.keys.user.to_bytes(),
        WIDE,
        1_000_000,
        worker_key(&open.worker),
    );
    let layer = commit
        .attest(1, &b, y.clone(), vec![0; N], N, FEE)
        .unwrap()
        .projection;
    let mut layers = vec![layer; 64];
    for (i, other) in layers.iter_mut().enumerate() {
        if i != 2 {
            other.model_id = MODEL;
            other.prompt_root = [i as u8; 32];
        }
    }
    let (layer_root, path) = layer_tree(sha256, &layers, 2).unwrap();
    let receipt = DisputedReceipt::Layered {
        pipeline_model_id: MODEL,
        fee: FEE,
        aux_tag: [0; 32],
        index: 2,
        projection: layer,
        path,
    };
    let leaf = layered_receipt_leaf(sha256, MODEL, FEE, &[0; 32], &layer_root);
    assert_eq!(receipt.leaf(sha256), Some(leaf));
    let message = attest_message(&channel, 4, &leaf);
    let attestation = ed25519_dalek::Signer::sign(&worker_key(&open.worker), &message).to_bytes();
    let evidence = Evidence::for_row(channel, 4, receipt.clone(), attestation, &b, &y, 0).unwrap();
    let conviction = wide
        .convict(&open.keys.worker.to_bytes(), &evidence)
        .unwrap();
    assert_eq!(conviction.col, 99);

    let (case, cu) = open_case(
        &mut env,
        &open,
        &conviction,
        &conviction.dispute,
        K as u32,
        wide.weight_root(),
    );
    println!("[CU] DISPUTE_CHANNEL_PROJECTION (attested, 64-layer receipt, K=6144): {cu}");

    // A narrow column cache cannot resolve a wide case.
    let narrow = create_court_account(&mut env, &case.opener, 45 + 40 * 29);
    let mut data = vec![4u8];
    data.extend_from_slice(&[0; 8]);
    let buffer = court_buffer(&mut env, conviction.resolve_witness.clone());
    let mismatched = Instruction {
        program_id: env.court_id,
        accounts: vec![
            AccountMeta::new(case.case.pubkey(), false),
            AccountMeta::new_readonly(narrow.pubkey(), false),
            AccountMeta::new_readonly(buffer, false),
        ],
        data,
    };
    send_tx_err(&mut env.svm, &[mismatched], &case.opener, &[&case.opener]);

    let (verdict, cu) = judge(
        &mut env,
        &case,
        &conviction,
        K as u32,
        wide.weight_root(),
        conviction.col,
    );
    assert_eq!(verdict, [2, 3]);
    println!("[CU] PTJ1 resolve (K=6144): {cu}");
    let (ix, _) = slash_ix(&mut env, &open, &case);
    send_tx(&mut env.svm, &[ix], &case.opener, &[&case.opener]);
    assert_eq!(
        read_member(&env, open.keys.worker.as_array()).slashed_count,
        1
    );

    // A past receipt, proved against the checkpointed MMR root instead of a
    // fresh signature check.
    let mut mmr = ReceiptMmr::default();
    for i in 0..10_000u64 {
        if i == 4_321 {
            mmr.push(sha256, &leaf);
        } else {
            mmr.push(sha256, &sha256(&[&i.to_le_bytes()]));
        }
    }
    let state = ChannelState {
        seq: 10_000,
        cum_fee: 500_000,
        settled_mmr_root: mmr.root(sha256),
        receipt_leaf: sha256(&[&9_999u64.to_le_bytes()]),
    };
    let ixs = checkpoint_ixs(&env, &open, state, cosign(&open, state), false);
    send_tx(&mut env.svm, &ixs, &open.owner, &[&open.owner]);
    let proof = mmr.prove(sha256, 4_321).unwrap();
    // That statement is slashed. Forge another cell and commit it as a
    // one-layer pass in the receipt history.
    let mut other_y = y.clone();
    other_y[3] = (other_y[3] + 1) % PTJ1_Q5 as u64;
    let past = commit_flat(&open, &b, &other_y, WIDE);
    let flat = DisputedReceipt::Layered {
        pipeline_model_id: MODEL,
        fee: FEE,
        aux_tag: [1; 32],
        index: 0,
        projection: past,
        path: vec![],
    };
    let past_leaf = flat.leaf(sha256).unwrap();
    let mut mmr = ReceiptMmr::default();
    for i in 0..10_000u64 {
        if i == 4_321 {
            mmr.push(sha256, &past_leaf);
        } else {
            mmr.push(sha256, &sha256(&[&i.to_le_bytes()]));
        }
    }
    let state = ChannelState {
        seq: 10_001,
        settled_mmr_root: mmr.root(sha256),
        ..state
    };
    let ixs = checkpoint_ixs(&env, &open, state, cosign(&open, state), false);
    send_tx(&mut env.svm, &ixs, &open.owner, &[&open.owner]);
    let message = attest_message(&channel, 1, &past_leaf);
    let signed = ed25519_dalek::Signer::sign(&worker_key(&open.worker), &message).to_bytes();
    let evidence = Evidence::for_row(channel, 1, flat.clone(), signed, &b, &other_y, 0).unwrap();
    let mut conviction = wide
        .convict(&open.keys.worker.to_bytes(), &evidence)
        .unwrap();
    conviction.dispute = DisputeArgs {
        source: ReceiptSource::Settled {
            count: 10_000,
            index: 4_321,
            path: mmr.prove(sha256, 4_321).unwrap(),
        },
        receipt: flat.clone(),
    };
    let stale = DisputeArgs {
        source: ReceiptSource::Settled {
            count: 10_000,
            index: 4_321,
            path: proof,
        },
        receipt: flat,
    };
    let opener = Keypair::new();
    env.svm.airdrop(&opener.pubkey(), 1_000_000_000).unwrap();
    let account = create_court_account(&mut env, &opener, case_len(K as u32));
    let mut ixs = dispute_ixs(
        &env,
        &open,
        &conviction,
        &conviction.dispute,
        &opener.pubkey(),
        &account.pubkey(),
    );
    // A one-layer receipt with a 14-hash MMR proof fits a legacy transaction.
    let size = bincode_len(&ixs, &opener);
    println!("[channel] settled-receipt dispute transaction: {size} bytes");
    let mut wrong = ixs.clone();
    wrong[0].data = stale.encode();
    // A proof for the earlier history is refused against the new root.
    if stale.encode() != conviction.dispute.encode() {
        let refused = send_tx_err(&mut env.svm, &wrong, &opener, &[&opener, &account]);
        expect_error(&refused, DreggError::ChannelDisputeInvalid);
    }
    let cu = send_tx(
        &mut env.svm,
        &ixs.split_off(0),
        &opener,
        &[&opener, &account],
    );
    println!("[CU] DISPUTE_CHANNEL_PROJECTION (14-hash MMR proof, K=6144): {cu}");
}

fn commit_flat(open: &Open, b: &[u8], y: &[u64], model: u64) -> Projection {
    WorkerChannel::new(
        open.keys.address().to_bytes(),
        open.keys.user.to_bytes(),
        model,
        1_000_000,
        worker_key(&open.worker),
    )
    .attest(1, b, y.to_vec(), vec![0; y.len()], N, FEE)
    .unwrap()
    .projection
}

/// Serialized legacy transaction length.
fn bincode_len(ixs: &[Instruction], payer: &Keypair) -> usize {
    let message = Message::new(ixs, Some(&payer.pubkey()));
    1 + 64 * usize::from(message.header.num_required_signatures) + message.serialize().len()
}
