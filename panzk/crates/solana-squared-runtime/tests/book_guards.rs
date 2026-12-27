// SPDX-License-Identifier: AGPL-3.0-or-later
//! Book admission, authorization, balance, floor, and replay guards driven through
//! public `solana_squared_runtime::book` APIs:
//! - M12 (`Draft::order`, live `env.proved`): refuses both wrong-nonce validly-signed
//!   one-time-key orders and right-nonce invalid-signature orders, while accepting valid
//!   orders at the account's current nonce.
//! - M13 (`Draft::trade`, `!env.proved`): refuses both wrong-signer validly-signed
//!   Ed25519 orders and right-signer invalid-signature orders, while accepting valid
//!   owner-signed orders.
//! - M11 (`Draft::trade`, `!env.proved`): refuses both NATIVE and pool-asset balance
//!   shortfalls at the exact `-1` boundary, while accepting exact-balance buy and sell
//!   orders.
//! - M14 (`Work::land`): refuses unfunded and `takes - 1` note boxes at the early
//!   `land` guard before account creation / shielded note construction, while landing
//!   exact-`takes` boxes cleanly.
//! - M16 (`Work::act` `ChangeKey`): refuses one-time `ChangeKey` on a floored account
//!   even with a valid OTK signature (with and without `then`), while allowing the
//!   identical `ChangeKey` on an unfloored account.
//! - M42 (`Assembled::replays`): refuses non-checkpoint batches whose `after.made` or
//!   `after.records` diverged from member replay.

use std::path::Path;

use dreggference_wire::pool5::DrgPool5Note;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::fission::{Ask, Order};
use panzk_zkvm::solana_squared::note_box::NoteBox;
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::step::claims::vk_of;
use panzk_zkvm::solana_squared::step::{Batch, Keys, Root, home_of, narrow, orders, wide};
use panzk_zkvm::solana_squared::{Deposit, NATIVE, net, solana_key};
use solana_squared_runtime::again::EVERY;
use solana_squared_runtime::book::{
    Assembled, DeskState, Draft, Env, Entry, PLAIN, PublicItem, PublicPart, address_of, assemble,
};
use solana_squared_runtime::cli::{KeygenOptions, ROOM, generate_cluster_configs};
use solana_squared_runtime::config::{L1ExecutionKind, NetworkManifest};
use solana_squared_runtime::wire::{MempoolAction, PaidNote, ShieldedRecordWire};

const SOL: u64 = 1_000_000_000;
const FEE: u64 = 5_000;

fn run_batch(
    env: &mut Env,
    state: &mut DeskState,
    deposits: &[([u8; 32], u64)],
    actions: Vec<MempoolAction>,
) -> Assembled {
    let entries: Vec<Entry> = deposits
        .iter()
        .map(|(to, n)| Entry { of: Deposit::value(*n, solana_key(to)), brings: vec![] })
        .collect();
    let public = PublicPart {
        slot: state.tip.slot + 1,
        inbox: state.ledger.inbox,
        deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
        items: actions.into_iter().map(PublicItem::from).collect(),
        prices: [1, 1, 1_000],
        ..PublicPart::default()
    };
    let assembled = assemble(env, state, &public, &[], false).unwrap();
    *state = assembled.after.clone();
    assembled
}

fn manifest_with_room(dir: &Path, pool: bool, room: &str) -> NetworkManifest {
    generate_cluster_configs(&KeygenOptions {
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        pool,
        execution: L1ExecutionKind::in_room(room),
        ..KeygenOptions::new(dir.join("net"))
    })
    .unwrap()
    .manifest
}

fn manifest_with_pool(dir: &Path, pool: bool) -> NetworkManifest {
    manifest_with_room(dir, pool, ROOM)
}

fn unproved_env(m: &NetworkManifest, dir: &Path) -> Env {
    let mut env = Env::new(m, None, dir).unwrap();
    assert!(env.claimless && env.proved);
    env.claimless = false;
    env.proved = false;
    env
}

fn pool_deposits(m: &NetworkManifest) -> Vec<([u8; 32], u64)> {
    m.genesis_pool
        .as_ref()
        .unwrap()
        .deposits()
        .unwrap()
        .iter()
        .map(|(k, n)| (k[..32].try_into().unwrap(), *n))
        .collect()
}

fn vk_balances(state: &DeskState, key: &Root, asset: u64) -> [i128; 2] {
    let v = state.ledger.get(key).unwrap().as_vk().unwrap();
    [net(&v.port, NATIVE), net(&v.port, asset)]
}

/// M12: `Draft::order` on a live `env.proved` network must refuse BOTH:
/// (1) an order carrying a valid one-time signature for the wrong nonce (`v.nonce + 1`), and
/// (2) an order carrying the right nonce (`v.nonce`) with a corrupted signature,
/// while accepting a valid order at `v.nonce` and executing it against `provedPool`.
#[test]
fn proved_order_refuses_wrong_nonce_and_bad_signature() {
    let dir = tempfile::tempdir().unwrap();
    let m = manifest_with_pool(dir.path(), true);
    let mut env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    assert!(env.proved && env.claimless);
    let mut state = DeskState::genesis(&env, &m).unwrap();

    let keys = Keys::new([0x11; 32]);
    let owner = home_of(&keys.vk(), None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount {
        vk: keys.vk(),
        commitment: PLAIN,
        number: 0,
        signer_pubkey_hex: None,
    };
    let mut deposits = pool_deposits(&m);
    deposits.push((address_of(&owner), 20 * SOL));
    let setup = run_batch(&mut env, &mut state, &deposits, vec![create]);
    assert!(setup.results[0].is_ok(), "{:?}", setup.results);

    let proved = env.pool.as_ref().unwrap().proved.unwrap();
    let until = state.ledger.slot + 4;
    let base_order = orders::Order {
        market: proved.at,
        asset: proved.key.asset,
        sell: false,
        amount: SOL,
        least: 1,
        fee: FEE,
        last: until,
    };
    let make_action = |sig_bytes: Vec<u8>| MempoolAction::FissionOrder {
        owner_key: owner,
        signer_pubkey_hex: String::new(),
        sell: false,
        amount: SOL,
        least: 1,
        fee: FEE,
        until,
        signature_hex: hex::encode(sig_bytes),
    };

    // 1. Wrong nonce (nonce = 1 while account is at nonce = 0), VALID signature for nonce = 1.
    //    `order.signature.nonce != v.nonce` is true; `!order.good(&env.inst)` is false.
    let wrong_nonce_sig = keys
        .sign(1, &base_order.said(&env.inst, &owner, 1))
        .unwrap();
    let wrong_nonce_act = make_action(wrong_nonce_sig.to_bytes());
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_nonce = draft
        .offer(&mut env, PublicItem::from(wrong_nonce_act.clone()))
        .unwrap_err();
    assert!(
        err_nonce.contains("the owner's signature of an order"),
        "wrong-nonce order must be refused by Draft::order: {err_nonce}"
    );
    let bal_before = vk_balances(&state, &owner, proved.key.asset);
    let pool_before = state.proved_pool.unwrap();
    let b_nonce = run_batch(&mut env, &mut state, &[], vec![wrong_nonce_act]);
    assert!(
        b_nonce.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("the owner's signature of an order")),
        "assemble must refuse wrong-nonce order: {:?}",
        b_nonce.results
    );
    assert_eq!(vk_balances(&state, &owner, proved.key.asset), bal_before);
    assert_eq!(state.proved_pool.unwrap(), pool_before);

    // 2. Right nonce (nonce = 0), INVALID signature (corrupted salt bit).
    //    `order.signature.nonce != v.nonce` is false; `!order.good(&env.inst)` is true.
    let mut bad_sig = keys
        .sign(0, &base_order.said(&env.inst, &owner, 0))
        .unwrap();
    bad_sig.salt ^= 1;
    let bad_sig_act = make_action(bad_sig.to_bytes());
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_sig = draft
        .offer(&mut env, PublicItem::from(bad_sig_act.clone()))
        .unwrap_err();
    assert!(
        err_sig.contains("the owner's signature of an order"),
        "bad-signature order must be refused by Draft::order: {err_sig}"
    );
    let b_sig = run_batch(&mut env, &mut state, &[], vec![bad_sig_act]);
    assert!(
        b_sig.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("the owner's signature of an order")),
        "assemble must refuse bad-signature order: {:?}",
        b_sig.results
    );
    assert_eq!(vk_balances(&state, &owner, proved.key.asset), bal_before);
    assert_eq!(state.proved_pool.unwrap(), pool_before);

    // 3. Positive control: right nonce (0) and valid signature fills cleanly.
    let good_sig = keys
        .sign(0, &base_order.said(&env.inst, &owner, 0))
        .unwrap();
    let good_act = make_action(good_sig.to_bytes());
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    draft
        .offer(&mut env, PublicItem::from(good_act.clone()))
        .unwrap();
    let b_ok = run_batch(&mut env, &mut state, &[], vec![good_act]);
    assert!(b_ok.results[0].is_ok(), "{:?}", b_ok.results);
    let paid: u64 = b_ok.results[0].as_ref().unwrap()["paid"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    assert!(paid > 0);
    assert_eq!(b_ok.results[0].as_ref().unwrap()["proofMode"], "l1_proof");
    assert_eq!(
        vk_balances(&state, &owner, proved.key.asset),
        [bal_before[0] - i128::from(SOL + FEE), bal_before[1] + i128::from(paid)]
    );
    assert_eq!(state.proved_pool.unwrap().tokens, pool_before.tokens - paid);
    b_ok.tape.run().unwrap();
}

/// M13: `Draft::trade` (`!env.proved` Ed25519 AMM order path) must refuse BOTH:
/// (1) an attacker's valid Ed25519 signature naming the attacker's pubkey against the
///     victim's `owner_key` (`v.vk != wide(&vk_of(&VkDesc::Signer(signer)))` true,
///     `!signed_by(...)` false), and
/// (2) the victim's pubkey with a corrupted Ed25519 signature (`v.vk != ...` false,
///     `!signed_by(...)` true),
/// while accepting the victim's genuine signed order.
#[test]
fn unproved_trade_refuses_forged_signer_and_bad_signature() {
    let dir = tempfile::tempdir().unwrap();
    let m = manifest_with_room(dir.path(), true, "open");
    let mut env = unproved_env(&m, &dir.path().join("node"));
    let mut state = DeskState::genesis(&env, &m).unwrap();

    let victim = SigningKey::from_bytes(&[0x21; 32]);
    let victim_pk = victim.verifying_key().to_bytes();
    let victim_vk = vk_of(&VkDesc::Signer(victim_pk));
    let victim_key = home_of(&victim_vk, None, &PLAIN, 0);

    let attacker = SigningKey::from_bytes(&[0x22; 32]);
    let attacker_pk = attacker.verifying_key().to_bytes();

    let create = MempoolAction::CreateAccount {
        vk: victim_vk,
        commitment: PLAIN,
        number: 0,
        signer_pubkey_hex: Some(hex::encode(victim_pk)),
    };
    let mut deposits = pool_deposits(&m);
    deposits.push((address_of(&victim_key), 20 * SOL));
    let setup = run_batch(&mut env, &mut state, &deposits, vec![create]);
    assert!(setup.results[0].is_ok(), "{:?}", setup.results);

    let pool = env.pool.clone().unwrap();
    let until = state.ledger.slot + 4;
    let order = Order {
        pool: wide(&pool.pool),
        asset: pool.amm.asset,
        ask: Ask { sell: false, amount: SOL, least: 1 },
        fee: FEE,
        until,
    };
    let digest = order.signed_digest(&env.inst, &victim_key, 0);
    let make_action = |pk: [u8; 32], sig: [u8; 64]| MempoolAction::FissionOrder {
        owner_key: victim_key,
        signer_pubkey_hex: hex::encode(pk),
        sell: false,
        amount: SOL,
        least: 1,
        fee: FEE,
        until,
        signature_hex: hex::encode(sig),
    };

    let bal_before = vk_balances(&state, &victim_key, pool.amm.asset);
    let pool_before = state.pool.unwrap();

    // 1. Wrong signer (attacker pubkey + valid attacker signature over victim_key's digest).
    let wrong_signer = make_action(attacker_pk, attacker.sign(&digest).to_bytes());
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_wrong_signer = draft
        .offer(&mut env, PublicItem::from(wrong_signer.clone()))
        .unwrap_err();
    assert!(
        err_wrong_signer.contains("the owner's signature of an order"),
        "wrong signer must be refused: {err_wrong_signer}"
    );
    let b1 = run_batch(&mut env, &mut state, &[], vec![wrong_signer]);
    assert!(
        b1.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("the owner's signature of an order")),
        "assemble must refuse wrong signer: {:?}",
        b1.results
    );
    assert_eq!(vk_balances(&state, &victim_key, pool.amm.asset), bal_before);
    assert_eq!(state.pool.unwrap(), pool_before);

    // 2. Right signer (victim pubkey) + corrupted Ed25519 signature.
    let mut bad_sig = victim.sign(&digest).to_bytes();
    bad_sig[0] ^= 0x01;
    let forged_sig = make_action(victim_pk, bad_sig);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_bad_sig = draft
        .offer(&mut env, PublicItem::from(forged_sig.clone()))
        .unwrap_err();
    assert!(
        err_bad_sig.contains("the owner's signature of an order"),
        "bad signature must be refused: {err_bad_sig}"
    );
    let b2 = run_batch(&mut env, &mut state, &[], vec![forged_sig]);
    assert!(
        b2.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("the owner's signature of an order")),
        "assemble must refuse bad signature: {:?}",
        b2.results
    );
    assert_eq!(vk_balances(&state, &victim_key, pool.amm.asset), bal_before);
    assert_eq!(state.pool.unwrap(), pool_before);

    // 3. Positive control: victim's genuine signature fills cleanly.
    let good = make_action(victim_pk, victim.sign(&digest).to_bytes());
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    draft.offer(&mut env, PublicItem::from(good.clone())).unwrap();
    let b_ok = run_batch(&mut env, &mut state, &[], vec![good]);
    assert!(b_ok.results[0].is_ok(), "{:?}", b_ok.results);
    let bal_after = vk_balances(&state, &victim_key, pool.amm.asset);
    assert_eq!(bal_after[0], bal_before[0] - i128::from(SOL + FEE));
    assert!(bal_after[1] > 0);
    assert!(state.pool.unwrap().lamports > pool_before.lamports);
    b_ok.tape.run().unwrap();
}

/// M11: `Draft::trade` (`!env.proved` Ed25519 AMM order path) must refuse BOTH:
/// (1) a buy order whose NATIVE requirement (`amount + fee`) exceeds the account's
///     NATIVE balance by 1 lamport (without poisoning a valid sibling order in the batch), and
/// (2) a sell order whose asset requirement (`amount`) exceeds the account's asset
///     balance by 1 unit while NATIVE covers `fee`,
/// while accepting exact-balance buy and sell orders.
#[test]
fn unproved_trade_refuses_insufficient_native_and_asset_balance() {
    let dir = tempfile::tempdir().unwrap();
    let m = manifest_with_room(dir.path(), true, "open");
    let mut env = unproved_env(&m, &dir.path().join("node"));
    let mut state = DeskState::genesis(&env, &m).unwrap();

    let trader = SigningKey::from_bytes(&[0x31; 32]);
    let trader_pk = trader.verifying_key().to_bytes();
    let trader_vk = vk_of(&VkDesc::Signer(trader_pk));
    let trader_key = home_of(&trader_vk, None, &PLAIN, 0);

    let sibling = SigningKey::from_bytes(&[0x32; 32]);
    let sibling_pk = sibling.verifying_key().to_bytes();
    let sibling_vk = vk_of(&VkDesc::Signer(sibling_pk));
    let sibling_key = home_of(&sibling_vk, None, &PLAIN, 0);

    let mut deposits = pool_deposits(&m);
    // Exact `-1` NATIVE boundary for a buy of `SOL` with fee `FEE`.
    deposits.push((address_of(&trader_key), SOL + FEE - 1));
    deposits.push((address_of(&sibling_key), 5 * SOL));
    let setup = run_batch(
        &mut env,
        &mut state,
        &deposits,
        vec![
            MempoolAction::CreateAccount {
                vk: trader_vk,
                commitment: PLAIN,
                number: 0,
                signer_pubkey_hex: Some(hex::encode(trader_pk)),
            },
            MempoolAction::CreateAccount {
                vk: sibling_vk,
                commitment: PLAIN,
                number: 0,
                signer_pubkey_hex: Some(hex::encode(sibling_pk)),
            },
        ],
    );
    assert!(setup.results.iter().all(Result::is_ok), "{:?}", setup.results);

    let pool = env.pool.clone().unwrap();
    let sign_order = |env: &Env,
                      state: &DeskState,
                      sk: &SigningKey,
                      owner_key: Root,
                      sell: bool,
                      amount: u64,
                      until: u64| {
        let pk = sk.verifying_key().to_bytes();
        let nonce = state.ledger.get(&owner_key).unwrap().as_vk().unwrap().nonce;
        let order = Order {
            pool: wide(&pool.pool),
            asset: pool.amm.asset,
            ask: Ask { sell, amount, least: 1 },
            fee: FEE,
            until,
        };
        let sig = sk.sign(&order.signed_digest(&env.inst, &owner_key, nonce)).to_bytes();
        MempoolAction::FissionOrder {
            owner_key,
            signer_pubkey_hex: hex::encode(pk),
            sell,
            amount,
            least: 1,
            fee: FEE,
            until,
            signature_hex: hex::encode(sig),
        }
    };

    // 1. NATIVE shortfall by 1 lamport (`balance == SOL + FEE - 1`): Draft::offer refuses,
    //    and in a batch alongside a valid sibling trade, the bad order is refused cleanly
    //    while the sibling fills.
    let until = state.ledger.slot + 6;
    let short_buy = sign_order(&env, &state, &trader, trader_key, false, SOL, until);
    let good_sibling = sign_order(&env, &state, &sibling, sibling_key, false, SOL, until);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_native = draft
        .offer(&mut env, PublicItem::from(short_buy.clone()))
        .unwrap_err();
    assert!(
        err_native.contains("more than the account has"),
        "1-lamport NATIVE shortfall must be refused: {err_native}"
    );
    let b1 = run_batch(&mut env, &mut state, &[], vec![short_buy, good_sibling]);
    assert!(
        b1.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("more than the account has")),
        "underfunded buy must be refused: {:?}",
        b1.results
    );
    assert!(b1.results[1].is_ok(), "sibling valid trade must still fill: {:?}", b1.results);
    assert_eq!(vk_balances(&state, &trader_key, pool.amm.asset), [i128::from(SOL + FEE - 1), 0]);

    // 2. Positive control (buy at exact boundary): top up 1 lamport -> exact `SOL + FEE`,
    //    buy fills cleanly and leaves `trader_key` with `tokens > 0` and 0 lamports.
    let exact_buy = sign_order(&env, &state, &trader, trader_key, false, SOL, until);
    let b2 = run_batch(&mut env, &mut state, &[(address_of(&trader_key), 1)], vec![exact_buy]);
    assert!(b2.results[0].is_ok(), "exact-balance buy must succeed: {:?}", b2.results);
    let [lamports_after_buy, tokens_held] = vk_balances(&state, &trader_key, pool.amm.asset);
    assert_eq!(lamports_after_buy, 0);
    assert!(tokens_held > 0);
    let tokens_u64 = u64::try_from(tokens_held).unwrap();

    // Give `trader_key` exact `FEE` lamports so NATIVE covers the sell fee, leaving ONLY
    // the pool-asset balance short by 1 unit (`tokens_u64 + 1`).
    run_batch(&mut env, &mut state, &[(address_of(&trader_key), FEE)], vec![]);

    // 3. Asset shortfall by 1 unit (`sell = true`, NATIVE == FEE, asset == amount - 1).
    let short_sell = sign_order(&env, &state, &trader, trader_key, true, tokens_u64 + 1, until);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_asset = draft
        .offer(&mut env, PublicItem::from(short_sell.clone()))
        .unwrap_err();
    assert!(
        err_asset.contains("more than the account has"),
        "1-unit asset shortfall must be refused: {err_asset}"
    );
    let b3 = run_batch(&mut env, &mut state, &[], vec![short_sell]);
    assert!(
        b3.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("more than the account has")),
        "underfunded sell must be refused: {:?}",
        b3.results
    );
    assert_eq!(vk_balances(&state, &trader_key, pool.amm.asset), [i128::from(FEE), tokens_held]);

    // 4. Positive control (sell at exact asset & fee boundary): succeeds cleanly.
    let exact_sell = sign_order(&env, &state, &trader, trader_key, true, tokens_u64, until);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    draft.offer(&mut env, PublicItem::from(exact_sell.clone())).unwrap();
    let b4 = run_batch(&mut env, &mut state, &[], vec![exact_sell]);
    assert!(b4.results[0].is_ok(), "exact-balance sell must succeed: {:?}", b4.results);
    let [lamports_after_sell, tokens_after_sell] = vk_balances(&state, &trader_key, pool.amm.asset);
    assert_eq!(tokens_after_sell, 0);
    assert!(lamports_after_sell > 0);
    b4.tape.run().unwrap();
}

/// M14: `Work::land` must reject unfunded (`0`) and exact off-by-one (`takes - 1`) note
/// boxes at its early balance guard ("the box of this note has less than the note and the
/// fee") BEFORE account creation and shielded-note proof work, while landing exact-`takes`
/// boxes cleanly. (Double-guarded underneath by `panzk_ledger::step::Batch::lay`.)
#[test]
fn land_note_refuses_underfunded_box_at_exact_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let m = manifest_with_pool(dir.path(), true);

    let note = DrgPool5Note::standard([0; 32], SOL, [0x41; 32], [0x42; 24]);
    let takes = SOL + FEE;
    let make_land = |memo: [u8; 32]| MempoolAction::LandNote {
        salt: amm::shield_salt(&[note], 0),
        memo,
        note: PaidNote {
            asset: 0,
            amount: SOL,
            owner_hex: hex::encode(note.owner_root),
            salt_hex: hex::encode(note.salt),
        },
        fee: FEE,
        record: None,
    };

    // 1. Live `env.proved && env.claimless`: 0-lamport box fails at M14 early guard.
    let mut live_env = Env::new(&m, None, &dir.path().join("live")).unwrap();
    let mut live_state = DeskState::genesis(&live_env, &m).unwrap();
    let deposits = pool_deposits(&m);
    run_batch(&mut live_env, &mut live_state, &deposits, vec![]);
    let mut draft = Draft::new(&mut live_env, &live_state, &[]).unwrap();
    let err_zero = draft
        .offer(&mut live_env, PublicItem::from(make_land([0; 32])))
        .unwrap_err();
    assert!(
        err_zero.contains("the box of this note has less than the note and the fee"),
        "0-lamport box must hit land's early funding guard: {err_zero}"
    );

    // 2. Exact `takes - 1` boundary on local_steps (where `takes` succeeds as positive control).
    let open_m = manifest_with_room(&dir.path().join("open"), true, "open");
    let mut env = unproved_env(&open_m, &dir.path().join("local"));
    let mut state = DeskState::genesis(&env, &open_m).unwrap();
    let open_notes = env.pool.as_ref().unwrap().notes;
    let open_box = NoteBox { notes: open_notes, note: note.commitment(), lamports: SOL, fee: FEE, memo: [0; 32] };
    let mut init_deposits = pool_deposits(&open_m);
    init_deposits.push((address_of(&open_box.address()), takes - 1));
    run_batch(&mut env, &mut state, &init_deposits, vec![]);

    let land_act = make_land([0; 32]);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_short = draft
        .offer(&mut env, PublicItem::from(land_act.clone()))
        .unwrap_err();
    assert!(
        err_short.contains("the box of this note has less than the note and the fee"),
        "takes - 1 box must hit land's early funding guard: {err_short}"
    );
    let b_short = run_batch(&mut env, &mut state, &[], vec![land_act.clone()]);
    assert!(
        b_short.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("the box of this note has less than the note and the fee")),
        "assemble must report land's early funding guard: {:?}",
        b_short.results
    );
    assert_eq!(
        net(&state.ledger.get(&open_box.address()).unwrap().holds(), NATIVE),
        i128::from(takes - 1)
    );
    assert!(state.notes.as_ref().unwrap().find(&open_box.note).is_none());

    // 3. Positive control: deposit 1 more lamport -> exact `takes` lands the note cleanly.
    let b_ok = run_batch(
        &mut env,
        &mut state,
        &[(address_of(&open_box.address()), 1)],
        vec![land_act],
    );
    assert!(b_ok.results[0].is_ok(), "exact-takes box must land: {:?}", b_ok.results);
    assert!(state.notes.as_ref().unwrap().find(&open_box.note).is_some());
    assert_eq!(net(&state.ledger.get(&open_box.address()).unwrap().holds(), NATIVE), 0);
}

/// M16: `Work::act` (`MempoolAction::ChangeKey`) on a live `env.proved && env.claimless`
/// network must refuse a one-time `ChangeKey` targeting any account with `floor.is_some()`
/// at its explicit floor guard — even when the account holds a real OTK `vk` and the
/// signature is cryptographically valid (both alone and with a `then` continuation) —
/// while accepting the identical `ChangeKey` on an unfloored account.
/// (Double-guarded underneath by `Shown::and_over` / `collect_claims`: `0 proofs of 1 claims`.)
#[test]
fn change_key_refuses_account_with_upgrade_floor() {
    let dir = tempfile::tempdir().unwrap();
    let m = manifest_with_pool(dir.path(), false);
    let mut env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    assert!(env.proved && env.claimless);
    let mut state = DeskState::genesis(&env, &m).unwrap();

    let first = Keys::new([0x51; 32]);
    let next = first.next(0, 0).unwrap();
    let floor: Root = [0xF1, 1, 2, 3];

    let mut b = Batch::new(env.inst, &state.ledger);
    b.register(first.vk()).unwrap();
    let floored_key = b.create(first.vk(), Some(floor), PLAIN, 0).unwrap();
    let plain_key = b.create(first.vk(), None, PLAIN, 0).unwrap();
    state.ledger = b.ledger().clone();

    let inst = env.inst;
    let make_change = |account: Root, then: Option<MempoolAction>| MempoolAction::ChangeKey {
        account,
        next: next.vk(),
        auth_hex: hex::encode(
            first
                .changes(&account, &next.vk(), 0, &inst)
                .unwrap()
                .to_bytes(),
        ),
        then: then.map(Box::new),
    };

    // 1. Floored account with valid OTK ChangeKey (no `then`): refused at M16 floor guard.
    let floored_change = make_change(floored_key, None);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_floor = draft
        .offer(&mut env, PublicItem::from(floored_change.clone()))
        .unwrap_err();
    assert!(
        err_floor.contains("an account with a floor changes its key by what its floor asks"),
        "floored ChangeKey must be refused at M16 floor guard: {err_floor}"
    );
    let b1 = run_batch(&mut env, &mut state, &[], vec![floored_change]);
    assert!(
        b1.results[0]
            .as_ref()
            .is_err_and(|e| e.contains("an account with a floor changes its key by what its floor asks")),
        "assemble must report M16 floor guard: {:?}",
        b1.results
    );
    let v_floored = state.ledger.get(&floored_key).unwrap().as_vk().unwrap();
    assert_eq!(narrow(&v_floored.vk), Some(first.vk()));
    assert_eq!(v_floored.nonce, 0);

    // 2. Floored account with valid OTK ChangeKey + unsupported `then`: M16 must refuse
    //    BEFORE calling `batch.change_key` or inspecting `then`.
    let floored_then = make_change(
        floored_key,
        Some(MempoolAction::NameLetter { envelope_hex: String::new() }),
    );
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let err_then = draft
        .offer(&mut env, PublicItem::from(floored_then))
        .unwrap_err();
    assert!(
        err_then.contains("an account with a floor changes its key by what its floor asks"),
        "floored ChangeKey with `then` must be refused at M16 before `then`: {err_then}"
    );

    // 3. Positive control: identical unfloored account rotates cleanly with zero claims.
    let plain_change = make_change(plain_key, None);
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    draft
        .offer(&mut env, PublicItem::from(plain_change.clone()))
        .unwrap();
    let b_ok = run_batch(&mut env, &mut state, &[], vec![plain_change]);
    assert!(b_ok.results[0].is_ok(), "unfloored ChangeKey must succeed: {:?}", b_ok.results);
    assert!(b_ok.batch.claims().is_empty());
    let v_plain = state.ledger.get(&plain_key).unwrap().as_vk().unwrap();
    assert_eq!(narrow(&v_plain.vk), Some(next.vk()));
    assert_eq!(v_plain.nonce, 1_024);
}

/// M42: `Assembled::replays` on a non-checkpoint batch (`seq % EVERY != 0`) must refuse
/// divergence in both `after.made` and `after.records` (the two fields of
/// `After::of(&s, NonZeroU64::MAX).0` for all `1 <= seq < u64::MAX`), which are also
/// strictly covered by `DeskState::same_side_state` immediately below `book.rs:6027`.
#[test]
fn replays_refuses_tampered_after_made_and_records() {
    let dir = tempfile::tempdir().unwrap();
    let m = manifest_with_pool(dir.path(), false);
    let mut env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let pre = DeskState::genesis(&env, &m).unwrap();
    let public = PublicPart {
        slot: pre.tip.slot + 1,
        inbox: pre.ledger.inbox,
        items: vec![PublicItem::from(MempoolAction::CreateAccount {
            vk: Keys::new([0x61; 32]).vk(),
            commitment: PLAIN,
            number: 0,
            signer_pubkey_hex: None,
        })],
        prices: [1, 1, 1_000],
        ..PublicPart::default()
    };
    let mut a = assemble(&mut env, &pre, &public, &[], true).unwrap();
    assert_ne!(a.after.seq % EVERY.get(), 0);
    a.replays(&mut env, &pre, &public, &[], EVERY).unwrap();

    // 1. Tamper `after.made` -> refused.
    a.after.made[0] ^= 1;
    let err_made = a.replays(&mut env, &pre, &public, &[], EVERY).unwrap_err();
    a.after.made[0] ^= 1;
    assert!(
        err_made.contains("member replay made a different state"),
        "tampered after.made must be refused by replays: {err_made}"
    );

    // 2. Tamper `after.records` -> refused.
    a.after.records.pool.push(ShieldedRecordWire {
        commitment_hex: hex::encode([0xAA; 32]),
        leaf_index: 0,
        ciphertext_hex: hex::encode([0xBB; 32]),
        body_hex: hex::encode([0xCC; 40]),
        sealed_hex: None,
    });
    let err_records = a.replays(&mut env, &pre, &public, &[], EVERY).unwrap_err();
    a.after.records.pool.pop();
    assert!(
        err_records.contains("member replay made a different state"),
        "tampered after.records must be refused by replays: {err_records}"
    );

    // 3. Restored state passes cleanly.
    a.replays(&mut env, &pre, &public, &[], EVERY).unwrap();
}
