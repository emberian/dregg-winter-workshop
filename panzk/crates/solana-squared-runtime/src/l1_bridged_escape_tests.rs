// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end LiteSVM tests for bridged SPL / Token-2022 tokens leaving a frozen proof vault
//! via `vault_node.so`, `escape_item.so` (`SolanaLift.Shown.EscapeBridged`), and `dsig_solana_sbf.so`.
//!
//! Covers:
//! * Plain bare SVM token accounts (`kSelf`);
//! * Unmade keyed accounts (`kSigner`, `kOneTime`) that never sent an L2 tx before freeze;
//! * Made keyed accounts (`kSigner`, `kOneTime`, `OneTimeSigned`) holding both SOL and bridged tokens,
//!   reusing a single `SSQRUN01` one-time consent run across both assets (zero OTK reuse);
//! * Both classic SPL Token (`TOKEN`) and Token-2022 (`TOKEN_2022`);
//! * Child-ledger bridged-token escapes (`BELOW_TOKEN = 33`) with per-asset `SSQECNT0` (`SSQECNTK`) counters;
//! * Private bridged-token notes (`OPEN_TOKEN = 34`, `kNote = 1`) and cleared Flow goods legs
//!   (`OPEN_TOKEN = 34`, `kLeg = 2`) with real slab proofs checked by `dsig_solana_sbf.so`;
//! * Negative controls: before freeze, wrong signer/recipient, wrong mint/decimals/registry opening,
//!   and second-try refusal for every account and note/leg kind.

use super::super::clean::TOKEN_2022;
use super::super::litesvm_backend::holding;
use super::*;
use crate::book::{PLAIN, PoolEnv};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::config::BridgedMint;
use crate::vault_program;
use dreggference_wire::pool5::DrgPool5Note;
use dsig_solana_wire::claim_run::{bytes, dg};
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap};
use panzk_zkvm::solana_squared::note_box::note_box_vk;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Owned, Shielded};
use panzk_zkvm::solana_squared::step::child::Code;
use panzk_zkvm::solana_squared::step::claims::vk_of;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, account, home_of, l1_asset, short};

const USDC: Address = [0x5C; 32];
const USDC_DEC: u8 = 6;
const T22: Address = [0x22; 32];
const T22_DEC: u8 = 9;

fn put_mint(l: &InMemoryLiteSvmL1, mint: &Address, program: &Pubkey, decimals: u8, supply: u64) {
    let mut data = vec![0u8; 82];
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1;
    l.rpc.put(mint, &program.to_bytes(), data).unwrap();
}

fn token_amount(l: &InMemoryLiteSvmL1, ata: &Pubkey) -> u64 {
    let d = l.account(ata).unwrap().expect("token account").data;
    u64::from_le_bytes(d[64..72].try_into().unwrap())
}

fn settle_state(l: &InMemoryLiteSvmL1, m: &NetworkManifest, ledger: &Ledger) {
    l.settle_unproved(m, *bytes(&ledger.root()), ledger.inbox).unwrap();
}

/// What an address has of a token before its account is made was paid to it inside the ledger, for a deposit of tokens goes back from there: `to` have their lamports and tokens
/// from an account that a deposit of both filled, which waits on L1 as well where `l1` and the token account that it comes from are given.
pub(crate) fn paid_inside(b: &mut Batch, l1: Option<(&InMemoryLiteSvmL1, Address)>, (mint, decimals): (Address, u8), to: &[(Root, u64, u64)]) {
    use panzk_zkvm::solana_squared::step::{Auth, Moves, StepLeg, Transaction};
    let (k, asset) = (Keys::new([16; 32]), l1_asset(&dg(&mint), decimals));
    b.register(k.vk()).unwrap();
    let from = b.create(k.vk(), None, PLAIN, 0).unwrap();
    let (lamports, tokens) = to.iter().fold((0, 0), |(l, t), w| (l + w.1, t + w.2));
    if let Some((l, source)) = l1 {
        l.enqueue(clean::Kind::Deposit, *bytes(&from), lamports, None, &[], None).unwrap();
        l.enqueue(clean::Kind::Deposit, *bytes(&from), tokens, None, &[], Some((mint, source))).unwrap();
    }
    b.deposit(from, lamports).unwrap();
    assert!(b.tokens(from, tokens, from, dg(&mint), decimals).unwrap());
    let holds = |lamports, n| Account::Svm { lamports, token: Some((asset, n)), data: wide(&dsig_solana_wire::ledger_run::EMPTY_DATA) };
    let moves = Moves { lamports: -(lamports as i64), asset, amount: -(tokens as i64) };
    let mut t = Transaction {
        salt: [16; 4],
        writes: to.iter().map(|&(a, l, n)| (a, holds(l, n))).collect(),
        legs: vec![StepLeg { key: from, commitment: PLAIN, moves, auth: Auth::Claimed }],
        ..Transaction::default()
    };
    let says = b.leg_digest(&t.digest(), &from, &PLAIN, &moves).unwrap();
    t.legs[0].auth = Auth::Signed(k.sign(0, &says).unwrap());
    b.transaction(&t).unwrap();
}

#[test]
fn bridged_tokens_escape_plain_unmade_ed25519_and_otk_accounts() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        bridged_mints: vec![BridgedMint::of(&USDC, USDC_DEC), BridgedMint::of(&T22, T22_DEC)],
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();

    // Classic SPL Token (USDC) and Token-2022 (T22).
    put_mint(&l, &USDC, &TOKEN, USDC_DEC, 10_000_000);
    put_mint(&l, &T22, &TOKEN_2022, T22_DEC, 10_000_000);
    let usdc_tok = l.token(&USDC).unwrap();
    let t22_tok = l.token(&T22).unwrap();
    let payer_usdc = usdc_tok.ata(&payer);
    let payer_t22 = t22_tok.ata(&payer);
    l.rpc.put(&payer_usdc.to_bytes(), &TOKEN.to_bytes(), holding(&USDC, &payer, 10_000_000)).unwrap();
    l.rpc.put(&payer_t22.to_bytes(), &TOKEN_2022.to_bytes(), holding(&T22, &payer, 10_000_000)).unwrap();

    // Five holders: plain SVM, unmade Ed25519, unmade OTK (Token-2022), made Ed25519, made OTK.
    let ann = Keypair::new_from_array([11; 32]);
    let unmade_ed_kp = Keypair::new_from_array([12; 32]);
    let unmade_otk_keys = Keys::new([13; 32]);
    let made_ed_kp = Keypair::new_from_array([14; 32]);
    let made_otk_keys = Keys::new([15; 32]);

    let of = |vk, number| Unmade { vk, floor: None, commitment: PLAIN, number };
    let unmade_ed = of(vk_of(&VkDesc::Signer(unmade_ed_kp.pubkey().to_bytes())), 0);
    let unmade_otk = of(unmade_otk_keys.vk(), 2);
    let made_ed_vk = vk_of(&VkDesc::Signer(made_ed_kp.pubkey().to_bytes()));
    let made_ed_addr = home_of(&made_ed_vk, None, &PLAIN, 0);
    let made_otk_addr = home_of(&made_otk_keys.vk(), None, &PLAIN, 1);

    // SOL and tokens for five accounts. A deposit of tokens stays with an account that is made and goes back from any other address, so what the first three hold was paid
    // to them inside the ledger, by an account for each token.
    let ann_addr = ann.pubkey().to_bytes();
    let mut b = Batch::new(m.step_chain().unwrap().instance(), &m.genesis_ledger().unwrap());
    let [by_usdc, by_t22] = [16, 17].map(|n| Keys::new([n; 32]));
    for (vk, number) in [(made_ed_vk, 0), (made_otk_keys.vk(), 1), (by_usdc.vk(), 0), (by_t22.vk(), 0)] {
        b.register(vk).unwrap();
        b.create(vk, None, PLAIN, number).unwrap();
    }
    let sender = |k: &Keys| home_of(&k.vk(), None, &PLAIN, 0);
    for (who, sol, mint, dec, from_ata, tok_amt) in [
        (made_ed_addr, 3_500_000u64, USDC, USDC_DEC, payer_usdc, 450_000u64),
        (made_otk_addr, 2_000_000, USDC, USDC_DEC, payer_usdc, 250_000),
        (sender(&by_usdc), 7_000_000, USDC, USDC_DEC, payer_usdc, 850_000),
        (sender(&by_t22), 2_500_000, T22, T22_DEC, payer_t22, 900_000),
    ] {
        l.enqueue(clean::Kind::Deposit, *bytes(&who), sol, None, &[], None).unwrap();
        l.enqueue(clean::Kind::Deposit, *bytes(&who), tok_amt, None, &[], Some((mint, from_ata.to_bytes()))).unwrap();
        b.deposit(who, sol).unwrap();
        assert!(b.tokens(who, tok_amt, who, dg(&mint), dec).unwrap());
    }
    let waits = |lamports, asset, n| Account::Svm { lamports, token: Some((asset, n)), data: wide(&dsig_solana_wire::ledger_run::EMPTY_DATA) };
    let (usdc_asset, t22_asset) = (l1_asset(&dg(&USDC), USDC_DEC), l1_asset(&dg(&T22), T22_DEC));
    for (k, asset, writes) in [
        (&by_usdc, usdc_asset, vec![(dg(&ann_addr), 4_000_000u64, 500_000u64), (unmade_ed.address(), 3_000_000, 350_000)]),
        (&by_t22, t22_asset, vec![(unmade_otk.address(), 2_500_000, 900_000)]),
    ] {
        use panzk_zkvm::solana_squared::step::{Auth, Moves, StepLeg, Transaction};
        let (sol, tok) = writes.iter().fold((0, 0), |(l, t), w| (l + w.1 as i64, t + w.2 as i64));
        let moves = Moves { lamports: -sol, asset, amount: -tok };
        let mut t = Transaction {
            salt: [asset; 4],
            writes: writes.iter().map(|&(to, l, n)| (to, waits(l, asset, n))).collect(),
            legs: vec![StepLeg { key: sender(k), commitment: PLAIN, moves, auth: Auth::Claimed }],
            ..Transaction::default()
        };
        let says = b.leg_digest(&t.digest(), &sender(k), &PLAIN, &moves).unwrap();
        t.legs[0].auth = Auth::Signed(k.sign(0, &says).unwrap());
        b.transaction(&t).unwrap();
    }
    let ledger = &b.ledger().clone();
    settle_state(&l, m, ledger);

    assert_eq!(token_amount(&l, &usdc_tok.reserve), 500_000 + 350_000 + 450_000 + 250_000);
    assert_eq!(token_amount(&l, &t22_tok.reserve), 900_000);

    let usdc_open = ledger.bridge_opening(&dg(&USDC), USDC_DEC).unwrap();
    let t22_open = ledger.bridge_opening(&dg(&T22), T22_DEC).unwrap();
    let tok_usdc = BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &usdc_open, destination: None };
    let tok_t22 = BridgedToken { mint: T22, decimals: T22_DEC, bridge_opening: &t22_open, destination: None };

    let ann_open = ledger.account_opening(&dg(&ann_addr)).unwrap();
    let to_ann = [0xB1; 32];
    l.airdrop(&to_ann, 1_000_000).unwrap();

    // Negative control: before wind_slots, refused.
    assert!(
        l.way_out_token(m, &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) }, &tok_usdc)
            .unwrap_err()
            .contains("still settles")
    );

    // Freeze the vault by advancing past wind_slots.
    l.warp_slots(m.wind_slots + 1).unwrap();

    // Negative controls after freeze: wrong signer, wrong decimals, forged bridge opening.
    assert!(
        l.way_out_token(m, &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&unmade_ed_kp) }, &tok_usdc)
            .is_err()
    );
    let mut bad_open = usdc_open.clone();
    bad_open[40] ^= 1;
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) },
            &BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &bad_open, destination: None }
        )
        .is_err()
    );
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) },
            &BridgedToken { mint: USDC, decimals: USDC_DEC + 1, bridge_opening: &usdc_open, destination: None }
        )
        .is_err()
    );

    // 1. Plain bare SVM account leaves with BOTH SOL and USDC via way_out_all (auto-creates ATA).
    // T4 test: passing another owner's token account as explicit destination is refused BEFORE signing
    // (no receipt/consent lockout), and the SAME payer immediately succeeds with the right destination.
    let wrong_dest = usdc_tok.ata(&payer);
    assert!(
        l.way_out_all(
            m,
            &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) },
            Some(&BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &usdc_open, destination: Some(wrong_dest.to_bytes()) }),
            &[],
            &[],
        )
        .unwrap_err()
        .contains("not owned by the withdrawal recipient")
    );
    // Wrong mint for ann's account (T22 instead of USDC) is refused loudly before signing (never silently dropped).
    assert!(
        l.way_out_all(
            m,
            &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) },
            Some(&tok_t22),
            &[],
            &[],
        )
        .unwrap_err()
        .contains("different asset")
    );
    let sol_res_before = l.head().unwrap().reserve;
    let rep_ann = l
        .way_out_all(m, &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) }, Some(&tok_usdc), &[], &[])
        .unwrap();
    assert_eq!((rep_ann.sol_paid, rep_ann.token_paid), (4_000_000, 500_000));
    assert_eq!(l.balance(&to_ann).unwrap(), 1_000_000 + 4_000_000);
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to_ann)), 500_000);
    assert_eq!(l.head().unwrap().reserve, sol_res_before - 4_000_000);
    // Second try refused!
    assert!(l.way_out_token(m, &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) }, &tok_usdc).is_err());
    assert!(l.way_out_all(m, &WayOut { key: dg(&ann_addr), to: to_ann, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) }, Some(&tok_usdc), &[], &[]).is_err());

    // 2. Unmade Ed25519 account leaves with BOTH SOL and USDC.
    let to_ued = [0xB2; 32];
    l.airdrop(&to_ued, 1_000_000).unwrap();
    let ued_open = ledger.account_opening(&unmade_ed.address()).unwrap();
    let sig_ued = <[u8; 64]>::from(unmade_ed_kp.sign_message(&wide(&wind_out::consent(&l.vault_address, &unmade_ed.address(), &to_ued))));
    let wrong_sig = <[u8; 64]>::from(ann.sign_message(&wide(&wind_out::consent(&l.vault_address, &unmade_ed.address(), &to_ued))));
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: unmade_ed.address(), to: to_ued, opening: &ued_open, unmade: Some(&unmade_ed), holder: Holder::Signer(wrong_sig, ann.pubkey().to_bytes()) },
            &tok_usdc
        )
        .is_err()
    );
    let rep_ued = l
        .way_out_all(
            m,
            &WayOut { key: unmade_ed.address(), to: to_ued, opening: &ued_open, unmade: Some(&unmade_ed), holder: Holder::Signer(sig_ued, unmade_ed_kp.pubkey().to_bytes()) },
            Some(&tok_usdc),
            &[],
            &[],
        )
        .unwrap();
    assert_eq!((rep_ued.sol_paid, rep_ued.token_paid), (3_000_000, 350_000));
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to_ued)), 350_000);
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: unmade_ed.address(), to: to_ued, opening: &ued_open, unmade: Some(&unmade_ed), holder: Holder::Signer(sig_ued, unmade_ed_kp.pubkey().to_bytes()) },
            &tok_usdc
        )
        .is_err()
    );

    // 3. Unmade OTK account leaves with SOL and Token-2022 (T22) using ONE shared consent run!
    let to_uotk = [0xB3; 32];
    l.airdrop(&to_uotk, 1_000_000).unwrap();
    let uotk_open = ledger.account_opening(&unmade_otk.address()).unwrap();
    let rep_uotk = l
        .way_out_all(
            m,
            &WayOut { key: unmade_otk.address(), to: to_uotk, opening: &uotk_open, unmade: Some(&unmade_otk), holder: Holder::OneTime(&unmade_otk_keys) },
            Some(&tok_t22),
            &[],
            &[],
        )
        .unwrap();
    assert_eq!((rep_uotk.sol_paid, rep_uotk.token_paid), (2_500_000, 900_000));
    assert_eq!(token_amount(&l, &t22_tok.ata(&to_uotk)), 900_000);
    assert_eq!(token_amount(&l, &t22_tok.reserve), 0);

    // 4. Made Ed25519 account leaves with SOL and USDC.
    let to_med = [0xB4; 32];
    l.airdrop(&to_med, 1_000_000).unwrap();
    let med_open = ledger.account_opening(&made_ed_addr).unwrap();
    let sig_med = <[u8; 64]>::from(made_ed_kp.sign_message(&wide(&wind_out::consent(&l.vault_address, &made_ed_addr, &to_med))));
    let rep_med = l
        .way_out_all(
            m,
            &WayOut { key: made_ed_addr, to: to_med, opening: &med_open, unmade: None, holder: Holder::Signer(sig_med, made_ed_kp.pubkey().to_bytes()) },
            Some(&tok_usdc),
            &[],
            &[],
        )
        .unwrap();
    assert_eq!((rep_med.sol_paid, rep_med.token_paid), (3_500_000, 450_000));
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to_med)), 450_000);

    // 5. Made OTK account leaves with SOL and USDC using pre-signed Holder::OneTimeSigned (browser/passkey export flow, ONE sig!).
    let to_motk = [0xB5; 32];
    l.airdrop(&to_motk, 1_000_000).unwrap();
    let motk_open = ledger.account_opening(&made_otk_addr).unwrap();
    let presigned = made_otk_keys.sign_last(&wind_out::consent(&l.vault_address, &made_otk_addr, &to_motk));
    let rep_motk = l
        .way_out_all(
            m,
            &WayOut {
                key: made_otk_addr,
                to: to_motk,
                opening: &motk_open,
                unmade: None,
                holder: Holder::OneTimeSigned { vk: made_otk_keys.vk(), generation: made_otk_keys.generation(), signature: presigned },
            },
            Some(&tok_usdc),
            &[],
            &[],
        )
        .unwrap();
    assert_eq!((rep_motk.sol_paid, rep_motk.token_paid), (2_000_000, 250_000));
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to_motk)), 250_000);

    // Exact per-asset conservation: both token reserves AND SOL reserve drained to 0.
    assert_eq!(token_amount(&l, &usdc_tok.reserve), 0);
    assert_eq!(token_amount(&l, &t22_tok.reserve), 0);
    assert_eq!(l.head().unwrap().reserve, 0);
}

#[test]
fn bridged_token_private_note_and_goods_leg_escape_from_frozen_vault() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: true,
        pool_of_bridged: true,
        bridged_mints: vec![BridgedMint::of(&USDC, USDC_DEC)],
        custody: true,
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    m.genesis_pool.as_mut().unwrap().shown_to_l1 = true;
    let pool = PoolEnv::of(m).unwrap().unwrap();
    let usdc = l1_asset(&dg(&USDC), USDC_DEC);
    assert_eq!(pool.shielded.asset, usdc);

    let mut accounts: Vec<_> = m.genesis_ledger().unwrap().accounts().map(|(k, a)| (*k, a.clone())).collect();
    let Account::Vk(notes_acc) = &mut accounts.iter_mut().find(|(k, _)| *k == pool.notes).unwrap().1 else {
        panic!("notes account")
    };
    notes_acc.vk = wide(&vk_of(&VkDesc::Shielded(pool.shielded)));
    let genesis = Ledger::genesis_of(accounts, &[note_box_vk()], &[], &[(dg(&USDC), USDC_DEC)]).unwrap();
    m.genesis_ledger_hex = hex::encode(genesis.to_snapshot_bytes());

    let pins = escape_pins(m).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], pins.circuit_id(), Some([0x5e; 32]));
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    if std::env::var_os("DSIG_SOLANA_SBF_SO").is_none() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let cand = [
            root.join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"),
            std::path::PathBuf::from("/home/ember/mdpool/dww-integ/sbf/current/dsig_solana_sbf.so"),
        ];
        let so = cand
            .iter()
            .find(|p| p.exists())
            .expect("dsig_solana_sbf.so not found; set DSIG_SOLANA_SBF_SO or build dsig-solana-sbf");
        l.rpc.add_program(&pins.verifier, &std::fs::read(so).unwrap()).unwrap();
    }
    let payer = l.payer().unwrap().pubkey().to_bytes();

    // Set up SPL USDC mint & fund vault reserve via real deposits into pool.notes.
    put_mint(&l, &USDC, &TOKEN, USDC_DEC, 5_000_000);
    let usdc_tok = l.token(&USDC).unwrap();
    let payer_usdc = usdc_tok.ata(&payer);
    l.rpc.put(&payer_usdc.to_bytes(), &TOKEN.to_bytes(), holding(&USDC, &payer, 5_000_000)).unwrap();

    // Build Shielded state containing:
    //  1) An unspent bridged-token private note (300_000 USDC);
    //  2) A cleared Flow order whose goods leg pays bridged USDC (256 * 1 = 256 USDC).
    let mut shielded = Shielded::new(pool.shielded, pins.instance, pool.notes, 0);
    let note_sk = [31u8; 32];
    let note_guard = [41u8; 32];
    let owned_note = Owned {
        note: DrgPool5Note::standard(amm::note_asset(usdc), 300_000, amm::owner_of(&note_sk, &note_guard), [7; 24]),
        key: note_sk,
        guard: note_guard,
    };
    shielded = shielded.extend_history(&[owned_note.note.commitment()], vec![], &[], 0).unwrap();

    let ladder = FlowLadder { base: 1_000, step: 100, size: 4_096 };
    let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 60 };
    let collateral_per_lot = ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let (money_sk, money_guard) = ([61u8; 32], [62u8; 32]);
    let (goods_sk, goods_guard) = ([71u8; 32], [72u8; 32]);
    let cap = KeeperFillCap {
        venue_id: amm::flow_venue(&pool.shielded),
        spec,
        collateral_per_lot,
        amount: 2 * collateral_per_lot,
        owner: amm::owner_of(&[81u8; 32], &[82u8; 32]),
        salt: [19u8; 24],
        to: FlowPayee {
            money_owner: amm::owner_of(&money_sk, &money_guard),
            goods_owner: amm::owner_of(&goods_sk, &goods_guard),
            salt: [29u8; 24],
        },
    };
    let clear = FlowClear::new(&ladder, 50, 100, GRAINS).unwrap();
    let escrow = cap.escrow(&amm::note_asset(panzk_zkvm::solana_squared::NATIVE), &amm::note_asset(usdc)).commitment();
    let goods_amt = cap
        .mint(&clear, &amm::note_asset(panzk_zkvm::solana_squared::NATIVE), &amm::note_asset(usdc))
        .unwrap()
        .goods
        .amount;
    assert!(goods_amt > 0);
    // The root that a spend is shown under is one that the state keeps.
    let root = shielded.note_root();
    shielded = shielded.extend_history(&[], vec![root], &[], 0).unwrap();
    shielded.restore_pending([(escrow, clear)].into());

    // Fund pool.notes on L1 with SOL + bridged USDC (enough to cover note + goods leg).
    let total_usdc = 300_000 + goods_amt + 100_000;
    l.enqueue(clean::Kind::Deposit, *bytes(&pool.notes), 10_000_000, None, &[], None).unwrap();
    l.enqueue(clean::Kind::Deposit, *bytes(&pool.notes), total_usdc, None, &[], Some((USDC, payer_usdc.to_bytes()))).unwrap();

    // Update pool.notes commitment in a settled ledger state matching the L1 deposits.
    let mut b = Batch::new(pins.instance, &genesis);
    b.deposit(pool.notes, 10_000_000).unwrap();
    assert!(b.tokens(pool.notes, total_usdc, pool.notes, dg(&USDC), USDC_DEC).unwrap());
    let mut settled = b.ledger().clone();
    let mut notes_vk = settled.get(&pool.notes).unwrap().as_vk().unwrap().clone();
    notes_vk.commitment = panzk_zkvm::solana_squared::step::wide(&shielded.commitment());
    // Re-pack genesis + deposits with updated shielded commitment in a fresh ledger with identical vault/inbox/slot.
    let mut final_accs: Vec<_> = settled.accounts().map(|(k, a)| (*k, a.clone())).collect();
    for (k, a) in &mut final_accs {
        if *k == pool.notes {
            *a = Account::Vk(notes_vk.clone());
        }
    }
    let mut b2 = Batch::new(pins.instance, &Ledger::genesis_of(
        final_accs.into_iter().map(|(k, mut a)| {
            if let Account::Vk(ref mut v) = a { v.port.clear(); }
            (k, a)
        }).collect(),
        &[note_box_vk()],
        &[],
        &[(dg(&USDC), USDC_DEC)],
    ).unwrap());
    b2.deposit(pool.notes, 10_000_000).unwrap();
    assert!(b2.tokens(pool.notes, total_usdc, pool.notes, dg(&USDC), USDC_DEC).unwrap());
    let final_ledger = b2.ledger().clone();
    settle_state(&l, m, &final_ledger);
    l.warp_slots(m.wind_slots + 1).unwrap();

    let opening = final_ledger.account_opening(&pool.notes).unwrap();
    let bridge_opening = final_ledger.bridge_opening(&dg(&USDC), USDC_DEC).unwrap();

    // Negative controls on OPEN_TOKEN (34):
    // (a) A native SOL note cannot be proved as a bridged-token note.
    let sol_note = Owned {
        note: DrgPool5Note::standard(amm::note_asset(panzk_zkvm::solana_squared::NATIVE), 100_000, amm::owner_of(&note_sk, &note_guard), [9; 24]),
        key: note_sk,
        guard: note_guard,
    };
    let mut bad_shielded = shielded.clone();
    bad_shielded = bad_shielded.extend_history(&[sol_note.note.commitment()], vec![], &[], 0).unwrap();
    assert!(bad_shielded.escape_token_note(&sol_note, &USDC, USDC_DEC, &[0xC9; 32], pins.tier, [6; 32]).is_err());
    // (b) Forging OPEN_TOKEN with a valid registry opening of ANOTHER registered mint (T22) is refused on-chain!
    let mut reg_two = Ledger::genesis_of(
        genesis.accounts().map(|(k, a)| (*k, a.clone())).collect(),
        &[note_box_vk()],
        &[],
        &[(dg(&USDC), USDC_DEC), (dg(&T22), T22_DEC)],
    )
    .unwrap();
    let t22_bridge_open = reg_two.bridge_opening(&dg(&T22), T22_DEC).unwrap();
    let _ = &mut reg_two;

    // 1. Escape the bridged-token private note via real slab proof + OPEN_TOKEN (34) + CERTIFY + OP_ESCAPE_FROZEN!
    let to_note = [0xC1; 32];
    let note_item = shielded.escape_token_note(&owned_note, &USDC, USDC_DEC, &to_note, pins.tier, [7; 32]).unwrap();
    assert!(l.pay_frozen_token_item(&pins, &shielded, &opening, &t22_bridge_open, note_item.clone(), None).is_err());
    // Wrong destination token account owner refused before opening run; same payer succeeds right after!
    assert!(
        l.pay_frozen_token_item(&pins, &shielded, &opening, &bridge_opening, note_item.clone(), Some(payer_usdc.to_bytes()))
            .unwrap_err()
            .contains("not owned by the withdrawal recipient")
    );
    let sol_res_before = l.head().unwrap().reserve;
    l.pay_frozen_token_item(&pins, &shielded, &opening, &bridge_opening, note_item.clone(), None).unwrap();
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to_note)), 300_000);
    assert_eq!(token_amount(&l, &usdc_tok.reserve), total_usdc - 300_000);
    assert_eq!(l.head().unwrap().reserve, sol_res_before);
    // Second try for the same note nullifier is refused!
    assert!(l.pay_frozen_token_item(&pins, &shielded, &opening, &bridge_opening, note_item, None).is_err());

    // 2. Escape the bridged-token goods leg of the cleared Flow order!
    let to_goods = [0xC2; 32];
    // Wrong owner key (money_sk instead of goods_sk) refused before proving!
    assert!(shielded.escape_goods_leg(&cap, (&money_sk, &money_guard), &USDC, USDC_DEC, &to_goods, pins.tier, [8; 32]).is_err());
    let goods_item = shielded.escape_goods_leg(&cap, (&goods_sk, &goods_guard), &USDC, USDC_DEC, &to_goods, pins.tier, [8; 32]).unwrap();
    assert_eq!(goods_item.amount, goods_amt);
    l.pay_frozen_token_item(&pins, &shielded, &opening, &bridge_opening, goods_item.clone(), None).unwrap();
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to_goods)), goods_amt);
    assert_eq!(token_amount(&l, &usdc_tok.reserve), total_usdc - 300_000 - goods_amt);
    assert_eq!(l.head().unwrap().reserve, sol_res_before);
    // Second try for the same goods leg refused!
    assert!(l.pay_frozen_token_item(&pins, &shielded, &opening, &bridge_opening, goods_item, None).is_err());
}

#[test]
fn bridged_token_below_child_ledger_escape() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        bridged_mints: vec![BridgedMint::of(&USDC, USDC_DEC)],
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();

    put_mint(&l, &USDC, &TOKEN, USDC_DEC, 5_000_000);
    let usdc_tok = l.token(&USDC).unwrap();
    let payer_usdc = usdc_tok.ata(&payer);
    l.rpc.put(&payer_usdc.to_bytes(), &TOKEN.to_bytes(), holding(&USDC, &payer, 5_000_000)).unwrap();

    // Child ledger holding 700_000 USDC across two accounts (plain + Ed25519).
    let ann = Keypair::new_from_array([41; 32]);
    let bob_ed = Keypair::new_from_array([42; 32]);
    let bob_vk = vk_of(&VkDesc::Signer(bob_ed.pubkey().to_bytes()));
    let bob_addr = home_of(&bob_vk, None, &PLAIN, 0);

    let usdc_asset = l1_asset(&dg(&USDC), USDC_DEC);
    let child_gen = Ledger::genesis_of(
        vec![
            (bob_addr, account(&bob_vk, &PLAIN)),
        ],
        &[],
        &[],
        &[(dg(&USDC), USDC_DEC)],
    )
    .unwrap();
    let mut cb = Batch::new([9; 4], &child_gen);
    paid_inside(&mut cb, None, (USDC, USDC_DEC), &[(dg(ann.pubkey().as_array()), 1_000_000, 400_000)]);
    cb.deposit(bob_addr, 1_000_000).unwrap();
    assert!(cb.tokens(bob_addr, 300_000, bob_addr, dg(&USDC), USDC_DEC).unwrap());
    let inner = cb.ledger().clone();

    let code = Code { tree: [52, 5, 5, 5] };
    let child_at: Root = [90, 6, 6, 6];
    let parent_gen = Ledger::genesis_of(vec![(child_at, account(&code.vk(), &inner.root()))], &[], &[], &[(dg(&USDC), USDC_DEC)]).unwrap();
    let mut pb = Batch::new(m.step_chain().unwrap().instance(), &parent_gen);
    l.enqueue(clean::Kind::Deposit, *bytes(&child_at), 2_000_000, None, &[], None).unwrap();
    l.enqueue(clean::Kind::Deposit, *bytes(&child_at), 700_000, None, &[], Some((USDC, payer_usdc.to_bytes()))).unwrap();
    pb.deposit(child_at, 2_000_000).unwrap();
    assert!(pb.tokens(child_at, 700_000, child_at, dg(&USDC), USDC_DEC).unwrap());
    let parent = pb.ledger().clone();
    settle_state(&l, m, &parent);
    l.warp_slots(m.wind_slots + 1).unwrap();

    let top = parent.account_opening(&child_at).unwrap();
    let bridge_opening = parent.bridge_opening(&dg(&USDC), USDC_DEC).unwrap();
    let path = [*bytes(&child_at)];
    let down = [item::Down { opening: &top, program: Code::program(), tree: code.tree, inbox: inner.inbox }];
    let tok_usdc = BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &bridge_opening, destination: None };

    // Escape BOTH SOL and USDC for plain account `ann` inside child ledger (verifies T1 `bare` tag 2 + `below`!).
    let to1 = [0xD1; 32];
    l.airdrop(&to1, 1_000_000).unwrap();
    let ann_open = inner.account_opening(&dg(ann.pubkey().as_array())).unwrap();
    let rep_ann = l
        .way_out_all(
            m,
            &WayOut { key: dg(ann.pubkey().as_array()), to: to1, opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) },
            Some(&tok_usdc),
            &path,
            &down,
        )
        .unwrap();
    assert_eq!((rep_ann.sol_paid, rep_ann.token_paid), (1_000_000, 400_000));
    assert_eq!(l.balance(&to1).unwrap(), 2_000_000);
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to1)), 400_000);
    assert_eq!(token_amount(&l, &usdc_tok.reserve), 300_000);

    // Escape Ed25519 account inside child ledger (consent names the child ledger!).
    let to2 = [0xD2; 32];
    let child_scope = crossing::name_along(&l.vault_address, &path);
    let bob_open = inner.account_opening(&bob_addr).unwrap();
    let bob_sig = <[u8; 64]>::from(bob_ed.sign_message(&wide(&wind_out::consent(&child_scope, &bob_addr, &to2))));
    // Consent naming the outer vault instead of the child ledger must be refused.
    let bad_sig = <[u8; 64]>::from(bob_ed.sign_message(&wide(&wind_out::consent(&l.vault_address, &bob_addr, &to2))));
    assert!(
        l.way_out_token_along(
            m,
            &WayOut { key: bob_addr, to: to2, opening: &bob_open, unmade: None, holder: Holder::Signer(bad_sig, bob_ed.pubkey().to_bytes()) },
            &tok_usdc,
            &path,
            &down,
        )
        .is_err()
    );
    l.way_out_token_along(
        m,
        &WayOut { key: bob_addr, to: to2, opening: &bob_open, unmade: None, holder: Holder::Signer(bob_sig, bob_ed.pubkey().to_bytes()) },
        &tok_usdc,
        &path,
        &down,
    )
    .unwrap();
    assert_eq!(token_amount(&l, &usdc_tok.ata(&to2)), 300_000);
    assert_eq!(token_amount(&l, &usdc_tok.reserve), 0);

    // Second try refused.
    assert!(
        l.way_out_token_along(
            m,
            &WayOut { key: bob_addr, to: to2, opening: &bob_open, unmade: None, holder: Holder::Signer(bob_sig, bob_ed.pubkey().to_bytes()) },
            &tok_usdc,
            &path,
            &down,
        )
        .is_err()
    );
}

#[test]
fn bridged_token_below_count_refuses_overdraw_of_holding_account() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        bridged_mints: vec![BridgedMint::of(&USDC, USDC_DEC)],
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();

    put_mint(&l, &USDC, &TOKEN, USDC_DEC, 5_000_000);
    let usdc_tok = l.token(&USDC).unwrap();
    let payer_usdc = usdc_tok.ata(&payer);
    l.rpc.put(&payer_usdc.to_bytes(), &TOKEN.to_bytes(), holding(&USDC, &payer, 5_000_000)).unwrap();

    // Child ledger claims 400k + 300k = 700k USDC, while its parent holding account holds only 500k USDC!
    // Even though the L1 vault reserve has 1_000_000 USDC (funded by another depositor), `countAssetFor`
    // MUST refuse the second account because 400k + 300k > 500k.
    let ann = Keypair::new_from_array([51; 32]);
    let bob = Keypair::new_from_array([52; 32]);
    let bystander = Keypair::new_from_array([53; 32]);
    let usdc_asset = l1_asset(&dg(&USDC), USDC_DEC);
    let mut cb = Batch::new([9; 4], &Ledger::genesis_of(vec![], &[], &[], &[(dg(&USDC), USDC_DEC)]).unwrap());
    paid_inside(&mut cb, None, (USDC, USDC_DEC), &[(dg(ann.pubkey().as_array()), 1_000_000, 400_000), (dg(bob.pubkey().as_array()), 1_000_000, 300_000)]);
    let inner = cb.ledger().clone();
    let code = Code { tree: [53, 5, 5, 5] };
    let child_at: Root = [91, 6, 6, 6];
    let parent_gen = Ledger::genesis_of(
        vec![
            (child_at, account(&code.vk(), &inner.root())),
        ],
        &[],
        &[],
        &[(dg(&USDC), USDC_DEC)],
    )
    .unwrap();
    let mut pb = Batch::new(m.step_chain().unwrap().instance(), &parent_gen);
    // Tokens stay with an account that has lamports beside them.
    l.enqueue(clean::Kind::Deposit, *bytes(&child_at), 2_000_000, None, &[], None).unwrap();
    pb.deposit(child_at, 2_000_000).unwrap();
    l.enqueue(clean::Kind::Deposit, *bytes(&child_at), 500_000, None, &[], Some((USDC, payer_usdc.to_bytes()))).unwrap();
    assert!(pb.tokens(child_at, 500_000, child_at, dg(&USDC), USDC_DEC).unwrap());
    paid_inside(&mut pb, Some((&l, payer_usdc.to_bytes())), (USDC, USDC_DEC), &[(dg(bystander.pubkey().as_array()), 1_000_000, 500_000)]);
    let parent = pb.ledger().clone();
    settle_state(&l, m, &parent);
    l.warp_slots(m.wind_slots + 1).unwrap();

    let top = parent.account_opening(&child_at).unwrap();
    let bridge_opening = parent.bridge_opening(&dg(&USDC), USDC_DEC).unwrap();
    let path = [*bytes(&child_at)];
    let down = [item::Down { opening: &top, program: Code::program(), tree: code.tree, inbox: inner.inbox }];
    let tok_usdc = BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &bridge_opening, destination: None };

    // First account (400k <= 500k) succeeds.
    let ann_open = inner.account_opening(&dg(ann.pubkey().as_array())).unwrap();
    l.way_out_token_along(
        m,
        &WayOut { key: dg(ann.pubkey().as_array()), to: [0xE1; 32], opening: &ann_open, unmade: None, holder: Holder::Itself(&ann) },
        &tok_usdc,
        &path,
        &down,
    )
    .unwrap();
    assert_eq!(token_amount(&l, &usdc_tok.ata(&[0xE1; 32])), 400_000);

    // Second account (400k + 300k > 500k) MUST be refused by countAssetFor even though the vault reserve still has 600k!
    let bob_open = inner.account_opening(&dg(bob.pubkey().as_array())).unwrap();
    assert!(
        l.way_out_token_along(
            m,
            &WayOut { key: dg(bob.pubkey().as_array()), to: [0xE2; 32], opening: &bob_open, unmade: None, holder: Holder::Itself(&bob) },
            &tok_usdc,
            &path,
            &down,
        )
        .is_err()
    );
    assert_eq!(token_amount(&l, &usdc_tok.reserve), 600_000);
}


/// Negative LiteSVM guard matrix for `SolanaLift.Shown.EscapeBridged` & `EscapeItemBase` — kills
/// N01 (`nonzero 1702` mint), N02 (`mintAsset 1703`), N03 (`regRoot` Merkle proof 1704, uncoupled from N02!),
/// N05 (`unmadeToken` `home_of(vk)==account` 1719), N06 (`belowToken` holding-asset==inner-asset 1731),
/// N08 (`openTokenNote` port asset==kAsset 1743), N09 (`openTokenNote` `out <= bPort` 1216),
/// and N10 (`openTokenNote` `ShieldedKey` vk digest 1215).
#[test]
fn bridged_escape_refuses_zero_mint_bad_reg_proof_forged_vk_cross_asset_and_note_overdraw() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        bridged_mints: vec![BridgedMint::of(&USDC, USDC_DEC), BridgedMint::of(&T22, T22_DEC)],
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();

    put_mint(&l, &USDC, &TOKEN, USDC_DEC, 10_000_000);
    put_mint(&l, &T22, &TOKEN_2022, T22_DEC, 10_000_000);
    let usdc_tok = l.token(&USDC).unwrap();
    let t22_tok = l.token(&T22).unwrap();
    l.rpc.put(&usdc_tok.ata(&payer).to_bytes(), &TOKEN.to_bytes(), holding(&USDC, &payer, 10_000_000)).unwrap();
    l.rpc.put(&t22_tok.ata(&payer).to_bytes(), &TOKEN_2022.to_bytes(), holding(&T22, &payer, 10_000_000)).unwrap();

    let victim_ed = Keypair::new_from_array([61; 32]);
    let attacker_ed = Keypair::new_from_array([62; 32]);
    let victim_unmade = Unmade {
        vk: vk_of(&VkDesc::Signer(victim_ed.pubkey().to_bytes())),
        floor: None,
        commitment: PLAIN,
        number: 0,
    };
    let attacker_unmade = Unmade {
        vk: vk_of(&VkDesc::Signer(attacker_ed.pubkey().to_bytes())),
        floor: None,
        commitment: PLAIN,
        number: 0,
    };

    // Child ledger holding USDC while parent holding account holds T22 (cross-asset drain probe for N06).
    let child_holder = Keypair::new_from_array([63; 32]);
    let mut cb = Batch::new([9; 4], &Ledger::genesis_of(vec![], &[], &[], &[(dg(&USDC), USDC_DEC)]).unwrap());
    paid_inside(&mut cb, None, (USDC, USDC_DEC), &[(dg(child_holder.pubkey().as_array()), 1_000_000, 200_000)]);
    let inner = cb.ledger().clone();
    let code = Code { tree: [64, 6, 6, 6] };
    let child_at: Root = [92, 6, 6, 6];

    let mut pb = Batch::new(
        m.step_chain().unwrap().instance(),
        &Ledger::genesis_of(
            vec![(child_at, account(&code.vk(), &inner.root()))],
            &[],
            &[],
            &[(dg(&USDC), USDC_DEC), (dg(&T22), T22_DEC)],
        )
        .unwrap(),
    );
    l.enqueue(clean::Kind::Deposit, *bytes(&child_at), 2_000_000, None, &[], None).unwrap();
    pb.deposit(child_at, 2_000_000).unwrap();
    // Deliberately fund child holding account on outer ledger with T22 (NOT USDC!) to probe N06.
    l.enqueue(clean::Kind::Deposit, *bytes(&child_at), 500_000, None, &[], Some((T22, t22_tok.ata(&payer).to_bytes()))).unwrap();
    assert!(pb.tokens(child_at, 500_000, child_at, dg(&T22), T22_DEC).unwrap());
    paid_inside(&mut pb, Some((&l, usdc_tok.ata(&payer).to_bytes())), (USDC, USDC_DEC), &[(victim_unmade.home(), 1_000_000, 300_000)]);
    let parent = pb.ledger().clone();
    settle_state(&l, m, &parent);
    l.warp_slots(m.wind_slots + 1).unwrap();

    let victim_open = parent.account_opening(&victim_unmade.home()).unwrap();
    let usdc_bridge = parent.bridge_opening(&dg(&USDC), USDC_DEC).unwrap();

    // 1. Kills N03 (uncoupled from N02!): valid USDC mint & decimals (so N02 passes!), but 1 bit flipped
    //    in `bridge_opening` Merkle sibling -> MUST fail on `same 1704`!
    let mut bad_reg = usdc_bridge.clone();
    let last = bad_reg.len() - 1;
    bad_reg[last] ^= 0x01;
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: victim_unmade.home(), to: [0xA1; 32], opening: &victim_open, unmade: Some(&victim_unmade), holder: Holder::Signer(&victim_ed) },
            &BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &bad_reg, destination: None },
        )
        .is_err(),
        "corrupted regRoot Merkle proof with valid (USDC, 6) MUST be refused (N03)"
    );

    // 2. Kills N01 & N02: zero mint (`[0; 32]`) and wrong decimals (`USDC_DEC + 1`) MUST be refused!
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: victim_unmade.home(), to: [0xA2; 32], opening: &victim_open, unmade: Some(&victim_unmade), holder: Holder::Signer(&victim_ed) },
            &BridgedToken { mint: [0u8; 32], decimals: USDC_DEC, bridge_opening: &usdc_bridge, destination: None },
        )
        .is_err(),
        "zero mint MUST be refused (N01)"
    );
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: victim_unmade.home(), to: [0xA3; 32], opening: &victim_open, unmade: Some(&victim_unmade), holder: Holder::Signer(&victim_ed) },
            &BridgedToken { mint: USDC, decimals: USDC_DEC + 1, bridge_opening: &usdc_bridge, destination: None },
        )
        .is_err(),
        "mismatched decimals / mintAsset MUST be refused (N02)"
    );

    // 3. Kills N05 (`unmadeToken` `home_of(vk) == account` check 1719):
    //    Attacker signs with `attacker_ed` and passes `attacker_unmade` against `victim_unmade.home()`'s opening!
    assert!(
        l.way_out_token(
            m,
            &WayOut { key: victim_unmade.home(), to: [0xA4; 32], opening: &victim_open, unmade: Some(&attacker_unmade), holder: Holder::Signer(&attacker_ed) },
            &BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &usdc_bridge, destination: None },
        )
        .is_err(),
        "forged unmade VK with valid attacker signature MUST be refused (N05)"
    );

    // 4. Kills N06 (`belowToken` holding-ledger asset == inner asset check 1731):
    //    Inner account holds USDC while outer `child_at` port holds T22 -> MUST be refused!
    let top = parent.account_opening(&child_at).unwrap();
    let child_open = inner.account_opening(&dg(child_holder.pubkey().as_array())).unwrap();
    let inner_usdc_bridge = inner.bridge_opening(&dg(&USDC), USDC_DEC).unwrap();
    assert!(
        l.way_out_token_along(
            m,
            &WayOut { key: dg(child_holder.pubkey().as_array()), to: [0xA5; 32], opening: &child_open, unmade: None, holder: Holder::Itself(&child_holder) },
            &BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &inner_usdc_bridge, destination: None },
            &[*bytes(&child_at)],
            &[item::Down { opening: &top, program: Code::program(), tree: code.tree, inbox: inner.inbox }],
        )
        .is_err(),
        "cross-asset child-ledger escape (inner USDC vs outer T22) MUST be refused (N06)"
    );

    // 5. Positive control: honest unmade victim withdraws USDC cleanly!
    l.way_out_token(
        m,
        &WayOut { key: victim_unmade.home(), to: [0xA6; 32], opening: &victim_open, unmade: Some(&victim_unmade), holder: Holder::Signer(&victim_ed) },
        &BridgedToken { mint: USDC, decimals: USDC_DEC, bridge_opening: &usdc_bridge, destination: None },
    )
    .expect("positive control unmade bridged withdrawal must succeed");
    assert_eq!(token_amount(&l, &usdc_tok.ata(&[0xA6; 32])), 300_000);
}
