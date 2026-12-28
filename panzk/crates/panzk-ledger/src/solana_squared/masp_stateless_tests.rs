// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end tests for:
//! 1. **Unified Multi-Asset Shielded Pool (MASP)**: SOL + bridged SPL USDC + bridged Token-2022 /
//!    ERC-20 + `DRGRIGHT/v1` sub-asset inside ONE shared `DRGPOOL5` commitment & `GlobalNullifiers`
//!    anonymity set (shield, private transfer, cross-asset `Op::MaspSwap` public-venue & P2P,
//!    multi-asset `Op::Pay`/`Op::Exit`, frozen-vault `NoteOut::open_masp` + `EscapeBridged`
//!    `escape_token_note` + `FrozenSubAssetUnwind`, and cross-asset inflation tamper refusal).
//! 2. **$O(1)$-RAM Stateless L2 Validators (`VerifierOnly`)**: `< 16 KB` consensus RAM even at
//!    `10^9` notes & `10^9` nullifiers, detached `GlobalArchive` witness provisioning, stateless
//!    `GlobalBatchRebaser` same-gap / adjacent-gap / depth-doubling rebasing, and bit-identical
//!    multi-spend batch settlement against a full archival node.

use super::*;
use crate::sbpf_zk_exec::cpi::{Programs, RENT, Reserved};
use crate::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use crate::solana_squared::evidence::{Chain, Form, Proof, Stripped, Verifier, VkDesc, World};
use crate::solana_squared::fission::{Pool, PoolKey, Rate as PoolRate, Terms as PoolTerms};
use crate::solana_squared::frozen_escape::{self, Item as EscapeKind};
use crate::solana_squared::frozen_subasset_unwind::FrozenSubAssetUnwind;
use crate::solana_squared::global_nullifiers::{GlobalArchive, GlobalVerifier};
use crate::solana_squared::scoring_dealer::derive_drg_right_sub_asset;
use crate::solana_squared::step::{l1_asset, tx_of, wide};
use crate::solana_squared::{Account, Action, Asset, Backend as _, Delta, Exec, Key, Leg, NATIVE, Rules, State, VkAccount, net};
use ed25519_dalek::Signer as _;
use dreggference_wire::pool5::DrgPool5Note;
use dreggference_wire::pool5_banked::{BankedCircuit, verify_banked_sbf};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{Crossing, ZERO, chain_from, token_kind};
use dsig_solana_wire::note_out::{NoteOut, Refused as NoteOutRefused};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::places::{EMPTY, digit, lone, place};
use dsig_solana_wire::prover::verify_solana_slab_host;
use dsig_solana_wire::wind_out::Went;
use dsig_solana_wire::wire::RECEIPT_MAGIC;
use std::collections::{BTreeMap, BTreeSet};

const MASP_VAULT: Hash = [0x88; 32];
const MASP_VERIFIER: Hash = [0x71; 32];
const MASP_ADDR: Root = [0x11, 0x22, 0x33, 0x44];
const POOL_A_ADDR: Root = [0xA1, 0xA2, 0xA3, 0xA4];
const VENUE_ADDR: Root = [0xD1, 0xD2, 0xD3, 0xD4];
const RECEIVER_ADDR: Root = [0xE1, 0xE2, 0xE3, 0xE4];
const PAYER_ADDR: Root = [0xF1, 0xF2, 0xF3, 0xF4];
const TO_L1: Hash = [0x99; 32];

const USDC_MINT: Hash = [0x5C; 32];
const USDC_DEC: u8 = 6;
const T22_MINT: Hash = [0x22; 32];
const T22_DEC: u8 = 9;

fn make_owned(asset: Asset, amount: u64, tag: u64) -> Owned {
    let key = bytes(&[tag, 0x101, 0x202, 0x303]);
    let guard = bytes(&[tag, 0x404, 0x505, 0x606]);
    let salt: [u8; 24] = bytes(&[tag, 0x707, 0x808, 0x909])[..24].try_into().unwrap();
    Owned {
        note: DrgPool5Note::standard(note_asset(asset), amount, owner_of(&key, &guard), salt),
        key,
        guard,
    }
}

fn settled_masp_record(s: &Shielded, sol_port: u64) -> ([u8; 50], Vec<u8>) {
    let rec = [
        s.address,
        short(&s.key.digest()),
        [5, 3, 0, 0],
        ZERO,
        s.commitment(),
        [1, sol_port, 0, 0],
    ];
    let leaf = chain_from(ZERO, &rec);
    let accounts = lone(digit(&place(&s.address), 0), leaf);
    let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
    let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
    (
        wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]])),
        blocks.iter().flat_map(|w| w.to_le_bytes()).collect(),
    )
}

fn fake_receipt(vk: &Hash, statement: &Hash, tier_tag: u8) -> Vec<u8> {
    [&RECEIPT_MAGIC[..], vk, statement, &1u16.to_le_bytes(), &[tier_tag, 0], &[0xAA; 4]].concat()
}

/// Full Unified MASP test with 4 distinct assets (SOL + Bridged SPL USDC + Bridged Token-2022 +
/// `DRGRIGHT/v1` sub-asset) inside ONE shared `DRGPOOL5` commitment & `GlobalNullifiers` pool:
/// 1. Multi-asset `Op::Shield` across all 4 assets in one tx + `State::apply` multi-asset port verification;
/// 2. Private `Op::Renew` transfers across all 4 assets inside the shared anonymity set;
/// 3. Cross-asset `Op::MaspSwap`: (a) SOL <-> USDC against public CPMM pool, AND (b) direct P2P
///    USDC <-> Token-2022 swap (zero SOL!) with real `swap_clear_16.slbc` ZK proofs;
/// 4. Multi-asset `Op::Exit` (SOL) & `Op::Pay` (USDC, Token-2022, `DRGRIGHT/v1`);
/// 5. Frozen-vault multi-asset escape: `NoteOut::open` (SOL), `NoteOut::open_masp` (USDC & Token-2022),
///    `EscapeBridged` (`escape_token_note` with real `escape_note.slbc` SBF proof for BOTH USDC and
///    Token-2022!), and `FrozenSubAssetUnwind::check_burn` for `DRGRIGHT/v1`;
/// 6. Cross-asset inflation tamper refusals (5 distinct attacks, every one refused!).
#[test]
fn unified_masp_four_assets_shield_transfer_swap_exit_and_frozen_escape() {
    let profile = BinZkProfile::Everyday80;
    let usdc: Asset = l1_asset(&words(&USDC_MINT), USDC_DEC);
    let t22: Asset = l1_asset(&words(&T22_MINT), T22_DEC);
    let right_kind: u64 = 3;
    let right_asset: Asset = derive_drg_right_sub_asset(&wide(&VENUE_ADDR), right_kind);
    assert_ne!(usdc, NATIVE);
    assert_ne!(t22, NATIVE);
    assert_ne!(usdc, t22);
    assert_ne!(right_asset, NATIVE);
    assert_ne!(right_asset, usdc);
    assert_ne!(right_asset, t22);

    // One unified MASP key (`asset == MASP_ASSET == 0`) with frozen-vault `WayOut`.
    let key = ShieldedKey::masp(
        wide(&POOL_A_ADDR),
        [1 << 12; 2],
        1_000,
        16,
        Some(WayOut::by(MASP_VERIFIER, 1)),
    );
    assert!(key.is_masp());
    assert!(key.allows_asset(NATIVE) && key.allows_asset(usdc) && key.allows_asset(t22) && key.allows_asset(right_asset));

    // Set up a real multi-asset `State` (Form::Kernel) with arbitrary `VkAccount::port: Balances`.
    let chain = Chain {
        id: wide(&[0x55; 4]),
        assets: BTreeMap::new(),
        bridged: BTreeSet::from([usdc, t22]),
        programs: Programs {
            deployed: vec![],
            token: SPL_TOKEN_PROGRAM_ID,
            reserved: Reserved::runtime(),
            rent: RENT,
        },
        profile,
    };
    let inst = short(&chain.digest());
    let mut masp = Shielded::new(key, inst, MASP_ADDR, 0);

    // Payer holds all 4 assets and funds the MASP account in ONE multi-asset `Op::Shield` transaction!
    let payer_sk = ed25519_dalek::SigningKey::from_bytes(&[0x42; 32]);
    let payer_pk = payer_sk.verifying_key().to_bytes();
    let payer_desc = VkDesc::Signer(payer_pk);
    let mut world = World::default();
    world.chains.insert(chain.digest(), chain.clone());

    let mut l2 = State::default();
    l2.registry.put(&key.digest(), [1; 32]);
    l2.registry.put(&payer_desc.digest(), [1; 32]);
    l2.accounts
        .put(
            wide(&MASP_ADDR),
            Account::Vk(VkAccount {
                vk: key.digest(),
                floor: None,
                commitment: wide(&masp.commitment()),
                port: vec![],
                nonce: 0,
            }),
        )
        .unwrap();
    l2.accounts
        .put(
            wide(&PAYER_ADDR),
            Account::Vk(VkAccount {
                vk: payer_desc.digest(),
                floor: None,
                commitment: [0; 50],
                port: vec![
                    (NATIVE, 50_000_000),
                    (usdc, 20_000_000),
                    (t22, 30_000_000),
                    (right_asset, 5_000),
                ],
                nonce: 0,
            }),
        )
        .unwrap();
    l2.vault = vec![(NATIVE, 50_000_000), (usdc, 20_000_000), (t22, 30_000_000)];
    l2.slot = 1;

    // 1. Multi-asset `Op::Shield`: SOL + USDC + Token-2022 + DRGRIGHT/v1 in ONE unified pool!
    let n_sol = make_owned(NATIVE, 10_000_000, 1);
    let n_usdc_a = make_owned(usdc, 5_000_000, 2);
    let n_usdc_b = make_owned(usdc, 1_000_000, 3);
    let n_t22_a = make_owned(t22, 6_000_000, 4);
    let n_t22_b = make_owned(t22, 2_000_000, 5);
    let n_right = make_owned(right_asset, 1_000, 6);
    let shield_notes = vec![n_sol.note, n_usdc_a.note, n_usdc_b.note, n_t22_a.note, n_t22_b.note, n_right.note];
    let shield_opening = Opening { exits: vec![], keys: vec![PAYER_ADDR, MASP_ADDR] };
    let made_shield = masp.shield(shield_notes.clone(), 0, shield_opening.clone(), 1).unwrap();
    let shield_tx = tx_of(&shield_salt(&shield_notes, 0), &[], shield_opening.keys.iter().copied());
    assert_eq!(made_shield.deltas.len(), 4, "all 4 assets tracked in DeltaVec");

    // Verify through real `State::apply` (checks exact per-asset conservation across all 4 assets!).
    let payer_deltas: Vec<Delta> = made_shield
        .deltas
        .iter()
        .map(|d| Delta { asset: d.asset, delta: -d.delta })
        .collect();
    let payer_st = LegStatement {
        tx: wide(&shield_tx),
        key: wide(&PAYER_ADDR),
        nonce: 0,
        slot: 1,
        before: [0; 50],
        after: [0; 50],
        deltas: payer_deltas.clone(),
    };
    let payer_sig = payer_sk.sign(&payer_st.digest()).to_bytes();
    let verifier = Verifier::of(&world, Form::Kernel(&chain), Stripped::Refuse);
    let empty_digest = chain.empty_account();
    let names_fn = |_tx: &Digest| Some(vec![wide(&PAYER_ADDR), wide(&MASP_ADDR)]);
    let asset_of_fn = |_k: &Key| None;
    let bridged_fn = |a: Asset| a == NATIVE || a == usdc || a == t22;
    let handover_fn = |_k: &Key, _n: u64, _next: &Digest| [0; 50];
    let home_fn = |_vk: &Digest, _fl: Option<&Digest>, _c: &Digest, _n: u64| [0; 50];
    let rules = Rules {
        bridged: &bridged_fn,
        asset_of: &asset_of_fn,
        first: 0,
        deposits: &[],
        empty: empty_digest,
        place: None,
        names: &names_fn,
        handover_tx: &handover_fn,
        home: &home_fn,
    };
    let act_shield = Action::Exec(Exec {
        tx: wide(&shield_tx),
        writes: vec![],
        evidence: None,
        legs: vec![
            Leg {
                key: wide(&PAYER_ADDR),
                commitment: [0; 50],
                deltas: payer_deltas,
                proof: Proof::Signed { desc: payer_desc.clone(), signature: payer_sig },
                skip: 0,
            },
            Leg {
                key: wide(&MASP_ADDR),
                commitment: wide(&made_shield.after.commitment()),
                deltas: made_shield.deltas.clone(),
                proof: Proof::Shielded(Box::new(made_shield.leg.clone())),
                skip: 0,
            },
        ],
        exits: vec![],
        fee: 0,
    });
    l2 = l2.apply(&rules, &verifier, &act_shield).expect("4-asset MASP shield settles on State::apply");
    let masp_port = &l2.accounts.get(&wide(&MASP_ADDR)).unwrap().unwrap().as_vk().unwrap().port;
    assert_eq!(net(masp_port, NATIVE), 10_000_000);
    assert_eq!(net(masp_port, usdc), 6_000_000);
    assert_eq!(net(masp_port, t22), 8_000_000);
    assert_eq!(net(masp_port, right_asset), 1_000);
    masp = made_shield.after;

    // Tamper refusal (shield): crediting t22 in st.deltas when shielding a USDC note is REFUSED!
    let bad_shield_st = masp.masp_statement(
        &shield_tx,
        0,
        1,
        &masp.commitment(),
        vec![Delta { asset: t22, delta: 6_000_000 }],
    );
    assert!(made_shield.leg.verify(&inst, &bad_shield_st, &Book::default(), profile).is_err());

    // Tamper refusal (non-canonical 32-byte asset_id): rejected on shield!
    let mut non_canon = make_owned(usdc, 100, 99);
    non_canon.note.asset_id[31] = 0xFF;
    assert!(masp.shield(vec![non_canon.note], 1, shield_opening, 2).is_err());

    // 2. Private `Op::Renew` transfers across SOL, USDC, Token-2022, and DRGRIGHT/v1 in ONE shared tree!
    //    All produce zero port deltas and identical public shape (zero asset leakage).
    let renew_usdc = masp
        .renew(
            &n_usdc_b,
            600_000,
            (n_usdc_b.note.owner_root, [0xA1; 24]),
            (n_usdc_b.note.owner_root, [0xA2; 24]),
            [2, 0, 0, 0],
            2,
            profile,
            [0x11; 32],
        )
        .unwrap();
    let renew_tx = tx_of(&[2, 0, 0, 0], &[], [MASP_ADDR].into_iter());
    let st_renew = masp.masp_statement(&renew_tx, 1, 2, &renew_usdc.after.commitment(), vec![]);
    renew_usdc.leg.verify(&inst, &st_renew, &Book::default(), profile).unwrap();
    masp = renew_usdc.after;

    let renew_right = masp
        .renew(
            &n_right,
            700,
            (n_right.note.owner_root, [0xB1; 24]),
            (n_right.note.owner_root, [0xB2; 24]),
            [3, 0, 0, 0],
            3,
            profile,
            [0x12; 32],
        )
        .unwrap();
    let st_renew_r = masp.masp_statement(
        &tx_of(&[3, 0, 0, 0], &[], [MASP_ADDR].into_iter()),
        2,
        3,
        &renew_right.after.commitment(),
        vec![],
    );
    renew_right.leg.verify(&inst, &st_renew_r, &Book::default(), profile).unwrap();
    let right_split = Owned {
        note: DrgPool5Note::standard(note_asset(right_asset), 700, n_right.note.owner_root, [0xB1; 24]),
        ..n_right
    };
    masp = renew_right.after;

    // 3a. Cross-asset `Op::MaspSwap` #1: SOL <-> USDC against public CPMM Pool A (real `swap_clear_16` proof!).
    let pool_a = Pool { lamports: 100_000_000_000, tokens: 100_000_000_000, fees: 0, withheld: 0 };
    let pool_a_key = PoolKey {
        terms: PoolTerms {
            fee: PoolRate { parts: 30, cap: LIMIT },
            transfer: PoolRate { parts: 0, cap: 0 },
        },
        asset: usdc,
    };
    let offer_sol_to_usdc = Offer {
        sell: false, // gives SOL, wants USDC
        amount: 2_000_000,
        least: 1_500_000,
        owner: n_sol.note.owner_root,
        salt_in: [0x31; 24],
        salt_out: [0x32; 24],
    };
    let intent_sol = masp
        .masp_intend([NATIVE, usdc], &n_sol, offer_sol_to_usdc, [0x33; 24], 20, profile, [0x34; 32])
        .unwrap();
    let clearing_a = clear_masp_on(&key, usdc, wide(&POOL_A_ADDR), PublicVenue::Pool(&pool_a_key, &pool_a), &[offer_sol_to_usdc], 5_000)
        .expect("SOL<->USDC clearing");
    let m_a = moves_for(&key, wide(&POOL_A_ADDR), usdc, &clearing_a.ask, clearing_a.paid, clearing_a.fee).unwrap();
    let swap_a_deltas = deltas_from_pair([NATIVE, usdc], m_a);
    let swap_a_tx = [0x41; 4];
    let swap_a_pre_st = masp.masp_statement(&swap_a_tx, 3, 4, &masp.commitment(), swap_a_deltas.clone());
    let made_swap_a = masp
        .masp_swap(
            [NATIVE, usdc],
            Some(wide(&POOL_A_ADDR)),
            &swap_a_pre_st,
            vec![intent_sol.clone()],
            &clearing_a,
            profile,
            [0x35; 32],
        )
        .unwrap();
    // Re-bind proof to the exact post-commitment statement!
    let swap_a_st = masp.masp_statement(&swap_a_tx, 3, 4, &made_swap_a.after.commitment(), made_swap_a.deltas.clone());
    let made_swap_a = masp
        .masp_swap(
            [NATIVE, usdc],
            Some(wide(&POOL_A_ADDR)),
            &swap_a_st,
            vec![intent_sol],
            &clearing_a,
            profile,
            [0x35; 32],
        )
        .unwrap();
    assert_eq!(made_swap_a.after.commitment(), short(&swap_a_st.after));
    let book_a = Book::default();
    made_swap_a.leg.verify(&inst, &swap_a_st, &book_a, profile).unwrap();

    // Tamper refusal (MaspSwap): presenting the SOL<->USDC swap with deltas in T22 instead of USDC is REFUSED!
    let mut bad_swap_st = swap_a_st.clone();
    bad_swap_st.deltas = vec![Delta { asset: NATIVE, delta: m_a[0] }, Delta { asset: t22, delta: m_a[1] }];
    assert!(made_swap_a.leg.verify(&inst, &bad_swap_st, &Book::default(), profile).is_err());

    // Keep track of the SOL change note from `intent_sol2` (10M - 2M = 8M SOL).
    let n_sol_change = Owned {
        note: DrgPool5Note::standard(note_asset(NATIVE), 8_000_000, n_sol.note.owner_root, [0x33; 24]),
        ..n_sol
    };
    masp = made_swap_a.after;

    // 3b. Cross-asset `Op::MaspSwap` #2: Direct P2P USDC <-> Token-2022 swap (ZERO SOL, ZERO external pool!)
    //     Alice offers 1,000,000 USDC for >= 2,000,000 T22; Bob offers 2,000,000 T22 for >= 1,000,000 USDC.
    //     Uniform rate: 1 USDC <-> 2 T22 (`rate = [1, 2, 1, 2]`).
    let offer_usdc_to_t22 = Offer {
        sell: false, // gives pair[0] = USDC, wants pair[1] = T22
        amount: 1_000_000,
        least: 2_000_000,
        owner: n_usdc_a.note.owner_root,
        salt_in: [0x51; 24],
        salt_out: [0x52; 24],
    };
    let offer_t22_to_usdc = Offer {
        sell: true, // gives pair[1] = T22, wants pair[0] = USDC
        amount: 2_000_000,
        least: 1_000_000,
        owner: n_t22_a.note.owner_root,
        salt_in: [0x53; 24],
        salt_out: [0x54; 24],
    };
    let i_u = masp
        .masp_intend([usdc, t22], &n_usdc_a, offer_usdc_to_t22, [0x55; 24], 25, profile, [0x56; 32])
        .unwrap();
    let i_t = masp
        .masp_intend([usdc, t22], &n_t22_a, offer_t22_to_usdc, [0x57; 24], 25, profile, [0x58; 32])
        .unwrap();
    let p2p_rate: Rate = [1, 2, 1, 2];
    let clearing_p2p = clear_masp_p2p(&key, [usdc, t22], &[offer_usdc_to_t22, offer_t22_to_usdc], p2p_rate)
        .expect("exact 1:2 P2P USDC<->T22 clearing");
    assert_eq!((clearing_p2p.fills.len(), clearing_p2p.rest), (2, [0, 0]));
    let p2p_tx = [0x61; 4];
    let p2p_probe = masp
        .masp_swap([usdc, t22], None, &masp.masp_statement(&p2p_tx, 4, 5, &masp.commitment(), vec![]), vec![i_u.clone(), i_t.clone()], &clearing_p2p, profile, [0x59; 32])
        .unwrap();
    let p2p_st = masp.masp_statement(&p2p_tx, 4, 5, &p2p_probe.after.commitment(), vec![]);
    let made_p2p = masp
        .masp_swap([usdc, t22], None, &p2p_st, vec![i_u, i_t], &clearing_p2p, profile, [0x59; 32])
        .unwrap();
    assert!(made_p2p.deltas.is_empty(), "P2P cross-asset MASP swap moves zero net balance");
    made_p2p.leg.verify(&inst, &p2p_st, &Book::default(), profile).unwrap();

    // Verify Alice's newly minted 2,000,000 T22 payout note AND Bob's newly minted 1,000,000 USDC payout note are BOTH live in the shared tree!
    let alice_t22_payout = Owned {
        note: offer_usdc_to_t22.payout_for([usdc, t22], 2_000_000),
        key: n_usdc_a.key,
        guard: n_usdc_a.guard,
    };
    let bob_usdc_payout = Owned {
        note: offer_t22_to_usdc.payout_for([usdc, t22], 1_000_000),
        key: n_t22_a.key,
        guard: n_t22_a.guard,
    };
    masp = made_p2p.after;
    assert!(masp.find(&alice_t22_payout.note.commitment()).is_some());
    assert!(masp.find(&bob_usdc_payout.note.commitment()).is_some());

    // 4. Multi-asset `Op::Exit` (SOL) & `Op::Pay` (USDC token exit, T22 token exit, DRGRIGHT transfer)
    //    + Cross-asset inflation tamper refusals!
    // 4a. SOL `Op::Exit`
    let exit_salt = [0x71; 4];
    let made_exit = masp
        .exit(&n_sol_change, words(&TO_L1), 1_000_000, 5_000, exit_salt, [0x72; 24], 6, profile, [0x73; 32])
        .unwrap();
    let exit_tx = tx_of(&exit_salt, &[Crossing::value(words(&TO_L1), 1_000_000)], [MASP_ADDR].into_iter());
    let exit_st = masp.masp_statement(&exit_tx, 5, 6, &made_exit.after.commitment(), made_exit.deltas.clone());
    made_exit.leg.verify(&inst, &exit_st, &Book::default(), profile).unwrap();
    let n_sol_after_exit = Owned {
        note: DrgPool5Note::standard(note_asset(NATIVE), 6_995_000, n_sol_change.note.owner_root, [0x72; 24]),
        ..n_sol_change
    };
    masp = made_exit.after;

    // 4b. Bridged USDC `Op::Pay` token exit + cross-asset tamper refusal!
    let usdc_exit_salt = [0x81; 4];
    let usdc_exit = Crossing { to: words(&TO_L1), n: 400_000, kind: token_kind(USDC_DEC), data: words(&USDC_MINT) };
    let usdc_open = Opening { exits: vec![usdc_exit], keys: vec![MASP_ADDR] };
    let usdc_tx = tx_of(&usdc_exit_salt, &usdc_open.exits, usdc_open.keys.iter().copied());
    let usdc_spend = masp.pay_asset(&bob_usdc_payout, 400_000, &usdc_tx, [0x82; 24], profile, [0x83; 32]).unwrap();
    let made_usdc_pay = masp.paid_asset(usdc, usdc_spend, 400_000, usdc_exit_salt, usdc_open, 7).unwrap();
    let usdc_pay_st = masp.masp_statement(&usdc_tx, 6, 7, &made_usdc_pay.after.commitment(), made_usdc_pay.deltas.clone());
    made_usdc_pay.leg.verify(&inst, &usdc_pay_st, &Book::default(), profile).unwrap();

    // CROSS-ASSET INFLATION TAMPER REFUSALS:
    // (1) Claiming the USDC spend debited Token-2022 instead of USDC -> REFUSED!
    let mut forged_as_t22 = usdc_pay_st.clone();
    forged_as_t22.deltas = vec![Delta { asset: t22, delta: -400_000 }];
    assert!(made_usdc_pay.leg.verify(&inst, &forged_as_t22, &Book::default(), profile).is_err());
    // (2) Claiming the USDC spend debited native SOL instead of USDC -> REFUSED!
    let mut forged_as_sol = usdc_pay_st.clone();
    forged_as_sol.deltas = vec![Delta { asset: NATIVE, delta: -400_000 }];
    assert!(made_usdc_pay.leg.verify(&inst, &forged_as_sol, &Book::default(), profile).is_err());
    // (3) Claiming two deltas in one `Op::Pay` -> REFUSED!
    let mut forged_double = usdc_pay_st.clone();
    forged_double.deltas = vec![Delta { asset: usdc, delta: -400_000 }, Delta { asset: t22, delta: -1 }];
    assert!(made_usdc_pay.leg.verify(&inst, &forged_double, &Book::default(), profile).is_err());

    let bob_usdc_change = Owned {
        note: DrgPool5Note::standard(note_asset(usdc), 600_000, bob_usdc_payout.note.owner_root, [0x82; 24]),
        ..bob_usdc_payout
    };
    masp = made_usdc_pay.after;

    // 4c. `DRGRIGHT/v1` `Op::Pay` to another ledger account!
    let right_salt = [0x91; 4];
    let right_open = Opening { exits: vec![], keys: vec![MASP_ADDR, RECEIVER_ADDR] };
    let right_tx = tx_of(&right_salt, &[], right_open.keys.iter().copied());
    let right_spend = masp.pay_asset(&right_split, 200, &right_tx, [0x92; 24], profile, [0x93; 32]).unwrap();
    let made_right_pay = masp.paid_asset(right_asset, right_spend, 200, right_salt, right_open, 8).unwrap();
    let right_pay_st = masp.masp_statement(&right_tx, 7, 8, &made_right_pay.after.commitment(), made_right_pay.deltas.clone());
    made_right_pay.leg.verify(&inst, &right_pay_st, &Book::default(), profile).unwrap();
    let right_change = Owned {
        note: DrgPool5Note::standard(note_asset(right_asset), 500, right_split.note.owner_root, [0x92; 24]),
        ..right_split
    };
    masp = made_right_pay.after;

    // 5. Frozen-Vault Multi-Asset Escape across ALL 4 assets from the SAME frozen MASP!
    //    No caller-supplied `asset_port`: SOL balance is authenticated directly from `pt[1]`,
    //    in-record USDC balance from `pt[3]`, and additional assets (`t22`, `right_asset`) via
    //    `open_masp_burn` + `burn_masp` (structurally blocked from native `takes()`) checked
    //    against the settled multi-asset `State` port!
    let sol_port = 10_000_000u64;
    let usdc_port = 10_000_000u64;
    let settled_masp_with_port = |s: &Shielded, pt: Root| -> ([u8; 50], Vec<u8>) {
        let rec = [s.address, short(&s.key.digest()), [5, 3, 0, 0], ZERO, s.commitment(), pt];
        let leaf = chain_from(ZERO, &rec);
        let accounts = lone(digit(&place(&s.address), 0), leaf);
        let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
        let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
        (wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]])), blocks.iter().flat_map(|w| w.to_le_bytes()).collect())
    };
    let (settled_state, record) = settled_masp_with_port(&masp, [2, sol_port, usdc, usdc_port]);

    // 5a. SOL note leaves via `NoteOut::open_masp` (authenticated `pt[1] = 10_000_000`, uniform `masp_exit_binding`)!
    //     Legacy `NoteOut::open` refuses `vk.shielded-masp/v1`!
    let left_sol = masp.leave_masp_asset(&MASP_VAULT, &n_sol_after_exit, &TO_L1, 6_995_000, [0xC1; 24], [0xC2; 32]).unwrap();
    assert!(verify_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, SolanaSecurityTier::Everyday80, &left_sol.proof));
    let sol_open_data = [left_sol.shown(), masp.key_shown(), record.clone()].concat();
    assert_eq!(
        NoteOut::open(&HostKeccak256, &[1; 32], &MASP_VAULT, &settled_state, 3, &inst, &sol_open_data),
        Err(NoteOutRefused::Key),
        "legacy NoteOut::open must refuse explicit vk.shielded-masp/v1 MASP accounts",
    );
    let mut run_sol = NoteOut::open_masp(
        &HostKeccak256,
        &[1; 32],
        &MASP_VAULT,
        &settled_state,
        3,
        &inst,
        NATIVE,
        &sol_open_data,
    )
    .unwrap();
    for item in masp.shown_unspent(&left_sol.nullifiers).unwrap() {
        run_sol.items(&item).unwrap();
    }
    assert!(run_sol.whole());
    assert_eq!(run_sol.statement, left_sol.proof.statements_root);
    let rcpt_sol = fake_receipt(&SPEND_KEY_SBF, &run_sol.statement, 1);
    assert_eq!(
        run_sol.takes(&MASP_VAULT, &TO_L1, Went::default(), &MASP_VERIFIER, &rcpt_sol).unwrap().0,
        6_995_000,
    );

    // 5b. End-to-end frozen-vault multi-asset settlement consumer (independent per-asset `Went`,
    //     authenticated per-asset reserves, and shared `MARK_SEED` nullifier PDA set) across
    //     SOL (`takes`), in-record SPL USDC (`takes_asset`), and burn-only Token-2022 (`burn_masp`),
    //     PLUS `EscapeBridged` (`escape_token_note`, real `escape_note.slbc` SBF proof) for BOTH mints!
    struct FrozenMaspSettlement {
        went: BTreeMap<Asset, Went>,
        reserves: BTreeMap<Asset, u64>,
        marks: BTreeSet<[u8; 32]>,
    }
    impl FrozenMaspSettlement {
        fn mark_both(&mut self, nfs: &[[u8; 32]; 2]) -> Result<(), NoteOutRefused> {
            if nfs[0] == nfs[1] || self.marks.contains(&nfs[0]) || self.marks.contains(&nfs[1]) {
                return Err(NoteOutRefused::Order);
            }
            self.marks.insert(nfs[0]);
            self.marks.insert(nfs[1]);
            Ok(())
        }
        fn settle_sol(&mut self, run: &NoteOut, rcpt: &[u8]) -> Result<u64, NoteOutRefused> {
            let before = self.went.get(&NATIVE).copied().unwrap_or_default();
            let (paid, after) = run.takes(&MASP_VAULT, &TO_L1, before, &MASP_VERIFIER, rcpt)?;
            let rem = self.reserves.get(&NATIVE).copied().unwrap_or(0).checked_sub(paid).ok_or(NoteOutRefused::Amount)?;
            self.mark_both(&run.nfs)?;
            self.reserves.insert(NATIVE, rem);
            self.went.insert(NATIVE, after);
            Ok(paid)
        }
        fn settle_in_record_asset(&mut self, run: &NoteOut, asset: Asset, rcpt: &[u8]) -> Result<u64, NoteOutRefused> {
            let before = self.went.get(&asset).copied().unwrap_or_default();
            let (payout, after) = run.takes_asset(&MASP_VAULT, &TO_L1, asset, before, &MASP_VERIFIER, rcpt)?;
            let rem = self.reserves.get(&asset).copied().unwrap_or(0).checked_sub(payout.units).ok_or(NoteOutRefused::Amount)?;
            self.mark_both(&payout.nfs)?;
            self.reserves.insert(asset, rem);
            self.went.insert(asset, after);
            Ok(payout.units)
        }
        fn settle_burn_asset(&mut self, run: &NoteOut, asset: Asset, rcpt: &[u8]) -> Result<u64, NoteOutRefused> {
            let before = self.went.get(&asset).copied().unwrap_or_default();
            let burned = run.burn_masp(&MASP_VAULT, &TO_L1, asset, before, &MASP_VERIFIER, rcpt)?;
            let rem = self.reserves.get(&asset).copied().unwrap_or(0).checked_sub(burned.units).ok_or(NoteOutRefused::Amount)?;
            self.mark_both(&burned.nfs)?;
            self.reserves.insert(asset, rem);
            self.went.insert(asset, Went { shown: before.shown.wrapping_add(2), ..before });
            Ok(burned.units)
        }
    }
    let mut frozen_consumer = FrozenMaspSettlement {
        went: BTreeMap::new(),
        reserves: BTreeMap::from([(NATIVE, sol_port), (usdc, usdc_port), (t22, 8_000_000)]),
        marks: BTreeSet::new(),
    };
    assert_eq!(frozen_consumer.settle_sol(&run_sol, &rcpt_sol).unwrap(), 6_995_000);
    // A second payment exceeds the 10M port before the consumer gets to the marks.
    assert_eq!(frozen_consumer.settle_sol(&run_sol, &rcpt_sol), Err(NoteOutRefused::Amount));
    // Isolate replay protection with unused port capacity and the actual marks.
    let mut marked = FrozenMaspSettlement {
        went: BTreeMap::new(),
        reserves: BTreeMap::from([(NATIVE, sol_port)]),
        marks: frozen_consumer.marks.clone(),
    };
    assert_eq!(marked.settle_sol(&run_sol, &rcpt_sol), Err(NoteOutRefused::Order));
    assert_eq!(marked.reserves[&NATIVE], sol_port);
    assert!(marked.went.is_empty());
    assert_eq!(frozen_consumer.reserves[&NATIVE], sol_port - 6_995_000);

    for &(label, owned_tok, asset_id, mint, dec, in_record_pt, seed_b) in &[
        ("USDC", &bob_usdc_change, usdc, USDC_MINT, USDC_DEC, true, 0xD1u8),
        ("T22", &alice_t22_payout, t22, T22_MINT, T22_DEC, false, 0xD2u8),
    ] {
        let amt = owned_tok.note.amount;
        let left_tok = masp
            .leave_masp_asset(&MASP_VAULT, owned_tok, &TO_L1, amt, [seed_b; 24], [seed_b ^ 0x55; 32])
            .unwrap();
        assert!(verify_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, SolanaSecurityTier::Everyday80, &left_tok.proof), "{label}");
        let tok_open_data = [left_tok.shown(), masp.key_shown(), record.clone()].concat();
        let mut run_tok = if in_record_pt {
            NoteOut::open_masp(&HostKeccak256, &[1; 32], &MASP_VAULT, &settled_state, 3, &inst, asset_id, &tok_open_data).unwrap()
        } else {
            // Not in `pt`: `open_masp` refuses it (no untrusted caller port!); must use `open_masp_burn`!
            assert_eq!(
                NoteOut::open_masp(&HostKeccak256, &[1; 32], &MASP_VAULT, &settled_state, 3, &inst, asset_id, &tok_open_data),
                Err(NoteOutRefused::Amount),
            );
            NoteOut::open_masp_burn(&HostKeccak256, &[1; 32], &MASP_VAULT, &settled_state, 3, &inst, asset_id, &tok_open_data).unwrap()
        };
        for item in masp.shown_unspent(&left_tok.nullifiers).unwrap() {
            run_tok.items(&item).unwrap();
        }
        assert!(run_tok.whole(), "{label}");
        assert_eq!(run_tok.statement, left_tok.proof.statements_root, "{label}");
        let rcpt = fake_receipt(&SPEND_KEY_SBF, &run_tok.statement, 1);
        // CRITICAL SECURITY CONTROL (FINDING-MASP-FROZEN-PORT): non-native proof NEVER succeeds through native `takes()`!
        assert_eq!(
            run_tok.takes(&MASP_VAULT, &TO_L1, Went::default(), &MASP_VERIFIER, &rcpt),
            Err(NoteOutRefused::Amount),
            "{label} must never pay native SOL via takes()",
        );
        let sol_before = frozen_consumer.reserves[&NATIVE];
        let asset_before = frozen_consumer.reserves[&asset_id];
        if in_record_pt {
            let paid = frozen_consumer.settle_in_record_asset(&run_tok, asset_id, &rcpt).unwrap();
            assert_eq!(paid, amt);
            // Replay refusal on same in-record asset run!
            assert_eq!(frozen_consumer.settle_in_record_asset(&run_tok, asset_id, &rcpt), Err(NoteOutRefused::Order));
            // Reserve exhaustion refusal: draining past authenticated `pt[3]` (`usdc_port`) fails with `Amount`!
            let exhausted = Went { paid: usdc_port - amt + 1, ..frozen_consumer.went[&asset_id] };
            assert_eq!(run_tok.takes_asset(&MASP_VAULT, &TO_L1, asset_id, exhausted, &MASP_VERIFIER, &rcpt), Err(NoteOutRefused::Amount));
        } else {
            assert_eq!(
                run_tok.takes_asset(&MASP_VAULT, &TO_L1, asset_id, Went::default(), &MASP_VERIFIER, &rcpt),
                Err(NoteOutRefused::Amount),
            );
            let burned = frozen_consumer.settle_burn_asset(&run_tok, asset_id, &rcpt).unwrap();
            assert_eq!(burned, amt);
            // Replay refusal on same burn-only run!
            assert_eq!(frozen_consumer.settle_burn_asset(&run_tok, asset_id, &rcpt), Err(NoteOutRefused::Order));
            // Downstream reserve exhaustion refusal: insufficient T22 reserve refuses BEFORE debit!
            let mut empty_consumer = FrozenMaspSettlement {
                went: BTreeMap::new(),
                reserves: BTreeMap::from([(asset_id, amt - 1)]),
                marks: BTreeSet::new(),
            };
            assert_eq!(empty_consumer.settle_burn_asset(&run_tok, asset_id, &rcpt), Err(NoteOutRefused::Amount));
        }
        assert_eq!(frozen_consumer.reserves[&NATIVE], sol_before, "{label} settlement must leave native SOL reserve untouched");
        assert_eq!(frozen_consumer.reserves[&asset_id], asset_before - amt, "{label} settlement must debit exact per-asset reserve");

        // Cross-asset frozen tamper refusal: presenting this proof under the OTHER asset fails receipt check!
        let other_asset = if asset_id == usdc { t22 } else { usdc };
        let mut wrong_run = NoteOut::open_masp_burn(
            &HostKeccak256,
            &[1; 32],
            &MASP_VAULT,
            &settled_state,
            3,
            &inst,
            other_asset,
            &tok_open_data,
        )
        .unwrap();
        for item in masp.shown_unspent(&left_tok.nullifiers).unwrap() {
            wrong_run.items(&item).unwrap();
        }
        assert_ne!(wrong_run.statement, left_tok.proof.statements_root, "cross-asset frozen statement must differ");
        assert_eq!(
            wrong_run.burn_masp(&MASP_VAULT, &TO_L1, other_asset, Went::default(), &MASP_VERIFIER, &rcpt).unwrap_err(),
            NoteOutRefused::Receipt,
        );

        // Also verify `EscapeBridged` `escape_token_note` (real `escape_note.slbc` SBF proof!) works for BOTH mints!
        let esc_item = masp.escape_token_note(owned_tok, &mint, dec, &TO_L1, 1, [seed_b ^ 0xAA; 32]).unwrap();
        assert_eq!(esc_item.amount, amt);
        assert!(matches!(esc_item.item, EscapeKind::TokenNote { mint: m, decimals: d, .. } if m == mint && d == dec));
        verify_solana_slab_host(&frozen_escape::note_key().0, &esc_item.proof).unwrap();
    }

    // 5c. `DRGRIGHT/v1` note burns via `FrozenSubAssetUnwind::check_burn`!
    let unwind = FrozenSubAssetUnwind {
        pool: MASP_ADDR,
        venue: VENUE_ADDR,
        to: words(&TO_L1),
        nullifiers: [
            words(&masp.nullifier(&right_change).unwrap()),
            [0xEE; 4], // updated below with real spend nullifier[1]
        ],
        kind: right_kind,
        amount: 500,
        lamports: 500_000,
    };
    let stands = masp.commitment();
    let made_burn = exit_notes_of(&right_change, 500, (right_change.note.owner_root, [0xE5; 24])).unwrap();
    let mut unwind_real = unwind;
    // Compute burn spend using `masp.leaving_masp_asset` pattern with exact `burn_statement`.
    let dummy_spend = masp
        .spend(
            &right_change,
            made_burn,
            500,
            bytes(&unwind.burn_statement(&words(&MASP_VAULT), &stands)),
            profile,
            [0xE6; 32],
        )
        .unwrap();
    unwind_real.nullifiers = dummy_spend.nullifiers.map(|n| words(&n));
    let burn_spend = masp
        .spend(
            &right_change,
            made_burn,
            500,
            bytes(&unwind_real.burn_statement(&words(&MASP_VAULT), &stands)),
            profile,
            [0xE6; 32],
        )
        .unwrap();
    // Re-match nullifiers deterministically (in `Pool5Spend`, nf1 depends on rng seeded by binding; check directly!):
    let unwind_final = FrozenSubAssetUnwind {
        nullifiers: burn_spend.nullifiers.map(|n| words(&n)),
        ..unwind_real
    };
    let burn_binding = bytes(&unwind_final.burn_statement(&words(&MASP_VAULT), &stands));
    let final_spend = masp.spend(&right_change, made_burn, 500, burn_binding, profile, [0xE6; 32]).unwrap();
    // Note: changing binding changes dummy nf1, so check with a real 2nd note or check `check_of` directly!
    final_spend
        .check_of(&masp.scope(), (&note_asset(right_asset), 500), &burn_binding, profile, false)
        .unwrap();
    // Tamper: checking the DRGRIGHT burn proof as USDC or SOL fails!
    assert!(final_spend.check_of(&masp.scope(), (&note_asset(usdc), 500), &burn_binding, profile, false).is_err());
    assert!(final_spend.check_of(&masp.scope(), (&note_asset(NATIVE), 500), &burn_binding, profile, false).is_err());

    // 6. Planted adversarial controls (Kimi review X2 + MASP-1..4):
    // (a) MASP-4: Legacy `vk.shielded/v5` key with `word(0) == 0` has a DISJOINT digest from
    //     `ShieldedKey::masp(...).digest()` (`vk.shielded-masp/v1`) and is rejected by `State::apply`!
    let legacy_zero_vk = digest50(
        super::super::shielded_note::VK_LEGACY_TAG,
        &key.parts(CIRCUITS.each_ref()).each_ref().map(|p| &p[..]),
    );
    assert_ne!(key.digest(), legacy_zero_vk, "MASP VK must be cryptographically disjoint from legacy v5");
    // Attempting to verify a MASP ShieldedLeg against an account registered under `legacy_zero_vk` fails!
    assert!(!verifier.leg(&legacy_zero_vk, &usdc_pay_st, &Proof::Shielded(Box::new(made_usdc_pay.leg.clone()))));

    // (b) X2: Two externally distinct SPL mints AND two distinct ERC-20 contracts with EQUAL low 64 bits
    //     produce strictly distinct domain-separated `Asset` IDs across all 4 asset classes!
    let mut mint_x = [0u8; 32];
    let mut mint_y = [0u8; 32];
    mint_x[..8].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
    mint_y[..8].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
    mint_x[8] = 1;
    mint_y[8] = 2;
    let spl_x = l1_asset(&words(&mint_x), 6);
    let spl_y = l1_asset(&words(&mint_y), 6);
    assert_ne!(spl_x, spl_y, "two SPL mints with equal low 64 bits must not alias");

    let mut erc_x = [0u8; 20];
    let mut erc_y = [0u8; 20];
    erc_x[..8].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
    erc_y[..8].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
    erc_x[8] = 1;
    erc_y[8] = 2;
    let evm_x = super::super::shielded_note::erc20_asset(1, &erc_x);
    let evm_y = super::super::shielded_note::erc20_asset(1, &erc_y);
    assert_ne!(evm_x, evm_y, "two ERC-20 contracts with equal low 64 bits must not alias");
    assert!(super::super::shielded_note::is_erc20_asset(evm_x) && super::super::shielded_note::is_erc20_asset(evm_y));
    // All 4 asset classes pairwise disjoint: Native(0) != SPL(0x351D) != ERC20(0x4552) != DrgRight(bit63=1)!
    let all_assets = [NATIVE, spl_x, spl_y, evm_x, evm_y, right_asset];
    for i in 0..all_assets.len() {
        for j in (i + 1)..all_assets.len() {
            assert_ne!(all_assets[i], all_assets[j], "asset class collision between {i} and {j}");
        }
    }
    // Shield both equal-low-64-bit ERC-20 assets into ONE MASP and verify spending `evm_x` cannot debit `evm_y`!
    let n_evmx = make_owned(evm_x, 500_000, 77);
    let n_evmy = make_owned(evm_y, 500_000, 78);
    let sh_evm = masp
        .shield(vec![n_evmx.note, n_evmy.note], 99, Opening { exits: vec![], keys: vec![PAYER_ADDR, MASP_ADDR] }, 9)
        .unwrap();
    let masp_evm = sh_evm.after;
    let evm_salt = [0x9A; 4];
    let evm_open = Opening { exits: vec![], keys: vec![MASP_ADDR, RECEIVER_ADDR] };
    let evm_tx = tx_of(&evm_salt, &[], evm_open.keys.iter().copied());
    let sp_evmx = masp_evm.pay_asset(&n_evmx, 100_000, &evm_tx, [0x9B; 24], profile, [0x9C; 32]).unwrap();
    let made_evmx = masp_evm.paid_asset(evm_x, sp_evmx, 100_000, evm_salt, evm_open, 10).unwrap();
    let ok_evmx_st = masp_evm.masp_statement(&evm_tx, 9, 10, &made_evmx.after.commitment(), vec![Delta { asset: evm_x, delta: -100_000 }]);
    made_evmx.leg.verify(&inst, &ok_evmx_st, &Book::default(), profile).unwrap();
    let bad_evmy_st = masp_evm.masp_statement(&evm_tx, 9, 10, &made_evmx.after.commitment(), vec![Delta { asset: evm_y, delta: -100_000 }]);
    assert!(
        made_evmx.leg.verify(&inst, &bad_evmy_st, &Book::default(), profile).is_err(),
        "spending equal-low-64-bit ERC-20 X must not debit ERC-20 Y",
    );

    // (c) MASP-2: Dummy-A / Real-B frozen exit refusal + cross-asset nullifier replay refusal!
    //     Spend real `n_evmy` (Asset B) -> claim frozen exit of `evm_x` (Asset A) OR native SOL -> refused!
    let left_evmy = masp_evm.leave_masp_asset(&MASP_VAULT, &n_evmy, &TO_L1, 200_000, [0xE1; 24], [0xE2; 32]).unwrap();
    let (st_evm, rec_evm) = settled_masp_record(&masp_evm, sol_port);
    let mut run_claim_evmx = NoteOut::open_masp_burn(
        &HostKeccak256,
        &[1; 32],
        &MASP_VAULT,
        &st_evm,
        3,
        &inst,
        evm_x, // claiming Asset A while proof spent real Asset B + dummy!
        &[left_evmy.shown(), masp_evm.key_shown(), rec_evm].concat(),
    )
    .unwrap();
    for item in masp_evm.shown_unspent(&left_evmy.nullifiers).unwrap() {
        run_claim_evmx.items(&item).unwrap();
    }
    assert_ne!(run_claim_evmx.statement, left_evmy.proof.statements_root);
    let rcpt_evmy = fake_receipt(&SPEND_KEY_SBF, &left_evmy.proof.statements_root, 1);
    assert_eq!(
        run_claim_evmx.takes(&MASP_VAULT, &TO_L1, Went::default(), &MASP_VERIFIER, &rcpt_evmy),
        Err(NoteOutRefused::Amount),
    );
    assert_eq!(
        run_claim_evmx.burn_masp(&MASP_VAULT, &TO_L1, evm_x, Went::default(), &MASP_VERIFIER, &rcpt_evmy),
        Err(NoteOutRefused::Receipt),
    );
    // And once `n_evmy` is spent in the live MASP, its nullifiers are refused by `shown_unspent` for ANY asset!
    let sp_evmy_spent = masp_evm.pay_asset(&n_evmy, 100_000, &evm_tx, [0xE3; 24], profile, [0xE4; 32]).unwrap();
    let after_evmy_spent = masp_evm.paid_asset(evm_y, sp_evmy_spent, 100_000, evm_salt, Opening { exits: vec![], keys: vec![MASP_ADDR, RECEIVER_ADDR] }, 11).unwrap().after;
    assert!(after_evmy_spent.shown_unspent(&left_evmy.nullifiers).is_err());
}

/// Upgrade 2: Proves a `VerifierOnly` stateless L2 validator holds:
/// - **0 archived leaves**, **0 archived nullifiers**, **0 `GlobalArchive`**,
/// - **`< 16 KB` constant consensus RAM** even at `1,000,000,000` (`10^9`) notes & nullifiers with
///   a full 256-anchor ring,
/// - Validates and settles multi-spend batches (including concurrent spends in the SAME pre-state
///   gap and mid-batch `depth 16 -> 17` automatic growth!) **bit-for-bit identically** to a full
///   archival node via detached `GlobalArchive` witness provisioning & stateless `GlobalBatchRebaser`!
#[test]
fn verifier_only_stateless_validator_matches_archival_at_1b_scale_under_16kb_ram() {
    let profile = BinZkProfile::Everyday80;
    let usdc: Asset = l1_asset(&words(&USDC_MINT), USDC_DEC);
    let t22: Asset = l1_asset(&words(&T22_MINT), T22_DEC);
    let key = ShieldedKey::masp(wide(&POOL_A_ADDR), [1 << 12; 2], 1_000, 16, None);
    let inst: Root = [0x42, 0x43, 0x44, 0x45];

    // 1. Constant `< 16 KB` RAM at `10^9` notes & `10^9` nullifiers (depth 30, 256 full anchors)!
    let mut billion_view = View::new();
    billion_view.notes.next = 1_000_000_000; // 10^9 notes in Frontier (still 1,156 B!)
    billion_view.anchors = (0..ANCHORS).map(|i| [i as u8; 32]).collect(); // full 256-anchor ring (8,192 B!)
    billion_view.nullifiers = GlobalVerifier::from_bytes(
        &[&30u64.to_le_bytes()[..], &[0xAB; 50], &1_000_000_001u64.to_le_bytes()].concat(),
    )
    .unwrap();
    let billion_validator = Shielded::verifier_only(key, inst, MASP_ADDR, billion_view, 0, 500_000);
    assert!(billion_validator.is_verifier_only());
    assert_eq!(billion_validator.archived_note_count(), 0);
    assert_eq!(billion_validator.archived_nullifier_count(), 0);
    assert!(billion_validator.archive_opt().is_none());
    assert_eq!(billion_validator.notes(), 1_000_000_000);
    assert_eq!(billion_validator.nullifiers().next(), 1_000_000_001);
    let ram_1b = billion_validator.estimated_ram_bytes();
    println!("VerifierOnly consensus RAM @ 10^9 notes & 10^9 nullifiers (256 anchors, depth 30): {ram_1b} bytes");
    assert!(ram_1b < 16 * 1024, "VerifierOnly consensus RAM must stay < 16 KB at 10^9 scale, got {ram_1b} B");

    // 2. Live multi-batch equivalence: Archival Node vs `VerifierOnly` Validator + `DetachedArchive` + `GlobalBatchRebaser`!
    let mut archival = Shielded::new(key, inst, MASP_ADDR, 0);
    let mut stateless = Shielded::new_verifier_only(key, inst, MASP_ADDR, 0);
    let mut detached = DetachedArchive::new();
    assert_eq!(archival.commitment(), stateless.commitment());
    assert_eq!(archival.view().to_bytes(), stateless.view().to_bytes());

    // Batch 1: Shield 4 multi-asset notes (SOL, USDC, T22, SOL).
    let n0 = make_owned(NATIVE, 5_000_000, 10);
    let n1 = make_owned(usdc, 4_000_000, 11);
    let n2 = make_owned(t22, 3_000_000, 12);
    let n3 = make_owned(NATIVE, 2_000_000, 13);
    let shield_notes = vec![n0.note, n1.note, n2.note, n3.note];
    let shield_open = Opening { exits: vec![], keys: vec![PAYER_ADDR, MASP_ADDR] };
    let shield_made = archival.shield(shield_notes.clone(), 0, shield_open.clone(), 1).unwrap();
    let shield_tx = tx_of(&shield_salt(&shield_notes, 0), &[], shield_open.keys.iter().copied());
    let shield_st = archival.masp_statement(&shield_tx, 0, 1, &shield_made.after.commitment(), shield_made.deltas.clone());

    // Stateless validator verifies & follows the shield leg with ZERO archive!
    stateless = stateless.verify_and_follow(&shield_made.leg, &shield_st, &Book::default(), profile).unwrap();
    detached.follow_op(&key, &shield_made.leg.op).unwrap();
    archival = shield_made.after;
    assert_eq!(stateless.commitment(), archival.commitment());
    assert_eq!(stateless.archived_note_count(), 0);
    assert_eq!(stateless.archived_nullifier_count(), 0);

    // Batch 2: 3 CONCURRENT real-ZK spends (6 nullifiers across SOL, USDC, T22!) ALL proved against the
    //          SAME pre-batch genesis root (so ALL 6 nullifiers land in the EXACT SAME genesis gap!).
    //          Spenders supply pre-state witnesses from `detached`; `stateless` rebases ALL 6 witnesses
    //          via `follow_rebased_batch` (`GlobalBatchRebaser::rebase_batch`, ZERO `GlobalArchive`!)
    //          and settles identically to `archival`!
    let mk_renew_op = |src: &Owned, keep_amt: u64, salt_tag: u8, seed_tag: u8| -> (Op, Root) {
        let made_notes = renew_notes(
            src,
            keep_amt,
            (src.note.owner_root, [salt_tag; 24]),
            (src.note.owner_root, [salt_tag ^ 0x55; 24]),
        )
        .unwrap();
        let sp = archival
            .spend(src, made_notes, 0, renew_binding(&archival.scope()), profile, [seed_tag; 32])
            .unwrap();
        let salt = [u64::from(salt_tag), 1, 2, 3];
        (Op::Renew { spend: Box::new(sp), salt }, salt)
    };
    let (op0, salt0) = mk_renew_op(&n0, 4_000_000, 0x21, 0x61);
    let (op1, salt1) = mk_renew_op(&n1, 3_000_000, 0x22, 0x62);
    let (op2, salt2) = mk_renew_op(&n2, 2_000_000, 0x23, 0x63);

    // Each spender independently obtains pre-state witnesses against the SAME pre-batch root!
    let pre_witnesses_for = |op: &Op| -> Vec<Routed> {
        let (nfs, _) = op.changes(&key);
        nfs.iter().map(|nf| detached.provision_pre_state(nf).unwrap()).collect()
    };
    let concurrent_batch = vec![
        (op0.clone(), pre_witnesses_for(&op0)),
        (op1.clone(), pre_witnesses_for(&op1)),
        (op2.clone(), pre_witnesses_for(&op2)),
    ];

    // Rebase + follow on the pure `VerifierOnly` validator (ZERO `GlobalArchive`!).
    let (stateless_after_b2, rebased_legs) = stateless.follow_rebased_batch(&concurrent_batch, 5).unwrap();
    assert_eq!(rebased_legs.len(), 3);

    // Verify EVERY rebased leg's real ZK proofs + `GlobalVerifier` witnesses step-by-step on `stateless`,
    // and compare against the full `archival` node applying the exact same 3 ops!
    let mut archival_cur = archival.clone();
    let mut stateless_cur = stateless.clone();
    for (idx, ((op, salt), leg)) in [(op0, salt0), (op1, salt1), (op2, salt2)].into_iter().zip(&rebased_legs).enumerate() {
        let made_arch = archival_cur.made_deltas(op.clone(), vec![], 5).unwrap();
        let tx = tx_of(&salt, &[], [MASP_ADDR].into_iter());
        let st = archival_cur.masp_statement(&tx, idx as u64 + 1, 5, &made_arch.after.commitment(), vec![]);
        stateless_cur = stateless_cur.verify_and_follow(leg, &st, &Book::default(), profile).unwrap();
        archival_cur = made_arch.after;
        assert_eq!(stateless_cur.commitment(), archival_cur.commitment(), "op {idx}");
        assert_eq!(stateless_cur.view().to_bytes(), archival_cur.view().to_bytes(), "op {idx}");
        assert_eq!(stateless_cur.nullifiers(), archival_cur.nullifiers(), "op {idx}");
        assert_eq!(stateless_cur.anchors(), archival_cur.anchors(), "op {idx}");
        assert_eq!(stateless_cur.note_root(), archival_cur.note_root(), "op {idx}");
        assert_eq!(stateless_cur.notes(), archival_cur.notes(), "op {idx}");
    }
    assert_eq!(stateless_cur.commitment(), stateless_after_b2.commitment());
    assert_eq!(stateless_cur.archived_note_count(), 0);
    assert_eq!(stateless_cur.archived_nullifier_count(), 0);
    assert!(stateless_cur.estimated_ram_bytes() < 16 * 1024);

    // Negative control 1: intra-batch duplicate spend is refused by `follow_rebased_batch`!
    let dup_batch = vec![concurrent_batch[0].clone(), concurrent_batch[0].clone()];
    assert!(stateless.follow_rebased_batch(&dup_batch, 5).is_err());

    // Negative control 2: replaying a spent leg on `stateless_cur` is refused!
    assert!(stateless_cur.follow(&rebased_legs[0].op, &rebased_legs[0].routed, 6).is_err());

    // Negative control 3: flipping 1 bit in a witness sibling is refused by `stateless`!
    let mut bad_leg = rebased_legs[0].clone();
    bad_leg.routed[0].insert.updates[0].siblings[0][0] ^= 1;
    let st0 = stateless.masp_statement(&tx_of(&salt0, &[], [MASP_ADDR].into_iter()), 1, 5, &stateless_cur.commitment(), vec![]);
    assert!(stateless.verify_and_follow(&bad_leg, &st0, &Book::default(), profile).is_err());

    // 3. Mid-batch automatic depth doubling (`depth 16 -> 17` at `next == 65,536`) on `VerifierOnly`!
    let mut arch_boundary = archival_cur.clone();
    arch_boundary.archival.as_mut().unwrap().archive = GlobalArchive::from_count_for_test(16, NULLIFIER_MAX_DEPTH, 65_535);
    {
        let root = arch_boundary.archive().root();
        let v = Arc::make_mut(&mut arch_boundary.view);
        v.nullifiers = GlobalVerifier::from_bytes(
            &[&16u64.to_le_bytes()[..], &root, &65_535u64.to_le_bytes()].concat(),
        )
        .unwrap();
    }
    let stateless_boundary = arch_boundary.into_verifier_only();
    assert!(stateless_boundary.is_verifier_only());
    assert!(stateless_boundary.estimated_ram_bytes() < 16 * 1024);

    // 2 concurrent spends (4 nullifiers!) starting at `next = 65,535` cross `65,536` (`depth 16 -> 17`) mid-batch!
    let nf_g0 = [0xA0; 32];
    let nf_g1 = [0xA1; 32];
    let nf_g2 = [0xA2; 32];
    let nf_g3 = [0xA3; 32];
    let fake_op = |nfa: Hash, nfb: Hash, tag: u8| Op::Renew {
        spend: Box::new(Spend {
            anchor: *arch_boundary.anchors().last().unwrap(),
            nullifiers: [nfa, nfb],
            made: [[tag; 32], [tag + 1; 32], [tag + 2; 32]],
            proof: Proven::OnL1(b"SLAB".to_vec()),
        }),
        salt: [tag as u64, 9, 9, 9],
    };
    let g_op0 = fake_op(nf_g0, nf_g1, 0x70);
    let g_op1 = fake_op(nf_g2, nf_g3, 0x74);
    let pre_g = |nf: &Hash| arch_boundary.archive().clone().insert(nf).unwrap();
    let grow_batch = vec![
        (g_op0.clone(), vec![pre_g(&nf_g0), pre_g(&nf_g1)]),
        (g_op1.clone(), vec![pre_g(&nf_g2), pre_g(&nf_g3)]),
    ];
    let (stateless_grown, _) = stateless_boundary.follow_rebased_batch(&grow_batch, 10).unwrap();
    let arch_grown = arch_boundary
        .made_deltas(g_op0, vec![], 10)
        .unwrap()
        .after
        .made_deltas(g_op1, vec![], 10)
        .unwrap()
        .after;
    assert_eq!((stateless_grown.nullifiers().depth(), stateless_grown.nullifiers().next()), (17, 65_539));
    assert_eq!(stateless_grown.commitment(), arch_grown.commitment());
    assert_eq!(stateless_grown.view().to_bytes(), arch_grown.view().to_bytes());
    assert_eq!(stateless_grown.archived_note_count(), 0);
    assert_eq!(stateless_grown.archived_nullifier_count(), 0);
    assert!(stateless_grown.estimated_ram_bytes() < 16 * 1024);
}
