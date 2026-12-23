//! End-to-end tests, peak-allocation (< 45 MiB) assertions, and proving-latency measurements for
//! the browser WASM `DRGPOOL5` + `ShieldedCoReceipt` + `FaceIdPrfCustody` wallet lifecycle in
//! `panzk-passkey-wasm`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use dreggference_wire::coreceipt_flash::{
    PartialFillCoReceipt, ShieldedCoReceiptTerms, coreceipt_fill_key,
};
use dreggference_wire::pool5::{
    DrgPool5Note, Pool5AppTag, SparsePool5Tree, pool5_nullifier, pool5_scope,
};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::{
    GuardianMember, GuardianPolicy, GuardianVendor, NoteDiscoveryEnvelope,
};
use panzk_passkey_wasm::pool5::{
    Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, Pool5WalletDescriptor, WasmPool5Vault,
    encode_quad_path, pool5_spend_vk, pool5_spend_vk_digest, seal_pool5_discovery_memo,
    verify_pool5_proof,
};
use panzk_passkey_wasm::{
    pool5_prove_spend, pool5_scan_discovery_memos, pool5_seal_discovery_memo, pool5_vault_clear,
    pool5_vault_open, pool5_verify_spend, pool5_vk_digest, pz_alloc, pz_free, pz_result_len,
    pz_result_ptr,
};

struct PeakAlloc;

static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_LOCK: Mutex<()> = Mutex::new(());

unsafe impl GlobalAlloc for PeakAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            let cur = LIVE_BYTES.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK_BYTES.fetch_max(cur, Ordering::Relaxed);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size(), Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let out = unsafe { System.realloc(ptr, layout, new_size) };
        if !out.is_null() {
            if new_size >= layout.size() {
                let diff = new_size - layout.size();
                let cur = LIVE_BYTES.fetch_add(diff, Ordering::Relaxed) + diff;
                PEAK_BYTES.fetch_max(cur, Ordering::Relaxed);
            } else {
                LIVE_BYTES.fetch_sub(layout.size() - new_size, Ordering::Relaxed);
            }
        }
        out
    }
}

#[global_allocator]
static GLOBAL: PeakAlloc = PeakAlloc;

fn reset_peak() -> usize {
    let cur = LIVE_BYTES.load(Ordering::SeqCst);
    PEAK_BYTES.store(cur, Ordering::SeqCst);
    cur
}

fn peak_bytes() -> usize {
    PEAK_BYTES.load(Ordering::SeqCst)
}

fn pack_fields(fields: &[&[u8]]) -> Vec<u8> {
    let total: usize = fields.iter().map(|f| 4 + f.len()).sum();
    let mut out = Vec::with_capacity(total);
    for f in fields {
        out.extend_from_slice(&(f.len() as u32).to_le_bytes());
        out.extend_from_slice(f);
    }
    out
}

fn unpack_fields(mut raw: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while !raw.is_empty() {
        let len = u32::from_le_bytes(raw[..4].try_into().unwrap()) as usize;
        raw = &raw[4..];
        out.push(raw[..len].to_vec());
        raw = &raw[len..];
    }
    out
}

fn call_wasm(f: unsafe extern "C" fn(*const u8, usize) -> i32, fields: &[&[u8]]) -> (i32, Vec<u8>) {
    let req = pack_fields(fields);
    let ptr = pz_alloc(req.len());
    unsafe {
        std::ptr::copy_nonoverlapping(req.as_ptr(), ptr, req.len());
        let rc = f(ptr, req.len());
        let rptr = pz_result_ptr();
        let rlen = pz_result_len();
        let out = if rlen == 0 {
            Vec::new()
        } else {
            std::slice::from_raw_parts(rptr, rlen).to_vec()
        };
        pz_free(ptr, req.len());
        (rc, out)
    }
}

fn sample_guardian_policy() -> GuardianPolicy {
    GuardianPolicy {
        threshold: 2,
        min_distinct_vendors: 2,
        require_conjunctive_pq: true,
        members: vec![
            GuardianMember {
                vendor: GuardianVendor::AppleSecureEnclave,
                passkey_key_commitment: Some([0x11; 32]),
                pq_key_id: None,
            },
            GuardianMember {
                vendor: GuardianVendor::AndroidTitan,
                passkey_key_commitment: Some([0x22; 32]),
                pq_key_id: Some([0xA2; 32]),
            },
            GuardianMember {
                vendor: GuardianVendor::PqColdKey,
                passkey_key_commitment: None,
                pq_key_id: Some([0xA3; 32]),
            },
        ],
    }
}

/// Compare the exact flat wallet artifact with the program's frozen-key
/// rule. This distinguishes native SBF from the local verifier transcript.
#[test]
fn market_pool_joinsplit_wallet_digest_profiles() {
    use dsig_solana_wire::keccak::{HostKeccak256, SBF_VK_SINGLE_HASH_LIMIT, sbf_vk_digest};
    use panzk_passkey_wasm::pool5::pool5_joinsplit_vk;
    let _guard = PEAK_LOCK.lock().unwrap();
    for mode in [Pool5DepthMode::FastD2, Pool5DepthMode::ProductionD12] {
        let (bytes, local) = pool5_joinsplit_vk(mode);
        let frozen = sbf_vk_digest(&HostKeccak256, bytes);
        let segmented = mode.depth() == 12;
        assert_eq!(bytes.len() > SBF_VK_SINGLE_HASH_LIMIT, segmented);
        assert_eq!(frozen != *local, segmented);
        eprintln!("D{} flat JoinSplit {} bytes, segmented={segmented}", mode.depth(), bytes.len());
    }
}

#[test]
fn drgpool5_wallet_descriptor_and_mlkem1024_batch_discovery() {
    let policy = sample_guardian_policy();
    let vault = WasmPool5Vault::open([0x4Au8; 32], Some(&policy)).unwrap();
    let stranger = WasmPool5Vault::open([0x9Bu8; 32], None).unwrap();

    // Public descriptor self-validates and encodes cleanly without exposing any secret key.
    let desc = vault.descriptor();
    desc.verify().unwrap();
    let wire = desc.encode();
    assert_eq!(Pool5WalletDescriptor::decode(&wire).unwrap(), desc);
    assert_eq!(desc.receive_precommit, desc.owner_root);
    assert_eq!(desc.guardian_policy_root, policy.policy_root().unwrap());

    // Build 4 envelopes: 2 valid for `vault` (1 standard note + 1 CoReceipt order note),
    // 1 for `stranger` (fast-skipped by dir_id), 1 tampered MAC, 1 wrong owner_root.
    let scope = pool5_scope(&[0x10; 32], &[0x20; 32], &[0x30; 32]);
    let usdc = [0x07u8; 32];
    let sol = [0x00u8; 32];

    let note_a = DrgPool5Note::standard(usdc, 250_000_000, desc.owner_root, [0x01; 24]);
    let terms = ShieldedCoReceiptTerms {
        sell_mint: usdc,
        buy_mint: sol,
        total_sell: 100_000_000,
        start_min_buy: 5_000_000_000,
        end_min_buy: 4_800_000_000,
        auction_start_slot: 1_000,
        auction_end_slot: 2_000,
        expiry_slot: 5_000,
        min_lot: 10_000_000,
        receive_precommit: desc.receive_precommit,
        owner_root: desc.owner_root,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: [0x55; 32],
    };
    let fill_secret = [0x6Au8; 32];
    let note_b = terms.initial_note(&fill_secret, [0x02; 24]);
    let mut order_meta = terms.encode().to_vec();
    order_meta.extend_from_slice(&fill_secret);

    let env_a = seal_pool5_discovery_memo(
        &desc.ek_1024,
        &desc.dir_id,
        &note_a,
        4,
        b"",
        &[0xC1; 32],
    )
    .unwrap();
    let env_b = seal_pool5_discovery_memo(
        &desc.ek_1024,
        &desc.dir_id,
        &note_b,
        11,
        &order_meta,
        &[0xC2; 32],
    )
    .unwrap();
    // P2 privacy check: standard (151 B) and ShieldedCoReceipt (463 B) memos pad to the exact same
    // 2,126 B DRGDISC2 wire envelope, leak zero static dir_id bytes, and use unlinkable 16-bit hints!
    assert_eq!(env_a.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    assert_eq!(env_b.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    assert_ne!(&env_a[8..10], &env_b[8..10]);
    assert!(!env_a.windows(32).any(|w| w == desc.dir_id.as_slice()));
    assert!(!env_b.windows(32).any(|w| w == desc.dir_id.as_slice()));

    let env_stranger = seal_pool5_discovery_memo(
        &stranger.descriptor().ek_1024,
        &stranger.descriptor().dir_id,
        &DrgPool5Note::standard(usdc, 999, stranger.owner_root(), [0x03; 24]),
        2,
        b"",
        &[0xC3; 32],
    )
    .unwrap();
    let mut env_tampered = env_a.clone();
    let last = env_tampered.len() - 1;
    env_tampered[last] ^= 0xFF;
    let env_wrong_owner = seal_pool5_discovery_memo(
        &desc.ek_1024,
        &desc.dir_id,
        &DrgPool5Note::standard(usdc, 555, stranger.owner_root(), [0x04; 24]),
        9,
        b"",
        &[0xC4; 32],
    )
    .unwrap();

    let batch: Vec<&[u8]> = vec![&env_stranger, &env_a, &env_tampered, &env_wrong_owner, &env_b];
    let found = vault.scan_pool5_discovery_memos(&scope, &batch);
    assert_eq!(found.len(), 2);

    assert_eq!(found[0].memo_index, 1);
    assert_eq!(found[0].note, note_a);
    assert_eq!(found[0].leaf_idx, 4);
    assert_eq!(found[0].commitment, note_a.commitment());
    assert_eq!(found[0].nullifier, vault.compute_nullifier(&note_a.commitment(), 4, &scope));
    assert!(found[0].app_metadata.is_empty());

    assert_eq!(found[1].memo_index, 4);
    assert_eq!(found[1].note, note_b);
    assert_eq!(found[1].leaf_idx, 11);
    assert_eq!(found[1].commitment, note_b.commitment());
    let expected_fk = coreceipt_fill_key(&note_b.app_tag, &fill_secret);
    assert_eq!(
        found[1].nullifier,
        pool5_nullifier(&expected_fk, &note_b.commitment(), 11, &scope)
    );
    assert_eq!(
        ShieldedCoReceiptTerms::decode(&found[1].app_metadata[..ShieldedCoReceiptTerms::LEN]),
        Some(terms)
    );
}

#[test]
fn drgpool5_d2_fast_lifecycle_all_spend_modes_and_s128_downgrade_rejection() {
    let _peak_guard = PEAK_LOCK.lock().unwrap();
    let policy = sample_guardian_policy();
    let vault = WasmPool5Vault::open([0x5Cu8; 32], Some(&policy)).unwrap();
    let desc = vault.descriptor();
    let asset = [0xAAu8; 32];
    let buy_asset = [0xBBu8; 32];
    let scope = pool5_scope(&[0x71; 32], &[0x72; 32], &[0x73; 32]);

    // Warm VK cache before measuring proving heap peak.
    let _ = pool5_spend_vk(Pool5DepthMode::FastD2);

    let mut tree = SparsePool5Tree::new(Pool5DepthMode::FastD2.depth()).unwrap();
    let n0 = DrgPool5Note::standard(asset, 1_000, desc.owner_root, [0x11; 24]);
    let n1 = DrgPool5Note::standard(asset, 500, desc.owner_root, [0x12; 24]);
    let (idx0, _) = tree.insert(n0.commitment()).unwrap();
    let (idx1, root) = tree.insert(n1.commitment()).unwrap();
    let (path0, _) = tree.opening(idx0).unwrap();
    let (path1, _) = tree.opening(idx1).unwrap();

    // 1. Private 2-in / 3-out transfer (Everyday80) + peak RAM + latency measurement.
    let transfer_req = Pool5SpendRequest {
        mode: Pool5DepthMode::FastD2,
        tier: SolanaSecurityTier::Everyday80,
        pool_root: root,
        pool_scope: scope,
        tx_asset_id: asset,
        inputs: [
            Pool5VaultInput { note: n0, is_dummy: false, leaf_idx: u64::from(idx0), path: path0.clone() },
            Pool5VaultInput { note: n1, is_dummy: false, leaf_idx: u64::from(idx1), path: path1.clone() },
        ],
        outputs: [
            DrgPool5Note::standard(asset, 900, [0x33; 32], [0x21; 24]),
            DrgPool5Note::standard(asset, 590, desc.owner_root, [0x22; 24]),
            DrgPool5Note::standard(asset, 10, [0x44; 32], [0x23; 24]),
        ],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: [0xE1; 32],
    };
    let base_live = reset_peak();
    let t0 = Instant::now();
    let e80_bundle = vault.prove_spend(&transfer_req, &[0xD1; 32]).unwrap();
    let e80_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let e80_peak_mib = peak_bytes() as f64 / (1024.0 * 1024.0);
    let e80_delta_mib = peak_bytes().saturating_sub(base_live) as f64 / (1024.0 * 1024.0);
    println!(
        "[DRGPOOL5 d=2 E80] prove+self_verify={e80_ms:.2} ms | proof={} B ({:.2} KiB) | peak_total={e80_peak_mib:.2} MiB | peak_delta={e80_delta_mib:.2} MiB",
        e80_bundle.proof_bytes.len(),
        e80_bundle.proof_bytes.len() as f64 / 1024.0
    );
    assert!(
        e80_delta_mib < 45.0,
        "d=2 E80 proving peak heap delta {e80_delta_mib:.2} MiB exceeded 45 MiB budget"
    );
    assert_eq!(e80_bundle.statement.pub_asset, [0u8; 32]);
    assert_eq!(
        e80_bundle.verify(SolanaSecurityTier::Everyday80).unwrap(),
        SolanaSecurityTier::Everyday80
    );
    // Downgrade rejection: Everyday80 proof MUST be rejected when Standard128 is required!
    assert!(e80_bundle.verify(SolanaSecurityTier::Standard128).is_err());

    // 2. ShieldedCoReceipt creation (Standard128) + simulated rolling partial fill -> discovery -> spend!
    let terms = ShieldedCoReceiptTerms {
        sell_mint: asset,
        buy_mint: buy_asset,
        total_sell: 1_000,
        start_min_buy: 2_000,
        end_min_buy: 1_800,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 500,
        min_lot: 200,
        receive_precommit: desc.receive_precommit,
        owner_root: desc.owner_root,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: [0x66; 32],
    };
    let fill_secret = [0x6Fu8; 32];
    let coreceipt_req = Pool5SpendRequest::create_coreceipt_order(
        Pool5DepthMode::FastD2,
        SolanaSecurityTier::Standard128,
        root,
        scope,
        [
            Pool5VaultInput { note: n0, is_dummy: false, leaf_idx: u64::from(idx0), path: path0.clone() },
            Pool5VaultInput::dummy(Pool5DepthMode::FastD2.depth(), desc.owner_root, [0x99; 24]),
        ],
        &terms,
        &fill_secret,
        [0x31; 24],
        DrgPool5Note::standard(asset, 0, desc.owner_root, [0x32; 24]),
        DrgPool5Note::standard(asset, 0, [0x44; 32], [0x33; 24]),
        [0xE2; 32],
    )
    .unwrap();
    let t1 = Instant::now();
    let s128_bundle = vault.prove_spend(&coreceipt_req, &[0xD2; 32]).unwrap();
    let s128_ms = t1.elapsed().as_secs_f64() * 1_000.0;
    println!(
        "[DRGPOOL5 d=2 S128 CoReceipt] prove+self_verify={s128_ms:.2} ms | proof={} B ({:.2} KiB)",
        s128_bundle.proof_bytes.len(),
        s128_bundle.proof_bytes.len() as f64 / 1024.0
    );
    assert_eq!(
        s128_bundle.verify(SolanaSecurityTier::Standard128).unwrap(),
        SolanaSecurityTier::Standard128
    );

    // P0 tooth: an active typed note (app_tag != 0) MUST be refused by standard Pool5Spend!
    let typed_note = DrgPool5Note {
        asset_id: asset,
        amount: 1_000,
        owner_root: desc.owner_root,
        app_tag: terms.app_tag(),
        salt: [0x39; 24],
    };
    let (typed_idx, root_with_typed) = tree.insert(typed_note.commitment()).unwrap();
    let (typed_path, _) = tree.opening(typed_idx).unwrap();
    let bad_typed_req = Pool5SpendRequest {
        mode: Pool5DepthMode::FastD2,
        tier: SolanaSecurityTier::Everyday80,
        pool_root: root_with_typed,
        pool_scope: scope,
        tx_asset_id: asset,
        inputs: [
            Pool5VaultInput {
                note: typed_note,
                is_dummy: false,
                leaf_idx: u64::from(typed_idx),
                path: typed_path,
            },
            Pool5VaultInput::dummy(Pool5DepthMode::FastD2.depth(), desc.owner_root, [0x9B; 24]),
        ],
        outputs: [
            DrgPool5Note::standard(asset, 1_000, desc.owner_root, [0x3A; 24]),
            DrgPool5Note::standard(asset, 0, desc.owner_root, [0x3B; 24]),
            DrgPool5Note::standard(asset, 0, desc.owner_root, [0x3C; 24]),
        ],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: [0xE9; 32],
    };
    assert!(
        vault.prove_spend(&bad_typed_req, &[0xD9; 32]).is_err(),
        "spending a typed (app_tag != 0) note through standard Pool5Spend must be refused"
    );

    // Solver executes rolling partial fill (400 of 1,000), seals BuyProceedsNote memo to maker.
    let fill = PartialFillCoReceipt::evaluate_step(
        &terms,
        &fill_secret,
        1_000,
        400,
        820,
        150,
        &s128_bundle.statement.nf0,
    )
    .unwrap();
    let (proc_idx, root_after_fill) = tree.insert(fill.buy_proceeds_note.commitment()).unwrap();
    let (proc_path, _) = tree.opening(proc_idx).unwrap();
    let proc_env = seal_pool5_discovery_memo(
        &desc.ek_1024,
        &desc.dir_id,
        &fill.buy_proceeds_note,
        u64::from(proc_idx),
        b"",
        &[0xC8; 32],
    )
    .unwrap();
    let discovered = vault.scan_pool5_discovery_memos(&scope, &[proc_env.as_slice()]);
    assert_eq!(discovered.len(), 1);
    assert_eq!(discovered[0].note.amount, 820);
    assert_eq!(discovered[0].note.asset_id, buy_asset);

    // Maker immediately spends discovered BuyProceedsNote into a PayWord channel + public withdrawal!
    let chan_secret = [0x83u8; 32];
    let pw_terms = Pool5PayWordChannelTerms::open_registered(
        &[0x81; 32],
        5,
        100,
        1_000_000,
        [0x82; 32],
        desc.receive_precommit,
    )
    .unwrap();
    let mut pw_req = Pool5SpendRequest::fund_registered_payword_channel(
        Pool5DepthMode::FastD2,
        SolanaSecurityTier::Everyday80,
        root_after_fill,
        scope,
        buy_asset,
        [
            Pool5VaultInput {
                note: discovered[0].note,
                is_dummy: false,
                leaf_idx: discovered[0].leaf_idx,
                path: proc_path,
            },
            Pool5VaultInput::dummy(Pool5DepthMode::FastD2.depth(), desc.owner_root, [0x9A; 24]),
        ],
        &pw_terms,
        &chan_secret,
        [0x41; 24],
        DrgPool5Note::standard(buy_asset, 200, desc.owner_root, [0x42; 24]),
        DrgPool5Note::standard(buy_asset, 20, [0x44; 32], [0x43; 24]),
        [0xE3; 32],
    ).unwrap();
    pw_req.pub_out = 100; // 500 channel + 200 change + 20 fee + 100 public withdrawal == 820!
    assert!(Pool5AppTag::ShieldedPayWord(pw_terms).matches_note(&pw_req.outputs[0]));
    assert_eq!(pw_req.outputs[0].owner_root, pw_terms.note_owner_root(&chan_secret));
    let pw_bundle = vault.prove_spend(&pw_req, &[0xD3; 32]).unwrap();
    assert_eq!(pw_bundle.statement.pub_out, 100);
    assert_eq!(pw_bundle.statement.pub_asset, buy_asset);
    assert_eq!(pw_bundle.statement.nf0, discovered[0].nullifier);
    pw_bundle.verify(SolanaSecurityTier::Everyday80).unwrap();
}

#[test]
fn drgpool5_d12_production_11982_word_prover_peak_ram_and_wasm_c_abi() {
    let _peak_guard = PEAK_LOCK.lock().unwrap();
    let policy = sample_guardian_policy();
    let guard_root = policy.policy_root().unwrap();
    let prf_secret = [0x6Eu8; 32];

    // 1. Open vault strictly through the WASM linear-memory C ABI (`pool5_vault_open`).
    let (rc, desc_raw) = call_wasm(pool5_vault_open, &[&prf_secret, &guard_root]);
    assert_eq!(rc, 0, "pool5_vault_open failed: {}", String::from_utf8_lossy(&desc_raw));
    let df = unpack_fields(&desc_raw);
    assert_eq!(df.len(), 6);
    let pk_prf: [u8; 32] = df[0].as_slice().try_into().unwrap();
    let owner_root: [u8; 32] = df[2].as_slice().try_into().unwrap();
    let receive_precommit: [u8; 32] = df[3].as_slice().try_into().unwrap();
    let dir_id: [u8; 32] = df[4].as_slice().try_into().unwrap();
    let ek_1024: [u8; 1568] = df[5].as_slice().try_into().unwrap();
    assert_eq!(owner_root, receive_precommit);
    assert_ne!(pk_prf, [0u8; 32]);

    // 2. Query pinned d=12 VK digest via C ABI.
    let (rc, vk_d) = call_wasm(pool5_vk_digest, &[&[12u8]]);
    assert_eq!(rc, 0);
    assert_eq!(vk_d.as_slice(), &pool5_spend_vk_digest(Pool5DepthMode::ProductionD12));

    // 3. Seal & batch-scan a d=12 note via C ABI (`pool5_seal_discovery_memo`, `pool5_scan_discovery_memos`).
    let asset = [0x7Au8; 32];
    let scope = pool5_scope(&[0x91; 32], &[0x92; 32], &[0x93; 32]);
    let in_note = DrgPool5Note::standard(asset, 50_000, owner_root, [0x51; 24]);

    let mut tree = SparsePool5Tree::new(Pool5DepthMode::ProductionD12.depth()).unwrap();
    for k in 1..=3u8 {
        tree.insert([k; 32]).unwrap();
    }
    let (idx0, root) = tree.insert(in_note.commitment()).unwrap();
    let (path0, _) = tree.opening(idx0).unwrap();

    let (rc, sealed_memo) = call_wasm(
        pool5_seal_discovery_memo,
        &[
            &ek_1024,
            &dir_id,
            &in_note.preimage(),
            &u64::from(idx0).to_le_bytes(),
            b"d12-meta",
            &[0xCA; 32],
        ],
    );
    assert_eq!(rc, 0);

    let packed_envs = pack_fields(&[&sealed_memo]);
    let (rc, scan_out) = call_wasm(pool5_scan_discovery_memos, &[&scope, &packed_envs]);
    assert_eq!(rc, 0);
    let items = unpack_fields(&scan_out);
    assert_eq!(items.len(), 1);
    let rec = unpack_fields(&items[0]);
    assert_eq!(rec.len(), 6);
    assert_eq!(rec[3].as_slice(), &in_note.commitment());
    let discovered_nf: [u8; 32] = rec[4].as_slice().try_into().unwrap();
    assert_eq!(rec[5].as_slice(), b"d12-meta");

    // 4. Prove full 11,992-word d=12 DRGPOOL5 spend via WASM C ABI (`pool5_prove_spend`),
    //    measuring exact peak live heap delta (< 45 MiB!) and proving latency!
    let dummy = Pool5VaultInput::dummy(12, owner_root, [0x52; 24]);
    let out0 = DrgPool5Note::standard(asset, 30_000, [0x88; 32], [0x53; 24]);
    let out1 = DrgPool5Note::standard(asset, 14_500, owner_root, [0x54; 24]);
    let out2 = DrgPool5Note::standard(asset, 500, [0x99; 32], [0x55; 24]);
    let pub_out: u64 = 5_000; // 30000 + 14500 + 500 + 5000 == 50000
    let binding = [0xF5; 32];

    let _ = pool5_spend_vk(Pool5DepthMode::ProductionD12);
    let base_live = reset_peak();
    let t0 = Instant::now();
    let (rc, prove_out) = call_wasm(
        pool5_prove_spend,
        &[
            &[12u8],
            &[SolanaSecurityTier::Everyday80.tag()],
            &root,
            &scope,
            &asset,
            &in_note.preimage(),
            &[0u8],
            &u64::from(idx0).to_le_bytes(),
            &encode_quad_path(&path0),
            &dummy.note.preimage(),
            &[1u8],
            &0u64.to_le_bytes(),
            &encode_quad_path(&dummy.path),
            &out0.preimage(),
            &out1.preimage(),
            &out2.preimage(),
            &pub_out.to_le_bytes(),
            &[0u8],
            &binding,
            &[0xDE; 32],
        ],
    );
    let d12_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let d12_peak_mib = peak_bytes() as f64 / (1024.0 * 1024.0);
    let d12_delta_mib = peak_bytes().saturating_sub(base_live) as f64 / (1024.0 * 1024.0);
    assert_eq!(rc, 0, "pool5_prove_spend d=12 failed: {}", String::from_utf8_lossy(&prove_out));
    let pf = unpack_fields(&prove_out);
    assert_eq!(pf.len(), 9);
    let proof_bytes = &pf[8];
    println!(
        "[DRGPOOL5 d=12 E80 11,992w] prove+self_verify={d12_ms:.2} ms | proof={} B ({:.2} KiB) | peak_total={d12_peak_mib:.2} MiB | peak_delta={d12_delta_mib:.2} MiB",
        proof_bytes.len(),
        proof_bytes.len() as f64 / 1024.0
    );
    assert!(
        d12_delta_mib < 45.0,
        "d=12 E80 proving peak heap delta {d12_delta_mib:.2} MiB exceeded 45 MiB budget"
    );
    assert_eq!(pf[2].as_slice(), &discovered_nf);
    assert_eq!(pf[7].as_slice(), &asset);

    // 5. Verify via WASM C ABI (`pool5_verify_spend`): E80 passes, S128 minimum rejects downgrade!
    let tv = Instant::now();
    let (rc_ok, _) = call_wasm(
        pool5_verify_spend,
        &[
            &[12u8],
            &[SolanaSecurityTier::Everyday80.tag()],
            &[SolanaSecurityTier::Everyday80.tag()],
            &root,
            &scope,
            &pf[2],
            &pf[3],
            &pf[4],
            &pf[5],
            &pf[6],
            &pf[7],
            &pub_out.to_le_bytes(),
            &binding,
            proof_bytes,
        ],
    );
    let d12_verify_ms = tv.elapsed().as_secs_f64() * 1_000.0;
    println!("[DRGPOOL5 d=12 E80] verify_only={d12_verify_ms:.2} ms");
    assert_eq!(rc_ok, 0);

    // 5b. Prove full 11,992-word d=12 DRGPOOL5 spend under Standard128 (`Ext5`, 48 B digests, 307 queries)
    //     and assert peak heap delta stays strictly < 45 MiB even at full 128-bit post-quantum tier!
    let base_s128 = reset_peak();
    let ts128 = Instant::now();
    let (rc_s128, s128_out) = call_wasm(
        pool5_prove_spend,
        &[
            &[12u8],
            &[SolanaSecurityTier::Standard128.tag()],
            &root,
            &scope,
            &asset,
            &in_note.preimage(),
            &[0u8],
            &u64::from(idx0).to_le_bytes(),
            &encode_quad_path(&path0),
            &dummy.note.preimage(),
            &[1u8],
            &0u64.to_le_bytes(),
            &encode_quad_path(&dummy.path),
            &out0.preimage(),
            &out1.preimage(),
            &out2.preimage(),
            &pub_out.to_le_bytes(),
            &[0u8],
            &binding,
            &[0xDF; 32],
        ],
    );
    let d12_s128_ms = ts128.elapsed().as_secs_f64() * 1_000.0;
    let d12_s128_peak_mib = peak_bytes() as f64 / (1024.0 * 1024.0);
    let d12_s128_delta_mib = peak_bytes().saturating_sub(base_s128) as f64 / (1024.0 * 1024.0);
    assert_eq!(
        rc_s128,
        0,
        "pool5_prove_spend d=12 S128 failed: {}",
        String::from_utf8_lossy(&s128_out)
    );
    let s128_pf = unpack_fields(&s128_out);
    println!(
        "[DRGPOOL5 d=12 S128 11,992w] prove+self_verify={d12_s128_ms:.2} ms | proof={} B ({:.2} KiB) | peak_total={d12_s128_peak_mib:.2} MiB | peak_delta={d12_s128_delta_mib:.2} MiB",
        s128_pf[8].len(),
        s128_pf[8].len() as f64 / 1024.0
    );
    assert!(
        d12_s128_delta_mib < 45.0,
        "d=12 S128 proving peak heap delta {d12_s128_delta_mib:.2} MiB exceeded 45 MiB budget"
    );
    let tv_s128 = Instant::now();
    let (rc_s128_ok, _) = call_wasm(
        pool5_verify_spend,
        &[
            &[12u8],
            &[SolanaSecurityTier::Standard128.tag()],
            &[SolanaSecurityTier::Standard128.tag()],
            &root,
            &scope,
            &s128_pf[2],
            &s128_pf[3],
            &s128_pf[4],
            &s128_pf[5],
            &s128_pf[6],
            &s128_pf[7],
            &pub_out.to_le_bytes(),
            &binding,
            &s128_pf[8],
        ],
    );
    let d12_s128_verify_ms = tv_s128.elapsed().as_secs_f64() * 1_000.0;
    println!("[DRGPOOL5 d=12 S128] verify_only={d12_s128_verify_ms:.2} ms");
    assert_eq!(rc_s128_ok, 0);

    let (rc_down, down_msg) = call_wasm(
        pool5_verify_spend,
        &[
            &[12u8],
            &[SolanaSecurityTier::Everyday80.tag()],
            &[SolanaSecurityTier::Standard128.tag()],
            &root,
            &scope,
            &pf[2],
            &pf[3],
            &pf[4],
            &pf[5],
            &pf[6],
            &pf[7],
            &pub_out.to_le_bytes(),
            &binding,
            proof_bytes,
        ],
    );
    assert_eq!(rc_down, 1, "E80 -> S128 downgrade must be rejected: {}", String::from_utf8_lossy(&down_msg));

    // 6. Verify tampered proof byte is rejected.
    let mut bad_proof = proof_bytes.clone();
    let flip_idx = bad_proof.len() - 9;
    bad_proof[flip_idx] ^= 0x01;
    let stmt = dreggference_wire::pool5::Pool5SpendPublic {
        pool_root: root,
        pool_scope: scope,
        nf0: pf[2].as_slice().try_into().unwrap(),
        nf1: pf[3].as_slice().try_into().unwrap(),
        cm_out: [
            pf[4].as_slice().try_into().unwrap(),
            pf[5].as_slice().try_into().unwrap(),
            pf[6].as_slice().try_into().unwrap(),
        ],
        pub_asset: pf[7].as_slice().try_into().unwrap(),
        pub_out,
        binding,
    };
    assert!(
        verify_pool5_proof(
            Pool5DepthMode::ProductionD12,
            &stmt,
            SolanaSecurityTier::Everyday80,
            SolanaSecurityTier::Everyday80,
            &bad_proof,
        )
        .is_err()
    );

    // 7. Clear & zeroize vault via C ABI -> subsequent prove/scan fails locked!
    let (rc_clr, _) = call_wasm(pool5_vault_clear, &[]);
    assert_eq!(rc_clr, 0);
    let (rc_locked, _) = call_wasm(pool5_scan_discovery_memos, &[&scope, &packed_envs]);
    assert!(rc_locked < 0, "scanning a cleared vault must fail closed");
}
