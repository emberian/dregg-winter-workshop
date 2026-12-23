//! The strict monotonic `DRGTAB01` (`dregg-tab`) PayWord tick emitter, rollback-latched `DRGSNAP1`
//! snapshot vault, canonical X.690 DER parser, and unlinkable tab-scoped `DRGDEL02` delegation
//! bundle behind one `prf` output, against independent vectors and falsifiers.

use std::sync::Mutex;

use p256::ecdsa::{Signature as P256Sig, SigningKey as P256SigningKey, signature::hazmat::PrehashSigner};
use panzk_passkey::delegation::{ChannelDelegationScope, DelegationBundle};
use panzk_passkey_wasm::chan::{
    KvPrefixEntry, SNAPSHOT_AAD_DOMAIN, Session, SessionSnapshot, SnapshotLatchAnchor, SteeringVector,
    TAB_TICK_WIRE_BYTES, TAB_TICK_WIRE_MAGIC, TAB_VOUCHER_BINDING_LEN, TabTickFrame,
    TabTickVerifier, delegation_challenge, drgtab_chain_id, hkdf32, verify_tab_voucher,
};
use panzk_passkey_wasm::{
    chan_clear, chan_new, derive_channel_commitment_req, der_signature, pack_delegation_bundle,
    prove, pz_result_len, pz_result_ptr, session_open, session_restore, session_restore_anchored,
    snapshot_latch_anchor, snapshot_open, snapshot_seal, tab_emit_loop, tab_emit_tick, tab_init,
    tab_verify_voucher, verify_delegation_bundle,
};
use sha2::{Digest, Sha256};

static WASM_LOCK: Mutex<()> = Mutex::new(());

fn call_wasm(f: unsafe extern "C" fn(*const u8, usize) -> i32, req: &[u8]) -> (i32, Vec<u8>) {
    // SAFETY: `req` is a valid slice for the duration of the FFI call.
    let rc = unsafe { f(req.as_ptr(), req.len()) };
    let len = pz_result_len();
    let ptr = pz_result_ptr();
    // SAFETY: `pz_result_ptr()..pz_result_ptr() + pz_result_len()` is the result buffer written by `f`.
    let out = if len == 0 { Vec::new() } else { unsafe { std::slice::from_raw_parts(ptr, len) }.to_vec() };
    (rc, out)
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn pack(fields: &[&[u8]]) -> Vec<u8> {
    fields
        .iter()
        .flat_map(|f| (f.len() as u32).to_le_bytes().into_iter().chain(f.iter().copied()))
        .collect()
}

fn unpack(mut bytes: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    while !bytes.is_empty() {
        let len = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
        out.push(&bytes[4..4 + len]);
        bytes = &bytes[4 + len..];
    }
    out
}

fn b64url(bytes: &[u8]) -> String {
    const A: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    let mut out = String::new();
    for c in bytes.chunks(3) {
        let n = c.iter().enumerate().fold(0u32, |a, (i, &b)| a | ((b as u32) << (16 - 8 * i)));
        (0..=c.len()).for_each(|i| out.push(A[((n >> (18 - 6 * i)) & 63) as usize] as char));
    }
    out
}

#[test]
fn hkdf_matches_rfc5869_case_1() {
    let ikm = [0x0bu8; 22];
    let salt = unhex("000102030405060708090a0b0c");
    let info = unhex("f0f1f2f3f4f5f6f7f8f9");
    assert_eq!(
        hkdf32(&salt, &ikm, &info).to_vec(),
        unhex("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf")
    );
}

#[test]
fn drgtab01_payword_ticks_verify_against_dregg_tab_and_reject_tampering() {
    let mut s = Session::new(1, [0x44; 32]).unwrap();
    assert_eq!(s.public().to_vec(), unhex("d759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48"));
    let tab_id = [0xC4; 32];
    let allowance_id = [0xAA; 32];
    let chain_id = drgtab_chain_id(&tab_id, &allowance_id, &s.public(), &[0xBB; 32], &[0xCC; 32]);
    let max_ticks = 20u32;
    let unit_price = 500u64;
    let pay_root = s.init_tab(tab_id, allowance_id, chain_id, max_ticks, unit_price).unwrap();
    // Idempotent re-init returns the exact same pay_root; conflicting terms are refused.
    assert_eq!(s.init_tab(tab_id, allowance_id, chain_id, max_ticks, unit_price).unwrap(), pay_root);
    assert!(s.init_tab(tab_id, allowance_id, chain_id, max_ticks + 1, unit_price).is_err());

    let frame = s.emit_tab_tick(&tab_id, 1).unwrap();
    let wire = frame.to_wire_bytes();
    assert_eq!(wire.len(), TAB_TICK_WIRE_BYTES);
    assert_eq!(&wire[..8], &TAB_TICK_WIRE_MAGIC);

    // Direct verification against `dregg-tab` TabTickVerifier and stateless `verify_tab_voucher`!
    let mut verifier = TabTickVerifier::new(tab_id, allowance_id, chain_id, pay_root, max_ticks, unit_price, 16).unwrap();
    assert_eq!(verifier.verify_wire_tick(&wire).unwrap(), 1);
    assert_eq!(verifier.accrued_payout().unwrap(), 500);
    verify_tab_voucher(&chain_id, &pay_root, max_ticks, &wire).unwrap();

    // Tampered preimage, wrong domain magic, or wrong length must be rejected!
    let mut bad_preimage = wire;
    bad_preimage[90] ^= 1;
    assert!(verify_tab_voucher(&chain_id, &pay_root, max_ticks, &bad_preimage).is_err());

    // `DRGCHN01` is the magic of another protocol (the Solana inference channel), not of a tick.
    let mut wrong_magic = wire;
    wrong_magic[..8].copy_from_slice(b"DRGCHN01");
    assert!(verify_tab_voucher(&chain_id, &pay_root, max_ticks, &wrong_magic).is_err());

    let mut wrong_len = wire.to_vec();
    wrong_len.push(0);
    assert!(verify_tab_voucher(&chain_id, &pay_root, max_ticks, &wrong_len).is_err());
}

#[test]
fn der_signature_enforces_strict_x690_canonicality() {
    let mut r32 = [0u8; 32];
    r32[31] = 1;
    let mut s32 = [0xAAu8; 32];
    s32[0] = 0x80;
    let mut good = vec![0x30, 3 + 35, 0x02, 0x01, 0x01, 0x02, 0x21, 0x00];
    good.extend_from_slice(&s32);
    assert_eq!(der_signature(&good).unwrap(), (r32, s32));

    let overlong_int = [0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01];
    assert!(der_signature(&overlong_int).is_err());

    let zero_r = [0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x01];
    assert!(der_signature(&zero_r).is_err());

    let non_minimal_len = [0x30, 0x81, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01];
    assert!(der_signature(&non_minimal_len).is_err());
}

#[test]
fn delegation_challenge_is_the_documented_scoped_hash() {
    let pk = [9u8; 32];
    let scope = ChannelDelegationScope {
        channel_id: [0xC4; 32],
        spend_cap: 50_000,
        expiry_epoch: 12,
    };
    let mut h = Sha256::new();
    h.update(b"DRGCHN/PASSKEY-DELEGATE/v2");
    h.update(pk);
    h.update(7u64.to_le_bytes());
    h.update(scope.channel_id);
    h.update(scope.spend_cap.to_le_bytes());
    h.update(scope.expiry_epoch.to_le_bytes());
    assert_eq!(delegation_challenge(&pk, 7, &scope).to_vec(), h.finalize().to_vec());
    assert_ne!(delegation_challenge(&pk, 7, &scope), delegation_challenge(&pk, 8, &scope));
    assert_ne!(
        delegation_challenge(&pk, 7, &scope),
        delegation_challenge(&pk, 7, &ChannelDelegationScope { channel_id: [0xC5; 32], ..scope })
    );
    assert_ne!(
        delegation_challenge(&pk, 7, &scope),
        delegation_challenge(&pk, 7, &ChannelDelegationScope { spend_cap: 50_001, ..scope })
    );
    assert_ne!(
        delegation_challenge(&pk, 7, &scope),
        delegation_challenge(&pk, 7, &ChannelDelegationScope { expiry_epoch: 13, ..scope })
    );
}

/// The all-zero seed has a channel key anyone can compute; a session is not built on it.
#[test]
fn an_all_zero_channel_seed_is_refused() {
    assert!(Session::new(1, [0u8; 32]).is_err());
    let _guard = WASM_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let (rc, why) = call_wasm(chan_new, &pack(&[&1u64.to_le_bytes(), &[0u8; 32]]));
    assert!(rc < 0, "{rc}");
    assert!(String::from_utf8_lossy(&why).contains("all zero"));
    let mut one_bit = [0u8; 32];
    one_bit[31] = 1;
    assert!(Session::new(1, one_bit).is_ok());
}

/// `vault_seal` used to run under the key that seals `DRGSNAP1` snapshots, with a caller-chosen
/// AAD, so it would mint a blob `snapshot_open` accepted as the next revision. It now refuses
/// the snapshot AAD domain, and its key is not the snapshot key even for an AAD that slips by.
#[test]
fn vault_seal_cannot_forge_a_drgsnap1_snapshot() {
    let prf = [0x5A; 32];
    let mut s = Session::new(3, [0x11; 32]).unwrap();
    s.open(&prf, [7; 12]);
    let genuine = s.snapshot_seal([8; 12], None, vec![], "rev 1".into()).unwrap();

    let mut snapshot_aad = SNAPSHOT_AAD_DOMAIN.to_vec();
    snapshot_aad.extend_from_slice(&3u64.to_le_bytes());
    snapshot_aad.extend_from_slice(&s.public());
    assert!(s.vault_seal([9; 12], &snapshot_aad, b"forged snapshot").is_err());
    assert!(s.vault_seal([9; 12], SNAPSHOT_AAD_DOMAIN, b"forged snapshot").is_err());
    // Nor does the generic vault open a genuine snapshot under the snapshot AAD.
    assert!(s.vault_open(&snapshot_aad, &genuine).is_none());

    // A generic blob, whatever its AAD, is not a snapshot: it is sealed under another key.
    let generic = s.vault_seal([9; 12], b"episode:1", b"forged snapshot").unwrap();
    assert!(s.snapshot_open(&generic).is_err());
    assert_eq!(s.revision(), 1);
    assert!(s.snapshot_open(&genuine).is_ok());
}

/// A host that repeats its nonce no longer repeats the AES-GCM nonce: the nonce in the blob
/// depends on the plaintext and the AAD too.
#[test]
fn a_repeated_host_nonce_does_not_repeat_the_gcm_nonce() {
    let prf = [0x5A; 32];
    let mut s = Session::new(3, [0x11; 32]).unwrap();
    s.open(&prf, [7; 12]);
    let host_nonce = [1u8; 12];
    let a = s.vault_seal(host_nonce, b"episode", b"first secret plaintext").unwrap();
    let b = s.vault_seal(host_nonce, b"episode", b"other secret plaintext").unwrap();
    let c = s.vault_seal(host_nonce, b"episodf", b"first secret plaintext").unwrap();
    assert_ne!(a[..12], b[..12]);
    assert_ne!(a[..12], c[..12]);
    assert_ne!(a[..12], host_nonce);
    // Same nonce, AAD and plaintext is the same blob (the SNAP2 retry depends on this).
    assert_eq!(a, s.vault_seal(host_nonce, b"episode", b"first secret plaintext").unwrap());
    assert_eq!(s.vault_open(b"episode", &b).unwrap(), b"other secret plaintext");

    // Snapshots: two revisions sealed with one host nonce carry different GCM nonces.
    let snap_1 = s.snapshot_seal(host_nonce, None, vec![], "rev 1".into()).unwrap();
    let snap_2 = s.snapshot_seal(host_nonce, None, vec![], "rev 2".into()).unwrap();
    assert_ne!(snap_1[..12], snap_2[..12]);

    // The wrapped channel key: two sessions under one prf and one host nonce.
    let mut t = Session::new(3, [0x12; 32]).unwrap();
    let wrapped_s = s.open(&prf, [7; 12]);
    let wrapped_t = t.open(&prf, [7; 12]);
    assert_ne!(wrapped_s[..12], wrapped_t[..12]);
    assert!(Session::restore_genesis(&prf, 3, &t.public(), &wrapped_t).is_some());
}

#[test]
fn one_prf_opens_the_vault_and_recovers_the_channel_key() {
    let prf = [0x5A; 32];
    let mut s = Session::new(3, [0x11; 32]).unwrap();
    assert!(s.vault_seal([0; 12], b"", b"x").is_err(), "locked before the tap");
    let wrapped = s.open(&prf, [7; 12]);
    assert_eq!(wrapped.len(), 12 + 32 + 16);

    let blob = s.vault_seal([1; 12], b"episode:1", b"user prefers short answers").unwrap();
    assert_eq!(s.vault_open(b"episode:1", &blob).unwrap(), b"user prefers short answers");
    assert!(s.vault_open(b"episode:2", &blob).is_none(), "aad is authenticated");
    let mut flipped = blob.clone();
    *flipped.last_mut().unwrap() ^= 1;
    assert!(s.vault_open(b"episode:1", &flipped).is_none());

    let again = Session::restore_genesis(&prf, 3, &s.public(), &wrapped).unwrap();
    assert_eq!(again.public(), s.public());
    assert_eq!(again.vault_open(b"episode:1", &blob).unwrap(), b"user prefers short answers");
    assert!(Session::restore_genesis(&[0x5B; 32], 3, &s.public(), &wrapped).is_none());
    assert!(Session::restore_genesis(&prf, 4, &s.public(), &wrapped).is_none());
    assert!(Session::restore_genesis(&prf, 3, &[0; 32], &wrapped).is_none());
}

#[test]
fn structured_snapshot_and_belt_latch_reject_rollback_and_equivocation() {
    let prf = [0x6B; 32];
    let epoch = 9u64;
    let tab_a = [0xD1; 32];
    let tab_b = [0xD2; 32];
    let allow_a = [0xA5; 32];
    let allow_b = [0xB6; 32];
    let chain_a = drgtab_chain_id(&tab_a, &allow_a, &[0x11; 32], &[0x22; 32], &[0x33; 32]);
    let chain_b = drgtab_chain_id(&tab_b, &allow_b, &[0x11; 32], &[0x22; 32], &[0x33; 32]);

    // Device 1: open session, init tabs, emit 2 ticks -> seal rev 1 -> advance to tick 3 -> seal rev 2.
    let mut dev1 = Session::new(epoch, [0x22; 32]).unwrap();
    let pk_chan = dev1.public();
    let wrapped = dev1.open(&prf, [3; 12]);

    let root_a = dev1.init_tab(tab_a, allow_a, chain_a, 100, 2_500).unwrap();
    let root_b = dev1.init_tab(tab_b, allow_b, chain_b, 100, 100).unwrap();

    assert!(dev1.emit_tab_tick(&tab_a, 0).is_err());
    assert!(dev1.emit_tab_tick(&[0; 32], 1).is_err());
    dev1.emit_tab_tick(&tab_a, 1).unwrap();
    dev1.emit_tab_tick(&tab_a, 2).unwrap();
    let snap_rev1 = dev1.snapshot_seal([8; 12], None, vec![], "checkpoint rev 1".into()).unwrap();
    let anchor_rev1 = dev1.latch_anchor().expect("committed high-water anchor at rev 1");

    // Switching to another tab must NOT wipe `tab_a`'s monotonic checkpoint!
    let other_f1 = dev1.emit_tab_tick(&tab_b, 1).unwrap();
    assert!(dev1.emit_tab_tick(&tab_a, 2).is_err());

    let f3 = dev1.emit_tab_tick(&tab_a, 3).unwrap();

    // Anti-rollback checks on Device 1:
    assert!(dev1.emit_tab_tick(&tab_a, 3).is_err());
    assert!(dev1.emit_tab_tick(&tab_a, 2).is_err());

    let pfx_bytes = b"system: dark-pouw concise reasoning\nuser: derive circle-fft";
    let pfx_hmac = dev1.kv_prefix_tag(pfx_bytes).unwrap();
    let mut other_prf_sess = Session::new(epoch, [0x22; 32]).unwrap();
    other_prf_sess.open(&[0x6C; 32], [3; 12]);
    assert_ne!(pfx_hmac, other_prf_sess.kv_prefix_tag(pfx_bytes).unwrap());

    let steering = SteeringVector {
        layer_idx: 16,
        scale_milli: 1250,
        label: "concise-proof-engineer-v1".into(),
        coords_q7: vec![256, -128, 64, 512, -384, 96, 0, -16],
    };
    let kv_entry = KvPrefixEntry {
        prefix_hmac: pfx_hmac,
        model_id: 1,
        token_count: 1024,
        kv_commitment: [0xEE; 32],
    };

    // Build an equivocating fork at the exact same `(epoch, rev=2, ticks=4, cum_fee=7600)` from a
    // sibling session that saw rev 1 + identical tab advances with a different note!
    let mut fork = Session::restore_at_least(&prf, epoch, &pk_chan, &wrapped, anchor_rev1).unwrap();
    fork.snapshot_open(&snap_rev1).unwrap();
    fork.init_tab(tab_b, allow_b, chain_b, 100, 100).unwrap();
    fork.emit_tab_tick(&tab_b, 1).unwrap();
    fork.emit_tab_tick(&tab_a, 3).unwrap();
    let equivocating_rev2 = fork
        .snapshot_seal([10; 12], None, vec![], "equivocating rev 2 fork".into())
        .unwrap();

    let snap_rev2 = dev1
        .snapshot_seal([9; 12], Some(steering.clone()), vec![kv_entry], "checkpoint after prompt #3".into())
        .unwrap();
    let anchor_rev2 = dev1.latch_anchor().expect("committed high-water anchor at rev 2");
    assert_eq!(anchor_rev2.epoch, epoch);
    assert_eq!(anchor_rev2.revision, 2);
    assert_eq!(anchor_rev2.checkpoint_seq, 4);
    assert_eq!(anchor_rev2.checkpoint_cum_fee, 7_600);
    drop(dev1);

    // Ciphertext leaks neither steering label nor prompt prefix.
    assert!(!snap_rev2.windows(b"concise-proof".len()).any(|w| w == b"concise-proof"));

    // Epoch rollback against committed anchor_rev2 is refused immediately.
    assert!(Session::restore_at_least(&prf, epoch - 1, &pk_chan, &wrapped, anchor_rev2).is_err());

    // Device 2: restore pinned to `anchor_rev2`.
    let mut dev2 = Session::restore_at_least(&prf, epoch, &pk_chan, &wrapped, anchor_rev2).unwrap();
    assert!(dev2.is_awaiting_anchor_sync());

    // While awaiting anchor sync, emitting ticks or sealing is unconditionally refused!
    assert!(dev2.emit_tab_tick(&tab_a, 4).is_err());
    assert!(dev2.snapshot_seal([11; 12], None, vec![], "bypass".into()).is_err());

    // Stale storage feeding rev 1 as the VERY FIRST snapshot after restore is REJECTED!
    let err_stale = dev2.snapshot_open(&snap_rev1).unwrap_err();
    assert!(err_stale.contains("stale DRGSNAP1 snapshot revision"), "{err_stale}");

    // Equivocating rev 2 blob with different contents/digest (mismatched anchor tag) is REJECTED!
    let err_equiv = dev2.snapshot_open(&equivocating_rev2).unwrap_err();
    assert!(err_equiv.contains("equivocating DRGSNAP1 snapshot"), "{err_equiv}");

    // Opening the genuine rev 2 blob succeeds, clears the latch lock, and restores ALL tabs + PayWord payers!
    let snap = dev2.snapshot_open(&snap_rev2).unwrap();
    assert!(!dev2.is_awaiting_anchor_sync());
    assert_eq!(snap.epoch, epoch);
    assert_eq!(snap.revision, 2);
    assert_eq!(snap.active_channel, Some(tab_a));
    assert_eq!(snap.checkpoints.len(), 2);
    assert_eq!(snap.steering.as_ref(), Some(&steering));
    assert_eq!(snap.kv_entries, vec![kv_entry]);
    assert_eq!(dev2.kv_prefix_tag(pfx_bytes).unwrap(), snap.kv_entries[0].prefix_hmac);

    let cp = *snap.checkpoint().expect("recovered active checkpoint");
    assert_eq!(cp.tab_id, tab_a);
    assert_eq!(cp.pay_root, root_a);
    assert_eq!(cp.tick, 3);
    assert_eq!(cp.cum_fee(), Some(7_500));
    assert_eq!(cp.preimage, f3.preimage);

    let other_cp = *snap.tab_checkpoint(&tab_b).expect("recovered non-active checkpoint");
    assert_eq!(other_cp.tab_id, tab_b);
    assert_eq!(other_cp.pay_root, root_b);
    assert_eq!(other_cp.tick, 1);
    assert_eq!(other_cp.cum_fee(), Some(100));
    assert_eq!(other_cp.preimage, other_f1.preimage);

    // Even after opening rev 2, rev 1 cannot be re-opened on the live session.
    assert!(dev2.snapshot_open(&snap_rev1).is_err());

    // Non-active tab `tab_b` ALSO rejects rollback after restore!
    assert!(dev2.emit_tab_tick(&tab_b, 1).is_err());

    // Device 2 refuses replaying tick <= 3, and seamlessly advances to tick = 4!
    assert!(dev2.emit_tab_tick(&tab_a, 3).is_err());
    let f4 = dev2.emit_tab_tick(&tab_a, 4).unwrap();
    verify_tab_voucher(&chain_a, &root_a, 100, &f4.to_wire_bytes()).unwrap();

    // Tampered snapshot blob, rev 0, and unsupported version are rejected.
    let mut tampered = snap_rev2.clone();
    *tampered.last_mut().unwrap() ^= 1;
    assert!(dev2.snapshot_open(&tampered).is_err());

    let mut raw_snap = snap.encode().unwrap();
    raw_snap[8] = 2; // unsupported version
    assert!(SessionSnapshot::decode(&raw_snap).is_err());

    let mut zero_rev = snap.encode().unwrap();
    zero_rev[17..25].copy_from_slice(&0u64.to_le_bytes());
    assert!(SessionSnapshot::decode(&zero_rev).is_err());
}

#[test]
fn wasm_entrypoints_enforce_monotonic_policy_and_snapshot_rollback_latch() {
    let _guard = WASM_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let _ = call_wasm(chan_clear, &[]);

    let epoch = 17u64;
    let prf = [0x4Du8; 32];
    let tab_a = [0xE1u8; 32];
    let tab_b = [0xE2u8; 32];
    let allow_a = [0xA1u8; 32];
    let allow_b = [0xA2u8; 32];
    let chain_a = drgtab_chain_id(&tab_a, &allow_a, &[0x11; 32], &[0x22; 32], &[0x33; 32]);
    let chain_b = drgtab_chain_id(&tab_b, &allow_b, &[0x11; 32], &[0x22; 32], &[0x33; 32]);

    let (rc, pk_vec) = call_wasm(chan_new, &pack(&[&epoch.to_le_bytes(), &[0x55u8; 32]]));
    assert_eq!(rc, 0);
    let pk: [u8; 32] = pk_vec.try_into().unwrap();
    let (rc, wrapped) = call_wasm(session_open, &pack(&[&prf, &[1u8; 12]]));
    assert_eq!(rc, 0);

    // Initialize both DRGTAB01 tabs inside WASM linear memory!
    let (rc, root_a_vec) = call_wasm(
        tab_init,
        &pack(&[&tab_a, &allow_a, &chain_a, &100u32.to_le_bytes(), &500u64.to_le_bytes()]),
    );
    assert_eq!(rc, 0);
    let root_a: [u8; 32] = root_a_vec.try_into().unwrap();
    let (rc, root_b_vec) = call_wasm(
        tab_init,
        &pack(&[&tab_b, &allow_b, &chain_b, &100u32.to_le_bytes(), &100u64.to_le_bytes()]),
    );
    assert_eq!(rc, 0);
    let root_b: [u8; 32] = root_b_vec.try_into().unwrap();

    // 1. `tab_emit_tick` enforces strict monotonic policy & produces verifiable DTIK0001 frames!
    let emit_req = |tab: &[u8; 32], tick: u32| pack(&[tab, &tick.to_le_bytes()]);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_a, 0)).0, 1, "tick=0 must fail");
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&[0; 32], 1)).0, 1, "zero tab must fail");
    let (rc, f1_wire) = call_wasm(tab_emit_tick, &emit_req(&tab_a, 1));
    assert_eq!(rc, 0);
    assert_eq!(f1_wire.len(), TAB_TICK_WIRE_BYTES);
    assert_eq!(
        call_wasm(tab_verify_voucher, &pack(&[&chain_a, &root_a, &100u32.to_le_bytes(), &f1_wire])).0,
        0
    );
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_a, 1)).0, 1, "replay tick must fail");
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_a, 2)).0, 0);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_a, 2)).0, 1, "duplicate tick must fail");

    // 2. `tab_emit_loop` enforces strict monotonic policy!
    assert_eq!(call_wasm(tab_emit_loop, &pack(&[&tab_b, &0u32.to_le_bytes()])).0, 1, "count=0 must fail");
    assert_eq!(call_wasm(tab_emit_loop, &pack(&[&tab_a, &3u32.to_le_bytes()])).0, 1, "tab_emit_loop cannot roll back tab_a to tick=1");
    let (rc, loop_last) = call_wasm(tab_emit_loop, &pack(&[&tab_b, &4u32.to_le_bytes()]));
    assert_eq!(rc, 0);
    assert_eq!(TabTickFrame::from_wire_bytes(&loop_last).unwrap().tick, 4);
    assert_eq!(
        call_wasm(tab_verify_voucher, &pack(&[&chain_b, &root_b, &100u32.to_le_bytes(), &loop_last])).0,
        0
    );
    assert_eq!(call_wasm(tab_emit_loop, &pack(&[&tab_b, &4u32.to_le_bytes()])).0, 1, "second tab_emit_loop on tab_b must fail");
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_b, 4)).0, 1, "tab_emit_tick cannot roll back tab_b after loop");
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_b, 5)).0, 0);

    // 3. `DRGSNAP1` WASM rollback latch persists across `chan_clear` + `session_restore` and `session_restore_anchored`!
    let seal_req = |nonce: [u8; 12], note: &[u8]| {
        pack(&[&nonce, &[0], &0u16.to_le_bytes(), &0i32.to_le_bytes(), &[], &[], &[], note])
    };
    let (rc, blob_rev1) = call_wasm(snapshot_seal, &seal_req([2; 12], b"rev1"));
    assert_eq!(rc, 0);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_b, 6)).0, 0);
    let (rc, blob_rev2) = call_wasm(snapshot_seal, &seal_req([3; 12], b"rev2"));
    assert_eq!(rc, 0);
    let (rc, anchor_bytes) = call_wasm(snapshot_latch_anchor, &[]);
    assert_eq!(rc, 0);
    assert_eq!(anchor_bytes.len(), 64);

    // Clear session and restore via `session_restore`: module-level latch still refuses rev 1!
    assert_eq!(call_wasm(chan_clear, &[]).0, 0);
    assert_eq!(call_wasm(session_restore, &pack(&[&prf, &epoch.to_le_bytes(), &pk, &wrapped])).0, 0);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_b, 7)).0, 1, "emitting blocked before anchored snapshot opens");
    assert_eq!(call_wasm(snapshot_open, &pack(&[&blob_rev1])).0, 1, "stale rev1 rejected on first snapshot_open");
    assert_eq!(call_wasm(snapshot_open, &pack(&[&blob_rev2])).0, 0, "rev2 accepted");

    // Also test explicit `session_restore_anchored` with the 64-byte external anchor!
    assert_eq!(call_wasm(chan_clear, &[]).0, 0);
    assert_eq!(
        call_wasm(
            session_restore_anchored,
            &pack(&[&prf, &epoch.to_le_bytes(), &pk, &wrapped, &anchor_bytes]),
        )
        .0,
        0
    );
    assert_eq!(call_wasm(snapshot_open, &pack(&[&blob_rev1])).0, 1, "stale rev1 rejected under external anchor");
    assert_eq!(call_wasm(snapshot_open, &pack(&[&blob_rev2])).0, 0, "rev2 accepted under external anchor");
    let (rc, f7_wire) = call_wasm(tab_emit_tick, &emit_req(&tab_b, 7));
    assert_eq!(rc, 0);
    assert_eq!(
        call_wasm(tab_verify_voucher, &pack(&[&chain_b, &root_b, &100u32.to_le_bytes(), &f7_wire])).0,
        0
    );
    let _ = call_wasm(chan_clear, &[]);
}

#[test]
fn multi_channel_checkpoints_survive_seal_and_restore_and_block_non_active_rollback() {
    let _guard = WASM_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let _ = call_wasm(chan_clear, &[]);

    let epoch = 19u64;
    let prf = [0x71u8; 32];
    let tab_a = [0xA1u8; 32];
    let tab_b = [0xB2u8; 32];
    let tab_c = [0xC3u8; 32];
    let chain_a = drgtab_chain_id(&tab_a, &[0x11; 32], &[0x21; 32], &[0x31; 32], &[0x41; 32]);
    let chain_b = drgtab_chain_id(&tab_b, &[0x12; 32], &[0x22; 32], &[0x32; 32], &[0x42; 32]);
    let chain_c = drgtab_chain_id(&tab_c, &[0x13; 32], &[0x23; 32], &[0x33; 32], &[0x43; 32]);

    let mut s1 = Session::new(epoch, [0x61u8; 32]).unwrap();
    let pk = s1.public();
    let wrapped = s1.open(&prf, [4u8; 12]);

    s1.init_tab(tab_a, [0x11; 32], chain_a, 100, 300).unwrap();
    s1.init_tab(tab_b, [0x12; 32], chain_b, 100, 500).unwrap();
    s1.init_tab(tab_c, [0x13; 32], chain_c, 100, 200).unwrap();

    // Advance three distinct tabs; `tab_c` is emitted last so `tab_a` and `tab_b` are non-active.
    s1.emit_tab_tick(&tab_a, 1).unwrap();
    let fa3 = s1.emit_tab_tick(&tab_a, 3).unwrap();
    s1.emit_tab_tick(&tab_b, 2).unwrap();
    let fb5 = s1.emit_tab_tick(&tab_b, 5).unwrap();
    let fc2 = s1.emit_tab_tick(&tab_c, 2).unwrap();
    assert_eq!(s1.active_channel(), Some(tab_c));
    assert_eq!(s1.checkpoints().len(), 3);

    let blob = s1.snapshot_seal([5u8; 12], None, vec![], "three-tab snapshot".into()).unwrap();
    let anchor = s1.latch_anchor().unwrap();
    assert_eq!(anchor.checkpoint_seq, 3 + 5 + 2);
    assert_eq!(anchor.checkpoint_cum_fee, 900 + 2_500 + 400);

    // 1. Direct Rust `Session::restore_at_least` + `snapshot_open` preserves ALL 3 tabs.
    let mut s2 = Session::restore_at_least(&prf, epoch, &pk, &wrapped, anchor).unwrap();
    let opened = s2.snapshot_open(&blob).unwrap();
    assert_eq!(opened.active_channel, Some(tab_c));
    assert_eq!(opened.checkpoints.len(), 3);
    assert_eq!(s2.active_channel(), Some(tab_c));
    assert_eq!(s2.tab_checkpoint(&tab_a).unwrap().tick, 3);
    assert_eq!(s2.tab_checkpoint(&tab_a).unwrap().cum_fee(), Some(900));
    assert_eq!(s2.tab_checkpoint(&tab_a).unwrap().preimage, fa3.preimage);
    assert_eq!(s2.tab_checkpoint(&tab_b).unwrap().tick, 5);
    assert_eq!(s2.tab_checkpoint(&tab_b).unwrap().cum_fee(), Some(2_500));
    assert_eq!(s2.tab_checkpoint(&tab_b).unwrap().preimage, fb5.preimage);
    assert_eq!(s2.tab_checkpoint(&tab_c).unwrap().tick, 2);
    assert_eq!(s2.tab_checkpoint(&tab_c).unwrap().cum_fee(), Some(400));
    assert_eq!(s2.tab_checkpoint(&tab_c).unwrap().preimage, fc2.preimage);

    // Non-active tabs `tab_a` and `tab_b` reject tick rollback!
    assert!(s2.emit_tab_tick(&tab_a, 3).is_err());
    assert!(s2.emit_tab_tick(&tab_b, 5).is_err());
    assert!(s2.emit_tab_tick(&tab_c, 2).is_err());
    assert!(s2.emit_tab_tick(&tab_a, 4).is_ok());
    assert!(s2.emit_tab_tick(&tab_b, 6).is_ok());

    // 2. WASM C-ABI `session_restore_anchored` + `snapshot_open` also restores all 3 tabs and
    //    blocks non-active tab rollback across `tab_emit_tick` and `tab_emit_loop`.
    let anchor_bytes = anchor.encode();
    assert_eq!(
        call_wasm(
            session_restore_anchored,
            &pack(&[&prf, &epoch.to_le_bytes(), &pk, &wrapped, &anchor_bytes]),
        )
        .0,
        0
    );
    assert_eq!(call_wasm(snapshot_open, &pack(&[&blob])).0, 0);

    let emit_req = |tab: &[u8; 32], tick: u32| pack(&[tab, &tick.to_le_bytes()]);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_a, 3)).0, 1, "non-active tab_a tick=3 rollback must fail");
    assert_eq!(call_wasm(tab_emit_loop, &pack(&[&tab_b, &5u32.to_le_bytes()])).0, 1, "non-active tab_b loop rollback must fail");
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_b, 5)).0, 1, "non-active tab_b tick=5 rollback must fail");
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_a, 4)).0, 0);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_b, 6)).0, 0);
    let _ = call_wasm(chan_clear, &[]);
}

#[test]
fn fresh_wasm_reload_rejects_unanchored_restore_of_stale_revision_2_over_revision_5() {
    let _guard = WASM_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let _ = call_wasm(chan_clear, &[]);

    // Pre-reload browser session seals snapshots up to revision = 5. Because this session runs in
    // its own instance, the WASM module's static `SNAPSHOT_LATCHES` holds ZERO entry for `pk`,
    // matching a fresh WebAssembly instantiation after a page reload!
    let epoch = 23u64;
    let prf = [0x83u8; 32];
    let tab_primary = [0xF1u8; 32];
    let tab_secondary = [0xF2u8; 32];
    let chain_p = drgtab_chain_id(&tab_primary, &[0x11; 32], &[0x21; 32], &[0x31; 32], &[0x41; 32]);
    let chain_s = drgtab_chain_id(&tab_secondary, &[0x12; 32], &[0x22; 32], &[0x32; 32], &[0x42; 32]);

    let mut pre_reload = Session::new(epoch, [0x77u8; 32]).unwrap();
    let pk = pre_reload.public();
    let wrapped = pre_reload.open(&prf, [6u8; 12]);
    pre_reload.init_tab(tab_primary, [0x11; 32], chain_p, 100, 700).unwrap();
    pre_reload.init_tab(tab_secondary, [0x12; 32], chain_s, 100, 600).unwrap();

    pre_reload.emit_tab_tick(&tab_primary, 1).unwrap();
    let blob_rev1 = pre_reload.snapshot_seal([10u8; 12], None, vec![], "rev1".into()).unwrap();

    pre_reload.emit_tab_tick(&tab_secondary, 2).unwrap();
    let blob_rev2 = pre_reload.snapshot_seal([11u8; 12], None, vec![], "rev2".into()).unwrap();

    pre_reload.emit_tab_tick(&tab_primary, 3).unwrap();
    let _blob_rev3 = pre_reload.snapshot_seal([12u8; 12], None, vec![], "rev3".into()).unwrap();

    pre_reload.emit_tab_tick(&tab_secondary, 4).unwrap();
    let _blob_rev4 = pre_reload.snapshot_seal([13u8; 12], None, vec![], "rev4".into()).unwrap();

    pre_reload.emit_tab_tick(&tab_primary, 5).unwrap();
    let blob_rev5 = pre_reload.snapshot_seal([14u8; 12], None, vec![], "rev5".into()).unwrap();
    let anchor_rev5 = pre_reload.latch_anchor().expect("rev 5 anchor");
    assert_eq!(anchor_rev5.revision, 5);
    drop(pre_reload);

    // 1. Fresh WASM reload: unanchored `session_restore` MUST NOT silently fall back to an
    //    unanchored session when `SNAPSHOT_LATCHES` is empty!
    let (rc_unanchored, why_unanchored) =
        call_wasm(session_restore, &pack(&[&prf, &epoch.to_le_bytes(), &pk, &wrapped]));
    assert_eq!(rc_unanchored, 1, "unanchored session_restore after reload must fail closed");
    let why_str = String::from_utf8_lossy(&why_unanchored);
    assert!(why_str.contains("session_restore_anchored"), "{why_str}");

    // 2. Direct Rust `Session::restore_genesis` MUST ALSO refuse opening `revision = 2` (even if
    //    `revision = 1` is opened first)!
    let mut genesis = Session::restore_genesis(&prf, epoch, &pk, &wrapped).unwrap();
    let err_direct_rev2 = genesis.snapshot_open(&blob_rev2).unwrap_err();
    assert!(err_direct_rev2.contains("unanchored genesis restore refuses"), "{err_direct_rev2}");
    genesis.snapshot_open(&blob_rev1).unwrap();
    let err_step_rev2 = genesis.snapshot_open(&blob_rev2).unwrap_err();
    assert!(err_step_rev2.contains("unanchored genesis restore refuses"), "{err_step_rev2}");

    // 3. Forged lower-epoch anchor (`epoch - 1`) cannot bypass `session_restore_anchored` either!
    let fake_prev_epoch_anchor = SnapshotLatchAnchor {
        epoch: epoch - 1,
        revision: 1,
        checkpoint_seq: 0,
        checkpoint_cum_fee: 0,
        tag: [0xAB; 32],
    }
    .encode();
    assert_eq!(
        call_wasm(
            session_restore_anchored,
            &pack(&[&prf, &epoch.to_le_bytes(), &pk, &wrapped, &fake_prev_epoch_anchor]),
        )
        .0,
        1,
        "mismatched-epoch anchor must be rejected"
    );

    // 4. `session_restore_anchored` with `anchor_rev5` succeeds, rejects stale `blob_rev2`, and
    //    accepts `blob_rev5` with both tabs' high-water checkpoints intact!
    let anchor_rev5_bytes = anchor_rev5.encode();
    assert_eq!(
        call_wasm(
            session_restore_anchored,
            &pack(&[&prf, &epoch.to_le_bytes(), &pk, &wrapped, &anchor_rev5_bytes]),
        )
        .0,
        0
    );
    let (rc_stale, why_stale) = call_wasm(snapshot_open, &pack(&[&blob_rev2]));
    assert_eq!(rc_stale, 1, "stale rev 2 must be rejected under rev 5 anchor");
    assert!(
        String::from_utf8_lossy(&why_stale).contains("stale DRGSNAP1 snapshot revision 2"),
        "{}",
        String::from_utf8_lossy(&why_stale)
    );
    assert_eq!(call_wasm(snapshot_open, &pack(&[&blob_rev5])).0, 0, "genuine rev 5 must open");

    let emit_req = |tab: &[u8; 32], tick: u32| pack(&[tab, &tick.to_le_bytes()]);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_primary, 5)).0, 1);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_secondary, 4)).0, 1);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_secondary, 5)).0, 0);
    assert_eq!(call_wasm(tab_emit_tick, &emit_req(&tab_primary, 6)).0, 0);
    let _ = call_wasm(chan_clear, &[]);
}

#[test]
fn unlinkable_drgdel02_bundles_verify_share_zero_commitment_bytes_and_reject_tampering() {
    let p256_sk = P256SigningKey::from_slice(&[7u8; 32]).unwrap();
    let point = p256_sk.verifying_key().to_sec1_point(false);
    let xy: [u8; 64] = point.as_bytes()[1..].try_into().unwrap();
    let root_salt = [0x99u8; 32];
    let rp_id = "localhost";
    let origin = "http://localhost:8080";

    let build_bundle = |seed: [u8; 32], epoch: u64, scope: ChannelDelegationScope, attach_voucher: bool, uv: bool| {
        let mut sess = Session::new(epoch, seed).unwrap();
        sess.open(&[0x77; 32], [5; 12]);
        let pk_chan = sess.public();
        let challenge = sess.challenge(&scope);

        let derived = derive_channel_commitment_req(&pack(&[
            &xy[..32],
            &xy[32..],
            &root_salt,
            &pk_chan,
            &epoch.to_le_bytes(),
            &scope.channel_id,
            &scope.spend_cap.to_le_bytes(),
            &scope.expiry_epoch.to_le_bytes(),
        ]))
        .unwrap();
        let commitment_blind: [u8; 32] = derived[..32].try_into().unwrap();
        let commitment: [u8; 32] = derived[32..64].try_into().unwrap();

        let cdj = format!(
            "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{origin}\",\"crossOrigin\":false}}",
            b64url(&challenge)
        )
        .into_bytes();
        let mut auth_data = Sha256::digest(rp_id).to_vec();
        auth_data.extend_from_slice(&[if uv { 0x05 } else { 0x01 }, 0, 0, 0, 1]);
        let digest = Sha256::digest([auth_data.as_slice(), &Sha256::digest(&cdj)].concat());
        let der_sig: P256Sig = p256_sk.sign_prehash(&digest).unwrap();

        let proof = prove(&pack(&[
            &[0],
            rp_id.as_bytes(),
            origin.as_bytes(),
            &challenge,
            &xy,
            &auth_data,
            &cdj,
            der_sig.to_der().as_bytes(),
            &[seed[0]; 32],
            &commitment_blind,
            &[u8::from(uv)],
            &0u32.to_le_bytes(),
        ]))
        .expect("prove delegation");

        let voucher_binding: Vec<u8> = if attach_voucher {
            let allow_id = [0xCD; 32];
            let chain_id = drgtab_chain_id(&scope.channel_id, &allow_id, &pk_chan, &[0xEF; 32], &[0xEE; 32]);
            // 4 ticks * 2_500 = 10_000 == scope_a.spend_cap
            sess.init_tab(scope.channel_id, allow_id, chain_id, 4, 2_500).unwrap();
            sess.emit_tab_tick(&scope.channel_id, 3).unwrap();
            let vb = sess.current_tab_voucher_binding(&scope.channel_id).unwrap();
            assert_eq!(vb.encode().len(), TAB_VOUCHER_BINDING_LEN);
            vb.encode().to_vec()
        } else {
            Vec::new()
        };

        let raw = pack_delegation_bundle(&pack(&[
            &[0],
            rp_id.as_bytes(),
            origin.as_bytes(),
            &commitment,
            &[u8::from(uv)],
            &0u32.to_le_bytes(),
            &(cdj.len() as u32).to_le_bytes(),
            &pk_chan,
            &epoch.to_le_bytes(),
            &scope.channel_id,
            &scope.spend_cap.to_le_bytes(),
            &scope.expiry_epoch.to_le_bytes(),
            &proof,
            &voucher_binding,
        ]))
        .expect("pack DRGDEL02");
        (raw, commitment_blind, commitment, pk_chan, cdj.len(), proof, voucher_binding)
    };

    let scope_a = ChannelDelegationScope {
        channel_id: [0xAB; 32],
        spend_cap: 10_000,
        expiry_epoch: 50,
    };
    let scope_b = ChannelDelegationScope {
        channel_id: [0xBC; 32],
        spend_cap: 20_000,
        expiry_epoch: 50,
    };

    let (bundle_a, blind_a, commit_a, pk_a, cdj_len_a, proof_a, vb_a) =
        build_bundle([0x33; 32], 42, scope_a, true, true);
    let (bundle_b, blind_b, commit_b, pk_b, _, _, _) =
        build_bundle([0x34; 32], 42, scope_b, false, true);

    assert_eq!(&bundle_a[..8], b"DRGDEL02");
    assert_eq!(&bundle_b[..8], b"DRGDEL02");
    assert!(verify_delegation_bundle(&pack(&[&bundle_a])).unwrap().is_ok());
    assert!(verify_delegation_bundle(&pack(&[&bundle_b])).unwrap().is_ok());

    // A tap without user verification proves a valid statement with `require_uv = false`: the
    // proof itself verifies, and the delegation verifier still refuses it, as the broker does.
    let scope_no_uv = ChannelDelegationScope {
        channel_id: [0xCD; 32],
        spend_cap: 30_000,
        expiry_epoch: 50,
    };
    let (bundle_no_uv, ..) = build_bundle([0x35; 32], 42, scope_no_uv, false, false);
    let parsed_no_uv = DelegationBundle::from_bytes(&bundle_no_uv).unwrap();
    assert!(!parsed_no_uv.require_uv);
    assert!(parsed_no_uv.verify().is_ok(), "the no-UV statement is honestly proven");
    assert_eq!(
        verify_delegation_bundle(&pack(&[&bundle_no_uv])).unwrap(),
        Err("bundle does not require user verification".to_string())
    );
    // A non-canonical stored counter is refused before the proof is looked at.
    let mut parsed = DelegationBundle::from_bytes(&bundle_a).unwrap();
    parsed.stored_sign_count = 1;
    assert_eq!(
        verify_delegation_bundle(&pack(&[&parsed.to_bytes()])).unwrap(),
        Err("bundle stored_sign_count is not the canonical 0".to_string())
    );

    // Unlinkability: two tabs from the SAME TouchID passkey carry completely independent
    // key_commitments and share zero secret bytes on the wire!
    assert_ne!(commit_a, commit_b);
    assert_ne!(blind_a, blind_b);
    assert_ne!(pk_a, pk_b);
    for secret in [&xy[..32], &xy[32..], &blind_a[..], &root_salt[..]] {
        assert!(!bundle_a.windows(secret.len()).any(|w| w == secret));
    }

    // Splicing epoch, channel_id, spend_cap, or expiry_epoch -> rejected!
    let mut parsed = DelegationBundle::from_bytes(&bundle_a).unwrap();
    parsed.epoch = 43;
    assert!(verify_delegation_bundle(&pack(&[&parsed.to_bytes()])).unwrap().is_err());

    let mut parsed = DelegationBundle::from_bytes(&bundle_a).unwrap();
    parsed.scope.spend_cap = 10_001;
    assert!(verify_delegation_bundle(&pack(&[&parsed.to_bytes()])).unwrap().is_err());

    let mut parsed = DelegationBundle::from_bytes(&bundle_a).unwrap();
    parsed.scope.expiry_epoch = 51;
    assert!(verify_delegation_bundle(&pack(&[&parsed.to_bytes()])).unwrap().is_err());

    // Splicing another channel_id (even without voucher) -> rejected!
    let spliced_channel = pack_delegation_bundle(&pack(&[
        &[0],
        rp_id.as_bytes(),
        origin.as_bytes(),
        &commit_a,
        &[1],
        &0u32.to_le_bytes(),
        &(cdj_len_a as u32).to_le_bytes(),
        &pk_a,
        &42u64.to_le_bytes(),
        &scope_b.channel_id,
        &scope_a.spend_cap.to_le_bytes(),
        &scope_a.expiry_epoch.to_le_bytes(),
        &proof_a,
        &[],
    ]))
    .unwrap();
    assert!(verify_delegation_bundle(&pack(&[&spliced_channel])).unwrap().is_err());

    // Tab voucher whose max spend (`max_ticks * unit_price = 10_000`) exceeds `scope.spend_cap` is rejected at pack time!
    let over_cap = pack_delegation_bundle(&pack(&[
        &[0],
        rp_id.as_bytes(),
        origin.as_bytes(),
        &commit_a,
        &[1],
        &0u32.to_le_bytes(),
        &(cdj_len_a as u32).to_le_bytes(),
        &pk_a,
        &42u64.to_le_bytes(),
        &scope_a.channel_id,
        &9_999u64.to_le_bytes(),
        &scope_a.expiry_epoch.to_le_bytes(),
        &proof_a,
        &vb_a,
    ]));
    assert!(over_cap.is_err());

    // Flipping 1 bit in the attached DVCH0001 PayWord preimage -> rejected!
    let mut bad_preimage = bundle_a.clone();
    let preimage_idx = bad_preimage.len() - TAB_VOUCHER_BINDING_LEN + 90;
    bad_preimage[preimage_idx] ^= 1;
    assert!(verify_delegation_bundle(&pack(&[&bad_preimage])).unwrap().is_err());
}

#[test]
fn belt_latch_belt_and_chan_nym_2of3_quorum_block_rollback_and_preserve_idempotent_nonce() {
    use panzk_passkey_wasm::chan::{
        BELT_SEALED_IDLE_LEN, BELT_SEALED_LATCHED_LEN, BELT_WAL_ENVELOPE_MAGIC,
        BeltLatchState, QuorumEnclaveKey, QuorumFloorAttestation, TeeVendor,
        quorum_commit_message, quorum_floor_message, verify_quorum_commit, verify_quorum_floor,
    };
    use panzk_passkey_wasm::{
        belt_export_state, belt_restore_state, pool_chan_nym_for, snap2_begin_attempt,
        snap2_commit_attempt, snap2_mint_commit_challenge, snap2_mint_floor_challenge,
        snap2_pin_enclaves, snap2_sync_superseded_belt, snap2_verify_quorum_floor,
    };

    let prf = [0x9Au8; 32];
    let channel_pda = [0xC1u8; 32];
    let channel_pda_2 = [0xC2u8; 32];

    let mut sess = Session::new(1, [0x41; 32]).unwrap();
    let pk_chan = sess.public();
    let wrapped = sess.open(&prf, [7; 12]);

    // Unlinkable per-channel `chan_nym` differs across channels from the SAME passkey PRF.
    let nym = sess.chan_nym(&channel_pda).unwrap();
    let nym_2 = sess.chan_nym(&channel_pda_2).unwrap();
    assert_ne!(nym, nym_2);

    // 3 distinct TEE vendors (`AMD SEV-SNP`, `Intel TDX`, `AWS Nitro`), each a hybrid Ed448 + ML-DSA-87 enclave.
    let sk_sev = Enclave::new(TeeVendor::AmdSevSnp, 0xA1);
    let sk_tdx = Enclave::new(TeeVendor::IntelTdx, 0xB2);
    let sk_nitro = Enclave::new(TeeVendor::AwsNitro, 0xC3);
    let trusted = [sk_sev.public(), sk_tdx.public(), sk_nitro.public()];
    let sign_floor = |sk: &Enclave,
                      vendor: TeeVendor,
                      chan_nym: [u8; 32],
                      ep: u64,
                      dig: [u8; 32],
                      challenge_nonce: [u8; 32]| {
        let msg = quorum_floor_message(&chan_nym, ep, &dig, &challenge_nonce, vendor);
        sk.attest(vendor, chan_nym, ep, dig, challenge_nonce, &msg)
    };
    let sign_commit = |sk: &Enclave,
                       vendor: TeeVendor,
                       chan_nym: [u8; 32],
                       ep: u64,
                       dig: [u8; 32],
                       challenge_nonce: [u8; 32]| {
        let msg = quorum_commit_message(&chan_nym, ep, &dig, &challenge_nonce, vendor);
        sk.attest(vendor, chan_nym, ep, dig, challenge_nonce, &msg)
    };

    // Hybrid enforcement: a quote whose Ed448 leg or whose ML-DSA-87 leg alone is broken is not
    // counted, and an Ed25519-era 33 B enclave key no longer decodes.
    {
        let hy_nonce = [0xD7u8; 32];
        let good = [
            sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 4, [0x44; 32], hy_nonce),
            sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 4, [0x44; 32], hy_nonce),
        ];
        assert_eq!(verify_quorum_floor(&nym, &hy_nonce, &trusted, &good), Ok(4));
        let mut ed_broken = good.clone();
        ed_broken[0].ed448_signature[3] ^= 1;
        assert!(verify_quorum_floor(&nym, &hy_nonce, &trusted, &ed_broken).is_err(), "Ed448 leg is mandatory");
        let mut ml_broken = good.clone();
        ml_broken[1].mldsa87_signature[100] ^= 1;
        assert!(verify_quorum_floor(&nym, &hy_nonce, &trusted, &ml_broken).is_err(), "ML-DSA-87 leg is mandatory");
        // a quote naming a pinned key id under another vendor class is not counted
        let mut wrong_vendor = good.clone();
        wrong_vendor[0].vendor = TeeVendor::AmdSevSnp;
        assert!(verify_quorum_floor(&nym, &hy_nonce, &trusted, &wrong_vendor).is_err());
        assert!(QuorumEnclaveKey::decode(&[1u8; 33]).is_none());
        let rt = QuorumFloorAttestation::decode(&good[0].encode()).unwrap();
        assert_eq!(rt, good[0]);
        assert_eq!(QuorumEnclaveKey::decode(&trusted[2].encode()).unwrap(), trusted[2]);
        // a small-order Ed448 key (the identity, y = 1) cannot be pinned
        let mut weak = trusted.to_vec();
        weak[0].ed448 = [0u8; 57];
        weak[0].ed448[0] = 1;
        assert!(Session::new(9, [0x42; 32]).unwrap().pin_quorum_enclaves(weak).is_err());
        // Two enclaves of one vendor: {SNP, TDX} could commit and {second TDX, Nitro} answer for the
        // floor without ever having seen it, so neither the pin nor a floor check takes such a set.
        let sk_tdx_2 = Enclave::new(TeeVendor::IntelTdx, 0xE2);
        let mut two_tdx = trusted.to_vec();
        two_tdx.push(sk_tdx_2.public());
        let split = [
            sign_floor(&sk_tdx_2, TeeVendor::IntelTdx, nym, 0, [0x44; 32], hy_nonce),
            sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 0, [0x44; 32], hy_nonce),
        ];
        assert!(verify_quorum_floor(&nym, &hy_nonce, &two_tdx, &split).is_err());
        assert!(Session::new(9, [0x42; 32]).unwrap().pin_quorum_enclaves(two_tdx).is_err());
    }

    // Pin trusted enclaves on session once; swapping enclaves mid-session MUST fail (B-P1-5)!
    assert!(
        sess.begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &[], 8, [0x71; 32],
        )
        .unwrap_err()
        .contains("not pinned")
    );
    sess.pin_quorum_enclaves(trusted.to_vec()).unwrap();
    // Idempotent re-pin succeeds; swapping to a rogue enclave set fails!
    sess.pin_quorum_enclaves(trusted.to_vec()).unwrap();
    let rogue_sk = Enclave::new(TeeVendor::AmdSevSnp, 0xEE);
    let rogue_trusted = vec![rogue_sk.public(), trusted[1].clone()];
    assert!(sess.pin_quorum_enclaves(rogue_trusted).is_err());

    // Initial sealed DRGBLT2 state is exact 117 B idle (NOT raw unkeyed 49 B QSAGBLT1)!
    let idle0 = sess.belt_state_bytes(&channel_pda).unwrap();
    assert_eq!(idle0.len(), BELT_SEALED_IDLE_LEN);
    assert_eq!(&idle0[..8], BELT_WAL_ENVELOPE_MAGIC);
    // Raw unkeyed 49 B QSAGBLT1 bytes MUST be rejected by restore_belt_state (A-P0-2 / B-P1-6)!
    let raw_unkeyed = BeltLatchState::new_empty().to_bytes();
    assert!(
        sess.restore_belt_state(&channel_pda, &raw_unkeyed).is_err(),
        "raw unkeyed QSAGBLT1 must never be trusted from IndexedDB"
    );
    // Cross-channel DRGBLT2 swap MUST fail!
    assert!(sess.restore_belt_state(&channel_pda_2, &idle0).is_err());

    // 0. Hostile A-P0-3 regression: `seen_keys` poisoning attack!
    //    Prepend garbage-sig quote claiming honest Intel TDX (epoch 0), followed by honest Intel TDX
    //    valid epoch 10 quote, lagging AMD SEV-SNP valid epoch 9 quote, and lying AWS Nitro epoch 0.
    //    Honest Intel TDX's valid epoch 10 quote MUST still win (`Ok(10)`, NOT `Ok(9)`)!
    let poison_nonce = [0xD1u8; 32];
    let mut junk_tdx = sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 0, [0x00; 32], poison_nonce);
    junk_tdx.ed448_signature[0] ^= 0xFF; // garbage Ed448 leg
    let poisoned_floor_quotes = [
        junk_tdx,
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 10, [0xAA; 32], poison_nonce),
        sign_floor(&sk_sev, TeeVendor::AmdSevSnp, nym, 9, [0x99; 32], poison_nonce),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 0, [0x00; 32], poison_nonce),
    ];
    assert_eq!(
        verify_quorum_floor(&nym, &poison_nonce, &trusted, &poisoned_floor_quotes),
        Ok(10),
        "garbage-sig quote for honest Enclave A must NOT poison seen_keys"
    );
    // Same seen_keys poisoning resistance on `verify_quorum_commit`:
    let mut junk_commit_tdx = sign_commit(&sk_tdx, TeeVendor::IntelTdx, nym, 10, [0xAA; 32], poison_nonce);
    junk_commit_tdx.mldsa87_signature[17] ^= 0x80; // garbage ML-DSA-87 leg
    let poisoned_commit_quotes = [
        junk_commit_tdx,
        sign_commit(&sk_tdx, TeeVendor::IntelTdx, nym, 10, [0xAA; 32], poison_nonce),
        sign_commit(&sk_nitro, TeeVendor::AwsNitro, nym, 10, [0xAA; 32], poison_nonce),
    ];
    assert!(verify_quorum_commit(&nym, 10, &[0xAA; 32], &poison_nonce, &trusted, &poisoned_commit_quotes).is_ok());

    // Domain separation (A-P0-3 / B-P1-5): FLOOR quote cannot verify as COMMIT quote, and vice versa!
    let floor_as_commit = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 10, [0xAA; 32], poison_nonce),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 10, [0xAA; 32], poison_nonce),
    ];
    assert!(
        verify_quorum_commit(&nym, 10, &[0xAA; 32], &poison_nonce, &trusted, &floor_as_commit).is_err(),
        "DRGSNAP2/FLOOR/v1 quotes must NEVER pass verify_quorum_commit"
    );
    assert!(
        verify_quorum_floor(&nym, &poison_nonce, &trusted, &poisoned_commit_quotes[1..]).is_err(),
        "DRGSNAP2/COMMIT/v1 quotes must NEVER pass verify_quorum_floor"
    );

    // 1. Rollback attack: 1 lying enclave (SEV-SNP) claims floor = 0, while honest TDX & Nitro report floor = 5!
    let floor_nonce_1 = sess.mint_floor_challenge(&channel_pda, [0x01; 32]).unwrap();
    let stale_floor_nonce = [0xE0u8; 32];
    let floor_quotes_1 = [
        sign_floor(&sk_sev, TeeVendor::AmdSevSnp, nym, 0, [0x00; 32], floor_nonce_1),
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], floor_nonce_1),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], floor_nonce_1),
    ];
    let stale_historical_quotes = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 1, [0x11; 32], stale_floor_nonce),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 1, [0x11; 32], stale_floor_nonce),
    ];
    assert!(verify_quorum_floor(&nym, &floor_nonce_1, &trusted, &stale_historical_quotes).is_err());
    assert!(verify_quorum_floor(&nym, &[0u8; 32], &trusted, &floor_quotes_1).is_err());

    // Attempting epoch 3 against floor 5 MUST FAIL despite the lying enclave!
    let err_rb = sess
        .begin_snap2_attempt(
            &channel_pda, 3, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &floor_quotes_1, 8, [0x71; 32],
        )
        .unwrap_err();
    assert!(err_rb.contains("quorum rollback refused"), "{err_rb}");
    // Floor challenge was consumed (single-use!): calling begin_snap2_attempt again without minting fails!
    assert!(
        sess.begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &floor_quotes_1, 8, [0x71; 32],
        )
        .unwrap_err()
        .contains("no pending vault-minted floor challenge")
    );

    // Single-vendor attestation alone MUST FAIL!
    let floor_nonce_sv = sess.mint_floor_challenge(&channel_pda, [0x02; 32]).unwrap();
    let single_quote = [sign_floor(&sk_sev, TeeVendor::AmdSevSnp, nym, 0, [0x00; 32], floor_nonce_sv)];
    let err_single = sess
        .begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &single_quote, 8, [0x71; 32],
        )
        .unwrap_err();
    assert!(err_single.contains("distinct TEE vendors"), "{err_single}");

    // 2. On-chain TabEscrow.settled_tick floor blocks stale seq = 7 < settled_tick = 8!
    let floor_nonce_2 = sess.mint_floor_challenge(&channel_pda, [0x03; 32]).unwrap();
    let floor_quotes_2 = [
        sign_floor(&sk_sev, TeeVendor::AmdSevSnp, nym, 0, [0x00; 32], floor_nonce_2),
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], floor_nonce_2),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], floor_nonce_2),
    ];
    let err_chain = sess
        .begin_snap2_attempt(
            &channel_pda, 6, 7, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &floor_quotes_2, 8, [0x71; 32],
        )
        .unwrap_err();
    assert!(err_chain.contains("TabEscrow.settled_tick"), "{err_chain}");

    // 3. Honest epoch 6 > floor 5 & seq 10 >= 8 arms 193 B sealed DRGBLT2 record!
    let floor_nonce_3 = sess.mint_floor_challenge(&channel_pda, [0x04; 32]).unwrap();
    let floor_quotes_3 = [
        sign_floor(&sk_sev, TeeVendor::AmdSevSnp, nym, 0, [0x00; 32], floor_nonce_3),
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], floor_nonce_3),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], floor_nonce_3),
    ];
    let attempt = sess
        .begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &floor_quotes_3, 8, [0x71; 32],
        )
        .unwrap();
    assert!(!attempt.was_idempotent_retry);
    assert_eq!(attempt.floor_quorum, 5);
    assert_eq!(attempt.belt_latched.len(), BELT_SEALED_LATCHED_LEN);
    assert_eq!(&attempt.belt_latched[..8], BELT_WAL_ENVELOPE_MAGIC);
    // retry_salt is encrypted inside DRGBLT2, never leaked in cleartext!
    assert!(
        !attempt.belt_latched.windows(32).any(|w| w == attempt.retry_salt),
        "retry_salt must not appear in cleartext inside DRGBLT2"
    );
    // Context-bound nonce (A-P0-2): reusing exact same retry_salt for epoch 7 or channel 2 yields a different nonce!
    let nonce_ep7 = sess.derive_snap2_nonce(&nym, 7, &attempt.msg_digest, &attempt.retry_salt).unwrap();
    let nonce_ch2 = sess.derive_snap2_nonce(&nym_2, 6, &attempt.msg_digest, &attempt.retry_salt).unwrap();
    let nonce_dig2 = sess.derive_snap2_nonce(&nym, 6, &[0x99; 32], &attempt.retry_salt).unwrap();
    assert_ne!(attempt.aead_nonce, nonce_ep7);
    assert_ne!(attempt.aead_nonce, nonce_ch2);
    assert_ne!(attempt.aead_nonce, nonce_dig2);

    // Per-chan_nym belt isolation: channel_pda_2 is still idle at next_epoch = 0!
    assert!(!sess.belt_state(&channel_pda_2).unwrap().has_in_flight);
    assert_eq!(sess.belt_state(&channel_pda_2).unwrap().next_epoch, 0);

    let ct_before_crash = sess
        .vault_seal(attempt.aead_nonce, b"DRGSNAP2", b"state-epoch-6")
        .unwrap();

    // 3b. Enforce `awaiting_anchor_sync` latch on BOTH `begin_snap2_attempt` and `commit_snap2_attempt`!
    let snap_blob = sess
        .snapshot_seal([0x19; 12], None, Vec::new(), "anchored-snap".into())
        .unwrap();
    let anchor = sess.latch_anchor().unwrap();
    let mut unsynced = Session::restore_at_least(&prf, 1, &pk_chan, &wrapped, anchor).unwrap();
    unsynced.pin_quorum_enclaves(trusted.to_vec()).unwrap();
    assert!(unsynced.is_awaiting_anchor_sync());
    unsynced.restore_belt_state(&channel_pda, &attempt.belt_latched).unwrap();
    let un_floor_nonce = unsynced.mint_floor_challenge(&channel_pda, [0x05; 32]).unwrap();
    let un_floor_quotes = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], un_floor_nonce),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], un_floor_nonce),
    ];
    let err_anchor_begin = unsynced
        .begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &un_floor_quotes, 8, [0x71; 32],
        )
        .unwrap_err();
    assert!(err_anchor_begin.contains("DRGSNAP1 recovery latch armed"), "{err_anchor_begin}");
    let un_commit_nonce = unsynced
        .mint_commit_challenge(&channel_pda, 6, &attempt.msg_digest, [0x06; 32])
        .unwrap();
    let un_commit_quotes = [
        sign_commit(&sk_tdx, TeeVendor::IntelTdx, nym, 6, attempt.msg_digest, un_commit_nonce),
        sign_commit(&sk_nitro, TeeVendor::AwsNitro, nym, 6, attempt.msg_digest, un_commit_nonce),
    ];
    let err_anchor_commit = unsynced
        .commit_snap2_attempt(&channel_pda, 6, &attempt.msg_digest, &un_commit_quotes)
        .unwrap_err();
    assert!(err_anchor_commit.contains("DRGSNAP1 recovery latch armed"), "{err_anchor_commit}");
    unsynced.snapshot_open(&snap_blob).unwrap();
    assert!(!unsynced.is_awaiting_anchor_sync());
    let committed_idle = unsynced
        .commit_snap2_attempt(&channel_pda, 6, &attempt.msg_digest, &un_commit_quotes)
        .unwrap();
    assert_eq!(committed_idle.len(), BELT_SEALED_IDLE_LEN);

    // 3c. Equal-next_epoch state transition guards (A-P0-2 / B-P1-6):
    //     - Restoring latched record into idle session at equal next_epoch=7 (`false -> true`) MUST FAIL!
    assert!(
        unsynced
            .restore_belt_state(&channel_pda, &attempt.belt_latched)
            .unwrap_err()
            .contains("false -> true")
    );
    //     - Restoring idle record into armed session at equal next_epoch=7 (`true -> false`) MUST FAIL!
    assert!(
        sess.restore_belt_state(&channel_pda, &committed_idle)
            .unwrap_err()
            .contains("true -> false")
    );

    // 3d. Superseded retry check (A-P0-3): if quorum floor has already reached >= 6 on another device,
    //     idempotent retry at epoch 6 MUST be rejected cleanly, and `sync_superseded_belt` advances to idle!
    let mut sup_sess = Session::restore_genesis(&prf, 1, &pk_chan, &wrapped).unwrap();
    sup_sess.pin_quorum_enclaves(trusted.to_vec()).unwrap();
    sup_sess.restore_belt_state(&channel_pda, &attempt.belt_latched).unwrap();
    let sup_nonce = sup_sess.mint_floor_challenge(&channel_pda, [0x07; 32]).unwrap();
    let sup_quotes = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 7, [0x77; 32], sup_nonce),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 7, [0x77; 32], sup_nonce),
    ];
    let err_sup = sup_sess
        .begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &sup_quotes, 8, [0x71; 32],
        )
        .unwrap_err();
    assert!(err_sup.contains("superseded retry"), "{err_sup}");
    let sup_nonce2 = sup_sess.mint_floor_challenge(&channel_pda, [0x08; 32]).unwrap();
    let sup_quotes2 = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 7, [0x77; 32], sup_nonce2),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 7, [0x77; 32], sup_nonce2),
    ];
    let sup_idle = sup_sess.sync_superseded_belt(&channel_pda, &sup_quotes2).unwrap();
    assert_eq!(sup_idle.len(), BELT_SEALED_IDLE_LEN);
    assert!(!sup_sess.belt_state(&channel_pda).unwrap().has_in_flight);
    assert_eq!(sup_sess.belt_state(&channel_pda).unwrap().next_epoch, 8);

    // Simulate browser tab crash & reload: restore session and persisted 193 B DRGBLT2 from IndexedDB!
    let mut crashed = Session::restore_genesis(&prf, 1, &pk_chan, &wrapped).unwrap();
    crashed.pin_quorum_enclaves(trusted.to_vec()).unwrap();
    let mut tampered = attempt.belt_latched.clone();
    tampered[60] ^= 1;
    assert!(crashed.restore_belt_state(&channel_pda, &tampered).is_err(), "tampered DRGBLT2 AEAD must fail");
    crashed.restore_belt_state(&channel_pda, &attempt.belt_latched).unwrap();

    // Conflicting equivocating retry at epoch 6 (different mmr_root) MUST FAIL!
    let cr_nonce_eq = crashed.mint_floor_challenge(&channel_pda, [0x09; 32]).unwrap();
    let cr_quotes_eq = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], cr_nonce_eq),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], cr_nonce_eq),
    ];
    let err_equiv = crashed
        .begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x99; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &cr_quotes_eq, 8, [0x88; 32],
        )
        .unwrap_err();
    assert!(err_equiv.contains("ConflictingRetry"), "{err_equiv}");

    // Idempotent retry of the EXACT same epoch-6 state returns IDENTICAL retry_salt, aead_nonce,
    // and bit-identical AES-256-GCM ciphertext (even if caller passes a different fresh_retry_salt)!
    let cr_nonce_ok = crashed.mint_floor_challenge(&channel_pda, [0x0A; 32]).unwrap();
    let cr_quotes_ok = [
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], cr_nonce_ok),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], cr_nonce_ok),
    ];
    let retry = crashed
        .begin_snap2_attempt(
            &channel_pda, 6, 10, 5_000, &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &cr_quotes_ok, 8, [0xFF; 32],
        )
        .unwrap();
    assert!(retry.was_idempotent_retry);
    assert_eq!(retry.retry_salt, attempt.retry_salt);
    assert_eq!(retry.aead_nonce, attempt.aead_nonce);
    let ct_after_crash = crashed
        .vault_seal(retry.aead_nonce, b"DRGSNAP2", b"state-epoch-6")
        .unwrap();
    assert_eq!(ct_after_crash, ct_before_crash);

    // 4. Commit with 2-of-3 distinct-vendor DRGSNAP2/COMMIT/v1 countersignatures -> exact 117 B idle DRGBLT2!
    let commit_nonce = crashed
        .mint_commit_challenge(&channel_pda, 6, &attempt.msg_digest, [0x0B; 32])
        .unwrap();
    let wrong_nonce_commit_quotes = [
        sign_commit(&sk_tdx, TeeVendor::IntelTdx, nym, 6, attempt.msg_digest, stale_floor_nonce),
        sign_commit(&sk_nitro, TeeVendor::AwsNitro, nym, 6, attempt.msg_digest, stale_floor_nonce),
    ];
    assert!(
        crashed
            .commit_snap2_attempt(&channel_pda, 6, &attempt.msg_digest, &wrong_nonce_commit_quotes)
            .is_err()
    );
    let commit_quotes = [
        sign_commit(&sk_tdx, TeeVendor::IntelTdx, nym, 6, attempt.msg_digest, commit_nonce),
        sign_commit(&sk_nitro, TeeVendor::AwsNitro, nym, 6, attempt.msg_digest, commit_nonce),
    ];
    let idle_after = crashed
        .commit_snap2_attempt(&channel_pda, 6, &attempt.msg_digest, &commit_quotes)
        .unwrap();
    assert_eq!(idle_after.len(), BELT_SEALED_IDLE_LEN);
    assert_eq!(&idle_after[..8], BELT_WAL_ENVELOPE_MAGIC);
    assert!(!crashed.belt_state(&channel_pda).unwrap().has_in_flight);
    assert_eq!(crashed.belt_state(&channel_pda).unwrap().next_epoch, 7);

    // Rolling back the restored belt to the older 117 B idle state (next_epoch 0 < 7) fails!
    assert!(crashed.restore_belt_state(&channel_pda, &idle0).is_err());

    // 5. Verify ALL WASM C-ABI entrypoints + module-level BELT_LATCHES persistence across `chan_clear`!
    let mut enc_trusted = Vec::new();
    for k in &trusted {
        enc_trusted.extend_from_slice(&k.encode());
    }
    let mut enc_floor_1 = Vec::new();
    for a in &floor_quotes_1 {
        enc_floor_1.extend_from_slice(&a.encode());
    }
    let mut enc_stale = Vec::new();
    for a in &stale_historical_quotes {
        enc_stale.extend_from_slice(&a.encode());
    }

    let _guard = WASM_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let _ = call_wasm(chan_clear, &[]);
    assert_eq!(call_wasm(chan_new, &pack(&[&1u64.to_le_bytes(), &[0x41; 32]])).0, 0);
    assert_eq!(call_wasm(session_open, &pack(&[&prf, &[7; 12]])).0, 0);
    assert_eq!(call_wasm(snap2_pin_enclaves, &pack(&[&enc_trusted])).0, 0);
    let (rc_nym, nym_out) = call_wasm(pool_chan_nym_for, &pack(&[&channel_pda]));
    assert_eq!(rc_nym, 0);
    assert_eq!(nym_out, nym);

    // WASM `snap2_verify_quorum_floor` accepts fresh nonce (returns max_epoch = 5) and rejects stale replay!
    let (rc_vf, vf_out) = call_wasm(
        snap2_verify_quorum_floor,
        &pack(&[&nym, &floor_nonce_1, &enc_trusted, &enc_floor_1]),
    );
    assert_eq!(rc_vf, 0);
    assert_eq!(vf_out, 5u64.to_le_bytes());
    assert_eq!(
        call_wasm(
            snap2_verify_quorum_floor,
            &pack(&[&nym, &floor_nonce_1, &enc_trusted, &enc_stale]),
        )
        .0,
        1
    );

    // Mint floor challenge inside WASM vault, arm epoch 6, then commit!
    let (rc_mf, mf_nonce_vec) = call_wasm(
        snap2_mint_floor_challenge,
        &pack(&[&channel_pda, &[0x21; 32]]),
    );
    assert_eq!(rc_mf, 0);
    let mf_nonce: [u8; 32] = mf_nonce_vec.try_into().unwrap();
    let wasm_floor_quotes = [
        sign_floor(&sk_sev, TeeVendor::AmdSevSnp, nym, 0, [0x00; 32], mf_nonce),
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym, 5, [0x55; 32], mf_nonce),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym, 5, [0x55; 32], mf_nonce),
    ];
    let mut enc_wasm_floor = Vec::new();
    for a in &wasm_floor_quotes {
        enc_wasm_floor.extend_from_slice(&a.encode());
    }

    let (rc_beg, beg_out) = call_wasm(
        snap2_begin_attempt,
        &pack(&[
            &channel_pda,
            &6u64.to_le_bytes(),
            &10u64.to_le_bytes(),
            &5_000u64.to_le_bytes(),
            &[0x11; 32],
            &[0x22; 32],
            &[0x33; 32],
            &[0x44; 32],
            &enc_wasm_floor,
            &8u64.to_le_bytes(),
            &[0x71; 32],
        ]),
    );
    assert_eq!(rc_beg, 0);
    let beg_fields = unpack(&beg_out);
    assert_eq!(beg_fields.len(), 8);
    assert_eq!(beg_fields[0], nym);
    assert_eq!(beg_fields[2], attempt.msg_digest);
    assert_eq!(beg_fields[5].len(), BELT_SEALED_LATCHED_LEN);

    let (rc_mc, mc_nonce_vec) = call_wasm(
        snap2_mint_commit_challenge,
        &pack(&[&channel_pda, &6u64.to_le_bytes(), &attempt.msg_digest, &[0x22; 32]]),
    );
    assert_eq!(rc_mc, 0);
    let mc_nonce: [u8; 32] = mc_nonce_vec.try_into().unwrap();
    let wasm_commit_quotes = [
        sign_commit(&sk_tdx, TeeVendor::IntelTdx, nym, 6, attempt.msg_digest, mc_nonce),
        sign_commit(&sk_nitro, TeeVendor::AwsNitro, nym, 6, attempt.msg_digest, mc_nonce),
    ];
    let mut enc_wasm_commit = Vec::new();
    for a in &wasm_commit_quotes {
        enc_wasm_commit.extend_from_slice(&a.encode());
    }
    let (rc_com, com_out) = call_wasm(
        snap2_commit_attempt,
        &pack(&[
            &channel_pda,
            &6u64.to_le_bytes(),
            &attempt.msg_digest,
            &enc_wasm_commit,
        ]),
    );
    assert_eq!(rc_com, 0);
    assert_eq!(com_out.len(), BELT_SEALED_IDLE_LEN);

    let (rc_exp, exp_out) = call_wasm(belt_export_state, &pack(&[&channel_pda]));
    assert_eq!(rc_exp, 0);
    assert_eq!(exp_out.len(), BELT_SEALED_IDLE_LEN);
    let (rc_res, next_ep_out) = call_wasm(belt_restore_state, &pack(&[&channel_pda, &idle_after]));
    assert_eq!(rc_res, 0);
    assert_eq!(next_ep_out, 7u64.to_le_bytes());

    // `chan_clear` MUST NOT wipe module-level `BELT_LATCHES` (A-P0-2)!
    assert_eq!(call_wasm(chan_clear, &[]).0, 0);
    assert_eq!(call_wasm(chan_new, &pack(&[&1u64.to_le_bytes(), &[0x41; 32]])).0, 0);
    assert_eq!(call_wasm(session_open, &pack(&[&prf, &[7; 12]])).0, 0);
    assert_eq!(call_wasm(snap2_pin_enclaves, &pack(&[&enc_trusted])).0, 0);
    // Attempting to roll back to `idle0` (next_epoch 0 < 7) OR re-inject `beg_fields[5]` (false -> true at next_epoch 7)
    // AFTER `chan_clear` MUST BOTH FAIL!
    let (rc_rb, _) = call_wasm(belt_restore_state, &pack(&[&channel_pda, &idle0]));
    assert_eq!(rc_rb, 1, "WASM belt_restore_state must reject rollback across chan_clear");
    let (rc_inj, _) = call_wasm(belt_restore_state, &pack(&[&channel_pda, &beg_fields[5]]));
    assert_eq!(rc_inj, 1, "WASM belt_restore_state must reject false->true injection across chan_clear");

    // Also smoke-test WASM `snap2_sync_superseded_belt` on `channel_pda_2`!
    let (rc_mf2, mf2_vec) = call_wasm(snap2_mint_floor_challenge, &pack(&[&channel_pda_2, &[0x31; 32]]));
    assert_eq!(rc_mf2, 0);
    let mf2: [u8; 32] = mf2_vec.try_into().unwrap();
    let mut enc_f2 = Vec::new();
    for a in &[
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym_2, 2, [0x22; 32], mf2),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym_2, 2, [0x22; 32], mf2),
    ] {
        enc_f2.extend_from_slice(&a.encode());
    }
    let (rc_beg2, _) = call_wasm(
        snap2_begin_attempt,
        &pack(&[
            &channel_pda_2, &3u64.to_le_bytes(), &1u64.to_le_bytes(), &100u64.to_le_bytes(),
            &[0x11; 32], &[0x22; 32], &[0x33; 32], &[0x44; 32],
            &enc_f2, &0u64.to_le_bytes(), &[0x72; 32],
        ]),
    );
    assert_eq!(rc_beg2, 0);
    let (rc_mf3, mf3_vec) = call_wasm(snap2_mint_floor_challenge, &pack(&[&channel_pda_2, &[0x32; 32]]));
    assert_eq!(rc_mf3, 0);
    let mf3: [u8; 32] = mf3_vec.try_into().unwrap();
    let mut enc_f3 = Vec::new();
    for a in &[
        sign_floor(&sk_tdx, TeeVendor::IntelTdx, nym_2, 4, [0x44; 32], mf3),
        sign_floor(&sk_nitro, TeeVendor::AwsNitro, nym_2, 4, [0x44; 32], mf3),
    ] {
        enc_f3.extend_from_slice(&a.encode());
    }
    let (rc_sup, sup_out) = call_wasm(snap2_sync_superseded_belt, &pack(&[&channel_pda_2, &enc_f3]));
    assert_eq!(rc_sup, 0);
    assert_eq!(sup_out.len(), BELT_SEALED_IDLE_LEN);
    let _ = call_wasm(chan_clear, &[]);
}

#[test]
fn wasm_pool_delegation_bundle_verify_enforces_pinned_depth_pool_id_and_base() {
    use panzk_passkey::delegation::{
        DEFAULT_STATEMENT_BASE, PoolDelegationBundle, derive_pool_nullifier_key, es256_cose_key,
        pool_id_leaf, pool_merkle_root, spend_ticket_nonce,
    };
    use panzk_passkey::statement::{Assertion, PoolWitness};
    use panzk_passkey::zk_passkey::PasskeyProfile;
    use panzk_passkey_wasm::{pool_delegation_bundle_verify, verify_pool_delegation_bundle};

    let p256_sk = P256SigningKey::from_slice(&[0x33u8; 32]).unwrap();
    let point = p256_sk.verifying_key().to_sec1_point(false);
    let xy: [u8; 64] = point.as_bytes()[1..].try_into().unwrap();
    let qx: [u8; 32] = xy[..32].try_into().unwrap();
    let qy: [u8; 32] = xy[32..].try_into().unwrap();
    let rp_id = "localhost";
    let origin = "http://localhost:8080";
    let pool_id = [0x61u8; 32];
    let wrong_pool_id = [0x62u8; 32];
    let depth = 2usize;

    let mut sess = Session::new(1, [0x44; 32]).unwrap();
    let prf = [0x55u8; 32];
    sess.open(&prf, [3; 12]);
    let pk_chan = sess.public();
    let scope = ChannelDelegationScope {
        channel_id: [0xC1; 32],
        spend_cap: 500_000,
        expiry_epoch: 10,
    };
    let challenge = sess.challenge(&scope);
    let cdj = format!(
        "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{origin}\",\"crossOrigin\":false}}",
        b64url(&challenge)
    )
    .into_bytes();
    let mut auth_data = Sha256::digest(rp_id).to_vec();
    auth_data.extend_from_slice(&[0x05, 0, 0, 0, 1]);
    let digest = Sha256::digest([auth_data.as_slice(), &Sha256::digest(&cdj)].concat());
    let sig: P256Sig = p256_sk.sign_prehash(&digest).unwrap();
    let sig_bytes = sig.to_bytes();
    let sig_r: [u8; 32] = sig_bytes[..32].try_into().unwrap();
    let sig_s: [u8; 32] = sig_bytes[32..64].try_into().unwrap();
    let assertion = Assertion {
        auth_data,
        client_data_json: cdj,
        cose_key: es256_cose_key(&qx, &qy).to_vec(),
        blind: [0u8; 32],
        sig_r,
        sig_s,
    };

    let nk = derive_pool_nullifier_key(&prf, &pool_id);
    let pq_key_id = [0x7Bu8; 32];
    let leaf = pool_id_leaf(&qx, &qy, &pq_key_id, &nk);
    let sibs = vec![[0x11u8; 32], [0x22u8; 32]];
    let dirs = vec![false, true];
    let pool_root = pool_merkle_root(&leaf, &sibs, &dirs);
    let pw = PoolWitness {
        nk,
        merkle_sibs: sibs,
        merkle_dirs: dirs,
    };
    let ticket_nonce = spend_ticket_nonce(&pool_id);

    let bundle = PoolDelegationBundle::prove(
        PasskeyProfile::Everyday80,
        DEFAULT_STATEMENT_BASE,
        rp_id.as_bytes().to_vec(),
        origin.to_string(),
        true,
        0,
        pk_chan,
        1,
        scope,
        pool_id,
        pool_root,
        ticket_nonce,
        pq_key_id,
        &assertion,
        &pw,
        [0x88; 32],
        None,
    )
    .expect("prove D=2 pool bundle");
    let raw = bundle.to_bytes();

    // Matching pinned (depth = 2, pool_id) passes through both Rust twin and WASM C-ABI!
    assert!(
        verify_pool_delegation_bundle(&pack(&[&[depth as u8], &pool_id, &raw]))
            .unwrap()
            .is_ok()
    );
    let _guard = WASM_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let (rc_ok, out_ok) = call_wasm(
        pool_delegation_bundle_verify,
        &pack(&[&[depth as u8], &pool_id, &raw]),
    );
    assert_eq!(rc_ok, 0);
    let fields = unpack(&out_ok);
    assert_eq!(fields[3], &[depth as u8]);
    assert_eq!(fields[4], &pool_id);
    assert_eq!(fields[5], &pool_root);

    // Wrong pinned expected_depth (D=1 or D=3) MUST be rejected (A-P0-1)!
    assert_eq!(
        call_wasm(
            pool_delegation_bundle_verify,
            &pack(&[&[(depth - 1) as u8], &pool_id, &raw]),
        )
        .0,
        1
    );
    assert_eq!(
        call_wasm(
            pool_delegation_bundle_verify,
            &pack(&[&[(depth + 1) as u8], &pool_id, &raw]),
        )
        .0,
        1
    );
    // Wrong pinned expected_pool_id MUST be rejected (B-P1-2)!
    assert_eq!(
        call_wasm(
            pool_delegation_bundle_verify,
            &pack(&[&[depth as u8], &wrong_pool_id, &raw]),
        )
        .0,
        1
    );
    // A pool bundle whose statement drops user verification or carries a stored counter is
    // refused by policy, before the proof is looked at.
    let mut no_uv = bundle.clone();
    no_uv.require_uv = false;
    assert_eq!(
        verify_pool_delegation_bundle(&pack(&[&[depth as u8], &pool_id, &no_uv.to_bytes()])).unwrap(),
        Err("bundle does not require user verification".to_string())
    );
    let mut counted = bundle.clone();
    counted.stored_sign_count = 9;
    assert_eq!(
        verify_pool_delegation_bundle(&pack(&[&[depth as u8], &pool_id, &counted.to_bytes()])).unwrap(),
        Err("bundle stored_sign_count is not the canonical 0".to_string())
    );
    // Non-pinned `base` MUST be rejected (B-P2-6)!
    let mut bad_base = bundle.clone();
    bad_base.base = DEFAULT_STATEMENT_BASE + 8;
    assert_eq!(
        call_wasm(
            pool_delegation_bundle_verify,
            &pack(&[&[depth as u8], &pool_id, &bad_base.to_bytes()]),
        )
        .0,
        1
    );
}

use panzk_passkey_wasm::chan::TeeVendor;

/// A hybrid Ed448 + ML-DSA-87 TEE quorum enclave identity (the producer side of `DRGSNAP2`).
struct Enclave {
    vendor: TeeVendor,
    ed: dregg_id::ed448::Ed448SigningKey,
    ml: ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa87>,
}

impl Enclave {
    fn new(vendor: TeeVendor, seed: u8) -> Self {
        Self {
            vendor,
            ed: dregg_id::ed448::Ed448SigningKey::from_seed([seed; 57]),
            ml: ml_dsa::ExpandedSigningKey::from_seed(&ml_dsa::Seed::from([seed ^ 0x5a; 32])),
        }
    }

    fn public(&self) -> panzk_passkey_wasm::chan::QuorumEnclaveKey {
        panzk_passkey_wasm::chan::QuorumEnclaveKey {
            vendor: self.vendor,
            ed448: *self.ed.verifying_key().as_bytes(),
            mldsa87: self.ml.verifying_key().encode().as_slice().try_into().unwrap(),
        }
    }

    fn attest(
        &self,
        vendor: TeeVendor,
        chan_nym: [u8; 32],
        epoch: u64,
        msg_digest: [u8; 32],
        challenge_nonce: [u8; 32],
        msg: &[u8],
    ) -> panzk_passkey_wasm::chan::QuorumFloorAttestation {
        use panzk_passkey_wasm::chan::SNAP2_ENCLAVE_SIG_CTX;
        panzk_passkey_wasm::chan::QuorumFloorAttestation {
            vendor,
            enclave_key_id: self.public().key_id(),
            chan_nym,
            epoch,
            msg_digest,
            challenge_nonce,
            ed448_signature: self.ed.sign_ctx(SNAP2_ENCLAVE_SIG_CTX, msg).unwrap().to_bytes(),
            mldsa87_signature: self.ml.sign_deterministic(msg, SNAP2_ENCLAVE_SIG_CTX).unwrap().encode().as_slice().try_into().unwrap(),
        }
    }
}
