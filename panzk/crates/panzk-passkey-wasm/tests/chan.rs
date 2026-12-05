//! The channel signer, structured `DRGSNAP1` snapshot vault, canonical X.690 DER parser, and
//! `DRGDEL01` delegation bundle behind one `prf` output, against independent vectors and falsifiers.

use ed25519_dalek::{Signer, SigningKey};
use p256::ecdsa::{Signature as P256Sig, SigningKey as P256SigningKey, signature::hazmat::PrehashSigner};
use panzk_passkey_wasm::chan::{
    KvPrefixEntry, Session, SessionSnapshot, SteeringVector, delegation_challenge, hkdf32,
    state_message, verify_state,
};
use panzk_passkey_wasm::{
    der_signature, pack_delegation_bundle, prove, register, verify_delegation_bundle,
};
use sha2::{Digest, Sha256};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn pack(fields: &[&[u8]]) -> Vec<u8> {
    fields
        .iter()
        .flat_map(|f| (f.len() as u32).to_le_bytes().into_iter().chain(f.iter().copied()))
        .collect()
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
fn state_signature_matches_an_independent_ed25519_implementation() {
    // Key, channel and state as in the `dreggference-node` keygate test; the signature was made
    // by Python `cryptography`, not by this crate.
    let s = Session::new(1, [0x44; 32]);
    assert_eq!(s.public().to_vec(), unhex("d759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48"));
    let (msg, sig) = s.sign_state(&[0xC4; 32], 1, 500, &[0xAA; 32], &[0xBB; 32]);
    assert_eq!(msg.len(), 127);
    assert_eq!(&msg[..15], b"DRGCHN/STATE/v1");
    assert_eq!(
        sig.to_vec(),
        unhex("f6ba57eb361d5d5eaf28e3d883c46bf30ff29c8ce117cdcb309cceaa5ad3951620d33327df951ffc473dc2a59fb9da2b86c0f78d0a1955ca791d07a77147bf04")
    );
    assert!(verify_state(&s.public(), &msg, &sig));
    let mut bad = msg;
    bad[60] ^= 1;
    assert!(!verify_state(&s.public(), &bad, &sig));
    assert_eq!(msg, state_message(&[0xC4; 32], 1, 500, &[0xAA; 32], &[0xBB; 32]));

    // Valid Ed25519 signatures over wrong-domain or wrong-length messages must be rejected!
    let raw_sk = SigningKey::from_bytes(&[0x44; 32]);
    let mut wrong_domain = msg;
    wrong_domain[..15].copy_from_slice(b"DRGCHN/OTHER/v1");
    let wrong_dom_sig = raw_sk.sign(&wrong_domain).to_bytes();
    assert!(!verify_state(&s.public(), &wrong_domain, &wrong_dom_sig));

    let mut wrong_len = msg.to_vec();
    wrong_len.push(0);
    let wrong_len_sig = raw_sk.sign(&wrong_len).to_bytes();
    assert!(!verify_state(&s.public(), &wrong_len, &wrong_len_sig));
}

#[test]
fn der_signature_enforces_strict_x690_canonicality() {
    // Canonical 1-byte and 33-byte (MSB set) integers succeed.
    let mut r32 = [0u8; 32];
    r32[31] = 1;
    let mut s32 = [0xAAu8; 32];
    s32[0] = 0x80;
    let mut good = vec![0x30, 3 + 35, 0x02, 0x01, 0x01, 0x02, 0x21, 0x00];
    good.extend_from_slice(&s32);
    assert_eq!(der_signature(&good).unwrap(), (r32, s32));

    // Redundant leading zero (`02 02 00 01`) is non-canonical DER and must be rejected.
    let overlong_int = [0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01];
    assert!(der_signature(&overlong_int).is_err());

    // Zero integer (`r = 0`) must be rejected.
    let zero_r = [0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x01];
    assert!(der_signature(&zero_r).is_err());

    // Non-minimal long-form sequence length (`30 81 06 ...` for 6 < 128 bytes) must be rejected.
    let non_minimal_len = [0x30, 0x81, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01];
    assert!(der_signature(&non_minimal_len).is_err());
}

#[test]
fn delegation_challenge_is_the_documented_hash() {
    let pk = [9u8; 32];
    let mut h = Sha256::new();
    h.update(b"DRGCHN/PASSKEY-DELEGATE/v1");
    h.update(pk);
    h.update(7u64.to_le_bytes());
    assert_eq!(delegation_challenge(&pk, 7).to_vec(), h.finalize().to_vec());
    assert_ne!(delegation_challenge(&pk, 7), delegation_challenge(&pk, 8));
}

#[test]
fn one_prf_opens_the_vault_and_recovers_the_channel_key() {
    let prf = [0x5A; 32];
    let mut s = Session::new(3, [0x11; 32]);
    assert!(s.vault_seal([0; 12], b"", b"x").is_none(), "locked before the tap");
    let wrapped = s.open(&prf, [7; 12]);
    assert_eq!(wrapped.len(), 12 + 32 + 16);

    let blob = s.vault_seal([1; 12], b"episode:1", b"user prefers short answers").unwrap();
    assert_eq!(s.vault_open(b"episode:1", &blob).unwrap(), b"user prefers short answers");
    assert!(s.vault_open(b"episode:2", &blob).is_none(), "aad is authenticated");
    let mut flipped = blob.clone();
    *flipped.last_mut().unwrap() ^= 1;
    assert!(s.vault_open(b"episode:1", &flipped).is_none());

    // A later tap with the same prf recovers the same channel key and the same vault.
    let again = Session::restore(&prf, 3, &s.public(), &wrapped).unwrap();
    assert_eq!(again.public(), s.public());
    assert_eq!(again.vault_open(b"episode:1", &blob).unwrap(), b"user prefers short answers");
    // Another prf, epoch or public key does not.
    assert!(Session::restore(&[0x5B; 32], 3, &s.public(), &wrapped).is_none());
    assert!(Session::restore(&prf, 4, &s.public(), &wrapped).is_none());
    assert!(Session::restore(&prf, 3, &[0; 32], &wrapped).is_none());
}

#[test]
fn structured_snapshot_recovers_monotonic_channel_steering_and_kv_index() {
    let prf = [0x6B; 32];
    let epoch = 9u64;
    let channel_pda = [0xD1; 32];
    let mmr_root = [0xA5; 32];
    let receipt_leaf = [0xB6; 32];

    // Device 1: open session, advance 3 monotonic DRGCHN01 vouchers, compute blinded KV tag, seal DRGSNAP1.
    let mut dev1 = Session::new(epoch, [0x22; 32]);
    let pk_chan = dev1.public();
    let wrapped = dev1.open(&prf, [3; 12]);

    assert!(dev1.sign_tracked_state(&channel_pda, 0, 1000, &mmr_root, &receipt_leaf).is_err());
    dev1.sign_tracked_state(&channel_pda, 1, 2_000, &[1; 32], &[2; 32]).unwrap();
    dev1.sign_tracked_state(&channel_pda, 2, 4_500, &[3; 32], &[4; 32]).unwrap();
    let (_, sig3) = dev1.sign_tracked_state(&channel_pda, 3, 7_500, &mmr_root, &receipt_leaf).unwrap();

    // Anti-rollback & anti-fee-regression checks on Device 1:
    assert!(dev1.sign_tracked_state(&channel_pda, 3, 8_000, &mmr_root, &receipt_leaf).is_err());
    assert!(dev1.sign_tracked_state(&channel_pda, 2, 9_000, &mmr_root, &receipt_leaf).is_err());
    assert!(dev1.sign_tracked_state(&channel_pda, 4, 7_499, &mmr_root, &receipt_leaf).is_err());

    let pfx_bytes = b"system: dark-pouw concise reasoning\nuser: derive circle-fft";
    let pfx_hmac = dev1.kv_prefix_tag(pfx_bytes).unwrap();
    let mut other_prf_sess = Session::new(epoch, [0x22; 32]);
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
    let snap_blob = dev1
        .snapshot_seal([9; 12], Some(steering.clone()), vec![kv_entry], "checkpoint after prompt #3".into())
        .unwrap();
    drop(dev1);

    // Ciphertext leaks neither steering label nor prompt prefix.
    assert!(!snap_blob.windows(b"concise-proof".len()).any(|w| w == b"concise-proof"));

    // Device 2: restore from wrapped channel key + same PRF secret, recover snapshot, enforce anti-rollback!
    let mut dev2 = Session::restore(&prf, epoch, &pk_chan, &wrapped).unwrap();
    let snap = dev2.snapshot_open(&snap_blob).unwrap();
    assert_eq!(snap.epoch, epoch);
    assert_eq!(snap.revision, 1);
    assert_eq!(snap.steering.as_ref(), Some(&steering));
    assert_eq!(snap.kv_entries, vec![kv_entry]);
    assert_eq!(dev2.kv_prefix_tag(pfx_bytes).unwrap(), snap.kv_entries[0].prefix_hmac);

    let cp = snap.checkpoint.expect("recovered checkpoint");
    assert_eq!(cp.channel_pda, channel_pda);
    assert_eq!(cp.seq, 3);
    assert_eq!(cp.cum_fee, 7_500);
    assert_eq!(cp.user_sig, sig3);

    // Device 2 refuses replaying seq <= 3 or regressing cum_fee < 7_500, and advances cleanly to seq = 4!
    assert!(dev2.sign_tracked_state(&channel_pda, 3, 7_500, &mmr_root, &receipt_leaf).is_err());
    assert!(dev2.sign_tracked_state(&channel_pda, 4, 7_000, &mmr_root, &receipt_leaf).is_err());
    let (msg4, sig4) = dev2.sign_tracked_state(&channel_pda, 4, 10_000, &[0x77; 32], &[0x88; 32]).unwrap();
    assert!(verify_state(&pk_chan, &msg4, &sig4));

    // Tampered snapshot blob and unsupported version are rejected.
    let mut tampered = snap_blob.clone();
    *tampered.last_mut().unwrap() ^= 1;
    assert!(dev2.snapshot_open(&tampered).is_err());

    let mut raw_snap = snap.encode().unwrap();
    raw_snap[8] = 2; // unsupported version
    assert!(SessionSnapshot::decode(&raw_snap).is_err());
}

#[test]
fn delegation_bundle_packs_verifies_and_rejects_tampering() {
    let mut sess = Session::new(42, [0x33; 32]);
    sess.open(&[0x77; 32], [5; 12]);
    let pk_chan = sess.public();
    let challenge = sess.challenge();

    // Sign `delegation_challenge(&pk_chan, 42)` with a real P-256 WebAuthn credential.
    let p256_sk = P256SigningKey::from_slice(&[7u8; 32]).unwrap();
    let point = p256_sk.verifying_key().to_sec1_point(false);
    let xy: [u8; 64] = point.as_bytes()[1..].try_into().unwrap();
    let blind = [9u8; 32];
    let reg = register(&pack(&[&xy[..32], &xy[32..], &blind])).unwrap();
    let commitment: [u8; 32] = reg[77..].try_into().unwrap();

    let rp_id = "localhost";
    let origin = "http://localhost:8080";
    let cdj = format!(
        "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{origin}\",\"crossOrigin\":false}}",
        b64url(&challenge)
    )
    .into_bytes();
    let mut auth_data = Sha256::digest(rp_id).to_vec();
    auth_data.extend_from_slice(&[0x05, 0, 0, 0, 1]);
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
        &[4u8; 32],
        &blind,
        &[0],
        &0u32.to_le_bytes(),
    ]))
    .expect("prove delegation");

    let (v_msg, v_sig) = sess.sign_tracked_state(&[0xAB; 32], 3, 7_500, &[0xCD; 32], &[0xEF; 32]).unwrap();
    let bundle = pack_delegation_bundle(&pack(&[
        &[0],
        rp_id.as_bytes(),
        origin.as_bytes(),
        &commitment,
        &[0],
        &0u32.to_le_bytes(),
        &(cdj.len() as u32).to_le_bytes(),
        &pk_chan,
        &42u64.to_le_bytes(),
        &proof,
        &v_msg,
        &v_sig,
    ]))
    .expect("pack DRGDEL01");
    assert_eq!(&bundle[..8], b"DRGDEL01");
    assert!(verify_delegation_bundle(&pack(&[&bundle])).unwrap().is_ok());

    // Splicing another epoch (43 instead of 42) changes the recomputed delegation challenge -> rejected!
    let spliced_epoch = pack_delegation_bundle(&pack(&[
        &[0],
        rp_id.as_bytes(),
        origin.as_bytes(),
        &commitment,
        &[0],
        &0u32.to_le_bytes(),
        &(cdj.len() as u32).to_le_bytes(),
        &pk_chan,
        &43u64.to_le_bytes(),
        &proof,
        &v_msg,
        &v_sig,
    ]))
    .unwrap();
    assert!(verify_delegation_bundle(&pack(&[&spliced_epoch])).unwrap().is_err());

    // Flipping 1 bit in the attached Ed25519 voucher signature -> rejected!
    let mut bad_sig_bundle = bundle.clone();
    *bad_sig_bundle.last_mut().unwrap() ^= 1;
    assert!(verify_delegation_bundle(&pack(&[&bad_sig_bundle])).unwrap().is_err());
}
