#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
use ed25519_dalek::{Signature, VerifyingKey, Verifier};
// RFC 8032 section 7.1 TEST 1 (empty message): one signature verification.
const PK: [u8; 32] = hex32(b"d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
const SIG_R: [u8; 32] = hex32(b"e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155");
const SIG_S: [u8; 32] = hex32(b"5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
const fn nib(c: u8) -> u8 { if c <= b'9' { c - b'0' } else { c - b'a' + 10 } }
const fn hex32(s: &[u8; 64]) -> [u8; 32] { let mut o = [0u8; 32]; let mut i = 0; while i < 32 { o[i] = nib(s[2*i]) << 4 | nib(s[2*i+1]); i += 1; } o }
fn run() -> usize {
    let mut sig = [0u8; 64];
    sig[..32].copy_from_slice(&opaque(SIG_R)); sig[32..].copy_from_slice(&opaque(SIG_S));
    let pk = opaque(PK);
    marker(1);
    let vk = VerifyingKey::from_bytes(&pk).unwrap();
    let ok = vk.verify(opaque(&[]), &Signature::from_bytes(&sig)).is_ok();
    marker(2);
    if ok { write(b"ok\n"); 0 } else { write(b"bad\n"); 1 }
}
entry!(run);
