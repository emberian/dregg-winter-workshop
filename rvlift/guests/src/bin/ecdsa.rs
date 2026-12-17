#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
use k256::ecdsa::{SigningKey, Signature, VerifyingKey, signature::{Signer, Verifier}};
// secp256k1 ECDSA: sign outside the measured region, verify inside it (one verification).
fn run() -> usize {
    let sk = SigningKey::from_bytes(&opaque([7u8; 32]).into()).unwrap();
    let msg = opaque(b"the quick brown fox jumps over the lazy dog");
    let sig: Signature = sk.sign(msg);
    let vk = VerifyingKey::from(&sk);
    let sig = opaque(sig);
    marker(1);
    let ok = vk.verify(msg, &sig).is_ok();
    marker(2);
    if ok { write(b"ok\n"); 0 } else { write(b"bad\n"); 1 }
}
entry!(run);
