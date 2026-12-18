//! The signatures of a recorded mainnet block, linked to the receiver's MACs.
//!
//! `evm-sig-emit` (`dreggference/lean`, `Dreggference.Evm.TxSigEmit`) reads block 26651203 and
//! writes, for its first transactions: the sidecar's input vector for each signature
//! (`circuits/evm_sig_26651203.link.wit`, `Dsig.Sidecar.Secp256k1.Witness.witness` of the key
//! Dsig's `ecrecover` recovers, the signing hash, `r`, `s` and the parity), each copy's 1,281
//! linked bits (`.link.bits`: `LinkVals.bit` of `TxSigLink.sigVals` of the signature circuit's
//! public words, one byte per bit) and those circuits' seven head words (`.link.pub`: the
//! sender, then `Q_x, Q_y, e, r, s`, parity, four little-endian 64-bit limbs each). On the same
//! transactions it decides every hypothesis of `TxSigLink.senders_linked` that is a statement
//! about data. This test is the part a proof discharges: the sidecar proves the batch in linked
//! mode, the receiver computes the parity link's MACs from the binary side's bits
//! ([`dsig_sidecar::parity_link::receiver_macs`]), and the proof verifies against them.

use dsig_field::rng::XofRng;
use dsig_sidecar::fields::FpSecp256k1;
use dsig_sidecar::linked::LinkedSlots;
use dsig_sidecar::parity_link::receiver_macs;
use dsig_sidecar::secp256k1::{LINKED_BITS, linked, parse_witnesses, public_bits};
use dsig_sidecar::{CircleP256Profile, Destination};

const WIT: &[u8] = include_bytes!("../circuits/evm_sig_26651203.link.wit");
const BITS: &[u8] = include_bytes!("../circuits/evm_sig_26651203.link.bits");
const PUB: &[u8] = include_bytes!("../circuits/evm_sig_26651203.link.pub");

/// Word `k` (four little-endian limbs) of a copy's head words, as 32 big-endian bytes.
fn word_be(head: &[u8], k: usize) -> [u8; 32] {
    core::array::from_fn(|i| head[32 * k + 31 - i])
}

#[test]
fn evm_block_signatures_verify_against_the_receivers_macs() {
    let copies = parse_witnesses(WIT).unwrap();
    let n = copies.len();
    assert!(n >= 2);
    assert_eq!(BITS.len(), n * LINKED_BITS);
    assert_eq!(PUB.len(), n * 7 * 32);
    assert!(BITS.iter().all(|&b| b <= 1));
    let strings: Vec<Vec<bool>> = BITS.chunks_exact(LINKED_BITS).map(|c| c.iter().map(|&b| b == 1).collect()).collect();
    // Lean's linked bits of the signature circuit's words 1 to 6 are the sidecar's layout of the
    // same integers, and they are the public slots of the sidecar's input vector.
    for (c, head) in PUB.chunks_exact(7 * 32).enumerate() {
        let v = word_be(head, 6);
        assert!(v[..31].iter().all(|&b| b == 0) && v[31] <= 1);
        let bits = public_bits(&word_be(head, 1), &word_be(head, 2), &word_be(head, 3), &word_be(head, 4), &word_be(head, 5), v[31] == 1);
        assert_eq!(bits, strings[c], "copy {c}");
        for (t, &b) in bits.iter().enumerate() {
            let slot = copies[c][t];
            assert_eq!(slot == <FpSecp256k1 as dsig_sidecar::PrimeField>::ONE, b, "copy {c} slot {}", t + 1);
        }
    }

    let sc = linked::<FpSecp256k1>(n, CircleP256Profile::Everyday80, Destination::Offchain).unwrap();
    let Some(LinkedSlots::Parity { shape, .. }) = sc.link() else { panic!("a batch links by parity") };
    let mut rng = XofRng::from_seed([0x5e; 32]);
    let p2 = sc.commit_linked::<FpSecp256k1>(&copies, &[], &mut rng).unwrap().draw_phase2(b"binary root").unwrap();
    let ch = p2.link_challenge();
    let macs = receiver_macs(shape, &ch, &strings).unwrap();
    assert_eq!(p2.macs(), macs.as_slice());
    let proof = p2.finish().unwrap();
    assert_eq!(sc.verify_linked(&[], b"binary root", &macs, &proof).unwrap(), ch);

    // The MACs of bits that differ in one position of the last copy are other MACs, and the
    // proof does not verify against them.
    let mut other = strings.clone();
    other[n - 1][700] ^= true;
    let macs2 = receiver_macs(shape, &ch, &other).unwrap();
    assert_ne!(macs2, macs);
    assert!(sc.verify_linked(&[], b"binary root", &macs2, &proof).is_err());
    assert!(receiver_macs(shape, &ch, &strings[1..]).is_none());
}
