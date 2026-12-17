---
[package]
edition = "2024"
[dependencies]
bulletproofs = "=5.0.0"
curve25519-dalek = "=4.1.3"
merlin = "=3.0.0"
---
// Private stdin helper for consumer_bridge.py. The caller supplies trusted
// bases, a context digest, and either openings (prove) or points (verify).
use bulletproofs::{BulletproofGens, PedersenGens, RangeProof};
use curve25519_dalek::{ristretto::CompressedRistretto, scalar::Scalar};
use merlin::Transcript;
use std::io::{self, Read, Write};

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut word = || {
        let mut raw = [0u8; 32];
        input.read_exact(&mut raw).unwrap();
        raw
    };
    let pc = PedersenGens {
        B: CompressedRistretto(word()).decompress().unwrap(),
        B_blinding: CompressedRistretto(word()).decompress().unwrap(),
    };
    let mut transcript = Transcript::new(b"epoch27/consumer-bridge/ranges/v1");
    transcript.append_message(b"statement", &word());
    let mut rest = Vec::new();
    input.read_to_end(&mut rest)?;
    let m: usize = std::env::args().nth(2).unwrap().parse().unwrap();
    assert!(m.is_power_of_two());
    let bp = BulletproofGens::new(32, m);
    match std::env::args().nth(1).as_deref() {
        Some("prove") => {
            assert_eq!(rest.len(), m * 36);
            let (values, blinds): (Vec<_>, Vec<_>) = rest.chunks_exact(36).map(|v| {
                let value = u32::from_le_bytes(v[..4].try_into().unwrap());
                let blind = Scalar::from_canonical_bytes(v[4..].try_into().unwrap()).unwrap();
                (u64::from(value), blind)
            }).unzip();
            let (proof, _) = RangeProof::prove_multiple(
                &bp, &pc, &mut transcript, &values, &blinds, 32,
            ).unwrap();
            io::stdout().write_all(&proof.to_bytes())
        }
        Some("verify") => {
            let (points, bytes) = rest.split_at(m * 32);
            let commitments: Vec<_> = points.chunks_exact(32)
                .map(|v| CompressedRistretto(v.try_into().unwrap()))
                .collect();
            let valid = RangeProof::from_bytes(bytes)
                .and_then(|p| p.verify_multiple(&bp, &pc, &mut transcript, &commitments, 32))
                .is_ok();
            io::stdout().write_all(&[u8::from(valid)])
        }
        _ => panic!("expected prove or verify"),
    }
}
