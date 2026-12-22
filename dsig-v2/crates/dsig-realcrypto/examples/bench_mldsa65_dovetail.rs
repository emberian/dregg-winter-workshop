// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of `B` ML-DSA-65 verifications in one `OuterLab71` opening
//! ([`dsig_realcrypto::mldsa65_dovetail`]): proof bytes by part, bytes per signature (proof plus the
//! 48-byte `c̃` each record carries), and setup / witness / prove / verify milliseconds, beside
//! FIPS 204 verification of the same signatures one by one.
//!
//! `cargo run --profile measure -p dsig-realcrypto --example bench_mldsa65_dovetail [B ...]`

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_realcrypto::mldsa65::{self, CTILDE_BYTES, Signature};
use dsig_realcrypto::mldsa65_dovetail::{PublicRecord, Statement, params, prove_table, verify, witness_table};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

const CTX: &[u8] = b"dsig/mldsa65-dovetail/bench";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let sizes = if args.is_empty() { vec![1, 8, 32, 128] } else { args };
    println!(
        "{:>5} {:>8} {:>8} {:>7} {:>6} {:>8} {:>9} {:>9} {:>8} {:>9} {:>9} {:>9} {:>9} {:>9}",
        "B", "gkr B", "red B", "quot B", "C' B", "open B", "total B", "B/sig", "native", "setup", "witness", "prove",
        "verify", "fips ms"
    );
    for b in sizes {
        assert!(b.is_power_of_two());
        let mut pks = Vec::new();
        let mut msgs = Vec::new();
        let mut sigs = Vec::new();
        for i in 0..b {
            let mut seed = [0u8; 32];
            seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
            let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from(seed));
            let pk = sk.verifying_key().encode().as_slice().to_vec();
            let msg = format!("transfer {i}").into_bytes();
            let sig = sk.sign_deterministic(&msg, CTX).expect("context fits").encode().as_slice().to_vec();
            pks.push(pk);
            msgs.push(msg);
            sigs.push(sig);
        }
        let t = Instant::now();
        for i in 0..b {
            assert!(mldsa65::verify(&pks[i], &msgs[i], CTX, &sigs[i]));
        }
        let fips_ms = ms(t);

        let decoded: Vec<Signature> = sigs.iter().map(|s| Signature::from_bytes(s).unwrap()).collect();
        let records = (0..b)
            .map(|i| {
                let m_prime = mldsa65::format_message(&msgs[i], CTX).unwrap();
                PublicRecord::new(&pks[i], &m_prime, decoded[i].c_tilde).expect("two SampleInBall blocks")
            })
            .collect();
        let st = Statement::new(records);

        let t = Instant::now();
        let prm = params(b, [0x5a; 32]).unwrap();
        let setup_ms = ms(t);
        let t = Instant::now();
        let bits = witness_table(&st, &decoded).unwrap();
        let witness_ms = ms(t);
        let t = Instant::now();
        let (root, proof) = prove_table(&prm, &st, &bits, [0x5b; 32], &mut BinTranscript::new(b"bench")).unwrap();
        let prove_ms = ms(t);
        let t = Instant::now();
        verify(&prm, &root, &st, &proof, &mut BinTranscript::new(b"bench")).unwrap();
        let verify_ms = ms(t);

        let parts = proof.bytes();
        let total = proof.to_bytes().len() + root.to_wire_bytes().len();
        let per_sig = (total + b * CTILDE_BYTES) as f64 / b as f64;
        println!(
            "{:>5} {:>8} {:>8} {:>7} {:>6} {:>8} {:>9} {:>9.0} {:>8} {:>9.0} {:>9.1} {:>9.1} {:>9.1} {:>9.1}",
            b,
            parts.gkr,
            parts.reduction,
            parts.quotients,
            parts.lift,
            parts.opening,
            total,
            per_sig,
            mldsa65::SIG_BYTES,
            setup_ms,
            witness_ms,
            prove_ms,
            verify_ms,
            fips_ms
        );
    }
}
