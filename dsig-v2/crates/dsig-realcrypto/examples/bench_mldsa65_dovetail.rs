// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of `B` ML-DSA-65 verifications in one `OuterLab71` opening
//! ([`dsig_realcrypto::mldsa65_dovetail`]): proof bytes by part, bytes per signature (proof plus the
//! 48-byte `c̃` each record carries), and setup / witness / prove / verify milliseconds, beside
//! FIPS 204 verification of the same signatures one by one.
//!
//! `cargo run --profile measure -p dsig-realcrypto --example bench_mldsa65_dovetail --tier everyday80|standard128 [--keys N] [B ...]`
//!
//! `--tier` is the opening's `Ring71` level ([`SecurityTier`]); the bench has no default one.
//! `--keys N`: the records are signed by `N` keys in turn (a wallet's devices); without it every
//! record has its own key. `statement` is the verifier's work before the proof: each distinct
//! key's `tr`, `ExpandA` and `NTT(t1)`, and each record's `μ` and `SampleInBall`. The last columns
//! split `verify`: the hash (GKR, reduction, lift checks), the keys' weights, the form's powers and
//! right-hand side, the form at the opening's point, and the opening. `id` is a digest of the
//! proof's bytes.

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::keccak::shake256;
use dsig_realcrypto::mldsa65::{self, CTILDE_BYTES, Signature};
use dsig_realcrypto::mldsa65_dovetail::{
    KeyData, PublicRecord, SecurityTier, Statement, params, prove_table, verify_timed, witness_table,
};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

const CTX: &[u8] = b"dsig/mldsa65-dovetail/bench";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn main() {
    let mut keys_arg = None;
    let mut tier = None;
    let mut sizes = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--keys" {
            keys_arg = args.next().and_then(|n| n.parse::<usize>().ok());
        } else if a == "--tier" {
            tier = match args.next().as_deref() {
                Some("everyday80") => Some(SecurityTier::Everyday80),
                Some("standard128") => Some(SecurityTier::Standard128),
                _ => None,
            };
        } else if let Ok(b) = a.parse::<usize>() {
            sizes.push(b);
        }
    }
    let Some(tier) = tier else {
        eprintln!("usage: bench_mldsa65_dovetail --tier everyday80|standard128 [--keys N] [B ...]");
        std::process::exit(2);
    };
    if sizes.is_empty() {
        sizes = vec![1, 8, 32, 128];
    }
    println!("OuterLab71 opening at {tier:?}");
    println!(
        "{:>5} {:>5} {:>8} {:>8} {:>7} {:>6} {:>8} {:>9} {:>9} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8} | {:>7} {:>7} {:>7} {:>7} {:>7} | {:>16}",
        "B", "keys", "gkr B", "red B", "quot B", "C' B", "open B", "total B", "B/sig", "setup", "witness", "prove",
        "statemt", "verify", "fips ms", "hash", "keys", "form", "at", "opening", "id"
    );
    for b in sizes {
        assert!(b.is_power_of_two());
        let nkeys = keys_arg.unwrap_or(b).clamp(1, b);
        let sks: Vec<_> = (0..nkeys)
            .map(|i| {
                let mut seed = [0u8; 32];
                seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
                ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from(seed))
            })
            .collect();
        let pks: Vec<Vec<u8>> = sks.iter().map(|sk| sk.verifying_key().encode().as_slice().to_vec()).collect();
        let mut msgs = Vec::new();
        let mut sigs = Vec::new();
        for i in 0..b {
            let msg = format!("transfer {i}").into_bytes();
            sigs.push(sks[i % nkeys].sign_deterministic(&msg, CTX).expect("context fits").encode().as_slice().to_vec());
            msgs.push(msg);
        }
        let t = Instant::now();
        for i in 0..b {
            assert!(mldsa65::verify(&pks[i % nkeys], &msgs[i], CTX, &sigs[i]));
        }
        let fips_ms = ms(t);

        let decoded: Vec<Signature> = sigs.iter().map(|s| Signature::from_bytes(s).unwrap()).collect();
        let t = Instant::now();
        let keys: Vec<_> = pks.iter().map(|pk| KeyData::new(pk).unwrap()).collect();
        let records = (0..b)
            .map(|i| {
                let m_prime = mldsa65::format_message(&msgs[i], CTX).unwrap();
                PublicRecord::for_key(&keys[i % nkeys], &m_prime, decoded[i].c_tilde).expect("two SampleInBall blocks")
            })
            .collect();
        let st = Statement::new(records);
        let statement_ms = ms(t);
        assert_eq!(st.distinct_keys(), nkeys);

        let t = Instant::now();
        let prm = params(b, tier, [0x5a; 32]).unwrap();
        let setup_ms = ms(t);
        let t = Instant::now();
        let bits = witness_table(&st, &decoded).unwrap();
        let witness_ms = ms(t);
        let t = Instant::now();
        let (root, proof) = prove_table(&prm, &st, &bits, [0x5b; 32], &mut BinTranscript::new(b"bench")).unwrap();
        let prove_ms = ms(t);
        // The best of five runs, with that run's parts.
        let mut best = (f64::INFINITY, Default::default());
        for _ in 0..5 {
            let t = Instant::now();
            let times = verify_timed(&prm, &root, &st, &proof, &mut BinTranscript::new(b"bench")).unwrap();
            let total = ms(t);
            if total < best.0 {
                best = (total, times);
            }
        }
        let (verify_ms, vt) = best;

        let parts = proof.bytes();
        let wire = proof.to_bytes();
        let mut id = [0u8; 8];
        shake256(&wire, &mut id);
        let total = wire.len() + root.to_wire_bytes().len();
        let per_sig = (total + b * CTILDE_BYTES) as f64 / b as f64;
        println!(
            "{:>5} {:>5} {:>8} {:>8} {:>7} {:>6} {:>8} {:>9} {:>9.0} {:>8.0} {:>8.1} {:>8.1} {:>8.1} {:>8.1} {:>8.1} | {:>7.2} {:>7.2} {:>7.2} {:>7.2} {:>7.2} | {:016x}",
            b,
            nkeys,
            parts.gkr,
            parts.reduction,
            parts.quotients,
            parts.lift,
            parts.opening,
            total,
            per_sig,
            setup_ms,
            witness_ms,
            prove_ms,
            statement_ms,
            verify_ms,
            fips_ms,
            vt.hash,
            vt.keys,
            vt.form,
            vt.weight_at,
            vt.opening,
            u64::from_le_bytes(id)
        );
    }
}
