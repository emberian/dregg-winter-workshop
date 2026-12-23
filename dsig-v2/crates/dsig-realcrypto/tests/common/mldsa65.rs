// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FIPS 204 vectors of `kat/mldsa65.kat.txt` as statements and witnesses of the ML-DSA-65 circuits.

use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{PK_BYTES, SIG_BYTES, format_message, verify_trace};
use dsig_realcrypto::mldsa65_circuit::{Choices, Statement};

pub struct Kat {
    pub pk: Vec<u8>,
    pub m_prime: Vec<u8>,
    pub sig: Vec<u8>,
}

fn field(s: &str) -> Vec<u8> {
    if s == "-" { Vec::new() } else { hex(s) }
}

pub fn kats() -> Vec<Kat> {
    include_str!("../kat/mldsa65.kat.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            assert_eq!(f.len(), 5, "malformed KAT line");
            let (msg, ctx) = (field(f[2]), field(f[3]));
            let m_prime = match f[0] {
                "pure" => format_message(&msg, &ctx).expect("context length"),
                "internal" => msg,
                m => panic!("unknown mode {m}"),
            };
            let k = Kat { pk: field(f[1]), m_prime, sig: field(f[4]) };
            assert_eq!((k.pk.len(), k.sig.len()), (PK_BYTES, SIG_BYTES));
            k
        })
        .collect()
}

/// The statement and honest choices of KAT `i`.
pub fn instance(i: usize) -> (Statement, Choices) {
    let k = &kats()[i];
    let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
    let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
    assert_eq!(st.mu, tr.mu);
    (st, Choices::honest(&tr))
}
