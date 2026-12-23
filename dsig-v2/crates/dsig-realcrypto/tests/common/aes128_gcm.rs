// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the tests of the two AES-128-GCM descriptors share: vectors, and the constraints an assignment
//! violates.

use std::collections::{BTreeSet, HashMap};

use dsig_field::Fp;
use dsig_piop::ir::ColumnKind;
use dsig_piop::{PiopDescriptor, Witness, ZkVerifyError};
use dsig_realcrypto::aes128_gcm_circuit::Aes128GcmError;
use dsig_realcrypto::hex;

pub struct Kat {
    pub key: [u8; 16],
    pub iv: [u8; 12],
    pub aad: Vec<u8>,
    pub pt: Vec<u8>,
    pub ct: Vec<u8>,
    pub tag: [u8; 16],
}

pub fn kat(key: &str, iv: &str, aad: &str, pt: &str, ct: &str, tag: &str) -> Kat {
    let field = |s: &str| if s == "-" { Vec::new() } else { hex(s) };
    Kat {
        key: field(key).try_into().expect("key"),
        iv: field(iv).try_into().expect("iv"),
        aad: field(aad),
        pt: field(pt),
        ct: field(ct),
        tag: field(tag).try_into().expect("tag"),
    }
}

/// GCM specification test case 2: no AAD, one block, `m = 2`, `n = 1`.
pub fn case2() -> Kat {
    kat(
        "00000000000000000000000000000000",
        "000000000000000000000000",
        "-",
        "00000000000000000000000000000000",
        "0388dace60b6a392f328c2b971b2fe78",
        "ab6e47d42cec13bdf53a67b21257bddf",
    )
}

/// GCM specification test case 4: 20 bytes of AAD, 60 bytes of plaintext, `m = 7`, `n = 4`.
pub fn case4() -> Kat {
    kat(
        "feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "feedfacedeadbeeffeedfacedeadbeefabaddad2",
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72\
         1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
        "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\
         21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
        "5bc94fbc3221a5db94fae95ae7121a47",
    )
}

/// What `wit` violates, read off `desc` by interpreting its gates and buses: every `(gate, row)`
/// whose polynomial is nonzero, and every bus whose signed tuple multiset does not cancel.
pub fn violations(desc: &PiopDescriptor, wit: &Witness) -> (BTreeSet<(String, usize)>, BTreeSet<String>) {
    let cols: Vec<Vec<Vec<Fp>>> = desc
        .tables()
        .iter()
        .map(|t| {
            (0..t.columns().len())
                .map(|i| match t.columns()[i].kind() {
                    ColumnKind::Preprocessed => t.preprocessed_values(i).expect("preprocessed"),
                    _ => wit.get(t.name(), t.columns()[i].name()).expect("assigned").to_vec(),
                })
                .collect()
        })
        .collect();
    let mut gates = BTreeSet::new();
    for g in desc.poly_gates() {
        let col = &cols[g.table()];
        for r in 0..desc.tables()[g.table()].rows() {
            if g.expr().eval(|i| col[i][r]) != Fp::ZERO {
                gates.insert((g.name().to_string(), r));
            }
        }
    }
    let mut buses = BTreeSet::new();
    for b in desc.buses() {
        let mut sum: HashMap<Vec<u64>, Fp> = HashMap::new();
        for term in b.terms() {
            let col = &cols[term.table()];
            for r in 0..desc.tables()[term.table()].rows() {
                let n = term.numerator().eval(|i| col[i][r]);
                if n != Fp::ZERO {
                    *sum.entry(term.tuple().iter().map(|e| e.eval(|i| col[i][r]).value()).collect()).or_insert(Fp::ZERO) += n;
                }
            }
        }
        if sum.values().any(|n| *n != Fp::ZERO) {
            buses.insert(b.name().to_string());
        }
    }
    (gates, buses)
}

pub fn at(rows: &[(&str, usize)]) -> BTreeSet<(String, usize)> {
    rows.iter().map(|(g, r)| (g.to_string(), *r)).collect()
}

pub fn named(buses: &[&str]) -> BTreeSet<String> {
    buses.iter().map(|b| b.to_string()).collect()
}

pub fn zerocheck(table: &str) -> Result<(), Aes128GcmError> {
    Err(Aes128GcmError::Verify(ZkVerifyError::Zerocheck { table: table.into() }))
}

pub const CHANNEL_BALANCE: Result<(), Aes128GcmError> = Err(Aes128GcmError::Verify(ZkVerifyError::ChannelBalance));
