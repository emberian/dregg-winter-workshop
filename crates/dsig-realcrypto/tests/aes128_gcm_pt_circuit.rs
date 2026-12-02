//! `Aes128GcmPtCircuit`: HVZK proofs of AES-128-GCM with the plaintext constrained and
//! selectively disclosed, against the Lean-emitted `aes128GcmPtDescriptor m n`.
//!
//! Tests named `pt_layout_*` interpret the pinned descriptor on assignments without proving;
//! tests named `pt_prove_*` prove and verify.

use std::collections::{BTreeSet, HashMap};
use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{PiopDescriptor, Witness, ZkVerifyError, verify_zk_closed};
use dsig_realcrypto::aes128_gcm::{Aes128, Aes128Gcm};
use dsig_realcrypto::aes128_gcm_circuit::*;
use dsig_realcrypto::hex;

struct Kat {
    key: [u8; 16],
    iv: [u8; 12],
    aad: Vec<u8>,
    pt: Vec<u8>,
    ct: Vec<u8>,
    tag: [u8; 16],
}

fn kat(key: &str, iv: &str, aad: &str, pt: &str, ct: &str, tag: &str) -> Kat {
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
fn case2() -> Kat {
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
fn case4() -> Kat {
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

/// A 13-byte message under a key of distinct bytes, sealed by the reference cipher: `m = 2`,
/// `n = 1`, the last three bytes of the counter block absent.
fn short13() -> Kat {
    let key: [u8; 16] = core::array::from_fn(|i| (37 * i + 11) as u8);
    let iv: [u8; 12] = core::array::from_fn(|i| (91 * i + 5) as u8);
    let pt: Vec<u8> = (0..13).map(|i| (29 * i + 200) as u8).collect();
    let (ct, tag) = Aes128Gcm::new(&key).seal(&iv, &[], &pt);
    Kat { key, iv, aad: Vec::new(), pt, ct, tag }
}

/// What `wit` violates, read off `desc` by interpreting its gates and buses: every `(gate, row)`
/// whose polynomial is nonzero, and every bus whose signed tuple multiset does not cancel.
fn violations(desc: &PiopDescriptor, wit: &Witness) -> (BTreeSet<(String, usize)>, BTreeSet<String>) {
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

fn at(rows: &[(&str, usize)]) -> BTreeSet<(String, usize)> {
    rows.iter().map(|(g, r)| (g.to_string(), *r)).collect()
}

fn named(buses: &[&str]) -> BTreeSet<String> {
    buses.iter().map(|b| b.to_string()).collect()
}

struct Fixture {
    k: Kat,
    c: &'static Aes128GcmPtCircuit,
    disclosure: Vec<Option<u8>>,
    rng: XofRng,
}

impl Fixture {
    /// The vector `k` with plaintext bytes `positions` disclosed.
    fn new(k: Kat, positions: &[usize], seed: u8) -> Self {
        let c = Aes128GcmPtCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
        let disclosure = disclose(&k.pt, positions).expect("positions inside the message");
        Self { k, c, disclosure, rng: XofRng::from_seed([seed; 32]) }
    }

    fn honest(&self) -> Aes128GcmPtTrace {
        self.c.trace(&self.k.key, &self.k.iv, &self.k.aad, &self.k.ct, &self.disclosure).expect("matching shape")
    }

    fn violations(&self, tr: &Aes128GcmPtTrace) -> (BTreeSet<(String, usize)>, BTreeSet<String>) {
        violations(self.c.descriptor(), &self.c.witness(tr))
    }

    /// Prove `tr` and verify against the fixture's statement with the tag and disclosure `tr` claims.
    fn prove_then_verify(&mut self, tr: &Aes128GcmPtTrace) -> Result<(), Aes128GcmError> {
        let proof = self.c.prove_trace(tr, &mut self.rng);
        self.c.verify(&self.k.iv, &self.k.aad, &self.k.ct, &tr.tag.tag, &tr.disclosure, &proof)
    }
}

fn zerocheck(table: &str) -> Result<(), Aes128GcmError> {
    Err(Aes128GcmError::Verify(ZkVerifyError::Zerocheck { table: table.into() }))
}

const CHANNEL_BALANCE: Result<(), Aes128GcmError> = Err(Aes128GcmError::Verify(ZkVerifyError::ChannelBalance));

/// The counter-mode trace of `f` with block 0 encrypting counter `3` instead of `2`, and its
/// plaintext the ciphertext XOR that keystream.
fn wrong_counter_trace(f: &Fixture) -> Aes128GcmPtTrace {
    let honest = f.honest();
    let mut counters: Vec<u32> = (0..f.c.ctr_blocks() as u32).map(|c| c + 2).collect();
    counters[0] = 3;
    f.c.trace_with(honest.tag, Aes128::new(&f.k.key).round_keys(), &f.k.iv, &f.k.ct, &f.disclosure, &counters)
}

#[test]
fn pt_layout_shapes() {
    for (k, m, n, ctr_rows) in [(case2(), 2, 1, 16), (case4(), 7, 4, 64), (short13(), 2, 1, 16)] {
        let c = Aes128GcmPtCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
        assert_eq!((c.blocks(), c.ctr_blocks(), c.ctr_rows()), (m, n, ctr_rows));
    }
    // 20 bytes of AAD and 17 of ciphertext: `m = 5`, no pinned shape.
    assert_eq!(Aes128GcmPtCircuit::for_message(&[0; 20], &[0; 17]).err(), Some(Aes128GcmError::UnsupportedBlocks(5)));
    // `m = 4` with 20 bytes of AAD holds one ciphertext block; 16 bytes of AAD and 32 of
    // ciphertext also make `m = 4` but need two.
    assert!(Aes128GcmPtCircuit::for_message(&[0; 20], &[0; 16]).is_ok());
    assert_eq!(
        Aes128GcmPtCircuit::for_message(&[0; 16], &[0; 32]).err(),
        Some(Aes128GcmError::CiphertextBlocks { circuit: 1, message: 2 })
    );
    assert_eq!(disclose(&[1, 2, 3], &[3]).err(), Some(Aes128GcmError::DisclosureLength { disclosure: 4, ciphertext: 3 }));
    assert_eq!(
        disclose(&[1, 2, 3], &[0, usize::MAX]).err(),
        Some(Aes128GcmError::DisclosureLength { disclosure: usize::MAX, ciphertext: 3 })
    );
}

#[test]
fn pt_layout_honest_traces_violate_nothing_and_hold_the_plaintext() {
    for (k, positions) in [(case2(), vec![0, 5, 15]), (case4(), vec![3, 17, 18, 19, 59]), (short13(), vec![1, 2, 3])] {
        let f = Fixture::new(k, &positions, 1);
        let tr = f.honest();
        assert_eq!(tr.plaintext(), f.k.pt, "the committed plaintext is the vector's");
        assert_eq!(tr.tag.tag, f.k.tag, "the trace computes the vector's tag");
        assert_eq!(f.violations(&tr), (at(&[]), named(&[])));
    }
}

#[test]
fn pt_layout_padding_bytes_of_the_last_block_are_free() {
    // `short13`: bytes 13..16 of the block are absent (`cm = 0`), so their plaintext bits are
    // constrained only to be bits.
    let f = Fixture::new(short13(), &[1, 2, 3], 2);
    let mut tr = f.honest();
    tr.ctr[LAST_ROUND].pt[14] ^= 0xa5;
    assert_eq!(f.violations(&tr), (at(&[]), named(&[])));
    assert_eq!(tr.plaintext(), f.k.pt);
}

#[test]
fn pt_layout_regression_wrong_disclosed_byte() {
    // The disclosure claims plaintext byte 2 is other than it is. Only `c_dp2` on row 10 fails.
    let f = Fixture::new(short13(), &[1, 2, 3], 3);
    let mut tr = f.honest();
    tr.disclosure[2] = Some(f.k.pt[2] ^ 1);
    assert_eq!(f.violations(&tr), (at(&[("c_dp2", 10)]), named(&[])));
}

/// A disclosure of byte 14 of the 13-byte message, with the plaintext bits the honest trace
/// leaves there (`0`). `disclose` and `public_inputs` refuse it; it is set on the trace directly.
fn disclose_absent_byte(tr: &mut Aes128GcmPtTrace) {
    assert_eq!(tr.ct.len(), 13);
    tr.disclosure = vec![None; 15];
    tr.disclosure[14] = Some(tr.ctr[LAST_ROUND].pt[14]);
}

#[test]
fn pt_layout_regression_disclosed_byte_outside_the_ciphertext() {
    // `c_dp14` holds (the disclosed value is the committed bits); only `c_dx14` on row 10 fails.
    let f = Fixture::new(short13(), &[], 7);
    let mut tr = f.honest();
    disclose_absent_byte(&mut tr);
    assert_eq!(f.violations(&tr), (at(&[("c_dx14", 10)]), named(&[])));
}

#[test]
fn pt_layout_regression_plaintext_not_matching_the_keystream() {
    // Plaintext byte 4 (not disclosed) has bit 0 flipped. Only `c_ct4` on row 10 fails.
    let f = Fixture::new(short13(), &[1, 2, 3], 4);
    let mut tr = f.honest();
    tr.ctr[LAST_ROUND].pt[4] ^= 1;
    assert_ne!(tr.plaintext(), f.k.pt);
    assert_eq!(f.violations(&tr), (at(&[("c_ct4", 10)]), named(&[])));
}

#[test]
fn pt_layout_regression_wrong_counter() {
    // Block 0 encrypts counter 3 instead of 2 and its plaintext follows that keystream. The
    // counters differ only in bit 0 of byte 15: only `c_in120` on row 0 fails. Nothing is
    // disclosed, so the forged plaintext answers to no other claim.
    let f = Fixture::new(short13(), &[], 5);
    let tr = wrong_counter_trace(&f);
    assert_ne!(tr.plaintext(), f.k.pt);
    assert_eq!(f.violations(&tr), (at(&[("c_in120", 0)]), named(&[])));
}

#[test]
fn pt_layout_regression_round_key_table_not_the_key_schedule() {
    // `rk` and every `ctr` row use round key 5 with bit 0 flipped, consistently, and the
    // plaintext follows that keystream. The tag check is untouched; only the pull `rk_rnd`
    // (round keys of `aes` into `rk`) fails. Nothing is disclosed.
    let f = Fixture::new(short13(), &[], 6);
    let honest = f.honest();
    let mut keys = *Aes128::new(&f.k.key).round_keys();
    keys[5][0] ^= 1;
    let tr = f.c.trace_with(honest.tag, &keys, &f.k.iv, &f.k.ct, &f.disclosure, &[2]);
    assert_ne!(tr.plaintext(), f.k.pt);
    assert_eq!(f.violations(&tr), (at(&[]), named(&["rk_rnd"])));
}

#[test]
fn pt_layout_regression_key_row_of_rk_not_the_key() {
    // `rk` row 0 and the key of `ctr` row 0 are the key with bit 0 flipped; the block is
    // encrypted under it. Only the pull `rk_r0` (the key of `aes` into `rk`) fails.
    let f = Fixture::new(short13(), &[], 8);
    let honest = f.honest();
    let mut keys = *Aes128::new(&f.k.key).round_keys();
    keys[0][0] ^= 1;
    let tr = f.c.trace_with(honest.tag, &keys, &f.k.iv, &f.k.ct, &f.disclosure, &[2]);
    assert_ne!(tr.plaintext(), f.k.pt);
    assert_eq!(f.violations(&tr), (at(&[]), named(&["rk_r0"])));
}

/// Prove the vector with `positions` disclosed, verify, and print sizes and wall-clock times
/// (single runs on whatever machine runs the tests: not a benchmark).
fn prove_and_verify(label: &str, k: &Kat, positions: &[usize], seed: u8) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let c = Aes128GcmPtCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
    let t0 = Instant::now();
    let (proof, tag, disclosure) = prove_plaintext(&k.key, &k.iv, &k.aad, &k.ct, positions, &mut rng).expect("pinned shape");
    let t_prove = t0.elapsed();
    assert_eq!(tag, k.tag, "the trace computes the vector's tag");
    assert_eq!(disclosure, disclose(&k.pt, positions).expect("positions"), "the disclosure holds the vector's bytes");
    let t1 = Instant::now();
    verify_plaintext(&k.iv, &k.aad, &k.ct, &k.tag, &disclosure, &proof).expect("honest proof verifies");
    let t_verify = t1.elapsed();
    println!(
        "aes128_gcm_pt {label}: m = {}, n = {}, proof {} bytes, prove {:?}, verify {:?}, rows {:?}",
        c.blocks(),
        c.ctr_blocks(),
        proof.to_bytes().len(),
        t_prove,
        t_verify,
        c.table_rows()
    );
}

#[test]
fn pt_prove_honest_gcm_test_case_2() {
    prove_and_verify("GCM test case 2", &case2(), &[0, 5, 15], 11);
}

#[test]
fn pt_prove_honest_gcm_test_case_4() {
    prove_and_verify("GCM test case 4", &case4(), &[3, 17, 18, 19, 59], 12);
}

#[test]
fn pt_prove_honest_short_message() {
    prove_and_verify("13 bytes", &short13(), &[1, 2, 3], 13);
}

#[test]
fn pt_prove_regression_wrong_disclosed_byte() {
    // A statement disclosing another byte than the proved one changes the transcript; the
    // verifier stops at the first relation it replays, the `aes` zerocheck.
    let mut f = Fixture::new(short13(), &[1, 2, 3], 14);
    let tr = f.honest();
    let proof = f.c.prove_trace(&tr, &mut f.rng);
    let mut claim = f.disclosure.clone();
    claim[2] = Some(f.k.pt[2] ^ 1);
    assert_eq!(f.c.verify(&f.k.iv, &f.k.aad, &f.k.ct, &f.k.tag, &claim, &proof), zerocheck(AES_TABLE));
    // A prover who commits to the wrong disclosure from the start fails gate `c_dp2` of `ctr`.
    let mut tr = f.honest();
    tr.disclosure = claim;
    assert_eq!(f.prove_then_verify(&tr), zerocheck(CTR_TABLE));
}

#[test]
fn pt_prove_regression_plaintext_not_matching_the_keystream() {
    let mut f = Fixture::new(short13(), &[1, 2, 3], 15);
    let mut tr = f.honest();
    tr.ctr[LAST_ROUND].pt[4] ^= 1;
    assert_eq!(f.prove_then_verify(&tr), zerocheck(CTR_TABLE));
}

#[test]
fn pt_prove_regression_wrong_counter() {
    let mut f = Fixture::new(short13(), &[], 16);
    let tr = wrong_counter_trace(&f);
    assert_eq!(f.prove_then_verify(&tr), zerocheck(CTR_TABLE));
}

#[test]
fn pt_prove_regression_round_key_table_not_the_key_schedule() {
    let mut f = Fixture::new(short13(), &[], 17);
    let honest = f.honest();
    let mut keys = *Aes128::new(&f.k.key).round_keys();
    keys[5][0] ^= 1;
    let tr = f.c.trace_with(honest.tag, &keys, &f.k.iv, &f.k.ct, &f.disclosure, &[2]);
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);
}

#[test]
fn pt_prove_regression_disclosed_byte_outside_the_ciphertext() {
    // The statement API refuses the disclosure; the public columns the witness carries reach the
    // closed verifier, which fails the `ctr` zerocheck (`c_dx14`).
    let mut f = Fixture::new(short13(), &[], 18);
    let mut tr = f.honest();
    disclose_absent_byte(&mut tr);
    let proof = f.c.prove_trace(&tr, &mut f.rng);
    assert_eq!(
        f.c.verify(&f.k.iv, &f.k.aad, &f.k.ct, &f.k.tag, &tr.disclosure, &proof),
        Err(Aes128GcmError::DisclosureLength { disclosure: 15, ciphertext: 13 })
    );
    let public = f.c.witness(&tr).public_inputs();
    assert_eq!(
        verify_zk_closed(&public, &proof, &mut Transcript::new(PT_PROTOCOL)),
        Err(ZkVerifyError::Zerocheck { table: CTR_TABLE.into() })
    );
}

#[test]
fn pt_prove_regression_key_row_of_rk_not_the_key() {
    let mut f = Fixture::new(short13(), &[], 19);
    let honest = f.honest();
    let mut keys = *Aes128::new(&f.k.key).round_keys();
    keys[0][0] ^= 1;
    let tr = f.c.trace_with(honest.tag, &keys, &f.k.iv, &f.k.ct, &f.disclosure, &[2]);
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);
}
