//! `aes128_gcm_circuit`: HVZK proofs of AES-128-GCM tags against the Lean-emitted descriptors.

use std::collections::{BTreeSet, HashMap};
use std::time::Instant;

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_piop::ir::ColumnKind;
use dsig_realcrypto::aes128_gcm::{Aes128, Aes128Gcm, gf256_mul, sbox_table};
use dsig_realcrypto::aes128_gcm_circuit::*;
use dsig_realcrypto::hex;

struct Kat {
    key: [u8; 16],
    iv: [u8; 12],
    aad: Vec<u8>,
    ct: Vec<u8>,
    tag: [u8; 16],
}

fn kat(key: &str, iv: &str, aad: &str, ct: &str, tag: &str) -> Kat {
    let field = |s: &str| if s == "-" { Vec::new() } else { hex(s) };
    Kat {
        key: field(key).try_into().expect("key"),
        iv: field(iv).try_into().expect("iv"),
        aad: field(aad),
        ct: field(ct),
        tag: field(tag).try_into().expect("tag"),
    }
}

/// Fields `key nonce aad pt ct tag` of the vector file.
fn file_kats() -> Vec<Kat> {
    include_str!("kat/aes128_gcm.kat.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            kat(f[0], f[1], f[2], f[4], f[5])
        })
        .collect()
}

/// GCM specification test case 2: no AAD, one ciphertext block, `m = 2`.
fn case2() -> Kat {
    kat(
        "00000000000000000000000000000000",
        "000000000000000000000000",
        "-",
        "0388dace60b6a392f328c2b971b2fe78",
        "ab6e47d42cec13bdf53a67b21257bddf",
    )
}

/// GCM specification test case 4: 20 bytes of AAD, 60 bytes of ciphertext, `m = 7`.
fn case4() -> Kat {
    kat(
        "feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "feedfacedeadbeeffeedfacedeadbeefabaddad2",
        "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\
         21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
        "5bc94fbc3221a5db94fae95ae7121a47",
    )
}

/// Prove with the key, verify against the vector's tag, and print sizes and wall-clock times
/// (single runs on whatever machine runs the tests: not a benchmark).
fn prove_and_verify(label: &str, k: &Kat, seed: u8) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let c = Aes128GcmCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
    let t0 = Instant::now();
    let (proof, tag) = prove(&k.key, &k.iv, &k.aad, &k.ct, &mut rng).expect("pinned shape");
    let t_prove = t0.elapsed();
    assert_eq!(tag, k.tag, "the trace computes the vector's tag");
    let t1 = Instant::now();
    verify(&k.iv, &k.aad, &k.ct, &k.tag, &proof).expect("honest proof verifies");
    let t_verify = t1.elapsed();
    println!(
        "aes128_gcm {label}: m = {}, proof {} bytes, prove {:?}, verify {:?}, rows {:?}",
        c.blocks(),
        proof.to_bytes().len(),
        t_prove,
        t_verify,
        c.table_rows()
    );
}

#[test]
fn trace_agrees_with_the_reference_cipher() {
    let k = case4();
    let c = Aes128GcmCircuit::for_message(&k.aad, &k.ct).expect("m = 7");
    let tr = c.trace(&k.key, &k.iv, &k.aad, &k.ct).expect("m = 7");
    let aes = Aes128::new(&k.key);
    let mut j0 = [0u8; 16];
    j0[..12].copy_from_slice(&k.iv);
    j0[15] = 1;
    assert_eq!(tr.aes[LAST_ROUND].h.o, aes.encrypt_block(&[0; 16]));
    assert_eq!(tr.aes[LAST_ROUND].j.o, aes.encrypt_block(&j0));
    assert_eq!(tr.tag, k.tag);
    assert_eq!(tr.x.len(), 16 * 7);
}

#[test]
fn honest_gcm_test_case_2_verifies() {
    prove_and_verify("GCM test case 2", &case2(), 1);
}

#[test]
fn honest_gcm_test_case_4_verifies() {
    prove_and_verify("GCM test case 4", &case4(), 2);
}

#[test]
fn honest_kat_file_vector_verifies() {
    // The third vector of the file: 20 bytes of AAD and 60 bytes of ciphertext, `m = 7`.
    let ks = file_kats();
    assert_eq!(ks.len(), 7);
    assert_eq!(ghash_blocks(&ks[2].aad, &ks[2].ct), 7);
    prove_and_verify("KAT file vector 3", &ks[2], 3);
}

#[test]
fn honest_two_aad_blocks_one_ciphertext_block_verifies() {
    // The `m = 4` shape has no vector in the file; the tag comes from the reference cipher.
    let (key, iv) = ([0x5a; 16], [0xc3; 12]);
    let (aad, pt) = ([0x17u8; 20], [0x2eu8; 9]);
    let (ct, tag) = Aes128Gcm::new(&key).seal(&iv, &aad, &pt);
    assert_eq!(ghash_blocks(&aad, &ct), 4);
    prove_and_verify("reference cipher, 20 + 9 bytes", &Kat { key, iv, aad: aad.to_vec(), ct, tag }, 5);
}

#[test]
fn block_counts_without_a_pinned_shape_are_refused() {
    // The fifth vector of the file has 13 bytes of AAD and one ciphertext byte: `m = 3`.
    let k = &file_kats()[4];
    assert_eq!(ghash_blocks(&k.aad, &k.ct), 3);
    let mut rng = XofRng::from_seed([4; 32]);
    assert_eq!(prove(&k.key, &k.iv, &k.aad, &k.ct, &mut rng).err(), Some(Aes128GcmError::UnsupportedBlocks(3)));
    let two = Aes128GcmCircuit::for_blocks(2).expect("m = 2");
    assert_eq!(two.trace(&k.key, &k.iv, &k.aad, &k.ct).err(), Some(Aes128GcmError::BlockCount { circuit: 2, message: 3 }));
}

fn zerocheck(table: &str) -> Result<(), Aes128GcmError> {
    Err(Aes128GcmError::Verify(ZkVerifyError::Zerocheck { table: table.into() }))
}

const CHANNEL_BALANCE: Result<(), Aes128GcmError> = Err(Aes128GcmError::Verify(ZkVerifyError::ChannelBalance));

/// What `tr` violates, read off the pinned descriptor by interpreting its gates and buses on the
/// assignment: every `(gate, row)` whose polynomial is nonzero, and every bus whose signed tuple
/// multiset does not cancel. This lets a falsifier state exactly which constraint family it breaks,
/// which the verifier's `Zerocheck { table }` does not.
fn violations(c: &Aes128GcmCircuit, tr: &Aes128GcmTrace) -> (BTreeSet<(String, usize)>, BTreeSet<String>) {
    let desc = c.descriptor();
    let wit = c.witness(tr);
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
    c: &'static Aes128GcmCircuit,
    rng: XofRng,
}

impl Fixture {
    fn new(k: Kat, seed: u8) -> Self {
        let c = Aes128GcmCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
        Self { k, c, rng: XofRng::from_seed([seed; 32]) }
    }

    fn honest(&self) -> Aes128GcmTrace {
        self.c.trace(&self.k.key, &self.k.iv, &self.k.aad, &self.k.ct).expect("matching shape")
    }

    /// Prove `tr` and verify against the fixture's `(iv, aad, ct)` and the tag `tr` claims.
    fn prove_then_verify(&mut self, tr: &Aes128GcmTrace) -> Result<(), Aes128GcmError> {
        let proof = self.c.prove_trace(tr, &mut self.rng);
        self.c.verify(&self.k.iv, &self.k.aad, &self.k.ct, &tr.tag, &proof)
    }
}

/// FIPS 197 §5.2: the round key after `k`, for round `round >= 1`, with `sub(round, j, x)` in
/// place of the S-box on byte `j` of the rotated last word.
fn next_round_key_with(k: &[u8; 16], round: usize, sub: &dyn Fn(usize, usize, u8) -> u8) -> [u8; 16] {
    let rcon = (1..round).fold(1u8, |rc, _| gf256_mul(rc, 2));
    let mut out = [0u8; 16];
    for i in 0..16 {
        out[i] = if i < 4 {
            k[i] ^ sub(round, i, k[12 + (i + 1) % 4]) ^ if i == 0 { rcon } else { 0 }
        } else {
            k[i] ^ out[i - 4]
        };
    }
    out
}

fn next_round_key(k: &[u8; 16], round: usize) -> [u8; 16] {
    next_round_key_with(k, round, &|_, _, x| sbox_table()[x as usize])
}

#[test]
fn honest_trace_violates_nothing() {
    for k in [case2(), case4()] {
        let f = Fixture::new(k, 9);
        assert_eq!(violations(f.c, &f.honest()), (at(&[]), named(&[])));
    }
}

#[test]
fn padding_rows_are_inert() {
    // `aes` rows 12..16 and `gh` rows 896..1024 (m = 7) carry no selector. The only relations
    // there are booleanity, `h_d`/`j_d` and `gh_z`/`gh_vn` (with `xb = 0`), and junk that keeps
    // those is accepted.
    let mut f = Fixture::new(case4(), 10);
    let mut tr = f.honest();
    for r in TAG_ROW + 1..AES_ROWS {
        let mut row = tr.aes[r - 6];
        row.k[0] ^= r as u8;
        row.h.s[3] = Fp::new(1 << 40);
        (row.mch, row.mfe, row.mhk) = (Fp::ZERO, Fp::ZERO, Fp::ZERO);
        tr.aes[r] = row;
    }
    for r in GH_STEPS * f.c.blocks()..f.c.gh_rows() {
        let src = tr.gh[r - 300];
        let z = if src.w >> 127 == 1 { src.zp ^ src.v } else { src.zp };
        tr.gh[r] = GhRow { z: z.to_be_bytes().map(|b| Fp::new(b as u64)), mch: Fp::ZERO, mnb: Fp::ZERO, mfs: Fp::ZERO, ..src };
    }
    assert_ne!(tr, f.honest());
    assert_eq!(f.prove_then_verify(&tr), Ok(()));
}

#[test]
fn regression_tampered_public_tag_rejected() {
    // The public columns are absorbed into the transcript before the first challenge, so a
    // statement other than the proved one changes every challenge and the verifier stops at the
    // first relation it replays, the `aes` zerocheck, whichever public value differs. The value
    // changed here is read by gate `tag9` on row 11 of `aes`.
    let mut f = Fixture::new(case2(), 11);
    let proof = f.c.prove_trace(&f.honest(), &mut f.rng);
    let mut tag = f.k.tag;
    tag[9] ^= 0x10;
    assert_eq!(f.c.verify(&f.k.iv, &f.k.aad, &f.k.ct, &tag, &proof), zerocheck(AES_TABLE));

    // A prover who commits to the wrong tag from the start has matching challenges and fails
    // gate `tag9` itself.
    let mut tr = f.honest();
    tr.tag = tag;
    assert_eq!(f.prove_then_verify(&tr), zerocheck(AES_TABLE));
}

#[test]
fn regression_tampered_public_ciphertext_bit_rejected() {
    // `xb` on row 43 of `gh` (ciphertext byte 5 is byte 5 of GHASH block 0), read by the gates
    // `gh_z*` through `x = w0 ^ xb`. The error names `aes`, not `gh`, for the reason given in
    // `regression_tampered_public_tag_rejected`.
    let mut f = Fixture::new(case2(), 12);
    let proof = f.c.prove_trace(&f.honest(), &mut f.rng);
    let mut ct = f.k.ct.clone();
    ct[5] ^= 0x10;
    assert_eq!(f.c.verify(&f.k.iv, &f.k.aad, &ct, &f.k.tag, &proof), zerocheck(AES_TABLE));

    // A prover who states the other ciphertext from the start, with the trace of the original,
    // fails `gh_z*` on row 43: the error names `gh`.
    let mut tr = f.honest();
    tr.x = ghash_input(&f.k.aad, &ct);
    f.k.ct = ct;
    assert_eq!(f.prove_then_verify(&tr), zerocheck(GH_TABLE));
}

#[test]
fn regression_tampered_public_iv_rejected() {
    // `iv17` on row 0 of `aes`, read by gate `j_in17`.
    let mut f = Fixture::new(case2(), 13);
    let proof = f.c.prove_trace(&f.honest(), &mut f.rng);
    let mut iv = f.k.iv;
    iv[2] ^= 2;
    assert_eq!(f.c.verify(&iv, &f.k.aad, &f.k.ct, &f.k.tag, &proof), zerocheck(AES_TABLE));

    // Stated from the start with the trace of the original IV: gate `j_in17` itself.
    let mut tr = f.honest();
    tr.iv = iv;
    f.k.iv = iv;
    assert_eq!(f.prove_then_verify(&tr), zerocheck(AES_TABLE));
}

#[test]
fn regression_flipped_sbox_output_bit_rejected() {
    // One bit of one S-box output flipped (`ht` round 5 byte 3, then `jt` round 10 byte 12), with
    // the rest of the round, every later round, `H`, GHASH, the tag and all multiplicities
    // computed from the flipped value. Every gate holds; the one violated relation is the pull
    // `sb_h3` (resp. `sb_j12`), whose pair `(x, y)` is not a row of `sbox`.
    let mut f = Fixture::new(case2(), 14);
    let honest = f.honest();
    let keys = *Aes128::new(&f.k.key).round_keys();
    for (site, pull) in [(SboxSite { user: SboxUser::H, round: 5, byte: 3 }, "sb_h3"), (SboxSite { user: SboxUser::J, round: 10, byte: 12 }, "sb_j12")] {
        let sub = |at: SboxSite, b: u8| sbox_table()[b as usize] ^ if at == site { 0x04 } else { 0 };
        let tr = f.c.trace_with(&keys, &f.k.iv, &honest.x, &sub);
        assert_ne!(tr.tag, honest.tag);
        assert_eq!(violations(f.c, &tr), (at(&[]), named(&[pull])));
        assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);
    }
}

#[test]
fn regression_forged_key_schedule_sbox_output_rejected() {
    // The key schedule's S-box output for byte 1 of round 3 is replaced by a wrong byte, the round
    // keys 3..10 follow the schedule from it, and both encryptions, GHASH, the tag and the
    // multiplicities are computed from those keys. Every gate holds (the key-schedule gates read
    // the committed `g`); the one violated relation is the pull `sb_k1`.
    let mut f = Fixture::new(case2(), 15);
    let honest = f.honest();
    let forged = |round: usize, j: usize, x: u8| sbox_table()[x as usize] ^ if (round, j) == (3, 1) { 0x40 } else { 0 };
    let mut keys = [[0u8; 16]; 11];
    keys[0] = f.k.key;
    for r in 1..=10 {
        keys[r] = next_round_key_with(&keys[r - 1], r, &forged);
    }
    let sub = |at: SboxSite, b: u8| match at.user {
        SboxUser::KeySchedule => forged(at.round, at.byte, b),
        _ => sbox_table()[b as usize],
    };
    let tr = f.c.trace_with(&keys, &f.k.iv, &honest.x, &sub);
    assert_ne!(tr.tag, honest.tag);
    assert_eq!(violations(f.c, &tr), (at(&[]), named(&["sb_k1"])));
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);
}

/// Rerun Algorithm 1 from row `from` of `gh` with `Z` entering that row replaced by `z`, then
/// the tag row, the tag and every multiplicity, so that the trace is consistent after `from`.
fn rerun_ghash_from(tr: &mut Aes128GcmTrace, from: usize, z: u128) {
    let shift = |v: u128| if v & 1 == 1 { (v >> 1) ^ (0xe1 << 120) } else { v >> 1 };
    let bytes = |b: u128| b.to_be_bytes().map(|x| Fp::new(x as u64));
    let h = tr.gh[0].v;
    let (mut z, mut v, mut w) = (z, tr.gh[from].v, tr.gh[from].w);
    for r in from..tr.x.len() / 16 * GH_STEPS {
        let (i, j) = (r / GH_STEPS, r % GH_STEPS);
        if j == 0 && r > from {
            (z, v, w) = (0, h, z);
        }
        let xi = u128::from_be_bytes(tr.x[16 * i..16 * i + 16].try_into().expect("16 bytes"));
        let z_next = if ((w >> 127) ^ (xi >> (127 - j))) & 1 == 1 { z ^ v } else { z };
        tr.gh[r] = GhRow { zp: z, v, w, z: bytes(z_next), vn: bytes(shift(v)), ..GhRow::default() };
        (z, v, w) = (z_next, shift(v), w.rotate_left(1));
    }
    let fin = &mut tr.aes[TAG_ROW];
    fin.h.t = z.to_be_bytes();
    fin.h.d = d_of(&fin.h.t);
    tr.tag = core::array::from_fn(|i| fin.h.t[i] ^ fin.j.t[i]);
    tr.count_multiplicities();
}

#[test]
fn regression_wrong_ghash_product_byte_rejected() {
    // Row 200 of `gh` (block 1, step 72): `z5` is not the packed byte of `Z ^ x V`. Left alone
    // otherwise, gate `gh_z5` fails on row 200 and the pull `gh_chain` does not link row 201.
    let mut f = Fixture::new(case2(), 16);
    let honest = f.honest();
    let mut tr = honest.clone();
    tr.gh[200].z[5] += Fp::ONE;
    assert_eq!(violations(f.c, &tr), (at(&[("gh_z5", 200)]), named(&["gh_chain"])));
    assert_eq!(f.prove_then_verify(&tr), zerocheck(GH_TABLE));

    // A wrong product bit on row 200 carried through: GHASH from row 201 on, `Y_m`, the tag and
    // the multiplicities are computed from it. The one violated relation is gate `gh_z5` on
    // row 200.
    let mut tr = honest.clone();
    for from in [201, 128] {
        rerun_ghash_from(&mut tr, from, honest.gh[from].zp);
        assert_eq!(tr, honest);
    }
    let z = tr.gh[201].zp ^ (1 << 80);
    tr.gh[200].z = z.to_be_bytes().map(|b| Fp::new(b as u64));
    rerun_ghash_from(&mut tr, 201, z);
    assert_ne!(tr.tag, honest.tag);
    assert_eq!(violations(f.c, &tr), (at(&[("gh_z5", 200)]), named(&[])));
    assert_eq!(f.prove_then_verify(&tr), zerocheck(GH_TABLE));
}

#[test]
fn regression_truncated_ghash_rejected() {
    // The forger stops GHASH one block early (dropping the length block) and puts `Y_6` in `ht`
    // of row 11, with the tag and multiplicities to match. Pull `aes_fin_s` asks for row
    // `128 m - 1` of `gh`, which holds `Y_7`.
    let mut f = Fixture::new(case4(), 17);
    let mut tr = f.honest();
    let y6: [u8; 16] = tr.gh[GH_STEPS * 6 - 1].z.map(|b| b.value() as u8);
    let fin = &mut tr.aes[TAG_ROW];
    assert_ne!(fin.h.t, y6);
    fin.h.t = y6;
    fin.h.d = d_of(&y6);
    tr.tag = core::array::from_fn(|i| fin.h.t[i] ^ fin.j.t[i]);
    tr.count_multiplicities();
    assert_eq!(tr.gh[GH_STEPS * 7 - 1].mfs, Fp::ZERO);
    assert_eq!(violations(f.c, &tr), (at(&[]), named(&["aes_fin_s"])));
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);
}

#[test]
fn regression_flipped_round_key_bit_rejected() {
    // One bit of round key 4 flipped, round keys 5..10 following the key schedule from it, and
    // both encryptions, GHASH, the tag and the multiplicities computed from those keys. The one
    // violated family is the key schedule on row 4: gate `key18` (word 0, `k = kp ^ g`) and gate
    // `key50`, which chains word 1 to the flipped `k18`.
    let mut f = Fixture::new(case2(), 18);
    let honest = f.honest();
    let mut keys = *Aes128::new(&f.k.key).round_keys();
    for r in 1..=10 {
        assert_eq!(keys[r], next_round_key(&keys[r - 1], r));
    }
    keys[4][2] ^= 0x04;
    for r in 5..=10 {
        keys[r] = next_round_key(&keys[r - 1], r);
    }
    let tr = f.c.trace_with(&keys, &f.k.iv, &honest.x, &|_, b| sbox_table()[b as usize]);
    assert_ne!(tr.tag, honest.tag);
    assert_eq!(violations(f.c, &tr), (at(&[("key18", 4), ("key50", 4)]), named(&[])));
    assert_eq!(f.prove_then_verify(&tr), zerocheck(AES_TABLE));
}

#[test]
fn regression_wrong_multiplicity_rejected() {
    // `mh0` on row 0x63 of `sbox` (pull `sb_h0`) claims one read more than the trace makes.
    let mut f = Fixture::new(case2(), 20);
    let mut tr = f.honest();
    tr.sbox[0x63].mh[0] += Fp::ONE;
    assert_eq!(violations(f.c, &tr), (at(&[]), named(&["sb_h0"])));
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);

    // `mhk` on row 10 of `aes` (pull `gh_h`): one block start fewer than `m` reads `H`.
    let mut tr = f.honest();
    assert_eq!(tr.aes[LAST_ROUND].mhk, Fp::new(2));
    tr.aes[LAST_ROUND].mhk = Fp::ONE;
    assert_eq!(violations(f.c, &tr), (at(&[]), named(&["gh_h"])));
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);

    // `mch` on row 127 of `gh` (pull `gh_chain`): the last step of block 0 is read by `gh_next`,
    // not by the chain.
    let mut tr = f.honest();
    assert_eq!((tr.gh[127].mch, tr.gh[127].mnb), (Fp::ZERO, Fp::ONE));
    tr.gh[127].mch = Fp::ONE;
    assert_eq!(violations(f.c, &tr), (at(&[]), named(&["gh_chain"])));
    assert_eq!(f.prove_then_verify(&tr), CHANNEL_BALANCE);
}

#[test]
fn regression_padding_row_acting_as_last_round_rejected() {
    // The forger leaves row 10 of `aes` empty and supplies the honest last round in padding row
    // 12. Row kinds are preprocessed: on row 10 the gates `key*` still ask for the round constant
    // `0x36`, and rows 10 and 11 still send `aes_chain` and `aes_fin_e` tuples that an empty row
    // 10 does not answer.
    let mut f = Fixture::new(case2(), 21);
    let mut tr = f.honest();
    tr.aes[12] = tr.aes[LAST_ROUND];
    tr.aes[LAST_ROUND] = AesRow::default();
    assert_eq!(f.prove_then_verify(&tr), zerocheck(AES_TABLE));

    // The same with the multiplicities recounted, so that no count is claimed for a tuple
    // nobody sends: the gates of row 10 still fail.
    tr.count_multiplicities();
    assert_eq!(f.prove_then_verify(&tr), zerocheck(AES_TABLE));
}
