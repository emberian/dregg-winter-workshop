//! The `dsig-realcrypto` descriptors. Every honest witness is filled by the circuit's own builder
//! (`Sha256Circuit::trace`/`witness`, `ModmulCircuit::assign`, `Aes128GcmCircuit::trace_with`/
//! `witness`, `EcdsaCircuit::assign`/`witness`, `MlDsaCircuit::assign`/`witness`), on the inputs `dsig-realcrypto`'s tests use, and
//! each mutation is one of the attacks of `tests/sha256_circuit.rs`, `tests/p256_ecdsa_circuit.rs`
//! `tests/aes128_gcm_circuit.rs` and `tests/mldsa65_circuit.rs`, built through the same builders (plus a non-boolean bit
//! for SHA-256, which those tests do not have).

use dsig_field::Fp;
use dsig_piop::ir::ColumnKind;
use dsig_piop::Witness;
use dsig_realcrypto::aes128_gcm::{Aes128, Aes128Gcm, gf256_mul, sbox_table};
use dsig_realcrypto::aes128_gcm_circuit::{Aes128GcmCircuit, Aes128GcmPtCircuit, Aes128GcmTrace, LAST_ROUND, SboxSite, SboxUser};
use dsig_realcrypto::hex;
use dsig_realcrypto::pinned::Pinned;
use dsig_realcrypto::p256_ecdsa::{GX, GY, Modulus, N, P, PublicKey, U256, inv_mod, verify_prehash};
use dsig_realcrypto::p256_ecdsa_circuit::{Big, Choices, EcdsaCircuit, ModmulAssignment, ModmulCircuit, Pt, point_add};
use dsig_realcrypto::sha256::{CompressionTrace, H0, K, big_sigma0, big_sigma1, ch, compress_trace, maj, pad, small_sigma0, small_sigma1};
use dsig_field::keccak::State;
use dsig_realcrypto::mldsa65::{BETA, GAMMA1, K as MLDSA_K, N as MLDSA_N, OMEGA, format_message, verify_trace};
use dsig_realcrypto::mldsa65_circuit::{Assignment, Choices as MlDsaChoices, MlDsaCircuit, Statement, candidate_bytes, fips_accepts};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Row, Sha256Circuit};

use crate::{Breaks, Case, Cols, Entry, mutate};

pub fn entries() -> Vec<Entry> {
    let e = |name, path, cbor, heavy, descriptor, cases| Entry { name, path, cbor, heavy, descriptor, cases };
    vec![
        e(
            "sha256_compress",
            "crates/dsig-realcrypto/descriptors/sha256_compress.dsig.cbor",
            Pinned::Sha256Compress.artifact().0,
            false,
            (|| Sha256Circuit::get().descriptor()) as fn() -> _,
            sha256_cases as fn() -> _,
        ),
        e(
            "p256_modmul",
            "crates/dsig-realcrypto/descriptors/p256_modmul.dsig.cbor",
            Pinned::P256Modmul.artifact().0,
            false,
            || ModmulCircuit::get().descriptor(),
            modmul_cases,
        ),
        e(
            "aes128_gcm_m2",
            "crates/dsig-realcrypto/descriptors/aes128_gcm_m2.dsig.cbor",
            Pinned::Aes128GcmM2.artifact().0,
            false,
            || aes(2).descriptor(),
            || aes_cases(&aes_m2_input()),
        ),
        e(
            "aes128_gcm_m4",
            "crates/dsig-realcrypto/descriptors/aes128_gcm_m4.dsig.cbor",
            Pinned::Aes128GcmM4.artifact().0,
            true,
            || aes(4).descriptor(),
            || aes_cases(&aes_m4_input()),
        ),
        e(
            "aes128_gcm_m7",
            "crates/dsig-realcrypto/descriptors/aes128_gcm_m7.dsig.cbor",
            Pinned::Aes128GcmM7.artifact().0,
            true,
            || aes(7).descriptor(),
            || aes_cases(&aes_m7_input()),
        ),
        e("aes128_gcm_pt_m2_n1", "crates/dsig-realcrypto/descriptors/aes128_gcm_pt_m2_n1.dsig.cbor", Pinned::Aes128GcmPtM2N1.artifact().0, true, || Aes128GcmPtCircuit::for_blocks(2).unwrap().descriptor(), || pt_cases(aes_m2_input())),
        e("aes128_gcm_pt_m4_n1", "crates/dsig-realcrypto/descriptors/aes128_gcm_pt_m4_n1.dsig.cbor", Pinned::Aes128GcmPtM4N1.artifact().0, true, || Aes128GcmPtCircuit::for_blocks(4).unwrap().descriptor(), || pt_cases(aes_m4_input())),
        e("aes128_gcm_pt_m7_n4", "crates/dsig-realcrypto/descriptors/aes128_gcm_pt_m7_n4.dsig.cbor", Pinned::Aes128GcmPtM7N4.artifact().0, true, || Aes128GcmPtCircuit::for_blocks(7).unwrap().descriptor(), || pt_cases(aes_m7_input())),
        e("p256_ecdsa_a", "crates/dsig-realcrypto/descriptors/p256_ecdsa_a.dsig.cbor", Pinned::P256EcdsaA.artifact().0, true, || EcdsaCircuit::get_a().descriptor(), || ecdsa_a_cases(EcdsaCircuit::get_a())),
        e("p256_ecdsa_a_shared", "crates/dsig-realcrypto/descriptors/p256_ecdsa_a_shared.dsig.cbor", Pinned::P256EcdsaAShared.artifact().0, true, || EcdsaCircuit::get_a_shared().descriptor(), || ecdsa_a_cases(EcdsaCircuit::get_a_shared())),
        e(
            "p256_ecdsa",
            "crates/dsig-realcrypto/descriptors/p256_ecdsa.dsig.cbor",
            Pinned::P256Ecdsa.artifact().0,
            true,
            || EcdsaCircuit::get().descriptor(),
            ecdsa_cases,
        ),
        e(
            "mldsa65_verify",
            "crates/dsig-realcrypto/descriptors/mldsa65_verify.dsig.cbor",
            Pinned::MlDsa65Verify.artifact().0,
            true,
            || MlDsaCircuit::get().descriptor(),
            mldsa_cases,
        ),
    ]
}

fn case(name: &'static str, breaks: Breaks, w: Witness<'static>) -> Case {
    Case { name, breaks, cols: Cols::from_witness(&w) }
}

// ---- sha256_compress (`tests/sha256_circuit.rs`) ----

/// The 64 rounds driven by an arbitrary schedule `w`: honest rounds, any schedule.
fn rounds_with_schedule(h_in: &[u32; 8], w: [u32; 64]) -> CompressionTrace {
    let mut vars = [[0u32; 8]; 65];
    vars[0] = *h_in;
    for t in 0..64 {
        let [a, b, c, d, e, f, g, hh] = vars[t];
        let t1 = hh.wrapping_add(big_sigma1(e)).wrapping_add(ch(e, f, g)).wrapping_add(K[t]).wrapping_add(w[t]);
        let t2 = big_sigma0(a).wrapping_add(maj(a, b, c));
        vars[t + 1] = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
    }
    let h_out = core::array::from_fn(|i| h_in[i].wrapping_add(vars[64][i]));
    CompressionTrace { h_in: *h_in, w, vars, h_out }
}

fn sha256_cases() -> Vec<Case> {
    let c = Sha256Circuit::get();
    let block = pad(b"abc")[0];
    let honest = c.trace(&H0, &block);
    let with = |f: &dyn Fn(&mut dsig_realcrypto::sha256_circuit::Sha256Trace)| {
        let mut tr = honest.clone();
        f(&mut tr);
        c.witness(&tr)
    };

    // W_20 replaced, every later word following the recurrence from it, the rounds honest for the
    // forged schedule.
    let mut w = compress_trace(&H0, &block).w;
    w[20] ^= 0x8000_0001;
    for t in 21..64 {
        w[t] = small_sigma1(w[t - 2]).wrapping_add(w[t - 7]).wrapping_add(small_sigma0(w[t - 15])).wrapping_add(w[t - 16]);
    }
    let forged = rounds_with_schedule(&H0, w);
    let reference = compress_trace(&H0, &block);
    assert_eq!(rounds_with_schedule(&H0, reference.w), reference);
    assert_ne!(forged.h_out, reference.h_out);
    let forged_schedule = c.witness(&c.trace_of(&forged));

    vec![
        // One bit of `e` on row 30 flipped.
        case("flipped_round_bit", Breaks::Constraint("gate:round_e"), with(&|tr| tr.rows[30].e ^= 1 << 13)),
        // `ca + 1` with `anew - 2^32` keeps `round_a`; `anew` is then not the next row's `a`.
        case(
            "shifted_carry",
            Breaks::Constraint("linmem:sha_state"),
            with(&|tr| {
                let row = &mut tr.rows[20];
                assert!(row.ca < 7, "ca + 1 is still a 3-bit carry");
                row.ca += 1;
                row.anew -= Fp::new(1 << 32);
            }),
        ),
        // An uncompensated carry bit of `enew` on row 41.
        case("flipped_carry", Breaks::Constraint("gate:round_e"), with(&|tr| tr.rows[41].ce ^= 1)),
        case("forged_schedule_word", Breaks::Constraint("gate:sched"), forged_schedule),
        // Round 63 left empty and its contents moved to padding row 100.
        case(
            "padding_row_as_round",
            Breaks::Constraint("gate:round_e"),
            with(&|tr| {
                tr.rows[100] = tr.rows[63];
                tr.rows[63] = Row::default();
            }),
        ),
        // The feed-forward row's `a` bit 0 set to 2: booleanity fails.
        case("nonboolean_bit", Breaks::Constraint("gate:bool_a0"), {
            let mut w = c.witness(&honest);
            let mut col = w.get("round", "a0").expect("a0").to_vec();
            col[FIN_ROW] = Fp::new(2);
            w.set("round", "a0", col).expect("a0");
            w
        }),
        case("honest", Breaks::Nothing, c.witness(&honest)),
    ]
}

// ---- p256_modmul (`tests/p256_ecdsa_circuit.rs`) ----

fn big_hex(h: &str) -> Big {
    Big::from_u256(&U256::from_be_bytes(&hex(h).try_into().expect("32 bytes")))
}

fn modmul_rows() -> [(Big, Big, Big); 2] {
    let a = big_hex("c6a1d5937d4afc3dcab563c6d6259510d2034d0ef90f6221c0de60f107b16a7d");
    let x = big_hex("e82209a3fae3e20010abda8039b28e78adc62bbeb7829a750b01ab1b90566eed");
    let r0 = a.mul(&x).divrem(&Big::from_u256(&P)).1;
    let r1 = a.mul(&x).divrem(&Big::from_u256(&N)).1;
    [(a.clone(), x.clone(), r0), (a, x, r1)]
}

/// The committed and public columns of `mm`, read off the circuit's fill.
fn modmul_witness(a: &ModmulAssignment) -> Witness<'static> {
    let desc = ModmulCircuit::get().descriptor();
    let mut w = Witness::new(desc);
    for t in desc.tables() {
        for c in t.columns().iter().filter(|c| matches!(c.kind(), ColumnKind::Committed | ColumnKind::Public)) {
            w.set(t.name(), c.name(), (0..a.mm.rows()).map(|r| a.mm.get(c.name(), r)).collect()).expect("mm column");
        }
    }
    w
}

fn modmul_cases() -> Vec<Case> {
    let c = ModmulCircuit::get();
    let rows = modmul_rows();
    let good = c.assign(&rows);
    assert!(good.closes);
    let honest = Cols::from_witness(&modmul_witness(&good));
    // `r + n` with quotient `q - 1` satisfies `a b = q n + r`; only `r + z + 1 = n` fails.
    let mut plus_n = rows.clone();
    plus_n[1].2 = plus_n[1].2.add(&Big::from_u256(&N));
    let plus_n = c.assign(&plus_n);
    assert!(!plus_n.closes);
    let mut flipped = c.assign(&rows);
    let bit = flipped.mm.get("mul_c4_7", 0);
    flipped.mm.set("mul_c4_7", 0, Fp::ONE - bit);
    vec![
        case("remainder_plus_modulus", Breaks::Constraint("gate:rng_g0"), modmul_witness(&plus_n)),
        case("flipped_carry", Breaks::Constraint("gate:mul_g4"), modmul_witness(&flipped)),
        // The public result `r` of row 0 is one more than the witness proves.
        mutate(&honest, "wrong_public_result", Breaks::Constraint("gate:mul_g0"), |cols| {
            let v = cols.get("mm", "r_l0", 0);
            cols.set("mm", "r_l0", 0, v + Fp::ONE);
        }),
        Case::honest(honest),
    ]
}

// ---- aes128_gcm_m{2,4,7} (`tests/aes128_gcm_circuit.rs`) ----

fn aes(blocks: usize) -> &'static Aes128GcmCircuit {
    Aes128GcmCircuit::for_blocks(blocks).expect("pinned shape")
}

struct AesInput {
    key: [u8; 16],
    iv: [u8; 12],
    aad: Vec<u8>,
    ct: Vec<u8>,
}

fn arr<const N: usize>(h: &str) -> [u8; N] {
    hex(h).try_into().expect("length")
}

/// GCM specification test case 2: no AAD, one ciphertext block, `m = 2`.
fn aes_m2_input() -> AesInput {
    AesInput { key: [0; 16], iv: [0; 12], aad: Vec::new(), ct: hex("0388dace60b6a392f328c2b971b2fe78") }
}

/// 20 bytes of AAD and 9 of plaintext under the reference cipher, `m = 4`.
fn aes_m4_input() -> AesInput {
    let (key, iv) = ([0x5a; 16], [0xc3; 12]);
    let (aad, pt) = ([0x17u8; 20], [0x2eu8; 9]);
    let (ct, _) = Aes128Gcm::new(&key).seal(&iv, &aad, &pt);
    AesInput { key, iv, aad: aad.to_vec(), ct }
}

/// GCM specification test case 4: 20 bytes of AAD, 60 of ciphertext, `m = 7`.
fn aes_m7_input() -> AesInput {
    AesInput {
        key: arr("feffe9928665731c6d6a8f9467308308"),
        iv: arr("cafebabefacedbaddecaf888"),
        aad: hex("feedfacedeadbeeffeedfacedeadbeefabaddad2"),
        ct: hex(
            "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\
             21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
        ),
    }
}

/// FIPS 197 §5.2: the round key after `k`, for round `round >= 1`.
fn next_round_key(k: &[u8; 16], round: usize) -> [u8; 16] {
    let rcon = (1..round).fold(1u8, |rc, _| gf256_mul(rc, 2));
    let mut out = [0u8; 16];
    for i in 0..16 {
        out[i] = if i < 4 { k[i] ^ sbox_table()[k[12 + (i + 1) % 4] as usize] ^ if i == 0 { rcon } else { 0 } } else { k[i] ^ out[i - 4] };
    }
    out
}

fn aes_cases(k: &AesInput) -> Vec<Case> {
    let c = Aes128GcmCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
    let honest = c.trace(&k.key, &k.iv, &k.aad, &k.ct).expect("matching shape");
    let keys = *Aes128::new(&k.key).round_keys();
    let sbox = |_: SboxSite, b: u8| sbox_table()[b as usize];
    let with = |f: &dyn Fn(&mut Aes128GcmTrace)| {
        let mut tr = honest.clone();
        f(&mut tr);
        c.witness(&tr)
    };

    // One S-box output bit (`ht`, round 5, byte 3) flipped, everything downstream recomputed.
    let site = SboxSite { user: SboxUser::H, round: 5, byte: 3 };
    let flipped_sbox = c.trace_with(&keys, &k.iv, &honest.x, &|at, b| sbox_table()[b as usize] ^ if at == site { 0x04 } else { 0 });

    // One bit of round key 4 flipped, keys 5..10 following the schedule from it.
    let mut forged = keys;
    forged[4][2] ^= 0x04;
    for r in 5..=10 {
        forged[r] = next_round_key(&forged[r - 1], r);
    }
    let flipped_key = c.trace_with(&forged, &k.iv, &honest.x, &sbox);
    assert!(flipped_sbox.tag != honest.tag && flipped_key.tag != honest.tag);
    assert_eq!(honest.aes[LAST_ROUND].mhk, Fp::new(c.blocks() as u64), "every block start reads H");

    vec![
        case("flipped_sbox_bit", Breaks::Constraint("logup:sb_h3"), c.witness(&flipped_sbox)),
        case("flipped_round_key_bit", Breaks::Constraint("gate:key18"), c.witness(&flipped_key)),
        // `z5` on `gh` row 200 is not the packed byte of `Z ^ x V`, left alone otherwise.
        case("wrong_ghash_byte", Breaks::Constraint("gate:gh_z5"), with(&|tr| tr.gh[200].z[5] += Fp::ONE)),
        // `mhk` on row 10 claims one block start fewer than read `H`.
        case("wrong_h_multiplicity", Breaks::Constraint("logup:gh_h"), with(&|tr| tr.aes[LAST_ROUND].mhk -= Fp::ONE)),
        // The prover commits to a tag other than the one its trace computes.
        case("wrong_tag", Breaks::Constraint("gate:tag9"), with(&|tr| tr.tag[9] ^= 0x10)),
        case("honest", Breaks::Nothing, c.witness(&honest)),
    ]
}

// ---- p256_ecdsa (`tests/p256_ecdsa_circuit.rs`) ----

fn u256(h: &str) -> U256 {
    U256::from_be_bytes(&hex(h).try_into().expect("32 bytes"))
}

fn mod_n(x: &Big) -> U256 {
    x.divrem(&Big::from_u256(&N)).1.to_u256()
}

fn mul_n(a: &U256, b: &U256) -> U256 {
    mod_n(&Big::from_u256(a).mul(&Big::from_u256(b)))
}

/// Fixed scalars, honest `g1 = G` and `gq = G + Q`; `s` and `w` are placeholders for [`forge`].
fn template(q: &Pt) -> Choices {
    let g = Pt::affine(GX, GY);
    Choices {
        s: U256::ONE,
        w: U256::ONE,
        u1: u256("9e3779b97f4a7c15f39cc0605cedc8341082276bf3a27251f86c6a11d0c18e95"),
        u2: u256("6a09e667f3bcc908b2fb1366ea957d3e3adec17512775099da2f590b0667322a"),
        gq: point_add(&g, q).out,
        lift: false,
        g1: g,
        blank: None,
    }
}

/// The signature fitted to wherever the ladder of `ch` ends, with `u1, u2` kept.
fn forge(q: &Pt, ch: Choices) -> (U256, U256, Choices) {
    let end = EcdsaCircuit::get().assign(q, &U256::ZERO, &ch).result;
    assert!(!end.inf, "the ladder ends at a finite point");
    let x = if ch.lift { Big::from_u256(&end.x).add(&Big::from_u256(&P)) } else { Big::from_u256(&end.x) };
    let r = mod_n(&x);
    let w = mul_n(&ch.u2, &inv_mod(r, Modulus::N));
    let s = inv_mod(w, Modulus::N);
    (mul_n(&ch.u1, &s), r, Choices { s, w, ..ch })
}

fn rfc6979_sample() -> (U256, U256, U256, U256, U256) {
    // RFC 6979 A.2.5, SHA-256, message "sample".
    let qx = u256("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = u256("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = U256::from_be_bytes(&dsig_realcrypto::sha256::sha256(b"sample"));
    let r = u256("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = u256("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    (qx, qy, e, r, s)
}

fn ecdsa_cases() -> Vec<Case> {
    let c = EcdsaCircuit::get();
    let (qx, qy, e, r, s) = rfc6979_sample();
    let q = Pt::affine(qx, qy);
    let good = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    assert!(good.closes && c.violations(&good).is_empty(), "honest assignment satisfies the gates");

    let mut flipped = good.clone();
    let bit = flipped.ec.get("s2_c5_3", 300);
    flipped.ec.set("s2_c5_3", 300, Fp::ONE - bit);

    // An addition row that does not select `G + Q` holds a wrong copy of it.
    let row = (1..good.ec.rows()).step_by(2).find(|&r| good.ec.get("sgq", r) == Fp::ZERO).expect("a row without G + Q");
    let mut gq_entry = good.clone();
    let v = gq_entry.ec.get("gqx_l0", row);
    gq_entry.ec.set("gqx_l0", row, v + Fp::ONE);

    // Row 200 pops and pushes a scalar accumulator its neighbours never pushed or pop.
    let mut chain = good.clone();
    for name in ["ua0", "uan0"] {
        let v = chain.ec.get(name, 200);
        chain.ec.set(name, 200, v + Fp::new(1 << 10));
    }

    // `fin` carries the lifted abscissa `x_R + p`, `key` range-checks the canonical `x_R`.
    let (e_lift, r_lift, ch) = forge(&q, Choices { lift: true, ..template(&q) });
    let pk = PublicKey::from_affine(q.x, q.y).expect("key");
    assert!(!verify_prehash(&pk, &e_lift.to_be_bytes(), &r_lift.to_be_bytes(), &ch.s.to_be_bytes()), "FIPS rejects the forged signature");
    let mut lifted = c.assign(&q, &e_lift, &ch);
    lifted.key = c.assign(&q, &e_lift, &Choices { lift: false, ..ch }).key;
    assert!(c.violations(&lifted).is_empty());

    // The honest choices for a digest the signature does not sign.
    let e2 = U256([e.0[0] ^ 1, e.0[1], e.0[2], e.0[3]]);
    let wrong_digest = c.assign(&q, &e2, &Choices::honest(&q, &e2, &r, &s));
    assert!(!wrong_digest.closes);

    vec![
        case("flipped_carry", Breaks::Constraint("gate:s2_g5"), c.witness(&flipped)),
        case("forged_gq_entry", Breaks::Constraint("logup:ec_gq"), c.witness(&gq_entry)),
        case("broken_scalar_chain", Breaks::Constraint("linmem:ec_state"), c.witness(&chain)),
        case("lifted_abscissa_bus", Breaks::Constraint("linmem:fin_xc"), c.witness(&lifted)),
        case("wrong_digest", Breaks::Constraint("gate:n3_g0"), c.witness(&wrong_digest)),
        case("honest", Breaks::Nothing, c.witness(&good)),
    ]
}

// ---- mldsa65_verify (`tests/mldsa65_circuit.rs`) ----

/// The statement and honest choices of the first vector of `tests/kat/mldsa65.kat.txt`.
fn mldsa_instance() -> (Statement, MlDsaChoices) {
    let line = include_str!("../../dsig-realcrypto/tests/kat/mldsa65.kat.txt")
        .lines()
        .find(|l| !l.starts_with('#') && !l.trim().is_empty())
        .expect("a vector");
    let f: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(f.len(), 5, "malformed KAT line");
    let field = |s: &str| if s == "-" { Vec::new() } else { hex(s) };
    let m_prime = match f[0] {
        "pure" => format_message(&field(f[2]), &field(f[3])).expect("context length"),
        "internal" => field(f[2]),
        m => panic!("unknown mode {m}"),
    };
    let pk = field(f[1]);
    let tr = verify_trace(&pk, &m_prime, &field(f[4])).expect("decodes");
    let st = Statement::for_message(&pk, &m_prime).expect("public key");
    assert_eq!(st.mu, tr.mu);
    (st, MlDsaChoices::honest(&tr))
}

/// Column parities of a Keccak state.
fn parities(a: &State) -> [u64; 5] {
    core::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20])
}

/// Theta offsets `c[x-1] ^ rotl(c[x+1], 1)`.
fn offsets(c: &[u64; 5]) -> [u64; 5] {
    core::array::from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1))
}

fn read_state(a: &Assignment, t: usize, prefix: &str) -> State {
    let kf = a.fill("kf");
    let mut s: State = [0; 25];
    for n in 0..1600 {
        s[n / 64] |= kf.u(&format!("{prefix}{n}"), t) << (n % 64);
    }
    s
}

fn write_row(a: &mut Assignment, t: usize, st: &State, c: &[u64; 5], d: &[u64; 5], o: &State) {
    let kf = a.fill_mut("kf");
    for n in 0..1600 {
        kf.set(&format!("a{n}"), t, (st[n / 64] >> (n % 64)) & 1);
        kf.set(&format!("o{n}"), t, (o[n / 64] >> (n % 64)) & 1);
    }
    for x in 0..5 {
        for z in 0..64 {
            kf.set(&format!("cx{x}z{z}"), t, (c[x] >> z) & 1);
            kf.set(&format!("dx{x}z{z}"), t, (d[x] >> z) & 1);
        }
    }
}

fn mldsa_cases() -> Vec<Case> {
    let c = MlDsaCircuit::get();
    let (st, honest) = mldsa_instance();
    let good = c.assign(&st, &honest);
    assert!(good.closes && c.violations(&good).is_empty() && good.keccak_holds(), "honest assignment satisfies the descriptor");
    let assigned = |f: &dyn Fn(&mut MlDsaChoices)| {
        let mut ch = honest.clone();
        f(&mut ch);
        c.witness(&c.assign(&st, &ch))
    };

    // `z` at `gamma1 - beta`: the exact row is refused only by `m_ex`.
    let z_bound = assigned(&|ch| ch.z[0][0] = (GAMMA1 - BETA) as i32);

    // Hint weight `omega + 1`.
    let heavy_hint = assigned(&|ch| {
        let mut weight: usize = ch.h.iter().map(|p| p.iter().filter(|&&b| b).count()).sum();
        for (r, j) in (0..MLDSA_K).flat_map(|r| (0..MLDSA_N).map(move |j| (r, j))) {
            if weight == OMEGA + 1 {
                break;
            }
            if !ch.h[r][j] {
                ch.h[r][j] = true;
                weight += 1;
            }
        }
    });

    // Bit 0 of `w1[0][0]` as absorbed by the sponge differs from the one UseHint computed.
    let mut w1_bit = good.clone();
    let row = w1_bit.fill("h").u("ka0", 0) as usize;
    let kin = w1_bit.fill_mut("kin");
    assert_eq!(kin.u("sx", row), 0, "the first block is absorbed into the zero state");
    for col in ["blk", "bit"] {
        let v = kin.u(col, row);
        kin.set(col, row, 1 - v);
    }

    // The first candidate byte the FIPS SampleInBall loop rejects is accepted instead.
    let sib = assigned(&|ch| {
        let fips = fips_accepts(&candidate_bytes(&ch.kout[7], &ch.kout[8]));
        let before = |t: usize| fips[..t].iter().filter(|&&a| a).count();
        let t = (0..fips.len()).find(|&t| !fips[t] && before(t) < 49).expect("a rejected candidate");
        ch.accepts[t] = true;
    });

    // A different `c_tilde` claimed as the output of the last absorb: only the Keccak relation
    // is wrong, and the `kf` tables now carry it.
    let mut ctilde = honest.clone();
    ctilde.kout[6][0] ^= 1;
    let ctilde = c.assign(&st, &ctilde);
    assert!(ctilde.closes && !ctilde.keccak_holds(), "kout[6] is not Keccak-f of kin[6]");

    // Round 5 of permutation 2 outputs a state with bit 777 flipped and round 6 starts from it,
    // with consistent theta columns: every bus balances, round-output gates refuse it.
    let mut round_out = good.clone();
    let t = 24 * 2 + 5;
    let mut o = read_state(&round_out, t, "o");
    o[777 / 64] ^= 1 << (777 % 64);
    let s_in = read_state(&round_out, t, "a");
    let cc = parities(&s_in);
    write_row(&mut round_out, t, &s_in, &cc, &offsets(&cc), &o);
    let o_next = read_state(&round_out, t + 1, "o");
    let cn = parities(&o);
    write_row(&mut round_out, t + 1, &o, &cn, &offsets(&cn), &o_next);

    vec![
        case("z_at_gamma1_minus_beta", Breaks::Constraint("gate:m_ex"), z_bound),
        case("hint_weight_omega_plus_one", Breaks::Constraint("gate:h_weight"), heavy_hint),
        case("flipped_w1_bit", Breaks::Constraint("logup:h_k0"), c.witness(&w1_bit)),
        case("sample_in_ball_rejected_byte", Breaks::Constraint("gate:st_le"), sib),
        case("tampered_ctilde", Breaks::Constraint("linmem:kf_wout"), c.witness(&ctilde)),
        case("flipped_round_output_bit", Breaks::Constraint("gate:kf_out777"), c.witness(&round_out)),
        case("honest", Breaks::Nothing, c.witness(&good)),
    ]
}

fn pt_cases(input: AesInput) -> Vec<Case> {
    let circuit = Aes128GcmPtCircuit::for_message(&input.aad, &input.ct).unwrap();
    let trace = circuit.trace(&input.key, &input.iv, &input.aad, &input.ct, &vec![None; input.ct.len()]).unwrap();
    let honest = Cols::from_witness(&circuit.witness(&trace));
    vec![
        mutate(&honest, "nonboolean_plaintext", Breaks::Constraint("gate:cb_pt0"), |c| c.set("ctr", "pt0", LAST_ROUND, Fp::new(2))),
        mutate(&honest, "nonboolean_cipher_output", Breaks::Constraint("gate:cb_eo0"), |c| c.set("ctr", "eo0", 0, Fp::new(2))),
        Case::honest(honest),
    ]
}

fn ecdsa_a_cases(circuit: &'static EcdsaCircuit) -> Vec<Case> {
    let (qx, qy, e, r, s) = rfc6979_sample();
    let q = Pt::affine(qx, qy);
    let assignment = circuit.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    assert!(assignment.closes && circuit.violations(&assignment).is_empty());
    let honest = Cols::from_witness(&circuit.witness(&assignment));
    vec![
        mutate(&honest, "nonboolean_selector_gq", Breaks::Constraint("gate:bool_sgq"), |c| c.set("ec", "sgq", 1, Fp::new(2))),
        mutate(&honest, "nonboolean_selector_o", Breaks::Constraint("gate:bool_so"), |c| c.set("ec", "so", 1, Fp::new(2))),
        Case::honest(honest),
    ]
}
