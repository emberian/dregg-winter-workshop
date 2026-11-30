//! The `dsig-realcrypto` descriptors. Every honest witness is filled by the circuit's own builder
//! (`Sha256Circuit::trace`/`witness`, `ModmulCircuit::assign`, `Aes128GcmCircuit::trace_with`/
//! `witness`, `EcdsaCircuit::assign`/`witness`), on the inputs `dsig-realcrypto`'s tests use, and
//! each mutation is one of the attacks of `tests/sha256_circuit.rs`, `tests/p256_ecdsa_circuit.rs`
//! and `tests/aes128_gcm_circuit.rs`, built through the same builders (plus a non-boolean bit
//! for SHA-256, which those tests do not have).

use dsig_field::Fp;
use dsig_piop::ir::ColumnKind;
use dsig_piop::Witness;
use dsig_realcrypto::aes128_gcm::{Aes128, Aes128Gcm, gf256_mul, sbox_table};
use dsig_realcrypto::aes128_gcm_circuit::{Aes128GcmCircuit, Aes128GcmTrace, LAST_ROUND, SboxSite, SboxUser};
use dsig_realcrypto::hex;
use dsig_realcrypto::p256_ecdsa::{GX, GY, Modulus, N, P, PublicKey, U256, inv_mod, verify_prehash};
use dsig_realcrypto::p256_ecdsa_circuit::{Big, Choices, EcdsaCircuit, ModmulAssignment, ModmulCircuit, Pt, point_add};
use dsig_realcrypto::sha256::{CompressionTrace, H0, K, big_sigma0, big_sigma1, ch, compress_trace, maj, pad, small_sigma0, small_sigma1};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Row, Sha256Circuit};

use crate::{Breaks, Case, Cols, Entry, mutate};

pub fn entries() -> Vec<Entry> {
    let e = |name, path, cbor, heavy, descriptor, cases| Entry { name, path, cbor, heavy, descriptor, cases };
    vec![
        e(
            "sha256_compress",
            "crates/dsig-realcrypto/descriptors/sha256_compress.dsig.cbor",
            include_bytes!("../../dsig-realcrypto/descriptors/sha256_compress.dsig.cbor").as_slice(),
            false,
            (|| Sha256Circuit::get().descriptor()) as fn() -> _,
            sha256_cases as fn() -> _,
        ),
        e(
            "p256_modmul",
            "crates/dsig-realcrypto/descriptors/p256_modmul.dsig.cbor",
            include_bytes!("../../dsig-realcrypto/descriptors/p256_modmul.dsig.cbor"),
            false,
            || ModmulCircuit::get().descriptor(),
            modmul_cases,
        ),
        e(
            "aes128_gcm_m2",
            "crates/dsig-realcrypto/descriptors/aes128_gcm_m2.dsig.cbor",
            include_bytes!("../../dsig-realcrypto/descriptors/aes128_gcm_m2.dsig.cbor"),
            false,
            || aes(2).descriptor(),
            || aes_cases(&aes_m2_input()),
        ),
        e(
            "aes128_gcm_m4",
            "crates/dsig-realcrypto/descriptors/aes128_gcm_m4.dsig.cbor",
            include_bytes!("../../dsig-realcrypto/descriptors/aes128_gcm_m4.dsig.cbor"),
            true,
            || aes(4).descriptor(),
            || aes_cases(&aes_m4_input()),
        ),
        e(
            "aes128_gcm_m7",
            "crates/dsig-realcrypto/descriptors/aes128_gcm_m7.dsig.cbor",
            include_bytes!("../../dsig-realcrypto/descriptors/aes128_gcm_m7.dsig.cbor"),
            true,
            || aes(7).descriptor(),
            || aes_cases(&aes_m7_input()),
        ),
        e(
            "p256_ecdsa",
            "crates/dsig-realcrypto/descriptors/p256_ecdsa.dsig.cbor",
            include_bytes!("../../dsig-realcrypto/descriptors/p256_ecdsa.dsig.cbor"),
            true,
            || EcdsaCircuit::get().descriptor(),
            ecdsa_cases,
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

fn ecdsa_cases() -> Vec<Case> {
    let c = EcdsaCircuit::get();
    // RFC 6979 A.2.5, SHA-256, message "sample".
    let qx = u256("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = u256("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = U256::from_be_bytes(&dsig_realcrypto::sha256::sha256(b"sample"));
    let r = u256("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = u256("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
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
