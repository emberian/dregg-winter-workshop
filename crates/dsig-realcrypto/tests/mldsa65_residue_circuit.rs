//! `mldsa65_residue_circuit`: HVZK proofs of ML-DSA-65 verification against the Lean-emitted
//! `mldsa65_residue` descriptor (`w'_approx` by one eval check over `Z[X]` instead of the row
//! machine `m`), and the mutations it must refuse. Every refusal is `verify_zk_closed`'s.

use std::time::Instant;

use dsig_field::keccak::{State, keccak_f};
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{
    self, BETA, GAMMA1, K, L, N, OMEGA, PK_BYTES, Q, SIG_BYTES, TAU, format_message, use_hint, verify_trace,
};
use dsig_realcrypto::mldsa65_circuit::*;
use dsig_realcrypto::mldsa65_residue_circuit::{Quotient, RESIDUE_TABLES};
use dsig_realcrypto::pinned::Pinned;

struct Kat {
    pk: Vec<u8>,
    m_prime: Vec<u8>,
    sig: Vec<u8>,
}

fn field(s: &str) -> Vec<u8> {
    if s == "-" { Vec::new() } else { hex(s) }
}

/// The vectors `tests/mldsa65_circuit.rs` proves.
fn kats() -> Vec<Kat> {
    include_str!("kat/mldsa65.kat.txt")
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

fn instance(i: usize) -> (Statement, Choices) {
    let k = &kats()[i];
    let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
    let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
    (st, Choices::honest(&tr))
}

fn circuit() -> &'static MlDsaCircuit {
    MlDsaCircuit::residue()
}

fn prove_and_verify(st: &Statement, a: &Assignment, seed: u8) -> Result<(), VerifyError> {
    let c = circuit();
    let proof = c.prove_assignment(a, &mut XofRng::from_seed([seed; 32]));
    c.verify(st, &proof)
}

fn zerocheck(table: &str) -> Result<(), VerifyError> {
    Err(VerifyError::Proof(ZkVerifyError::Zerocheck { table: table.into() }))
}

fn channel() -> Result<(), VerifyError> {
    Err(VerifyError::Proof(ZkVerifyError::ChannelBalance))
}

/// The assignment violates exactly `want`, and `verify_zk_closed` rejects its proof with `err`.
fn refused(st: &Statement, a: &Assignment, want: &[&str], seed: u8, err: Result<(), VerifyError>) {
    assert_eq!(circuit().violations(a), want);
    assert_eq!(prove_and_verify(st, a, seed), err);
}

/// A coefficient `(r, j)` of the honest `w'_approx` where `w' + 1` is still below `q` and has the
/// same UseHint, so changing `w'` there leaves `h`'s decomposition and the sponge input valid.
fn quiet_coefficient(st: &Statement, ch: &Choices) -> (usize, usize) {
    let a = circuit().assign(st, ch);
    (0..K)
        .flat_map(|r| (0..N).map(move |j| (r, j)))
        .find(|&(r, j)| {
            let w = a.w_approx[r][j];
            w + 1 < Q && use_hint(ch.h[r][j], w) == use_hint(ch.h[r][j], w + 1)
        })
        .expect("a coefficient away from a rounding boundary")
}

#[test]
fn descriptor_loads_under_its_pin() {
    let d = Pinned::MlDsa65Residue.load();
    let names: Vec<&str> = d.tables().iter().map(|t| t.name()).collect();
    assert_eq!(names, RESIDUE_TABLES);
    assert_eq!(d.eval_checks().len(), 1);
    let c = circuit();
    assert_eq!(c.variant(), MlDsaDescriptor::Residue);
    println!("mldsa65_residue: rows {}, committed cells {}", c.rows(), c.committed_cells());
}

#[test]
fn inverse_ntt_of_a_hat_gives_the_negacyclic_product() {
    // `A = NTT^{-1}(A_hat)` and the product over `Z[X]` reduced mod `(q, X^256 + 1)` is the
    // reference `w'_approx = NTT^{-1}(A_hat o NTT(z) - NTT(c) o NTT(t1 2^d))`.
    for (i, k) in kats().iter().enumerate() {
        let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
        let a_hat = mldsa65::expand_a_hat(&tr.pk.rho);
        let a = mldsa65::a_from_a_hat(&a_hat);
        assert!(a.iter().flatten().flatten().all(|&x| (0..Q).contains(&x)), "KAT {i}: A is canonical");
        for r in 0..K {
            let p = mldsa65::residue_product(&a[r], &tr.pk.t1[r], &tr.c, &tr.z);
            assert_eq!(p.len(), 2 * N - 1);
            let w: [i64; N] = core::array::from_fn(|j| (p[j] - p.get(j + N).copied().unwrap_or(0)).rem_euclid(Q));
            assert_eq!(w, tr.w_approx[r], "KAT {i} row {r}");
        }
    }
}

#[test]
fn honest_kats_satisfy_the_descriptor() {
    let c = circuit();
    for (i, k) in kats().iter().enumerate() {
        let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
        let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
        let a = c.assign(&st, &Choices::honest(&tr));
        assert!(a.closes, "KAT {i}: every derived equation closes");
        assert_eq!(c.violations(&a), Vec::<String>::new(), "KAT {i}");
        assert!(a.keccak_holds(), "KAT {i}");
        assert_eq!((a.c, &a.w_approx, &a.w1), (tr.c, &tr.w_approx, &tr.w1), "KAT {i}: the reference c, w'_approx and w1");
        let field_k = c.assign_residue(&st, &Choices::honest(&tr), &|_| {}, Quotient::Field);
        assert_eq!(field_k.fills.iter().map(|f| f.rows()).sum::<usize>(), c.rows());
        assert_eq!(c.violations(&field_k), Vec::<String>::new(), "KAT {i}: exact quotients agree in Fp");
    }
}

#[test]
fn honest_kats_prove_and_verify() {
    let c = circuit();
    for (i, k) in kats().iter().enumerate().skip(1) {
        let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
        let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
        let proof = c.prove_assignment(&c.assign(&st, &Choices::honest(&tr)), &mut XofRng::from_seed([i as u8; 32]));
        c.verify_message(&k.pk, &k.m_prime, &proof).unwrap_or_else(|e| panic!("KAT {i}: {e:?}"));
    }
}

#[test]
fn honest_kat_proves_and_binds_the_statement() {
    let c = circuit();
    let (st, ch) = instance(0);
    let t0 = Instant::now();
    let a = c.assign(&st, &ch);
    let t_assign = t0.elapsed();
    let t0 = Instant::now();
    let proof = c.prove_assignment(&a, &mut XofRng::from_seed([1; 32]));
    let t_prove = t0.elapsed();
    let t0 = Instant::now();
    c.verify(&st, &proof).expect("honest proof verifies");
    let t_verify = t0.elapsed();
    let k = &kats()[0];
    c.verify_message(&k.pk, &k.m_prime, &proof).expect("verifies against the key and message");
    let mut other = k.m_prime.clone();
    other[0] ^= 1;
    assert!(matches!(c.verify_message(&k.pk, &other, &proof), Err(VerifyError::Proof(_))), "the message is bound");
    println!(
        "mldsa65_residue: proof {} bytes, witness {:?}, prove {:?}, verify {:?}, rows {}, committed cells {}",
        proof.to_bytes().len(),
        t_assign,
        t_prove,
        t_verify,
        c.rows(),
        c.committed_cells()
    );

    // The same proof against a different statement: `A` (through `A_hat`), `t1`, `mu`.
    let mut wrong_a = st.clone();
    wrong_a.a_hat[2][3][17] = (wrong_a.a_hat[2][3][17] + 1) % Q;
    assert!(matches!(c.verify(&wrong_a, &proof), Err(VerifyError::Proof(_))), "A_hat is bound");
    let mut wrong_t1 = st.clone();
    wrong_t1.t1[5][200] ^= 1;
    assert!(matches!(c.verify(&wrong_t1, &proof), Err(VerifyError::Proof(_))), "t1 is bound");
    let mut wrong_mu = st.clone();
    wrong_mu.mu[63] ^= 0x80;
    assert!(matches!(c.verify(&wrong_mu, &proof), Err(VerifyError::Proof(_))), "mu is bound");
    let mut wide = st.clone();
    wide.a_hat[0][0][0] += Q;
    assert_eq!(c.verify(&wide, &proof), Err(VerifyError::Range), "A_hat is reduced mod q");
    let mut wide_t1 = st.clone();
    wide_t1.t1[0][0] = 1 << 10;
    assert_eq!(c.verify(&wide_t1, &proof), Err(VerifyError::Range), "t1 has 10 bits");
}

#[test]
fn residue_path_never_runs_the_row_machine() {
    let (st, ch) = instance(0);
    let before = row_machine_runs();
    let c = circuit();
    let proof = c.prove_assignment(&c.assign(&st, &ch), &mut XofRng::from_seed([9; 32]));
    c.verify(&st, &proof).expect("honest proof verifies");
    assert_eq!(row_machine_runs(), before, "assign, prove and verify of mldsa65_residue run no NTT row");
    // The counter is live: the mldsa65_verify filler runs the row machine.
    let _ = MlDsaCircuit::get().assign(&st, &ch);
    assert!(row_machine_runs() > before, "mldsa65_verify runs the row machine");
}

#[test]
fn k_coefficient_out_of_range_is_refused() {
    // The prover claims `w'_r[j] + 1` and takes `k_j` as the field quotient
    // `(P_j - P_{j+256} - w') / q` in `Fp`. The identity then holds in `Fp[X]` (no eval-check
    // violation), but that `k` is not a 32-bit number: only the booleanity of `kb31` refuses it.
    let (st, ch) = instance(0);
    let (r, j) = quiet_coefficient(&st, &ch);
    let a = circuit().assign_residue(&st, &ch, &|w| w[r][j] += 1, Quotient::Field);
    assert!(!a.closes);
    refused(&st, &a, &["hr/hrb_kb31"], 10, zerocheck("hr"));
}

#[test]
fn w_approx_not_matching_az_minus_ct_is_refused() {
    // The prover claims `w'_r[j] + 1` (UseHint, the sponge and every range check stay valid) and
    // keeps `k` the in-range integer quotient: the identity misses by one at `X^{resBase r + j}`.
    let (st, ch) = instance(0);
    let (r, j) = quiet_coefficient(&st, &ch);
    let a = circuit().assign_residue(&st, &ch, &|w| w[r][j] += 1, Quotient::Integer);
    assert_eq!(a.w1, circuit().assign(&st, &ch).w1, "the sponge input is unchanged");
    refused(&st, &a, &["eval/residue"], 11, channel());
}

#[test]
fn h_quotient_off_by_one_coefficient_is_refused() {
    // `h_2[17]`, the quotient by `X^256 + 1`, is one more than `P_{256+17}`.
    let (st, ch) = instance(0);
    let mut a = circuit().assign(&st, &ch);
    let row = 2 * N + 17;
    let hr = a.fill_mut("hr");
    let v = hr.get("hq", row);
    hr.set_fp("hq", row, v + dsig_field::Fp::ONE);
    refused(&st, &a, &["eval/residue"], 12, channel());
}

#[test]
fn k_off_by_one_is_refused() {
    // `k_4[100]` is one more than the integer quotient, still a 32-bit number.
    let (st, ch) = instance(0);
    let mut a = circuit().assign(&st, &ch);
    let row = 4 * N + 100;
    let hr = a.fill_mut("hr");
    let k = hr.bits("kb", 32, row) as i128;
    assert!(hr.set_bits_exact("kb", 32, row, k + 1));
    refused(&st, &a, &["eval/residue"], 13, channel());
}

#[test]
fn z_at_gamma1_minus_beta_is_refused() {
    // `zs = 2 (gamma1 - beta - 1) + 1`: `zs + 393 = 2^20` has no 20-bit decomposition, and
    // written exactly its top column is 2. `w'_approx` follows the new `z`, so `w1` and the
    // sponge change too.
    let (st, mut ch) = instance(0);
    ch.z[0][0] = (GAMMA1 - BETA) as i32;
    let a = circuit().assign(&st, &ch);
    refused(&st, &a, &["z/zb_zc19", "bus/kf_wout"], 14, zerocheck("z"));
}

#[test]
fn z_at_minus_gamma1_plus_beta_is_refused() {
    // `zs = -1`: written exactly, the top column of `zb` is `-1`.
    let (st, mut ch) = instance(0);
    ch.z[3][100] = -(GAMMA1 - BETA) as i32;
    let a = circuit().assign(&st, &ch);
    refused(&st, &a, &["z/zb_zb19", "bus/kf_wout"], 15, zerocheck("z"));
}

#[test]
fn hint_weight_omega_plus_one_is_refused() {
    let (st, mut ch) = instance(0);
    let mut weight: usize = ch.h.iter().map(|p| p.iter().filter(|&&b| b).count()).sum();
    for (r, j) in (0..K).flat_map(|r| (0..N).map(move |j| (r, j))) {
        if weight == OMEGA + 1 {
            break;
        }
        if !ch.h[r][j] {
            ch.h[r][j] = true;
            weight += 1;
        }
    }
    let a = circuit().assign(&st, &ch);
    refused(&st, &a, &["h/h_weight", "bus/kf_wout"], 16, zerocheck("h"));
}

#[test]
fn flipped_w1_bit_is_refused() {
    // Bit `0` of `w1[0][0]` as absorbed by the sponge differs from the one UseHint computed.
    let (st, ch) = instance(0);
    let mut a = circuit().assign(&st, &ch);
    let row = a.fill("h").u("ka0", 0) as usize;
    let kin = a.fill_mut("kin");
    assert_eq!(kin.u("sx", row), 0, "the first block is absorbed into the zero state");
    for col in ["blk", "bit"] {
        let v = kin.u(col, row);
        kin.set(col, row, 1 - v);
    }
    refused(&st, &a, &["bus/h_k0", "bus/kf_bin"], 17, channel());
}

#[test]
fn rejected_sample_in_ball_byte_claimed_accepted_is_refused() {
    // The first byte the FIPS loop rejects is accepted instead; `c`, `w'_approx`, `k`, `h` and
    // `w1` follow, so the residue identity holds for the wrong challenge.
    let (st, mut ch) = instance(0);
    let bytes = candidate_bytes(&ch.kout[7], &ch.kout[8]);
    let fips = fips_accepts(&bytes);
    let accepted_before = |t: usize| fips[..t].iter().filter(|&&a| a).count();
    let t = (0..bytes.len()).find(|&t| !fips[t] && accepted_before(t) < 49).expect("a rejected candidate");
    ch.accepts[t] = true;
    let a = circuit().assign(&st, &ch);
    refused(&st, &a, &["st/st_le", "bus/kf_wout"], 18, zerocheck("st"));
}

#[test]
fn sample_in_ball_second_block_wiring_and_rejection() {
    let c = circuit();
    let (st, mut ch) = instance(0);

    // Block 0 candidate bytes all 255 -> 0 accepts in block 0, all 49 accepts from block 1.
    let mut k7: State = [0u64; 25];
    k7[0] = 0x1234_5678_9abc_def0;
    for lane in &mut k7[1..17] {
        *lane = u64::MAX;
    }
    let mut k8 = k7;
    keccak_f(&mut k8);
    ch.kout[7] = k7;
    ch.kout[8] = k8;
    let bytes = candidate_bytes(&k7, &k8);
    let fips = fips_accepts(&bytes);
    assert!(fips[..128].iter().all(|&a| !a));
    assert_eq!(fips[128..].iter().filter(|&&a| a).count(), TAU);
    ch.accepts = fips;

    let a = c.assign(&st, &ch);
    assert!(a.closes);
    assert_eq!(c.violations(&a), ["bus/kf_wout"]);

    let accepted_before = |t: usize| fips[..t].iter().filter(|&&a| a).count();
    let bad_t = (128..bytes.len())
        .find(|&t| !fips[t] && accepted_before(t) < TAU)
        .expect("a rejected candidate in block 1");
    let mut bad_ch = ch.clone();
    bad_ch.accepts[bad_t] = true;
    let bad_a = c.assign(&st, &bad_ch);
    assert_eq!(c.violations(&bad_a), ["st/st_le", "bus/kf_wout"]);

    // Tampering with `kout[8]` on an honest KAT is refused by `bus/kf_wout`.
    let (st0, mut ch0) = instance(0);
    ch0.kout[8][0] ^= 1;
    let a0 = c.assign(&st0, &ch0);
    assert!(a0.closes);
    assert!(!a0.keccak_holds());
    assert_eq!(c.violations(&a0), ["bus/kf_wout"]);
}

#[test]
fn tampered_ctilde_is_refused() {
    // The prover claims a different `c_tilde` as the output of the last absorb; only the
    // `kf_wout` link between the Keccak rounds and `kout` refuses it.
    let (st, mut ch) = instance(0);
    ch.kout[6][0] ^= 1;
    let a = circuit().assign(&st, &ch);
    assert!(a.closes);
    assert!(!a.keccak_holds());
    refused(&st, &a, &["bus/kf_wout"], 19, channel());
}

#[test]
fn keyless_forgery_on_unsigned_message_is_refused() {
    // `tests/attack_mldsa65_forgery.rs` on the residue circuit: `z = 0`, `h = 0` and Keccak
    // outputs of the forger's choosing for a message the key never signed. The residue identity
    // holds for that `z` and `c`; only the Keccak tables refuse it.
    let pk = kats().swap_remove(0).pk;
    let m_prime = format_message(b"this message was never signed by the holder of this key", b"").expect("context");
    let st = Statement::for_message(&pk, &m_prime).expect("public key");
    let mut kout: [State; PERMS] = [[0u64; 25]; PERMS];
    kout[6] = core::array::from_fn(|i| 0x0101_0101_0101_0101u64.wrapping_mul(0x5a + i as u64));
    let accepts = fips_accepts(&candidate_bytes(&kout[7], &kout[8]));
    let ch = Choices { z: vec![[0i32; N]; L], h: vec![[false; N]; K], kout, accepts };
    let a = circuit().assign(&st, &ch);
    assert!(a.closes, "the forged assignment fits every decomposition");
    assert!(!a.keccak_holds());
    refused(&st, &a, &["bus/kf_wout"], 20, channel());
}
