//! `mldsa65_circuit`: HVZK proofs of ML-DSA-65 verification against the Lean-emitted
//! `mldsa65_verify` descriptor, and teeth that each break one constraint family.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{BETA, GAMMA1, K, N, OMEGA, PK_BYTES, SIG_BYTES, format_message, verify_trace};
use dsig_realcrypto::mldsa65_circuit::*;
use dsig_realcrypto::pinned::Pinned;

struct Kat {
    pk: Vec<u8>,
    m_prime: Vec<u8>,
    sig: Vec<u8>,
}

fn field(s: &str) -> Vec<u8> {
    if s == "-" { Vec::new() } else { hex(s) }
}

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

/// The statement and honest choices of KAT `i`.
fn instance(i: usize) -> (Statement, Choices) {
    let k = &kats()[i];
    let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
    let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
    assert_eq!(st.mu, tr.mu);
    (st, Choices::honest(&tr))
}

fn prove(st: &Statement, ch: &Choices, seed: u8) -> Result<KeccakPending, VerifyError> {
    let c = MlDsaCircuit::get();
    let proof = c.prove_assignment(&c.assign(st, ch), &mut XofRng::from_seed([seed; 32]));
    c.verify(st, &proof)
}

fn zerocheck(table: &str) -> Result<KeccakPending, VerifyError> {
    Err(VerifyError::Proof(ZkVerifyError::Zerocheck { table: table.into() }))
}

#[test]
fn descriptor_loads_under_its_pin() {
    let d = Pinned::MlDsa65Verify.load();
    assert_eq!(d.tables().len(), TABLES.len());
    let c = MlDsaCircuit::get();
    println!("mldsa65_verify: rows {}, committed cells {}", c.rows(), c.committed_cells());
}

#[test]
fn honest_kats_satisfy_the_descriptor() {
    let c = MlDsaCircuit::get();
    for (i, k) in kats().iter().enumerate() {
        let tr = verify_trace(&k.pk, &k.m_prime, &k.sig).expect("decodes");
        let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
        let a = c.assign(&st, &Choices::honest(&tr));
        assert!(a.closes, "KAT {i}: every derived equation closes");
        assert_eq!(c.violations(&a), Vec::<String>::new(), "KAT {i}");
        assert!(a.keccak_holds(), "KAT {i}: kout is Keccak-f of kin");
        assert_eq!((a.c, &a.w_approx, &a.w1), (tr.c, &tr.w_approx, &tr.w1), "KAT {i}: the circuit's c, w'_approx and w1 are the reference ones");
    }
}

#[test]
fn honest_kat_passes_verify_zk_with_keccak_pending_and_binds_the_statement() {
    let c = MlDsaCircuit::get();
    let (st, ch) = instance(0);
    let t0 = Instant::now();
    let a = c.assign(&st, &ch);
    let t_assign = t0.elapsed();
    let t0 = Instant::now();
    let proof = c.prove_assignment(&a, &mut XofRng::from_seed([1; 32]));
    let t_prove = t0.elapsed();
    let t0 = Instant::now();
    let pending = c.verify(&st, &proof).expect("honest proof passes verify_zk").into_obligations();
    let t_verify = t0.elapsed();
    assert_eq!(pending.len(), 1);
    assert_eq!((pending[0].name.as_str(), pending[0].log_rows), ("mldsa_perm", 14));
    println!(
        "mldsa65_verify: proof {} bytes, witness {:?}, prove {:?}, verify {:?}, rows {}, committed cells {}; Keccak obligation undischarged",
        proof.to_bytes().len(),
        t_assign,
        t_prove,
        t_verify,
        c.rows(),
        c.committed_cells()
    );

    // The same proof against a different statement.
    let mut wrong_a = st.clone();
    wrong_a.a_hat[2][3][17] = (wrong_a.a_hat[2][3][17] + 1) % 8_380_417;
    assert!(matches!(c.verify(&wrong_a, &proof), Err(VerifyError::Proof(_))), "A_hat is bound");
    let mut wrong_t1 = st.clone();
    wrong_t1.t1[5][200] ^= 1;
    assert!(matches!(c.verify(&wrong_t1, &proof), Err(VerifyError::Proof(_))), "t1 is bound");
    let mut wrong_mu = st.clone();
    wrong_mu.mu[63] ^= 0x80;
    assert!(matches!(c.verify(&wrong_mu, &proof), Err(VerifyError::Proof(_))), "mu is bound");
    let mut wide = st.clone();
    wide.a_hat[0][0][0] += 8_380_417;
    assert_eq!(c.verify(&wide, &proof), Err(VerifyError::Range), "A_hat is reduced mod q");
}

#[test]
fn wrong_a_hat_is_refused_by_the_expand_a_check() {
    let k = &kats()[0];
    let st = Statement::for_message(&k.pk, &k.m_prime).expect("public key");
    assert_eq!(Statement::with_a_hat(&k.pk, &st.mu, &st.a_hat), Ok(st.clone()));
    let mut a = st.a_hat.clone();
    a[0][0][0] = (a[0][0][0] + 1) % 8_380_417;
    assert_eq!(Statement::with_a_hat(&k.pk, &st.mu, &a), Err(VerifyError::ExpandA));
    let mut swapped = st.a_hat.clone();
    swapped.swap(0, 1);
    assert_eq!(Statement::with_a_hat(&k.pk, &st.mu, &swapped), Err(VerifyError::ExpandA));
}

/// Each tooth: the assignment violates exactly one constraint, and the proof is rejected at it.
fn tooth(st: &Statement, ch: &Choices, want: &[&str], seed: u8, err: Result<KeccakPending, VerifyError>) {
    let c = MlDsaCircuit::get();
    let a = c.assign(st, ch);
    assert_eq!(c.violations(&a), want);
    assert_eq!(prove(st, ch, seed), err);
}

#[test]
fn tooth_z_at_gamma1_minus_beta_rejected() {
    // `w'_approx` follows the new `z`. The exact row `3144 + 8 zs` is `2^23 = q + 8191`; its
    // reduced pair `v = 8191`, `k = 1` satisfies `m_op`, and only `m_ex` (`k = 0`) refuses it.
    let (st, mut ch) = instance(0);
    ch.z[0][0] = (GAMMA1 - BETA) as i32;
    tooth(&st, &ch, &["m/m_ex"], 2, zerocheck("m"));
}

#[test]
fn tooth_z_at_minus_gamma1_plus_beta_rejected() {
    // `zs = z + gamma1 - beta - 1 = -1` is represented as `q - 1`; the exact row is again refused
    // only by `m_ex`.
    let (st, mut ch) = instance(0);
    ch.z[3][100] = -(GAMMA1 - BETA) as i32;
    tooth(&st, &ch, &["m/m_ex"], 7, zerocheck("m"));
}

#[test]
fn tooth_hint_weight_omega_plus_one_rejected() {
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
    tooth(&st, &ch, &["h/h_weight"], 3, zerocheck("h"));
}

#[test]
fn tooth_flipped_w1_bit_rejected() {
    // Bit `0` of `w1[0][0]` as absorbed by the sponge differs from the one UseHint computed.
    let c = MlDsaCircuit::get();
    let (st, ch) = instance(0);
    let mut a = c.assign(&st, &ch);
    let row = a.fill("h").u("ka0", 0) as usize;
    let kin = a.fill_mut("kin");
    assert_eq!(kin.u("sx", row), 0, "the first block is absorbed into the zero state");
    for col in ["blk", "bit"] {
        let v = kin.u(col, row);
        kin.set(col, row, 1 - v);
    }
    assert_eq!(c.violations(&a), ["bus/h_k0"]);
    let proof = c.prove_assignment(&a, &mut XofRng::from_seed([4; 32]));
    assert_eq!(c.verify(&st, &proof), Err(VerifyError::Proof(ZkVerifyError::ChannelBalance)));
}

#[test]
fn tooth_rejected_sample_in_ball_byte_claimed_accepted() {
    // The first byte the FIPS loop rejects is accepted instead; `c`, `w'_approx` and `w1` follow.
    let (st, mut ch) = instance(0);
    let bytes = candidate_bytes(&ch.kout[7]);
    let fips = fips_accepts(&bytes);
    let accepted_before = |t: usize| fips[..t].iter().filter(|&&a| a).count();
    let t = (0..bytes.len()).find(|&t| !fips[t] && accepted_before(t) < 49).expect("a rejected candidate");
    ch.accepts[t] = true;
    tooth(&st, &ch, &["st/st_le"], 5, zerocheck("st"));
}

#[test]
fn tampered_ctilde_passes_verify_zk_and_breaks_only_the_undischarged_keccak_relation() {
    // The prover claims a different `c_tilde` as the output of the last absorb. No gate or bus
    // relates `kin.bit` to `kout.bit`, so the assignment satisfies the descriptor and `verify_zk`
    // accepts; the Keccak relation is false, and only discharging `KeccakPending` would catch it.
    let c = MlDsaCircuit::get();
    let (st, mut ch) = instance(0);
    ch.kout[6][0] ^= 1;
    let a = c.assign(&st, &ch);
    assert!(a.closes);
    assert_eq!(c.violations(&a), Vec::<String>::new());
    assert!(!a.keccak_holds(), "kout[6] is not Keccak-f of kin[6]");
    let pending = prove(&st, &ch, 6).expect("verify_zk does not check the Keccak relation").into_obligations();
    assert_eq!(pending.len(), 1);
}
