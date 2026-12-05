//! `mldsa65_circuit`: HVZK proofs of ML-DSA-65 verification against the Lean-emitted
//! `mldsa65_verify` descriptor, and falsifiers that each break one constraint family.

use std::time::Instant;

use dsig_field::keccak::{PI_SRC, RC, RHO, State, keccak_f};
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{BETA, GAMMA1, K, N, OMEGA, PK_BYTES, SIG_BYTES, TAU, format_message, verify_trace};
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

fn prove(st: &Statement, ch: &Choices, seed: u8) -> Result<(), VerifyError> {
    let c = MlDsaCircuit::get();
    let proof = c.prove_assignment(&c.assign(st, ch), &mut XofRng::from_seed([seed; 32]));
    c.verify(st, &proof)
}

fn zerocheck(table: &str) -> Result<(), VerifyError> {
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
        let ch = Choices::honest(&tr);
        let mut expected_k8 = ch.kout[7];
        keccak_f(&mut expected_k8);
        assert_eq!(ch.kout[8], expected_k8, "KAT {i}: kout[8] = keccak_f(kout[7])");
        let a = c.assign(&st, &ch);
        assert!(a.closes, "KAT {i}: every derived equation closes");
        assert_eq!(c.violations(&a), Vec::<String>::new(), "KAT {i}");
        assert!(a.keccak_holds(), "KAT {i}: kout is Keccak-f of kin (all 9 permutations)");
        assert_eq!((a.c, &a.w_approx, &a.w1), (tr.c, &tr.w_approx, &tr.w1), "KAT {i}: the circuit's c, w'_approx and w1 are the reference ones");
    }
}

#[test]
fn honest_kat_proves_and_binds_the_statement() {
    let c = MlDsaCircuit::get();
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
        "mldsa65_verify: proof {} bytes, witness {:?}, prove {:?}, verify {:?}, rows {}, committed cells {}",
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

/// Each falsifier: the assignment violates exactly the constraints `want`, and the proof is rejected at
/// the first of them. A tamper with the signature or the challenge also changes the sponge input
/// (`w1`, `c`), so the Keccak outputs claimed for the honest signature no longer match the `kf`
/// rounds and the Keccak link (`bus/kf_wout`) refuses it too; keeping the sponge consistent after
/// such a tamper would need a fixed point of the hash, which is a forgery.
fn falsifier(st: &Statement, ch: &Choices, want: &[&str], seed: u8, err: Result<(), VerifyError>) {
    let c = MlDsaCircuit::get();
    let a = c.assign(st, ch);
    assert_eq!(c.violations(&a), want);
    assert_eq!(prove(st, ch, seed), err);
}

#[test]
fn regression_z_at_gamma1_minus_beta_rejected() {
    // `w'_approx` follows the new `z`. The exact row `3144 + 8 zs` is `2^23 = q + 8191`; its
    // reduced pair `v = 8191`, `k = 1` satisfies `m_op`, and only `m_ex` (`k = 0`) refuses it.
    let (st, mut ch) = instance(0);
    ch.z[0][0] = (GAMMA1 - BETA) as i32;
    falsifier(&st, &ch, &["m/m_ex", "bus/kf_wout"], 2, zerocheck("m"));
}

#[test]
fn regression_z_at_minus_gamma1_plus_beta_rejected() {
    // `zs = z + gamma1 - beta - 1 = -1` is represented as `q - 1`; the exact row is again refused
    // only by `m_ex`.
    let (st, mut ch) = instance(0);
    ch.z[3][100] = -(GAMMA1 - BETA) as i32;
    falsifier(&st, &ch, &["m/m_ex", "bus/kf_wout"], 7, zerocheck("m"));
}

#[test]
fn regression_hint_weight_omega_plus_one_rejected() {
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
    falsifier(&st, &ch, &["h/h_weight", "bus/kf_wout"], 3, zerocheck("h"));
}

#[test]
fn regression_flipped_w1_bit_rejected() {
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
    // The flipped `kin` bit no longer matches the bit `kpin` carries into round 0 (`kf_bin`).
    assert_eq!(c.violations(&a), ["bus/h_k0", "bus/kf_bin"]);
    let proof = c.prove_assignment(&a, &mut XofRng::from_seed([4; 32]));
    assert_eq!(c.verify(&st, &proof), Err(VerifyError::Proof(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_rejected_sample_in_ball_byte_claimed_accepted() {
    // The first byte the FIPS loop rejects is accepted instead; `c`, `w'_approx` and `w1` follow.
    let (st, mut ch) = instance(0);
    let bytes = candidate_bytes(&ch.kout[7], &ch.kout[8]);
    let fips = fips_accepts(&bytes);
    let accepted_before = |t: usize| fips[..t].iter().filter(|&&a| a).count();
    let t = (0..bytes.len()).find(|&t| !fips[t] && accepted_before(t) < 49).expect("a rejected candidate");
    ch.accepts[t] = true;
    falsifier(&st, &ch, &["st/st_le", "bus/kf_wout"], 5, zerocheck("st"));
}

/// Reference FIPS 204 Algorithm 29 `SampleInBall` directly over a 2-block squeeze `(kout7, kout8)`.
fn reference_sample_in_ball_2block(kout7: &State, kout8: &State) -> [i32; N] {
    let signs = kout7[0];
    let bytes = candidate_bytes(kout7, kout8);
    let mut c = [0i32; N];
    let mut pos = 0usize;
    for i in (N - TAU)..N {
        while bytes[pos] as usize > i {
            pos += 1;
        }
        let j = bytes[pos] as usize;
        pos += 1;
        c[i] = c[j];
        c[j] = if (signs >> (i + TAU - N)) & 1 == 1 { -1 } else { 1 };
    }
    c
}

#[test]
fn sample_in_ball_second_block_wiring_and_rejection() {
    let c = MlDsaCircuit::get();
    let (st, mut ch) = instance(0);

    // Construct `kout[7]` with all 128 block-0 candidate bytes equal to 255 (`> cur` for every
    // `cur` in `207..255`), so ZERO bytes are accepted from block 0 and all 49 accepted bytes
    // come from squeeze block 1 (`kout[8] = keccak_f(kout[7])`).
    let mut k7: State = [0u64; 25];
    k7[0] = 0x1234_5678_9abc_def0; // nontrivial sign bits
    for lane in &mut k7[1..17] {
        *lane = u64::MAX; // bytes 8..136 are all 255
    }
    let mut k8 = k7;
    keccak_f(&mut k8);
    ch.kout[7] = k7;
    ch.kout[8] = k8;
    let bytes = candidate_bytes(&ch.kout[7], &ch.kout[8]);
    let fips = fips_accepts(&bytes);
    assert!(fips[..128].iter().all(|&a| !a), "block 0 accepts zero bytes");
    assert_eq!(fips[128..].iter().filter(|&&a| a).count(), TAU, "all 49 accepted bytes come from block 1");
    ch.accepts = fips;

    let a = c.assign(&st, &ch);
    assert!(a.closes, "2-block SampleInBall assignment closes");
    assert_eq!(a.c, reference_sample_in_ball_2block(&k7, &k8), "circuit challenge matches FIPS Algorithm 29 over block 1");
    // Only `bus/kf_wout` fails (because `kout[7]` is synthetic and `w1` changed); every `st`,
    // `sp`, `sb`, `h`, `m`, and `kin[8] = kout[7] -> kout[8]` constraint holds.
    assert_eq!(c.violations(&a), ["bus/kf_wout"]);

    // Verify `kin[8]` equals `kout[7]` and `kout[8]` equals `keccak_f(kin[8])`.
    let (kin, kout) = (a.fill("kin"), a.fill("kout"));
    let mut kin8: State = [0; 25];
    let mut kout8_read: State = [0; 25];
    for i in 0..1600 {
        kin8[i / 64] |= kin.u("bit", 2048 * 8 + i) << (i % 64);
        kout8_read[i / 64] |= kout.u("bit", 2048 * 8 + i) << (i % 64);
    }
    assert_eq!(kin8, k7, "kin[8] copies kout[7]");
    let mut expected_k8 = kin8;
    keccak_f(&mut expected_k8);
    assert_eq!(kout8_read, expected_k8, "kout[8] = keccak_f(kin[8])");

    // Claiming a rejected block-2 candidate byte as accepted is caught by `st/st_le`.
    let accepted_before = |t: usize| fips[..t].iter().filter(|&&a| a).count();
    let bad_t = (128..bytes.len())
        .find(|&t| !fips[t] && accepted_before(t) < TAU)
        .expect("a rejected candidate in block 1");
    let mut bad_ch = ch.clone();
    bad_ch.accepts[bad_t] = true;
    let bad_a = c.assign(&st, &bad_ch);
    assert_eq!(c.violations(&bad_a), ["st/st_le", "bus/kf_wout"]);

    // Also test a split trace: 8 bytes accepted at the end of block 0 (`t = 120..128`) and the
    // remaining 41 bytes accepted in block 1 (`t >= 128`), exercising the block boundary.
    let mut k7_split = k7;
    k7_split[16] = 0x0706_0504_0302_0100; // bytes 128..136 of block 0 are 0..7 (all <= 207)
    let mut k8_split = k7_split;
    keccak_f(&mut k8_split);
    ch.kout[7] = k7_split;
    ch.kout[8] = k8_split;
    let split_fips = fips_accepts(&candidate_bytes(&k7_split, &k8_split));
    assert_eq!(split_fips[..128].iter().filter(|&&a| a).count(), 8);
    assert_eq!(split_fips[128..].iter().filter(|&&a| a).count(), TAU - 8);
    ch.accepts = split_fips;
    let a_split = c.assign(&st, &ch);
    assert!(a_split.closes);
    assert_eq!(a_split.c, reference_sample_in_ball_2block(&k7_split, &k8_split));
    assert_eq!(c.violations(&a_split), ["bus/kf_wout"]);
}

#[test]
fn regression_tampered_kout8_rejected_by_keccak_tables() {
    // Flipping a bit in `kout[8]` (squeeze block 1) is refused by `bus/kf_wout` even on a
    // 1-block KAT where no block-1 byte is accepted.
    let c = MlDsaCircuit::get();
    let (st, mut ch) = instance(0);
    ch.kout[8][0] ^= 1;
    let a = c.assign(&st, &ch);
    assert!(a.closes);
    assert!(!a.keccak_holds(), "kout[8] is not Keccak-f of kin[8]");
    assert_eq!(c.violations(&a), ["bus/kf_wout"]);
}

#[test]
fn regression_tampered_ctilde_rejected_by_the_keccak_tables() {
    // The prover claims a different `c_tilde` as the output of the last absorb. `kf` computes the
    // permutations from `kin`, so its round-23 output of permutations 6 and 7 differs from the
    // claimed `kout`; only the `kf_wout` link between them refuses it. Before the Keccak tables
    // this assignment satisfied the descriptor and `verify_zk` accepted it.
    let (st, mut ch) = instance(0);
    ch.kout[6][0] ^= 1;
    let a = MlDsaCircuit::get().assign(&st, &ch);
    assert!(a.closes);
    assert!(!a.keccak_holds(), "kout[6] is not Keccak-f of kin[6]");
    falsifier(&st, &ch, &["bus/kf_wout"], 6, Err(VerifyError::Proof(ZkVerifyError::ChannelBalance)));
}

/// The round output of input state `a` with theta offsets `d` (normally
/// `c[x-1] ^ rotl(c[x+1], 1)` of its column parities `c`).
fn round_with(a: &State, d: &[u64; 5], rc: u64) -> State {
    let mut t = *a;
    for x in 0..5 {
        for y in 0..5 {
            t[x + 5 * y] ^= d[x];
        }
    }
    let mut b = [0u64; 25];
    for i in 0..25 {
        let src = PI_SRC[i];
        b[i] = t[src].rotate_left(RHO[src]);
    }
    let mut o = [0u64; 25];
    for y in 0..5 {
        for x in 0..5 {
            o[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        }
    }
    o[0] ^= rc;
    o
}

fn parities(a: &State) -> [u64; 5] {
    core::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20])
}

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

/// Row `t + 1` takes `new` as its input with consistent theta columns, and keeps the honest
/// output: every bus balances, and only round gates of `kf` can fail.
fn restart_next_row(a: &mut Assignment, t: usize, new: &State) {
    let o_next = read_state(a, t + 1, "o");
    let c = parities(new);
    write_row(a, t + 1, new, &c, &offsets(&c), &o_next);
}

fn only_kf_gates(v: &[String], want: &str) {
    assert!(v.iter().any(|g| g == want), "{want} refuses it: {v:?}");
    assert!(v.iter().all(|g| g.starts_with("kf/kf_")), "no bus refuses it, only kf gates: {v:?}");
}

#[test]
fn regression_round_output_gate_is_load_bearing() {
    // Round 5 of permutation 2 outputs a state with bit 777 flipped, and round 6 starts from it.
    // Every bus balances; only the round-output gates of rows 5 and 6 refuse it.
    let c = MlDsaCircuit::get();
    let (st, ch) = instance(0);
    let mut a = c.assign(&st, &ch);
    let t = 24 * 2 + 5;
    let mut o = read_state(&a, t, "o");
    o[777 / 64] ^= 1 << (777 % 64);
    let s_in = read_state(&a, t, "a");
    let cc = parities(&s_in);
    write_row(&mut a, t, &s_in, &cc, &offsets(&cc), &o);
    restart_next_row(&mut a, t, &o);
    only_kf_gates(&c.violations(&a), "kf/kf_out777");
}

#[test]
fn regression_theta_parity_gate_is_load_bearing() {
    // Round 9 of permutation 4 uses a parity bit cx3z40 that is not the XOR of its column; its
    // offsets and output follow the wrong parity, and round 10 starts from that output. Every
    // bus balances; only the parity gate of row 9 and round gates of row 10 refuse it.
    let c = MlDsaCircuit::get();
    let (st, ch) = instance(0);
    let mut a = c.assign(&st, &ch);
    let t = 24 * 4 + 9;
    let s_in = read_state(&a, t, "a");
    let mut cc = parities(&s_in);
    cc[3] ^= 1 << 40;
    let d = offsets(&cc);
    let o = round_with(&s_in, &d, RC[9]);
    write_row(&mut a, t, &s_in, &cc, &d, &o);
    restart_next_row(&mut a, t, &o);
    let v = c.violations(&a);
    only_kf_gates(&v, "kf/kf_c3z40");
    assert!(!v.iter().any(|g| g.starts_with("kf/kf_d")), "the offsets follow the wrong parity: {v:?}");
}

#[test]
fn regression_theta_offset_gate_is_load_bearing() {
    // Round 17 of permutation 0 uses an offset bit dx1z0 that is not c[0] ^ rotl(c[2], 1); its
    // output follows the wrong offset, and round 18 starts from that output.
    let c = MlDsaCircuit::get();
    let (st, ch) = instance(0);
    let mut a = c.assign(&st, &ch);
    let t = 17;
    let s_in = read_state(&a, t, "a");
    let cc = parities(&s_in);
    let mut d = offsets(&cc);
    d[1] ^= 1;
    let o = round_with(&s_in, &d, RC[17]);
    write_row(&mut a, t, &s_in, &cc, &d, &o);
    restart_next_row(&mut a, t, &o);
    let v = c.violations(&a);
    only_kf_gates(&v, "kf/kf_d1z0");
    assert!(!v.iter().any(|g| g.starts_with("kf/kf_c")), "{v:?}");
}
