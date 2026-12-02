//! `nfa_absence`: the Lean checker mirror, its synthesizer, Poseidon2 KAT parity with Lean,
//! and the pinned bound-commitment HVZK proofs.

use dsig_certs::nfa_absence::*;
use dsig_field::Fp;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_piop::ZkVerifyError;

fn set(n: usize, qs: &[usize]) -> StateSet {
    let mut s = StateSet::empty(n);
    qs.iter().for_each(|&q| s.insert(q));
    s
}

#[test]
fn poseidon2_matches_lean_kat() {
    // `Dsig.Emit.Guardrail.permuteKatInput -> permuteKatOutput`.
    let mut s: [Fp; 16] = core::array::from_fn(|i| if i < 12 { Fp::new((i + 1) as u64) } else { Fp::ZERO });
    poseidon2_permute(&mut s);
    let expected: [u64; 16] = [
        906882944078304346,
        485323831055847716,
        2135443702795363075,
        887161628451085632,
        147763403069783424,
        1572595161151887575,
        1795090120410770769,
        1967539513291735578,
        701490114437589007,
        19080384607210215,
        1584169599758297182,
        309340818310727727,
        2029106706190622868,
        640732276316193565,
        578290219424427366,
        282751783851681339,
    ];
    assert_eq!(s.map(|x| x.value()), expected);
}

#[test]
fn lean_guard_example_accepts() {
    let a = Nfa::new(3, 1, |q| q == 0, |q| q == 2, |q, _, r| q == r);
    assert!(check_nfa_upper_subset(&a, &[0], &set(3, &[0]), &[set(3, &[0, 1])]));
}

#[test]
fn regression_nfa_underclosed_subset_forges_absence() {
    let a = Nfa::new(1, 1, |_| true, |_| true, |_, _, _| true);
    assert!(check_nfa_path(&a, &[0], &[0, 0]));
    assert!(a.accepts(&[0]));
    assert!(!check_nfa_upper_subset(&a, &[0], &set(1, &[0]), &[set(1, &[])]));
}

#[test]
fn regression_missing_nfa_edge_rejected() {
    let a = Nfa::new(2, 1, |q| q == 0, |q| q == 1, |_, _, _| false);
    assert!(!check_nfa_path(&a, &[0], &[0, 1]));
}

fn random_nfa(rng: &mut SplitMix64) -> Nfa {
    let n = 1 + (rng.next_u64() % 6) as usize;
    let sigma = 1 + (rng.next_u64() % 3) as usize;
    let bits: Vec<bool> = (0..n * sigma * n + 2 * n).map(|_| rng.next_u64().is_multiple_of(4)).collect();
    Nfa::new(n, sigma, |q| bits[q], |q| bits[n + q], |q, x, r| bits[2 * n + (q * sigma + x) * n + r])
}

fn brute_accepts(a: &Nfa, w: &[usize]) -> bool {
    fn go(a: &Nfa, q: usize, w: &[usize]) -> bool {
        match w.split_first() {
            None => a.accept().contains(q),
            Some((&x, rest)) => (0..a.num_states()).any(|r| a.edge(q, x, r) && go(a, r, rest)),
        }
    }
    a.init().iter().any(|q| go(a, q, w))
}

#[test]
fn synthesizer_is_complete_and_checker_sound_on_random_nfas() {
    let mut rng = SplitMix64::new(13);
    for _ in 0..400 {
        let a = random_nfa(&mut rng);
        let len = (rng.next_u64() % 7) as usize;
        let w: Vec<usize> = (0..len).map(|_| (rng.next_u64() % a.alphabet() as u64) as usize).collect();
        let truth = brute_accepts(&a, &w);
        assert_eq!(a.accepts(&w), truth);
        match synthesize(&a, &w) {
            Some((start, rows)) => {
                assert!(!truth);
                assert!(check_nfa_upper_subset(&a, &w, &start, &rows));
                if !rows.is_empty() {
                    let mut big = rows.clone();
                    for q in 0..a.num_states() {
                        big[0].insert(q);
                    }
                    let closed = (1..big.len()).all(|i| a.step_set(&big[i - 1], w[i]).is_subset(&big[i]));
                    let absent = big.last().expect("row").iter().all(|q| !a.accept().contains(q));
                    assert_eq!(check_nfa_upper_subset(&a, &w, &start, &big), closed && absent);
                }
            }
            None => assert!(truth),
        }
    }
}

#[test]
fn kth_from_end_blows_up_under_determinization() {
    let a = kth_from_end_nfa(20);
    assert_eq!(a.num_states(), 22);
    assert!(a.num_edges() <= 3 * 22);
    assert_eq!(a.determinized_size(1 << 16), None, "subset DFA exceeds 2^16 states");
    assert_eq!(kth_from_end_nfa(10).determinized_size(1 << 16), Some(1 << 11));
}

fn word_kth(rng: &mut SplitMix64, len: usize, kth_letter: usize) -> Vec<usize> {
    let mut w: Vec<usize> = (0..len).map(|_| (rng.next_u64() & 1) as usize).collect();
    w[len - 21] = kth_letter;
    w
}

fn salt(seed: [u8; 32]) -> WordSalt {
    let mut rng = XofRng::from_seed(seed);
    core::array::from_fn(|_| rng.fp())
}

#[test]
fn kth20_zk_proof_accepts_absent_word_and_rejects_forgeries() {
    let c = NfaAbsenceCircuit::kth20();
    assert_eq!(c.capacity(), 64);
    let mut rng = SplitMix64::new(5);
    let mut zk = XofRng::from_seed([7; 32]);
    let s = salt([11; 32]);

    let absent = word_kth(&mut rng, 50, 1);
    let tr = c.trace(&absent).expect("absent word has a certificate");
    let (commit, proof) = c.prove(&tr, &s, &mut zk);
    assert_eq!(commit, c.commit_word(&absent, &s));
    c.verify(&commit, &proof).expect("honest bound proof verifies");

    // Flipping 1 bit of the public commitment MUST FAIL.
    let mut bad_commit = commit;
    bad_commit[0] += Fp::ONE;
    assert!(c.verify(&bad_commit, &proof).is_err(), "flipped commitment must fail");

    let present = word_kth(&mut rng, 50, 0);
    assert!(c.nfa().accepts(&present));
    assert!(c.trace(&present).is_none());

    // Forge 1: run the honest trace of `present` but erase the accepting state from the final set.
    let pad = c.nfa().alphabet();
    let mut forged = forged_trace(&c, &present, pad);
    forged.nxt[present.len() - 1].remove(21);
    for i in present.len()..c.capacity() {
        forged.cur[i].remove(21);
        forged.nxt[i].remove(21);
    }
    let (fc, fp) = c.prove(&forged, &s, &mut zk);
    assert!(matches!(c.verify(&fc, &fp), Err(ZkVerifyError::Zerocheck { .. })));

    // Forge 2: break the chaining instead.
    let mut unlinked = forged_trace(&c, &present, pad);
    for i in present.len()..c.capacity() {
        unlinked.cur[i].remove(21);
        unlinked.nxt[i].remove(21);
    }
    let (uc, up) = c.prove(&unlinked, &s, &mut zk);
    assert!(matches!(c.verify(&uc, &up), Err(ZkVerifyError::ChannelBalance)));

    // Forge 3: substitute the empty word's honest proof against `present`'s commitment!
    let present_commit = c.commit_word(&present, &s);
    let empty_tr = c.trace(&[]).expect("empty word absent");
    let (_, empty_proof) = c.prove(&empty_tr, &s, &mut zk);
    assert!(c.verify(&present_commit, &empty_proof).is_err(), "empty-word proof must fail against present commitment");
    let direct_forged = c.prove_against(&empty_tr, &s, &present_commit, &mut zk);
    assert!(
        matches!(c.verify(&present_commit, &direct_forged), Err(ZkVerifyError::Zerocheck { .. })),
        "proving empty trace against present commitment must fail zerocheck"
    );
}

fn forged_trace(c: &NfaAbsenceCircuit, w: &[usize], pad: usize) -> Trace {
    let a = c.nfa();
    let sym: Vec<usize> = (0..c.capacity()).map(|i| w.get(i).copied().unwrap_or(pad)).collect();
    let (mut cur, mut nxt) = (Vec::new(), Vec::new());
    let mut s = a.init().clone();
    for &x in &sym {
        let t = if x == pad { s.clone() } else { a.step_set(&s, x) };
        cur.push(s);
        nxt.push(t.clone());
        s = t;
    }
    Trace { sym, cur, nxt }
}

fn classes(doc: &[u8]) -> Vec<usize> {
    doc.iter().map(|&b| akia_class(b)).collect()
}

#[test]
fn regression_akia_secret_scanner_bound_commitment_and_forgeries() {
    let c = NfaAbsenceCircuit::akia();
    let mut zk = XofRng::from_seed([9; 32]);
    let s1 = salt([21; 32]);
    let s2 = salt([22; 32]);

    let clean = b"deploy: region=us-east-1 user=AKIB0000 note='AKIA' then space AKI AKIAX";
    let w = classes(clean);
    assert!(!c.nfa().accepts(&w));
    let (commit, proof) = c.prove(&c.trace(&w).expect("clean"), &s1, &mut zk);
    assert_eq!(commit, c.commit_word(&w, &s1));
    c.verify(&commit, &proof).expect("clean document verifies");

    // High-level byte API + fresh-salt hiding check + verify latency telemetry.
    let t_prove = std::time::Instant::now();
    let (hello_c1, hello_p1) = prove_akia_absent(b"hello world", &s1, &mut zk).expect("clean bytes");
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;
    let (hello_c2, hello_p2) = prove_akia_absent(b"hello world", &s2, &mut zk).expect("clean bytes");
    assert_eq!(hello_c1, commit_akia_bytes(b"hello world", &s1));
    assert_ne!(hello_c1, hello_c2, "fresh salt hides identical payloads");
    let t_ver = std::time::Instant::now();
    verify_akia_absent(&hello_c1, &hello_p1).expect("hello s1 verifies");
    let ver_ms = t_ver.elapsed().as_secs_f64() * 1000.0;
    eprintln!("akia bound prove={prove_ms:.2}ms verify={ver_ms:.2}ms");
    verify_akia_absent(&hello_c2, &hello_p2).expect("hello s2 verifies");

    let leaked = b"aws_access_key_id = AKIAIOSFODNN7EXAMPLE";
    let wl = classes(leaked);
    assert!(c.nfa().accepts(&wl));
    assert!(c.trace(&wl).is_none());
    assert!(prove_akia_absent(leaked, &s1, &mut zk).is_none());

    // regression: forging w = [] or w = "hello" against commit("AKIAIOSFODNN7EXAMPLE", s1) MUST FAIL!
    let leak_commit = commit_akia_bytes(leaked, &s1);
    let (_, empty_proof) = prove_akia_absent(b"", &s1, &mut zk).expect("empty absent");
    assert!(verify_akia_absent(&leak_commit, &empty_proof).is_err(), "empty proof rejected against leak commitment");
    assert!(verify_akia_absent(&leak_commit, &hello_p1).is_err(), "hello proof rejected against leak commitment");

    let empty_tr = c.trace(&[]).expect("empty");
    let forged_against_leak = c.prove_against(&empty_tr, &s1, &leak_commit, &mut zk);
    assert!(
        matches!(c.verify(&leak_commit, &forged_against_leak), Err(ZkVerifyError::Zerocheck { .. })),
        "direct empty-trace witness against leak commitment rejected"
    );

    // regression: flipping 1 bit of any limb of a valid commitment MUST FAIL!
    for limb in 0..4 {
        let mut flipped = hello_c1;
        flipped[limb] = Fp::new(flipped[limb].value() ^ 1);
        assert!(verify_akia_absent(&flipped, &hello_p1).is_err(), "1-bit flip on limb {limb} must fail");
    }

    // Forge 1: drop the sticky accept state everywhere it appears (under-closed rows).
    let mut f = forged_trace(&c, &wl, c.nfa().alphabet());
    for i in 0..c.capacity() {
        f.cur[i].remove(8);
        f.nxt[i].remove(8);
    }
    let (fc, fp) = c.prove(&f, &s1, &mut zk);
    assert!(matches!(c.verify(&fc, &fp), Err(ZkVerifyError::Zerocheck { .. })));

    // Forge 2: break the chaining instead (row i + 1 restarts from the initial set).
    let mut g = forged_trace(&c, &wl, c.nfa().alphabet());
    let k = wl.len() - 1;
    g.cur[k] = c.nfa().init().clone();
    g.nxt[k] = c.nfa().step_set(&g.cur[k], wl[k]);
    for i in k + 1..c.capacity() {
        g.cur[i] = g.nxt[i - 1].clone();
        g.nxt[i] = g.cur[i].clone();
    }
    assert!(g.nxt[c.capacity() - 1].iter().all(|q| !c.nfa().accept().contains(q)));
    let (gc, gp) = c.prove(&g, &s1, &mut zk);
    assert!(matches!(c.verify(&gc, &gp), Err(ZkVerifyError::ChannelBalance)));

    // Forge 3: non-trailing padding (padding row followed by real letter) MUST FAIL `mono_pad`!
    let mut non_trailing = c.trace(&classes(b"hello")).expect("clean");
    non_trailing.sym[0] = c.nfa().alphabet(); // pad at row 0 before real letters at rows 1..5
    let (ntc, ntp) = c.prove(&non_trailing, &s1, &mut zk);
    assert!(matches!(c.verify(&ntc, &ntp), Err(ZkVerifyError::Zerocheck { .. })));
}

#[test]
fn regression_letterless_row_rejected() {
    let c = NfaAbsenceCircuit::akia();
    let mut zk = XofRng::from_seed([3; 32]);
    let s = salt([31; 32]);
    let w = classes(b"AKIA1234");
    assert!(c.nfa().accepts(&w));
    let mut f = forged_trace(&c, &w, c.nfa().alphabet());
    f.sym[3] = c.nfa().alphabet() + 1;
    f.nxt[3] = f.cur[3].clone();
    let a = c.nfa();
    for i in 4..c.capacity() {
        f.cur[i] = f.nxt[i - 1].clone();
        f.nxt[i] = if f.sym[i] == a.alphabet() { f.cur[i].clone() } else { a.step_set(&f.cur[i], f.sym[i]) };
    }
    assert!(f.nxt[c.capacity() - 1].iter().all(|q| !a.accept().contains(q)));
    let (fc, fp) = c.prove(&f, &s, &mut zk);
    assert!(matches!(c.verify(&fc, &fp), Err(ZkVerifyError::Zerocheck { .. })));
}
