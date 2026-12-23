//! `nfa_absence`: the Lean checker mirror, its synthesizer, and the bound-commitment proofs on the
//! Lean circuits.

use dsig_certs::nfa_absence::*;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_slab::slab_circuit::SlabCircuitError;

fn set(n: usize, qs: &[usize]) -> StateSet {
    let mut s = StateSet::empty(n);
    qs.iter().for_each(|&q| s.insert(q));
    s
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
fn byte_dfa_decides_the_nfa_language() {
    let mut rng = SplitMix64::new(29);
    for _ in 0..200 {
        let a = random_nfa(&mut rng);
        let sigma = a.alphabet();
        let d = a.byte_dfa(|b| b as usize % sigma, 1 << 6).expect("at most 2^6 state sets");
        let len = (rng.next_u64() % 9) as usize;
        let bytes: Vec<u8> = (0..len).map(|_| rng.next_u64() as u8).collect();
        let w: Vec<usize> = bytes.iter().map(|&b| b as usize % sigma).collect();
        assert_eq!(d.accepts(&bytes), brute_accepts(&a, &w));
    }
    assert!(kth_from_end_nfa(20).byte_dfa(|b| b as usize % 2, 1 << 10).is_none());
}

#[test]
fn contains_akia_reads_bodies_of_any_length() {
    let mut body = vec![b'a'; 1 << 16];
    assert!(!contains_akia(&body));
    for at in [0, 127, 128, 40_000, body.len() - 8] {
        body[at..at + 8].copy_from_slice(b"AKIAIOSF");
        assert!(contains_akia(&body), "key at byte {at}");
        body[at..at + 8].fill(b'a');
    }
    assert!(contains_akia(b"AKAKIAIOSFODNN7EXAMPLE"), "a false start does not hide the key");
    assert!(!contains_akia(b"AKIAIOS"), "three key characters");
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
    core::array::from_fn(|_| rng.next_u64())
}

/// Lean's compiled check of the circuit refuses the witness of `tr`, whose commitment is the one
/// it opens, and so does the prover.
fn refused(c: &NfaAbsenceCircuit, tr: &Trace, s: &WordSalt, what: &str) {
    let (w, commitment) = c.witness(tr, s);
    let got = c.circuit().check_witness(&commitment, &w);
    assert!(matches!(got, Err(SlabCircuitError::Unsatisfied { .. })), "{what}: {got:?}");
    assert!(c.prove(tr, s, &mut XofRng::from_seed([1; 32])).is_err(), "{what}");
}

/// Every way to hide that `leak` is in the language: the honest run, an accepting state dropped at
/// the end, dropped everywhere, and the run restarted before the last letter.
fn hiding_a_leak_is_refused(c: &NfaAbsenceCircuit, leak: &[usize], s: &WordSalt) {
    let a = c.nfa();
    assert!(a.accepts(leak) && c.trace(leak).is_none());
    let honest = c.run(leak).expect("a word of the alphabet");
    refused(c, &honest, s, "the reachable sets of a word in the language");
    let accepting: Vec<usize> = a.accept().iter().collect();
    let mut last = honest.clone();
    let mut all = honest.clone();
    for &q in &accepting {
        last.sets[c.capacity()].remove(q);
        all.sets.iter_mut().for_each(|t| t.remove(q));
    }
    refused(c, &last, s, "the accepting state missing from the last set");
    refused(c, &all, s, "the accepting state missing from every set");
    let mut restart = honest.clone();
    let k = leak.len() - 1;
    restart.sets[k] = a.init().clone();
    restart.sets[k + 1..].fill(a.step_set(a.init(), leak[k]));
    refused(c, &restart, s, "the run restarted before the last letter");
    let mut unstarted = honest;
    unstarted.sets.fill(StateSet::empty(a.num_states()));
    refused(c, &unstarted, s, "no state at the start");
}

#[test]
fn kth20_proves_an_absent_word_and_refuses_forgeries() {
    let c = NfaAbsenceCircuit::kth20();
    assert_eq!(c.capacity(), 64);
    let mut rng = SplitMix64::new(5);
    let mut zk = XofRng::from_seed([7; 32]);
    let s = salt([11; 32]);

    let absent = word_kth(&mut rng, 50, 1);
    let (commit, proof) = c.prove(&c.trace(&absent).expect("absent"), &s, &mut zk).expect("a certificate");
    assert_eq!(commit, c.commit_word(&absent, &s));
    c.verify(&commit, &proof).expect("verifies");
    for bit in [0, 63, 64, 255] {
        let mut other = commit;
        other[bit / 64] ^= 1 << (bit % 64);
        assert!(c.verify(&other, &proof).is_err(), "commitment bit {bit} changed");
    }

    let present = word_kth(&mut rng, 50, 0);
    hiding_a_leak_is_refused(&c, &present, &s);
    // Another word's proof is not one for `present`'s commitment, nor is its witness.
    let present_commit = c.commit_word(&present, &s);
    let empty = c.trace(&[]).expect("the empty word is absent");
    let (_, empty_proof) = c.prove(&empty, &s, &mut zk).expect("a certificate");
    assert!(c.verify(&present_commit, &empty_proof).is_err());
    let (w, _) = c.witness(&empty, &s);
    assert!(c.circuit().check_witness(&present_commit, &w).is_err());
}

fn classes(doc: &[u8]) -> Vec<usize> {
    doc.iter().map(|&b| akia_class(b)).collect()
}

#[test]
fn akia_absence_is_bound_to_the_committed_bytes() {
    let c = NfaAbsenceCircuit::akia();
    assert_eq!(c.capacity(), 128);
    let mut zk = XofRng::from_seed([9; 32]);
    let (s1, s2) = (salt([21; 32]), salt([22; 32]));

    let w = classes(b"deploy: region=us-east-1 user=AKIB0000 note='AKIA' then space AKI AKIAX");
    let (commit, proof) = c.prove(&c.trace(&w).expect("clean"), &s1, &mut zk).expect("a certificate");
    assert_eq!(commit, c.commit_word(&w, &s1));
    c.verify(&commit, &proof).expect("verifies");

    let (hello1, proof1) = prove_akia_absent(b"hello world", &s1, &mut zk).expect("clean bytes");
    let (hello2, proof2) = prove_akia_absent(b"hello world", &s2, &mut zk).expect("clean bytes");
    assert_eq!(hello1, commit_akia_bytes(b"hello world", &s1));
    assert_ne!(hello1, hello2, "a fresh salt hides equal payloads");
    verify_akia_absent(&hello1, &proof1).expect("verifies");
    verify_akia_absent(&hello2, &proof2).expect("verifies");
    assert!(verify_akia_absent(&hello2, &proof1).is_err() && verify_akia_absent(&hello1, &proof2).is_err());
    let mut flipped = hello1;
    flipped[3] ^= 1;
    assert!(verify_akia_absent(&flipped, &proof1).is_err());

    let leaked = b"aws_access_key_id = AKIAIOSFODNN7EXAMPLE";
    assert!(prove_akia_absent(leaked, &s1, &mut zk).is_none());
    assert!(verify_akia_absent(&commit_akia_bytes(leaked, &s1), &proof1).is_err());
    hiding_a_leak_is_refused(&c, &classes(leaked), &s1);
    // Words of the capacity and past it.
    assert!(prove_akia_absent(&[b'.'; 128], &s1, &mut zk).is_some_and(|(k, p)| verify_akia_absent(&k, &p).is_ok()));
    assert!(prove_akia_absent(&[b'.'; 129], &s1, &mut zk).is_none());
}

/// Letter words that are no word's: a gap, two letters at one position, and a state set or a hash
/// block that is not what the rows define.
#[test]
fn letter_words_must_spell_one_word() {
    let c = NfaAbsenceCircuit::akia();
    let s = salt([31; 32]);
    // Skipping the `A` that completes `AKIA`, so that the run no longer sees the key.
    let w = classes(b"AKIA1234");
    assert!(c.nfa().accepts(&w));
    let mut gap = c.run(&w).unwrap();
    gap.sym[3] = c.nfa().alphabet();
    for i in 3..c.capacity() {
        let x = gap.sym[i];
        gap.sets[i + 1] = if x == c.nfa().alphabet() { gap.sets[i].clone() } else { c.nfa().step_set(&gap.sets[i], x) };
    }
    assert!(!gap.sets[c.capacity()].contains(8), "the certificate itself is one");
    refused(&c, &gap, &s, "a gap before a letter");

    let clean = c.trace(&classes(b"hello")).unwrap();
    let (good, commitment) = c.witness(&clean, &s);
    c.circuit().check_witness(&commitment, &good).expect("the honest words");
    // Position 0 holds letter 4; letter 0's first word is word 4 of the trace.
    let mut two = good.clone();
    two[4] |= 1;
    assert!(c.circuit().check_witness(&commitment, &two).is_err(), "two letters at one position");
    for at in [0, 3, 14, good.len() - 325, good.len() - 200, good.len() - 26] {
        let mut bad = good.clone();
        bad[at] ^= 1 << 5;
        assert!(c.circuit().check_witness(&commitment, &bad).is_err(), "word {at} changed");
    }
}

/// A circuit is loaded for its own automaton only.
#[test]
fn a_circuit_of_another_automaton_is_refused() {
    let akia = dsig_certs::pinned::NFA_ABSENCE_AKIA;
    let pin = *NfaAbsenceCircuit::akia().circuit().digest50();
    assert!(NfaAbsenceCircuit::from_user(akia, &pin, akia_nfa()).is_ok());
    assert!(matches!(NfaAbsenceCircuit::from_user(akia, &pin, kth_from_end_nfa(20)), Err(NfaCircuitError::Shape)));
    assert!(matches!(NfaAbsenceCircuit::from_user(akia, &[0; 50], akia_nfa()), Err(NfaCircuitError::Pin)));
}
