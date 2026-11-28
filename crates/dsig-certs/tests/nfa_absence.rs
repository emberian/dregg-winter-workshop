//! `nfa_absence`: the Lean checker mirror, its synthesizer, and the pinned descriptor's HVZK proof.

use dsig_certs::nfa_absence::*;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_piop::ZkVerifyError;

fn set(n: usize, qs: &[usize]) -> StateSet {
    let mut s = StateSet::empty(n);
    qs.iter().for_each(|&q| s.insert(q));
    s
}

#[test]
fn lean_guard_example_accepts() {
    // `#guard` in AdvancedZoo: identity NFA on 3 states, start {0}, row {0, 1}.
    let a = Nfa::new(3, 1, |q| q == 0, |q| q == 2, |q, _, r| q == r);
    assert!(check_nfa_upper_subset(&a, &[0], &set(3, &[0]), &[set(3, &[0, 1])]));
}

#[test]
fn tooth_nfa_underclosed_subset_forges_absence() {
    let a = Nfa::new(1, 1, |_| true, |_| true, |_, _, _| true);
    assert!(check_nfa_path(&a, &[0], &[0, 0]));
    assert!(a.accepts(&[0]));
    assert!(!check_nfa_upper_subset(&a, &[0], &set(1, &[0]), &[set(1, &[])]));
}

#[test]
fn tooth_missing_nfa_edge_rejected() {
    let a = Nfa::new(2, 1, |q| q == 0, |q| q == 1, |_, _, _| false);
    assert!(!check_nfa_path(&a, &[0], &[0, 1]));
}

fn random_nfa(rng: &mut SplitMix64) -> Nfa {
    let n = 1 + (rng.next_u64() % 6) as usize;
    let sigma = 1 + (rng.next_u64() % 3) as usize;
    let bits: Vec<bool> = (0..n * sigma * n + 2 * n).map(|_| rng.next_u64().is_multiple_of(4)).collect();
    Nfa::new(n, sigma, |q| bits[q], |q| bits[n + q], |q, x, r| bits[2 * n + (q * sigma + x) * n + r])
}

/// Brute force over all runs: is there an accepting path?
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
                // Enlarging the first row to all states keeps the certificate valid exactly when
                // the enlarged chain is still closed and still avoids acceptance.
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

#[test]
fn kth20_zk_proof_accepts_absent_word_and_rejects_forgeries() {
    let c = NfaAbsenceCircuit::kth20();
    assert_eq!(c.capacity(), 64);
    let mut rng = SplitMix64::new(5);
    let mut zk = XofRng::from_seed([7; 32]);

    let absent = word_kth(&mut rng, 50, 1);
    let tr = c.trace(&absent).expect("absent word has a certificate");
    c.verify(&c.prove(&tr, &mut zk)).expect("honest proof verifies");

    let present = word_kth(&mut rng, 50, 0);
    assert!(c.nfa().accepts(&present));
    assert!(c.trace(&present).is_none());

    // Forge: run the honest trace of `present` but erase the accepting state from the final set.
    let pad = c.nfa().alphabet();
    let mut forged = forged_trace(&c, &present, pad);
    forged.nxt[present.len() - 1].remove(21);
    for i in present.len()..c.capacity() {
        forged.cur[i].remove(21);
        forged.nxt[i].remove(21);
    }
    assert!(matches!(c.verify(&c.prove(&forged, &mut zk)), Err(ZkVerifyError::Zerocheck { .. })));

    // Forge the same final set without touching the closure rows: the chain no longer links.
    let mut unlinked = forged_trace(&c, &present, pad);
    for i in present.len()..c.capacity() {
        unlinked.cur[i].remove(21);
        unlinked.nxt[i].remove(21);
    }
    assert!(matches!(c.verify(&c.prove(&unlinked, &mut zk)), Err(ZkVerifyError::ChannelBalance)));
}

/// The honest reachable sets of any word, padded, without the absence check.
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
fn tooth_akia_secret_scanner_proves_clean_document_and_rejects_leak() {
    let c = NfaAbsenceCircuit::akia();
    let mut zk = XofRng::from_seed([9; 32]);
    let clean = b"deploy: region=us-east-1 user=AKIB0000 note='AKIA' then space AKI AKIAX";
    let w = classes(clean);
    assert!(!c.nfa().accepts(&w));
    c.verify(&c.prove(&c.trace(&w).expect("clean"), &mut zk)).expect("clean document verifies");

    let leaked = b"aws_access_key_id = AKIAIOSFODNN7EXAMPLE";
    let wl = classes(leaked);
    assert!(c.nfa().accepts(&wl));
    assert!(c.trace(&wl).is_none());

    // Forge 1: drop the sticky accept state everywhere it appears (under-closed rows).
    let mut f = forged_trace(&c, &wl, c.nfa().alphabet());
    for i in 0..c.capacity() {
        f.cur[i].remove(8);
        f.nxt[i].remove(8);
    }
    assert!(matches!(c.verify(&c.prove(&f, &mut zk)), Err(ZkVerifyError::Zerocheck { .. })));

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
    assert!(matches!(c.verify(&c.prove(&g, &mut zk)), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn tooth_letterless_row_rejected() {
    // A row with every selector zero would let the prover skip the 'A' that completes "AKIA".
    let c = NfaAbsenceCircuit::akia();
    let mut zk = XofRng::from_seed([3; 32]);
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
    assert!(matches!(c.verify(&c.prove(&f, &mut zk)), Err(ZkVerifyError::Zerocheck { .. })));
}
