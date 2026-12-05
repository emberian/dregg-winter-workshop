//! `regex`: agreement with Python `re.search`, and the user-NFA pipeline
//! regex -> spec -> `dsig-emit nfa` -> pinned descriptor -> bound HVZK absence proof.

use dsig_certs::nfa_absence::{NfaAbsenceCircuit, WordSalt};
use dsig_certs::regex::compile_search;
use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

fn salt(seed: [u8; 32]) -> WordSalt {
    let mut rng = XofRng::from_seed(seed);
    core::array::from_fn(|_| rng.fp())
}

#[test]
fn search_semantics_match_python_re() {
    let mut checked = 0;
    for line in include_str!("kat/regex_search.kat.txt").lines().filter(|l| !l.starts_with('#')) {
        let f: Vec<&str> = line.split('\t').collect();
        let (nfa, classes) = compile_search(f[0]).expect("pattern compiles");
        let doc = unhex(f[1]);
        assert_eq!(nfa.accepts(&classes.classify(&doc)), f[2] == "1", "{} on {:?}", f[0], String::from_utf8_lossy(&doc));
        checked += 1;
    }
    assert_eq!(checked, 792);
}

#[test]
fn position_automaton_stays_linear_where_the_dfa_explodes() {
    let (nfa, classes) = compile_search("(a|b)*a(a|b){20}").expect("regex");
    assert_eq!(nfa.num_states(), 1 + 2 + 1 + 40);
    assert_eq!(classes.count(), 3);
    assert_eq!(nfa.determinized_size(1 << 16), None);
}

#[test]
fn malformed_patterns_rejected() {
    for p in ["(", "a)", "[a-", "a{3,1}", "*a", "\\q", "a{", "[z-a]"] {
        assert!(compile_search(p).is_err(), "{p}");
    }
}

const AWS_SPEC: &str = include_str!("kat/aws_access_key.nfa");
const AWS_CBOR: &[u8] = include_bytes!("kat/aws_access_key.dsig.cbor");
const AWS_PIN: &str = "f5f65a28762bc0af408801eed41d9d23c5810dae5e625698be9e1d13f678585c";

fn aws() -> (NfaAbsenceCircuit, dsig_certs::regex::ByteClasses) {
    let (nfa, classes) = compile_search("AKIA[A-Z0-9]{16}").expect("regex");
    assert_eq!(nfa.to_spec(7), AWS_SPEC, "checked-in spec is this regex's spec");
    let pin: [u8; 32] = unhex(AWS_PIN).try_into().expect("32 bytes");
    (NfaAbsenceCircuit::from_user(AWS_CBOR, &pin, nfa).expect("pinned"), classes)
}

#[test]
fn user_regex_descriptor_proves_clean_config() {
    let (c, classes) = aws();
    let doc = b"[default]\nregion = eu-west-2\nrole = AKIA-not-a-key AKIAEXAMPLE0123456 is 15 chars\n";
    assert!(doc.len() <= c.capacity());
    let w = classes.classify(doc);
    let tr = c.trace(&w).expect("no access key in this document");
    let s = salt([42; 32]);
    let (commit, proof) = c.prove(&tr, &s, &mut XofRng::from_seed([1; 32]));
    assert_eq!(commit, c.commit_word(&w, &s));
    c.verify(&commit, &proof).expect("verifies");

    let mut bad = commit;
    bad[3] += Fp::ONE;
    assert!(c.verify(&bad, &proof).is_err(), "wrong commitment must fail");
}

#[test]
fn regression_user_regex_leak_cannot_be_hidden() {
    let (c, classes) = aws();
    let doc = b"aws_access_key_id = AKIAIOSFODNN7EXAMPLE\n";
    let w = classes.classify(doc);
    assert!(c.nfa().accepts(&w));
    assert!(c.trace(&w).is_none());
    let s = salt([43; 32]);
    let leak_commit = c.commit_word(&w, &s);

    // Forgery A: empty word against leak commitment must fail.
    let empty_tr = c.trace(&[]).expect("empty absent");
    let (_, empty_proof) = c.prove(&empty_tr, &s, &mut XofRng::from_seed([2; 32]));
    assert!(c.verify(&leak_commit, &empty_proof).is_err());

    // Forgery B: drop the accepting state from every honest reachable set.
    let a = c.nfa();
    let pad = a.alphabet();
    let acc = a.accept().iter().next().expect("one accepting state");
    let mut tr = dsig_certs::nfa_absence::Trace { sym: vec![], cur: vec![], nxt: vec![] };
    let mut st = a.init().clone();
    for i in 0..c.capacity() {
        let x = w.get(i).copied().unwrap_or(pad);
        let mut t = if x == pad { st.clone() } else { a.step_set(&st, x) };
        t.remove(acc);
        tr.sym.push(x);
        tr.cur.push(st);
        tr.nxt.push(t.clone());
        st = t;
    }
    let (fc, fp) = c.prove(&tr, &s, &mut XofRng::from_seed([2; 32]));
    assert_eq!(fc, leak_commit);
    assert!(matches!(c.verify(&fc, &fp), Err(ZkVerifyError::Zerocheck { .. })));
}

#[test]
fn regression_wrong_pin_or_bytes_rejected() {
    let (nfa, _) = compile_search("AKIA[A-Z0-9]{16}").expect("regex");
    let mut pin: [u8; 32] = unhex(AWS_PIN).try_into().expect("32 bytes");
    pin[0] ^= 1;
    assert!(NfaAbsenceCircuit::from_user(AWS_CBOR, &pin, nfa.clone()).is_err());
    let mut bytes = AWS_CBOR.to_vec();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    pin[0] ^= 1;
    assert!(NfaAbsenceCircuit::from_user(&bytes, &pin, nfa).is_err());
}
