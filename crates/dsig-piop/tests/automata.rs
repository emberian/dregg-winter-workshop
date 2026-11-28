//! Automata fixtures: a DetVpa over a JSON token stream with redaction confinement, and a
//! bottom-up hedge tree automaton evaluating Boolean trees. The transition tables come from the
//! descriptors' preprocessed columns; the builders here only compute runs.

mod common;

use common::*;
use dsig_piop::{PiopDescriptor, VerifyError, Witness};

const ROWS: usize = 32;

fn char_code(c: char) -> u64 {
    match c {
        '{' => 1,
        '}' => 2,
        '[' => 3,
        ']' => 4,
        '"' => 5,
        '\\' => 6,
        ',' => 8,
        ':' => 9,
        c if c.is_ascii_digit() => 10,
        c if c.is_ascii_alphabetic() => 7,
        c => panic!("no code for {c:?}"),
    }
}

/// Build the run of the DetVpa on `text` with the characters at `redacted` marked redacted.
/// With `relaxed`, a redacted character the confinement automaton has no transition for is
/// stepped as if unredacted (the breakout attacker's best run); its tuple stays unmatched.
fn vpa_witness<'d>(desc: &'d PiopDescriptor, text: &str, redacted: core::ops::Range<usize>, relaxed: bool) -> Witness<'d> {
    let delta: Vec<Vec<u64>> =
        ["st", "ch", "red", "nxt", "call", "ret", "ssym"].iter().map(|c| fixed(desc, "delta", c)).collect();
    let find = |st: u64, ch: u64, red: u64| (0..64).find(|&k| delta[0][k] == st && delta[1][k] == ch && delta[2][k] == red);
    let mut ch: Vec<u64> = text.chars().map(char_code).collect();
    assert!(ch.len() <= ROWS);
    ch.resize(ROWS, 0);
    let red: Vec<u64> = (0..ROWS).map(|i| redacted.contains(&i) as u64).collect();
    // st, depth, nxt, call, ret, ssym per row
    let mut cols = vec![vec![0u64; ROWS]; 6];
    let (mut mate, mut m_delta, mut m_range) = (vec![0u64; ROWS], vec![0u64; 64], vec![0u64; ROWS]);
    let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
    for i in 0..ROWS {
        let k = match find(st, ch[i], red[i]) {
            Some(k) => {
                m_delta[k] += 1;
                k
            }
            None if relaxed => find(st, ch[i], 0).expect("unredacted transition"),
            None => panic!("no transition at {i}"),
        };
        let (nxt, call, ret, ssym) = (delta[3][k], delta[4][k], delta[5][k], delta[6][k]);
        for (c, v) in [st, depth, nxt, call, ret, ssym].into_iter().enumerate() {
            cols[c][i] = v;
        }
        if call == 1 {
            stack.push(i as u64);
        }
        if ret == 1 {
            mate[i] = stack.pop().expect("return on an empty stack");
            m_range[i - mate[i] as usize - 1] += 1;
        }
        depth = depth + call - ret;
        st = nxt;
    }
    assert_eq!((st, depth), (0, 0), "run must end outside strings with an empty stack");
    let mut w = Witness::new(desc);
    set(&mut w, "tok", "ch", &ch);
    set(&mut w, "tok", "red", &red);
    set(&mut w, "tok", "pub_ch", &(0..ROWS).map(|i| if red[i] == 1 { 0 } else { ch[i] }).collect::<Vec<_>>());
    for (name, col) in ["st", "depth", "nxt", "call", "ret", "ssym"].iter().zip(&cols) {
        set(&mut w, "tok", name, col);
    }
    set(&mut w, "tok", "mate", &mate);
    set(&mut w, "delta", "m", &m_delta);
    set(&mut w, "range", "m", &m_range);
    w
}

const DOC: &str = r#"{"a":["x",{"b":"y\"z"}],"c":1}"#;

fn span(needle: &str) -> core::ops::Range<usize> {
    let at = DOC.find(needle).unwrap();
    at..at + needle.len()
}

#[test]
fn detvpa_honest_document_with_confined_redaction_accepted() {
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let _ = run(&vpa_witness(&desc, DOC, span(r#"y\"z"#), false)).unwrap();
    let _ = run(&vpa_witness(&desc, DOC, 0..0, false)).unwrap();
}

#[test]
fn detvpa_mismatched_sort_rejected_by_stack_bus() {
    // `[` closed by `}`: every transition exists and the depths match; only the stack sorts differ.
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let bad = DOC.replacen("}]", "}}", 1);
    assert_rejected_by(run(&vpa_witness(&desc, &bad, 0..0, false)), &["stack"]);
}

#[test]
fn detvpa_redaction_breakout_rejected_by_transition_pull() {
    // The span `z"` reaches past the string's closing quote: a redacted quote that closes a
    // string has no confinement transition, so the attacker's run leaves one tuple unmatched.
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let at = DOC.find(r#"z"}"#).unwrap();
    assert_rejected_by(run(&vpa_witness(&desc, DOC, at..at + 2, true)), &["delta"]);
}

#[test]
fn detvpa_redacted_text_is_bound_outside_the_span() {
    // Changing an unredacted character in the committed stream breaks the public-text gate.
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let mut w = vpa_witness(&desc, DOC, 0..0, false);
    let mut pub_ch: Vec<u64> = w.get("tok", "pub_ch").unwrap().iter().map(|v| v.value()).collect();
    pub_ch[2] = 10;
    set(&mut w, "tok", "pub_ch", &pub_ch);
    assert_eq!(run(&w).unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "tok".into() }));
}

#[test]
fn detvpa_crossed_mates_rejected_by_before_bound() {
    // `[}{]`: pairing `}` with the later `{` and `]` with the earlier `[` balances the stack
    // multiset exactly; only the requirement that a return's mate precedes it breaks.
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let mut w = vpa_witness(&desc, "[}{]", 0..0, false);
    let mut mate = vec![0u64; ROWS];
    mate[1] = 2;
    mate[3] = 0;
    let mut m_range = vec![0u64; ROWS];
    m_range[2] = 1; // row 3 minus mate 0 minus 1
    set(&mut w, "tok", "mate", &mate);
    set(&mut w, "range", "m", &m_range);
    assert_rejected_by(run(&w), &["mate_order"]);
}

/// Boolean trees: labels 1 AND, 2 OR, 3 TRUE, 4 FALSE; `(label, parent)`, parents first.
const TRUE_TREE: [(u64, Option<usize>); 10] =
    [(2, None), (1, Some(0)), (4, Some(0)), (1, Some(0)), (3, Some(1)), (3, Some(1)), (3, Some(3)), (4, Some(3)), (2, Some(3)), (3, Some(8))];
const FALSE_TREE: [(u64, Option<usize>); 6] = [(1, None), (3, Some(0)), (4, Some(0)), (2, Some(0)), (4, Some(3)), (3, Some(3))];

/// The automaton run on `tree`; with `tamper = Some(c)` the parent's horizontal transition
/// consumes label 1 for child `c` whatever `c` produced.
fn tree_witness<'d>(desc: &'d PiopDescriptor, tree: &[(u64, Option<usize>)], tamper: Option<usize>) -> Witness<'d> {
    let htab: Vec<Vec<u64>> = ["hb", "lab", "ha"].iter().map(|c| fixed(desc, "htab", c)).collect();
    let vtab: Vec<Vec<u64>> = ["sym", "hfin", "q"].iter().map(|c| fixed(desc, "vtab", c)).collect();
    let n = tree.len();
    let children = |p: usize| (0..n).filter(move |&c| tree[c].1 == Some(p));
    let (mut q, mut hfin, mut m_h, mut m_v) = (vec![0u64; 16], vec![0u64; 16], vec![0u64; 8], vec![0u64; 16]);
    let mut steps = Vec::new();
    for v in (0..n).rev() {
        let mut h = 0u64;
        for (pos, c) in children(v).enumerate() {
            let lab = if tamper == Some(c) { 1 } else { q[c] };
            let k = (0..8).find(|&k| htab[0][k] == h && htab[1][k] == lab).unwrap();
            m_h[k] += 1;
            steps.push((v as u64, pos as u64, c as u64, h, lab, htab[2][k]));
            h = htab[2][k];
        }
        hfin[v] = h;
        let k = (0..16).find(|&k| vtab[0][k] == tree[v].0 && vtab[1][k] == h).unwrap();
        m_v[k] += 1;
        q[v] = vtab[2][k];
    }
    let mut w = Witness::new(desc);
    let pad = |f: &dyn Fn(usize) -> u64, len: usize| (0..16).map(|i| if i < len { f(i) } else { 0 }).collect::<Vec<u64>>();
    set(&mut w, "node", "label", &pad(&|i| tree[i].0, n));
    set(&mut w, "node", "nch", &pad(&|i| children(i).count() as u64, n));
    set(&mut w, "node", "is_child", &pad(&|i| tree[i].1.is_some() as u64, n));
    set(&mut w, "node", "live", &pad(&|_| 1, n));
    set(&mut w, "node", "is_root", &pad(&|i| (i == 0) as u64, n));
    set(&mut w, "node", "q", &q);
    set(&mut w, "node", "hfin", &hfin);
    let s = steps.len();
    set(&mut w, "hstep", "live", &pad(&|_| 1, s));
    for (k, name) in ["parent", "pos", "child", "hb", "lab", "ha"].iter().enumerate() {
        let col = pad(&|i| [steps[i].0, steps[i].1, steps[i].2, steps[i].3, steps[i].4, steps[i].5][k], s);
        set(&mut w, "hstep", name, &col);
    }
    set(&mut w, "htab", "m", &m_h);
    set(&mut w, "vtab", "m", &m_v);
    w
}

#[test]
fn treeaut_honest_run_accepted() {
    let desc = load(TREEAUT_CBOR, TREEAUT_PIN);
    let _ = run(&tree_witness(&desc, &TRUE_TREE, None)).unwrap();
}

#[test]
fn treeaut_false_tree_rejected_by_root_gate() {
    let desc = load(TREEAUT_CBOR, TREEAUT_PIN);
    let r = run(&tree_witness(&desc, &FALSE_TREE, None));
    assert_eq!(r.unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "node".into() }));
}

#[test]
fn treeaut_tampered_child_label_rejected_by_label_bus() {
    // The root AND consumes "true" for its FALSE child: the root now accepts, every transition
    // is in its table and the horizontal run is consistent; the child never produced that label.
    let desc = load(TREEAUT_CBOR, TREEAUT_PIN);
    assert_rejected_by(run(&tree_witness(&desc, &FALSE_TREE, Some(2))), &["child_label"]);
}
