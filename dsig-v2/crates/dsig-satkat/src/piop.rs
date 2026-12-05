//! The `dsig-piop` fixture descriptors. The fills are `dsig-piop`'s own test fixtures: the
//! shared ones are compiled in from `dsig-piop/tests/common`, and the per-file ones
//! (`dfa_witness`, the `umem_rw` program, `mu_witness`, `tree_witness`, `keccak_witness`) are the
//! builders of `tests/dfa_and_umem.rs`, `tests/kripke.rs`, `tests/automata.rs` and
//! `tests/protocol.rs`.

use std::sync::OnceLock;

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, Witness};

use crate::{Breaks, Case, Cols, Entry, mutate};

#[allow(dead_code, unused_imports)]
#[path = "../../dsig-piop/tests/common/mod.rs"]
mod common;

use common::*;

macro_rules! fixture {
    ($f:ident, $cbor:expr, $pin:expr) => {
        fn $f() -> &'static PiopDescriptor {
            static D: OnceLock<PiopDescriptor> = OnceLock::new();
            D.get_or_init(|| load($cbor, $pin))
        }
    };
}

const SHARED_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/shared_pull_range.dsig.cbor");
fixture!(shared, SHARED_CBOR, "f4376c5177975ea0c37472bb85728fd03cd6a63fb425903dbe88bc226302308b");
fixture!(dfa, DFA_CBOR, DFA_PIN);
fixture!(umem, UMEM_CBOR, UMEM_PIN);
fixture!(kbox, KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
fixture!(kmu, KRIPKE_MU_CBOR, KRIPKE_MU_PIN);
fixture!(detvpa, DETVPA_CBOR, DETVPA_PIN);
fixture!(treeaut, TREEAUT_CBOR, TREEAUT_PIN);
fixture!(keccak, KECCAK_CBOR, KECCAK_PIN);

pub fn entries() -> Vec<Entry> {
    let e = |name, cbor, descriptor, cases| Entry {
        name,
        path: match name {
            "dfa_routing" => "crates/dsig-piop/descriptors/dfa_routing.dsig.cbor",
            "shared_pull_range" => "crates/dsig-piop/descriptors/shared_pull_range.dsig.cbor",
            "umem_rw" => "crates/dsig-piop/descriptors/umem_rw.dsig.cbor",
            "kripke_box" => "crates/dsig-piop/descriptors/kripke_box.dsig.cbor",
            "kripke_mu" => "crates/dsig-piop/descriptors/kripke_mu.dsig.cbor",
            "detvpa_json" => "crates/dsig-piop/descriptors/detvpa_json.dsig.cbor",
            "treeaut_bool" => "crates/dsig-piop/descriptors/treeaut_bool.dsig.cbor",
            "keccak_calls" => "crates/dsig-piop/descriptors/keccak_calls.dsig.cbor",
            _ => unreachable!(),
        },
        cbor,
        heavy: false,
        descriptor,
        cases,
    };
    vec![
        e("dfa_routing", DFA_CBOR, dfa as fn() -> _, dfa_cases as fn() -> _),
        e("shared_pull_range", SHARED_CBOR, shared, shared_cases),
        e("umem_rw", UMEM_CBOR, umem, umem_cases),
        e("kripke_box", KRIPKE_BOX_CBOR, kbox, kbox_cases),
        e("kripke_mu", KRIPKE_MU_CBOR, kmu, kmu_cases),
        e("detvpa_json", DETVPA_CBOR, detvpa, detvpa_cases),
        e("treeaut_bool", TREEAUT_CBOR, treeaut, treeaut_cases),
        e("keccak_calls", KECCAK_CBOR, keccak, keccak_cases),
    ]
}

fn case(name: &'static str, breaks: Breaks, w: Witness<'static>) -> Case {
    Case { name, breaks, cols: Cols::from_witness(&w) }
}

// ---- dfa_routing (`tests/dfa_and_umem.rs`) ----

fn dfa_step(q: u64, a: u64) -> u64 {
    if a == 3 {
        0
    } else if q == 0 {
        u64::from(a == 1)
    } else {
        1
    }
}

fn dfa_witness(desc: &'static PiopDescriptor, syms: &[u64; 16]) -> Witness<'static> {
    let mut w = Witness::new(desc);
    let mut st = [0u64; 16];
    let mut nxt = [0u64; 16];
    let mut nxt_acc = [0u64; 16];
    let mut mult = [0u64; 8];
    let mut q = 0u64;
    for i in 0..16 {
        st[i] = q;
        let qn = dfa_step(q, syms[i]);
        nxt[i] = qn;
        nxt_acc[i] = u64::from(qn == 1);
        mult[(q * 4 + syms[i]) as usize] += 1;
        q = qn;
    }
    set(&mut w, "step", "sym", syms);
    set(&mut w, "step", "st", &st);
    set(&mut w, "step", "nxt", &nxt);
    set(&mut w, "step", "nxt_acc", &nxt_acc);
    set(&mut w, "delta", "m", &mult);
    set(&mut w, "bnd", "end_st", &[0, q]);
    w
}

const DFA_GOOD: [u64; 16] = [1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 2];
const DFA_BAD: [u64; 16] = [1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 3];

fn dfa_cases() -> Vec<Case> {
    let honest = Cols::from_witness(&dfa_witness(dfa(), &DFA_GOOD));
    vec![
        // The run on a word ending in the delimiter is honest; only the final state fails.
        case("rejected_word", Breaks::Constraint("gate:final_accepts"), dfa_witness(dfa(), &DFA_BAD)),
        // A state the transition table never reaches at row 5.
        mutate(&honest, "forged_state", Breaks::Constraint("logup:dfa_delta"), |c| c.set("step", "st", 5, Fp::new(0))),
        // The multiplicity of transition (0, 0) claims three uses.
        mutate(&honest, "forged_multiplicity", Breaks::Constraint("logup:dfa_delta"), |c| c.set("delta", "m", 0, Fp::new(3))),
        // The last step lands in an end state the boundary does not pop.
        mutate(&honest, "forged_end_state", Breaks::Constraint("linmem:dfa_run"), |c| c.set("bnd", "end_st", 1, Fp::new(0))),
        Case::honest(honest),
    ]
}

// ---- umem_rw (`tests/dfa_and_umem.rs`) ----

#[allow(clippy::too_many_arguments)]
fn umem_witness(clk0: u64, prev0: u64, read0: u64, clk1: u64, prev1: u64, read1: u64, final_clk0: u64, final_val0: u64) -> Witness<'static> {
    let mut w = Witness::new(umem());
    let mut dom = [0u64; 32];
    let addr = [0u64; 32];
    let mut is_write = [0u64; 32];
    let mut write_val = [0u64; 32];
    let mut live = [0u64; 32];
    let mut prev_clk = [0u64; 32];
    let mut clk = [0u64; 32];
    let mut read_val = [0u64; 32];
    let mut new_val = [0u64; 32];
    // step 0: READ (dom 7, addr 0); step 1: WRITE 5 to it.
    dom[0] = 7;
    live[0] = 1;
    prev_clk[0] = prev0;
    clk[0] = clk0;
    read_val[0] = read0;
    new_val[0] = read0;
    dom[1] = 7;
    is_write[1] = 1;
    write_val[1] = 5;
    live[1] = 1;
    prev_clk[1] = prev1;
    clk[1] = clk1;
    read_val[1] = read1;
    new_val[1] = 5;
    let mut range_m = [0u64; 32];
    for s in 0..2 {
        let gap = clk[s].wrapping_sub(prev_clk[s]).wrapping_sub(1);
        if gap < 32 {
            range_m[gap as usize] += 1;
        }
    }
    set(&mut w, "mem_op", "dom", &dom);
    set(&mut w, "mem_op", "addr", &addr);
    set(&mut w, "mem_op", "is_write", &is_write);
    set(&mut w, "mem_op", "write_val", &write_val);
    set(&mut w, "mem_op", "live", &live);
    set(&mut w, "mem_op", "prev_clk", &prev_clk);
    set(&mut w, "mem_op", "clk", &clk);
    set(&mut w, "mem_op", "read_val", &read_val);
    set(&mut w, "mem_op", "new_val", &new_val);
    let mut if_fclk = [0u64; 16];
    let mut if_fval = [0u64; 16];
    if_fclk[0] = final_clk0;
    if_fval[0] = final_val0;
    set(&mut w, "init_final", "dom", &[7u64; 16]);
    set(&mut w, "init_final", "init_val", &[0u64; 16]);
    set(&mut w, "init_final", "final_clk", &if_fclk);
    set(&mut w, "init_final", "final_val", &if_fval);
    set(&mut w, "range", "m", &range_m);
    w
}

fn umem_cases() -> Vec<Case> {
    let honest = Cols::from_witness(&umem_witness(1, 0, 0, 2, 1, 0, 2, 5));
    vec![
        // Clocks swapped so that the read at step 0 sees the write of step 1.
        case("time_travel", Breaks::Constraint("gate:clk_step_bind"), umem_witness(2, 1, 5, 1, 0, 0, 2, 5)),
        // The read returns 3 where memory holds 0.
        mutate(&honest, "wrong_read", Breaks::Constraint("linmem:umem_bus"), |c| {
            c.set("mem_op", "read_val", 0, Fp::new(3));
            c.set("mem_op", "new_val", 0, Fp::new(3));
        }),
        // The range table counts a gap no access has.
        mutate(&honest, "forged_range_count", Breaks::Constraint("before:clk_monotone"), |c| c.set("range", "m", 7, Fp::new(1))),
        Case::honest(honest),
    ]
}

// ---- kripke_box (`tests/common`, `tests/kripke.rs`) ----

fn kbox_cases() -> Vec<Case> {
    let dia = honest_dia();
    let honest = box_dia_witness(kbox(), &BOX_EDGES, &[0, 4, 9], &dia, &[1, 7, 12]);
    let omitted: Vec<(u64, u64)> = BOX_EDGES.iter().copied().filter(|e| *e != (3, 5)).collect();
    let substituted: Vec<(u64, u64)> = BOX_EDGES.iter().map(|e| if *e == (3, 5) { (3, 6) } else { *e }).collect();
    let mut non_edge = honest_dia();
    non_edge.wit[0] = Some(4);
    vec![
        Case::honest(Cols::from_witness(&honest)),
        case("false_box_claim", Breaks::Constraint("gate:claim_box_holds"), box_witness(kbox(), &BOX_EDGES, &[3])),
        case("omitted_successor", Breaks::Constraint("logup:box_degree"), box_witness(kbox(), &omitted, &[3])),
        case("substituted_edge", Breaks::Constraint("logup:edge_in_rel"), box_witness(kbox(), &substituted, &[3])),
        case("dia_witness_non_edge", Breaks::Constraint("logup:dia_witness_edge"), box_dia_witness(kbox(), &BOX_EDGES, &[], &non_edge, &[0])),
    ]
}

// ---- kripke_mu (`tests/kripke.rs`) ----

const MU_P: [usize; 2] = [3, 10];
const MU_EDGES: [(usize, usize); 10] = [(0, 1), (1, 2), (2, 3), (4, 0), (5, 6), (6, 5), (7, 10), (11, 12), (12, 13), (8, 8)];

#[derive(Clone)]
struct MuRun {
    x: [u64; 16],
    sup: [Option<usize>; 16],
    tau: [u64; 16],
}

fn honest_mu() -> MuRun {
    let mut run = MuRun { x: [0; 16], sup: [None; 16], tau: [0; 16] };
    for w in MU_P {
        run.x[w] = 1;
    }
    loop {
        let mut grew = false;
        for &(s, d) in &MU_EDGES {
            if run.x[s] == 0 && run.x[d] == 1 {
                run.x[s] = 1;
                run.sup[s] = Some(d);
                run.tau[s] = run.tau[d] + 1;
                grew = true;
            }
        }
        if !grew {
            return run;
        }
    }
}

fn mu_witness(run: &MuRun, claim: &[usize]) -> Witness<'static> {
    let mut w = Witness::new(kmu());
    let mut p = [0u64; 16];
    MU_P.iter().for_each(|&i| p[i] = 1);
    let mut claim_col = [0u64; 16];
    claim.iter().for_each(|&i| claim_col[i] = 1);
    let isup: Vec<u64> = run.sup.iter().map(|s| s.is_some() as u64).collect();
    let sup: Vec<u64> = run.sup.iter().map(|s| s.unwrap_or(0) as u64).collect();
    let sup_tau: Vec<u64> = run.sup.iter().map(|s| s.map_or(0, |u| run.tau[u])).collect();
    let mut m_w = [0u64; 16];
    let mut m_rel = [0u64; 16];
    let mut m_range = [0u64; 16];
    for (wi, s) in run.sup.iter().enumerate() {
        if let Some(u) = *s {
            m_w[u] += 1;
            if let Some(k) = MU_EDGES.iter().position(|e| *e == (wi, u)) {
                m_rel[k] += 1;
            }
            let gap = run.tau[wi] as i64 - run.tau[u] as i64 - 1;
            if (0..16).contains(&gap) {
                m_range[gap as usize] += 1;
            }
        }
    }
    let pad = |v: Vec<u64>| [v, vec![0; 16]].concat()[..16].to_vec();
    set(&mut w, "world", "p", &p);
    set(&mut w, "world", "claim", &claim_col);
    set(&mut w, "world", "x", &run.x);
    set(&mut w, "world", "isup", &isup);
    set(&mut w, "world", "sup", &sup);
    set(&mut w, "world", "sup_tau", &sup_tau);
    set(&mut w, "world", "tau", &run.tau);
    set(&mut w, "world", "m_w", &m_w);
    set(&mut w, "rel", "src", &pad(MU_EDGES.iter().map(|e| e.0 as u64).collect()));
    set(&mut w, "rel", "dst", &pad(MU_EDGES.iter().map(|e| e.1 as u64).collect()));
    set(&mut w, "rel", "live", &pad(vec![1; MU_EDGES.len()]));
    set(&mut w, "rel", "m", &m_rel);
    set(&mut w, "range", "m", &m_range);
    w
}

fn kmu_cases() -> Vec<Case> {
    let mut unfounded = honest_mu();
    unfounded.x[5] = 1;
    let mut cycle = honest_mu();
    cycle.x[5] = 1;
    cycle.x[6] = 1;
    cycle.sup[5] = Some(6);
    cycle.sup[6] = Some(5);
    cycle.tau[5] = 1;
    cycle.tau[6] = 0;
    let mut non_edge = honest_mu();
    non_edge.x[9] = 1;
    non_edge.sup[9] = Some(10);
    non_edge.tau[9] = 1;
    vec![
        Case::honest(Cols::from_witness(&mu_witness(&honest_mu(), &[0, 4, 7]))),
        case("unsupported_member", Breaks::Constraint("gate:needs_support"), mu_witness(&unfounded, &[5])),
        case("unfounded_cycle", Breaks::Constraint("before:descent"), mu_witness(&cycle, &[5])),
        case("support_non_edge", Breaks::Constraint("logup:support_edge"), mu_witness(&non_edge, &[9])),
    ]
}

// ---- detvpa_json (`tests/common`, `tests/automata.rs`) ----

const DOC: &str = r#"{"a":["x",{"b":"y\"z"}],"c":1}"#;

fn detvpa_cases() -> Vec<Case> {
    let at = DOC.find(r#"y\"z"#).unwrap();
    let honest = Cols::from_witness(&detvpa_witness(detvpa(), DOC, at..at + 4));
    let crossed = {
        let mut c = Cols::from_witness(&detvpa_witness(detvpa(), "[}{]", 0..0));
        // `[}{]` with `}` mated to the later `{` and `]` to the earlier `[`: the stack multiset
        // balances, the mate of row 1 does not precede it.
        let mate = c.column_mut("tok", "mate");
        mate.iter_mut().for_each(|v| *v = Fp::new(0));
        mate[1] = Fp::new(2);
        let m = c.column_mut("range", "m");
        m.iter_mut().for_each(|v| *v = Fp::new(0));
        m[2] = Fp::new(1);
        Case { name: "crossed_mates", breaks: Breaks::Constraint("before:mate_order"), cols: c }
    };
    vec![
        // `[` closed by `}`: transitions and depths agree, the stack sorts do not.
        case("mismatched_sort", Breaks::Constraint("linmem:stack"), detvpa_witness(detvpa(), &DOC.replacen("}]", "}}", 1), 0..0)),
        crossed,
        // An unredacted character of the public text differs from the committed stream.
        mutate(&honest, "public_text_changed", Breaks::Constraint("gate:public_text"), |c| c.set("tok", "pub_ch", 2, Fp::new(10))),
        Case::honest(honest),
    ]
}

// ---- treeaut_bool (`tests/automata.rs`) ----

const TRUE_TREE: [(u64, Option<usize>); 10] =
    [(2, None), (1, Some(0)), (4, Some(0)), (1, Some(0)), (3, Some(1)), (3, Some(1)), (3, Some(3)), (4, Some(3)), (2, Some(3)), (3, Some(8))];
const FALSE_TREE: [(u64, Option<usize>); 6] = [(1, None), (3, Some(0)), (4, Some(0)), (2, Some(0)), (4, Some(3)), (3, Some(3))];

fn tree_witness(tree: &[(u64, Option<usize>)], tamper: Option<usize>) -> Witness<'static> {
    let desc = treeaut();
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

fn treeaut_cases() -> Vec<Case> {
    let honest = Cols::from_witness(&tree_witness(&TRUE_TREE, None));
    vec![
        case("false_tree", Breaks::Constraint("gate:root_accepts"), tree_witness(&FALSE_TREE, None)),
        // The root AND consumes "true" for its FALSE child.
        case("tampered_child_label", Breaks::Constraint("linmem:child_label"), tree_witness(&FALSE_TREE, Some(2))),
        // A vertical transition used twice by the multiplicity, once by the run.
        mutate(&honest, "forged_vertical_count", Breaks::Constraint("logup:vertical"), |c| {
            let m = c.get("vtab", "m", 0);
            c.set("vtab", "m", 0, m + Fp::new(1));
        }),
        Case::honest(honest),
    ]
}

// ---- keccak_calls (`tests/protocol.rs`) ----

fn state_bits(s: &dsig_field::keccak::State) -> Vec<u64> {
    (0..2048).map(|j| if j < 1600 { s[j / 64] >> (j % 64) & 1 } else { 0 }).collect()
}

fn keccak_witness() -> Witness<'static> {
    use dsig_field::keccak::{RC, keccak_p, round};
    let mut rng = dsig_field::rng::SplitMix64::new(3);
    let mut w = Witness::new(keccak());
    let a: [u64; 25] = core::array::from_fn(|_| rng.next_u64());
    let mut mid = a;
    RC[..12].iter().for_each(|rc| round(&mut mid, *rc));
    let mut out = mid;
    RC[12..].iter().for_each(|rc| round(&mut out, *rc));
    let b: [u64; 25] = core::array::from_fn(|_| rng.next_u64());
    let mut b12 = b;
    keccak_p(&mut b12, 12);
    for (t, s) in [("kin", a), ("kmid", mid), ("kout", out), ("tin", b), ("tout", b12)] {
        set(&mut w, t, "bit", &state_bits(&s));
    }
    w
}

fn keccak_cases() -> Vec<Case> {
    let honest = Cols::from_witness(&keccak_witness());
    vec![
        mutate(&honest, "non_bit_input", Breaks::Constraint("gate:kin_bool"), |c| c.set("kin", "bit", 5, Fp::new(2))),
        mutate(&honest, "non_bit_padding", Breaks::Constraint("gate:tout_bool"), |c| c.set("tout", "bit", 1700, Fp::new(7))),
        // A flipped output bit is still a bit: only the Keccak relation, which `Sat` does not
        // model, is broken.
        mutate(&honest, "flipped_output_bit", Breaks::Keccak("permute12"), |c| {
            let b = c.get("tout", "bit", 3);
            c.set("tout", "bit", 3, Fp::new(1) - b);
        }),
        Case::honest(honest),
    ]
}

fn shared_cases() -> Vec<Case> {
    let mut w = Witness::new(shared());
    set(&mut w, "a", "x", &[1, 5, 7, 9]);
    set(&mut w, "a", "s", &[1, 1, 1, 0]);
    set(&mut w, "b", "y", &[0, 5, 3, 7]);
    set(&mut w, "rng", "m", &[1, 1, 0, 1, 0, 2, 0, 2]);
    let honest = Cols::from_witness(&w);
    vec![
        mutate(&honest, "out_of_range", Breaks::Constraint("logup:range_3"), |c| c.set("b", "y", 0, Fp::new(8))),
        mutate(&honest, "wrong_count", Breaks::Constraint("logup:range_3"), |c| c.set("rng", "m", 0, Fp::new(2))),
        Case::honest(honest),
    ]
}
