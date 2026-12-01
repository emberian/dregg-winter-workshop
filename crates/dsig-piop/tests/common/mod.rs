//! Shared fixture loading and the prove / verify / discharge pipeline.
#![allow(dead_code)]

use std::collections::BTreeMap;

use dsig_field::{Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{Claims, IdealOracle, OracleError, PiopDescriptor, VerifyError, Witness, prove, verify};

pub const KRIPKE_BOX_CBOR: &[u8] = include_bytes!("../../descriptors/kripke_box.dsig.cbor");
pub const KRIPKE_BOX_PIN: &str = "9540a6678bbd964571065357a0be73839b06670224df29445938a29ca2e5bb9b";
pub const KRIPKE_MU_CBOR: &[u8] = include_bytes!("../../descriptors/kripke_mu.dsig.cbor");
pub const KRIPKE_MU_PIN: &str = "61185ef805266d422291a7393db3faadd25c56e28ffea44eab5346453480e647";
pub const DETVPA_CBOR: &[u8] = include_bytes!("../../descriptors/detvpa_json.dsig.cbor");
pub const DETVPA_PIN: &str = "9b4f45701e0fff42068fb20abdd419909054e6f42ece0ce6b4361547dc8a194d";
pub const TREEAUT_CBOR: &[u8] = include_bytes!("../../descriptors/treeaut_bool.dsig.cbor");
pub const TREEAUT_PIN: &str = "eb4839d7a461b3eb69f1d3cde6a8d3546723ac8e17365b0a5061450e7c19229d";
pub const KECCAK_CBOR: &[u8] = include_bytes!("../../descriptors/keccak_calls.dsig.cbor");
pub const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";

pub const DFA_CBOR: &[u8] = include_bytes!("../../descriptors/dfa_routing.dsig.cbor");
pub const DFA_PIN: &str = "5eab42b436fd526fb49a1a01ab3d061899898e9c775bcc65f83315ef3601e5bb";
pub const UMEM_CBOR: &[u8] = include_bytes!("../../descriptors/umem_rw.dsig.cbor");
pub const UMEM_PIN: &str = "4cf6022db23313b2fbb964dff9dbbd916a0353e419572cb6c5326f98fe7a6179";

/// Every Lean-emitted descriptor: `(name, bytes, pin)`, in `allEmittedDescriptors` order.
pub const DESCRIPTORS: [(&str, &[u8], &str); 7] = [
    ("dfa_routing", DFA_CBOR, DFA_PIN),
    ("kripke_box", KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN),
    ("kripke_mu", KRIPKE_MU_CBOR, KRIPKE_MU_PIN),
    ("detvpa_json", DETVPA_CBOR, DETVPA_PIN),
    ("umem_rw", UMEM_CBOR, UMEM_PIN),
    ("treeaut_bool", TREEAUT_CBOR, TREEAUT_PIN),
    ("keccak_calls", KECCAK_CBOR, KECCAK_PIN),
];

pub const PROTOCOL: &[u8] = b"dsig-piop/tests";

pub fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

pub fn load(cbor: &[u8], pin_hex: &str) -> PiopDescriptor {
    PiopDescriptor::from_canonical_dcbor(cbor, &pin(pin_hex)).expect("fixture loads")
}

pub fn fps(v: &[u64]) -> Vec<Fp> {
    v.iter().map(|x| Fp::new(*x)).collect()
}

pub fn set(w: &mut Witness, table: &str, column: &str, values: &[u64]) {
    w.set(table, column, fps(values)).unwrap_or_else(|e| panic!("{table}.{column}: {e:?}"));
}

/// Preprocessed column values as integers.
pub fn fixed(desc: &PiopDescriptor, table: &str, column: &str) -> Vec<u64> {
    let (_, t) = desc.table(table).unwrap();
    let (c, _) = t.column(column).unwrap();
    t.preprocessed_values(c).unwrap().iter().map(|v| v.value()).collect()
}

#[derive(Debug, PartialEq, Eq)]
pub enum Rejected {
    Verify(VerifyError),
    Oracle(OracleError),
}

/// Prove with an ideal oracle, verify, discharge; the prover's and the verifier's claims must
/// agree whenever the verifier accepts.
pub fn run(w: &Witness) -> Result<Claims, Rejected> {
    let mut oracle = IdealOracle::new();
    let (proof, prover_claims) = prove(w, &mut oracle, &mut Transcript::new(PROTOCOL)).expect("witness complete");
    let claims = verify(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).map_err(Rejected::Verify)?;
    assert_eq!(claims, prover_claims);
    oracle.discharge(&claims).map_err(Rejected::Oracle)?;
    Ok(claims)
}

/// The buses that do not balance on `w`'s columns, in bus order: those with a tuple whose
/// numerators, over every term and row, do not sum to zero in `Fp`. Read off the witness
/// directly, not through the protocol: the verifier checks one fractional sum over every bus
/// and so cannot say which bus failed.
pub fn unbalanced_buses(w: &Witness) -> Vec<String> {
    let desc = w.descriptor();
    let values = |ti: usize| -> Vec<Vec<Fp>> {
        let t = &desc.tables()[ti];
        (0..t.columns().len())
            .map(|c| match t.columns()[c].kind() {
                ColumnKind::Preprocessed => t.preprocessed_values(c).unwrap(),
                _ => w.get(t.name(), t.columns()[c].name()).expect("column set").to_vec(),
            })
            .collect()
    };
    let mut out = Vec::new();
    for bus in desc.buses() {
        let mut weight: BTreeMap<Vec<u64>, Fp> = BTreeMap::new();
        for term in bus.terms() {
            let cols = values(term.table());
            for x in 0..desc.tables()[term.table()].rows() {
                let tuple = term.tuple().iter().map(|e| e.eval(|c| cols[c][x]).value()).collect();
                *weight.entry(tuple).or_insert(Fp::ZERO) += term.numerator().eval(|c| cols[c][x]);
            }
        }
        if weight.values().any(|v| *v != Fp::ZERO) {
            out.push(bus.name().to_string());
        }
    }
    out
}

/// The verifier rejects `w`'s proof at the balance check, and on `w` exactly the buses `buses`
/// do not balance.
pub fn assert_rejected_by(w: &Witness, buses: &[&str]) {
    assert_eq!(run(w).map(|_| ()), Err(Rejected::Verify(VerifyError::Unbalanced)));
    assert_eq!(unbalanced_buses(w), buses);
}

/// The Kripke frame of the `kripke_box` tests: valuations of `p` and `q`, and the edges of `R_a`.
pub const BOX_P: [u64; 16] = [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1];
pub const BOX_Q: [u64; 16] = [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1];
pub const BOX_EDGES: [(u64, u64); 15] = [
    (0, 1), (0, 3), (1, 4), (2, 0), (3, 4), (3, 5), (4, 6), (5, 2), (6, 7), (7, 9), (8, 9), (9, 10), (10, 11), (11, 14), (12, 15),
];

/// The prover's `Dia_a q` choice: `wit[w] = Some(v)` sets `dia(w) = 1` with witness successor `v`.
#[derive(Clone, Copy, Debug, Default)]
pub struct DiaRun {
    pub wit: [Option<u64>; 16],
}

/// Every world with a `q` successor, witnessed by its first such edge.
pub fn honest_dia() -> DiaRun {
    let mut run = DiaRun::default();
    for (s, d) in BOX_EDGES {
        if BOX_Q[d as usize] == 1 && run.wit[s as usize].is_none() {
            run.wit[s as usize] = Some(d);
        }
    }
    run
}

/// A `kripke_box` witness with no `Dia` claims and the honest `Dia` columns; see
/// [`box_dia_witness`].
pub fn box_witness<'d>(desc: &'d PiopDescriptor, edges: &[(u64, u64)], claim_box: &[usize]) -> Witness<'d> {
    box_dia_witness(desc, edges, claim_box, &honest_dia(), &[])
}

/// A `kripke_box` witness in which the prover presents `edges` as `R_a` (the public `rel`
/// table always holds the true `BOX_EDGES`, and `out_deg` the true degrees), claims `Box_a p`
/// at `claim_box` and `Dia_a q` at `claim_dia` with the witnesses of `dia`. `box(w)` is
/// computed from the presented edges. Multiplicities count exactly the pulls that have a
/// matching target row, so a pull without one leaves precisely its own bus unbalanced.
pub fn box_dia_witness<'d>(
    desc: &'d PiopDescriptor,
    edges: &[(u64, u64)],
    claim_box: &[usize],
    dia: &DiaRun,
    claim_dia: &[usize],
) -> Witness<'d> {
    let mut w = Witness::new(desc);
    let mut out_deg = [0u64; 16];
    for (s, _) in BOX_EDGES {
        out_deg[s as usize] += 1;
    }
    let mut bx = [1u64; 16];
    let mut m_val_p = [0u64; 16];
    for &(s, d) in edges {
        bx[s as usize] &= BOX_P[d as usize];
        m_val_p[d as usize] += 1;
    }
    let flags = |at: &[usize]| {
        let mut col = [0u64; 16];
        at.iter().for_each(|&c| col[c] = 1);
        col
    };
    let mut m_val_q = [0u64; 16];
    let mut m_dia = [0u64; 16];
    for (s, v) in dia.wit.iter().enumerate() {
        let Some(v) = *v else { continue };
        if BOX_Q[v as usize] == 1 {
            m_val_q[v as usize] += 1;
        }
        if let Some(k) = BOX_EDGES.iter().position(|e| *e == (s as u64, v)) {
            m_dia[k] += 1;
        }
    }
    set(&mut w, "world", "p", &BOX_P);
    set(&mut w, "world", "q", &BOX_Q);
    set(&mut w, "world", "out_deg", &out_deg);
    set(&mut w, "world", "claim_box", &flags(claim_box));
    set(&mut w, "world", "claim_dia", &flags(claim_dia));
    set(&mut w, "world", "box", &bx);
    set(&mut w, "world", "dia", &dia.wit.map(|v| v.is_some() as u64));
    set(&mut w, "world", "wit_dst", &dia.wit.map(|v| v.unwrap_or(0)));
    set(&mut w, "world", "m_val_p", &m_val_p);
    set(&mut w, "world", "m_val_q", &m_val_q);

    let pad = |v: Vec<u64>| [v, vec![0; 16]].concat()[..16].to_vec();
    set(&mut w, "rel", "src", &pad(BOX_EDGES.iter().map(|e| e.0).collect()));
    set(&mut w, "rel", "dst", &pad(BOX_EDGES.iter().map(|e| e.1).collect()));
    set(&mut w, "rel", "live", &pad(vec![1; BOX_EDGES.len()]));
    set(&mut w, "rel", "use_box", &pad(BOX_EDGES.iter().map(|e| edges.contains(e) as u64).collect()));
    set(&mut w, "rel", "m_dia", &m_dia);

    set(&mut w, "edge", "active", &pad(vec![1; edges.len()]));
    set(&mut w, "edge", "src", &pad(edges.iter().map(|e| e.0).collect()));
    set(&mut w, "edge", "dst", &pad(edges.iter().map(|e| e.1).collect()));
    set(&mut w, "edge", "src_box", &pad(edges.iter().map(|e| bx[e.0 as usize]).collect()));
    set(&mut w, "edge", "dst_p", &pad(edges.iter().map(|e| BOX_P[e.1 as usize]).collect()));
    w
}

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

/// A `detvpa_json` witness for the 32-character document `text` with `redacted` hidden.
pub fn detvpa_witness<'d>(desc: &'d PiopDescriptor, text: &str, redacted: core::ops::Range<usize>) -> Witness<'d> {
    let delta: Vec<Vec<u64>> =
        ["st", "ch", "red", "nxt", "call", "ret", "ssym"].iter().map(|c| fixed(desc, "delta", c)).collect();
    let find = |st: u64, ch: u64, red: u64| (0..64).find(|&k| delta[0][k] == st && delta[1][k] == ch && delta[2][k] == red).unwrap();
    let mut ch: Vec<u64> = text.chars().map(char_code).collect();
    ch.resize(32, 0);
    let red: Vec<u64> = (0..32).map(|i| redacted.contains(&i) as u64).collect();
    let mut cols = vec![vec![0u64; 32]; 6];
    let (mut mate, mut m_delta, mut m_range) = (vec![0u64; 32], vec![0u64; 64], vec![0u64; 32]);
    let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
    for i in 0..32 {
        let k = find(st, ch[i], red[i]);
        m_delta[k] += 1;
        let (nxt, call, ret, ssym) = (delta[3][k], delta[4][k], delta[5][k], delta[6][k]);
        for (c, v) in [st, depth, nxt, call, ret, ssym].into_iter().enumerate() {
            cols[c][i] = v;
        }
        if call == 1 {
            stack.push(i as u64);
        }
        if ret == 1 {
            mate[i] = stack.pop().unwrap();
            m_range[i - mate[i] as usize - 1] += 1;
        }
        depth = depth + call - ret;
        st = nxt;
    }
    let mut w = Witness::new(desc);
    set(&mut w, "tok", "ch", &ch);
    set(&mut w, "tok", "red", &red);
    set(&mut w, "tok", "pub_ch", &(0..32).map(|i| if red[i] == 1 { 0 } else { ch[i] }).collect::<Vec<_>>());
    for (name, col) in ["st", "depth", "nxt", "call", "ret", "ssym"].iter().zip(&cols) {
        set(&mut w, "tok", name, col);
    }
    set(&mut w, "tok", "mate", &mate);
    set(&mut w, "delta", "m", &m_delta);
    set(&mut w, "range", "m", &m_range);
    w
}

/// A `umem_rw` witness: two live operations on `(dom = 7, addr = 0)`, initially 0 (step 0 reads
/// `read0` at `clk0` after `prev0`, step 1 writes 5 at `clk1` after `prev1`), and the final state
/// `(final_clk0, final_val0)` of address 0.
#[allow(clippy::too_many_arguments)]
pub fn umem_witness<'d>(
    desc: &'d PiopDescriptor,
    clk0: u64,
    prev0: u64,
    read0: u64,
    clk1: u64,
    prev1: u64,
    read1: u64,
    final_clk0: u64,
    final_val0: u64,
) -> Witness<'d> {
    let mut w = Witness::new(desc);
    let mut dom = [0u64; 32];
    let mut addr = [0u64; 32];
    let mut is_write = [0u64; 32];
    let mut write_val = [0u64; 32];
    let mut live = [0u64; 32];
    let mut prev_clk = [0u64; 32];
    let mut clk = [0u64; 32];
    let mut read_val = [0u64; 32];
    let mut new_val = [0u64; 32];

    // step 0: read
    dom[0] = 7;
    addr[0] = 0;
    is_write[0] = 0;
    write_val[0] = 0;
    live[0] = 1;
    prev_clk[0] = prev0;
    clk[0] = clk0;
    read_val[0] = read0;
    new_val[0] = read0;

    // step 1: write 5
    dom[1] = 7;
    addr[1] = 0;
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

    let mut if_dom = [7u64; 16];
    let if_init = [0u64; 16];
    let mut if_fclk = [0u64; 16];
    let mut if_fval = [0u64; 16];
    if_dom[0] = 7;
    if_fclk[0] = final_clk0;
    if_fval[0] = final_val0;
    set(&mut w, "init_final", "dom", &if_dom);
    set(&mut w, "init_final", "init_val", &if_init);
    set(&mut w, "init_final", "final_clk", &if_fclk);
    set(&mut w, "init_final", "final_val", &if_fval);
    set(&mut w, "range", "m", &range_m);
    w
}
