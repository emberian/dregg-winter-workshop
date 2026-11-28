//! Shared fixture loading and the prove / verify / discharge pipeline.
#![allow(dead_code)]

use dsig_field::{Fp, Transcript};
use dsig_piop::{Claims, IdealOracle, OracleError, PiopDescriptor, VerifyError, Witness, prove, verify};

pub const KRIPKE_BOX_CBOR: &[u8] = include_bytes!("../../descriptors/kripke_box.dsig.cbor");
pub const KRIPKE_BOX_PIN: &str = "bbc14e3bda9277bdc646cc943a6b848789ff3cca030a10e5cc446dee5e6ef3f3";
pub const KRIPKE_MU_CBOR: &[u8] = include_bytes!("../../descriptors/kripke_mu.dsig.cbor");
pub const KRIPKE_MU_PIN: &str = "61185ef805266d422291a7393db3faadd25c56e28ffea44eab5346453480e647";
pub const DETVPA_CBOR: &[u8] = include_bytes!("../../descriptors/detvpa_json.dsig.cbor");
pub const DETVPA_PIN: &str = "9b4f45701e0fff42068fb20abdd419909054e6f42ece0ce6b4361547dc8a194d";
pub const TREEAUT_CBOR: &[u8] = include_bytes!("../../descriptors/treeaut_bool.dsig.cbor");
pub const TREEAUT_PIN: &str = "eb4839d7a461b3eb69f1d3cde6a8d3546723ac8e17365b0a5061450e7c19229d";
pub const KECCAK_CBOR: &[u8] = include_bytes!("../../descriptors/keccak_calls.dsig.cbor");
pub const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";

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

pub fn unbalanced(names: &[&str]) -> Result<Claims, Rejected> {
    Err(Rejected::Verify(VerifyError::Unbalanced { buses: names.iter().map(|s| s.to_string()).collect() }))
}

pub fn assert_rejected_by(r: Result<Claims, Rejected>, buses: &[&str]) {
    assert_eq!(r.map(|_| ()), unbalanced(buses).map(|_| ()));
}

/// The Kripke frame of `kripke_box.json`: valuation of `p` and the edges of `R_a`.
pub const BOX_P: [u64; 16] = [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1];
pub const BOX_EDGES: [(u64, u64); 15] = [
    (0, 1), (0, 3), (1, 4), (2, 0), (3, 4), (3, 5), (4, 6), (5, 2), (6, 7), (7, 9), (8, 9), (9, 10), (10, 11), (11, 14), (12, 15),
];

/// A `kripke_box` witness in which the prover presents `edges` as `R_a` (the public `rel`
/// table always holds the true `BOX_EDGES`, and `out_deg` the true degrees) and claims
/// `Box_a p` at `claim`. `box(w)` is computed from the presented edges.
pub fn box_witness<'d>(desc: &'d PiopDescriptor, edges: &[(u64, u64)], claim: &[usize]) -> Witness<'d> {
    let mut w = Witness::new(desc);
    let mut out_deg = [0u64; 16];
    for (s, _) in BOX_EDGES {
        out_deg[s as usize] += 1;
    }
    let mut bx = [1u64; 16];
    let mut m_val = [0u64; 16];
    for &(s, d) in edges {
        bx[s as usize] &= BOX_P[d as usize];
        m_val[d as usize] += 1;
    }
    let mut claim_col = [0u64; 16];
    for &c in claim {
        claim_col[c] = 1;
    }
    set(&mut w, "world", "p", &BOX_P);
    set(&mut w, "world", "out_deg", &out_deg);
    set(&mut w, "world", "claim", &claim_col);
    set(&mut w, "world", "box", &bx);
    set(&mut w, "world", "m_val", &m_val);

    let pad = |v: Vec<u64>| [v, vec![0; 16]].concat()[..16].to_vec();
    set(&mut w, "rel", "src", &pad(BOX_EDGES.iter().map(|e| e.0).collect()));
    set(&mut w, "rel", "dst", &pad(BOX_EDGES.iter().map(|e| e.1).collect()));
    set(&mut w, "rel", "live", &pad(vec![1; BOX_EDGES.len()]));
    set(&mut w, "rel", "use", &pad(BOX_EDGES.iter().map(|e| edges.contains(e) as u64).collect()));

    set(&mut w, "edge", "active", &pad(vec![1; edges.len()]));
    set(&mut w, "edge", "src", &pad(edges.iter().map(|e| e.0).collect()));
    set(&mut w, "edge", "dst", &pad(edges.iter().map(|e| e.1).collect()));
    set(&mut w, "edge", "src_box", &pad(edges.iter().map(|e| bx[e.0 as usize]).collect()));
    set(&mut w, "edge", "dst_val", &pad(edges.iter().map(|e| BOX_P[e.1 as usize]).collect()));
    w
}
