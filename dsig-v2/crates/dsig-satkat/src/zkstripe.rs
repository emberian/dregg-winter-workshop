//! The `dsig-zkstripe` descriptors. The fills are the crate's own provers' runs on the
//! scenario (`dsig_zkstripe::scenario`): `JsonRun::honest` on the dispute record with redacted
//! spans and in-circuit `Poseidon2` bindings, and `PolicyRun::honest` on the policy manifest.
//! The mutations are the forgeries of `tests/tamper_matrix.rs` (crossed mates, forged
//! commitments) and single-cell lies against individual constraints.

use std::sync::OnceLock;

use dsig_field::Fp;
use dsig_piop::PiopDescriptor;
use dsig_zkstripe::commit::WordSalt;
use dsig_zkstripe::descriptors::{CallTreeDescriptors, JSON_CBOR, POLICY_CBOR};
use dsig_zkstripe::json::{self, DeltaRows, JsonRun};
use dsig_zkstripe::policy::{self, PolicyRun};
use dsig_zkstripe::scenario::{self, NOTE, REDACT_KEYS};

use crate::{Breaks, Case, Cols, Entry, mutate};

/// The descriptors loaded under the pins checked into `dsig-zkstripe`.
fn descriptors() -> &'static CallTreeDescriptors {
    static D: OnceLock<CallTreeDescriptors> = OnceLock::new();
    D.get_or_init(|| CallTreeDescriptors::load(&scenario::trusted_pins()).expect("pinned zkstripe descriptors"))
}

fn json_desc() -> &'static PiopDescriptor {
    &descriptors().json
}

fn policy_desc() -> &'static PiopDescriptor {
    &descriptors().policy
}

pub fn entries() -> Vec<Entry> {
    vec![
        Entry {
            name: "zkstripe_json",
            path: "crates/dsig-zkstripe/descriptors/zkstripe_json.dsig.cbor",
            cbor: JSON_CBOR,
            heavy: false,
            descriptor: json_desc,
            cases: json_cases,
        },
        Entry {
            name: "zkstripe_policy",
            path: "crates/dsig-zkstripe/descriptors/zkstripe_policy.dsig.cbor",
            cbor: POLICY_CBOR,
            heavy: false,
            descriptor: policy_desc,
            cases: policy_cases,
        },
    ]
}

fn u(c: &Cols, t: &str, col: &str, row: usize) -> u64 {
    c.get(t, col, row).value()
}

fn rows(c: &Cols, t: &str, col: &str) -> usize {
    c.columns()
        .iter()
        .find(|x| x.table == t && x.column == col)
        .unwrap_or_else(|| panic!("no column {t}.{col}"))
        .values
        .len()
}

fn det_salts(n: usize, seed: u64) -> Vec<WordSalt> {
    (0..n)
        .map(|i| {
            let base = seed + (i as u64) * 17;
            [Fp::new(base + 1), Fp::new(base + 2), Fp::new(base + 3), Fp::new(base + 4)]
        })
        .collect()
}

// ---- Hop 1: the dispute record with redacted spans bound in-circuit via Poseidon2 ----

fn json_cases() -> Vec<Case> {
    let d = json_desc();
    let delta = DeltaRows::of(d);
    let body = scenario::dispute_body(NOTE);
    let spans = json::value_spans(&delta, &body, &REDACT_KEYS).expect("dispute record parses");
    let salts = det_salts(spans.len(), 100);
    let run = JsonRun::honest(&delta, &body, &spans, &salts).expect("honest run");
    let honest = Cols::from_witness(&run.witness(d).expect("witness"));
    let n = rows(&honest, "tok", "ch");
    let clear = (0..n).find(|&i| u(&honest, "tok", "red", i) == 0).expect("a clear byte");
    let used = (0..rows(&honest, "delta", "m")).find(|&k| u(&honest, "delta", "m", k) > 0).expect("a used transition");
    let bclass_used =
        (0..rows(&honest, "bclass", "m")).find(|&k| u(&honest, "bclass", "m", k) > 0).expect("a used byte class");
    let last_blk = (0..rows(&honest, "perm", "is_last_blk"))
        .find(|&k| u(&honest, "perm", "is_last_blk", k) == 1)
        .expect("a committed block");
    let mut cases = vec![
        // The public text shows a different byte class than the committed one at a clear byte.
        mutate(&honest, "forged_public_byte", Breaks::Constraint("gate:public_text"), |c| {
            let v = c.get("tok", "pub_ch", clear);
            c.set("tok", "pub_ch", clear, v + Fp::ONE);
        }),
        // A transition counted once more than the run uses it.
        mutate(&honest, "forged_multiplicity", Breaks::Constraint("logup:delta"), |c| {
            let v = c.get("delta", "m", used);
            c.set("delta", "m", used, v + Fp::ONE);
        }),
        // Forged redacted byte-class lookup multiplicity.
        mutate(&honest, "forged_byte_class", Breaks::Constraint("logup:byte_class"), |c| {
            let v = c.get("bclass", "m", bclass_used);
            c.set("bclass", "m", bclass_used, v + Fp::ONE);
        }),
        // Forged public Poseidon2 commitment limb on a committed redacted span.
        mutate(&honest, "forged_commitment", Breaks::Constraint("gate:commit_0"), |c| {
            let v = c.get("perm", "h0", last_blk);
            c.set("perm", "h0", last_blk, v + Fp::ONE);
        }),
    ];
    // `t02`: two sibling frames, and the `]` of the first claims the later `{` of the second.
    let nested = br#"{"a":[{"x":1}],"b":{"y":[2]}}"#;
    let mut crossed = JsonRun::honest(&delta, nested, &[], &[]).expect("nested document parses");
    let close_a = nested.iter().position(|&b| b == b']').expect("a closer");
    let open_b = nested.iter().rposition(|&b| b == b'{').expect("an opener");
    crossed.m_range[close_a - crossed.mate[close_a] as usize - 1] -= 1;
    crossed.mate[close_a] = open_b as u64;
    cases.push(Case {
        name: "crossed_mate",
        breaks: Breaks::Constraint("before:mate_order"),
        cols: Cols::from_witness(&crossed.witness(d).expect("witness")),
    });
    cases.push(Case::honest(honest));
    cases
}

// ---- Hop 2: the policy manifest ----

fn policy_cases() -> Vec<Case> {
    let d = policy_desc();
    let manifest = policy::decode_manifest(&scenario::manifest_bytes()).expect("canonical manifest");
    let run = PolicyRun::honest(d, policy::linearize(&manifest)).expect("manifest accepted");
    let honest = Cols::from_witness(&run.witness(d).expect("witness"));
    let steps = run.steps.len();
    let leaf = (0..steps).find(|&i| u(&honest, "cbor_step", "has1", i) == 0).expect("a leaf step");
    let inner = (0..steps).find(|&i| u(&honest, "cbor_step", "has1", i) == 1).expect("an inner step");
    let used = (0..rows(&honest, "aut_delta", "m")).find(|&k| u(&honest, "aut_delta", "m", k) > 0).expect("a used transition");
    vec![
        // The public leaf symbol is not the one the run read.
        mutate(&honest, "forged_leaf_symbol", Breaks::Constraint("gate:leaf_sym_bind"), |c| {
            let v = c.get("cbor_step", "sym", leaf);
            c.set("cbor_step", "sym", leaf, v + Fp::ONE);
        }),
        // A transition counted once more than the run uses it.
        mutate(&honest, "forged_multiplicity", Breaks::Constraint("logup:cbor_aut_delta"), |c| {
            let v = c.get("aut_delta", "m", used);
            c.set("aut_delta", "m", used, v + Fp::ONE);
        }),
        // An inner step reads a child value no child wrote.
        mutate(&honest, "forged_wire", Breaks::Constraint("linmem:tree_wires"), |c| {
            let v = c.get("cbor_step", "arg1", inner);
            c.set("cbor_step", "arg1", inner, v + Fp::ONE);
        }),
        Case::honest(honest),
    ]
}
