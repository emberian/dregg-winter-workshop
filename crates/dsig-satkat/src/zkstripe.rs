//! The `dsig-zkstripe` descriptors. The fills are the crate's own provers' runs on the
//! scenario (`dsig_zkstripe::scenario`): `JsonRun::honest` on the dispute record with redacted
//! spans and in-circuit `Poseidon2` bindings, `PolicyRun::honest` on the policy manifest, and
//! `ExfilRun::honest` on the refund template against the guarded secrets and their `Poseidon2`
//! bindings. The mutations are the forgeries of `tests/tamper_matrix.rs` (omitted leaking window,
//! crossed mates, forged commitments) and single-cell lies against individual constraints.

use std::sync::OnceLock;

use dsig_field::Fp;
use dsig_piop::PiopDescriptor;
use dsig_zkstripe::commit::WordSalt;
use dsig_zkstripe::descriptors::{CallTreeDescriptors, EXFIL_CBOR, JSON_CBOR, POLICY_CBOR};
use dsig_zkstripe::exfil::ExfilRun;
use dsig_zkstripe::json::{self, DeltaRows, JsonRun};
use dsig_zkstripe::policy::{self, PolicyRun};
use dsig_zkstripe::scenario::{self, CREDENTIAL, NOTE, REDACT_KEYS};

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

fn exfil_desc() -> &'static PiopDescriptor {
    &descriptors().exfil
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
        Entry {
            name: "zkstripe_exfil",
            path: "crates/dsig-zkstripe/descriptors/zkstripe_exfil.dsig.cbor",
            cbor: EXFIL_CBOR,
            heavy: false,
            descriptor: exfil_desc,
            cases: exfil_cases,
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

// ---- Hop 3: the refund template against the guarded secrets bound via Poseidon2 ----

fn exfil_cases() -> Vec<Case> {
    let d = exfil_desc();
    let body = scenario::dispute_body(NOTE);
    let delta = DeltaRows::of(json_desc());
    let spans = json::value_spans(&delta, &body, &REDACT_KEYS).expect("dispute record parses");
    let mut secrets: Vec<&[u8]> = vec![CREDENTIAL, CREDENTIAL];
    secrets.extend(spans.iter().map(|r| &body[r.clone()]));
    let salts = det_salts(secrets.len(), 200);
    let template = scenario::refund_template(b"call-0000-000001", &scenario::refund_body(1200, b"cus_9xQ", b""));
    let run = ExfilRun::honest(&template, &secrets, &salts).expect("no secret in the template");
    let honest = Cols::from_witness(&run.witness(d).expect("witness"));
    let r = 0;
    assert_eq!(u(&honest, "chk", "live", r), 1, "window row 0 is live");
    let other = |c: &Cols| (0..3u64).map(|j| u(c, "chk", "ov", r) + 1 + j).find(|&v| v != u(c, "chk", "sv", r)).unwrap();
    let last_blk = (0..rows(&honest, "perm", "is_last_blk"))
        .find(|&k| u(&honest, "perm", "is_last_blk", k) == 1)
        .expect("a committed block");
    let byte_used =
        (0..rows(&honest, "byte_rng", "m")).find(|&k| u(&honest, "byte_rng", "m", k) > 0).expect("a used secret byte");
    let k_used = (0..rows(&honest, "k_rng", "m")).find(|&k| u(&honest, "k_rng", "m", k) > 0).expect("a used k offset");
    vec![
        // `t05`: a leaking window left out of the cover; its pulls are withdrawn with it.
        mutate(&honest, "omitted_window", Breaks::Constraint("gate:window_degree"), |c| {
            let (sid, off, start, k) = (
                u(c, "chk", "sid", r),
                u(c, "chk", "off", r),
                u(c, "chk", "start", r) as usize,
                u(c, "chk", "k", r),
            );
            let sec = (0..rows(c, "sec", "sb"))
                .find(|&s| u(c, "sec", "slive", s) == 1 && u(c, "sec", "sid", s) == sid && u(c, "sec", "pos", s) == off + k)
                .expect("the window's secret byte row");
            let wrow = (0..rows(c, "win", "m"))
                .find(|&w| {
                    u(c, "win", "wlive", w) == 1
                        && u(c, "win", "wsid", w) == sid
                        && u(c, "win", "woff", w) == off
                        && u(c, "win", "wstart", w) == start as u64
                })
                .expect("the window's row");
            c.set("chk", "live", r, Fp::ZERO);
            c.set("win", "m", wrow, Fp::ZERO);
            let o = c.get("out", "m", start + k as usize);
            c.set("out", "m", start + k as usize, o - Fp::ONE);
            let s = c.get("sec", "m", sec);
            c.set("sec", "m", sec, s - Fp::ONE);
            let km = c.get("k_rng", "m", k as usize);
            c.set("k_rng", "m", k as usize, km - Fp::ONE);
        }),
        // The mismatch inverse is wrong.
        mutate(&honest, "forged_inverse", Breaks::Constraint("gate:window_differs"), |c| {
            let v = c.get("chk", "inv", r);
            c.set("chk", "inv", r, v + Fp::ONE);
        }),
        // The mismatch claims an outbound byte the template does not have there.
        mutate(&honest, "forged_outbound_byte", Breaks::Constraint("logup:out_byte"), |c| {
            let ov = other(c);
            c.set("chk", "ov", r, Fp::new(ov));
            c.set("chk", "inv", r, (Fp::new(ov) - c.get("chk", "sv", r)).inverse());
        }),
        // The mismatch claims a secret byte the secret does not have there.
        mutate(&honest, "forged_secret_byte", Breaks::Constraint("logup:secret_byte"), |c| {
            let ov = u(c, "chk", "ov", r);
            let sv = (1..4u64).map(|j| u(c, "chk", "sv", r) + j).find(|&v| v != ov).unwrap();
            c.set("chk", "sv", r, Fp::new(sv));
            c.set("chk", "inv", r, (Fp::new(ov) - Fp::new(sv)).inverse());
        }),
        // Forged secret byte range multiplicity.
        mutate(&honest, "forged_secret_byte_range", Breaks::Constraint("logup:secret_byte_range"), |c| {
            let v = c.get("byte_rng", "m", byte_used);
            c.set("byte_rng", "m", byte_used, v + Fp::ONE);
        }),
        // Forged chunk-offset range multiplicity.
        mutate(&honest, "forged_k_range", Breaks::Constraint("logup:k_in_chunk"), |c| {
            let v = c.get("k_rng", "m", k_used);
            c.set("k_rng", "m", k_used, v + Fp::ONE);
        }),
        // Forged public Poseidon2 commitment limb on a guarded secret.
        mutate(&honest, "forged_commitment", Breaks::Constraint("gate:commit_0"), |c| {
            let v = c.get("perm", "h0", last_blk);
            c.set("perm", "h0", last_blk, v + Fp::ONE);
        }),
        Case::honest(honest),
    ]
}
