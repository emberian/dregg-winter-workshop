//! Every line of `kat/*.txt` is Lean's `checkSatBool` verdict (`lean/SatCheck.lean`) on a column
//! file `satkat-write` rendered; `dsig_satkat::check_entry` regenerates each case, hashes its file
//! against the line, runs the Rust interpreter and requires the same verdict, and for a mutated
//! case requires the weakened interpreter (without the constraints Lean lists) to accept.

use dsig_satkat::{check_entry, parse_kat, registry};

/// Every KAT file, one per group of descriptors.
const KATS: [&str; 5] = [
    include_str!("../kat/piop.txt"),
    include_str!("../kat/certs.txt"),
    include_str!("../kat/realcrypto.txt"),
    include_str!("../kat/agg.txt"),
    include_str!("../kat/zkstripe.txt"),
];

#[test]
fn every_line_is_a_registered_case() {
    let reg = registry();
    for kat in KATS {
        for l in parse_kat(kat) {
            let e = reg.iter().find(|e| e.name == l.descriptor).unwrap_or_else(|| panic!("KAT line for unregistered {}", l.descriptor));
            if !e.heavy {
                assert!((e.cases)().iter().any(|c| c.name == l.case), "stale KAT line {}/{}", l.descriptor, l.case);
            }
        }
    }
}

macro_rules! kat_tests {
    ($kat:literal: $($t:ident),* $(,)?) => {
        $( #[test] fn $t() { check_entry(stringify!($t), include_str!(concat!("../kat/", $kat))); } )*
    };
}

/// Entries whose proofs take minutes: run them on a build box with `--ignored`.
macro_rules! kat_tests_heavy {
    ($kat:literal: $($t:ident),* $(,)?) => {
        $( #[test] #[ignore = "heavy: proves a large descriptor"] fn $t() { check_entry(stringify!($t), include_str!(concat!("../kat/", $kat))); } )*
    };
}

kat_tests!("piop.txt": shared_pull_range, dfa_routing, umem_rw, kripke_box, kripke_mu, detvpa_json, treeaut_bool, keccak_calls);
kat_tests!("certs.txt": buchi_progress, datalog_path, datalog_rbac, strat_guard, policy_tool, farkas_r8_v3, nfa_absence_kth20, nfa_absence_akia, tropical_dual_e16_v8, aws_access_key, horn_cfg_brackets, horn_ctl, horn_ctl_lfp_rules_rank_free, horn_ctl_nu, horn_egraph_ring, horn_parity_d1, horn_parity_d2, horn_linear_heap, horn_linear_cycle, horn_linear_cycle_without_births, lp_bound_r16_v3);
kat_tests!("zkstripe.txt": zkstripe_json, zkstripe_policy, zkstripe_exfil);
kat_tests!("agg.txt": guardrail_genesis, guardrail_turn, guardrail_turn_ext5);
kat_tests_heavy!("agg.txt": wots_merkle_wiring, wots_merkle_wiring_no_root_bit, wots_merkle_wiring_no_sponge_copy, wots_merkle_wiring_no_digest_copy, wots_merkle_wiring_no_sponge_xor, wots_merkle_wiring_no_block_bool);

kat_tests!("realcrypto.txt": sha256_compress, p256_modmul, aes128_gcm_m2);
kat_tests_heavy!("realcrypto.txt": aes128_gcm_pt_m2_n1, aes128_gcm_pt_m4_n1, aes128_gcm_pt_m7_n4, p256_ecdsa_a, p256_ecdsa_a_shared, aes128_gcm_m4, aes128_gcm_m7, p256_ecdsa, mldsa65_verify);

/// Pinned `.dsig.cbor` files that are not `PiopDescriptor`s, with what they are.
const NOT_DESCRIPTORS: [(&str, &str); 2] = [
    ("crates/dsig-dark-coord/descriptors/", "R1CS tapes (clearing, dispatch, FBA), loaded by tape_loader"),
    ("crates/dsig-hypergraph/descriptors/", "open-hypergraph bundles, loaded by open_hypergraph::loader"),
];

fn cbor_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "target" && n != "src") {
                cbor_files(&p, out);
            }
        } else if p.to_string_lossy().ends_with(".dsig.cbor") {
            out.push(p);
        }
    }
}

#[test]
fn every_pinned_descriptor_is_registered() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let mut files = Vec::new();
    cbor_files(&root.join("crates"), &mut files);
    let reg = registry();
    // The row interpreter does not check challenge-dependent public inputs or polynomial
    // evaluations. These descriptors have pinned honest and rejection tests in their protocol.
    let mut protocols = std::collections::BTreeSet::new();
    for line in include_str!("../kat/protocol-tests.tsv").lines() {
        let fields: Vec<_> = line.split('\t').collect();
        let [package, name, pin, suite, tests] = fields[..] else { panic!("invalid protocol test entry") };
        let path = format!("crates/{package}/descriptors/{name}.dsig.cbor");
        let bytes = std::fs::read(root.join(&path)).unwrap();
        let descriptor = dsig_certs::pinned::load_user(&bytes, &dsig_satkat::unhex32(pin).unwrap()).unwrap();
        assert!(descriptor.second_phase().is_some() || !descriptor.eval_checks().is_empty(), "{name} belongs in the row interpreter");
        assert!(root.join(format!("crates/{package}/tests/{suite}.rs")).is_file() && !tests.is_empty(), "missing protocol test for {name}");
        assert!(protocols.insert(path), "duplicate protocol fixture");
    }
    let mut missing = Vec::new();
    for f in files {
        let rel = f.strip_prefix(&root).unwrap().to_string_lossy().into_owned();
        if NOT_DESCRIPTORS.iter().any(|(p, _)| rel.starts_with(p)) {
            continue;
        }
        if !reg.iter().any(|e| e.path == rel) && !protocols.contains(&rel) {
            missing.push(rel);
        }
    }
    assert!(missing.is_empty(), "pinned descriptors without satisfaction KAT cases: {missing:#?}");
}
