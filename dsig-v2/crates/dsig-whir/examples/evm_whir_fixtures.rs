//! `evm_whir_fixtures [--only <profile>] [--sroot <hex32>] [--tag <suffix>] [--out <dir>]`: real `Keccak256`
//! WHIR openings for the Lean-emitted EVM verifier (`Dreggference.Evm.WhirKeccakVerifier`).
//!
//! For every [`EvmProfile`] it commits to a random `2^num_vars` table, opens it at one random
//! point under the EVM channel bound to a statements root, verifies on the host, round-trips the
//! calldata, and checks that every tamper the Foundry suite applies is refused on the host too.
//! It writes, under `dreggference/evm/test/fixtures/whir/`:
//!
//! * `<profile>.proof.bin`: the calldata `proof` argument ([`encode_calldata`]);
//! * `<profile>.meta.bin`: `abi.encode(bytes32 vkDigest, bytes32 statementsRoot, uint256[] f)`,
//!   `f` as listed in [`META_FIELDS`];
//! * `SUMMARY.md`: one row per profile;
//!
//! and `dreggference/lean/Dreggference/Evm/WhirKeccakKatData.lean`: the profile schedules and
//! their verifying key digests, `Ext5` products and channel known answers.
//!
//! With `--out <dir>` it writes the two files of each profile there and nothing else, then the two
//! openings [`BOUND`] names, each bound to the statements root its Foundry test computes.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

use dsig_field::keccak::keccak256;
use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, WordChannel};
use dsig_whir::evm::{
    EvmProfile, EvmTier, KeccakChannel, decode_calldata, encode_calldata, statement_bytes, vk_digest,
};
use dsig_whir::{Keccak256, WhirParams, commit_with, open, verify};

/// Openings bound to a statements root of a Foundry test: profile, suffix, root. The test
/// (`test_vault_statements_root_matches_fixture`, `test_UpfrontWhirSettlement`) is red when its root changes.
const BOUND: &[(&str, &str, &str)] = &[
    ("n16_johnson106_zk", "_vault", "542a405a71df4d7605f224cfbdd71ea8c7f915c09b85b77472c1e546e25d780b"),
    ("n16_johnson128_zk", "_bridge", "d4ace5621a7fc675b3766a0c8d38f1a603093b1fc7c070be6ccb8b1058125ea5"),
];

/// The `uint256[]` of `<profile>.meta.bin`, in order.
const META_FIELDS: &[&str] = &[
    "num_vars",
    "tier",
    "proof_bytes",
    "rounds",
    "off_claim_value",
    "off_ood0",
    "off_sumcheck0",
    "off_next_root0",
    "off_final0",
    "off_nonce0",
    "off_leaf0",
    "off_sibling0",
    "off_leaf_last_round",
    "keccak_calls",
    "queries",
    "siblings",
    "off_mask_claim",
    "off_salt0",
    "off_mask_value0",
];

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    let s = s.trim_start_matches("0x");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

fn root_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().expect("repo root")
}

/// Byte offsets of the parts the tamper tests flip, within the calldata `proof`.
struct Offsets {
    claim_value: usize,
    ood0: usize,
    sumcheck0: usize,
    next_root0: usize,
    final0: usize,
    nonce0: usize,
    leaf0: usize,
    sibling0: usize,
    leaf_last_round: usize,
    /// Zero knowledge only (else `0`): the mask claim, the first leaf's salt and mask value.
    mask_claim: usize,
    salt0: usize,
    mask_value0: usize,
}

fn offsets(params: &WhirParams, bytes: &[u8], nclaims: usize) -> Offsets {
    let s = &params.schedule;
    let n = params.num_vars();
    let last = s.rounds.len() - 1;
    let zk = params.zk();
    let stmt = statement_bytes(n, nclaims, zk);
    let mut cur = stmt + 40 * s.ood0;
    let (mut sumcheck0, mut next_root0, mut final0, mut nonce0, mut leaf0, mut sibling0, mut leaf_last) = (0, 0, 0, 0, 0, 0, 0);
    let (mut mask_claim, mut salt0, mut mask_value0) = (0, 0, 0);
    for (i, r) in s.rounds.iter().enumerate() {
        if i == 0 {
            sumcheck0 = cur;
        }
        cur += 80 * r.fold_vars;
        if i == 0 && zk {
            mask_claim = cur;
            cur += 40;
        }
        if i < last {
            if i == 0 {
                next_root0 = cur;
            }
            cur += 32 + 40 * r.ood_next;
        } else {
            final0 = cur;
            cur += 40 * s.final_dim;
        }
        if i == 0 {
            nonce0 = cur;
        }
        cur += if r.grind_bits > 0 { 8 } else { 0 };
        let nq = u16::from_be_bytes([bytes[cur], bytes[cur + 1]]) as usize;
        let nsib = u16::from_be_bytes([bytes[cur + 2], bytes[cur + 3]]) as usize;
        cur += 4;
        let zk0 = i == 0 && zk;
        let leaf_bytes = (1usize << r.fold_vars) * if i == 0 { 8 } else { 40 } + if zk0 { 72 } else { 0 };
        if i == 0 {
            leaf0 = cur + if zk0 { 32 } else { 0 };
        }
        if zk0 {
            salt0 = cur;
            mask_value0 = cur + leaf_bytes - 40;
        }
        if i == last {
            leaf_last = cur;
        }
        cur += nq * leaf_bytes;
        if i == 0 {
            sibling0 = cur;
        }
        cur += 32 * nsib;
    }
    assert_eq!(cur, bytes.len(), "layout walk");
    Offsets {
        claim_value: stmt - 40,
        ood0: stmt,
        sumcheck0,
        next_root0,
        final0,
        nonce0,
        leaf0,
        sibling0,
        leaf_last_round: leaf_last,
        mask_claim,
        salt0,
        mask_value0,
    }
}

/// `abi.encode(bytes32, bytes32, uint256[])`.
fn abi_meta(vk: &[u8; 32], sroot: &[u8; 32], fields: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(vk);
    out.extend_from_slice(sroot);
    let mut word = [0u8; 32];
    word[24..].copy_from_slice(&96u64.to_be_bytes());
    out.extend_from_slice(&word);
    word[24..].copy_from_slice(&(fields.len() as u64).to_be_bytes());
    out.extend_from_slice(&word);
    for f in fields {
        word[24..].copy_from_slice(&f.to_be_bytes());
        out.extend_from_slice(&word);
    }
    out
}

/// The channel an EVM verifier starts from: the protocol label, then the caller's statements root.
fn channel(sroot: &[u8; 32]) -> KeccakChannel {
    let mut t = KeccakChannel::evm();
    t.absorb(b"dreggfi/statements", sroot);
    t
}

fn check_calldata(params: &WhirParams, sroot: &[u8; 32], bytes: &[u8]) -> bool {
    match decode_calldata(params, bytes) {
        Ok((c, claims, proof)) => verify(params, &c, &claims, &proof, &mut channel(sroot)).is_ok(),
        Err(_) => false,
    }
}

struct Row {
    name: String,
    tier: EvmTier,
    num_vars: usize,
    rbr: f64,
    proof_bytes: usize,
    prove_ms: f64,
    verify_ms: f64,
    keccak_calls: u64,
    queries: usize,
    siblings: usize,
    tampers: usize,
    plan: String,
}

fn run(profile: EvmProfile, sroot_arg: Option<[u8; 32]>, tag: &str, out_dir: &std::path::Path) -> (Row, String) {
    let params = profile.params().expect("profile schedule");
    let s = &params.schedule;
    let n = params.num_vars();
    let name = format!("{}{}", profile.name(), tag);
    let sroot = sroot_arg.unwrap_or_else(|| keccak256(format!("dsig-whir/evm-bench/{}", profile.name()).as_bytes()));
    let mut rng = XofRng::from_seed(keccak256(name.as_bytes()));
    let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
    let t0 = Instant::now();
    let (commitment, state) = commit_with::<Keccak256>(&params, &evals, &mut rng);
    let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
    let v = mle_eval_base(&evals, &z);
    let claims = vec![(z, v)];
    let proof = open(&params, state, &claims, &mut channel(&sroot)).expect("open");
    let prove = t0.elapsed();
    let t1 = Instant::now();
    let mut vt = channel(&sroot);
    verify(&params, &commitment, &claims, &proof, &mut vt).expect("honest proof verifies");
    let verify_t = t1.elapsed();
    let bytes = encode_calldata(&params, &commitment, &claims, &proof);
    let decoded = decode_calldata(&params, &bytes).expect("decode");
    assert!(decoded.0 == commitment && decoded.1 == claims && decoded.2 == proof, "calldata round trip");
    assert!(check_calldata(&params, &sroot, &bytes));

    let off = offsets(&params, &bytes, claims.len());
    // Every Foundry tamper, refused on the host first. A flip of a limb's lowest bit keeps it
    // canonical, so these exercise the protocol checks rather than the encoding check.
    let mut tampers = Vec::new();
    let flip = |at: usize| {
        let mut b = bytes.clone();
        b[at] ^= 1;
        b
    };
    tampers.push(("claim value", flip(off.claim_value + 7)));
    if s.ood0 > 0 {
        tampers.push(("ood answer", flip(off.ood0 + 7)));
    }
    tampers.push(("sumcheck message", flip(off.sumcheck0 + 7)));
    if s.rounds.len() > 1 {
        tampers.push(("next root", flip(off.next_root0 + 31)));
    }
    tampers.push(("final polynomial", flip(off.final0 + 7)));
    tampers.push(("pow nonce", flip(off.nonce0 + 7)));
    tampers.push(("round-0 leaf value", flip(off.leaf0 + 7)));
    tampers.push(("merkle sibling", flip(off.sibling0 + 31)));
    tampers.push(("last-round leaf value", flip(off.leaf_last_round + 7)));
    if params.zk() {
        tampers.push(("mask claim", flip(off.mask_claim + 7)));
        tampers.push(("leaf salt", flip(off.salt0 + 31)));
        tampers.push(("leaf mask value", flip(off.mask_value0 + 7)));
        tampers.push(("tree nonce", flip(63)));
    }
    tampers.push(("truncated", bytes[..bytes.len() - 1].to_vec()));
    let mut long = bytes.clone();
    long.push(0);
    tampers.push(("trailing byte", long));
    for (what, b) in &tampers {
        assert!(!check_calldata(&params, &sroot, b), "{name}: tamper '{what}' accepted on the host");
    }
    let mut other = sroot;
    other[31] ^= 1;
    assert!(!check_calldata(&params, &other, &bytes), "{name}: wrong statements root accepted");
    let tamper_count = tampers.len() + 1;

    let mut keccak_calls = vt.hashes;
    let (mut queries, mut siblings) = (0usize, 0usize);
    let width = |i: usize| 1usize << s.rounds[i].fold_vars;
    for (i, rp) in proof.rounds.iter().enumerate() {
        let nq = if i == 0 { rp.opening.base.len() / width(i) } else { rp.opening.ext.len() / width(i) };
        queries += nq;
        siblings += rp.opening.siblings.len();
        keccak_calls += (2 * nq + rp.opening.siblings.len() - 1) as u64;
    }

    let vk = vk_digest(&params);
    let fields: Vec<u64> = vec![
        n as u64,
        profile.tier as u64,
        bytes.len() as u64,
        s.rounds.len() as u64,
        off.claim_value as u64,
        off.ood0 as u64,
        off.sumcheck0 as u64,
        off.next_root0 as u64,
        off.final0 as u64,
        off.nonce0 as u64,
        off.leaf0 as u64,
        off.sibling0 as u64,
        off.leaf_last_round as u64,
        keccak_calls,
        queries as u64,
        siblings as u64,
        off.mask_claim as u64,
        off.salt0 as u64,
        off.mask_value0 as u64,
    ];
    assert_eq!(fields.len(), META_FIELDS.len());
    std::fs::write(out_dir.join(format!("{name}.proof.bin")), &bytes).expect("write proof");
    std::fs::write(out_dir.join(format!("{name}.meta.bin")), abi_meta(&vk, &sroot, &fields)).expect("write meta");

    let lds: Vec<usize> = s.rounds.iter().map(|r| r.log_domain).collect();
    let folds: Vec<usize> = s.rounds.iter().map(|r| r.fold_vars).collect();
    let qs: Vec<usize> = s.rounds.iter().map(|r| r.queries).collect();
    let row = Row {
        name: name.clone(),
        tier: profile.tier,
        num_vars: n,
        rbr: s.rbr_bits,
        proof_bytes: bytes.len(),
        prove_ms: prove.as_secs_f64() * 1e3,
        verify_ms: verify_t.as_secs_f64() * 1e3,
        keccak_calls,
        queries,
        siblings,
        tampers: tamper_count,
        plan: format!("lds={lds:?} folds={folds:?} q={qs:?} ood0={} fv={}", s.ood0, s.final_vars),
    };
    // Lean schedule row: (name, vk, numVars, regimeTag, ood0, grind, finalVars, rounds (k, ld, q, oodNext)).
    let rounds: Vec<String> = s
        .rounds
        .iter()
        .map(|r| format!("({}, {}, {}, {})", r.fold_vars, r.log_domain, r.queries, r.ood_next))
        .collect();
    let lean = format!(
        "  {{ name := \"{}\", vk := 0x{}, numVars := {}, zk := {}, vars := {}, blindCells := {}, maskDim := {},\n    regimeTag := {}, ood0 := {}, grind := {}, finalVars := {}, finalDim := {},\n    rounds := [{}] }}",
        profile.name(),
        hex(&vk),
        n,
        s.config.zk,
        s.vars,
        s.blind_cells,
        s.mask_dim,
        s.config.regime.tag(),
        s.ood0,
        s.rounds[0].grind_bits,
        s.final_vars,
        s.final_dim,
        rounds.join(", ")
    );
    eprintln!(
        "{name}: {} B, prove {:.0} ms, verify {:.2} ms, rbr {:.2}, {} tampers refused",
        bytes.len(),
        row.prove_ms,
        row.verify_ms,
        row.rbr,
        tamper_count
    );
    (row, lean)
}

fn kat_lean(profiles: &[String]) -> String {
    let mut rng = XofRng::from_seed(keccak256(b"dsig-whir/evm/kats"));
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut c = Vec::new();
    for i in 0..8 {
        let mut x = rng.ext5();
        let mut y = rng.ext5();
        if i == 0 {
            // Every limb p - 1: the largest products and sums.
            x = Ext5([Fp::new(dsig_field::fp::P - 1); 5]);
            y = x;
        }
        let z = x * y;
        a.push(x);
        b.push(y);
        c.push(z);
    }
    let limbs = |v: &[Ext5]| -> String {
        v.iter().flat_map(|e| e.0.iter().map(|l| l.value().to_string())).collect::<Vec<_>>().join(", ")
    };
    // Channel known answers: start, absorb, draws.
    let mut t = KeccakChannel::evm();
    let h0 = t.state();
    t.absorb(b"dreggfi/statements", &[7u8; 32]);
    let h1 = t.state();
    let words: Vec<String> = (0..6).map(|_| t.draw_word().to_string()).collect();
    let mut out = String::new();
    writeln!(out, "-- SPDX-License-Identifier: AGPL-3.0-or-later").unwrap();
    writeln!(out, "/-! Generated by `cargo run --profile test -p dsig-whir --example evm_whir_fixtures`.").unwrap();
    writeln!(out, "Known answers and the EVM WHIR schedules (`dsig_whir::evm::EVM_PLANS`) for").unwrap();
    writeln!(out, "`Dreggference.Evm.WhirKeccakVerifier`. -/").unwrap();
    writeln!(out).unwrap();
    writeln!(out, "namespace Dreggference.Evm.WhirKeccak.Kat").unwrap();
    writeln!(out).unwrap();
    writeln!(out, "/-- One EVM schedule: rounds are `(fold, logDomain, queries, oodNext)`. -/").unwrap();
    writeln!(out, "structure Profile where").unwrap();
    writeln!(out, "  name : String\n  vk : Nat\n  numVars : Nat\n  zk : Bool\n  vars : Nat\n  blindCells : Nat\n  maskDim : Nat\n  regimeTag : Nat\n  ood0 : Nat\n  grind : Nat\n  finalVars : Nat\n  finalDim : Nat\n  rounds : List (Nat × Nat × Nat × Nat)").unwrap();
    writeln!(out).unwrap();
    writeln!(out, "def profiles : List Profile := [\n{}]", profiles.join(",\n")).unwrap();
    writeln!(out).unwrap();
    writeln!(out, "/-- `Ext5` products `c = a * b`, five limbs per element. -/").unwrap();
    writeln!(out, "def extA : List Nat := [{}]", limbs(&a)).unwrap();
    writeln!(out, "def extB : List Nat := [{}]", limbs(&b)).unwrap();
    writeln!(out, "def extC : List Nat := [{}]", limbs(&c)).unwrap();
    writeln!(out).unwrap();
    writeln!(out, "/-- `KeccakChannel::evm()` state, after `absorb(\"dreggfi/statements\", [7; 32])`, then six drawn words. -/").unwrap();
    writeln!(out, "def chanH0 : Nat := 0x{}", hex(&h0)).unwrap();
    writeln!(out, "def chanH1 : Nat := 0x{}", hex(&h1)).unwrap();
    writeln!(out, "def chanWords : List Nat := [{}]", words.join(", ")).unwrap();
    writeln!(out).unwrap();
    writeln!(out, "end Dreggference.Evm.WhirKeccak.Kat").unwrap();
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1).cloned());
    let only = arg("--only");
    let sroot = arg("--sroot").map(|h| <[u8; 32]>::try_from(unhex(&h).as_slice()).expect("32-byte root"));
    let tag = arg("--tag").unwrap_or_default();
    if let Some(dir) = arg("--out") {
        let dir = PathBuf::from(dir);
        std::fs::create_dir_all(&dir).expect("fixture dir");
        for profile in EvmProfile::all() {
            run(profile, None, "", &dir);
            for (_, tag, sroot) in BOUND.iter().filter(|b| b.0 == profile.name()) {
                run(profile, Some(unhex(sroot).try_into().expect("32-byte root")), tag, &dir);
            }
        }
        return;
    }
    let root = root_dir();
    let out_dir = root.join("dreggference/evm/test/fixtures/whir");
    std::fs::create_dir_all(&out_dir).expect("fixture dir");
    let mut rows = Vec::new();
    let mut lean_rows = Vec::new();
    for profile in EvmProfile::all() {
        let (row, lean) = if only.as_deref().is_none_or(|o| o == profile.name()) {
            let (r, l) = run(profile, sroot, &tag, &out_dir);
            (Some(r), l)
        } else {
            (None, String::new())
        };
        if let Some(r) = row {
            rows.push(r);
        }
        if !lean.is_empty() {
            lean_rows.push(lean);
        }
    }
    if only.is_none() && tag.is_empty() {
        std::fs::write(root.join("dreggference/lean/Dreggference/Evm/WhirKeccakKatData.lean"), kat_lean(&lean_rows))
            .expect("write lean kat data");
        let mut md = String::from(
            "| profile | tier | n | RBR bits | plan | proof B | prove ms | host verify ms | keccak calls | queries | siblings | tampers refused |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n",
        );
        for r in &rows {
            writeln!(
                md,
                "| {} | {} | {} | {:.2} | `{}` | {} | {:.0} | {:.2} | {} | {} | {} | {} |",
                r.name,
                r.tier.name(),
                r.num_vars,
                r.rbr,
                r.plan,
                r.proof_bytes,
                r.prove_ms,
                r.verify_ms,
                r.keccak_calls,
                r.queries,
                r.siblings,
                r.tampers
            )
            .unwrap();
        }
        std::fs::write(out_dir.join("SUMMARY.md"), md).expect("write summary");
    }
}
