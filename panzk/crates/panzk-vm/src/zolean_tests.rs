use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::{BinTarget, BinZkProfile};

use super::*;
use crate::sem_vm::SemOutcome;
use crate::zkhol::Builder as HolBuilder;
use crate::zklean::{DEFAULT_WIT, ZkLeanTables, hex};

const UPGRADE_WIT: &str = include_str!("../../panzk-zkvm/artifacts/zklean_upgrade.zlwit");
const FLOORREF_WIT: &str = include_str!("../../panzk-zkvm/artifacts/zklean_upgrade_floorref.zlwit");
const WEAK_WIT: &str = include_str!("../../panzk-zkvm/artifacts/zklean_upgrade_weak.zlwit");

fn seed(tag: u8) -> [u8; 32] {
    [tag; 32]
}

/// A fact in the empty context, `c` its type when `cls == 0`. [`ranked`] numbers it.
fn row(cls: u8, a: u32, b: u32, c: u32, rule: ZoleanFactRule) -> ZoleanFactStep {
    ZoleanFactStep {
        rank: 0,
        cls,
        n3_or_cut: 0,
        op_tag: 0,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: c,
        a_expr: a,
        b_expr: b,
        f3_lo: 0,
        f3_hi: 0,
        force_cut: false,
        rule,
    }
}

/// The same fact in the certified table whether or not another one uses it.
fn kept(mut f: ZoleanFactStep) -> ZoleanFactStep {
    f.force_cut = true;
    f
}

/// The same fact in the context at fact index `g`.
fn at(g: u32, mut f: ZoleanFactStep) -> ZoleanFactStep {
    f.g_ctx = g;
    f
}

fn ranked(mut facts: Vec<ZoleanFactStep>) -> Vec<ZoleanFactStep> {
    for (i, f) in facts.iter_mut().enumerate() {
        f.rank = i as u32 + 1;
    }
    facts
}

fn eq_rule(sub: u8, p1: usize, p2: Option<usize>) -> ZoleanFactRule {
    ZoleanFactRule::EqStruct { sub, p1: Some(p1), p2 }
}

fn cong_rule(sub: u8, prems: [Option<usize>; 3], e1: u32, e2: Option<u32>, lvls: [Option<u32>; 2]) -> ZoleanFactRule {
    ZoleanFactRule::CongSubstApp {
        sub,
        lift_on_inst_eq: false,
        p1: prems[0],
        p2: prems[1],
        p3: prems[2],
        e1,
        e2,
        e3: None,
        l1: lvls[0],
        l2: lvls[1],
    }
}

/// `⊢ Sort u : Sort (u + 1)` over the levels `u` and `su`.
fn ty_sort(a: u32, b: u32, u: u32, su: u32) -> ZoleanFactStep {
    row(1, a, b, 0, cong_rule(3, [None; 3], a, Some(b), [Some(u), Some(su)]))
}

/// `⊢ lit : nat`.
fn ty_lit(lit: u32, nat: u32) -> ZoleanFactStep {
    row(1, lit, nat, 0, cong_rule(5, [None; 3], lit, Some(nat), [None; 2]))
}

/// `⊢ e : ty` for an application of `f` to `x` whose codomain is closed.
fn ty_app(e: u32, ty: u32, f: usize, x: usize) -> ZoleanFactStep {
    row(1, e, ty, 0, cong_rule(6, [Some(f), Some(x), None], e, Some(ty), [None; 2]))
}

/// The two facts of `⊢ c : ty` for a constant: the citation, then its use. `at` is the index the
/// first one will have.
fn ty_const(at: usize, c: u32, ty: u32, decl_kind: ZoleanDeclKind, env_idx: usize, raw_hash: [u64; 4]) -> [ZoleanFactStep; 2] {
    [
        row(8, c, ty, 0, ZoleanFactRule::CiteEnv { sub: 0, decl_kind, env_idx, raw_hash, poly_prem: None }),
        row(1, c, ty, 0, eq_rule(6, at, None)),
    ]
}

/// The hash of an instantiated declaration type `h` under the universe list `ulst`.
fn inst_hash(ulst: [u64; 4], h: [u64; 4]) -> [u64; 4] {
    let [a, b, c, d] = ts12([ulst[0], ulst[1], ulst[2], ulst[3], h[0], h[1], h[2], h[3]]);
    ts12([0x5A4C_494E_5354_4231, 0, 0, 0, a, b, c, d])
}

/// The Lean module holding the book digests as literals. Lean refuses to build it unless each
/// literal is the digest of the book as the Lean sources define it now.
const LEAN_BOOK_PINS: &str = include_str!("../../../lean/PanZk/ZkLean/SemVmBookPins.lean");

/// The hex literal of `def <name> : String := "<hex>"` in [`LEAN_BOOK_PINS`].
fn lean_pinned_digest(name: &str) -> &'static str {
    let head = format!("def {name} : String := \"");
    let at = LEAN_BOOK_PINS
        .find(&head)
        .unwrap_or_else(|| panic!("{name} is not defined in SemVmBookPins.lean"));
    let rest = &LEAN_BOOK_PINS[at + head.len()..];
    let hex_len = rest.find('"').expect("closing quote");
    assert_eq!(hex_len, 96, "{name} is a 48-byte hex digest");
    &rest[..hex_len]
}

/// The embedded book bytes are the books the Lean source defines: the digest this crate computes
/// from the embedded bytes equals the literal Lean checked against its own definitions. The
/// emitters' digest files, written beside the bytes, have to agree too.
#[test]
fn zolean_book_digests_match_lean_emitter() {
    let mut emitted: BTreeMap<&str, String> = BTreeMap::new();
    let tactics = crate::reflective_tactics::REFLECTIVE_TACTICS_DIGEST_TXT;
    for line in ZOLEAN_BOOK_DIGESTS_TXT.lines().chain(tactics.lines()) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let (name, dg) = line.split_once(' ').expect("name digest pair");
        assert_eq!(dg.len(), 96, "48-byte hex digest");
        emitted.insert(name, dg.to_owned());
    }
    for (file, pin, digest) in [
        ("zklean_semvm.sembook", "zkLeanSemBookDigestHex", zklean_semvm_program().book_digest()),
        ("zkhol_semvm.sembook", "zkHolSemBookDigestHex", zkhol_semvm_program().book_digest()),
        (
            "reflective_tactics.sembook",
            "reflectiveTacticsSemBookDigestHex",
            crate::reflective_tactics::reflective_tactics_program().book_digest(),
        ),
    ] {
        assert_eq!(
            hex(digest),
            lean_pinned_digest(pin),
            "embedded {file} is not the book the Lean sources define ({pin})"
        );
        assert_eq!(hex(digest), emitted[file], "{file} disagrees with the digest its emitter wrote");
    }
}

#[test]
fn zolean_r4_takes_a_lane_a_row_and_r24_hashes_port_padding() {
    use crate::rv64im_gpt::{build_certified_mmap_zolean_env, build_certified_mmap_zolean_witness};

    let object = build_certified_mmap_zolean_env(&[1, 2, 3, 4, 5, 6, 7, 8]).unwrap();
    let mut witness = build_certified_mmap_zolean_witness(&object, [1; 4]).unwrap();
    assert_eq!(witness.exprs.len(), 10);
    let (exec, goal) = witness.execute(&object.env).unwrap();
    assert_eq!(goal, object.goal_hash);
    // Ten expressions and one level, whatever power of two is above them. One port is one node.
    assert_eq!((exec.activation_counts[4], exec.activation_counts[24]), (10 + 1, 1));
    assert_eq!(exec.activation_counts[6] + exec.activation_counts[7], 10);

    for salt in [[2; 4], [3; 4]] {
        witness.bus_ports.push(ZoleanBusWitness { salt, ..witness.bus_ports[0].clone() });
    }
    let (exec, goal) = witness.execute(&object.env).unwrap();
    assert_eq!(goal, object.goal_hash);
    // The fourth port leaf is empty but its hash still enters the public tree.
    assert_eq!((exec.activation_counts[4], exec.activation_counts[24]), (10 + 1, 7));
}

/// `N-1`: a `bvar` or `fvar` index is a full 64-bit word the prover picks. `R_6` used to bound
/// `index + 1`, so `bvar (2^64 - 1)` wrapped to range `0` and was certified as a closed term, and
/// `R_10`'s `liftLoose` leaf rule then rewrote it to `bvar 0` (`2^64 - 1 + 1 = 0`): the first two
/// steps of a zero-axiom derivation of any goal. Both rows must trap.
#[test]
fn n1_bvar_and_fvar_index_wraparound_traps_in_r6() {
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0)];
    let env = HolographicEnv::build(vec![]);
    // `⊢ Prop : Type` (`TySort`), a closed one-fact derivation that never mentions the extra rows.
    let ty_sort = ZoleanFactStep {
        rank: 1,
        cls: 1,
        n3_or_cut: 0,
        op_tag: 0,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: 0,
        a_expr: 0,
        b_expr: 1,
        f3_lo: 0,
        f3_hi: 0,
        force_cut: false,
        rule: ZoleanFactRule::CongSubstApp {
            sub: 3,
            lift_on_inst_eq: false,
            p1: None,
            p2: None,
            p3: None,
            e1: 0,
            e2: Some(1),
            e3: None,
            l1: Some(0),
            l2: Some(1),
        },
    };
    let run = |extra_exprs: &[ZoleanExprKind], extra_facts: Vec<ZoleanFactStep>| {
        let mut exprs = vec![ZoleanExprKind::Sort(0), ZoleanExprKind::Sort(1)];
        exprs.extend_from_slice(extra_exprs);
        let mut facts = vec![ty_sort.clone()];
        facts.extend(extra_facts);
        ZoleanWitness {
            levels: levels.clone(),
            exprs,
            facts,
            goal_fact_idx: 0,
            goal_expr_idx: 1,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        }
        .execute(&env)
        .map(|_| ())
    };
    // The largest indices with a valid summary are accepted, so the bounds are tight.
    assert_eq!(run(&[ZoleanExprKind::Bvar(65534)], Vec::new()), Ok(()));
    assert_eq!(run(&[ZoleanExprKind::Fvar(0xFFFF_FFFE)], Vec::new()), Ok(()));

    let rejected = |kind: ZoleanExprKind| {
        assert!(matches!(run(&[kind], Vec::new()), Err(ZoleanError::InvalidWitness(_))), "{kind:?}");

        // Bypass producer preflight to keep testing R_6 itself. A variable leaf has
        // no universe, environment or child references, so the bundle is unused.
        let row = encode_expr_node(kind, |_| unreachable!(), |_| unreachable!()).unwrap();
        let mut arena = ArenaBuilder::new();
        let item = arena.alloc_even_words(&[0, row.mword, row.d1, row.aux, 0, 0, 0, 0]);
        let exec = zklean_semvm_program().execute(6, item, 0, 1 << 20, [0; 4], arena.finish()).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Trap, "R_6 must refuse {kind:?}");
    };
    for i in [65535u64, 65536, 1 << 32, u64::MAX - 1, u64::MAX] {
        rejected(ZoleanExprKind::Bvar(i));
    }
    for x in [0xFFFF_FFFFu64, 1 << 32, u64::MAX] {
        rejected(ZoleanExprKind::Fvar(x));
    }

    // The second forgery step: `liftLoose 0 1 (bvar (2^64 - 1)) = bvar 0` by `R_10 sub = 8`.
    let lift_ghost = ZoleanFactStep {
        rank: 2,
        cls: 4,
        n3_or_cut: 0,
        op_tag: 1,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: 0,
        a_expr: 2,
        b_expr: 3,
        f3_lo: 1,
        f3_hi: 0,
        force_cut: true,
        rule: ZoleanFactRule::CongSubstApp {
            sub: 8,
            lift_on_inst_eq: false,
            p1: None,
            p2: None,
            p3: None,
            e1: 2,
            e2: Some(3),
            e3: None,
            l1: None,
            l2: None,
        },
    };
    assert!(matches!(
        run(&[ZoleanExprKind::Bvar(u64::MAX), ZoleanExprKind::Bvar(0)], vec![lift_ghost.clone()]),
        Err(ZoleanError::InvalidWitness(_))
    ));
    // The same rule on an honest index still runs: `liftLoose 0 1 (bvar 4) = bvar 5`.
    assert_eq!(
        run(&[ZoleanExprKind::Bvar(4), ZoleanExprKind::Bvar(5)], vec![lift_ghost]),
        Ok(()),
        "an honest liftLoose leaf step must still be accepted"
    );
}

#[test]
fn zolean_default_wit_proves_transparent_zk_and_wire_roundtrips_with_tamper_refusal() {
    let parsed = ZkLeanTables::parse(DEFAULT_WIT).expect("parse zklean_default.zlwit");
    assert_eq!(parsed.pub_io.len(), 608);
    let (env, wit) = ZoleanWitness::from_zlwit(&parsed, &BTreeSet::new()).expect("convert zlwit");

    // 1. Transparent `BinPcs` `.zolean`:
    let cert_plain =
        ZoleanCert::prove_zklean_binpcs(&env, &wit, BinTarget::Qrom128, seed(0x11)).expect("prove binpcs");
    let plain_bytes = cert_plain.to_bytes();
    let plain_dec = ZoleanCert::from_bytes(&plain_bytes).expect("decode plain .zolean");
    assert_eq!(plain_dec, cert_plain);
    let goal = wit.compute_goal_hash().expect("goal hash");
    plain_dec
        .verify_closed(&env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify plain .zolean");

    // 2. Hiding Zero-Knowledge `Zk` `.zolean` (`run_hidden` over 48B `EnvRoot` under `ZKU1`):
    let cert_zk =
        ZoleanCert::prove_zklean_zk(&env, &wit, BinZkProfile::Standard128, seed(0x22)).expect("prove zk");
    assert!(matches!(
        &cert_zk.proof,
        ZoleanProof::Zk(pf) if matches!(pf.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_))
    ));
    let zk_bytes = cert_zk.to_bytes();
    assert_eq!(zk_bytes.len() % 8, 0, "ZK .zolean wire encoding is whole 64-bit words");
    let zk_dec = ZoleanCert::from_bytes(&zk_bytes).expect("decode zk .zolean");
    assert_eq!(zk_dec, cert_zk);
    zk_dec
        .verify_closed(&env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify zk .zolean");

    // 3. Wire framing & Fable `T5` full 48-byte digest tamper refusal (including byte 47!):
    assert!(ZoleanCert::from_bytes(&zk_bytes[..zk_bytes.len() - 8]).is_none(), "truncated");
    let mut trailing = zk_bytes.clone();
    trailing.extend_from_slice(&[0u8; 8]);
    assert!(ZoleanCert::from_bytes(&trailing).is_none(), "trailing garbage");

    let mut bad_magic = zk_bytes.clone();
    bad_magic[0] ^= 1;
    assert!(ZoleanCert::from_bytes(&bad_magic).is_none(), "bad magic");

    let mut bad_book = zk_dec.clone();
    bad_book.book_digest[47] ^= 1;
    assert_eq!(
        bad_book.verify_closed(&env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128),
        Err(ZoleanError::BookDigestMismatch)
    );

    let mut bad_env = zk_dec.clone();
    bad_env.env_root[47] ^= 0x80; // Top bit of byte 47 (word 5) of `EnvRoot`!
    assert!(
        bad_env.verify_with_open_imports(BinZkProfile::Standard128, BinTarget::Qrom128).is_err(),
        "tampering byte 47 of 48B EnvRoot must fail verification (Fable T5)"
    );
    // The closed check refuses a certificate for another environment or goal before it looks at
    // the proof, whichever side the caller got the other value from.
    assert_eq!(
        zk_dec.verify_closed(&bad_env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128),
        Err(ZoleanError::StatementMismatch("env_root is not the expected environment (or theory) root")),
    );
    assert_eq!(
        bad_env.verify_closed(&env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128),
        Err(ZoleanError::StatementMismatch("env_root is not the expected environment (or theory) root")),
    );

    let mut bad_goal = zk_dec.clone();
    bad_goal.goal_expr_hash[47] ^= 1; // Byte 47 (word 5) of `goal_expr_hash`!
    assert!(
        bad_goal.verify_with_open_imports(BinZkProfile::Standard128, BinTarget::Qrom128).is_err(),
        "tampering byte 47 of 48B goal_expr_hash must fail verification (Fable T5)"
    );
    assert_eq!(
        zk_dec.verify_closed(&env.env_root, &bad_goal.goal_expr_hash, BinZkProfile::Standard128, BinTarget::Qrom128),
        Err(ZoleanError::StatementMismatch("goal_expr_hash is not the expected goal")),
    );
}

#[test]
fn zolean_std_axioms_accepted_sorry_refused_and_10k_opaque_subterm_is_o1() {
    // 1. Standard axiom whitelist (`propext`, `Classical.choice`, `Quot.sound`) vs `sorryAx`:
    assert_eq!(
        StdAxiomKind::from_lean_name("sorryAx", &[]),
        Err(ZoleanError::SorryAxiomRefused)
    );
    assert!(StdAxiomKind::from_lean_name("propext", &[10, 11]).is_ok());
    assert!(StdAxiomKind::from_lean_name("Classical.choice", &[12]).is_ok());
    assert!(StdAxiomKind::from_lean_name("Quot.sound", &[13, 14, 11]).is_ok());

    // 2. Lazy $O(1)$ 10,000-node opaque library subterm (`OpaqueSubterm`) + `StdAxiom`:
    // Simulate a 10,000-node closed library term `big_term` off-circuit and register ONLY its
    // 256-bit `exprHash` in `HolographicEnv` (`entryKind = 4`) + `Eq.refl` + `propext`:
    let mut big_h = ts12([DOM_EXPR_NODE, 3, 999, 0, 0, 0, 0, 0]);
    for step in 0..10_000u64 {
        let arg_h = ts12([DOM_EXPR_NODE, 8, step, 0, 0, 0, 0, 0]);
        let pair = ts12([
            big_h[0], big_h[1], big_h[2], big_h[3], arg_h[0], arg_h[1], arg_h[2], arg_h[3],
        ]);
        big_h = ts12([DOM_EXPR_NODE, 4, pair[0], pair[1], pair[2], pair[3], 0, 0]);
    }
    let opaque_summary = 10u64; // closed, no fvar, no lparam, bvarRange = 0

    // Goal: `PropextGoal` inhabited directly by `propext` (`StdAxiom` `const_id = 77`), while also
    // running `OpKeep` in $O(1)$ over the 10,000-node `OpaqueSubterm`!
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::ListNil];
    let exprs = vec![
        ZoleanExprKind::Sort(0), // E[0] = Prop
        ZoleanExprKind::OpaqueSubterm {
            has_fvar: false,
            has_lparam: false,
            is_ctor_nf: false,
            bvar_range: 0,
            fvb: 0,
            expr_hash: big_h,
            env_idx: 0,
        }, // E[1] = 10,000-node opaque library subterm ($O(1)$ leaf!)
        ZoleanExprKind::Const {
            const_id: 77, // `propext`
            ulst: 1,
            is_ctor_nf: false,
            ctor_env_idx: None,
        }, // E[2] = propext
        ZoleanExprKind::ForallE(0, 0), // E[3] = Prop -> Prop (closed type for test citation)
        // E[4] = `App(Lam(Prop, Bvar(0)), propext)` (not reduced here)
        ZoleanExprKind::Bvar(0),       // E[4]
        ZoleanExprKind::Lam(0, 4),     // E[5] = fun (h : Prop -> Prop) => h (over E[3] below)
        ZoleanExprKind::Lam(3, 4),     // E[6] = fun (h : Prop -> Prop) => h
        ZoleanExprKind::App(6, 2),     // E[7] = (fun h => h) propext
    ];
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 3,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels().unwrap();
    let ce = tmp.certify_exprs(&cl).unwrap();

    let env = HolographicEnv::build(vec![
        ZoleanEnvEntry::OpaqueSubterm {
            summary_lo32: opaque_summary,
            expr_hash: big_h,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 77,
            num_us: 0,
            decl_kind: ZoleanDeclKind::StdAxiom,
            raw_hash: ce[3].expr_hash,
        },
    ]);

    let mut facts = vec![
        // F[0]: `OpKeep` (`instAt 0 E[2] E[1] = E[1]`) in $O(1)$ on 10,000-node `E[1]`!
        kept(row(4, 1, 1, 2, cong_rule(7, [None; 3], 1, None, [None; 2]))),
    ];
    // F[1], F[2]: `[] ⊢ propext : E[3]`
    facts.extend(ty_const(1, 2, 3, ZoleanDeclKind::StdAxiom, 1, ce[3].expr_hash));
    let wit = ZoleanWitness {
        levels,
        exprs,
        facts: ranked(facts),
        goal_fact_idx: 2,
        goal_expr_idx: 3,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let (exec, _) = wit.execute(&env).expect("execute with 10k opaque subterm");
    // Only 8 expression rows ran despite the 10,000-node subterm!
    assert_eq!(
        exec.activation_counts[6] + exec.activation_counts[7],
        8,
        "10,000-node opaque subterm must take O(1) expression activations"
    );
    let cert = ZoleanCert::prove_zklean_zk(&env, &wit, BinZkProfile::Standard128, seed(0x33))
        .expect("prove zk");
    let goal = wit.compute_goal_hash().expect("goal hash");
    cert.verify_closed(&env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify zk");
}

#[test]
fn zolean_fable_t6_smooth_bucket_hides_rule_histograms() {
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::ListNil, ZoleanLevelKind::Succ(0)];
    let exprs = vec![
        ZoleanExprKind::Sort(0), // E[0] = Prop
        ZoleanExprKind::Const {
            const_id: 1,
            ulst: 1,
            is_ctor_nf: false,
            ctor_env_idx: None,
        }, // E[1] = c : Prop
        ZoleanExprKind::Sort(2), // E[2] = Type
    ];
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 0,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels().unwrap();
    let ce = tmp.certify_exprs(&cl).unwrap();
    let env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
        const_id: 1,
        num_us: 0,
        decl_kind: ZoleanDeclKind::Axiom,
        raw_hash: ce[0].expr_hash,
    }]);

    // Proof A: direct 2-step citation `CiteEnv -> TyAxUse`
    let wit_a = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: vec![
            ZoleanFactStep {
                rank: 1,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 1,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Axiom,
                    env_idx: 0,
                    raw_hash: ce[0].expr_hash,
                    poly_prem: None,
                },
            },
            ZoleanFactStep {
                rank: 2,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 1,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
            },
        ],
        goal_fact_idx: 1,
        goal_expr_idx: 0,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };

    // Proof B: the same goal through a conversion chain `Refl -> Symm -> Trans -> TyConv`.
    let wit_b = ZoleanWitness {
        levels,
        exprs,
        facts: ranked(vec![
            wit_a.facts[0].clone(),
            wit_a.facts[1].clone(),
            ty_sort(0, 2, 0, 2),
            kept(row(0, 0, 0, 2, eq_rule(0, 2, None))),
            row(0, 0, 0, 2, eq_rule(1, 3, None)),
            row(0, 0, 0, 2, eq_rule(2, 4, Some(3))),
            row(1, 1, 0, 0, eq_rule(3, 1, Some(5))),
        ]),
        goal_fact_idx: 6,
        goal_expr_idx: 0,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };

    let (exec_b, _) = wit_b.execute(&env).unwrap();
    let bucket = ZoleanSmoothBucket::for_execution(zklean_semvm_program(), &exec_b);

    let cert_a = ZoleanCert::prove_zklean_zk_oblivious(
        &env,
        &wit_a,
        bucket.clone(),
        BinZkProfile::Standard128,
        seed(0x41),
    )
    .expect("prove oblivious A");
    let cert_b = ZoleanCert::prove_zklean_zk_oblivious(
        &env,
        &wit_b,
        bucket,
        BinZkProfile::Standard128,
        seed(0x42),
    )
    .expect("prove oblivious B");

    let ZoleanProof::Zk(pf_a) = &cert_a.proof else { panic!("expected Zk") };
    let ZoleanProof::Zk(pf_b) = &cert_b.proof else { panic!("expected Zk") };
    assert!(matches!(pf_a.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_)));
    assert!(matches!(pf_b.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_)));
    assert_eq!(pf_a.trace_shape, pf_b.trace_shape, "smooth bucket hides region rule histograms");
    assert_eq!(cert_a.fuel_remaining, cert_b.fuel_remaining, "quantized fuel matches");
    assert_eq!(cert_a.goal_expr_hash, cert_b.goal_expr_hash);

    let dec_a = ZoleanCert::from_bytes(&cert_a.to_bytes()).expect("decode oblivious A");
    let dec_b = ZoleanCert::from_bytes(&cert_b.to_bytes()).expect("decode oblivious B");
    let goal_a = wit_a.compute_goal_hash().expect("goal hash A");
    let goal_b = wit_b.compute_goal_hash().expect("goal hash B");
    dec_a
        .verify_closed(&env.env_root, &goal_a, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify oblivious A");
    dec_b
        .verify_closed(&env.env_root, &goal_b, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify oblivious B");
}

#[test]
fn zolean_fable_t1_t2_adversarial_cyclic_derivations_and_ctx_spoof_rejected() {
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::ListNil];
    let exprs = vec![
        ZoleanExprKind::Sort(0), // E[0] = Prop
        ZoleanExprKind::Const {
            const_id: 404, // False
            ulst: 1,
            is_ctor_nf: false,
            ctor_env_idx: None,
        }, // E[1] = False
        ZoleanExprKind::Fvar(0), // E[2] = pf
    ];
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 0,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let prop_hash = tmp.certify_exprs(&tmp.certify_levels().unwrap()).unwrap()[0].expr_hash;
    let env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
        const_id: 404,
        num_us: 0,
        decl_kind: ZoleanDeclKind::Inductive,
        raw_hash: prop_hash,
    }]);

    // `False : Prop` and `False ≡ False : Prop`, both sound: only the ranks below are wrong.
    let [cite_false, false_prop] = ty_const(0, 1, 0, ZoleanDeclKind::Inductive, 0, prop_hash);
    let refl_false = kept(row(0, 1, 1, 0, eq_rule(0, 1, None)));

    // 1. Adversarial 2-cycle: `F[3] :- F[4]` and `F[4] :- F[3]`, both `pf : False` by `TyConv`.
    // Each needs the other's rank to be below its own.
    let cyc_a = kept(row(1, 2, 1, 0, eq_rule(3, 4, Some(2))));
    let cyc_b = kept(row(1, 2, 1, 0, eq_rule(3, 3, Some(2))));
    let cyclic_wit = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: ranked(vec![cite_false.clone(), false_prop.clone(), refl_false.clone(), cyc_a, cyc_b]),
        goal_fact_idx: 4,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    assert_eq!(
        cyclic_wit.execute(&env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "2-cycle A :- B, B :- A must trap on Fable T1 strict rank guard"
    );

    // 2. Adversarial self-loop `A :- A`:
    let self_loop = kept(row(1, 2, 1, 0, eq_rule(3, 3, Some(2))));
    let loop_wit = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: ranked(vec![cite_false, false_prop, refl_false, self_loop]),
        goal_fact_idx: 3,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    assert_eq!(
        loop_wit.execute(&env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "self-loop A :- A must trap on Fable T1 strict rank guard"
    );

    // 3. Adversarial `CloseEmptyCtx` spoofing (`x : False ⊢ x : False` closed against a DIFFERENT `CtxNil` row!):
    let spoof_ctx_wit = ZoleanWitness {
        levels,
        exprs,
        facts: vec![
            // F[0]: `CtxNil` (`cut_idx = 0`)
            ZoleanFactStep {
                rank: 1,
                cls: 2,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 0,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: true,
                rule: ZoleanFactRule::CtxNil,
            },
            // F[1]: `CtxDecl(x=0 : False :: F[0])` (`cut_idx = 1`)
            ZoleanFactStep {
                rank: 2,
                cls: 2,
                n3_or_cut: 1,
                op_tag: 0,
                g_ctx: 0,
                c_field: 0,
                a_expr: 1,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 1,
                force_cut: true,
                rule: ZoleanFactRule::CtxDecl { parent_fact: 0 },
            },
            // F[2]: `MemHere` in `F[1]` -> `(x=0 : False)`
            ZoleanFactStep {
                rank: 3,
                cls: 3,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: 1,
                c_field: 0,
                a_expr: 1,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 1,
                force_cut: false,
                rule: ZoleanFactRule::MemHere { ctx_fact: 1 },
            },
            // F[3]: `TyFVar` -> `F[1] ⊢ fvar 0 : False`
            ZoleanFactStep {
                rank: 4,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: 1,
                c_field: 0,
                a_expr: 2,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 4,
                    lift_on_inst_eq: false,
                    p1: Some(2),
                    p2: None,
                    p3: None,
                    e1: 2,
                    e2: None,
                    e3: None,
                    l1: None,
                    l2: None,
                },
            },
            // F[4]: FORGED `CloseEmptyCtx` trying to close `F[3]` (`g_ctx = F[1]`) using `F[0]` (`CtxNil`)!
            ZoleanFactStep {
                rank: 5,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 2,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 4, p1: Some(3), p2: Some(0) },
            },
        ],
        goal_fact_idx: 4,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    assert_eq!(
        spoof_ctx_wit.execute(&env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "spoofed CloseEmptyCtx across non-empty CtxDecl must trap"
    );
}

#[test]
fn zolean_nat_mul_r14_proves_64bit_mul_and_rejects_nat_sub_forgery() {
    // `NatConfig`: `nat_id = 1, zero_id = 2, succ_id = 3, add_id = 4, mul_id = 5`, and `sub_id = 99`!
    let nat_cfg = [1u64, 2, 3, 4, 5];
    let levels = vec![
        ZoleanLevelKind::Zero,                   // L[0] = 0
        ZoleanLevelKind::Succ(0),                // L[1] = 1
        ZoleanLevelKind::ListNil,                // L[2] = []
        ZoleanLevelKind::ListCons(0, 2),         // L[3] = [0] (non-empty universe list for forgery #1b)
    ];
    let exprs = vec![
        ZoleanExprKind::Sort(0), // E[0] = Prop
        ZoleanExprKind::Const { const_id: 1, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[1] = Nat
        ZoleanExprKind::Const { const_id: 4, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[2] = Nat.add
        ZoleanExprKind::Const { const_id: 5, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[3] = Nat.mul
        ZoleanExprKind::Const { const_id: 99, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[4] = Nat.sub (untrusted!)
        ZoleanExprKind::Const { const_id: 4, ulst: 3, is_ctor_nf: false, ctor_env_idx: None }, // E[5] = Nat.add.{0} (bad ulst!)
        ZoleanExprKind::LitNat(60_000),          // E[6]
        ZoleanExprKind::LitNat(70_000),          // E[7]
        ZoleanExprKind::LitNat(4_200_000_000),   // E[8] = 60,000 * 70,000
        ZoleanExprKind::App(3, 6),               // E[9] = Nat.mul 60000
        ZoleanExprKind::App(9, 7),               // E[10] = Nat.mul 60000 70000
        // Goal: `IsTrue (Nat.mul 60000 70000)` converted from `IsTrue 4200000000` via `R_14`!
        ZoleanExprKind::Const { const_id: 50, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[11] = P : Nat -> Prop
        ZoleanExprKind::Const { const_id: 51, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[12] = ax : P 4200000000
        ZoleanExprKind::App(11, 8),              // E[13] = P 4200000000
        ZoleanExprKind::App(11, 10),             // E[14] = P (Nat.mul 60000 70000)
        // Adversarial `Nat.sub 2 3 == 5` expressions:
        ZoleanExprKind::LitNat(2),               // E[15]
        ZoleanExprKind::LitNat(3),               // E[16]
        ZoleanExprKind::LitNat(5),               // E[17]
        ZoleanExprKind::App(4, 15),              // E[18] = Nat.sub 2
        ZoleanExprKind::App(18, 16),             // E[19] = Nat.sub 2 3
        ZoleanExprKind::App(11, 17),             // E[20] = P 5
        ZoleanExprKind::App(11, 19),             // E[21] = P (Nat.sub 2 3)
        // Adversarial `Nat.add.{0} 2 3 == 5` expressions:
        ZoleanExprKind::App(5, 15),              // E[22] = Nat.add.{0} 2
        ZoleanExprKind::App(22, 16),             // E[23] = Nat.add.{0} 2 3
        ZoleanExprKind::App(11, 23),             // E[24] = P (Nat.add.{0} 2 3)
        ZoleanExprKind::ForallE(1, 1),           // E[25] = Nat -> Nat
        ZoleanExprKind::ForallE(1, 25),          // E[26] = Nat -> Nat -> Nat
        ZoleanExprKind::ForallE(1, 0),           // E[27] = Nat -> Prop
        ZoleanExprKind::Const { const_id: 52, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[28] = ax5 : P 5
    ];
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 14,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels().unwrap();
    let ce = tmp.certify_exprs(&cl).unwrap();

    let env = HolographicEnv::build(vec![
        ZoleanEnvEntry::NatConfig {
            nat_id: 1,
            zero_id: 2,
            succ_id: 3,
            add_id: 4,
            mul_id: 5,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 51,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: ce[13].expr_hash,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 52,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: ce[20].expr_hash,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 5,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Defn,
            raw_hash: ce[26].expr_hash,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 50,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: ce[27].expr_hash,
        },
        // The heads of the two forgeries have the type of `Nat.add`, so nothing but the operator
        // check stands between them and `P 5`.
        ZoleanEnvEntry::DeclTyping {
            const_id: 99,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Defn,
            raw_hash: ce[26].expr_hash,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 4,
            num_us: 1,
            decl_kind: ZoleanDeclKind::Defn,
            raw_hash: inst_hash(cl[3].hash, ce[26].expr_hash),
        },
    ]);

    // `ax : P lit` moved to `P (op a b)` along `op a b ≡ lit : Nat` (`R_14`). `op` is
    // `(head, its environment entry, op a, op a b)`, `target` is `(ax, its entry, P lit, P (op a b))`.
    let transport = |is_mul: bool, op: (u32, usize, u32, u32), args: [u32; 2], lit: u32, target: (u32, usize, u32, u32)| {
        let entry_hash = |i: usize| match env.entries[i] {
            ZoleanEnvEntry::DeclTyping { raw_hash, .. } => raw_hash,
            _ => unreachable!("a typing entry"),
        };
        let mut facts = Vec::new();
        facts.extend(ty_const(0, op.0, 26, ZoleanDeclKind::Defn, op.1, entry_hash(op.1)));
        facts.extend([
            ty_lit(args[0], 1),                                  // F[2]
            ty_lit(args[1], 1),                                  // F[3]
            ty_app(op.2, 25, 1, 2),                              // F[4]: `op a : Nat -> Nat`
            ty_app(op.3, 1, 4, 3),                               // F[5]: `op a b : Nat`
            row(0, op.3, lit, 1, ZoleanFactRule::NatArith { is_mul, lhs_ty: Some(5) }), // F[6]
            row(0, lit, op.3, 1, eq_rule(1, 6, None)),           // F[7]
        ]);
        facts.extend(ty_const(8, 11, 27, ZoleanDeclKind::Axiom, 4, entry_hash(4)));
        facts.extend([
            row(0, 11, 11, 27, eq_rule(0, 9, None)),             // F[10]: `P ≡ P : Nat -> Prop`
            // F[11]: `P lit ≡ P (op a b) : Prop`
            row(0, target.2, target.3, 0, cong_rule(0, [Some(10), Some(7), None], target.2, Some(target.3), [None; 2])),
        ]);
        facts.extend(ty_const(12, target.0, target.2, ZoleanDeclKind::Axiom, target.1, entry_hash(target.1)));
        facts.push(row(1, target.0, target.3, 0, eq_rule(3, 13, Some(11)))); // F[14]
        ZoleanWitness {
            levels: levels.clone(),
            exprs: exprs.clone(),
            facts: ranked(facts),
            goal_fact_idx: 14,
            goal_expr_idx: target.3,
            bus_ports: Vec::new(),
            nat_env_idx: Some((0, nat_cfg)),
            reflect: None,
        }
    };

    // 1. Positive: `R_14: check_nat_mul` proves `Nat.mul 60000 70000 ≡ 4200000000`, transporting
    // `P 4200000000` to `P (Nat.mul 60000 70000)` in ZK!
    let good_wit = transport(true, (3, 3, 9, 10), [6, 7], 8, (12, 1, 13, 14));
    let cert_mul =
        ZoleanCert::prove_zklean_zk(&env, &good_wit, BinZkProfile::Standard128, seed(0x55))
            .expect("prove R_14 Nat.mul in ZK");
    assert!(matches!(
        &cert_mul.proof,
        ZoleanProof::Zk(pf) if matches!(pf.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_))
    ));
    let dec_mul = ZoleanCert::from_bytes(&cert_mul.to_bytes()).expect("roundtrip IntMul Uniform .zolean");
    let goal_mul = good_wit.compute_goal_hash().expect("goal hash");
    dec_mul
        .verify_closed(&env.env_root, &goal_mul, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify R_14 Nat.mul ZK .zolean");

    // 2. Adversarial Falsifier #1 (`Nat.sub 2 3 == 5` disguised as `is_mul = false` in `R_14`):
    let sub_forge_wit = transport(false, (4, 5, 18, 19), [15, 16], 17, (28, 2, 20, 21));
    assert_eq!(
        sub_forge_wit.execute(&env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_14 must trap when operator head is Nat.sub (99) instead of authenticated Nat.add (4)"
    );

    // 3. Adversarial Falsifier #1b (`Nat.add.{0} 2 3 == 5` with non-empty universe list):
    let bad_ulst_wit = transport(false, (5, 6, 22, 23), [15, 16], 17, (28, 2, 20, 24));
    assert_eq!(
        bad_ulst_wit.execute(&env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_14 must trap when Nat.add carries non-empty universe level list"
    );
}

#[test]
fn zolean_live_composition_1_multi_zkp_modus_ponens_linking_and_adversarial_forgeries() {
    // Shared environment with propositions `P` (`id=10`), `Q` (`id=11`), `R_false` (`id=12`),
    // private axiom/theorem `ax_imp : P -> Q` (`id=20`) known only to Party 1, and
    // private axiom/theorem `ax_p : P` (`id=21`) known only to Party 2!
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::ListNil];
    let shared_exprs = vec![
        ZoleanExprKind::Sort(0),                                                                 // E[0] = Prop
        ZoleanExprKind::Const { const_id: 10, ulst: 1, is_ctor_nf: false, ctor_env_idx: None }, // E[1] = P
        ZoleanExprKind::Const { const_id: 11, ulst: 1, is_ctor_nf: false, ctor_env_idx: None }, // E[2] = Q
        ZoleanExprKind::ForallE(1, 2),                                                           // E[3] = P -> Q
        ZoleanExprKind::Const { const_id: 12, ulst: 1, is_ctor_nf: false, ctor_env_idx: None }, // E[4] = FalseProp
    ];
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: shared_exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 2,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels().unwrap();
    let ce = tmp.certify_exprs(&cl).unwrap();

    let env = HolographicEnv::build(vec![
        ZoleanEnvEntry::DeclTyping {
            const_id: 20,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: ce[3].expr_hash, // `P -> Q`
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 21,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: ce[1].expr_hash, // `P`
        },
    ]);

    let salt_imp = [0xA11C_E001, 0xA11C_E002, 0xA11C_E003, 0xA11C_E004];
    let salt_hyp = [0xB0B0_0001, 0xB0B0_0002, 0xB0B0_0003, 0xB0B0_0004];

    // Party 1 proves `⊢ P -> Q` in hiding ZK (`prove_zklean_zk`), exporting `P -> Q` on `DRGLINK/BUS/v1`:
    let mut e1 = shared_exprs.clone();
    let pf_imp_idx = e1.len() as u32;
    e1.push(ZoleanExprKind::Const { const_id: 20, ulst: 1, is_ctor_nf: false, ctor_env_idx: None });
    let wit_party1 = ZoleanWitness {
        levels: levels.clone(),
        exprs: e1,
        facts: vec![
            ZoleanFactStep {
                rank: 1,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: pf_imp_idx,
                b_expr: 3,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Axiom,
                    env_idx: 0,
                    raw_hash: ce[3].expr_hash,
                    poly_prem: None,
                },
            },
            ZoleanFactStep {
                rank: 2,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: pf_imp_idx,
                b_expr: 3,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
            },
        ],
        goal_fact_idx: 1,
        goal_expr_idx: 3,
        bus_ports: vec![ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: ce[3].expr_hash,
            salt: salt_imp,
        }],
        nat_env_idx: None,
        reflect: None,
    };

    // Party 2 proves `⊢ P` in hiding ZK (`prove_zklean_zk`), exporting `P` on `DRGLINK/BUS/v1`:
    let mut e2 = shared_exprs.clone();
    let pf_p_idx = e2.len() as u32;
    e2.push(ZoleanExprKind::Const { const_id: 21, ulst: 1, is_ctor_nf: false, ctor_env_idx: None });
    let wit_party2 = ZoleanWitness {
        levels: levels.clone(),
        exprs: e2,
        facts: vec![
            ZoleanFactStep {
                rank: 1,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: pf_p_idx,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Axiom,
                    env_idx: 1,
                    raw_hash: ce[1].expr_hash,
                    poly_prem: None,
                },
            },
            ZoleanFactStep {
                rank: 2,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: pf_p_idx,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
            },
        ],
        goal_fact_idx: 1,
        goal_expr_idx: 1,
        bus_ports: vec![ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: ce[1].expr_hash,
            salt: salt_hyp,
        }],
        nat_env_idx: None,
        reflect: None,
    };

    // Linker proves `⊢ Q` in hiding ZK knowing ONLY `(P, Q, salt_imp, salt_hyp)` — ZERO private proof witnesses!
    let wit_linker = build_modus_ponens_linker_witness(
        levels,
        shared_exprs,
        1,
        2,
        salt_imp,
        salt_hyp,
    )
    .expect("build linker witness");

    let cert_imp = ZoleanCert::from_bytes(
        &ZoleanCert::prove_zklean_zk(&env, &wit_party1, BinZkProfile::Standard128, seed(0x61))
            .expect("prove party 1")
            .to_bytes(),
    )
    .expect("decode cert_imp");
    let cert_hyp = ZoleanCert::from_bytes(
        &ZoleanCert::prove_zklean_zk(&env, &wit_party2, BinZkProfile::Standard128, seed(0x62))
            .expect("prove party 2")
            .to_bytes(),
    )
    .expect("decode cert_hyp");
    let cert_q = ZoleanCert::from_bytes(
        &ZoleanCert::prove_zklean_zk(&env, &wit_linker, BinZkProfile::Standard128, seed(0x63))
            .expect("prove linker")
            .to_bytes(),
    )
    .expect("decode cert_q");

    let q_hash = expr_hash_to_digest48(ce[2].expr_hash);
    verify_linked_modus_ponens_chain(
        &cert_imp,
        &cert_hyp,
        &cert_q,
        &env.env_root,
        &q_hash,
        BinZkProfile::Standard128,
        BinTarget::Qrom128,
    )
    .expect("verify linked ModusPonens ZKP chain");
    // The same three certificates are not a proof of any other goal, nor in any other environment.
    assert_eq!(
        verify_linked_modus_ponens_chain(
            &cert_imp,
            &cert_hyp,
            &cert_q,
            &env.env_root,
            &expr_hash_to_digest48(ce[4].expr_hash),
            BinZkProfile::Standard128,
            BinTarget::Qrom128,
        ),
        Err(ZoleanError::StatementMismatch("linked goal certificate does not prove the expected goal")),
    );
    let mut other_env = env.env_root;
    other_env[0] ^= 1;
    assert_eq!(
        verify_linked_modus_ponens_chain(
            &cert_imp,
            &cert_hyp,
            &cert_q,
            &other_env,
            &q_hash,
            BinZkProfile::Standard128,
            BinTarget::Qrom128,
        ),
        Err(ZoleanError::StatementMismatch("linked goal certificate is not in the expected environment")),
    );

    // Negative 1: Dishonest Party 2 proves `⊢ P` while attempting to export `FalseProp` (`E[4]`) on its `Export` bus port!
    let mut dishonest_export = wit_party2.clone();
    dishonest_export.bus_ports[0].payload_words = ce[4].expr_hash;
    assert_eq!(
        dishonest_export.execute(&env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_3 bus_port_chain must trap if Export payload differs from proved goal_expr_hash"
    );

    // Negative 2: Mismatched salt / proposition commitment rejected by chain verifier:
    let mut bad_hyp = cert_hyp.clone();
    bad_hyp.bus_port_commits[0].commit[47] ^= 1;
    assert!(
        verify_linked_modus_ponens_chain(
            &cert_imp,
            &bad_hyp,
            &cert_q,
            &env.env_root,
            &q_hash,
            BinZkProfile::Standard128,
            BinTarget::Qrom128,
        )
        .is_err(),
        "mismatched 48B DRGLINK/BUS/v1 commitment must be rejected"
    );

    // Negative 3: Tampering byte 47 of `cert_q.bus_port_commits[0].commit` AND `cert_imp` together
    // so the outer link equality passes still FAILS `sem_vm` ZK verification (Fable `T5`!):
    let mut forged_imp = cert_imp;
    let mut forged_q = cert_q;
    forged_imp.bus_port_commits[0].commit[47] ^= 1;
    forged_q.bus_port_commits[0].commit[47] ^= 1;
    assert!(
        verify_linked_modus_ponens_chain(
            &forged_imp,
            &cert_hyp,
            &forged_q,
            &env.env_root,
            &q_hash,
            BinZkProfile::Standard128,
            BinTarget::Qrom128,
        )
        .is_err(),
        "forged byte 47 of bus_port_commit must fail in-circuit settled_root verification"
    );
}

#[test]
fn zolean_live_composition_2_upgrade_floor_reflection_and_fable_t3_adversarial_rejections() {
    let ctors = upgrade_ctor_set();
    let parsed_new = ZkLeanTables::parse(UPGRADE_WIT).expect("parse zklean_upgrade.zlwit");
    assert_eq!(parsed_new.pub_io.len(), 9_107, "legacy SlabEmit required 9,107 pubIo words");
    let (env_new, mut wit_new) =
        ZoleanWitness::from_zlwit(&parsed_new, &ctors).expect("convert newCode zlwit");

    let parsed_floor =
        ZkLeanTables::parse(FLOORREF_WIT).expect("parse zklean_upgrade_floorref.zlwit");
    let (env_floor, mut wit_floor) =
        ZoleanWitness::from_zlwit(&parsed_floor, &ctors).expect("convert floorCode zlwit");

    // 1. The command asks for the optimized form of `FLOOR_CODE`: its iterated spend a batched one, an expired tab
    // refused, which is `NEW_CODE`. The header names the statement about that code, and `R_15` checks that the goal is it.
    let opt_cmd = UpgradeCode::FLOOR_CODE.pack_cmd(true);
    assert_eq!(UpgradeCode::from_cmd_effective(opt_cmd), Some(UpgradeCode::NEW_CODE));
    attach_upgrade_reflection(&mut wit_new, opt_cmd, UPGRADE_FLOOR_HEAD_ID)
        .expect("attach upgrade reflection");

    let cert_new =
        ZoleanCert::prove_zklean_zk(&env_new, &wit_new, BinZkProfile::Standard128, seed(0x71))
            .expect("prove reflected UpgradeFloor newCode in hiding ZK");
    let cert_new = ZoleanCert::from_bytes(&cert_new.to_bytes()).expect("roundtrip reflected .zolean");

    let goal = Reflection::of_goal(&wit_new).unwrap();
    assert_eq!(goal, UpgradeCode::NEW_CODE.statement(UPGRADE_FLOOR_HEAD_ID), "the receiver writes the header from the code");
    assert_eq!(goal.goal_hash(), wit_new.compute_goal_hash().unwrap());
    let gate = UpgradeFloorGate {
        expected_env_root: env_new.env_root,
        floor_head_id: UPGRADE_FLOOR_HEAD_ID,
    };

    // Execute the live tab's upgraded `SpendBatch` step gated on the verified `.zolean`!
    let init_tab = TabState { expired: false, budget: 100 };
    let (installed, post_spend) = gate
        .verify_and_execute_step(
            &cert_new,
            BinZkProfile::Standard128,
            BinTarget::Qrom128,
            init_tab,
            TabCall::SpendN(40),
        )
        .expect("verify .zolean and execute SpendN(40)");
    assert_eq!(installed, UpgradeCode::NEW_CODE);
    assert_eq!(post_spend, TabState { expired: false, budget: 60 });

    // `NEW_CODE` leaves an expired tab as it is:
    let expired_tab = TabState { expired: true, budget: 60 };
    let (_, post_expired) = gate
        .verify_and_execute_step(
            &cert_new,
            BinZkProfile::Standard128,
            BinTarget::Qrom128,
            expired_tab,
            TabCall::Spend,
        )
        .expect("verify .zolean on expired check");
    assert_eq!(post_expired, expired_tab);

    // The floor's own code, named without the optimization, is reflected by its own proof:
    attach_upgrade_reflection(
        &mut wit_floor,
        UpgradeCode::FLOOR_CODE.pack_cmd(false),
        UPGRADE_FLOOR_HEAD_ID,
    )
    .unwrap();
    assert!(wit_floor.execute(&env_floor).is_ok(), "raw floorCode reflection succeeds");

    // 2. Negative: `DEAD_CODE` (refuses all calls -> fails `Live`) is rejected in `R_15` AND by `UpgradeFloorGate`!
    let mut dead_try = wit_new.clone();
    attach_upgrade_reflection(
        &mut dead_try,
        UpgradeCode::DEAD_CODE.pack_cmd(false),
        UPGRADE_FLOOR_HEAD_ID,
    )
    .unwrap();
    assert_eq!(
        dead_try.execute(&env_new).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "DEAD_CODE reflection against newCode proof must trap in R_15"
    );
    let mut renamed = cert_new.clone();
    renamed.goal_expr_hash = UpgradeCode::DEAD_CODE.statement(UPGRADE_FLOOR_HEAD_ID).goal_hash();
    assert!(
        gate.verify_and_install(&renamed, BinZkProfile::Standard128, BinTarget::Qrom128).is_err(),
        "a proof about newCode does not install DEAD_CODE"
    );
    renamed.goal_expr_hash[0] ^= 1;
    assert_eq!(
        gate.verify_and_install(&renamed, BinZkProfile::Standard128, BinTarget::Qrom128),
        Err(ZoleanError::UpgradeRefused("the goal is FloorStatement of no code")),
    );
    let mut relabelled = cert_new.clone();
    relabelled.entry_mode = ZoleanEntryMode::Theorem;
    assert_eq!(
        gate.verify_and_install(&relabelled, BinZkProfile::Standard128, BinTarget::Qrom128),
        Err(ZoleanError::StatementMismatch("the certificate does not reflect its goal")),
    );

    // 3. Negative: `BAD_CODE` (settles expired tabs!) — EVEN WITH a genuine Lean proof of
    // `WeakFloorStatement BAD_CODE` (`zklean_upgrade_weak.zlwit`, `head = 54`) — traps in `R_15` when
    // checked against `UPGRADE_FLOOR_HEAD_ID = 53`!
    let parsed_weak = ZkLeanTables::parse(WEAK_WIT).expect("parse zklean_upgrade_weak.zlwit");
    let (env_weak, mut wit_bad) =
        ZoleanWitness::from_zlwit(&parsed_weak, &ctors).expect("convert weak zlwit");
    attach_upgrade_reflection(
        &mut wit_bad,
        UpgradeCode::BAD_CODE.pack_cmd(false),
        UPGRADE_FLOOR_HEAD_ID,
    )
    .unwrap();
    assert_eq!(
        wit_bad.execute(&env_weak).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "BAD_CODE with WeakFloorStatement (54) must trap when R_15 enforces FloorStatement (53)"
    );

    // 4. Negative Fable `T3`: `Defn` constant spoofing `is_ctor_nf = true` without `ConstKind.ctor` in `EnvRoot`!
    let spoof_ctor_env = env_new.clone();
    // Corrupt `Code.mk`'s `EnvRoot` entry from `Ctor` to `Defn` so `EnvRoot` changes, or keep `env_new`
    // and point `ctor_env_idx` at a `Defn` entry:
    let defn_ei = spoof_ctor_env
        .entries
        .iter()
        .position(|e| matches!(e, ZoleanEnvEntry::DeclDelta { .. }))
        .expect("has delta entry");
    let mut spoof_wit = wit_new;
    for ek in &mut spoof_wit.exprs {
        if let ZoleanExprKind::Const { const_id, is_ctor_nf: true, ctor_env_idx, .. } = ek {
            if *const_id == UPGRADE_CODE_MK_ID {
                *ctor_env_idx = Some(defn_ei);
                break;
            }
        }
    }
    assert_eq!(
        spoof_wit.execute(&env_new).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "Fable T3: non-Ctor constant spoofing is_ctor_nf=true must trap in R_6 EnvRoot check"
    );
}

/// The id of the statement former of [`stated`], a constant that is no constructor.
const FORMER: u64 = 50;
/// A constant that [`stated`]'s environment defines as constructor 1 applied to constructor 2.
const DEFINED: u64 = 51;

/// An environment of twelve constructors `1 ..= 12`, a definition and a theorem of the goal `head a_1 ... a_n`, and the
/// witness that cites the theorem. `goal` writes the head and the arguments; expression `i` is constructor `i + 1`.
fn stated(goal: impl FnOnce(&mut Vec<ZoleanExprKind>) -> (u32, Vec<u32>)) -> (HolographicEnv, ZoleanWitness) {
    const THEOREM: u64 = 60;
    let constant = |const_id| ZoleanExprKind::Const { const_id, ulst: 0, is_ctor_nf: false, ctor_env_idx: None };
    let mut exprs: Vec<_> = (0..12)
        .map(|i| ZoleanExprKind::Const { const_id: i + 1, ulst: 0, is_ctor_nf: true, ctor_env_idx: Some(i as usize) })
        .collect();
    let (head, args) = goal(&mut exprs);
    let push = |exprs: &mut Vec<_>, e| {
        exprs.push(e);
        exprs.len() as u32 - 1
    };
    let goal_expr_idx = args.into_iter().fold(head, |f, a| push(&mut exprs, ZoleanExprKind::App(f, a)));
    let proof = push(&mut exprs, constant(THEOREM));
    let mut wit = ZoleanWitness {
        levels: vec![ZoleanLevelKind::ListNil, ZoleanLevelKind::Zero, ZoleanLevelKind::ListCons(1, 0)],
        exprs,
        facts: Vec::new(),
        goal_fact_idx: 1,
        goal_expr_idx,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let goal_hash = wit.certify_exprs(&wit.certify_levels().unwrap()).unwrap()[goal_expr_idx as usize].expr_hash;
    let typed = |const_id, decl_kind, raw_hash| ZoleanEnvEntry::DeclTyping { const_id, num_us: 0, decl_kind, raw_hash };
    let mut entries: Vec<_> = (1..=12).map(|id| typed(id, ZoleanDeclKind::Ctor, [id, 0, 0, 0])).collect();
    let value = expr_app_hash(expr_const_hash(1, true), expr_const_hash(2, true), true);
    entries.push(ZoleanEnvEntry::DeclDelta { const_id: DEFINED, num_us: 0, raw_hash: value });
    entries.push(typed(THEOREM, ZoleanDeclKind::Defn, goal_hash));
    wit.facts = ranked(ty_const(0, proof, goal_expr_idx, ZoleanDeclKind::Defn, 13, goal_hash).into());
    (HolographicEnv::build(entries), wit)
}

/// The goal `FORMER args` of expressions that are there already.
fn former_of(args: &[u32]) -> impl FnOnce(&mut Vec<ZoleanExprKind>) -> (u32, Vec<u32>) {
    let args = args.to_vec();
    |exprs| {
        exprs.push(ZoleanExprKind::Const { const_id: FORMER, ulst: 0, is_ctor_nf: false, ctor_env_idx: None });
        (exprs.len() as u32 - 1, args)
    }
}

/// `wit` proves its goal, and the run that also reflects it as `goal` traps: so it is `R_15` that refuses.
fn refused_by_reflection(env: &HolographicEnv, wit: &ZoleanWitness, goal: Reflection, what: &str) {
    let plain = ZoleanWitness { reflect: None, ..wit.clone() };
    assert!(plain.execute(env).is_ok(), "{what}: the root accepts the certificate");
    let reflected = ZoleanWitness { reflect: Some(goal), ..wit.clone() };
    assert_eq!(reflected.execute(env).err(), Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)), "{what}");
}

/// A goal of one to twelve arguments is reflected, and one certificate in hiding form is taken for the goal the receiver
/// names and for no other.
#[test]
fn reflect_goal_takes_up_to_twelve_arguments() {
    let digests = |n: u64| Reflection { former: FORMER, args: (1..=n).map(|id| expr_const_hash(id, true)).collect() };
    for n in 1..=12u32 {
        let (env, mut wit) = stated(former_of(&(0..n).collect::<Vec<_>>()));
        let goal = Reflection::of_goal(&wit).unwrap();
        assert_eq!(goal, digests(u64::from(n)));
        assert_eq!(goal.goal_hash(), wit.compute_goal_hash().unwrap());
        wit.reflect = Some(goal);
        let (exec, _) = wit.execute(&env).unwrap();
        assert_eq!((exec.activation_counts[15], exec.activation_counts[0]), (1, 1), "{n} arguments");
    }
    let (env, mut wit) = stated(former_of(&[0; 12]));
    wit.reflect = Some(Reflection { former: FORMER, args: vec![expr_const_hash(1, true); 13] });
    assert!(matches!(wit.execute(&env), Err(ZoleanError::InvalidWitness(_))), "a header has room for twelve");

    let (env, mut wit) = stated(former_of(&[0, 1, 2]));
    let goal = Reflection::of_goal(&wit).unwrap();
    wit.reflect = Some(goal.clone());
    let (profile, target) = (BinZkProfile::Everyday80, BinTarget::Qrom128);
    let cert = ZoleanCert::prove_zklean_zk(&env, &wit, profile, seed(0x15)).unwrap();
    let cert = ZoleanCert::from_bytes(&cert.to_bytes()).unwrap();
    let verify = |goal: &Reflection| cert.verify_reflected(&env.env_root, goal, profile, target);
    assert_eq!(verify(&goal), Ok(()));
    let other = Err(ZoleanError::StatementMismatch("goal_expr_hash is not the expected goal"));
    for i in 0..3 {
        let mut g = goal.clone();
        g.args[i][3] ^= 1;
        assert_eq!(verify(&g), other, "another hash for argument {i}");
    }
    assert_eq!(verify(&Reflection { former: FORMER + 1, ..goal.clone() }), other, "another former");
    assert_eq!(verify(&digests(2)), other, "an argument less");
    assert_eq!(verify(&digests(4)), other, "an argument more");

    wit.reflect = None;
    let mut plain = ZoleanCert::prove_zklean_zk(&env, &wit, profile, seed(0x16)).unwrap();
    assert_eq!(plain.verify_closed(&env.env_root, &goal.goal_hash(), profile, target), Ok(()));
    let unreflected = Err(ZoleanError::StatementMismatch("the certificate does not reflect its goal"));
    assert_eq!(plain.verify_reflected(&env.env_root, &goal, profile, target), unreflected);
    plain.entry_mode = ZoleanEntryMode::Reflected;
    plain.entry_arg0 = 10;
    assert!(
        matches!(plain.verify_reflected(&env.env_root, &goal, profile, target), Err(ZoleanError::SemVm(_))),
        "a certificate that ran the root alone, relabelled"
    );
}

/// The header names the very hash of the argument, and still the run traps: the argument has something to compute in it.
#[test]
fn reflect_goal_refuses_an_argument_that_is_not_a_constructor_normal_form() {
    let id = |exprs: &mut Vec<ZoleanExprKind>| {
        exprs.extend([ZoleanExprKind::Bvar(0), ZoleanExprKind::Lam(0, exprs.len() as u32)]);
        exprs.len() as u32 - 1
    };
    let push = |exprs: &mut Vec<ZoleanExprKind>, e| {
        exprs.push(e);
        exprs.len() as u32 - 1
    };
    let bad: [(&str, &dyn Fn(&mut Vec<ZoleanExprKind>) -> u32); 5] = [
        ("a beta redex", &|es| {
            let f = id(es);
            push(es, ZoleanExprKind::App(f, 1))
        }),
        ("a redex under a constructor", &|es| {
            let f = id(es);
            let r = push(es, ZoleanExprKind::App(f, 1));
            push(es, ZoleanExprKind::App(0, r))
        }),
        ("a constant defined as a constructor term", &|es| {
            push(es, ZoleanExprKind::Const { const_id: DEFINED, ulst: 0, is_ctor_nf: false, ctor_env_idx: None })
        }),
        ("a function", &id),
        ("a numeral of the kernel", &|es| push(es, ZoleanExprKind::LitNat(5))),
    ];
    for (what, arg) in bad {
        for at in 0..3 {
            let (env, wit) = stated(|es| {
                let mut args = vec![0, 1, 2];
                args[at] = arg(es);
                former_of(&args)(es)
            });
            refused_by_reflection(&env, &wit, Reflection::of_goal(&wit).unwrap(), &format!("{what} as argument {at}"));
        }
    }
    // What the defined constant stands for is taken.
    let (env, mut wit) = stated(|es| {
        let value = push(es, ZoleanExprKind::App(0, 1));
        former_of(&[value, 1, 2])(es)
    });
    wit.reflect = Some(Reflection::of_goal(&wit).unwrap());
    assert!(wit.execute(&env).is_ok());
}

/// The goal is a certified statement about constructor normal forms, and the header names another one.
#[test]
fn reflect_goal_refuses_a_header_that_names_another_goal() {
    let (env, wit) = stated(former_of(&[0, 1, 2]));
    let goal = Reflection::of_goal(&wit).unwrap();
    let accepted = ZoleanWitness { reflect: Some(goal.clone()), ..wit.clone() };
    assert!(accepted.execute(&env).is_ok());
    for i in 0..3 {
        for word in 0..4 {
            let mut g = goal.clone();
            g.args[i][word] ^= 1 << 40;
            refused_by_reflection(&env, &wit, g, &format!("another hash for argument {i}, word {word}"));
        }
    }
    let mut swapped = goal.clone();
    swapped.args.swap(0, 2);
    refused_by_reflection(&env, &wit, swapped, "the arguments in another order");
    refused_by_reflection(&env, &wit, Reflection { former: FORMER + 1, ..goal.clone() }, "another former");
    let of = |args: &[[u64; 4]]| Reflection { former: FORMER, args: args.to_vec() };
    refused_by_reflection(&env, &wit, of(&goal.args[1..]), "an argument less, the head still an application");
    refused_by_reflection(&env, &wit, of(&goal.args[..2]), "an argument less at the end");
    refused_by_reflection(&env, &wit, of(&[&goal.args[..1], &goal.args].concat()), "an argument more");
    refused_by_reflection(&env, &wit, of(&[]), "no argument");
    // The former at a universe level is not the former.
    let (env, wit) = stated(|es| {
        es.push(ZoleanExprKind::Const { const_id: FORMER, ulst: 2, is_ctor_nf: false, ctor_env_idx: None });
        (es.len() as u32 - 1, vec![0, 1, 2])
    });
    refused_by_reflection(&env, &wit, Reflection::of_goal(&wit).unwrap(), "the former at a universe level");
}

#[test]
fn zkhol_semvm_proves_rule_hiding_hol_dag_and_rejects_coordinator_forgeries() {
    // Build a multi-rule HOL proof DAG via `zkhol::Builder` exercising:
    // `R_AXIOM`, `R_INST`, `R_SUBST`, `R_ASSUME`, `R_REFL`, `R_TRANS`, `R_APP`, `R_ABS`, `R_BETA`, `R_DEDUCT`, `R_EQMP`!
    let mut b = HolBuilder::new();
    let a_ty = b.ty_var("A");
    let bool_ty = b.bool_ty();
    let x_name = b.name(&["x"]);
    let p_name = b.name(&["p"]);
    // Axiom 0: `[] |- (x = x)` schematic over `A` and free var `x : A`
    let x_a = b.fvar(x_name, a_ty);
    let ax_eq = b.eq(x_a, x_a);
    let ax_id = b.axiom(&[], ax_eq);
    let ax_step = b.use_axiom(ax_id);
    // `R_INST`: instantiate type variable `"A" := bool`
    let inst_step = b.inst_type(ax_step, &[("A", bool_ty)]);
    // `R_SUBST`: substitute `x : bool := ((\y:bool. y) p)`
    let p_bool = b.fvar(p_name, bool_ty);
    let b0_bool = b.bvar(0, bool_ty);
    let id_bool = b.abs(bool_ty, b0_bool);
    let redex = b.app(id_bool, p_bool);
    let x_bool = b.fvar(x_name, bool_ty);
    let subst_step = b.subst(inst_step, &[(x_bool, redex)]);
    // `R_BETA`: `[] |- ((\y:bool. y) p) = p`
    let beta_step = b.beta(redex);
    // `R_TRANS`: `[] |- ((\y:bool. y) p) = p`
    let trans_step = b.trans(subst_step, beta_step);
    // `R_ABS` + `R_APP` + `R_ASSUME` + `R_DEDUCT` + `R_EQMP`:
    let abs_step = b.abs_thm(trans_step, p_bool);
    let refl_p = b.refl(p_bool);
    let app_step = b.app_thm(abs_step, refl_p);
    // `[p] |- p` via `R_ASSUME`, `[p] |- p` & `[p] |- p` -> `[] |- p = p` via `R_DEDUCT`, then `R_EQMP`!
    let assume_p = b.assume(p_bool);
    let deduct_pp = b.deduct(assume_p, assume_p);
    let pp_eq = b.eq(p_bool, p_bool);
    let eq_refl_pp = b.refl(pp_eq);
    let final_step = b.eq_mp(eq_refl_pp, deduct_pp);
    let _ = app_step;

    let dag = b.finish();
    zkhol::check_dag(&dag).expect("honest HOL DAG passes check_dag");
    let theory = HolTheory::from_dag(&dag);

    // 1. Prove & verify in BOTH transparent `BinPcs` and rule-hiding `Zk` (`zkhol_semvm.sembook`):
    let hol_plain = ZoleanCert::prove_zkhol_binpcs(
        &dag,
        &theory,
        final_step as usize,
        BinTarget::Qrom128,
        seed(0x81),
    )
    .expect("prove HOL BinPcs");
    let hol_goal = {
        let step = &dag.steps[final_step as usize];
        hol_sequent_hash48(&dag.w.ar, step.hyps, step.concl)
    };
    hol_plain
        .verify_closed(&theory.theory_root, &hol_goal, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify HOL BinPcs");

    let hol_zk = ZoleanCert::prove_zkhol_zk(
        &dag,
        &theory,
        final_step as usize,
        BinZkProfile::Standard128,
        seed(0x82),
    )
    .expect("prove HOL Zk");
    assert!(matches!(
        &hol_zk.proof,
        ZoleanProof::Zk(pf) if matches!(pf.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_))
    ));
    let hol_zk_dec = ZoleanCert::from_bytes(&hol_zk.to_bytes()).expect("roundtrip HOL Zk .zolean");
    hol_zk_dec
        .verify_closed(&theory.theory_root, &hol_goal, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("verify HOL Zk .zolean");

    // 2. Adversarial Falsifier #2a (Coordinator `msg#22827`):
    // Step 0: `ASSUME False` (`[False] |- False`), Step 1: `REFL False` (`[] |- False = False`),
    // Step 2: `R_EQMP(1, 0)` claiming `hyps = []` (`HNil`) and `concl = False`!
    let mut b_adv = HolBuilder::new();
    let bty = b_adv.bool_ty();
    let fnm = b_adv.name(&["False"]);
    let f_tm = b_adv.fvar(fnm, bty);
    let s_assume = b_adv.assume(f_tm);
    let s_refl = b_adv.refl(f_tm);
    let s_eqmp = b_adv.eq_mp(s_refl, s_assume); // Honest `eq_mp` has `hyps = [False]`
    let mut forged_drop_hyps = b_adv.finish();
    let hnil_idx = forged_drop_hyps
        .w
        .ar
        .iter()
        .position(|n| n.tag == zkhol::T_HNIL)
        .expect("HNil in arena") as u32;
    // Forge Step `s_eqmp` to claim `hyps = []` (`HNil`), dropping `[False]`!
    forged_drop_hyps.steps[s_eqmp as usize].hyps = hnil_idx;
    let adv_theory = HolTheory::from_dag(&forged_drop_hyps);
    assert_eq!(
        execute_hol_semvm(&forged_drop_hyps, &adv_theory, s_eqmp as usize).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_7 hol_step must trap when EQ_MP drops premise hypothesis [False] -> []"
    );

    // 3. Adversarial Falsifier #2b (Coordinator `msg#22827`):
    // `R_EQMP` where `s0` proves `False = False` while `s1` proves `True`, forged to claim `concl = False` with `e0Lhs != s1Concl`!
    let mut b_adv2 = HolBuilder::new();
    let bty2 = b_adv2.bool_ty();
    let tnm = b_adv2.name(&["True"]);
    let fnm2 = b_adv2.name(&["False"]);
    let t_tm = b_adv2.fvar(tnm, bty2);
    let f_tm2 = b_adv2.fvar(fnm2, bty2);
    let s_ass_t = b_adv2.assume(t_tm);       // `[True] |- True`
    let s_refl_t = b_adv2.refl(t_tm);        // `[] |- True = True`
    let s_refl_f = b_adv2.refl(f_tm2);       // `[] |- False = False`
    let s_honest = b_adv2.eq_mp(s_refl_t, s_ass_t); // `[True] |- True`
    let mut forged_eqmp_lhs = b_adv2.finish();
    // Point `p0` to `[] |- False = False` (`e0Lhs = False != s1Concl = True`) and claim `[True] |- False`!
    forged_eqmp_lhs.steps[s_honest as usize].p0 = s_refl_f;
    forged_eqmp_lhs.steps[s_honest as usize].concl = f_tm2;
    let adv_theory2 = HolTheory::from_dag(&forged_eqmp_lhs);
    assert_eq!(
        execute_hol_semvm(&forged_eqmp_lhs, &adv_theory2, s_honest as usize).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_7 hol_step must trap when EQ_MP has e0Lhs (False) != s1Concl (True)"
    );

    // 4. Adversarial Falsifier #2c: non-`NAME_EQ` binary `bool -> bool -> bool` constant `imp` masquerading as `=` in `R_REFL` / `R_EQMP`!
    let mut forged_fake_eq = b_adv2_fake_eq();
    let fake_th = HolTheory::from_dag(&forged_fake_eq.0);
    assert_eq!(
        execute_hol_semvm(&forged_fake_eq.0, &fake_th, forged_fake_eq.1).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_8 hol_eq_parts must trap when head constant is not NAME_EQ (0)"
    );
    // 5. Adversarial duplicate arena node (`tables_ok` `Nodup` violation):
    forged_fake_eq.0.w.ar.push(forged_fake_eq.0.w.ar[0]);
    let dup_th = HolTheory::from_dag(&forged_fake_eq.0);
    assert_eq!(
        execute_hol_semvm(&forged_fake_eq.0, &dup_th, 0).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_5 hol_sort must trap on duplicate HOL arena views"
    );
}

fn b_adv2_fake_eq() -> (HolDag, usize) {
    let mut b = HolBuilder::new();
    let bty = b.bool_ty();
    let pnm = b.name(&["P"]);
    let p = b.fvar(pnm, bty);
    let _s0 = b.refl(p);
    let mut dag = b.finish();
    // Add a non-equality constant `fake_op : bool -> bool -> bool` (`name_id != NAME_EQ = 0`)
    let fake_id = dag.w.tb.names.len() as u32;
    dag.w.tb.names.push(vec!["fake_op".to_owned()]);
    let bb = dag
        .w
        .ar
        .iter()
        .position(|n| n.view() == HolView::TyOp2(zkhol::NAME_ARROW, bty, bty))
        .unwrap() as u32;
    let bbb = dag
        .w
        .ar
        .iter()
        .position(|n| n.view() == HolView::TyOp2(zkhol::NAME_ARROW, bty, bb))
        .unwrap() as u32;
    let fake_c = dag.w.ar.len() as u32;
    dag.w.ar.push(HolNode { tag: zkhol::T_CONST, rng: 0, a: fake_id, b: bbb, c: 0 });
    let ap1 = dag.w.ar.len() as u32;
    dag.w.ar.push(HolNode { tag: zkhol::T_APP, rng: 0, a: fake_c, b: p, c: bb });
    let fake_concl = dag.w.ar.len() as u32;
    dag.w.ar.push(HolNode { tag: zkhol::T_APP, rng: 0, a: ap1, b: p, c: bty });
    let hnil = dag.w.ar.iter().position(|n| n.tag == zkhol::T_HNIL).unwrap() as u32;
    let bad_step_idx = dag.steps.len();
    dag.steps.push(HolStep {
        rule: zkhol::R_REFL,
        p0: 0,
        p1: 0,
        aux: 0,
        hyps: hnil,
        concl: fake_concl,
        o1: 0,
        o2: 0,
        o3: 0,
        o4: 0,
    });
    (dag, bad_step_idx)
}

#[test]
fn tattler1_c01_unchecked_table_tree_depth_exploits_trap_in_zklean_and_zkhol() {
    // 1. Lean `[C-01]` exploit trace: `exprDepth = 0, cutDepth = 0, nE = 2, nCut = 2, goalCutIdx = 1`
    //    with valid `expr[0]` / `cut[0]` and unverified `False` at `expr[1]` / `cut[1]`!
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0), ZoleanLevelKind::ListNil];
    let exprs = vec![
        ZoleanExprKind::Sort(0), // E[0] = Prop
        ZoleanExprKind::Sort(1), // E[1] = Type 0
    ];
    let env = HolographicEnv::build(vec![]);
    let honest_wit = ZoleanWitness {
        levels,
        exprs,
        facts: vec![
            // F[0]: valid `TySort` (`Prop : Type 0`), forced into `cut[0]`
            ZoleanFactStep {
                rank: 1,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 0,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: true,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 3,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: 0,
                    e2: Some(1),
                    e3: None,
                    l1: Some(0),
                    l2: Some(1),
                },
            },
            // F[1]: second cut entry (`cut[1]`) that the attacker tries to skip certifying by
            // setting `exprDepth = 0, cutDepth = 0` (`2^0 = 1 < 2`)!
            ZoleanFactStep {
                rank: 2,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 0,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: true,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 3,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: 0,
                    e2: Some(1),
                    e3: None,
                    l1: Some(0),
                    l2: Some(1),
                },
            },
        ],
        goal_fact_idx: 1,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let (honest_exec, goal_h) = honest_wit.execute(&env).expect("honest 2-entry execution");
    // Tamper `initial_arena`: locate `bundlePtr` at `zlHdrPtr + 7` (`entry_arg0 = 2`, so word `2*2 + 7 = 11`),
    // force `exprDepth = 0, cutDepth = 0` in `depthsWord` (`bundle_off + 20`) while `nE = 2, nCut = 2`!
    let mut forged_arena = honest_exec.arena_words.clone();
    let hdr_off = (honest_exec.statement.arg0 as usize) * 2;
    let bundle_ptr = forged_arena[hdr_off + 7] as usize;
    let bw_off = bundle_ptr * 2;
    // Clear `exprDepth` (bits 16..24) and `cutDepth` (bits 24..32) to `0`:
    forged_arena[bw_off + 20] &= !(0xFFFFu64 << 16);
    let (pre_root, _) = compute_zolean_roots(&env.env_root, [0; 6], &goal_h, 0);
    let trapped = zklean_semvm_program()
        .execute(0, honest_exec.statement.arg0, 0, 1u64 << 30, pre_root, forged_arena)
        .expect("execute SemVM");
    assert_eq!(
        trapped.statement.outcome,
        SemOutcome::Trap,
        "[C-01] zkLeanSemBook must trap when exprDepth=0, cutDepth=0 with nE=2, nCut=2"
    );

    // 2. HOL `[C-01]` exploit trace: `stepDepth = 0, nS = 2, targetStepIdx = 1`!
    let mut hb = HolBuilder::new();
    let bty = hb.bool_ty();
    let pnm = hb.name(&["P"]);
    let p = hb.fvar(pnm, bty);
    let s0 = hb.refl(p);
    let s1 = hb.trans(s0, s0);
    let hol_dag = hb.finish();
    assert_eq!(hol_dag.steps.len(), 2);
    let theory = HolTheory::from_dag(&hol_dag);
    let (hol_exec, hol_goal) =
        execute_hol_semvm(&hol_dag, &theory, s1 as usize).expect("honest 2-step HOL execution");
    let mut forged_hol_arena = hol_exec.arena_words.clone();
    let hol_hdr_off = (hol_exec.statement.arg0 as usize) * 2;
    let hol_bundle_ptr = forged_hol_arena[hol_hdr_off + 7] as usize;
    let hol_bw_off = hol_bundle_ptr * 2;
    // Clear `stepDepth` (bits 24..32 of `depthsWord` at `hol_bw_off + 26`) to `0` while `nS = 2, targetStepIdx = 1`:
    forged_hol_arena[hol_bw_off + 26] &= !(0xFFu64 << 24);
    let (hol_pre, _) = compute_zolean_roots(&theory.theory_root, [0; 6], &hol_goal, 0);
    let hol_trapped = zkhol_semvm_program()
        .execute(0, hol_exec.statement.arg0, 0, 1u64 << 30, hol_pre, forged_hol_arena)
        .expect("execute HOL SemVM");
    assert_eq!(
        hol_trapped.statement.outcome,
        SemOutcome::Trap,
        "[C-01] zkHolSemBook must trap when stepDepth=0 with nS=2, targetStepIdx=1"
    );
}

#[test]
fn tattler1_c02_circular_import_hyp_rejected_by_verify_closed_and_upgrade_floor_gate() {
    // 1-step circular `G ⊢ G` `BusPortDir::ImportHyp` certificate for `FloorStatement NEW_CODE`:
    let ctors = upgrade_ctor_set();
    let parsed_new = ZkLeanTables::parse(UPGRADE_WIT).expect("parse zklean_upgrade.zlwit");
    let (env_new, mut honest_new) =
        ZoleanWitness::from_zlwit(&parsed_new, &ctors).expect("convert newCode zlwit");
    let goal_idx = honest_new.goal_expr_idx;
    let cl = honest_new.certify_levels().unwrap();
    let ce = honest_new.certify_exprs(&cl).unwrap();
    let goal_eh = ce[goal_idx as usize].expr_hash;

    // Replace the entire proof of `FloorStatement NEW_CODE` with a 1-step `BusImportHyp` (`G ⊢ G`)!
    let fake_pf_expr = honest_new.exprs.len() as u32;
    honest_new.exprs.push(ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE)));
    let mut circular_wit = ZoleanWitness {
        levels: honest_new.levels,
        exprs: honest_new.exprs,
        facts: vec![ZoleanFactStep {
            rank: 1,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: fake_pf_expr,
            b_expr: goal_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BusImportHyp { port_idx: 0, schema: ZOLEAN_PROP_BUS_SCHEMA },
        }],
        goal_fact_idx: 0,
        goal_expr_idx: goal_idx,
        bus_ports: vec![ZoleanBusWitness {
            direction: BusPortDir::ImportHyp,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: goal_eh,
            salt: [0xDEAD_0001, 0xDEAD_0002, 0xDEAD_0003, 0xDEAD_0004],
        }],
        nat_env_idx: None,
        reflect: None,
    };
    attach_upgrade_reflection(
        &mut circular_wit,
        UpgradeCode::NEW_CODE.pack_cmd(false),
        UPGRADE_FLOOR_HEAD_ID,
    )
    .expect("attach reflection to circular witness");

    let circular_cert = ZoleanCert::prove_zklean_zk_padded(
        &env_new,
        &circular_wit,
        BinZkProfile::Everyday80,
        seed(0xC2),
    )
    .expect("open-assumption SemVM proof succeeds");

    // `verify_closed` and `UpgradeFloorGate::verify_and_install` MUST reject it!
    assert!(
        circular_cert
            .verify_with_open_imports(BinZkProfile::Everyday80, BinTarget::Qrom128)
            .is_ok(),
        "the open-import check accepts the circular certificate: it is not a theorem check"
    );
    assert_eq!(
        circular_cert.verify_closed(
            &env_new.env_root,
            &circular_wit.compute_goal_hash().unwrap(),
            BinZkProfile::Everyday80,
            BinTarget::Qrom128,
        ),
        Err(ZoleanError::UpgradeRefused(
            "closed theorem verification forbids BusPortDir::ImportHyp assumptions"
        )),
        "[C-02] verify_closed must reject BusPortDir::ImportHyp assumptions"
    );

    let gate = UpgradeFloorGate {
        expected_env_root: env_new.env_root,
        floor_head_id: UPGRADE_FLOOR_HEAD_ID,
    };
    assert!(
        gate.verify_and_install(&circular_cert, BinZkProfile::Everyday80, BinTarget::Qrom128)
            .is_err(),
        "[C-02] UpgradeFloorGate must reject 1-step ImportHyp circular proof"
    );
}

#[test]
fn tattler1_c03_eta_lam_missing_bvar0_domain_and_lift_exploits_trap() {
    // Exact `[C-03]` zero-axiom exploit trace:
    // `Prop = Sort 0`, `id_Prop = λ (P : Prop) => bvar 0 : Prop -> Prop`,
    // `True = ∀ (P : Prop), P -> P`, `False = ∀ (P : Prop), P`,
    // attempting `(λ (_ : Prop) => app id_Prop True) ≡ id_Prop` in `R_11 sub = 4`!
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0), ZoleanLevelKind::ListNil];
    let exprs = vec![
        ZoleanExprKind::Sort(0),       // E[0] = Prop
        ZoleanExprKind::Sort(1),       // E[1] = Type 0
        ZoleanExprKind::Bvar(0),       // E[2] = bvar 0
        ZoleanExprKind::Lam(0, 2),     // E[3] = id_Prop := λ (P : Prop) => bvar 0
        ZoleanExprKind::ForallE(0, 0), // E[4] = Prop -> Prop (non-dependent: bvar 0 not in body = Prop)
        ZoleanExprKind::ForallE(2, 2), // E[5] = P -> P (under 1 binder: ForallE(bvar 0, bvar 1)? Keep simple: True = Prop -> Prop, False = ∀ P:Prop, bvar 0)
        ZoleanExprKind::ForallE(0, 2), // E[6] = False := ∀ (P : Prop), bvar 0
        ZoleanExprKind::App(3, 4),     // E[7] = app id_Prop True (`lamB = E[4] != bvar 0`!)
        ZoleanExprKind::Lam(0, 7),     // E[8] = λ (_ : Prop) => app id_Prop True
        ZoleanExprKind::App(3, 2),     // E[9] = app id_Prop (bvar 0) (honest eta body)
        ZoleanExprKind::Lam(0, 9),     // E[10] = λ (_ : Prop) => app id_Prop (bvar 0) (honest eta lhs)
        ZoleanExprKind::Lam(6, 9),     // E[11] = λ (_ : False) => app id_Prop (bvar 0) (wrong domain `False != Prop`!)
        ZoleanExprKind::Fvar(0),       // E[12] = fvar 0
    ];
    let env = HolographicEnv::build(vec![]);

    // Shared honest derivation of `[] ⊢ id_Prop : Prop -> Prop` (`F[5]`) and `liftLoose 0 1 id_Prop = id_Prop` (`F[6]`):
    let base_facts = vec![
        // F[0]: `CtxNil`
        ZoleanFactStep {
            rank: 1,
            cls: 2,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 0,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::CtxNil,
        },
        // F[1]: `TySort` (`F[0] ⊢ Prop : Type 0`)
        ZoleanFactStep {
            rank: 2,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: 0,
            c_field: 0,
            a_expr: 0,
            b_expr: 1,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 3,
                lift_on_inst_eq: false,
                p1: Some(0),
                p2: None,
                p3: None,
                e1: 0,
                e2: Some(1),
                e3: None,
                l1: Some(0),
                l2: Some(1),
            },
        },
        // F[2]: `CtxDecl` (`x=0 : Prop :: F[0]`)
        ZoleanFactStep {
            rank: 3,
            cls: 2,
            n3_or_cut: 1,
            op_tag: 0,
            g_ctx: 0,
            c_field: 0,
            a_expr: 0,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 1,
            force_cut: true,
            rule: ZoleanFactRule::CtxDecl { parent_fact: 0 },
        },
        // F[3]: `MemHere` (`x=0 : Prop` in `F[2]`)
        ZoleanFactStep {
            rank: 4,
            cls: 3,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: 2,
            c_field: 0,
            a_expr: 0,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 1,
            force_cut: false,
            rule: ZoleanFactRule::MemHere { ctx_fact: 2 },
        },
        // F[4]: `TyFVar` (`F[2] ⊢ fvar 0 : Prop`)
        ZoleanFactStep {
            rank: 5,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: 2,
            c_field: 0,
            a_expr: 12,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 4,
                lift_on_inst_eq: false,
                p1: Some(3),
                p2: None,
                p3: None,
                e1: 12,
                e2: None,
                e3: None,
                l1: None,
                l2: None,
            },
        },
        // F[5]: `abstractAt 0 0 (fvar 0) = bvar 0` (`R_10 sub = 8`)
        ZoleanFactStep {
            rank: 6,
            cls: 4,
            n3_or_cut: 0,
            op_tag: 2,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 12,
            b_expr: 2,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 8,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 12,
                e2: Some(2),
                e3: None,
                l1: None,
                l2: None,
            },
        },
        // F[6]: `abstractAt 0 0 Prop = Prop` (`R_10 sub = 7`)
        ZoleanFactStep {
            rank: 7,
            cls: 4,
            n3_or_cut: 0,
            op_tag: 2,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 0,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 7,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 0,
                e2: None,
                e3: None,
                l1: None,
                l2: None,
            },
        },
        // F[7]: `TyLam` (`F[0] ⊢ id_Prop : Prop -> Prop`)
        ZoleanFactStep {
            rank: 8,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: 0,
            c_field: 0,
            a_expr: 3,
            b_expr: 4,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::BindIota {
                sub: 7,
                prems: [Some(1), Some(2), Some(4), Some(5), Some(6), None, None],
                step_arg_expr: None,
                e1: Some(3),
                e2: Some(1),
                e3: Some(4),
                l_or_e4: None,
                imax_lvl: None,
            },
        },
        // F[8]: `liftLoose 0 1 id_Prop = id_Prop` (`R_10 sub = 7`)
        ZoleanFactStep {
            rank: 9,
            cls: 4,
            n3_or_cut: 0,
            op_tag: 1,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 3,
            b_expr: 3,
            f3_lo: 1,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 7,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 3,
                e2: None,
                e3: None,
                l1: None,
                l2: None,
            },
        },
    ];

    let run_eta_case = |eta_lhs: u32, eta_body: u32, lift_prem: usize, extra_op: Option<ZoleanFactStep>| {
        let mut facts = base_facts.clone();
        let actual_lift = if let Some(op_step) = extra_op {
            let idx = facts.len();
            facts.push(op_step);
            idx
        } else {
            lift_prem
        };
        let eta_idx = facts.len();
        facts.push(ZoleanFactStep {
            rank: 11,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: 0,
            c_field: 4,
            a_expr: eta_lhs,
            b_expr: 3,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::BindIota {
                sub: 4,
                prems: [Some(7), Some(actual_lift), None, None, None, None, None],
                step_arg_expr: None,
                e1: Some(eta_lhs),
                e2: Some(eta_body),
                e3: None,
                l_or_e4: None,
                imax_lvl: None,
            },
        });
        // Close goal (`CloseEmptyCtx` on `F[7]: id_Prop : Prop -> Prop` while forcing `eta_idx` into `cutRoot`!)
        let goal_idx = facts.len();
        facts.push(ZoleanFactStep {
            rank: 12,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 3,
            b_expr: 4,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 4, p1: Some(7), p2: Some(0) },
        });
        let _ = eta_idx;
        let wit = ZoleanWitness {
            levels: levels.clone(),
            exprs: exprs.clone(),
            facts,
            goal_fact_idx: goal_idx,
            goal_expr_idx: 4,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        wit.execute(&env)
    };

    // Baseline sanity check: genuine `(λ (_ : Prop) => id_Prop (bvar 0)) ≡ id_Prop` succeeds!
    assert!(run_eta_case(10, 9, 8, None).is_ok(), "honest EtaLam must pass");

    // Exploit A (`lamB != bvar 0`): `(λ (_ : Prop) => id_Prop True) ≡ id_Prop` MUST trap!
    assert_eq!(
        run_eta_case(8, 7, 8, None).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-03] EtaLam with lamB = True != bvar 0 must trap"
    );

    // Exploit B (domain mismatch): `(λ (_ : False) => id_Prop (bvar 0)) ≡ id_Prop` MUST trap!
    assert_eq!(
        run_eta_case(11, 9, 8, None).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-03] EtaLam with mismatched lambda domain False != Prop must trap"
    );

    // Exploit C (wrong `p2` `OP`: `opTag = 0` or `k = 0` instead of `liftLoose 0 1`): MUST trap!
    let bad_lift = ZoleanFactStep {
        rank: 10,
        cls: 4,
        n3_or_cut: 0,
        op_tag: 1,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: 0,
        a_expr: 3,
        b_expr: 3,
        f3_lo: 0, // `k = 0 != 1`!
        f3_hi: 0,
        force_cut: false,
        rule: ZoleanFactRule::CongSubstApp {
            sub: 7,
            lift_on_inst_eq: false,
            p1: None,
            p2: None,
            p3: None,
            e1: 3,
            e2: None,
            e3: None,
            l1: None,
            l2: None,
        },
    };
    assert_eq!(
        run_eta_case(10, 9, 8, Some(bad_lift)).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-03] EtaLam with k = 0 instead of liftLoose 0 1 must trap"
    );
}

#[test]
fn tattler1_c04_c05_c06_op_leaf_const_levels_and_binder_op_forgeries_trap() {
    let levels = vec![
        ZoleanLevelKind::Zero,           // L[0] = 0
        ZoleanLevelKind::Succ(0),        // L[1] = 1
        ZoleanLevelKind::Succ(1),        // L[2] = 2
        ZoleanLevelKind::Max(1, 0),      // L[3] = max 1 0 (= 1)
        ZoleanLevelKind::ListNil,        // L[4] = []
        ZoleanLevelKind::ListCons(1, 4), // L[5] = [1]
        ZoleanLevelKind::ListCons(2, 4), // L[6] = [2]
        ZoleanLevelKind::ListCons(3, 4), // L[7] = [max 1 0]
    ];
    let exprs = vec![
        ZoleanExprKind::Sort(0),   // E[0] = Prop
        ZoleanExprKind::Sort(1),   // E[1] = Type 0
        ZoleanExprKind::Bvar(0),   // E[2] = bvar 0
        ZoleanExprKind::Fvar(0),   // E[3] = fvar 0
        ZoleanExprKind::App(0, 2), // E[4] = app Prop (bvar 0) (compound node with loose bvar 0!)
        ZoleanExprKind::Const { const_id: 99, ulst: 5, is_ctor_nf: false, ctor_env_idx: None }, // E[5] = Const c [1]
        ZoleanExprKind::Const { const_id: 99, ulst: 6, is_ctor_nf: false, ctor_env_idx: None }, // E[6] = Const c [2]
        ZoleanExprKind::Const { const_id: 99, ulst: 7, is_ctor_nf: false, ctor_env_idx: None }, // E[7] = Const c [max 1 0]
        ZoleanExprKind::Lam(0, 0), // E[8] = λ (_ : Prop) => Prop
        ZoleanExprKind::Lam(0, 2), // E[9] = λ (x : Prop) => bvar 0
        ZoleanExprKind::ForallE(0, 0), // E[10] = Prop -> Prop
        ZoleanExprKind::Lam(0, 3), // E[11] = λ (_ : Prop) => fvar 0
    ];
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 0,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels().unwrap();
    let c1_hash = inst_hash(cl[5].hash, tmp.certify_exprs(&cl).unwrap()[0].expr_hash);
    // `c.{1} : Prop`, for the left side of the two level conversions.
    let env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
        const_id: 99,
        num_us: 1,
        decl_kind: ZoleanDeclKind::Axiom,
        raw_hash: c1_hash,
    }]);

    let run_with_extra_cut = |extra: Vec<ZoleanFactStep>| {
        let mut facts = vec![ZoleanFactStep {
            rank: 1,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 0,
            b_expr: 1,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 3,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 0,
                e2: Some(1),
                e3: None,
                l1: Some(0),
                l2: Some(1),
            },
        }];
        facts.extend(extra);
        let wit = ZoleanWitness {
            levels: levels.clone(),
            exprs: exprs.clone(),
            facts,
            goal_fact_idx: 0,
            goal_expr_idx: 1,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        wit.execute(&env)
    };

    // 1. `[C-04a]` `R_10 sub = 8` (`OpLeaf`) `opTag = 3` wildcard forgery `(cls=4, opTag=3, Prop -> Type 0)`:
    assert_eq!(
        run_with_extra_cut(vec![ZoleanFactStep {
            rank: 2,
            cls: 4,
            n3_or_cut: 0,
            op_tag: 3,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 5,
            a_expr: 0,
            b_expr: 1,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 8,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 0,
                e2: Some(1),
                e3: None,
                l1: None,
                l2: None,
            },
        }])
        .err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-04a] R_10 sub=8 must reject opTag = 3 wildcard"
    );

    // 2. `[C-04b]` `R_10 sub = 8` (`OpLeaf`) compound node `app Prop (bvar 0)` masquerading as a leaf:
    for bad_op in [0u8, 1, 2] {
        assert_eq!(
            run_with_extra_cut(vec![ZoleanFactStep {
                rank: 2,
                cls: 4,
                n3_or_cut: 0,
                op_tag: bad_op,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 1,
                a_expr: 4,
                b_expr: 4,
                f3_lo: 1,
                f3_hi: 0,
                force_cut: true,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 8,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: 4,
                    e2: Some(4),
                    e3: None,
                    l1: None,
                    l2: None,
                },
            }])
            .err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "[C-04b] R_10 sub=8 must reject compound App node for opTag={bad_op}"
        );
    }

    // 3. `[C-05]` `R_10 sub = 2` (`ConstLevels`): `Const c [1] ≡ Const c [2]` MUST trap, while
    //    `Const c [1] ≡ Const c [max 1 0]` MUST pass via `R_16`!
    let const_levels = |rhs: u32| {
        let mut facts = vec![ty_sort(0, 1, 0, 1)];
        facts.extend(ty_const(1, 5, 0, ZoleanDeclKind::Axiom, 0, c1_hash));
        facts.push(kept(row(0, 5, rhs, 0, cong_rule(2, [Some(2), None, None], 5, Some(rhs), [Some(5), Some(rhs)]))));
        run_with_extra_cut(ranked(facts).split_off(1))
    };
    assert_eq!(
        const_levels(6).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-05] R_10 sub=2 must reject Const c [1] ≡ Const c [2]"
    );
    assert!(const_levels(7).is_ok(), "[C-05] R_10 sub=2 + R_16 must accept Const c [1] ≡ Const c [max 1 0]");

    // 4. `[C-06a]` `R_10 sub = 7` (`LInstKeep`) with unconstrained `cutField != 0` or `kOrX != 0` MUST trap!
    assert_eq!(
        run_with_extra_cut(vec![ZoleanFactStep {
            rank: 2,
            cls: 4,
            n3_or_cut: 1, // non-zero cutField on opTag = 3!
            op_tag: 3,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 0,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 7,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 0,
                e2: None,
                e3: None,
                l1: None,
                l2: None,
            },
        }])
        .err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-06a] R_10 sub=7 opTag=3 with nonzero cutField must trap"
    );

    // 5. `[C-06b]` `R_11 sub = 3` (`CongLam`) MUST take abstractions (`opTag = 2, cut = 0`) for the
    //    two bodies. Over `x ≡ x : Prop` in `x : Prop`, `λ x : Prop => x ≡ λ x : Prop => x` holds;
    //    a `Keep` of another operation (`liftLoose`, `opTag = 1`) in place of the second abstraction
    //    would give `λ x : Prop => x ≡ λ _ : Prop => fvar 0`.
    let cong_lam = |second: ZoleanFactStep, rhs: u32| {
        let ty_fvar = row(1, 3, 0, 0, cong_rule(4, [Some(4), None, None], 3, None, [None; 2]));
        let ctx = |n3: u16, parent: u32, rule: ZoleanFactRule| {
            let mut f = kept(row(2, 0, 0, 0, rule));
            (f.n3_or_cut, f.g_ctx, f.f3_hi) = (n3, parent, u32::from(n3));
            f
        };
        let mem = ZoleanFactStep { f3_hi: 1, ..at(3, row(3, 0, 0, 0, ZoleanFactRule::MemHere { ctx_fact: 3 })) };
        let abs = |src: u32, dst: u32, sub: u8| {
            let e2 = (sub != 7).then_some(dst);
            ZoleanFactStep { op_tag: 2, ..row(4, src, dst, 0, cong_rule(sub, [None; 3], src, e2, [None; 2])) }
        };
        let facts = vec![
            ty_sort(0, 1, 0, 1),                                               // F[0]: the goal
            ctx(0, EMPTY_CTX_SENTINEL, ZoleanFactRule::CtxNil),                // F[1]
            at(1, row(1, 0, 1, 0, cong_rule(3, [Some(1), None, None], 0, Some(1), [Some(0), Some(1)]))), // F[2]
            ctx(1, 1, ZoleanFactRule::CtxDecl { parent_fact: 1 }),             // F[3]: `x : Prop`
            mem,                                                               // F[4]
            at(3, ty_fvar),                                                    // F[5]: `x : Prop`
            at(1, row(0, 0, 0, 1, eq_rule(0, 2, None))),                       // F[6]: `Prop ≡ Prop : Type`
            at(3, row(0, 3, 3, 0, eq_rule(0, 5, None))),                       // F[7]: `x ≡ x : Prop`
            abs(3, 2, 8),                                                      // F[8]: `abs x x = bvar 0`
            second,                                                            // F[9]
            abs(0, 0, 7),                                                      // F[10]: `abs x Prop = Prop`
            kept(at(1, row(0, 9, rhs, 10, ZoleanFactRule::BindIota {
                sub: 3,
                prems: [Some(6), Some(3), Some(7), Some(8), Some(9), Some(10), None],
                step_arg_expr: None,
                e1: Some(9),
                e2: None,
                e3: Some(rhs),
                l_or_e4: None,
                imax_lvl: None,
            }))),
        ];
        run_with_extra_cut(ranked(facts).split_off(1))
    };
    let honest = ZoleanFactStep { op_tag: 2, ..row(4, 3, 2, 0, cong_rule(8, [None; 3], 3, Some(2), [None; 2])) };
    let lifted = ZoleanFactStep { op_tag: 1, ..row(4, 3, 3, 0, cong_rule(8, [None; 3], 3, Some(3), [None; 2])) };
    assert!(cong_lam(honest, 9).is_ok(), "[C-06b] the congruence with two abstractions must pass");
    assert_eq!(
        cong_lam(lifted, 11).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[C-06b] R_11 sub=3 CongLam must reject OP premise with opTag != 2"
    );
}

/// A citation at a universe list that is only equal in value to the environment's (`[max 1 0]` for
/// `[1]`, `R_8` through `R_16`) gives a typing. The unfolding of a definition and the rules of a
/// recursor are cited at the environment's own list.
#[test]
fn citation_at_an_equivalent_universe_list_is_for_typings_only() {
    let levels = vec![
        ZoleanLevelKind::Zero,           // L[0] = 0
        ZoleanLevelKind::Succ(0),        // L[1] = 1
        ZoleanLevelKind::Max(1, 0),      // L[2] = max 1 0
        ZoleanLevelKind::ListNil,        // L[3] = []
        ZoleanLevelKind::ListCons(1, 3), // L[4] = [1]
        ZoleanLevelKind::ListCons(2, 3), // L[5] = [max 1 0]
    ];
    let constant = |const_id, ulst| ZoleanExprKind::Const { const_id, ulst, is_ctor_nf: false, ctor_env_idx: None };
    let exprs = vec![
        ZoleanExprKind::Sort(0), // E[0] = Prop
        ZoleanExprKind::Sort(1), // E[1] = Type 0
        constant(70, 4),         // E[2] = c.{1}
        constant(70, 5),         // E[3] = c.{max 1 0}
        constant(71, 3),         // E[4] = a constructor
    ];
    let witness = |facts: Vec<ZoleanFactStep>| ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: ranked(facts),
        goal_fact_idx: 0,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let shape = witness(Vec::new());
    let cl = shape.certify_levels().unwrap();
    let body = shape.certify_exprs(&cl).unwrap()[0].expr_hash;
    let tagged = inst_hash(cl[4].hash, body);
    assert_eq!(tagged, inst_body_hash(cl[4].hash, body));
    let legacy = merkle_pair(cl[4].hash, body);
    let run = |sub: u8, equivalent: bool, raw_hash| {
        let env = HolographicEnv::build(vec![
            ZoleanEnvEntry::DeclTyping { const_id: 70, num_us: 1, decl_kind: ZoleanDeclKind::Defn, raw_hash },
            ZoleanEnvEntry::DeclDelta { const_id: 70, num_us: 1, raw_hash },
            ZoleanEnvEntry::RecRuleSchema {
                rec_id: 70,
                ctor_id: 71,
                num_us: 1,
                n_before_major: 1,
                n_ctor_args: 0,
                n_keep_pre: 1,
                n_drop_params: 0,
                raw_rhs_hash: raw_hash,
            },
        ]);
        // The citation `sub` of `c` with right side `Prop`, beside the goal `⊢ Prop : Type`.
        let decl_kind = if sub == 2 { ZoleanDeclKind::Rec } else { ZoleanDeclKind::Defn };
        let env_idx = usize::from(sub);
        let (a, rule) = if equivalent {
            (3, ZoleanFactRule::CiteEnvCanon { sub, decl_kind, env_idx, raw_hash, canon_ulst: 4 })
        } else {
            (2, ZoleanFactRule::CiteEnv { sub, decl_kind, env_idx, raw_hash, poly_prem: None })
        };
        let mut cite = kept(row(8 - sub, a, 0, 0, rule));
        if sub == 2 {
            (cite.n3_or_cut, cite.c_field, cite.f3_lo, cite.f3_hi) = (1, 4, 1, 1);
        }
        witness(vec![ty_sort(0, 1, 0, 1), cite]).execute(&env).map(|_| ())
    };
    for sub in 0..3 {
        assert_eq!(run(sub, false, tagged), Ok(()), "R_8 sub {sub} at the environment's own list");
        assert_eq!(
            run(sub, false, legacy),
            Err(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "R_8 sub {sub} must require the outer tag even with a matching Merkle leaf"
        );
    }
    assert_eq!(run(0, true, tagged), Ok(()), "a typing at an equivalent list");
    for sub in [1, 2] {
        assert_eq!(
            run(sub, true, tagged),
            Err(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "R_8 sub {sub} must refuse an equivalent list"
        );
    }
}

#[test]
fn tattler1_h01_m01_bus_commit48_prover_malleability_iota_schema_mix_and_levelnorm_refuters() {
    // 1. `[H-01]` Prover-side malleability of `ZoleanBusPort.commit[32..48]` (`c4, c5`) MUST trap in `R_3`!
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0), ZoleanLevelKind::ListNil];
    let exprs = vec![ZoleanExprKind::Sort(0), ZoleanExprKind::Sort(1)];
    let env = HolographicEnv::build(vec![]);
    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels().unwrap();
    let ce = tmp.certify_exprs(&cl).unwrap();
    let bus_wit = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: ce[1].expr_hash,
        salt: [0x1111, 0x2222, 0x3333, 0x4444],
    };
    let honest_port_wit = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: vec![ZoleanFactStep {
            rank: 1,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 0,
            b_expr: 1,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 3,
                lift_on_inst_eq: false,
                p1: None,
                p2: None,
                p3: None,
                e1: 0,
                e2: Some(1),
                e3: None,
                l1: Some(0),
                l2: Some(1),
            },
        }],
        goal_fact_idx: 0,
        goal_expr_idx: 1,
        bus_ports: vec![bus_wit.clone()],
        nat_env_idx: None,
        reflect: None,
    };
    let (honest_exec, goal_h) = honest_port_wit.execute(&env).expect("honest bus port exec");
    // Locate `portArr[0]` (`pPtr`) in `initial_arena` and flip bit 63 of `c5` (`pPtr` word + 3) AND
    // flip bit 63 of `pub_port.commit[47]` simultaneously (prover-chosen high-16B malleability attack!):
    let mut mal_arena = honest_exec.arena_words.clone();
    let hdr_off = (honest_exec.statement.arg0 as usize) * 2;
    let bundle_ptr = mal_arena[hdr_off + 7] as usize;
    let arrs_ptr = mal_arena[bundle_ptr * 2 + 22] as usize;
    let port_arr = mal_arena[arrs_ptr * 2 + 3] as usize;
    let p_ptr = mal_arena[port_arr * 2 + 1] as usize;
    mal_arena[p_ptr * 2 + 3] ^= 1u64 << 63; // tamper `c5` in `initial_arena`!
    let mut mal_pub = bus_wit.to_public();
    mal_pub.commit[47] ^= 0x80; // matching tamper on wire `commit[47]`!
    let mal_bus_acc = fold_bus_port_commits(&[mal_pub]);
    let (mal_pre, _) = compute_zolean_roots(&env.env_root, mal_bus_acc, &goal_h, 0);
    let mal_exec = zklean_semvm_program()
        .execute(0, honest_exec.statement.arg0, 0, 1u64 << 30, mal_pre, mal_arena)
        .expect("execute SemVM");
    assert_eq!(
        mal_exec.statement.outcome,
        SemOutcome::Trap,
        "[H-01] Prover-side tampering of ZoleanBusPort.commit[32..48] (c4/c5) must trap in R_3"
    );

    // 2. `[H-01]` `hash_hol_tables` 48-byte `TurboShake128` injective framing check:
    let tb1 = HolTables {
        names: vec![vec!["ab".into(), "c".into()]],
        strs: vec!["xy".into()],
    };
    let tb2 = HolTables {
        names: vec![vec!["a".into(), "bc".into()]],
        strs: vec!["xy".into()],
    };
    assert_ne!(
        hash_hol_tables(&tb1),
        hash_hol_tables(&tb2),
        "[H-01] hash_hol_tables 48B TurboShake128 must distinguish component boundaries"
    );

    // 3. `[M-01]` `Iota` (`R_11 s10..s12`) cross-recursor schema mixing MUST trap!
    //    Schema 0 (`rec1`, `n_before = 1, n_cargs = 0, n_keep = 1`) vs
    //    Schema 1 (`rec2`, `n_before = 0, n_cargs = 0, n_keep = 0`):
    //    Start `IStart` on Schema 0 (`rec1`), then finish `Iota` (`s12`) citing Schema 1 (`n_before + n_cargs = 0`)!
    let iota_exprs = vec![
        ZoleanExprKind::Sort(0),                                                                  // E[0] = Prop
        ZoleanExprKind::Sort(1),                                                                  // E[1] = Type 0
        ZoleanExprKind::Const { const_id: 10, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[2] = rec1
        ZoleanExprKind::Const { const_id: 11, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[3] = rec2
        ZoleanExprKind::Const { const_id: 20, ulst: 2, is_ctor_nf: false, ctor_env_idx: None }, // E[4] = ctor
        ZoleanExprKind::App(2, 4),                                                                // E[5] = app rec1 ctor
        ZoleanExprKind::ForallE(0, 1),                                                            // E[6] = Prop -> Type 0
    ];
    let tmp_i = ZoleanWitness {
        levels: levels.clone(),
        exprs: iota_exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cli = tmp_i.certify_levels().unwrap();
    let cei = tmp_i.certify_exprs(&cli).unwrap();
    let iota_env = HolographicEnv::build(vec![
        ZoleanEnvEntry::RecRuleSchema {
            rec_id: 10,
            ctor_id: 20,
            num_us: 0,
            n_before_major: 1,
            n_ctor_args: 0,
            n_keep_pre: 1,
            n_drop_params: 0,
            raw_rhs_hash: cei[0].expr_hash,
        },
        ZoleanEnvEntry::RecRuleSchema {
            rec_id: 11,
            ctor_id: 20,
            num_us: 0,
            n_before_major: 0,
            n_ctor_args: 0,
            n_keep_pre: 0,
            n_drop_params: 0,
            raw_rhs_hash: cei[1].expr_hash,
        },
        // `rec1 : Prop -> Type 0` and `ctor : Prop` type `rec1 ctor`.
        ZoleanEnvEntry::DeclTyping {
            const_id: 10,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Rec,
            raw_hash: cei[6].expr_hash,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 20,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Ctor,
            raw_hash: cei[0].expr_hash,
        },
    ]);
    let [cite_rec, ty_rec] = ty_const(4, 2, 6, ZoleanDeclKind::Rec, 2, cei[6].expr_hash);
    let [cite_ctor, ty_ctor] = ty_const(6, 4, 0, ZoleanDeclKind::Ctor, 3, cei[0].expr_hash);
    let mixed_iota_wit = ZoleanWitness {
        levels,
        exprs: iota_exprs,
        facts: ranked(vec![
            // F[0]: `TySort` (`Prop : Type 0`)
            ZoleanFactStep {
                rank: 1,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 0,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 3,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: 0,
                    e2: Some(1),
                    e3: None,
                    l1: Some(0),
                    l2: Some(1),
                },
            },
            // F[1]: `IS` for `rec1` (`n_before = 1, n_cargs = 0`)
            ZoleanFactStep {
                rank: 2,
                cls: 6,
                n3_or_cut: 1,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 4,
                a_expr: 2,
                b_expr: 0,
                f3_lo: 1,
                f3_hi: 1,
                force_cut: true,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 2,
                    decl_kind: ZoleanDeclKind::Rec,
                    env_idx: 0,
                    raw_hash: cei[0].expr_hash,
                    poly_prem: None,
                },
            },
            // F[2]: `IS` for `rec2` (`n_before = 0, n_cargs = 0`)
            ZoleanFactStep {
                rank: 3,
                cls: 6,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 4,
                a_expr: 3,
                b_expr: 1,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: true,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 2,
                    decl_kind: ZoleanDeclKind::Rec,
                    env_idx: 1,
                    raw_hash: cei[1].expr_hash,
                    poly_prem: None,
                },
            },
            // F[3]: `IStart` (`IW` on `F[1]` = `rec1`, `step_j = 0`)
            ZoleanFactStep {
                rank: 4,
                cls: 5,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: 1,
                c_field: 4,
                a_expr: 2,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BindIota {
                    sub: 10,
                    prems: [Some(1), None, None, None, None, None, None],
                    step_arg_expr: None,
                    e1: None,
                    e2: None,
                    e3: None,
                    l_or_e4: None,
                    imax_lvl: None,
                },
            },
            // F[4..=8]: `rec1 ctor : Type 0`
            cite_rec,
            ty_rec,
            cite_ctor,
            ty_ctor,
            ty_app(5, 1, 5, 7),
            // F[9]: FORGED `Iota` (`s12`) pairing `p1 = F[3]` (`rec1` walk at `step_j = 0`) with
            // `p2 = F[2]` (`rec2` schema with `0 + 0 = 0`)!
            kept(row(0, 5, 0, 1, ZoleanFactRule::BindIota {
                sub: 12,
                prems: [Some(3), Some(2), Some(8), None, None, None, None],
                step_arg_expr: None,
                e1: Some(5),
                e2: None,
                e3: None,
                l_or_e4: None,
                imax_lvl: None,
            })),
        ]),
        goal_fact_idx: 0,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    assert_eq!(
        mixed_iota_wit.execute(&iota_env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "[M-01] R_11 sub=12 Iota must trap when IW (p1) and IS (p2) cite different RecRuleSchemas"
    );

    // 4. `[M-01]` Exact `PanZk.ZkLean.LevelNorm` decision procedure in `zolean_export::DagArena`
    //    refutes the 8-point heuristic counterexample `imax(max(u0 + 200, u1), u0)` vs `imax(u0 + 200, u0)`!
    let mut arena = crate::zolean_export::DagArena::new();
    let u0 = arena.intern_lvl(ZoleanLevelKind::Param(0));
    let u1 = arena.intern_lvl(ZoleanLevelKind::Param(1));
    let u2 = arena.intern_lvl(ZoleanLevelKind::Param(2));
    let mut u0_plus_200 = u0;
    for _ in 0..200 {
        u0_plus_200 = arena.intern_lvl(ZoleanLevelKind::Succ(u0_plus_200));
    }
    let max_u0_200_u1 = arena.intern_lvl(ZoleanLevelKind::Max(u0_plus_200, u1));
    let lhs_ce = arena.intern_lvl(ZoleanLevelKind::Imax(max_u0_200_u1, u0));
    let rhs_ce = arena.intern_lvl(ZoleanLevelKind::Imax(u0_plus_200, u0));
    assert!(
        !arena.lvl_equiv(lhs_ce, rhs_ce),
        "[M-01] LevelNorm must distinguish imax(max(u0+200, u1), u0) from imax(u0+200, u0)"
    );
    // Genuine `imax_imax` law: `imax(u0, imax(u1, u2)) ≡ imax(max(u0, u1), u2)`
    let im_12 = arena.intern_lvl(ZoleanLevelKind::Imax(u1, u2));
    let im_lhs = arena.intern_lvl(ZoleanLevelKind::Imax(u0, im_12));
    let mx_01 = arena.intern_lvl(ZoleanLevelKind::Max(u0, u1));
    let im_rhs = arena.intern_lvl(ZoleanLevelKind::Imax(mx_01, u2));
    assert!(
        arena.lvl_equiv(im_lhs, im_rhs),
        "[M-01] LevelNorm must prove imax(u0, imax(u1, u2)) ≡ imax(max(u0, u1), u2)"
    );
}

#[test]
fn tattler1_c07_odd_hash_alloc_req_ptr_merkle_open_forgery_traps() {
    // `[C-07]` (`zlMerkleOpenSrc`, `R_2`): callers allocate `reqPtr` via `SP.hashAlloc`, which
    // constrains `mem[reqPtr]` and `mem[reqPtr ^ 1]` without enforcing `bit0(reqPtr) == 0`.
    // If an adversarial prover chooses an odd `reqPtr = 2k + 1` (`7`), `SP.hashAlloc` stores
    // `(expRootPtr, 0)` at `reqPtr ^ 1 = 6`, while `reqPtr + 1 = 8` is unconstrained arena memory.
    // Verify that `R_2` (`merkle_open`) reads `reqPtr ^ 1 = 6` (`real_root_ptr`) — NOT `reqPtr + 1 = 8`
    // (`forged_leaf_ptr`) — trapping on the forged leaf in BOTH `zklean_semvm` and `zkhol_semvm`!
    let mut ar = ArenaBuilder::new();
    let real_root_ptr = ar.alloc_even_quad([0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888]);
    let forged_leaf_ptr = ar.alloc_even_quad([0xDEAD_BEEF, 0xCAFE_BABE, 0xF00D_FACE, 0xBAD0_C0DE]);
    ar.align_even();
    let even_partner = ar.alloc_pair(real_root_ptr, 0);
    let odd_req_ptr = ar.alloc_pair(0, 0); // depth=0, idx=0, pathPtr=0 at odd cell 7
    let plus_one_unconstrained = ar.alloc_pair(forged_leaf_ptr, 0); // cell 8 = odd_req_ptr + 1
    assert_eq!(odd_req_ptr & 1, 1);
    assert_eq!(odd_req_ptr ^ 1, even_partner);
    assert_eq!(odd_req_ptr + 1, plus_one_unconstrained);
    let arena_words = ar.finish();

    for (label, prog) in [
        ("zklean_semvm", zklean_semvm_program()),
        ("zkhol_semvm", zkhol_semvm_program()),
    ] {
        let forged_exec = prog
            .execute(2, forged_leaf_ptr, odd_req_ptr, 1 << 16, [0u64; 4], arena_words.clone())
            .expect("sem_vm execute");
        assert_eq!(
            forged_exec.statement.outcome,
            SemOutcome::Trap,
            "[C-07] {label} R_2 merkle_open must trap on odd reqPtr + 1 forged root"
        );

        let honest_odd_exec = prog
            .execute(2, real_root_ptr, odd_req_ptr, 1 << 16, [0u64; 4], arena_words.clone())
            .expect("sem_vm execute");
        assert_eq!(
            honest_odd_exec.statement.outcome,
            SemOutcome::Ok,
            "[C-07] {label} R_2 merkle_open must accept honest expRootPtr at reqPtr ^ 1"
        );
    }
}

#[test]
fn zolean_seal_r10_hash_equiv_cell2_relocation_exploit_traps_and_entry_arg0_pinned() {
    // 1. Direct `R_10` (`sub = 10`, `HashEquiv`) exploit test:
    //    Relocate the root header away from cell 2, plant `ehR` (the hash of `E[rhs]`) directly
    //    at cells 2 and 3 (where `eL == 0` would read `0 + 2 = 2` if `useEL` were disabled!),
    //    and invoke `R_10 sub = 10` with `lhs = 0` (`Sort 0`) != `rhs = 1` (`Sort 1`).
    //    Because `R_10` unconditionally opens `E[lhs]` via `R_12`, `ehL` reads `E[0].hash != E[1].hash`
    //    and MUST TRAP. Honest `lhs != rhs` with equal hashes (e.g., `Sort 0` vs `OpaqueSubterm`
    //    of `Sort 0`) MUST PASS.
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0)];
    let exprs_bad = vec![ZoleanExprKind::Sort(0), ZoleanExprKind::Sort(1)];
    let tmp_wit = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs_bad,
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 1,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cert_lvls = tmp_wit.certify_levels().expect("cert lvls");
    let cert_bad = tmp_wit.certify_exprs(&cert_lvls).expect("cert exprs");
    assert_ne!(cert_bad[0].expr_hash, cert_bad[1].expr_hash);

    let env_opaque = HolographicEnv::build(vec![ZoleanEnvEntry::OpaqueSubterm {
        summary_lo32: OPAQUE_SUBTERM_SUMMARY_LO32,
        expr_hash: cert_bad[1].expr_hash,
    }]);

    // Build a minimal arena with cells 2/3 planted with `cert_bad[1].expr_hash` (`ehR`) and
    // everything else allocated after cell 16 (relocating the root/bundle well away from cell 2).
    let mut ar = ArenaBuilder::new();
    while ar.words.len() < 32 {
        ar.words.push(0);
    }
    ar.words[4] = cert_bad[1].expr_hash[0]; // cell 2 word 0
    ar.words[5] = cert_bad[1].expr_hash[1]; // cell 2 word 1
    ar.words[6] = cert_bad[1].expr_hash[2]; // cell 3 word 0
    ar.words[7] = cert_bad[1].expr_hash[3]; // cell 3 word 1

    let mut expr_ptrs = Vec::new();
    for e in &cert_bad {
        let ep = ar.alloc_even_words(&[
            e.mword,
            e.d1,
            e.kids,
            e.aux,
            e.expr_hash[0],
            e.expr_hash[1],
            e.expr_hash[2],
            e.expr_hash[3],
        ]);
        // `R_12: open_entry` reads `(_, tabDPtr) <- consRead (exprCertArr + idx)`.
        expr_ptrs.push((0, ep));
    }
    let expr_arr = ar.alloc_pairs(&expr_ptrs);
    // `R_13` reads the typing of the left side from the certified fact table: rank 1,
    // `⊢ E[lhs] : E[1]`, one row for each left side below.
    let g_empty = u64::from(EMPTY_CTX_SENTINEL);
    let mut cut_ptrs = Vec::new();
    for lhs in 0..2 {
        cut_ptrs.push((0, ar.alloc_even_quad([1 | (1 << 32), pack32(g_empty, 0), pack32(lhs, 1), 0])));
    }
    let cut_arr = ar.alloc_pairs(&cut_ptrs);
    let ty_specs = [ar.alloc_pair(1, 0), ar.alloc_pair(1 | (1 << 8), 0)];
    let counts_word = ((cert_bad.len() as u64) << 16) | ((cut_ptrs.len() as u64) << 32);
    // Bundle layout read by `R_12`:
    // +2: `(lvlCertArr, exprCertArr)`, +10: `(_, countsWord)` (`nE = (countsWord >> 16) & 0xFFFF`).
    let bundle_ptr = ar.alloc_even_words(&[
        0, 0,
        0, 0,
        0, expr_arr, // +2: (lvlCertArr, exprCertArr)
        cut_arr, 0,  // +3: (cutCertArr, _)
        0, 0,
        0, 0,
        0, 0,
        0, 0,
        0, 0,
        0, 0,
        0, counts_word, // +10: (_, countsWord)
        0, 0,
    ]);
    assert!(bundle_ptr >= 16, "bundle relocated away from cell 2");

    // `R_10` advice for `sub = 10` (`HashEquiv`), `cls = 0`, `g = EMPTY_CTX_SENTINEL`:
    // First, forged `lhs = 0 (Sort 0), rhs = 1 (Sort 1)` with `ehR` planted at cells 2/3 -> MUST TRAP.
    let fw0 = 2u64 << 32; // cls=0, rank=2
    let fw1 = pack32(g_empty, 1); // g = empty, argC = E[1], the type
    let fw2_bad = pack32(0, 1); // lhs = 0 (Sort 0), rhs = 1 (Sort 1)
    let adv_bad = ar.alloc_even_words(&[10, fw0, fw1, fw2_bad, 0, ty_specs[0], 0, 0]);
    // Positive control on the EXACT same relocated bundle: `lhs = 1, rhs = 1` (equal hashes) -> MUST SUCCEED.
    let fw2_same = pack32(1, 1);
    let adv_same = ar.alloc_even_words(&[10, fw0, fw1, fw2_same, 0, ty_specs[1], 0, 0]);
    let arena_words = ar.finish();

    let prog = zklean_semvm_program();
    let exec_same = prog
        .execute(10, adv_same, bundle_ptr, 1 << 18, [0u64; 4], arena_words.clone())
        .expect("execute R_10 sub=10 positive control");
    assert_eq!(
        exec_same.statement.outcome,
        SemOutcome::Ok,
        "R_10 sub=10 positive control (lhs == rhs == 1) on relocated bundle must pass"
    );
    let exec_bad = prog
        .execute(10, adv_bad, bundle_ptr, 1 << 18, [0u64; 4], arena_words)
        .expect("execute R_10 sub=10 forged");
    assert_eq!(
        exec_bad.statement.outcome,
        SemOutcome::Trap,
        "R_10 sub=10 HashEquiv MUST trap when E[lhs].hash != E[rhs].hash even with ehR planted at cells 2/3"
    );

    // Honest `HashEquiv` (`Sort 1` vs `OpaqueSubterm(Sort 1)`) exercised LIVE via `Conv` inside a
    // full `R_0` hiding ZK proof MUST pass, and tampering `entry_arg0` on the resulting `ZoleanCert`
    // MUST be rejected by `verify_with_open_imports`.
    let good_wit = ZoleanWitness {
        levels: vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0), ZoleanLevelKind::Succ(1)],
        exprs: vec![
            ZoleanExprKind::Sort(0),
            ZoleanExprKind::Sort(1),
            ZoleanExprKind::OpaqueSubterm {
                has_fvar: false,
                has_lparam: false,
                is_ctor_nf: false,
                bvar_range: 0,
                fvb: 0,
                expr_hash: cert_bad[1].expr_hash,
                env_idx: 0,
            },
            ZoleanExprKind::Sort(2),
        ],
        facts: ranked(vec![
            // `⊢ Sort 1 : Sort 2`, then `⊢ Sort 1 ≡ Opaque(Sort 1) : Sort 2` (`R_10 sub = 10`, `HashEquiv`)
            ty_sort(1, 3, 1, 2),
            row(0, 1, 2, 3, cong_rule(10, [Some(0), None, None], 1, Some(2), [None; 2])),
            // `⊢ Sort 0 : Sort 1`, moved to `Opaque(Sort 1)` (`R_9 sub = 3`)
            ty_sort(0, 1, 0, 1),
            row(1, 0, 2, 0, eq_rule(3, 2, Some(1))),
        ]),
        goal_fact_idx: 3,
        goal_expr_idx: 2,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    good_wit
        .execute(&env_opaque)
        .expect("honest R_10 sub=10 HashEquiv (Sort 1 == Opaque(Sort 1)) via Conv must pass");
    let cert = ZoleanCert::prove_zklean_zk_with_fixed_seed_for_testing(
        &env_opaque,
        &good_wit,
        BinZkProfile::Standard128,
        seed(0x41),
    )
    .expect("prove honest HashEquiv cert");
    assert_eq!(cert.entry_arg0, 2);
    cert.verify_closed(
        &env_opaque.env_root,
        &cert.goal_expr_hash,
        BinZkProfile::Standard128,
        BinTarget::Qrom128,
    )
    .expect("honest cert verifies");
    let mut relocated_cert = cert.clone();
    relocated_cert.entry_arg0 = 16;
    assert!(
        relocated_cert
            .verify_closed(
                &env_opaque.env_root,
                &cert.goal_expr_hash,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .is_err(),
        "verify_with_open_imports MUST reject tampered entry_arg0 != 2"
    );
}

#[test]
fn zolean_seal_r14_nat_mul_even_high_word_and_boundary_teeth() {
    // Regression teeth for `R_14: zlCheckNatMulSrc` (`isMul` full mask + `hdr >>> 1 == 0` + `prodHi == 0`):
    // - `(1<<63) * 4 == 0` (`prodLo = 0, prodHi = 2`, EVEN nonzero high word!) -> MUST TRAP!
    // - `(1<<63) * 2 == 0` (`prodLo = 0, prodHi = 1`, ODD nonzero high word!) -> MUST TRAP!
    // - `u64::MAX * u64::MAX == 1` (`prodLo = 1, prodHi = u64::MAX - 1`, EVEN!) -> MUST TRAP!
    // - `u64::MAX + 1 == 0` (`Nat.add` wrap) -> MUST TRAP!
    // - `u64::MAX * 1 == u64::MAX` (previously broken by `!isMul = 0xFFFF_FFFF_FFFF_FFFE`!) -> MUST PASS!
    // - `u64::MAX * 0 == 0` -> MUST PASS!
    // - `(1<<32) * ((1<<32) - 1)` -> MUST PASS!
    // - `u64::MAX + 0 == u64::MAX` -> MUST PASS!
    // - `hdr = 2` (nonzero upper bits in `R_14` header) -> MUST TRAP!
    const NAT_ID: u64 = 1;
    const ZERO_ID: u64 = 2;
    const SUCC_ID: u64 = 3;
    const ADD_ID: u64 = 4;
    const MUL_ID: u64 = 5;
    let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(0), ZoleanLevelKind::ListNil];
    let constant = |const_id: u64| ZoleanExprKind::Const { const_id, ulst: 2, is_ctor_nf: false, ctor_env_idx: None };
    // `op a b ≡ rhs : Nat` with the typing of `op a b`, beside the goal `⊢ Prop : Type`.
    let nat_op_witness = |op_hash: [u64; 4], is_mul: bool, a: u64, b: u64, rhs: u64| {
        let (op_id, op_entry) = if is_mul { (MUL_ID, 2) } else { (ADD_ID, 1) };
        let mut facts = vec![ty_sort(0, 1, 0, 1)];
        facts.extend(ty_const(1, 2, 10, ZoleanDeclKind::Defn, op_entry, op_hash));
        facts.extend([
            ty_lit(3, 8),
            ty_lit(4, 8),
            ty_app(6, 9, 2, 3),
            ty_app(7, 8, 5, 4),
            kept(row(0, 7, 5, 8, ZoleanFactRule::NatArith { is_mul, lhs_ty: Some(6) })),
        ]);
        ZoleanWitness {
            levels: levels.clone(),
            exprs: vec![
                ZoleanExprKind::Sort(0),       // 0: Prop
                ZoleanExprKind::Sort(1),       // 1: Type 0
                constant(op_id),               // 2: Nat.add or Nat.mul
                ZoleanExprKind::LitNat(a),     // 3: lit a
                ZoleanExprKind::LitNat(b),     // 4: lit b
                ZoleanExprKind::LitNat(rhs),   // 5: lit rhs
                ZoleanExprKind::App(2, 3),     // 6: op a
                ZoleanExprKind::App(6, 4),     // 7: (op a) b
                constant(NAT_ID),              // 8: Nat
                ZoleanExprKind::ForallE(8, 8), // 9: Nat -> Nat
                ZoleanExprKind::ForallE(8, 9), // 10: Nat -> Nat -> Nat
            ],
            facts: ranked(facts),
            goal_fact_idx: 0,
            goal_expr_idx: 1,
            bus_ports: Vec::new(),
            nat_env_idx: Some((0usize, [NAT_ID, ZERO_ID, SUCC_ID, ADD_ID, MUL_ID])),
            reflect: None,
        }
    };
    let shape = nat_op_witness([0; 4], false, 0, 0, 0);
    let op_hash = shape.certify_exprs(&shape.certify_levels().unwrap()).unwrap()[10].expr_hash;
    let op_typing =
        |const_id| ZoleanEnvEntry::DeclTyping { const_id, num_us: 0, decl_kind: ZoleanDeclKind::Defn, raw_hash: op_hash };
    let env = HolographicEnv::build(vec![
        ZoleanEnvEntry::NatConfig {
            nat_id: NAT_ID,
            zero_id: ZERO_ID,
            succ_id: SUCC_ID,
            add_id: ADD_ID,
            mul_id: MUL_ID,
        },
        op_typing(ADD_ID),
        op_typing(MUL_ID),
    ]);
    let run_nat_op = |is_mul: bool, a: u64, b: u64, rhs: u64| -> Result<(), ZoleanError> {
        nat_op_witness(op_hash, is_mul, a, b, rhs).execute(&env).map(|_| ())
    };

    let trapped = Err(ZoleanError::ExecutionTrapped(SemOutcome::Trap));
    // Negative exploit teeth (even & odd high words + add overflow):
    assert_eq!(run_nat_op(true, 1u64 << 63, 4, 0), trapped, "2^63 * 4 = 0 (prodHi=2, even!) MUST trap");
    assert_eq!(run_nat_op(true, 1u64 << 63, 2, 0), trapped, "2^63 * 2 = 0 (prodHi=1, odd) MUST trap");
    assert_eq!(run_nat_op(true, u64::MAX, u64::MAX, 1), trapped, "u64::MAX * u64::MAX = 1 MUST trap");
    assert_eq!(run_nat_op(true, 1u64 << 32, 1u64 << 32, 0), trapped, "2^32 * 2^32 = 0 MUST trap");
    assert_eq!(run_nat_op(false, u64::MAX, 1, 0), trapped, "u64::MAX + 1 = 0 MUST trap");
    assert_eq!(run_nat_op(true, 7, 6, 43), trapped, "7 * 6 = 43 MUST trap");

    // Positive max-non-overflowing boundary tests:
    assert_eq!(run_nat_op(true, u64::MAX, 1, u64::MAX), Ok(()), "u64::MAX * 1 MUST pass");
    assert_eq!(run_nat_op(true, 1, u64::MAX, u64::MAX), Ok(()), "1 * u64::MAX MUST pass");
    assert_eq!(run_nat_op(true, u64::MAX, 0, 0), Ok(()), "u64::MAX * 0 MUST pass");
    let big_prod = (1u64 << 32) * ((1u64 << 32) - 1);
    assert_eq!(run_nat_op(true, 1u64 << 32, (1u64 << 32) - 1, big_prod), Ok(()), "2^32 * (2^32-1) MUST pass");
    assert_eq!(run_nat_op(false, u64::MAX, 0, u64::MAX), Ok(()), "u64::MAX + 0 MUST pass");

    // Nonzero upper bits in `hdr` (`hdr = 2`, `hdr >>> 1 != 0`) MUST trap in `R_14`:
    let wit_ok = nat_op_witness(op_hash, false, 3, 4, 7);
    let mut ar = ArenaBuilder::new();
    let packed = wit_ok.pack_bundle_into_arena(&env, &mut ar, &[]).expect("pack bundle");
    let mut arena_hdr2 = ar.finish();
    // Locate the advice cell of the `NatArith` fact (rank 8) by its four leading words.
    let target = [0, 8u64 << 32, pack32(u64::from(EMPTY_CTX_SENTINEL), 8), pack32(7, 5)];
    let at = (0..arena_hdr2.len().saturating_sub(4))
        .step_by(2)
        .find(|&i| arena_hdr2[i..i + 4] == target)
        .expect("located R_14 advice cell");
    let run_r14 = |arena: Vec<u64>| {
        let exec = zklean_semvm_program()
            .execute(14, (at / 2) as u64, packed.bundle_ptr, 1 << 20, [0u64; 4], arena)
            .expect("run R_14");
        exec.statement.outcome
    };
    let exec_hdr2 = {
        arena_hdr2[at] = 2; // invalid `hdr` with `hdr >>> 1 != 0`
        run_r14(arena_hdr2)
    };
    assert_eq!(exec_hdr2, SemOutcome::Trap, "R_14 must trap on hdr >>> 1 != 0");

    // Non-`Nat` equation type `cField = Prop` (even with `lhs_ty` matching `cField`) MUST trap in `R_14`:
    let mut bad_ty_wit = nat_op_witness(op_hash, false, 3, 4, 7);
    let bad_ty_hash = bad_ty_wit
        .certify_exprs(&bad_ty_wit.certify_levels().unwrap())
        .unwrap()[0]
        .expr_hash;
    // Forge an ambient typing `Nat.add 3 4 : Prop` via `DeclTyping` on a fresh `bad : Prop` + `Delta` (`bad := Nat.add 3 4`),
    // then invoke `R_14` with `cField = Prop` (expr 0): `R_14` must refuse any type other than `Expr.const natId []`!
    bad_ty_wit.exprs.push(constant(99)); // 11: bad
    let ce_bad = bad_ty_wit
        .certify_exprs(&bad_ty_wit.certify_levels().unwrap())
        .unwrap();
    let bad_env = HolographicEnv::build(vec![
        ZoleanEnvEntry::NatConfig {
            nat_id: NAT_ID,
            zero_id: ZERO_ID,
            succ_id: SUCC_ID,
            add_id: ADD_ID,
            mul_id: MUL_ID,
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 99,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Defn,
            raw_hash: bad_ty_hash,
        },
        ZoleanEnvEntry::DeclDelta {
            const_id: 99,
            num_us: 0,
            raw_hash: ce_bad[7].expr_hash,
        },
    ]);
    let mut bad_facts = vec![ty_sort(0, 1, 0, 1)]; // F[0]: Prop : Type 0
    bad_facts.extend(ty_const(1, 11, 0, ZoleanDeclKind::Defn, 1, bad_ty_hash)); // F[1..=2]: bad : Prop
    bad_facts.push(ZoleanFactStep {
        rank: 0,
        cls: 7,
        n3_or_cut: 0,
        op_tag: 0,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: 0,
        a_expr: 11,
        b_expr: 7,
        f3_lo: 0,
        f3_hi: 0,
        force_cut: false,
        rule: ZoleanFactRule::CiteEnv {
            sub: 1,
            decl_kind: ZoleanDeclKind::Defn,
            env_idx: 2,
            raw_hash: ce_bad[7].expr_hash,
            poly_prem: None,
        },
    }); // F[3]: delta bad := Nat.add 3 4
    bad_facts.push(row(0, 11, 7, 0, eq_rule(5, 3, Some(2)))); // F[4]: bad ≡ Nat.add 3 4 : Prop
    bad_facts.push(row(1, 7, 0, 0, eq_rule(8, 4, None))); // F[5]: Nat.add 3 4 : Prop
    bad_facts.push(kept(row(
        0,
        7,
        5,
        0,
        ZoleanFactRule::NatArith { is_mul: false, lhs_ty: Some(5) },
    ))); // F[6]: Nat.add 3 4 ≡ 7 : Prop (MUST TRAP!)
    bad_ty_wit.facts = ranked(bad_facts);
    assert_eq!(
        bad_ty_wit.execute(&bad_env).err(),
        Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
        "R_14 must trap when cField is Prop instead of Expr.const natId []"
    );
}

#[test]
fn zolean_seal_lvl_leq_beyond_16_params_exact_symbolic() {
    use crate::zolean_export::DagArena;

    let mut arena = DagArena::new();
    let params: Vec<u32> = (0..32u32)
        .map(|p| arena.intern_lvl(ZoleanLevelKind::Param(p)))
        .collect();
    // Build `max(u_0, u_1, ..., u_31)` in forward and reverse orders (32 > 16 params!).
    let mut fwd = params[0];
    for &p in &params[1..] {
        fwd = arena.intern_lvl(ZoleanLevelKind::Max(fwd, p));
    }
    let mut rev = params[31];
    for &p in params[..31].iter().rev() {
        rev = arena.intern_lvl(ZoleanLevelKind::Max(rev, p));
    }
    assert!(arena.lvl_equiv(fwd, rev), "32-param max commutativity must hold without 16-param truncation");

    // 17-param `imax` vs `max`: `imax(u_0, u_20) <= max(u_0, u_20)` holds, reverse fails!
    let im_0_20 = arena.intern_lvl(ZoleanLevelKind::Imax(params[0], params[20]));
    let mx_0_20 = arena.intern_lvl(ZoleanLevelKind::Max(params[0], params[20]));
    assert!(arena.lvl_leq(im_0_20, mx_0_20));
    assert!(!arena.lvl_leq(mx_0_20, im_0_20));

    // Nested `imax(u_0, imax(u_17, u_25)) ≡ imax(max(u_0, u_17), u_25)` with >16 params!
    let im_17_25 = arena.intern_lvl(ZoleanLevelKind::Imax(params[17], params[25]));
    let lhs = arena.intern_lvl(ZoleanLevelKind::Imax(params[0], im_17_25));
    let mx_0_17 = arena.intern_lvl(ZoleanLevelKind::Max(params[0], params[17]));
    let rhs = arena.intern_lvl(ZoleanLevelKind::Imax(mx_0_17, params[25]));
    assert!(arena.lvl_equiv(lhs, rhs), "exact symbolic imax associativity across params 0, 17, 25");

    // `imax(max(u_24+1, u_25), u_24) != imax(u_24+1, u_24)` (counterexample: u_24 = 1, u_25 = 5).
    let u24_p1 = arena.intern_lvl(ZoleanLevelKind::Succ(params[24]));
    let mx_24_25 = arena.intern_lvl(ZoleanLevelKind::Max(u24_p1, params[25]));
    let ce_lhs = arena.intern_lvl(ZoleanLevelKind::Imax(mx_24_25, params[24]));
    let ce_rhs = arena.intern_lvl(ZoleanLevelKind::Imax(u24_p1, params[24]));
    assert!(!arena.lvl_equiv(ce_lhs, ce_rhs), "must distinguish imax(max(u24+1,u25),u24) from imax(u24+1,u24)");
}

#[test]
fn zolean_seal_malformed_zlface_zlwit_handle_tables_return_err_no_panic() {
    let empty_ctors = BTreeSet::new();
    // 1. Out-of-bounds `u32::MAX` handle on ZLWIT fact table MUST return `Err`, never panic!
    let mut bad_tables = ZkLeanTables::parse(DEFAULT_WIT).expect("parse default wit");
    let last_f = bad_tables.tables[2].len() - 1;
    bad_tables.tables[2][last_f].1[10] = u32::MAX as u64;
    assert!(
        ZoleanWitness::from_zlwit(&bad_tables, &empty_ctors).is_err(),
        "from_zlwit must reject u32::MAX handle cleanly"
    );

    // 2. Truncated expression table referenced by an existing fact MUST return `Err`, never panic!
    let mut trunc_tables = ZkLeanTables::parse(DEFAULT_WIT).expect("parse default wit");
    trunc_tables.tables[1].truncate(1);
    assert!(
        ZoleanWitness::from_zlwit(&trunc_tables, &empty_ctors).is_err(),
        "from_zlwit must reject truncated expr table cleanly"
    );

    // 3. Out-of-bounds `u32::MAX` level/expr handles in ZLFACE raw tables MUST return `Err`, never panic!
    let bad_l_words = [1u64, u32::MAX as u64, 0, 0]; // Succ(u32::MAX)
    assert!(
        HolographicEnv::from_zlface_tables(&bad_l_words, &[], &[], &empty_ctors).is_err(),
        "from_zlface_tables must reject out-of-bounds level handle"
    );
    let ok_l_words = [0u64, 0, 0, 0]; // Zero
    let bad_e_words = [2u64, 0, 0, 0, 0, 0, u32::MAX as u64, 0, 0, 0]; // Sort(r[6] = u32::MAX)
    assert!(
        HolographicEnv::from_zlface_tables(&ok_l_words, &bad_e_words, &[], &empty_ctors).is_err(),
        "from_zlface_tables must reject out-of-bounds expr level handle"
    );
}

#[test]
fn zolean_seal_spend_iter_u64_max_is_constant_time() {
    for budget in [u64::MAX, u64::MAX - 1] {
        let out = eval_upgrade_code_step(
            UpgradeCode::FLOOR_CODE,
            TabState { expired: false, budget },
            TabCall::SpendN(u64::MAX),
        );
        assert_eq!(out, TabState { expired: false, budget: 0 });
    }
}

/// `eval_upgrade_code_step` against `Refines` and `Live` of `PanZk.ZkLean.UpgradeFloor` on small tabs: the codes that
/// Lean proves the floor of (`newCode`, `floorCode`) pass, and those it refutes (`deadCode`, `badCode`) do not.
#[test]
fn the_step_of_an_upgrade_code_is_the_one_its_floor_is_about() {
    let calls = [TabCall::Spend, TabCall::Expire, TabCall::SpendN(0), TabCall::SpendN(1), TabCall::SpendN(3)];
    let floor = |s: TabState, call| match (s.expired, call) {
        (true, _) => s,
        (false, TabCall::Spend) => TabState { budget: s.budget.saturating_sub(1), ..s },
        (false, TabCall::Expire) => TabState { expired: true, ..s },
        (false, TabCall::SpendN(k)) => (0..k).fold(s, |s, _| TabState { budget: s.budget.saturating_sub(1), ..s }),
    };
    let keeps_floor = |code: UpgradeCode| {
        let step = |s, call| eval_upgrade_code_step(code, s, call);
        (0..5).all(|budget| {
            let live = TabState { expired: false, budget };
            [live, TabState { expired: true, budget }]
                .into_iter()
                .all(|s| calls.iter().all(|&c| step(s, c) == floor(s, c) || step(s, c) == s))
                && step(live, TabCall::Expire) == TabState { expired: true, budget }
                && step(TabState { expired: false, budget: budget + 1 }, TabCall::Spend) == live
        })
    };
    assert!(keeps_floor(UpgradeCode::NEW_CODE) && keeps_floor(UpgradeCode::FLOOR_CODE));
    assert!(!keeps_floor(UpgradeCode::DEAD_CODE) && !keeps_floor(UpgradeCode::BAD_CODE));
    let all: BTreeSet<_> = UpgradeCode::all().collect();
    assert_eq!(all.len(), 625);
}

#[test]
fn persistent_environment_matches_dense_roots_and_every_opening() {
    // Independent small dense oracle, including paths into both kinds of padding.
    fn check(env: &HolographicEnv, entries: &[ZoleanEnvEntry]) {
        let mut level: Vec<_> = entries.iter().map(ZoleanEnvEntry::leaf_hash).collect();
        level.resize(level.len().next_power_of_two(), [0; 4]);
        let mut paths = vec![Vec::new(); level.len()];
        let mut depth = 0;
        while level.len() > 1 {
            for (i, path) in paths.iter_mut().enumerate() {
                path.push(level[(i >> depth) ^ 1]);
            }
            level = level.chunks_exact(2).map(|pair| {
                let [a, b, c, d] = pair[0];
                let [e, f, g, h] = pair[1];
                ts12([a, b, c, d, e, f, g, h])
            }).collect();
            depth += 1;
        }
        assert_eq!(env.depth(), depth);
        assert_eq!(env.merkle_root(), level[0]);
        let [a, b, c, d] = level[0];
        let (n, h) = (entries.len() as u64, depth as u64);
        let lo = ts12([DOM_ENV_ROOT, h, n, a, b, c, d, 0]);
        let hi = ts12([DOM_ENV_ROOT ^ 1, a, b, c, d, n, h, lo[0]]);
        assert_eq!(digest48_to_words(&env.env_root), [lo[0], lo[1], lo[2], lo[3], hi[0], (hi[1] & !255) | h]);
        assert_eq!(env.entries.len(), entries.len());
        assert!(env.entries.iter().eq(entries));
        assert!(env.entries.get(entries.len()).is_none());
        for (i, path) in paths.iter().enumerate() {
            assert_eq!(&env.path(i), path, "leaf {i}, depth {h}");
            assert_eq!(env.entries.get(i), entries.get(i));
        }
    }

    let leaf = |i| ZoleanEnvEntry::DeclTyping {
        const_id: i, num_us: 0, decl_kind: ZoleanDeclKind::Ctor, raw_hash: [i; 4],
    };
    let mut entries = vec![leaf(1)];
    let mut env = HolographicEnv::build(entries.clone());
    assert!(env.extend_with_delta_leaves(&[]).is_err());
    check(&env, &entries);
    // Lift the base, then the delta, with a repeated constructor in a later block.
    for delta in [vec![leaf(2), leaf(3), leaf(4)], vec![leaf(1)], vec![leaf(5), leaf(6)]] {
        let (next, start) = env.extend_with_delta_leaves(&delta).unwrap();
        assert_eq!(start, entries.len().max(delta.len()).next_power_of_two());
        assert!(Arc::ptr_eq(&env.entries.blocks[0], &next.entries.blocks[0]));
        if let Some(old) = &env.merkle.children {
            let left = &next.merkle.children.as_ref().unwrap()[0];
            assert!(Arc::ptr_eq(old, left.children.as_ref().unwrap()));
        }
        check(&env, &entries);
        entries.resize(start, ZoleanEnvEntry::EmptyPad);
        entries.extend(delta);
        check(&next, &entries);
        env = next;
    }
    assert_eq!(env.find_entry_index(&leaf(1)), Some(0));
    assert_eq!(env.find_entry_index(&ZoleanEnvEntry::EmptyPad), None);
    assert_eq!(env.find_ctor_zero_index(6), Ok(17));
    let (fork, _) = env.extend_with_single_leaf(ZoleanEnvEntry::DeclTyping {
        const_id: 1, num_us: 0, decl_kind: ZoleanDeclKind::Ctor, raw_hash: [99; 4],
    });
    assert!(fork.find_ctor_zero_index(1).is_err());
    assert_eq!(env.find_ctor_zero_index(1), Ok(0));
}

#[test]
fn last_custom_environment_depth_matches_the_book() {
    // R_23 requires baseDepth < 29. Keep the last valid root with 30 real
    // leaves, including the initial one, despite its 2^28 + 1 logical slots.
    let leaf = ZoleanEnvEntry::OpaqueSubterm { summary_lo32: OPAQUE_SUBTERM_SUMMARY_LO32, expr_hash: [7; 4] };
    let mut env = HolographicEnv::build(vec![leaf.clone()]);
    for d in 0..29 {
        let (next, idx) = env.extend_with_single_leaf(leaf.clone());
        assert_eq!(idx, 1usize << d);
        assert_eq!(&next.path(0)[..d], env.path(0));
        env = next;
    }
    assert_eq!(env.depth(), 29);
    assert_eq!(env.entries.len(), (1 << 28) + 1);
    assert_eq!(env.entries.stored().count(), 30);
    assert_eq!(env.entries[1 << 28], leaf);
    assert!(env.extend_with_delta_leaves(&[leaf]).is_err());
}

#[test]
fn zolean_seal_holographic_env_indexed_lookup_and_conflict_detection() {
    // 1. O(1) lookup across 4096 entries.
    let mut entries = Vec::with_capacity(4096);
    for i in 0..4096u64 {
        entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: 10_000 + i,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Ctor,
            raw_hash: [i, i.wrapping_mul(3), i ^ 0x5555, 7],
        });
    }
    let env = HolographicEnv::build(entries.clone());
    for i in [0usize, 1, 1024, 4095] {
        assert_eq!(env.find_entry_index(&entries[i]), Some(i));
        assert_eq!(env.find_ctor_zero_index(10_000 + i as u64).unwrap(), i);
    }
    assert_eq!(env.find_entry_index(&ZoleanEnvEntry::EmptyPad), None);

    // 2. Conflicting duplicate `Ctor` registration MUST return `Err` instead of silently picking first.
    let conflict_env = HolographicEnv::build(vec![
        ZoleanEnvEntry::DeclTyping {
            const_id: 77,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Ctor,
            raw_hash: [1, 2, 3, 4],
        },
        ZoleanEnvEntry::DeclTyping {
            const_id: 77,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Ctor,
            raw_hash: [9, 8, 7, 6],
        },
    ]);
    assert!(
        conflict_env.find_ctor_zero_index(77).is_err(),
        "conflicting duplicate Ctor entries must be rejected"
    );
}

#[test]
fn zolean_seal_unified_canonical_ast_level_encoder_kat_parity() {
    use crate::zolean_export::DagArena;

    // Exercise EVERY `ZoleanLevelKind` variant (`0..=6`) and EVERY `ZoleanExprKind` variant (`0..=10`)
    // across `DagArena` and `ZoleanWitness::certify_{levels,exprs}`, verifying exact bit-for-bit parity!
    let mut arena = DagArena::new();
    let l_zero = arena.zero_lvl; // 0: Zero
    let l_nil = arena.nil_ulst; // 1: ListNil
    let l_one = arena.intern_lvl(ZoleanLevelKind::Succ(l_zero)); // 2: Succ
    let l_p0 = arena.intern_lvl(ZoleanLevelKind::Param(0)); // 3: Param
    let l_max = arena.intern_lvl(ZoleanLevelKind::Max(l_one, l_p0)); // 4: Max
    let l_imax = arena.intern_lvl(ZoleanLevelKind::Imax(l_max, l_zero)); // 5: Imax
    let l_cons = arena.intern_lvl(ZoleanLevelKind::ListCons(l_one, l_nil)); // 6: ListCons

    let e_prop = arena.prop_expr; // 0: Sort
    let e_bv = arena.intern_expr(ZoleanExprKind::Bvar(3)); // Bvar
    let e_fv = arena.intern_expr(ZoleanExprKind::Fvar(9)); // Fvar
    let e_const = arena.intern_expr(ZoleanExprKind::Const {
        const_id: 42,
        ulst: l_cons,
        is_ctor_nf: false,
        ctor_env_idx: None,
    }); // Const
    let e_app = arena.intern_expr(ZoleanExprKind::App(e_const, e_bv)); // App
    let e_lam = arena.intern_expr(ZoleanExprKind::Lam(e_prop, e_app)); // Lam
    let e_pi = arena.intern_expr(ZoleanExprKind::ForallE(e_prop, e_fv)); // ForallE
    let e_let = arena.intern_expr(ZoleanExprKind::LetE(e_prop, e_lam, e_pi)); // LetE
    let e_lit = arena.intern_expr(ZoleanExprKind::LitNat(12345)); // LitNat
    let e_proj = arena.intern_expr(ZoleanExprKind::Proj { struct_id: 7, field_idx: 2, expr: e_let }); // Proj
    let opaque_h = arena.exprs[e_lit as usize].hash256;
    let _e_op = arena.register_opaque_subterm(opaque_h, 0, Some(e_lit)); // OpaqueSubterm
    let _ = (l_imax, e_proj);

    let wit = ZoleanWitness {
        levels: arena.levels.iter().map(|l| l.kind).collect(),
        exprs: arena.exprs.iter().map(|e| e.kind).collect(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: 0,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cert_lvls = wit.certify_levels().expect("certify all level variants");
    assert_eq!(cert_lvls.len(), arena.levels.len());
    for (i, (al, cl)) in arena.levels.iter().zip(cert_lvls.iter()).enumerate() {
        assert_eq!(al.hash256, cl.hash, "level {i} hash256 parity");
        assert_eq!(al.has_param, cl.has_param != 0, "level {i} has_param parity");
        assert_eq!(al.lval, cl.lval, "level {i} lval parity");
    }

    let cert_exprs = wit.certify_exprs(&cert_lvls).expect("certify all expr variants");
    assert_eq!(cert_exprs.len(), arena.exprs.len());
    for (i, (ae, ce)) in arena.exprs.iter().zip(cert_exprs.iter()).enumerate() {
        assert_eq!(ae.hash256, ce.expr_hash, "expr {i} hash256 parity");
        assert_eq!(ae.bvar_range, ((ce.mword >> 16) & 0xFFFF) as u16, "expr {i} bvar_range parity");
        assert_eq!(ae.fvb, (ce.mword >> 32) as u32, "expr {i} fvb parity");
        assert_eq!(ae.has_fvar, ((ce.mword >> 8) & 1) != 0, "expr {i} has_fvar parity");
        assert_eq!(ae.has_lparam, ((ce.mword >> 9) & 1) != 0, "expr {i} has_lparam parity");
        assert_eq!(ae.is_ctor_nf, ((ce.mword >> 10) & 1) != 0, "expr {i} is_ctor_nf parity");
    }
}

/// An interface whose definitions go round is refused: Lean `PanZk.ZkLean.EnvGrounded.loop_joins`.
#[test]
fn an_interface_that_defines_a_constant_by_itself_is_refused() {
    let expr = |tag: u64, d1: u64, a: u64, b: u64| [tag, d1, a, b, 0, 0, 0, 0, 0, 0];
    let unfold = |c: u64, value: u64| {
        let mut r = [0u64; 17];
        (r[0], r[9], r[10]) = (7, c, value);
        r
    };
    // The constants 2, 3 and 4, and `2 3`, `2 4`.
    let exprs = [expr(3, 2, 0, 0), expr(3, 3, 0, 0), expr(3, 4, 0, 0), expr(4, 0, 0, 1), expr(4, 0, 0, 2)].concat();
    let env = |facts: &[[u64; 17]]| HolographicEnv::from_zlface_tables(&[], &exprs, &facts.concat(), &BTreeSet::new());
    // 3 := 2 4 and 4 := 2; then 3 := 2 3; then 3 := 2 4 and 4 := 2 3.
    assert!(env(&[unfold(1, 4), unfold(2, 0)]).is_ok());
    assert!(matches!(env(&[unfold(1, 3)]), Err(ZoleanError::InvalidWitness(m)) if m.contains("unfolds to itself")));
    assert!(matches!(env(&[unfold(1, 4), unfold(2, 3)]), Err(ZoleanError::InvalidWitness(m)) if m.contains("unfolds to itself")));
}
