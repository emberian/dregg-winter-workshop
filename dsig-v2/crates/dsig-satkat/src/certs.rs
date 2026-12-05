//! The `dsig-certs` descriptors. Every witness is filled by `dsig-certs`' own builders
//! (`DatalogCircuit::witness`, `StratCircuit::witness`, `FarkasCircuit::witness`,
//! `NfaAbsenceCircuit::witness`, `TropicalDualCircuit::witness`) on the honest instances and the
//! forged certificates of `dsig-certs/tests/{datalog,stratified,lp_circuits,nfa_absence,regex}.rs`.
//! A test there that re-verifies one proof against changed public inputs (another goal, another
//! EDB) becomes a case here whose public columns are the crate's `public_columns` of the changed
//! instance over the honest committed columns.
//!
//! The Horn fixtures (`dsig_certs::horn`) are datalog circuits too. Their statements (word, Kripke
//! structure, term DAG) go through the crate's `statement` builders, and their witnesses through
//! `DatalogCircuit::witness` (least fixpoint, ranked) or `horn::build_gfp_witness` (greatest
//! fixpoint, rank-free).

use std::sync::OnceLock;

use dsig_certs::atl_tropical::Edge;
use dsig_certs::buchi_progress::{BuchiGame, BuchiProgressCircuit, Player};
use dsig_certs::datalog::{self, Columns, DatalogCircuit, Fact};
use dsig_certs::farkas_circuit::FarkasCircuit;
use dsig_certs::horn::{self, CfgCertificate, CtlCertificate, ENode, EgraphCertificate, Game, Kripke, NuCtlCertificate, ParityCertificate, build_gfp_witness};
use dsig_certs::linear::{self, Firing, HeapCertificate, Instr, LinearCircuit, Mach, Row};
use dsig_certs::lp_bound_circuit::{LpBoundCircuit, LpBoundStatement, LpBoundWitness};
use dsig_certs::lrat_farkas::Inequality;
use dsig_certs::nfa_absence::{NfaAbsenceCircuit, Trace, akia_class};
use dsig_certs::regex::{ByteClasses, compile_search};
use dsig_certs::stratified::{self, StratCircuit};
use dsig_certs::tropical_circuit::{TropicalAssignment, TropicalDualCircuit, TropicalStatement};
use dsig_field::Fp;
use dsig_field::rng::SplitMix64;
use dsig_piop::{PiopDescriptor, Witness};

use crate::{Breaks, Case, Cols, Entry, mutate};

macro_rules! circuit {
    ($f:ident: $t:ty = $init:expr) => {
        fn $f() -> &'static $t {
            static C: OnceLock<$t> = OnceLock::new();
            C.get_or_init(|| $init)
        }
    };
}

circuit!(buchi: BuchiProgressCircuit = BuchiProgressCircuit::v16_e32_r64());
circuit!(path: DatalogCircuit = DatalogCircuit::path());
circuit!(rbac: DatalogCircuit = DatalogCircuit::rbac());
circuit!(guard: StratCircuit = StratCircuit::guard());
circuit!(tool: StratCircuit = StratCircuit::policy_tool());
circuit!(farkas: FarkasCircuit = FarkasCircuit::r8_v3());
circuit!(kth20: NfaAbsenceCircuit = NfaAbsenceCircuit::kth20());
circuit!(akia: NfaAbsenceCircuit = NfaAbsenceCircuit::akia());
circuit!(tropical: TropicalDualCircuit = TropicalDualCircuit::e16_v8());
circuit!(aws: (NfaAbsenceCircuit, ByteClasses) = aws_circuit());
circuit!(brackets: CfgCertificate = CfgCertificate::brackets());
circuit!(ctl: CtlCertificate = CtlCertificate::ctl_fixture());
circuit!(nu: NuCtlCertificate = NuCtlCertificate::nu_fixture());
circuit!(ring: EgraphCertificate = EgraphCertificate::ring());
circuit!(parity_d1: ParityCertificate = ParityCertificate::d1());
circuit!(parity_d2: ParityCertificate = ParityCertificate::d2());
circuit!(heap: HeapCertificate = HeapCertificate::fixture());
circuit!(lin_cycle: LinearCircuit = LinearCircuit::load(
    LIN_CYCLE_CBOR,
    include_str!("../../dsig-certs/tests/kat/horn_linear_cycle.lprog"),
    include_str!("../../dsig-certs/tests/kat/horn_linear_cycle.pins")
)
.expect("pinned horn_linear_cycle"));
circuit!(lin_cycle_weak: PiopDescriptor = dsig_certs::pinned::load_user(LIN_WEAK_CBOR, &crate::unhex32(LIN_WEAK_PIN).expect("hex pin")).expect("pinned horn_linear_cycle_without_births"));
circuit!(lp_bound: LpBoundCircuit = LpBoundCircuit::r16_v3());
circuit!(gfp_falsifier: DatalogCircuit = horn::load(GFP_FALSIFIER_CBOR, include_str!("../../dsig-certs/tests/kat/horn_ctl_lfp_rules_rank_free.dlprog"), GFP_FALSIFIER_PINS).expect("pinned horn_ctl_lfp_rules_rank_free"));

// The Horn fixtures' bytes, each next to the descriptor pin `lean/scripts/HornFixtures.lean` wrote
// to its `.pins` file (`horn_pinned` checks the two agree and that the crate loaded these bytes).
const CFG_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_cfg_brackets.dsig.cbor");
const CFG_PIN: &str = "8a789a787e3a004aa2168fd8edc6ec743e75c5927bc4a9213a2d79e0aad69d45";
const CTL_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_ctl.dsig.cbor");
const CTL_PIN: &str = "d27d979678407f2c0a86baacebfddefffeb2713a3688a3cba90c0eac106cae17";
const NU_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_ctl_nu.dsig.cbor");
const NU_PIN: &str = "c0eb705dbae21c4ad00476dc77042a9b9465f4d0f118e0ac7ba9dbc0a9dd9b2b";
const RING_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_egraph_ring.dsig.cbor");
const RING_PIN: &str = "110640554932a1aed8369a27e0ec79798655a71bd58cda8af649fbe78d6362f8";
const GFP_FALSIFIER_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_ctl_lfp_rules_rank_free.dsig.cbor");
const GFP_FALSIFIER_PIN: &str = "72d972fb4b1ec0966f07639ca84b7faea4fa091981b6eeeafe133eaa834ce978";
const PARITY_D1_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_parity_d1.dsig.cbor");
const PARITY_D1_PIN: &str = "9e36344facaefe5727eea0fcc8c49e65e1f000cf5ba2c2656e457c8bf3c84176";
const PARITY_D2_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_parity_d2.dsig.cbor");
const PARITY_D2_PIN: &str = "b5bf25fb472d8ae46202986871e233e8faaae0f27cb529f5c1a2584cc667ecd0";
const HEAP_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_linear_heap.dsig.cbor");
const HEAP_PIN: &str = "30a47ebd015cdbcaba51d0d26b77df361312661d6584bbcc9dd2c9240237861c";
const LIN_CYCLE_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_linear_cycle.dsig.cbor");
const LIN_CYCLE_PIN: &str = "ecb243a535ad4f76085e65e6a10ea6922e20d986a0ce7c03940e247adebd1408";
const LIN_WEAK_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/horn_linear_cycle_without_births.dsig.cbor");
const LIN_WEAK_PIN: &str = "f8babc4923e47febba1df1152593d9667afd0444750c80527293d6aa900055d8";
const GFP_FALSIFIER_PINS: &str = include_str!("../../dsig-certs/tests/kat/horn_ctl_lfp_rules_rank_free.pins");

/// The descriptor of a Horn fixture, after checking it is the one pinned as `pin` in its `.pins`
/// file (`pins`).
fn horn_pinned(c: &'static DatalogCircuit, pin: &str, pins: &str) -> &'static PiopDescriptor {
    fixture_pinned(c.descriptor(), pin, pins)
}

fn fixture_pinned(d: &'static PiopDescriptor, pin: &str, pins: &str) -> &'static PiopDescriptor {
    assert_eq!(pins.split_whitespace().next(), Some(pin), "pin constant differs from the .pins file");
    assert_eq!(crate::hex(d.pin()), pin, "the crate loaded other bytes");
    d
}

const AWS_CBOR: &[u8] = include_bytes!("../../dsig-certs/tests/kat/aws_access_key.dsig.cbor");
/// The pin `dsig-certs/tests/regex.rs` loads `aws_access_key` under.
const AWS_PIN: &str = "f5f65a28762bc0af408801eed41d9d23c5810dae5e625698be9e1d13f678585c";

fn aws_circuit() -> (NfaAbsenceCircuit, ByteClasses) {
    let (nfa, classes) = compile_search("AKIA[A-Z0-9]{16}").expect("regex");
    assert_eq!(nfa.to_spec(7), include_str!("../../dsig-certs/tests/kat/aws_access_key.nfa"), "checked-in spec is this regex's spec");
    let pin: [u8; 32] = core::array::from_fn(|i| u8::from_str_radix(&AWS_PIN[2 * i..2 * i + 2], 16).expect("hex pin"));
    (NfaAbsenceCircuit::from_user(AWS_CBOR, &pin, nfa).expect("pinned aws_access_key"), classes)
}

fn cbor(p: dsig_certs::pinned::Pinned) -> &'static [u8] {
    p.artifact().0
}

pub fn entries() -> Vec<Entry> {
    use dsig_certs::pinned::Pinned::*;
    let e = |name, path, cbor, descriptor, cases| Entry { name, path, cbor, heavy: false, descriptor, cases };
    vec![
        e("datalog_path", "crates/dsig-certs/descriptors/datalog_path.dsig.cbor", cbor(DatalogPath), (|| path().descriptor()) as fn() -> _, path_cases as fn() -> _),
        e("buchi_progress", "crates/dsig-certs/descriptors/buchi_progress.dsig.cbor", cbor(BuchiProgress), || buchi().descriptor(), buchi_cases),
        e("datalog_rbac", "crates/dsig-certs/descriptors/datalog_rbac.dsig.cbor", cbor(DatalogRbac), || rbac().descriptor(), rbac_cases),
        e("strat_guard", "crates/dsig-certs/descriptors/strat_guard.dsig.cbor", cbor(StratGuard), || guard().descriptor(), guard_cases),
        e("policy_tool", "crates/dsig-certs/descriptors/policy_tool.dsig.cbor", cbor(PolicyTool), || tool().descriptor(), tool_cases),
        e("farkas_r8_v3", "crates/dsig-certs/descriptors/farkas_r8_v3.dsig.cbor", cbor(FarkasR8V3), || farkas().descriptor(), farkas_cases),
        e("nfa_absence_kth20", "crates/dsig-certs/descriptors/nfa_absence_kth20.dsig.cbor", cbor(NfaAbsenceKth20), || kth20().descriptor(), kth20_cases),
        e("nfa_absence_akia", "crates/dsig-certs/descriptors/nfa_absence_akia.dsig.cbor", cbor(NfaAbsenceAkia), || akia().descriptor(), akia_cases),
        e("tropical_dual_e16_v8", "crates/dsig-certs/descriptors/tropical_dual_e16_v8.dsig.cbor", cbor(TropicalDualE16V8), || tropical().descriptor(), tropical_cases),
        e("aws_access_key", "crates/dsig-certs/tests/kat/aws_access_key.dsig.cbor", AWS_CBOR, || aws().0.descriptor(), aws_cases),
        e(
            "horn_cfg_brackets",
            "crates/dsig-certs/tests/kat/horn_cfg_brackets.dsig.cbor",
            CFG_CBOR,
            || horn_pinned(brackets().circuit(), CFG_PIN, include_str!("../../dsig-certs/tests/kat/horn_cfg_brackets.pins")),
            cfg_cases,
        ),
        e(
            "horn_ctl",
            "crates/dsig-certs/tests/kat/horn_ctl.dsig.cbor",
            CTL_CBOR,
            || horn_pinned(ctl().circuit(), CTL_PIN, include_str!("../../dsig-certs/tests/kat/horn_ctl.pins")),
            ctl_cases,
        ),
        e(
            "horn_ctl_lfp_rules_rank_free",
            "crates/dsig-certs/tests/kat/horn_ctl_lfp_rules_rank_free.dsig.cbor",
            GFP_FALSIFIER_CBOR,
            || horn_pinned(gfp_falsifier(), GFP_FALSIFIER_PIN, GFP_FALSIFIER_PINS),
            gfp_regression_cases,
        ),
        e(
            "horn_ctl_nu",
            "crates/dsig-certs/tests/kat/horn_ctl_nu.dsig.cbor",
            NU_CBOR,
            || horn_pinned(nu().circuit(), NU_PIN, include_str!("../../dsig-certs/tests/kat/horn_ctl_nu.pins")),
            nu_cases,
        ),
        e(
            "horn_egraph_ring",
            "crates/dsig-certs/tests/kat/horn_egraph_ring.dsig.cbor",
            RING_CBOR,
            || horn_pinned(ring().circuit(), RING_PIN, include_str!("../../dsig-certs/tests/kat/horn_egraph_ring.pins")),
            ring_cases,
        ),
        e(
            "horn_parity_d1",
            "crates/dsig-certs/tests/kat/horn_parity_d1.dsig.cbor",
            PARITY_D1_CBOR,
            || horn_pinned(parity_d1().circuit(), PARITY_D1_PIN, include_str!("../../dsig-certs/tests/kat/horn_parity_d1.pins")),
            parity_d1_cases,
        ),
        e(
            "horn_parity_d2",
            "crates/dsig-certs/tests/kat/horn_parity_d2.dsig.cbor",
            PARITY_D2_CBOR,
            || horn_pinned(parity_d2().circuit(), PARITY_D2_PIN, include_str!("../../dsig-certs/tests/kat/horn_parity_d2.pins")),
            parity_d2_cases,
        ),
        e(
            "horn_linear_heap",
            "crates/dsig-certs/tests/kat/horn_linear_heap.dsig.cbor",
            HEAP_CBOR,
            || fixture_pinned(heap().circuit().descriptor(), HEAP_PIN, include_str!("../../dsig-certs/tests/kat/horn_linear_heap.pins")),
            heap_cases,
        ),
        e(
            "horn_linear_cycle",
            "crates/dsig-certs/tests/kat/horn_linear_cycle.dsig.cbor",
            LIN_CYCLE_CBOR,
            || fixture_pinned(lin_cycle().descriptor(), LIN_CYCLE_PIN, include_str!("../../dsig-certs/tests/kat/horn_linear_cycle.pins")),
            lin_cycle_cases,
        ),
        e(
            "horn_linear_cycle_without_births",
            "crates/dsig-certs/tests/kat/horn_linear_cycle_without_births.dsig.cbor",
            LIN_WEAK_CBOR,
            || fixture_pinned(lin_cycle_weak(), LIN_WEAK_PIN, include_str!("../../dsig-certs/tests/kat/horn_linear_cycle_without_births.pins")),
            lin_weak_cases,
        ),
        e("lp_bound_r16_v3", "crates/dsig-certs/descriptors/lp_bound_r16_v3.dsig.cbor", cbor(LpBoundR16V3), || lp_bound().descriptor(), lp_bound_cases),
    ]
}

fn case(name: &'static str, breaks: Breaks, w: Witness<'static>) -> Case {
    Case { name, breaks, cols: Cols::from_witness(&w) }
}

/// `honest` with its public columns replaced by `public` (the same committed columns presented
/// against another instance).
fn restated(honest: &Cols, name: &'static str, breaks: Breaks, public: Columns) -> Case {
    mutate(honest, name, breaks, |c| {
        for (t, col, v) in public {
            *c.column_mut(&t, &col) = v.into_iter().map(Fp::new).collect();
        }
    })
}

// ---- datalog_path, datalog_rbac (`tests/datalog.rs`) ----

fn path_cases() -> Vec<Case> {
    let c = path();
    let p = c.program();
    let edb: Vec<Fact> = [[1, 2], [2, 3], [3, 4], [7, 7]].iter().map(|a| p.fact("edge", a).unwrap()).collect();
    let goal = p.fact("path", &[1, 4]).unwrap();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("derivable"));
    let reversed = datalog::public_columns(p, &edb, &p.fact("path", &[4, 1]).unwrap()).unwrap();
    let mut cut = edb.clone();
    cut[1] = p.fact("edge", &[2, 5]).unwrap();
    let cut = datalog::public_columns(p, &cut, &goal).unwrap();
    vec![
        // `prove_path_round_trip`: the proof of `path(1, 4)` against the goal `path(4, 1)`.
        restated(&honest, "reversed_goal", Breaks::Constraint("logup:goal"), reversed),
        // The derivation of `path(1, 4)` against an EDB whose `edge(2, 3)` became `edge(2, 5)`:
        // the committed head of that EDB row no longer equals its public arguments.
        restated(&honest, "changed_edb_fact", Breaks::Constraint("gate:e_h1"), cut),
    ]
    .into_iter()
    .chain(datalog_committed(&honest, 3))
    .chain([Case::honest(honest)])
    .collect()
}

/// Two committed forgeries of a ranked datalog derivation: [`forged_body_multiplicity`], and the
/// rank-gap table counting a gap no body has.
fn datalog_committed(honest: &Cols, row: usize) -> [Case; 2] {
    [
        forged_body_multiplicity(honest, row),
        mutate(honest, "forged_gap_count", Breaks::Constraint("before:lt0"), |c| {
            let m = c.get("rng", "nl0", 0);
            c.set("rng", "nl0", 0, m + Fp::new(1));
        }),
    ]
}

/// The first body slot's multiplicity of fact row `row` claims one more pull than the rules make.
fn forged_body_multiplicity(honest: &Cols, row: usize) -> Case {
    mutate(honest, "forged_body_multiplicity", Breaks::Constraint("logup:body0"), |c| {
        let m = c.get("fact", "m0", row);
        c.set("fact", "m0", row, m + Fp::new(1));
    })
}

fn rbac_instance() -> (Vec<Fact>, Fact) {
    let p = rbac().program();
    let edb = vec![
        p.fact("role", &[7, 1]).unwrap(),
        p.fact("inherits", &[1, 2]).unwrap(),
        p.fact("inherits", &[2, 3]).unwrap(),
        p.fact("grants", &[3, 42]).unwrap(),
        p.fact("grants", &[1, 5]).unwrap(),
    ];
    (edb, p.fact("allow", &[7, 42]).unwrap())
}

fn rbac_cases() -> Vec<Case> {
    let c = rbac();
    let p = c.program();
    let (edb, goal) = rbac_instance();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("derivable"));
    let other_goal = datalog::public_columns(p, &edb, &p.fact("allow", &[7, 5]).unwrap()).unwrap();
    let mut changed = edb.clone();
    changed[2] = p.fact("inherits", &[2, 4]).unwrap();
    let changed = datalog::public_columns(p, &changed, &goal).unwrap();
    vec![
        // `prove_rbac_round_trip_and_tamper`: the proof of `allow(7, 42)` against `allow(7, 5)`,
        restated(&honest, "other_goal", Breaks::Constraint("logup:goal"), other_goal),
        // and against the EDB with `inherits(2, 3)` changed to `inherits(2, 4)`.
        restated(&honest, "changed_edb_fact", Breaks::Constraint("gate:e_h1"), changed),
    ]
    .into_iter()
    .chain(datalog_committed(&honest, 4))
    .chain([Case::honest(honest)])
    .collect()
}

// ---- strat_guard, policy_tool (`tests/stratified.rs`) ----

fn guard_cases() -> Vec<Case> {
    let c = guard();
    let p = c.program();
    let edb = vec![p.fact("role", &[1, 2]).unwrap(), p.fact("grants", &[2, 3]).unwrap(), p.fact("request", &[1, 3]).unwrap()];
    let goal = p.fact("allow", &[1, 3]).unwrap();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("allowed"));
    let mut blocked = edb.clone();
    blocked.push(p.fact("blocked", &[1]).unwrap());
    let blocked = stratified::public_columns(p, &blocked, &goal).unwrap();
    let no_role = stratified::public_columns(p, &edb[1..], &goal).unwrap();
    let other = stratified::public_columns(p, &edb, &p.fact("allow", &[1, 2]).unwrap()).unwrap();
    // `prove_guard_round_trip_and_tamper`: the proof of `allow(1, 3)` once `blocked(1)` is in the
    // EDB, without `role(1, 2)`, and for `allow(1, 2)`.
    vec![
        // `blocked(1)` is public EDB but not in the committed model,
        restated(&honest, "blocked_user", Breaks::Constraint("gate:h_edb"), blocked),
        // `role(1, 2)` is in the committed model but neither EDB nor derivable,
        restated(&honest, "role_removed", Breaks::Constraint("gate:h_need"), no_role),
        restated(&honest, "other_goal", Breaks::Constraint("logup:goal"), other),
        forged_rank_count(&honest),
        Case::honest(honest),
    ]
}

fn tool_cases() -> Vec<Case> {
    let c = tool();
    let p = c.program();
    let k = |n: &str| p.constant(n).expect("named constant");
    let (assistant, read_file, payroll, ops) = (k("assistant"), k("read_file"), k("payroll"), k("ops"));
    let edb = vec![
        p.fact("call", &[assistant, read_file, payroll]).unwrap(),
        p.fact("member", &[assistant, ops]).unwrap(),
        p.fact("team_grant", &[ops, read_file]).unwrap(),
        p.fact("sensitive", &[payroll]).unwrap(),
        p.fact("approved", &[assistant, payroll]).unwrap(),
    ];
    let goal = p.fact("permitted", &[assistant, read_file, payroll]).unwrap();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("permitted"));
    let unapproved = stratified::public_columns(p, &edb[..4], &goal).unwrap();
    let mut q = edb.clone();
    q.push(p.fact("quarantined", &[assistant]).unwrap());
    let quarantined = stratified::public_columns(p, &q, &goal).unwrap();
    let other = stratified::public_columns(p, &edb, &p.fact("permitted", &[assistant, k("send_email"), payroll]).unwrap()).unwrap();
    // `prove_policy_tool_round_trip_and_tamper`: the proof of the call without the approval,
    // with the agent quarantined, and for another tool.
    vec![
        restated(&honest, "approval_removed", Breaks::Constraint("gate:h_need"), unapproved),
        restated(&honest, "quarantined", Breaks::Constraint("gate:h_edb"), quarantined),
        restated(&honest, "other_tool", Breaks::Constraint("logup:goal"), other),
        forged_rank_count(&honest),
        Case::honest(honest),
    ]
}

/// The rank-gap table of a stratified model counts a gap no support has.
fn forged_rank_count(honest: &Cols) -> Case {
    mutate(honest, "forged_gap_count", Breaks::Constraint("before:lt0"), |c| {
        let m = c.get("rng", "nl0", 0);
        c.set("rng", "nl0", 0, m + Fp::new(1));
    })
}

// ---- farkas_r8_v3 (`tests/lp_circuits.rs`) ----

fn row(coeff: &[i128], bound: i128) -> Inequality {
    Inequality { coeff: coeff.to_vec(), bound }
}

fn pad8(y: &[i128]) -> Vec<i128> {
    let mut v = y.to_vec();
    v.resize(8, 0);
    v
}

fn farkas_cases() -> Vec<Case> {
    let c = farkas();
    // `#guard checkFarkasUnsat [⟨[2,-1],0⟩, ⟨[-1,1],-1⟩, ⟨[-1],0⟩] [1,1,1]`.
    let guard = vec![row(&[2, -1], 0), row(&[-1, 1], -1), row(&[-1], 0)];
    let y = c.synthesize(&guard).expect("infeasible");
    let feasible = vec![row(&[1], 1), row(&[-1], 0)];
    let loose = vec![row(&[1], 1), row(&[-1], 1)];
    let p = dsig_field::fp::P as i128;
    vec![
        Case::honest(Cols::from_witness(&c.witness(&guard, &y))),
        // `regression_farkas_wrong_combination_rejected`: `y = 1, 1, 0` leaves `yᵀA ≠ 0`.
        case("wrong_combination", Breaks::Constraint("linmem:farkas_sum"), c.witness(&guard, &pad8(&[1, 1, 0]))),
        // `regression_farkas_negative_multiplier_on_feasible_system_rejected`.
        case("negative_multiplier", Breaks::Constraint("before:y_range"), c.witness(&feasible, &pad8(&[-1, -1]))),
        // `regression_farkas_multiplier_wraparound_rejected`: `y = p - 1` is `-1` in the field.
        case("multiplier_wraparound", Breaks::Constraint("before:y_range"), c.witness(&feasible, &pad8(&[p - 1, p - 1]))),
        // `regression_farkas_nonnegative_bound_rejected`: `yᵀA = 0` but `yᵀb = 2`.
        case("nonnegative_bound", Breaks::Constraint("before:fb_negative"), c.witness(&loose, &pad8(&[1, 1]))),
    ]
}

// ---- nfa_absence_kth20, nfa_absence_akia (`tests/nfa_absence.rs`), aws_access_key (`tests/regex.rs`) ----

/// The honest reachable sets of any word, padded, without the absence check.
fn forged_trace(c: &NfaAbsenceCircuit, w: &[usize]) -> Trace {
    let a = c.nfa();
    let pad = a.alphabet();
    let sym: Vec<usize> = (0..c.capacity()).map(|i| w.get(i).copied().unwrap_or(pad)).collect();
    let (mut cur, mut nxt) = (Vec::new(), Vec::new());
    let mut s = a.init().clone();
    for &x in &sym {
        let t = if x == pad { s.clone() } else { a.step_set(&s, x) };
        cur.push(s);
        nxt.push(t.clone());
        s = t;
    }
    Trace { sym, cur, nxt }
}

fn word_kth(rng: &mut SplitMix64, len: usize, kth_letter: usize) -> Vec<usize> {
    let mut w: Vec<usize> = (0..len).map(|_| (rng.next_u64() & 1) as usize).collect();
    w[len - 21] = kth_letter;
    w
}

fn kth20_cases() -> Vec<Case> {
    let c = kth20();
    let mut rng = SplitMix64::new(5);
    let absent = word_kth(&mut rng, 50, 1);
    let present = word_kth(&mut rng, 50, 0);
    assert!(c.nfa().accepts(&present));
    // `kth20_zk_proof_accepts_absent_word_and_rejects_forgeries`: the honest run of `present`
    // with the accepting state erased from the last real row's next set and the padding rows,
    let mut forged = forged_trace(c, &present);
    forged.nxt[present.len() - 1].remove(21);
    for i in present.len()..c.capacity() {
        forged.cur[i].remove(21);
        forged.nxt[i].remove(21);
    }
    // and the same erasure on the padding rows alone, so that the chain no longer links.
    let mut unlinked = forged_trace(c, &present);
    for i in present.len()..c.capacity() {
        unlinked.cur[i].remove(21);
        unlinked.nxt[i].remove(21);
    }
    let salt = [Fp::new(1), Fp::new(2), Fp::new(3), Fp::new(4)];
    let comm_absent = c.commit_word(&absent, &salt);
    let comm_present = c.commit_word(&present, &salt);
    vec![
        Case::honest(Cols::from_witness(&c.witness(&c.trace(&absent).expect("absent word"), &salt, &comm_absent))),
        case("erased_accept_state", Breaks::Constraint("gate:close_21"), c.witness(&forged, &salt, &comm_present)),
        case("unlinked_chain", Breaks::Constraint("linmem:nfa_run"), c.witness(&unlinked, &salt, &comm_present)),
    ]
}

fn akia_cases() -> Vec<Case> {
    let c = akia();
    let a = c.nfa();
    let classes = |doc: &[u8]| doc.iter().map(|&b| akia_class(b)).collect::<Vec<_>>();
    let clean = classes(b"deploy: region=us-east-1 user=AKIB0000 note='AKIA' then space AKI AKIAX");
    let wl = classes(b"aws_access_key_id = AKIAIOSFODNN7EXAMPLE");
    assert!(a.accepts(&wl));
    // akia secret scanner proves clean document and rejects leak, forge 1: the sticky
    // accept state dropped everywhere.
    let mut dropped = forged_trace(c, &wl);
    for i in 0..c.capacity() {
        dropped.cur[i].remove(8);
        dropped.nxt[i].remove(8);
    }
    // Forge 2: the last letter's row restarts from the initial set.
    let mut restart = forged_trace(c, &wl);
    let k = wl.len() - 1;
    restart.cur[k] = a.init().clone();
    restart.nxt[k] = a.step_set(&restart.cur[k], wl[k]);
    for i in k + 1..c.capacity() {
        restart.cur[i] = restart.nxt[i - 1].clone();
        restart.nxt[i] = restart.cur[i].clone();
    }
    // `regression_letterless_row_rejected`: row 3 of `AKIA1234` has no letter selected, skipping the
    // `A` that completes `AKIA`.
    let w = classes(b"AKIA1234");
    let mut letterless = forged_trace(c, &w);
    letterless.sym[3] = a.alphabet() + 1;
    letterless.nxt[3] = letterless.cur[3].clone();
    for i in 4..c.capacity() {
        letterless.cur[i] = letterless.nxt[i - 1].clone();
        letterless.nxt[i] = if letterless.sym[i] == a.alphabet() { letterless.cur[i].clone() } else { a.step_set(&letterless.cur[i], letterless.sym[i]) };
    }
    let salt = [Fp::new(11), Fp::new(12), Fp::new(13), Fp::new(14)];
    let comm_clean = c.commit_word(&clean, &salt);
    let comm_wl = c.commit_word(&wl, &salt);
    let comm_w = c.commit_word(&w, &salt);
    vec![
        Case::honest(Cols::from_witness(&c.witness(&c.trace(&clean).expect("clean"), &salt, &comm_clean))),
        case("dropped_accept_state", Breaks::Constraint("gate:close_8"), c.witness(&dropped, &salt, &comm_wl)),
        case("restarted_chain", Breaks::Constraint("linmem:nfa_run"), c.witness(&restart, &salt, &comm_wl)),
        case("letterless_row", Breaks::Constraint("gate:onehot"), c.witness(&letterless, &salt, &comm_w)),
    ]
}

fn aws_cases() -> Vec<Case> {
    let (c, classes) = aws();
    let a = c.nfa();
    let clean = classes.classify(b"[default]\nregion = eu-west-2\nrole = AKIA-not-a-key AKIAEXAMPLE0123456 is 15 chars\n");
    let w = classes.classify(b"aws_access_key_id = AKIAIOSFODNN7EXAMPLE\n");
    assert!(a.accepts(&w));
    let acc = a.accept().iter().next().expect("one accepting state");
    // `regression_user_regex_leak_cannot_be_hidden`: the accepting state dropped from every next set.
    let mut hidden = forged_trace(c, &w);
    let mut s = a.init().clone();
    for i in 0..c.capacity() {
        let x = hidden.sym[i];
        let mut t = if x == a.alphabet() { s.clone() } else { a.step_set(&s, x) };
        t.remove(acc);
        hidden.cur[i] = s;
        hidden.nxt[i] = t.clone();
        s = t;
    }
    // The honest run of the leak with the accepting state erased from the padding rows only.
    let mut unlinked = forged_trace(c, &w);
    for i in w.len()..c.capacity() {
        unlinked.cur[i].remove(acc);
        unlinked.nxt[i].remove(acc);
    }
    let salt = [Fp::new(21), Fp::new(22), Fp::new(23), Fp::new(24)];
    let comm_clean = c.commit_word(&clean, &salt);
    let comm_w = c.commit_word(&w, &salt);
    vec![
        Case::honest(Cols::from_witness(&c.witness(&c.trace(&clean).expect("no access key"), &salt, &comm_clean))),
        case("hidden_leak", Breaks::Constraint("gate:close_20"), c.witness(&hidden, &salt, &comm_w)),
        case("unlinked_chain", Breaks::Constraint("linmem:nfa_run"), c.witness(&unlinked, &salt, &comm_w)),
    ]
}

// ---- tropical_dual_e16_v8 (`tests/lp_circuits.rs`) ----

fn triangle() -> Vec<Edge> {
    [(0, 1, 2), (1, 2, 3), (0, 2, 4)].iter().map(|&(src, dst, weight)| Edge { src, dst, weight }).collect()
}

fn tropical_cases() -> Vec<Case> {
    let c = tropical();
    let (s, a) = c.synthesize(&triangle(), 0, 2).expect("certificate");
    // `regression_tropical_potential_off_by_one_on_one_edge_rejected`.
    let mut off = a.clone();
    off.potential[1] += 1;
    // `regression_tropical_claimed_cost_below_shortest_rejected`: the goal potential lowered to the
    // lower public cost; every edge stays feasible, the path is not tight.
    let low = TropicalStatement { cost: s.cost - 1, ..s.clone() };
    let mut lowered = a.clone();
    lowered.potential[2] = low.cost;
    // `regression_tropical_missing_path_rejected`.
    let no_path = TropicalAssignment { on: vec![false; 16], ..a.clone() };
    // `regression_tropical_suboptimal_cost_rejected`: the detour of cost 5 claimed as shortest.
    let sub = TropicalStatement { cost: 5, ..s.clone() };
    let mut on = vec![false; 16];
    on[0] = true;
    on[1] = true;
    let mut potential = vec![0; 8];
    potential[1] = 2;
    potential[2] = 5;
    let detour = TropicalAssignment { potential, on };
    vec![
        Case::honest(Cols::from_witness(&c.witness(&s, &a))),
        case("potential_off_by_one", Breaks::Constraint("before:edge_feasible"), c.witness(&s, &off)),
        case("cost_below_shortest", Breaks::Constraint("gate:path_tight"), c.witness(&low, &lowered)),
        case("missing_path", Breaks::Constraint("linmem:path"), c.witness(&s, &no_path)),
        case("suboptimal_cost", Breaks::Constraint("before:edge_feasible"), c.witness(&sub, &detour)),
    ]
}

// ---- Horn fixtures (`tests/horn.rs`) ----

fn cfg_cases() -> Vec<Case> {
    let cert = brackets();
    let c = cert.circuit();
    let p = c.program();
    let good = [1, 1, 2, 1, 2, 2]; // (()())
    let bad = [1, 1, 2, 1, 2, 1]; // (()()(
    let (edb, goal) = cert.statement(&good).unwrap();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("balanced"));
    let prefix_goal = p.fact("n0", &[0, 5]).unwrap();
    let (bad_edb, bad_goal) = cert.statement(&bad).unwrap();
    vec![
        // `horn_cfg_parse`: the parse of `(()())` with its goal forged to `n0(0, 5)`,
        restated(&honest, "forged_prefix_goal", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &prefix_goal).unwrap()),
        // and presented for the unbalanced `(()()(`, whose last token row differs.
        restated(&honest, "unbalanced_word", Breaks::Constraint("gate:e_h1"), datalog::public_columns(p, &bad_edb, &bad_goal).unwrap()),
    ]
    .into_iter()
    .chain(datalog_committed(&honest, 0))
    .chain([Case::honest(honest)])
    .collect()
}

/// Subformula indices of `ctlFixture` (`tests/horn.rs`).
const EU_PQ: usize = 2;
const AX_NQ: usize = 4;
const ROOT: usize = 12;

fn diamond() -> Kripke {
    // 0 -> 1, 2; 1 -> 3; 2 -> 3; 3 -> 3. p at worlds 0, 1, 2; q at world 3.
    Kripke {
        succs: vec![vec![1, 2], vec![3], vec![3], vec![3]],
        label: vec![vec![true, false], vec![true, false], vec![true, false], vec![false, true]],
    }
}

/// The `p`-loop of rank free descriptor accepts unfounded eu: one world, `p` holds,
/// `q` never does, so `E[p U q]` is false there.
fn p_loop() -> Kripke {
    Kripke { succs: vec![vec![0]], label: vec![vec![true, false]] }
}

/// `E[p U q]` at [`p_loop`] (the statement `horn_ctl` builds; the falsifier has the same program)
/// with the self-supporting witness `build_gfp_witness` lays out from the greatest model of `c`'s
/// program, as a witness of `c`'s descriptor.
fn unfounded_eu(c: &'static DatalogCircuit) -> Cols {
    let (edb, goal) = ctl().statement(&p_loop(), EU_PQ, 0).unwrap();
    assert_eq!(c.program(), ctl().circuit().program(), "the falsifier compiles the horn_ctl program");
    let (public, wit) = build_gfp_witness(c.program(), &edb, &goal).expect("in the greatest model");
    let mut w = Witness::new(c.descriptor());
    for (t, col, v) in public.iter().chain(&wit) {
        w.set(t, col, v.iter().map(|&x| Fp::new(x)).collect()).unwrap();
    }
    Cols::from_witness(&w)
}

fn ctl_cases() -> Vec<Case> {
    let cert = ctl();
    let c = cert.circuit();
    let p = c.program();
    let m = diamond();
    let (edb, goal) = cert.statement(&m, ROOT, 0).unwrap();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("root holds"));
    let ax1 = p.fact(&format!("s{AX_NQ}"), &[1]).unwrap();
    let mut no_q = diamond();
    no_q.label[3][1] = false;
    let (no_q_edb, _) = cert.statement(&no_q, ROOT, 0).unwrap();
    vec![
        // `horn_ctl_each_operator`: the root witness with its goal forged to `AX ¬q` at world 1.
        restated(&honest, "forged_ax_goal", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &ax1).unwrap()),
        // `horn_ctl_au_needs_a_successor`: presented for the diamond without `q`, where world 3's
        // label row reads `nlab` instead of `lab`.
        restated(&honest, "transfer_without_q", Breaks::Constraint("gate:e_hr"), datalog::public_columns(p, &no_q_edb, &goal).unwrap()),
        // The falsifier's witness against the real descriptor: the `E[p U q]` row supports itself at
        // rank 0, which the rank bound refuses.
        Case { name: "unfounded_eu", breaks: Breaks::Constraint("before:lt0"), cols: unfounded_eu(c) },
    ]
    .into_iter()
    .chain(datalog_committed(&honest, 0))
    .chain([Case::honest(honest)])
    .collect()
}

/// `horn_ctl_lfp_rules_rank_free` is `horn_ctl` without its rank bounds, a deliberately weakened descriptor.
/// Its accepted case is the false claim the real descriptor rejects (`horn_ctl/unfounded_eu`);
/// the goal and body buses it keeps still refuse their forgeries.
fn gfp_regression_cases() -> Vec<Case> {
    let c = gfp_falsifier();
    let p = c.program();
    let accepted = unfounded_eu(c);
    let (edb, _) = ctl().statement(&p_loop(), EU_PQ, 0).unwrap();
    let other = p.fact(&format!("s{EU_PQ}"), &[1]).unwrap();
    vec![
        restated(&accepted, "forged_goal_world", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &other).unwrap()),
        forged_body_multiplicity(&accepted, 0),
        Case { name: "unfounded_eu_accepted", breaks: Breaks::Nothing, cols: accepted },
    ]
}

/// Subformula indices of `nuFixture` (`tests/horn.rs`).
const EG_P: usize = 5;
const NU_ROOT: usize = 9;

fn nu_world() -> Kripke {
    // 0 -> 1, 2; 1 -> 3; 2 -> 3; 3 -> 3. p everywhere; q at 3 only.
    Kripke {
        succs: vec![vec![1, 2], vec![3], vec![3], vec![3]],
        label: vec![vec![true, false], vec![true, false], vec![true, false], vec![true, true]],
    }
}

fn nu_cases() -> Vec<Case> {
    let cert = nu();
    let p = cert.circuit().program();
    let m = nu_world();
    let (edb, _) = cert.statement(&m, NU_ROOT, 0).unwrap();
    let honest = Cols::from_witness(&cert.witness(&m, NU_ROOT, 0).expect("root holds"));
    let forged = p.fact(&format!("s{EG_P}"), &[4]).unwrap();
    let mut no_p = nu_world();
    no_p.label[3][0] = false;
    let (no_p_edb, goal) = cert.statement(&no_p, NU_ROOT, 0).unwrap();
    vec![
        // `horn_ctl_nu_invariants`: the root witness with its goal forged to `EG p` at world 4,
        restated(&honest, "forged_eg_absent_world", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &forged).unwrap()),
        // and presented for the structure where world 3 loses `p` (so `EG p` fails at 0).
        restated(&honest, "transfer_without_p", Breaks::Constraint("gate:e_hr"), datalog::public_columns(p, &no_p_edb, &goal).unwrap()),
        forged_body_multiplicity(&honest, 0),
        Case::honest(honest),
    ]
}

const PLUS: u64 = 1;
const TIMES: u64 = 2;

fn node(op: u64, a: u64, b: u64) -> ENode {
    ENode::Node { op, a, b }
}

fn ring_cases() -> Vec<Case> {
    let cert = ring();
    let c = cert.circuit();
    let p = c.program();
    // 0 = a, 1 = b, 2 = 0, 3 = b + 0, 4 = a * (b + 0), 5 = a * b (`fixtureDag`)
    let dag = [ENode::Leaf(10), ENode::Leaf(11), ENode::Leaf(0), node(PLUS, 1, 2), node(TIMES, 0, 3), node(TIMES, 0, 1)];
    let (edb, goal) = cert.statement(&dag, 4, 5).unwrap();
    let honest = Cols::from_witness(&c.witness(&edb, &goal).expect("equal"));
    let wrong = p.fact("eq", &[4, 1]).unwrap();
    // e-node 3 rewritten to `0 + b`: an equal term, another public DAG.
    let mut moved = dag;
    moved[3] = node(PLUS, 2, 1);
    let (moved_edb, _) = cert.statement(&moved, 4, 5).unwrap();
    vec![
        // `horn_egraph_plus_zero_under_congruence`: the witness of `a(b+0) = ab` forged to `a(b+0) = b`,
        restated(&honest, "forged_eq_goal", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &wrong).unwrap()),
        // and (`horn_egraph_distributivity_and_commutativity`) presented for another DAG.
        restated(&honest, "transfer_to_moved_dag", Breaks::Constraint("gate:e_h2"), datalog::public_columns(p, &moved_edb, &goal).unwrap()),
    ]
    .into_iter()
    .chain(datalog_committed(&honest, 0))
    .chain([Case::honest(honest)])
    .collect()
}

// ---- parity games (`tests/horn.rs`) ----

fn parity_d1_cases() -> Vec<Case> {
    let cert = parity_d1();
    let p = cert.circuit().program();
    // Eve: 0 -> 1; 1 -> 0 or 2; 2 -> 2. Priority 2 at 1, 1 elsewhere: the 0-1 loop is fair, 2 is not.
    let g = Game { eve: vec![true; 3], prio: vec![1, 2, 1], succs: vec![vec![1], vec![0, 2], vec![2]] };
    let (edb, _) = cert.statement(&g, 3, 0).unwrap();
    let honest = Cols::from_witness(&cert.witness(&g, 3, 0).expect("Eve wins from 0"));
    let forged = p.fact("eve_wins", &[2]).unwrap();
    let unfair = Game { eve: vec![true; 3], prio: vec![1, 1, 1], succs: g.succs.clone() };
    let (unfair_edb, goal) = cert.statement(&unfair, 3, 0).unwrap();
    vec![
        // `parity_buchi_fair_loop`: the measure for position 0 with its goal moved to the losing 2,
        restated(&honest, "forged_losing_position", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &forged).unwrap()),
        // and presented for the game where position 1 is no longer fair (its `pos` row differs).
        restated(&honest, "transfer_to_unfair_game", Breaks::Constraint("gate:e_h2"), datalog::public_columns(p, &unfair_edb, &goal).unwrap()),
        forged_body_multiplicity(&honest, 0),
        Case::honest(honest),
    ]
}

fn parity_d2_cases() -> Vec<Case> {
    let cert = parity_d2();
    let p = cert.circuit().program();
    // `parity_d2_with_adam`: 0 (Eve, 3) -> 1 or 2; 1 (Adam, 4) -> 0; 2 (Eve, 1) -> 2; 3 (Adam, 1) -> 0 or 2.
    let g = Game { eve: vec![true, false, true, false], prio: vec![3, 4, 1, 1], succs: vec![vec![1, 2], vec![0], vec![2], vec![0, 2]] };
    let (edb, goal) = cert.statement(&g, 2, 0).unwrap();
    let honest = Cols::from_witness(&cert.witness(&g, 2, 0).expect("Eve wins from 0"));
    let forged = p.fact("eve_wins", &[3]).unwrap();
    // Position 1 at priority 3: the play 0 1 0 1 … sees only 3, and Eve loses from 0.
    let odd = Game { prio: vec![3, 3, 1, 1], eve: g.eve.clone(), succs: g.succs.clone() };
    let (odd_edb, _) = cert.statement(&odd, 2, 0).unwrap();
    vec![
        // The measure for position 0 with its goal moved to Adam's losing position 3,
        restated(&honest, "forged_losing_position", Breaks::Constraint("logup:goal"), datalog::public_columns(p, &edb, &forged).unwrap()),
        // and presented for the game where Adam's position 1 has priority 3.
        restated(&honest, "transfer_to_odd_loop", Breaks::Constraint("gate:e_h2"), datalog::public_columns(p, &odd_edb, &goal).unwrap()),
        forged_body_multiplicity(&honest, 0),
        Case::honest(honest),
    ]
}

// ---- linear Horn clauses and the heap machine (`tests/linear_horn.rs`) ----

/// `honest` with its public tables replaced by those of `(edb, init, fin)`.
fn linear_restated(honest: &Cols, name: &'static str, breaks: Breaks, c: &LinearCircuit, edb: &[Fact], init: &[Fact], fin: &[Fact]) -> Case {
    restated(honest, name, breaks, linear::public_columns(c.program(), edb, init, fin).unwrap())
}

/// `Dsig.Horn.Heap.safeProg`, `safeStart`, `safeEnd`.
fn safe() -> (Vec<Instr>, Mach, Mach) {
    (
        vec![Instr::Alloc(0), Instr::Store(0, 1), Instr::Load(2, 0), Instr::Free(0), Instr::Halt],
        Mach { pc: 0, regs: vec![0, 7, 0], heap: vec![None, None] },
        Mach { pc: 4, regs: vec![0, 7, 7], heap: vec![None, None] },
    )
}

fn heap_cases() -> Vec<Case> {
    let cert = heap();
    let c = cert.circuit();
    let (prog, start, end) = safe();
    let (firings, reached) = linear::heap_run(&prog, &start, 8).unwrap();
    assert_eq!(reached, end);
    let (edb, init, fin) = HeapCertificate::statement(&prog, &start, &end);
    let honest = Cols::from_witness(&c.witness(&edb, &init, &fin, &firings).expect("the run replays"));
    // `heap_proof_for_other_end_state_is_rejected`: the safe run presented with other end states
    // and another program.
    let (_, _, wrong_value) = HeapCertificate::statement(&prog, &start, &Mach { regs: vec![0, 7, 8], ..end.clone() });
    let (_, _, leaked) = HeapCertificate::statement(&prog, &start, &Mach { heap: vec![Some(7), None], ..end.clone() });
    let other_prog = vec![Instr::Alloc(0), Instr::Store(0, 1), Instr::Load(2, 0), Instr::Halt, Instr::Halt];
    let (other_edb, _, _) = HeapCertificate::statement(&other_prog, &start, &end);
    // `use_after_free_rows_reusing_a_freed_token_are_rejected`: allocate, free, then load from the
    // freed cell by consuming the `pt(0, 0)` token `free` already consumed.
    let uaf_prog = vec![Instr::Alloc(0), Instr::Free(0), Instr::Load(1, 0), Instr::Halt];
    let uaf_start = Mach { pc: 0, regs: vec![0, 0], heap: vec![None] };
    let rows = vec![
        Row { firing: Firing { rule: 0, env: vec![0, 1, 0, 0, 0, 0, 0] }, births: vec![0, 0, 0] },
        Row { firing: Firing { rule: 1, env: vec![1, 2, 0, 0, 0, 0, 0] }, births: vec![1, 1, 1] },
        Row { firing: Firing { rule: 2, env: vec![2, 3, 1, 0, 0, 0, 0] }, births: vec![2, 0, 2, 1] },
    ];
    let halted = Mach { pc: 3, regs: vec![0, 0], heap: vec![Some(0)] };
    let (uaf_edb, uaf_init, mut uaf_fin) = HeapCertificate::statement(&uaf_prog, &uaf_start, &halted);
    uaf_fin.push(Fact { rel: 4, args: vec![0; 5] });
    let uaf = c.witness_from_rows(&uaf_edb, &uaf_init, &uaf_fin, &rows, &[3, 3, 3, 3, 2]).unwrap();
    vec![
        linear_restated(&honest, "other_loaded_value", Breaks::Constraint("linmem:lin"), c, &edb, &init, &wrong_value),
        linear_restated(&honest, "cell_still_allocated", Breaks::Constraint("linmem:lin"), c, &edb, &init, &leaked),
        linear_restated(&honest, "program_without_free", Breaks::Constraint("logup:pers0"), c, &other_edb, &init, &fin),
        case("use_after_free", Breaks::Constraint("linmem:lin"), uaf),
        Case::honest(honest),
    ]
}

/// The cycle program's facts: `a` (relation 1), `b` (2), `c` (3), arity 1.
fn cyc(rel: u64) -> Fact {
    Fact { rel, args: vec![0] }
}

/// `cycle_balances_without_births_and_is_rejected_with_them`: `a ⊸ b` then `b ⊸ a, c` from the
/// empty state to `c`, step 0 consuming the `a` step 1 makes (birth 2). No run exists; pushes and
/// pops balance.
fn unborn_cycle(desc: &'static PiopDescriptor) -> Cols {
    let p = lin_cycle().program();
    let rows = vec![
        Row { firing: Firing { rule: 0, env: vec![] }, births: vec![2] },
        Row { firing: Firing { rule: 1, env: vec![] }, births: vec![1] },
    ];
    let fin = [cyc(3)];
    let mut w = Witness::new(desc);
    for (t, col, v) in linear::public_columns(p, &[], &[], &fin).unwrap().into_iter().chain(linear::assemble(p, &[], &rows, &[2]).unwrap()) {
        w.set(&t, &col, v.into_iter().map(Fp::new).collect()).unwrap();
    }
    Cols::from_witness(&w)
}

fn lin_cycle_cases() -> Vec<Case> {
    let c = lin_cycle();
    // The real run from `a`: `a ⊸ b`, then `b ⊸ a, c`, ending with `a, c`.
    let firings = [Firing { rule: 0, env: vec![] }, Firing { rule: 1, env: vec![] }];
    let honest = Cols::from_witness(&c.witness(&[], &[cyc(1)], &[cyc(1), cyc(3)], &firings).expect("the run replays"));
    vec![
        // The cycle against the descriptor with births: the `born0` bound fails at step 0.
        Case { name: "unborn_cycle", breaks: Breaks::Constraint("before:born0"), cols: unborn_cycle(c.descriptor()) },
        // The run presented as ending with `c, c`: the bus pops a `c` nobody pushed.
        linear_restated(&honest, "other_final_state", Breaks::Constraint("linmem:lin"), c, &[], &[cyc(1)], &[cyc(3), cyc(3)]),
        Case::honest(honest),
    ]
}

/// `horn_linear_cycle_without_births` is `horn_linear_cycle` without its birth bounds, a
/// deliberately weakened descriptor (`LinearCircuit::load` refuses it). Its accepted case is the
/// cycle that has no run, which `horn_linear_cycle/unborn_cycle` shows the real descriptor rejects;
/// the bus and gates it keeps still refuse their forgeries.
fn lin_weak_cases() -> Vec<Case> {
    let accepted = unborn_cycle(lin_cycle_weak());
    let p = lin_cycle().program();
    vec![
        // The same rows presented as ending with `a` instead of `c`.
        restated(&accepted, "other_final_state", Breaks::Constraint("linmem:lin"), linear::public_columns(p, &[], &[], &[cyc(1)]).unwrap()),
        // Step 0 also claims rule 1 (`b ⊸ a, c`), whose consumed slot must then hold a `b`; it
        // holds the `a` rule 0 consumes.
        mutate(&accepted, "two_rules_one_step", Breaks::Constraint("gate:g1_c0r"), |c| c.set("step", "r1", 0, Fp::new(1))),
        Case { name: "cycle_accepted", breaks: Breaks::Nothing, cols: accepted },
    ]
}

// ---- lp_bound_r16_v3 (`tests/lp_bound.rs`) ----

/// `Dsig.Emit.Certs.lpBoundKatA` etc.: generators `g0` (cost 1) and `g1` (cost 3), a line `f`
/// limited to 4, a load of 10 behind the line. Optimum `(4, 6, 4)`, cost 22.
fn dispatch() -> (LpBoundStatement, LpBoundWitness) {
    let a = vec![vec![-1, 0, 1], vec![0, -1, -1], vec![1, 0, 0], vec![-1, 0, 0], vec![0, 1, 0], vec![0, -1, 0], vec![0, 0, 1], vec![0, 0, -1]];
    let s = LpBoundStatement { a, b: vec![0, -10, 8, 0, 8, 0, 4, 4], c: vec![1, 3, 0], claim: 22 };
    let w = LpBoundWitness { y: vec![1, 3, 0, 0, 0, 0, 2, 0], y0: 1 };
    (s, w)
}

fn lp_bound_cases() -> Vec<Case> {
    let c = lp_bound();
    let (s, w) = dispatch();
    let mut flipped = w.clone();
    flipped.y[6] = -2;
    let high = LpBoundStatement { claim: 23, ..s.clone() };
    let mut other_b = s.clone();
    other_b.b[1] = -8;
    let zero_s = LpBoundStatement { claim: 100, c: vec![0, 0, 0], ..s.clone() };
    let zero_w = LpBoundWitness { y: vec![0; 8], y0: 0, ..w.clone() };
    vec![
        Case::honest(Cols::from_witness(&c.witness(&s, &w))),
        // `lp_bound_flipped_dual_sign_rejected`: a negative row multiplier.
        case("flipped_dual_sign", Breaks::Constraint("before:y_range"), c.witness(&s, &flipped)),
        // `lp_bound_claim_above_optimum_rejected`: `yᵀb + 23 = 1 > 0`.
        case("claim_above_optimum", Breaks::Constraint("before:fb_nonpositive"), c.witness(&high, &w)),
        // `lp_bound_different_public_b_rejected`: a load of 8, `yᵀb + 22 = 6 > 0`.
        case("different_public_b", Breaks::Constraint("before:fb_nonpositive"), c.witness(&other_b, &w)),
        // `lp_bound_zero_objective_multiplier_rejected`: `y = 0`, `y0 = 0`.
        case("zero_objective_multiplier", Breaks::Constraint("before:y0_range"), c.witness(&zero_s, &zero_w)),
    ]
}

fn buchi_cases() -> Vec<Case> {
    let game = BuchiGame { num_vertices: 2, owner: vec![Player::Even, Player::Odd], accepting: vec![false, true], edges: vec![(0, 1), (1, 0)], start: 0 };
    let strategy = buchi().synthesize(&game).unwrap();
    let honest = Cols::from_witness(&buchi().witness(&game, &strategy));
    vec![
        mutate(&honest, "nonboolean_membership", Breaks::Constraint("gate:bool_win"), |c| c.set("node", "win", 0, Fp::new(2))),
        mutate(&honest, "nonboolean_owner", Breaks::Constraint("gate:bool_owner"), |c| c.set("node", "owner", 0, Fp::new(2))),
        Case::honest(honest),
    ]
}
