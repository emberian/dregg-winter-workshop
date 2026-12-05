//! `core.if` over closure-converted callbacks (the pattern of catena-models' `select-*`), with
//! arms that compute: `test.dz a b = b > 0 ? a / b : a + 7`.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_hypergraph::pancake_catena_weld::{
    Node, ProofSpec, Region, RegionProof, Val, lower_region_to_circuit, prove_region, verify_region,
};

const DEF: &str = "test.dz";

/// The arms take the `(a, b)` pair and the branch proof, as `select-u64.yes`/`.no` do.
const SRC: &str = r#"
(def program test.dz.yes : {({({(u64 val) (u64 val)} *) ({((master.predicate prop.IsTrue) |-) 1} *)} *)} -> (u64 val) =
 ([pair.]
  ([.pair] *.elim [x0 x1.])
  ([.x0] *.elim [a b.])
  ([.x1] *.elim [x4 x5.])
  ([.x4] unsafe.discard unit.elim)
  ([.x5] unit.elim)
  ({[.a] [.b]} stdlib.models.memory.u64.div [q.])
  [. q]
 ))

(def program test.dz.no : {({({(u64 val) (u64 val)} *) ({(({(master.predicate prop.IsTrue)} stdlib.prelude.prop.Not) |-) 1} *)} *)} -> (u64 val) =
 ([pair.]
  ([.pair] *.elim [x0 x1.])
  ([.x0] *.elim [a b.])
  ([.x1] *.elim [x4 x5.])
  ([.x4] unsafe.discard unit.elim)
  ([.x5] unit.elim)
  ({[.a] (const.u64.0x0000000000000007)} stdlib.models.memory.u64.add [s.])
  [. s]
 ))

(def program test.dz : {(u64 val) (u64 val)} -> (u64 val) =
 ([a b.]
  ({(const.u64.0x0000000000000000) [.b]} stdlib.models.memory.u64.less [condition.])
  ([.] unit.intro meta.master.predicate [x0.])
  ([.condition x0] smolcat.value.named_at [x1.])
  ([.a b] *.intro [x2.])
  ([.] name.test.dz.yes lift [x3.])
  ([.] name.test.dz.no lift [x4.])
  ([.x1] :.forget [x5.])
  ([.] unit.intro [x6.])
  ([.x5 x2 x3 x4 x6] core.if [x7.])
  [. x7]
 ))
"#;

fn program() -> CatenaProgram {
    CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, SRC]),
        &[DEF],
        GpuDialect::Hip,
    )
    .unwrap()
}

fn spec() -> ProofSpec {
    ProofSpec {
        input_bits: vec![16, 16],
    }
}

fn prove(region: &Region, ins: &[Val]) -> (Vec<Val>, RegionProof) {
    let (_, outs, proof) = prove_region(
        region,
        &spec(),
        ins,
        &mut Transcript::new(b"catena if"),
        &mut XofRng::from_seed([3; 32]),
    )
    .unwrap();
    (outs, proof)
}

fn verify(region: &Region, ins: &[Val], outs: &[Val], proof: &RegionProof) -> bool {
    let vc = lower_region_to_circuit(region, &spec()).unwrap();
    verify_region(&vc, ins, outs, proof, &mut Transcript::new(b"catena if")).is_ok()
}

fn is_gamma(n: &Node) -> bool {
    let Node::Gamma { .. } = n else {
        return false;
    };
    true
}

fn w(v: &[u64]) -> Vec<Val> {
    v.iter().map(|&x| Val::W(x)).collect()
}

/// The conditional lowers to one `Gamma`; region and upstream-semantics evaluator agree on both
/// arms. Only the taken arm runs: `dz 9 0` is `16`, not a division trap.
#[test]
fn conditional_lowers_to_gamma_and_agrees() {
    let prog = program();
    let region = catena_to_region(&prog, DEF).unwrap();
    assert_eq!(region.nodes.iter().filter(|n| is_gamma(n)).count(), 1);
    for (a, b, want) in [
        (9, 2, 4),
        (9, 0, 16),
        (0, 0, 7),
        (100, 7, 14),
        (5, 1 << 40, 0),
    ] {
        assert_eq!(
            eval_u64(&prog, DEF, &[a, b]).unwrap(),
            vec![want],
            "dz {a} {b}"
        );
        let got: Vec<u64> = region
            .eval(&w(&[a, b]))
            .unwrap()
            .iter()
            .map(|v| v.as_word())
            .collect();
        assert_eq!(got, vec![want], "region dz {a} {b}");
    }
}

/// Both arms prove. For `dz 9 2` the untaken arm's value `9 + 7 = 16` is rejected. For
/// `dz 9 0` the untaken arm `9 / 0` has no value upstream (a trap); the claims `0` and
/// `u64::MAX` (what `Region::eval` totalises `9 / 0` to) are rejected.
#[test]
fn both_arms_prove_and_reject_other_values() {
    let region = catena_to_region(&program(), DEF).unwrap();
    for (ins, want, others) in [
        ([9u64, 2], 4u64, vec![16u64]),
        ([9, 0], 16, vec![0, u64::MAX]),
    ] {
        let ins = w(&ins);
        let (outs, proof) = prove(&region, &ins);
        assert_eq!(outs, w(&[want]));
        assert!(verify(&region, &ins, &outs, &proof));
        for other in others {
            assert!(
                !verify(&region, &ins, &w(&[other]), &proof),
                "{other} must be rejected"
            );
        }
    }
}

/// Falsifier (circuit binding): a region with the arms swapped proves under its own circuit, and
/// the genuine kernel's verifier rejects that proof; a verifier that took the circuit from the
/// prover would accept it. This binds the arms' order into the verified statement. It does not
/// exercise the predicate's constraints: a lowering that dropped the predicate would also
/// produce two different circuits here.
#[test]
fn swapped_arms_are_rejected() {
    let genuine = catena_to_region(&program(), DEF).unwrap();
    let mut swapped = genuine.clone();
    let Some(Node::Gamma { arms, .. }) = swapped.nodes.iter_mut().find(|n| is_gamma(n)) else {
        panic!("no Gamma");
    };
    arms.swap(0, 1);
    swapped.check().unwrap();
    let ins = w(&[9, 2]);
    let (outs, proof) = prove(&swapped, &ins);
    assert_eq!(outs, w(&[16]));
    assert!(
        verify(&swapped, &ins, &outs, &proof),
        "the weakened checker accepts"
    );
    assert!(
        !verify(&genuine, &ins, &outs, &proof),
        "the genuine circuit must reject the swapped-arm proof"
    );
}

/// `stdlib.models.memory.u64.max` (a `Gamma` on unsigned `<`): both orders prove, and the
/// smaller operand is rejected as the result.
#[test]
fn u64_max_proves_and_rejects_the_minimum() {
    let def = "stdlib.models.memory.u64.max";
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &[def],
        GpuDialect::Hip,
    )
    .unwrap();
    let region = catena_to_region(&prog, def).unwrap();
    for (a, b) in [(3u64, 5u64), (5, 3), (4, 4)] {
        let ins = w(&[a, b]);
        let (outs, proof) = prove(&region, &ins);
        assert_eq!(outs, w(&[a.max(b)]));
        assert_eq!(eval_u64(&prog, def, &[a, b]).unwrap(), vec![a.max(b)]);
        assert!(verify(&region, &ins, &outs, &proof));
        if a != b {
            assert!(!verify(&region, &ins, &w(&[a.min(b)]), &proof));
        }
    }
}
