//! `bool.and` / `bool.or` (through the core stdlib's `stdlib.boolean.and`/`.or`): catena-models'
//! `stdlib.models.memory.u64.equal` is `a <= b && b <= a`.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_hypergraph::pancake_catena_weld::{
    ProofSpec, Region, Val, lower_region_to_circuit, prove_region, verify_region,
};

const EQUAL: &str = "stdlib.models.memory.u64.equal";
const APART: &str = "test.apart";

/// `apart a b = a < b || b < a`.
const SRC: &str = r#"
(def program test.apart : {(u64 val) (u64 val)} -> (bool val) =
 ([a b.]
  ([.a b] stdlib.models.memory.u64.less [x0.])
  ([.b a] stdlib.models.memory.u64.less [x1.])
  ([.x0 x1] stdlib.boolean.or [x2.])
  [. x2]
 ))
"#;

fn program() -> CatenaProgram {
    CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, SRC]),
        &[EQUAL, APART],
        GpuDialect::Hip,
    )
    .unwrap()
}

fn spec() -> ProofSpec {
    ProofSpec {
        input_bits: vec![20, 20],
    }
}

fn eval_region(r: &Region, a: u64, b: u64) -> u64 {
    r.eval(&[Val::W(a), Val::W(b)]).unwrap()[0].as_word()
}

#[test]
fn equal_and_apart_agree_with_upstream_semantics() {
    let prog = program();
    let eq = catena_to_region(&prog, EQUAL).unwrap();
    let ap = catena_to_region(&prog, APART).unwrap();
    for (a, b) in [
        (0, 0),
        (5, 5),
        (5, 6),
        (6, 5),
        (0, u64::MAX),
        (u64::MAX, u64::MAX),
    ] {
        let want_eq = u64::from(a == b);
        assert_eq!(eval_u64(&prog, EQUAL, &[a, b]).unwrap(), vec![want_eq]);
        assert_eq!(eval_u64(&prog, APART, &[a, b]).unwrap(), vec![1 - want_eq]);
        assert_eq!(eval_region(&eq, a, b), want_eq, "equal {a} {b}");
        assert_eq!(eval_region(&ap, a, b), 1 - want_eq, "apart {a} {b}");
    }
}

/// Both outcomes of both kernels prove; the flipped boolean is rejected.
#[test]
fn boolean_kernels_prove_and_reject_the_flipped_result() {
    let prog = program();
    for def in [EQUAL, APART] {
        let region = catena_to_region(&prog, def).unwrap();
        let vc = lower_region_to_circuit(&region, &spec()).unwrap();
        for (a, b) in [(77u64, 77u64), (77, 78)] {
            let ins = [Val::W(a), Val::W(b)];
            let (_, outs, proof) = prove_region(
                &region,
                &spec(),
                &ins,
                &mut Transcript::new(b"catena bool"),
                &mut XofRng::from_seed([5; 32]),
            )
            .unwrap();
            assert_eq!(
                outs,
                vec![Val::W(eval_u64(&prog, def, &[a, b]).unwrap()[0])]
            );
            verify_region(
                &vc,
                &ins,
                &outs,
                &proof,
                &mut Transcript::new(b"catena bool"),
            )
            .unwrap();
            let flipped = [Val::W(1 - outs[0].as_word())];
            assert!(
                verify_region(
                    &vc,
                    &ins,
                    &flipped,
                    &proof,
                    &mut Transcript::new(b"catena bool")
                )
                .is_err(),
                "{def} {a} {b}: the flipped result must be rejected"
            );
        }
    }
}
