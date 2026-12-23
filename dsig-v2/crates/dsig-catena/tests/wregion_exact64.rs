//! Kernels lowered to `WRegion` on operands above the 59 bits a `Weld.Region` proof can carry.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_wregion, eval_u64, eval_wregion, sources};

const WRAP_ADD_SUB: &str = "test.wrap_add_sub";
const COMPARE_HIGH64: &str = "test.compare_high64";

const SRC: &str = r#"
(def program test.wrap_add_sub : {(u64 val) (u64 val)} -> {(u64 val) (u64 val)} =
 ([a b.]
  ([.a b] stdlib.models.memory.u64.add [s.])
  ([.a b] stdlib.models.memory.u64.sub [d.])
  [. s d]
 ))

(def program test.compare_high64 : {(u64 val) (u64 val)} -> (bool val) =
 ([a b.]
  ([.a b] stdlib.models.memory.u64.less [lt.])
  [. lt]
 ))
"#;

fn program() -> CatenaProgram {
    CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, SRC]),
        &[WRAP_ADD_SUB, COMPARE_HIGH64],
        GpuDialect::Hip,
    )
    .unwrap()
}

#[test]
fn wregion_exact_64bit_wrapping_beyond_59bit_cliff() {
    let prog = program();
    let wr_arith = catena_to_wregion(&prog, WRAP_ADD_SUB, false).unwrap();
    let wr_cmp = catena_to_wregion(&prog, COMPARE_HIGH64, false).unwrap();
    assert!(!wr_arith.dcbor.is_empty());
    assert!(!wr_cmp.dcbor.is_empty());

    // Values well above 2^59, exercising exact mod-2^64 wrapping.
    let cases = [
        (u64::MAX, 1u64),
        (0u64, 1u64),
        (1u64 << 63, 1u64 << 63),
        (0xdead_beef_cafe_babe, 0xfeed_face_0123_4567),
        ((1u64 << 60) + 17, (1u64 << 60) + 18),
    ];

    for (a, b) in cases {
        let out_arith = eval_wregion(&wr_arith, &[a, b], &[], &[], &[]).unwrap();
        assert_eq!(
            out_arith.outputs,
            vec![a.wrapping_add(b), a.wrapping_sub(b)],
            "exact wrapping 64-bit arithmetic for ({a:#x}, {b:#x})"
        );
        assert_eq!(
            out_arith.outputs,
            eval_u64(&prog, WRAP_ADD_SUB, &[a, b]).unwrap()
        );

        let out_cmp = eval_wregion(&wr_cmp, &[a, b], &[], &[], &[]).unwrap();
        assert_eq!(
            out_cmp.outputs,
            vec![u64::from(a < b)],
            "exact 64-bit unsigned comparison for ({a:#x}, {b:#x})"
        );
        assert_eq!(
            out_cmp.outputs,
            eval_u64(&prog, COMPARE_HIGH64, &[a, b]).unwrap()
        );
    }
}
