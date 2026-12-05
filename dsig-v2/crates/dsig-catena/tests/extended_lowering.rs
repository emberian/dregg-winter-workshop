//! Differential tests for expanded `dsig-catena` lowering:
//! - `bool` kernel inputs & outputs (`select-u64`, `select-u32`, `select-f32`)
//! - `u32` wrapping arithmetic, comparisons, casts (`u32.to-u64`, `fold-count-u32`), and shifts
//! - `stdlib.assert.assert_true` (`u64.checked-mul`) trap / `eval_honest` parity
//! - Exact IEEE-754 `f32`, `bf16`, `bf16x2` arithmetic, comparisons, conversions, and real ML
//!   activations from `numeric.hex` (`exp-scale`, `exp`, `silu`, `sigmoid`, `softplus`, `sqrt`,
//!   `rope-sincos`, `log-positive`)
//! - Static-bound `core.fold.bounded_u64` lowering to `Node::Theta` (vs dynamic refusal)
//! - Pure memory-descriptor handles (`MemOwn`/`MemRef` counts & selects) vs memory-deref refusal
//! - Template instantiation (`sources::instantiate_template`, `sources::prepare_sources`)

use catena_lang::codegen::GpuDialect;
use dsig_catena::lean::region_to_uregion;
use dsig_catena::{CatenaError, CatenaProgram, catena_to_region, eval_words, sources};
use dsig_hypergraph::pancake_catena_weld::{Node, Region, Val};

fn eval_region(r: &Region, ins: &[u64]) -> Vec<u64> {
    let vals: Vec<Val> = ins.iter().map(|&w| Val::W(w)).collect();
    r.eval(&vals)
        .unwrap()
        .into_iter()
        .map(Val::as_word)
        .collect()
}

fn eval_region_honest(r: &Region, ins: &[u64]) -> Result<Vec<u64>, String> {
    let vals: Vec<Val> = ins.iter().map(|&w| Val::W(w)).collect();
    r.eval_honest(&vals)
        .map(|vs| vs.into_iter().map(Val::as_word).collect())
        .map_err(|e| format!("{e:?}"))
}

fn assert_agree(prog: &CatenaProgram, def: &str, r: &Region, ins: &[u64]) {
    let want = eval_words(prog, def, ins).unwrap_or_else(|e| panic!("{def}({ins:?}) eval: {e}"));
    let got = eval_region(r, ins);
    assert_eq!(got, want, "{def}({ins:?}): Region::eval != EvalBackend");
    let got_h = eval_region_honest(r, ins)
        .unwrap_or_else(|e| panic!("{def}({ins:?}): eval_honest failed on valid input: {e}"));
    assert_eq!(
        got_h, want,
        "{def}({ins:?}): Region::eval_honest != EvalBackend"
    );
}

#[test]
fn bool_kernel_inputs_lower_and_enforce_boolean_semantics() {
    let defs = [
        "stdlib.models.memory.select-u64",
        "stdlib.models.memory.select-u32",
        "stdlib.models.memory.select-f32",
    ];
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &defs,
        GpuDialect::Hip,
    )
    .unwrap();

    let r64 = catena_to_region(&prog, "stdlib.models.memory.select-u64").unwrap();
    assert!(region_to_uregion(&r64).is_ok());
    for cond in [0u64, 1, 2, u64::MAX] {
        for (a, b) in [(0, 1), (42, 99), (u64::MAX, 1 << 63)] {
            assert_agree(&prog, "stdlib.models.memory.select-u64", &r64, &[cond, a, b]);
            let want = if cond != 0 { a } else { b };
            assert_eq!(eval_region(&r64, &[cond, a, b]), vec![want]);
        }
    }

    let r32 = catena_to_region(&prog, "stdlib.models.memory.select-u32").unwrap();
    assert!(region_to_uregion(&r32).is_ok());
    for cond in [0u64, 1, 7] {
        // High bits above 32 are masked on u32 entry.
        assert_agree(
            &prog,
            "stdlib.models.memory.select-u32",
            &r32,
            &[cond, 0x1_0000_0005, 0x2_FFFF_FFFF],
        );
        let want = if cond != 0 { 5 } else { u64::from(u32::MAX) };
        assert_eq!(
            eval_region(&r32, &[cond, 0x1_0000_0005, 0x2_FFFF_FFFF]),
            vec![want]
        );
    }

    let rf32 = catena_to_region(&prog, "stdlib.models.memory.select-f32").unwrap();
    for cond in [0u64, 1, 9] {
        let a = u64::from((-2.5f32).to_bits());
        let b = u64::from((3.25f32).to_bits());
        assert_agree(&prog, "stdlib.models.memory.select-f32", &rf32, &[cond, a, b]);
    }
}

#[test]
fn u32_ops_wrap_exactly_and_trap_on_div_zero_and_narrow_overflow() {
    let defs = [
        "stdlib.models.memory.u32.add",
        "stdlib.models.memory.u32.sub",
        "stdlib.models.memory.u32.mul",
        "stdlib.models.memory.u32.div",
        "stdlib.models.memory.u32.rem",
        "stdlib.models.memory.u32.less",
        "stdlib.models.memory.u32.less_equal",
        "stdlib.models.memory.u32.equal",
        "stdlib.models.memory.u32.to-u64",
        "stdlib.models.memory.fold-count-u32",
        "stdlib.models.memory.u64.checked-mul",
    ];
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &defs,
        GpuDialect::Hip,
    )
    .unwrap();

    let vals = [0u64, 1, 2, 7, 0x7FFF_FFFF, 0x8000_0000, u64::from(u32::MAX)];
    for def in [
        "stdlib.models.memory.u32.add",
        "stdlib.models.memory.u32.sub",
        "stdlib.models.memory.u32.mul",
        "stdlib.models.memory.u32.less",
        "stdlib.models.memory.u32.less_equal",
        "stdlib.models.memory.u32.equal",
    ] {
        let r = catena_to_region(&prog, def).unwrap();
        assert!(region_to_uregion(&r).is_ok(), "{def} must translate to Lean");
        for &a in &vals {
            for &b in &vals {
                assert_agree(&prog, def, &r, &[a, b]);
            }
        }
    }
    // Confirm 32-bit wrap-around specifically (0 - 1 == u32::MAX, u32::MAX + 1 == 0).
    let r_sub = catena_to_region(&prog, "stdlib.models.memory.u32.sub").unwrap();
    assert_eq!(eval_region(&r_sub, &[0, 1]), vec![u64::from(u32::MAX)]);
    assert_eq!(
        eval_region_honest(&r_sub, &[0, 1]).unwrap(),
        vec![u64::from(u32::MAX)]
    );

    for def in [
        "stdlib.models.memory.u32.div",
        "stdlib.models.memory.u32.rem",
    ] {
        let r = catena_to_region(&prog, def).unwrap();
        assert!(region_to_uregion(&r).is_ok(), "{def} must translate to Lean");
        for &a in &vals {
            for &b in &vals {
                if b == 0 {
                    assert!(matches!(eval_words(&prog, def, &[a, 0]), Err(CatenaError::Trap(_))));
                    assert!(eval_region_honest(&r, &[a, 0]).is_err());
                } else {
                    assert_agree(&prog, def, &r, &[a, b]);
                }
            }
        }
    }

    let r_widen = catena_to_region(&prog, "stdlib.models.memory.u32.to-u64").unwrap();
    for &a in &vals {
        assert_agree(&prog, "stdlib.models.memory.u32.to-u64", &r_widen, &[a]);
    }

    let r_narrow = catena_to_region(&prog, "stdlib.models.memory.fold-count-u32").unwrap();
    for &a in &vals {
        assert_agree(&prog, "stdlib.models.memory.fold-count-u32", &r_narrow, &[a]);
    }
    assert!(matches!(
        eval_words(&prog, "stdlib.models.memory.fold-count-u32", &[1u64 << 32]),
        Err(CatenaError::Trap(_))
    ));
    assert!(eval_region_honest(&r_narrow, &[1u64 << 32]).is_err());

    // `u64.checked-mul` exercises `stdlib.assert.assert_true`.
    let r_cmul = catena_to_region(&prog, "stdlib.models.memory.u64.checked-mul").unwrap();
    assert!(region_to_uregion(&r_cmul).is_ok());
    for (a, b) in [(0, u64::MAX), (u64::MAX, 1), (3, 5), (1 << 30, 1 << 30)] {
        assert_agree(&prog, "stdlib.models.memory.u64.checked-mul", &r_cmul, &[a, b]);
    }
    assert!(matches!(
        eval_words(&prog, "stdlib.models.memory.u64.checked-mul", &[1 << 40, 1 << 40]),
        Err(CatenaError::Trap(_))
    ));
    assert!(eval_region_honest(&r_cmul, &[1 << 40, 1 << 40]).is_err());
}

#[test]
fn f32_primitives_match_hardware_ieee754_bit_for_bit() {
    let defs = [
        "stdlib.models.memory.f32.add",
        "stdlib.models.memory.f32.sub",
        "stdlib.models.memory.f32.mul",
        "stdlib.models.memory.f32.div",
        "stdlib.models.memory.f32.max",
        "stdlib.models.memory.f32.less",
        "stdlib.models.memory.f32.less_equal",
        "stdlib.models.memory.f32.greater",
        "stdlib.models.memory.f32.negate",
        "stdlib.models.memory.u32.to-f32",
    ];
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &defs,
        GpuDialect::Hip,
    )
    .unwrap();

    let edge_f32: Vec<u64> = [
        0.0f32.to_bits(),
        (-0.0f32).to_bits(),
        1.0f32.to_bits(),
        (-1.0f32).to_bits(),
        0.5f32.to_bits(),
        (-0.5f32).to_bits(),
        1.5f32.to_bits(),
        3.0f32.to_bits(),
        (1.0f32 / 3.0f32).to_bits(),
        // RNE tie-to-even values
        1.0f32.to_bits() + 1,
        (2.0f32.powi(-24)).to_bits(),
        (2.0f32.powi(-25)).to_bits(),
        // Subnormals and normal/subnormal boundary
        1u32,
        2u32,
        0x0040_0000u32,
        0x007F_FFFFu32,
        f32::MIN_POSITIVE.to_bits(),
        // Extremes & specials
        f32::MAX.to_bits(),
        (-f32::MAX).to_bits(),
        f32::INFINITY.to_bits(),
        f32::NEG_INFINITY.to_bits(),
        0x7FC0_0000u32, // quiet NaN
    ]
    .into_iter()
    .map(u64::from)
    .collect();

    for def in [
        "stdlib.models.memory.f32.add",
        "stdlib.models.memory.f32.sub",
        "stdlib.models.memory.f32.mul",
        "stdlib.models.memory.f32.div",
        "stdlib.models.memory.f32.max",
        "stdlib.models.memory.f32.less",
        "stdlib.models.memory.f32.less_equal",
        "stdlib.models.memory.f32.greater",
    ] {
        let r = catena_to_region(&prog, def).unwrap();
        assert!(region_to_uregion(&r).is_ok(), "{def} must translate to Lean");
        for &a in &edge_f32 {
            for &b in &edge_f32 {
                assert_agree(&prog, def, &r, &[a, b]);
            }
        }
    }

    let r_neg = catena_to_region(&prog, "stdlib.models.memory.f32.negate").unwrap();
    for &a in &edge_f32 {
        assert_agree(&prog, "stdlib.models.memory.f32.negate", &r_neg, &[a]);
    }

    let r_u32f = catena_to_region(&prog, "stdlib.models.memory.u32.to-f32").unwrap();
    for u in [
        0u64,
        1,
        2,
        3,
        255,
        256,
        (1 << 24) - 1,
        1 << 24,
        (1 << 24) + 1,
        (1 << 24) + 2,
        (1 << 24) + 3,
        0x7FFF_FFFF,
        0x8000_0000,
        0xFFFF_FF00,
        0xFFFF_FFFF,
    ] {
        assert_agree(&prog, "stdlib.models.memory.u32.to-f32", &r_u32f, &[u]);
    }
}

#[test]
fn real_ml_math_activations_from_numeric_hex_agree_bit_for_bit() {
    let defs = [
        "stdlib.models.math.exp-scale",
        "stdlib.models.math.exp",
        "stdlib.models.math.silu",
        "stdlib.models.math.sigmoid",
        "stdlib.models.math.softplus",
        "stdlib.models.math.sqrt",
        "stdlib.models.math.rope-sincos",
        "stdlib.models.math.log-positive",
    ];
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &defs,
        GpuDialect::Hip,
    )
    .unwrap();

    // `exp-scale` exercises dynamic `stdlib.math.shift_right` barrel shifter.
    let r_scale = catena_to_region(&prog, "stdlib.models.math.exp-scale").unwrap();
    assert!(region_to_uregion(&r_scale).is_ok());
    for (y, n, neg) in [
        (1.0f32, 0u64, 0u64),
        (1.25f32, 5, 0),
        (1.25f32, 5, 1),
        (1.5f32, 128, 1), // subnormal scaling branch
        (1.75f32, 140, 1),
    ] {
        assert_agree(
            &prog,
            "stdlib.models.math.exp-scale",
            &r_scale,
            &[u64::from(y.to_bits()), n, neg],
        );
    }

    let sample_x = [-10.0f32, -2.5, -0.5, -1e-6, 0.0, 1e-6, 0.5, 1.0, 2.5, 10.0];
    for def in [
        "stdlib.models.math.exp",
        "stdlib.models.math.silu",
        "stdlib.models.math.sigmoid",
        "stdlib.models.math.softplus",
        "stdlib.models.math.sqrt",
    ] {
        let r = catena_to_region(&prog, def).unwrap();
        assert!(region_to_uregion(&r).is_ok(), "{def} must translate to Lean");
        for x in sample_x {
            assert_agree(&prog, def, &r, &[u64::from(x.to_bits())]);
        }
    }

    let r_rope = catena_to_region(&prog, "stdlib.models.math.rope-sincos").unwrap();
    assert_eq!(r_rope.outputs.len(), 2);
    for angle in [0.0f32, 0.25, 1.0, 3.14159, 10.0] {
        assert_agree(
            &prog,
            "stdlib.models.math.rope-sincos",
            &r_rope,
            &[u64::from(angle.to_bits())],
        );
    }

    let r_log = catena_to_region(&prog, "stdlib.models.math.log-positive").unwrap();
    for x in [0.01f32, 0.5, 1.0, 2.7182817, 100.0] {
        assert_agree(
            &prog,
            "stdlib.models.math.log-positive",
            &r_log,
            &[u64::from(x.to_bits())],
        );
    }
}

#[test]
fn bf16_and_bf16x2_ops_agree_bit_for_bit() {
    let src = r#"
(def program test.bf16-dot-add : {(f32 val) (f32 val) (f32 val) (f32 val) (f32 val)} -> (f32 val) =
 ([a0 a1 b0 b1 acc.]
  ([.a0] f32.to-bf16 [ba0.])
  ([.a1] f32.to-bf16 [ba1.])
  ([.b0] f32.to-bf16 [bb0.])
  ([.b1] f32.to-bf16 [bb1.])
  ({[.ba0] [.ba1]} bf16x2.pack [pa.])
  ({[.bb0] [.bb1]} bf16x2.pack [pb.])
  ({[.pa] [.pb] [.acc]} stdlib.models.math.dot-pair-f32 [dot.])
  ({[.ba0] [.bb0]} stdlib.models.memory.bf16.add [s.])
  ({[.ba1] [.bb1]} stdlib.models.memory.bf16.mul [p.])
  ([.s] bf16.to-f32 [sf.])
  ([.p] bf16.to-f32 [pf.])
  ({[.dot] [.sf]} stdlib.models.memory.f32.add [t.])
  ({[.t] [.pf]} stdlib.models.memory.f32.add [out.])
  [.out]
 ))
"#;
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, src]),
        &["test.bf16-dot-add"],
        GpuDialect::Hip,
    )
    .unwrap();
    let r = catena_to_region(&prog, "test.bf16-dot-add").unwrap();
    assert!(region_to_uregion(&r).is_ok());
    for ins in [
        [1.5f32, -2.25, 0.5, 3.0, 0.125],
        [0.0, -0.0, 1.0, 1.0, -1.0],
        [1e-3, 1e3, -1e-3, 0.3333, 42.0],
    ] {
        let bits: Vec<u64> = ins.iter().map(|f| u64::from(f.to_bits())).collect();
        assert_agree(&prog, "test.bf16-dot-add", &r, &bits);
    }
}

#[test]
fn static_fold_lowers_to_theta_and_dynamic_fold_is_refused() {
    let src = r#"
(def program test.shr32 : {(u64 val)} -> (u64 val) =
 ([x.]
  ({[.x] (const.u64.0x0000000000000020)} stdlib.models.memory.u64.shr [out.])
  [.out]
 ))
(def program test.shr0 : {(u64 val)} -> (u64 val) =
 ([x.]
  ({[.x] (const.u64.0x0000000000000000)} stdlib.models.memory.u64.shr [out.])
  [.out]
 ))
"#;
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, src]),
        &["test.shr32", "test.shr0", "stdlib.models.memory.u64.shr"],
        GpuDialect::Hip,
    )
    .unwrap();

    let r32 = catena_to_region(&prog, "test.shr32").unwrap();
    let has_theta32 = r32.nodes.iter().any(|n| match n {
        Node::Theta { trip: 32, .. } => true,
        _ => false,
    });
    assert!(has_theta32, "static fold must lower to Node::Theta(32)");
    assert!(region_to_uregion(&r32).is_ok());
    for x in [0u64, 1, 0xFFFF_FFFF, 0x1_0000_0000, 0xDEAD_BEEF_CAFE_BABE, u64::MAX] {
        assert_agree(&prog, "test.shr32", &r32, &[x]);
        assert_eq!(eval_region(&r32, &[x]), vec![x >> 32]);
    }

    let r0 = catena_to_region(&prog, "test.shr0").unwrap();
    for x in [0u64, 42, u64::MAX] {
        assert_agree(&prog, "test.shr0", &r0, &[x]);
        assert_eq!(eval_region(&r0, &[x]), vec![x]);
    }

    // Dynamic-bound fold is refused for Region lowering, but EvalBackend evaluates it.
    assert!(matches!(
        catena_to_region(&prog, "stdlib.models.memory.u64.shr"),
        Err(CatenaError::Unsupported { .. })
    ));
    assert_eq!(
        eval_words(&prog, "stdlib.models.memory.u64.shr", &[0x1234_5678, 8]).unwrap(),
        vec![0x12_3456]
    );
}

#[test]
fn pure_mem_descriptors_lower_while_mem_derefs_are_refused() {
    let defs = [
        "stdlib.models.memory.own-count-f32",
        "stdlib.models.memory.own-count-u64",
        "stdlib.models.memory.ref-count-bf16",
        "stdlib.models.memory.select-own",
        "stdlib.models.memory.select-ref",
        "stdlib.models.memory.alloc-u64",
        "stdlib.models.memory.free",
    ];
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &defs,
        GpuDialect::Hip,
    )
    .unwrap();

    let r_f32 = catena_to_region(&prog, "stdlib.models.memory.own-count-f32").unwrap();
    assert_eq!(r_f32.inputs.len(), 2);
    assert_agree(&prog, "stdlib.models.memory.own-count-f32", &r_f32, &[0x1000, 64]);
    assert_eq!(eval_region(&r_f32, &[0x1000, 64]), vec![16]);
    assert_agree(&prog, "stdlib.models.memory.own-count-f32", &r_f32, &[0, 0]);
    // Unaligned length or null non-empty pointer traps in EvalBackend and fails eval_honest.
    assert!(matches!(
        eval_words(&prog, "stdlib.models.memory.own-count-f32", &[0x1000, 6]),
        Err(CatenaError::Trap(_))
    ));
    assert!(eval_region_honest(&r_f32, &[0x1000, 6]).is_err());
    assert!(matches!(
        eval_words(&prog, "stdlib.models.memory.own-count-f32", &[0, 64]),
        Err(CatenaError::Trap(_))
    ));
    assert!(eval_region_honest(&r_f32, &[0, 64]).is_err());

    let r_sel = catena_to_region(&prog, "stdlib.models.memory.select-own").unwrap();
    assert_eq!(r_sel.inputs.len(), 5);
    assert_eq!(r_sel.outputs.len(), 2);
    assert_agree(
        &prog,
        "stdlib.models.memory.select-own",
        &r_sel,
        &[1, 0x1000, 64, 0x2000, 128],
    );
    assert_eq!(
        eval_region(&r_sel, &[1, 0x1000, 64, 0x2000, 128]),
        vec![0x1000, 64]
    );
    assert_agree(
        &prog,
        "stdlib.models.memory.select-own",
        &r_sel,
        &[0, 0x1000, 64, 0x2000, 128],
    );
    assert_eq!(
        eval_region(&r_sel, &[0, 0x1000, 64, 0x2000, 128]),
        vec![0x2000, 128]
    );

    // Actual heap allocation / free / memory effects remain refused.
    assert!(matches!(
        catena_to_region(&prog, "stdlib.models.memory.alloc-u64"),
        Err(CatenaError::Unsupported { .. })
    ));
    assert!(matches!(
        catena_to_region(&prog, "stdlib.models.memory.free"),
        Err(CatenaError::Unsupported { .. })
    ));
}

#[test]
fn prepare_sources_instantiates_templates_and_lowers_layout() {
    let tpl = r#"
(def program test.layout.key-size : 1 -> (u64 val) =
 (unit.elim ({(const.u64.0x{{KEY_HEADS}}) (const.u64.0x{{KEY_DIM}})} stdlib.models.memory.u64.mul)))
(def program test.layout.flux-row : {(u64 val)} -> (u64 val) =
 ([rows.] ({[.rows] @hidden@} stdlib.models.memory.u64.mul)))
({[.ignored] (const.u64.0x0000000000000001)} stdlib.models.memory.u64.add [snippet.])
"#;
    let prepared = sources::prepare_sources([tpl]);
    let mut texts = sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]);
    texts.push(&prepared[0]);
    let prog = CatenaProgram::compile(
        texts,
        &["test.layout.key-size", "test.layout.flux-row"],
        GpuDialect::Hip,
    )
    .unwrap();

    let rk = catena_to_region(&prog, "test.layout.key-size").unwrap();
    assert_agree(&prog, "test.layout.key-size", &rk, &[]);
    assert_eq!(eval_region(&rk, &[]), vec![4 * 64]);

    let rf = catena_to_region(&prog, "test.layout.flux-row").unwrap();
    assert_agree(&prog, "test.layout.flux-row", &rf, &[12]);
    assert_eq!(eval_region(&rf, &[12]), vec![12 * 3072]);
}
