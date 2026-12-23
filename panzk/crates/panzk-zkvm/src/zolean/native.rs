//! Word-oriented adapter for the native Lean certificate kernels.
use super::*;

fn level_fields(kind: ZoleanLevelKind) -> (u64, Option<u32>, Option<u32>) {
    use ZoleanLevelKind::*;
    match kind {
        Zero => (0, None, None),
        Succ(u) => (1, Some(u), None),
        Max(a, b) => (2, Some(a), Some(b)),
        Imax(a, b) => (3, Some(a), Some(b)),
        Param(p) => (4, Some(p), None),
        ListNil => (5, None, None),
        ListCons(h, t) => (6, Some(h), Some(t)),
    }
}

pub(super) fn levels(w: &ZoleanWitness) -> Result<Vec<CertLevel>, ZoleanError> {
    let input: Vec<_> = w
        .levels
        .iter()
        .map(|&kind| {
            let (tag, a, b) = level_fields(kind);
            [tag, pack32(a.unwrap_or(0) as u64, b.unwrap_or(0) as u64)]
        })
        .collect();
    let mut output = vec![[0; 8]; input.len()];
    if !lean_ffi::run(0, &[], input.as_flattened(), output.as_flattened_mut()) {
        return Err(ZoleanError::InvalidWitness("level child out of bounds/order".into()));
    }
    Ok(output
        .into_iter()
        .map(|[mword, kids, lval, has_param, a, b, c, d]| CertLevel {
            mword,
            kids,
            lval,
            has_param,
            hash: [a, b, c, d],
        })
        .collect())
}

fn level_words(l: &CertLevel) -> [u64; 8] {
    let [a, b, c, d] = l.hash;
    [l.mword, l.kids, l.lval, l.has_param, a, b, c, d]
}

fn expr_words(kind: ZoleanExprKind) -> [u64; 6] {
    use ZoleanExprKind::*;
    match kind {
        Bvar(i) => [0, i, 0, 0, 0, 0],
        Fvar(x) => [1, x, 0, 0, 0, 0],
        Sort(u) => [2, u as u64, 0, 0, 0, 0],
        Const {
            const_id,
            ulst,
            is_ctor_nf,
            ..
        } => [3, const_id, ulst as u64, is_ctor_nf as u64, 0, 0],
        App(f, a) => [4, f as u64, a as u64, 0, 0, 0],
        Lam(t, b) => [5, t as u64, b as u64, 0, 0, 0],
        ForallE(t, b) => [6, t as u64, b as u64, 0, 0, 0],
        LetE(t, v, b) => [7, t as u64, v as u64, b as u64, 0, 0],
        LitNat(n) => [8, n, 0, 0, 0, 0],
        Proj {
            struct_id,
            field_idx,
            expr,
        } => [9, struct_id, field_idx, expr as u64, 0, 0],
        OpaqueSubterm {
            has_fvar,
            has_lparam,
            is_ctor_nf,
            bvar_range,
            fvb,
            expr_hash,
            ..
        } => {
            let mword = OPAQUE_SUBTERM_SUMMARY_LO32
                | (u64::from(has_fvar) << 8)
                | (u64::from(has_lparam) << 9)
                | (u64::from(is_ctor_nf) << 10)
                | ((bvar_range as u64) << 16)
                | ((fvb as u64) << 32);
            let [a, b, c, d] = expr_hash;
            [10, mword, a, b, c, d]
        }
    }
}

pub(super) fn exprs(w: &ZoleanWitness, lvls: &[CertLevel]) -> Result<Vec<CertExpr>, ZoleanError> {
    let levels: Vec<_> = lvls.iter().map(level_words).collect();
    let input: Vec<_> = w.exprs.iter().copied().map(expr_words).collect();
    let mut output = vec![[0; 8]; input.len()];
    if !lean_ffi::run(
        1,
        levels.as_flattened(),
        input.as_flattened(),
        output.as_flattened_mut(),
    ) {
        return Err(ZoleanError::InvalidWitness(
            "expr variable index or level/child handle out of bounds/order".into(),
        ));
    }
    Ok(output
        .into_iter()
        .map(|[mword, d1, kids, aux, a, b, c, d]| CertExpr {
            mword,
            d1,
            kids,
            aux,
            expr_hash: [a, b, c, d],
        })
        .collect())
}

pub(super) fn hol(ar: &[HolNode]) -> Result<Vec<[u64; 4]>, ZoleanError> {
    let input: Vec<_> = ar.iter().map(HolNode::pack).collect();
    let mut output = vec![[0; 4]; ar.len()];
    if !lean_ffi::run(2, &[], input.as_flattened(), output.as_flattened_mut()) {
        return Err(ZoleanError::InvalidWitness("HOL child out of bounds/order".into()));
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn witness() -> ZoleanWitness {
        ZoleanWitness {
            levels: vec![],
            exprs: vec![],
            facts: vec![],
            goal_fact_idx: 0,
            goal_expr_idx: 0,
            bus_ports: vec![],
            nat_env_idx: None,
            reflect: None,
        }
    }

    fn compare(w: &ZoleanWitness) {
        let ls = levels(w).unwrap();
        let expected = w.certify_levels_rust().unwrap();
        assert_eq!(ls, expected);
        assert_eq!(exprs(w, &ls).unwrap(), w.certify_exprs_rust(&expected).unwrap());
    }

    #[test]
    fn lean_all_constructors() {
        use ZoleanExprKind::*;
        use ZoleanLevelKind::*;
        let mut w = witness();
        compare(&w);
        w.levels = vec![
            Zero,
            Succ(0),
            Param(u32::MAX),
            Max(1, 2),
            Imax(3, 0),
            Imax(1, 2),
            ListNil,
            ListCons(2, 6),
            ListCons(1, 7),
        ];
        w.exprs = vec![
            Bvar(2),
            Fvar(41),
            Sort(3),
            Const {
                const_id: u64::MAX,
                ulst: 8,
                is_ctor_nf: true,
                ctor_env_idx: Some(7),
            },
            App(3, 1),
            Lam(2, 0),
            ForallE(5, 4),
            LetE(2, 4, 0),
            LitNat(u64::MAX),
            Proj {
                struct_id: 17,
                field_idx: 4,
                expr: 7,
            },
            OpaqueSubterm {
                has_fvar: true,
                has_lparam: false,
                is_ctor_nf: true,
                bvar_range: u16::MAX,
                fvb: u32::MAX,
                expr_hash: [9, 17, 23, u64::MAX],
                env_idx: 8,
            },
            App(10, 9),
            Bvar(65534),
            Fvar(0xFFFF_FFFE),
        ];
        compare(&w);
    }

    #[test]
    fn lean_exported_witness() {
        let tables = ZkLeanTables::parse(crate::zklean::DEFAULT_WIT).unwrap();
        let (_, w) = ZoleanWitness::from_zlwit(&tables, &Default::default()).unwrap();
        compare(&w);
    }

    #[test]
    fn invalid_handles_and_variable_indices() {
        use ZoleanExprKind::*;
        use ZoleanLevelKind::*;
        let mut w = witness();
        for bad in [Succ(1), Max(0, 2), Imax(u32::MAX, 0), ListCons(0, 1)] {
            w.levels = vec![Zero, bad, Zero];
            assert!(matches!(w.certify_levels_rust(), Err(ZoleanError::InvalidWitness(_))));
            assert!(matches!(levels(&w), Err(ZoleanError::InvalidWitness(_))), "{bad:?}");
        }
        w.levels = vec![Zero];
        let ls = w.certify_levels_rust().unwrap();
        for bad in [
            Bvar(65535),
            Bvar(65536),
            Bvar(u64::MAX),
            Fvar(0xFFFF_FFFF),
            Fvar(1 << 32),
            Fvar(u64::MAX),
            Sort(1),
            Const {
                const_id: 1,
                ulst: u32::MAX,
                is_ctor_nf: false,
                ctor_env_idx: None,
            },
            App(0, 1),
            Lam(2, 0),
            ForallE(0, 2),
            LetE(0, 0, 1),
            LetE(0, 2, 0),
            Proj {
                struct_id: 7,
                field_idx: 3,
                expr: u32::MAX,
            },
        ] {
            w.exprs = vec![Bvar(1), bad, LitNat(3)];
            assert!(matches!(w.certify_exprs_rust(&ls), Err(ZoleanError::InvalidWitness(_))));
            assert!(matches!(exprs(&w, &ls), Err(ZoleanError::InvalidWitness(_))), "{bad:?}");
        }
    }

    #[test]
    fn hol_all_tags_and_sample_dag() {
        let (dag, _) = zkhol::sample_dag();
        let nodes: Vec<_> = (0..=10)
            .map(|tag| HolNode {
                tag,
                rng: u16::MAX,
                a: if tag <= 6 { u32::MAX } else { 2 },
                b: 0,
                c: 1,
            })
            .collect();
        for ar in [&[][..], &nodes[..], &dag.w.ar[..]] {
            assert_eq!(hol(ar).unwrap(), hol_node_sem_hash_rust(ar).unwrap());
        }
    }

    #[test]
    fn hol_invalid_handles_are_refused() {
        for (a, b, c) in [(1, 0, 0), (0, 2, 0), (0, 0, u32::MAX)] {
            let ar = [
                HolNode {
                    tag: 0,
                    rng: 0,
                    a: 0,
                    b: 0,
                    c: 0,
                },
                HolNode {
                    tag: 7,
                    rng: 0,
                    a,
                    b,
                    c,
                },
            ];
            assert!(matches!(hol_node_sem_hash_rust(&ar), Err(ZoleanError::InvalidWitness(_))));
            assert!(matches!(hol(&ar), Err(ZoleanError::InvalidWitness(_))));
        }
    }

    // Captured from the pre-projection implementation (6895e18c). Keep a
    // byte-level control independent of both current row implementations.
    #[test]
    fn everyday_receipt_matches_original() {
        use dsig_realcrypto::sha256::sha256;
        let t = ZkLeanTables::parse(crate::zklean::DEFAULT_WIT).unwrap();
        let (env, w) = ZoleanWitness::from_zlwit(&t, &Default::default()).unwrap();
        let cert =
            ZoleanCert::prove_zklean_zk_with_fixed_seed_for_testing(&env, &w, BinZkProfile::Everyday80, [61; 32])
                .unwrap();
        let bytes = cert.to_bytes();
        assert_eq!(bytes.len(), 393016);
        assert_eq!(
            crate::zklean::hex(&sha256(&bytes)),
            "829c44e3fb113de79b4de7f618178607f45edd102e0bc41773b6c24067decb85"
        );
        cert.verify_closed(
            &env.env_root,
            &w.compute_goal_hash().unwrap(),
            BinZkProfile::Everyday80,
            BinTarget::Qrom128,
        )
        .unwrap();
    }

    #[cfg(feature = "full")]
    #[test]
    fn upgrade_books() {
        use crate::floor_checker::ZkLeanFloor;
        use crate::floor_hol::{GateStep, HolGateStatement, upgrade_gate_dag};
        use std::{hint::black_box, time::Instant};
        fn median<T>(mut f: impl FnMut() -> T) -> u128 {
            let mut ns = [0; 21];
            for t in &mut ns {
                let start = Instant::now();
                drop(black_box(f()));
                *t = start.elapsed().as_nanos();
            }
            ns.sort_unstable();
            ns[10]
        }
        fn arena_pin(words: &[u64]) -> String {
            let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            crate::zklean::hex(&dsig_realcrypto::sha256::sha256(&bytes))
        }
        let floor = ZkLeanFloor::upgrade_gate().unwrap();
        let tables = ZkLeanTables::parse(include_str!("../../artifacts/zklean_upgrade.zlwit")).unwrap();
        let (statement, w) = floor.witness_for(&tables).unwrap();
        compare(&w);
        let (trace, goal) = w.execute(&floor.env).unwrap();
        assert_eq!(goal, statement.goal_hash);
        assert_eq!(
            arena_pin(&trace.arena_words),
            "c0046d8e57171dd6b712fe62bdaf08763e9c900fc822c439ff1adb4211e49477"
        );
        let rust = median(|| {
            let l = w.certify_levels_rust().unwrap();
            w.certify_exprs_rust(&l).unwrap()
        });
        let lean = median(|| {
            let l = w.certify_levels().unwrap();
            w.certify_exprs(&l).unwrap()
        });
        eprintln!(
            "zkLean {} levels {} expressions {} arena words: Rust {rust} ns, Lean {lean} ns",
            w.levels.len(),
            w.exprs.len(),
            trace.arena_words.len()
        );
        let (dag, target) = upgrade_gate_dag(GateStep::New).unwrap();
        let ar = &dag.w.ar;
        assert_eq!(hol(ar).unwrap(), hol_node_sem_hash_rust(ar).unwrap());
        let st = HolGateStatement::from_dag(&dag, target).unwrap();
        let step = &dag.steps[target as usize];
        assert_eq!(st.goal_hash, hol_sequent_hash48(ar, step.hyps, step.concl));
        let (trace, goal) = execute_hol_semvm(&dag, &st.theory, target as usize).unwrap();
        assert_eq!(goal, st.goal_hash);
        assert_eq!(
            arena_pin(&trace.arena_words),
            "5496982ac410e1e6aa5931870a02e6c39f717141228bced915b163bdfaa941e1"
        );
        assert_eq!(trace.statement.outcome, SemOutcome::Ok);
        let rust = median(|| hol_node_sem_hash_rust(ar));
        let lean = median(|| hol_node_sem_hash(ar));
        eprintln!(
            "zkHOL {} nodes {} arena words: Rust {rust} ns, Lean {lean} ns",
            ar.len(),
            trace.arena_words.len()
        );
    }
}
