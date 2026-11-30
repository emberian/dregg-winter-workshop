//! Monoidal structure, layering, evaluation and partial evaluation of CSR open hypergraphs.

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::dcbor::{self, Cbor};
use dsig_field::keccak::turboshake256;
use dsig_field::{Ext5, Fp};
use dsig_hypergraph::test_circuit;
use dsig_hypergraph::open_hypergraph::schwartz_zippel_equivalent;
use dsig_hypergraph::open_hypergraph::loader::TEST_CIRCUITS_CBOR;
use dsig_hypergraph::{HgError, LoadError, Op, OpenHypergraph, load_pinned_bundle};


fn fps(rng: &mut SplitMix64, n: usize) -> Vec<Fp> {
    (0..n).map(|_| rng.fp()).collect()
}

/// A reference evaluator: repeated sweeps until every wire is known, no layering.
fn naive_eval(g: &OpenHypergraph, x: &[Fp]) -> Vec<Fp> {
    let mut val: Vec<Option<Fp>> = vec![None; g.num_wires()];
    for (w, v) in g.inputs.iter().zip(x) {
        val[*w as usize] = Some(*v);
    }
    let mut done = vec![false; g.num_edges()];
    while done.iter().any(|d| !d) {
        for e in 0..g.num_edges() {
            if done[e] {
                continue;
            }
            let ins: Option<Vec<Fp>> = g.sources(e).iter().map(|w| val[*w as usize]).collect();
            if let Some(ins) = ins {
                let mut outs = vec![Fp::ZERO; g.targets(e).len()];
                g.ops[e].eval(g.payload(e), &ins, &mut outs, e).unwrap();
                for (w, v) in g.targets(e).iter().zip(outs) {
                    val[*w as usize] = Some(v);
                }
                done[e] = true;
            }
        }
    }
    g.outputs.iter().map(|w| val[*w as usize].unwrap()).collect()
}

#[test]
fn layered_eval_matches_naive_eval() {
    let mut rng = SplitMix64::new(11);
    for i in 0..20 {
        let g = test_circuit(&format!("open_eval_{i}")).unwrap();
        g.validate().unwrap();
        let x = fps(&mut rng, 6);
        assert_eq!(g.eval(&x).unwrap(), naive_eval(&g, &x));
    }
    // Wide layers take the parallel path.
    let g = test_circuit("open_eval_20").unwrap();
    let x = fps(&mut rng, 256);
    assert_eq!(g.eval(&x).unwrap(), naive_eval(&g, &x));
}

#[test]
fn layers_are_topological_and_independent() {
    let g = test_circuit("open_layers_0").unwrap();
    let layers = g.stratify_parallel_layers().unwrap();
    assert_eq!(layers.edges.len(), g.num_edges());
    assert!(layers.layer(0).is_empty());
    for l in 1..layers.depth() {
        for &e in layers.layer(l) {
            for w in g.sources(e as usize) {
                assert!(layers.wire_level[*w as usize] < l as u32, "source of a later layer");
            }
            for w in g.targets(e as usize) {
                assert_eq!(layers.wire_level[*w as usize], l as u32);
            }
        }
    }
    let g = test_circuit("open_layers_1").unwrap();
    let layers = g.stratify_parallel_layers().unwrap();
    assert_eq!(layers.depth(), 7);
    assert!((1..7).all(|l| layers.layer(l).len() == if l == 4 { 1 } else { 64 }));
}

#[test]
fn tensor_and_compose_denote_product_and_composite() {
    let mut rng = SplitMix64::new(13);
    let f = test_circuit("open_tensor_0").unwrap();
    let g = test_circuit("open_tensor_1").unwrap();
    let h = test_circuit("open_tensor_2").unwrap();
    let k = test_circuit("open_tensor_3").unwrap();
    let x = fps(&mut rng, 4);
    let gf = f.compose(&g).unwrap();
    gf.validate().unwrap();
    assert_eq!(gf.eval(&x).unwrap(), g.eval(&f.eval(&x).unwrap()).unwrap());
    // Associativity.
    let left = f.compose(&g).unwrap().compose(&h).unwrap();
    let right = f.compose(&g.compose(&h).unwrap()).unwrap();
    assert_eq!(left.eval(&x).unwrap(), right.eval(&x).unwrap());
    // Units.
    let id_a = OpenHypergraph::identity(&f.input_sorts());
    let id_b = OpenHypergraph::identity(&f.output_sorts());
    assert_eq!(id_a.compose(&f).unwrap().eval(&x).unwrap(), f.eval(&x).unwrap());
    assert_eq!(f.compose(&id_b).unwrap().eval(&x).unwrap(), f.eval(&x).unwrap());
    // Tensor and interchange: (f (x) h) ; (g (x) k') = (f ; g) (x) (h ; k').
    let kp = test_circuit("open_tensor_4").unwrap();
    let y = fps(&mut rng, 2);
    let fh = f.tensor(&h);
    fh.validate().unwrap();
    let xy = [x.clone(), y.clone()].concat();
    assert_eq!(fh.eval(&xy).unwrap(), [f.eval(&x).unwrap(), h.eval(&y).unwrap()].concat());
    let lhs = fh.compose(&g.tensor(&kp)).unwrap();
    let rhs = f.compose(&g).unwrap().tensor(&h.compose(&kp).unwrap());
    assert_eq!(lhs.eval(&xy).unwrap(), rhs.eval(&xy).unwrap());
    // Symmetry is an involution and swaps.
    let a = f.output_sorts();
    let b = k.output_sorts();
    let sw = OpenHypergraph::swap(&a, &b);
    let v = fps(&mut rng, a.len() + b.len());
    let swapped = sw.eval(&v).unwrap();
    assert_eq!(swapped, [&v[a.len()..], &v[..a.len()]].concat());
    assert_eq!(sw.compose(&OpenHypergraph::swap(&b, &a)).unwrap().eval(&v).unwrap(), v);
    // Mismatched boundaries are refused.
    assert_eq!(f.compose(&h).unwrap_err(), HgError::Boundary);
}

#[test]
fn compose_is_a_pushout_on_wires() {
    // Composing through identities adds no wires beyond the quotient.
    let f = test_circuit("open_pushout_0").unwrap();
    let id = OpenHypergraph::identity(&f.output_sorts());
    let c = f.compose(&id).unwrap();
    assert_eq!(c.num_wires(), f.num_wires());
    assert_eq!(c.num_edges(), f.num_edges());
    // A copy (output listed twice) followed by a binary op shares one wire.
    let copy = test_circuit("open_copy").unwrap();
    let mul = OpenHypergraph::singleton(Op::Mul, &[]);
    let sq = copy.compose(&mul).unwrap();
    assert_eq!(sq.num_wires(), 2);
    assert_eq!(sq.eval(&[Fp::new(7)]).unwrap(), vec![Fp::new(49)]);
}

/// Load the pinned bundle with `f` applied to the CBOR value of the fixture `name`, re-encoded
/// and re-pinned, and return how many graphs load. The loader is the only way to a graph, so a
/// malformed graph is a patched one.
fn patched(name: &str, f: impl Fn(&mut Vec<(Cbor, Cbor)>)) -> Result<usize, LoadError> {
    let Some(Cbor::Array(mut entries)) = dcbor::decode(TEST_CIRCUITS_CBOR) else { panic!("bundle") };
    let entry = entries
        .iter_mut()
        .find(|e| matches!(e, Cbor::Array(x) if x[0] == Cbor::Text(name.as_bytes().to_vec())))
        .expect("fixture");
    let Cbor::Array(pair) = entry else { unreachable!() };
    let Cbor::Map(kvs) = &mut pair[1] else { panic!("map") };
    f(kvs);
    let bytes = dcbor::encode_to_vec(&Cbor::Array(entries));
    let mut pin = [0u8; 32];
    turboshake256(&bytes, 0x21, &mut pin);
    load_pinned_bundle(&bytes, &pin.iter().map(|b| format!("{b:02x}")).collect::<String>()).map(|b| b.len())
}

fn set(kvs: &mut [(Cbor, Cbor)], key: &str, v: Cbor) {
    kvs.iter_mut().find(|(k, _)| *k == Cbor::Text(key.as_bytes().to_vec())).expect("key").1 = v;
}

/// A join (one wire listed twice as input, `Hg.ordered` requires distinct inputs) is refused by
/// the loader, so no loaded graph composes into a wire with two drivers. Cycles, wires driven
/// twice and sort errors are refused the same way (`tests/hypergraph_kat.rs`,
/// `structurally_bad_graphs_are_rejected_even_with_a_matching_pin`).
#[test]
fn non_functional_graphs_are_refused() {
    let two = test_circuit("open_two").unwrap();
    assert_eq!(two.eval(&[Fp::new(3), Fp::new(4)]).unwrap(), vec![Fp::new(7), Fp::new(12)]);
    assert!(patched("open_copy", |_| ()).is_ok());
    let join = patched("open_copy", |kvs| {
        set(kvs, "inputs", Cbor::Array(vec![Cbor::Uint(0), Cbor::Uint(0)]));
        set(kvs, "outputs", Cbor::Array(vec![Cbor::Uint(0)]));
    });
    assert_eq!(join.err(), Some(LoadError::Graph(HgError::NotFunctional { wire: 0 })));
}

#[test]
fn lookups_evaluate_and_check_range() {
    // `T[i] x` with `T[k] = k^2 + 3`, `k < 16`.
    let g = test_circuit("open_lookup_sq").unwrap();
    assert_eq!(g.eval(&[Fp::new(5), Fp::new(2)]).unwrap(), vec![Fp::new(56)]);
    assert!(matches!(g.eval(&[Fp::new(16), Fp::ONE]), Err(HgError::Index { .. })));
    let e = Ext5([Fp::ONE, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    assert!(matches!(g.eval(&[e, Ext5::ONE]), Err(HgError::Index { .. })));
}

#[test]
fn specialization_preserves_the_function() {
    let mut rng = SplitMix64::new(15);
    let mut xr = XofRng::from_seed([15; 32]);
    let mut shrank = 0;
    for i in 0..30 {
        let g = test_circuit(&format!("open_spec_{i}")).unwrap();
        let known: Vec<(usize, Fp)> = (0..8).filter(|j| (j + i) % 3 != 0).map(|j| (j, rng.fp())).collect();
        let s = g.specialize_and_cse(&known).unwrap();
        s.validate().unwrap();
        assert_eq!(s.inputs.len(), 8 - known.len());
        for _ in 0..5 {
            let free = fps(&mut rng, s.inputs.len());
            let mut it = free.iter();
            let full: Vec<Fp> = (0..8).map(|j| known.iter().find(|k| k.0 == j).map_or_else(|| *it.next().unwrap(), |k| k.1)).collect();
            assert_eq!(s.eval(&free).unwrap(), g.eval(&full).unwrap());
        }
        assert_eq!(schwartz_zippel_equivalent(&g, &s, &known, 3, &mut xr).unwrap(), Some(true));
        shrank += (s.num_edges() < g.num_edges()) as usize;
    }
    // 22 of the 30 pinned fixtures shrink with these inputs.
    assert!(shrank >= 20, "partial evaluation should shrink most graphs, shrank {shrank}");
}

#[test]
fn specialization_folds_constants_and_shares_subterms() {
    // `((x y + y x) + c c) 1 + 0` and a dead `x x`: a commutative duplicate, a term constant
    // once `c` is known, `1 x`, `x + 0`, and an edge nobody reads.
    let g = test_circuit("open_fold").unwrap();
    let s = g.specialize_and_cse(&[(2, Fp::new(3))]).unwrap();
    let count = |op: fn(&Op) -> bool| s.ops.iter().filter(|o| op(o)).count();
    assert_eq!(count(|o| matches!(o, Op::Mul)), 1, "{s:?}");
    assert_eq!(count(|o| matches!(o, Op::Add)), 2);
    assert_eq!(count(|o| matches!(o, Op::Const(_))), 1);
    assert_eq!(s.num_edges(), 4);
    assert_eq!(s.eval(&[Fp::new(2), Fp::new(5)]).unwrap(), vec![Fp::new(29)]);
    // Everything known: a single constant.
    let all = g.specialize_and_cse(&[(0, Fp::new(2)), (1, Fp::new(5)), (2, Fp::new(3))]).unwrap();
    assert_eq!(all.ops, vec![Op::Const(Fp::new(29))]);
}

#[test]
fn specialization_turns_known_matrices_into_matvec_and_known_indices_into_constants() {
    // `y = M v` (`M` a 2 x 3 input), `z = y_0 T[i]` with `T[k] = 100 + k`; outputs `z, y_1`.
    let g = test_circuit("open_spec_matvec").unwrap();
    let mut rng = SplitMix64::new(16);
    let mvals = fps(&mut rng, 6);
    let mut known: Vec<(usize, Fp)> = mvals.iter().enumerate().map(|(j, x)| (j, *x)).collect();
    known.push((9, Fp::new(5)));
    let s = g.specialize_and_cse(&known).unwrap();
    assert!(s.ops.iter().any(|o| matches!(o, Op::MatVec { .. })));
    assert!(!s.ops.iter().any(|o| matches!(o, Op::VarMatVec { .. } | Op::Lookup { .. })));
    let vv = fps(&mut rng, 3);
    let full = [mvals.clone(), vv.clone(), vec![Fp::new(5)]].concat();
    assert_eq!(s.eval(&vv).unwrap(), g.eval(&full).unwrap());
}

#[test]
fn schwartz_zippel_rejects_a_wrong_specialization() {
    let mut rng = SplitMix64::new(17);
    let mut xr = XofRng::from_seed([17; 32]);
    let g = test_circuit("open_sz_0").unwrap();
    let known = [(1usize, Fp::new(4))];
    let mut s = g.specialize_and_cse(&known).unwrap();
    let pos = s.ops.iter().position(|o| matches!(o, Op::Scale(_) | Op::Const(_))).expect("a scalar to corrupt");
    s.ops[pos] = match s.ops[pos] {
        Op::Scale(c) => Op::Scale(c + Fp::ONE),
        Op::Const(c) => Op::Const(c + Fp::ONE),
        _ => unreachable!(),
    };
    // Corrupting a scalar the outputs depend on changes the function; if pruning left it
    // dead, the test would be vacuous, so check the outputs actually moved first.
    let free = fps(&mut rng, s.inputs.len());
    let mut it = free.iter();
    let full: Vec<Fp> = (0..5).map(|j| if j == 1 { Fp::new(4) } else { *it.next().unwrap() }).collect();
    assert_ne!(s.eval(&free).unwrap(), g.eval(&full).unwrap());
    assert_eq!(schwartz_zippel_equivalent(&g, &s, &known, 2, &mut xr).unwrap(), Some(false));
}

