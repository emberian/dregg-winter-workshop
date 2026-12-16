//! A tiny prime-field backend for a typed scalar subset of Catgrad.
//! Tensor dtype is a *marker*. U32 wraparound is not field arithmetic.
use catgrad::category::{
    core::{Operation, ScalarOp, TensorOp},
    lang::Object,
};
use catgrad::definition::Def;
use catgrad::prelude::*;
use catgrad::ssa::ssa;
use catgrad::typecheck::{DtypeExpr, NdArrayType, ShapeExpr, TypeExpr};
use open_hypergraphs::category::Arrow;
use open_hypergraphs::lax::var::forget::forget;
use serde_json::json;
use std::collections::HashMap;

fn scalar() -> Type {
    Type::Tensor(TypeExpr::NdArrayType(NdArrayType {
        dtype: DtypeExpr::Constant(Dtype::U32),
        shape: ShapeExpr::Shape(vec![]),
    }))
}

struct Residual {
    depth: usize,
    rewire: Option<usize>,
}

impl DynModule for Residual {
    fn path(&self) -> Path {
        Path::new(["epoch27", "residual"]).unwrap()
    }

    fn ty(&self) -> (Vec<Type>, Vec<Type>) {
        (vec![scalar(); 1 + 2 * self.depth], vec![scalar()])
    }

    fn def(&self, _: &Builder, args: Vec<Var>) -> Vec<Var> {
        let mut h = args[0].clone();
        for (i, ab) in args[1..].chunks_exact(2).enumerate() {
            let [a, b] = ab else { unreachable!() };
            let skip = if self.rewire == Some(i) { a } else { &h };
            let product = (h.clone() + a.clone()) * (h.clone() + b.clone());
            h = skip.clone() + product;
        }
        vec![h]
    }
}

fn residual(depth: usize) -> TypedTerm {
    Residual {
        depth,
        rewire: None,
    }
    .term()
    .unwrap()
}

// The right block's private inputs bypass the left one via identity wires.
// The output of the first block is glued to the second block's first input.
fn then(a: &TypedTerm, b: &TypedTerm) -> TypedTerm {
    let rest = b.source_type.len() - 1;
    let pass = Term::identity(vec![Object::Tensor; rest]);
    let mut sources = a.source_type.clone();
    sources.extend_from_slice(&b.source_type[1..]);
    TypedTerm {
        term: a
            .term
            .tensor(&pass)
            .compose(&b.term)
            .expect("residual interface"),
        source_type: sources,
        target_type: b.target_type.clone(),
    }
}

type Op = (&'static str, usize, usize, usize);

#[derive(Debug, Clone, PartialEq, Eq)]
struct Circuit {
    inputs: Vec<usize>,
    outputs: Vec<usize>,
    ops: Vec<Op>,
}

impl Circuit {
    // Compose two independently compiled blocks. Preserve h at the join by
    // reusing its wire ID. Newly exposed parameters precede the internal wires.
    fn then(&self, right: &Self) -> Self {
        assert_eq!(self.outputs.len(), 1);
        let n = self.inputs.len();
        let p = right.inputs.len() - 1;
        let rename_left = |i: usize| if i < n { i } else { i + p };
        let rename_right = |i: usize| match i {
            0 => rename_left(self.outputs[0]),
            1.. if i <= p => n + i - 1,
            _ => n + self.ops.len() + i - 1,
        };
        let mut ops = Vec::new();
        for (block, rename) in [
            (self, &rename_left as &dyn Fn(usize) -> usize),
            (right, &rename_right),
        ] {
            for &(op, a, b, c) in &block.ops {
                ops.push((op, rename(a), rename(b), rename(c)));
            }
        }
        Self {
            inputs: (0..n + p).collect(),
            outputs: right.outputs.iter().copied().map(rename_right).collect(),
            ops,
        }
    }
}

fn compile(env: &Environment, mut module: TypedTerm) -> Circuit {
    // Composition records pending identifications. The interpreter reads
    // boundary IDs before strict SSA lowering, so apply their quotient first.
    module
        .term
        .quotient()
        .expect("inconsistent boundary labels");
    let inferred = typecheck::check(env, &Default::default(), module.clone()).expect("ill-typed");
    assert!(
        inferred.iter().all(|t| *t == scalar()),
        "expected scalar ports only"
    );
    // Collapse Catgrad's cartesian.copy operations to shared wires. This is
    // where two consumers of h become references to the SAME field variable.
    let mut f = env.to_core(forget(&module.term));
    f.quotient().expect("inconsistent copy labels");
    let mut ids = HashMap::new();
    for (i, id) in f.sources.iter().enumerate() {
        assert!(ids.insert(id.0, i).is_none(), "aliased inputs");
    }
    let inputs = (0..ids.len()).collect();
    let targets = f.targets.clone();
    let mut ops = Vec::new();
    for line in ssa(f.to_strict()).expect("cyclic term") {
        let symbol = match line.op {
            Def::Arr(Operation::Tensor(TensorOp::Map(ScalarOp::Add))) => "add",
            Def::Arr(Operation::Tensor(TensorOp::Map(ScalarOp::Mul))) => "mul",
            Def::Arr(Operation::Tensor(TensorOp::Map(ScalarOp::Sub))) => "sub",
            other => panic!("unsupported primitive: {other:?}"),
        };
        let [(x, _), (y, _)] = &line.sources[..] else {
            panic!("binary primitive required")
        };
        let [(z, _)] = &line.targets[..] else {
            panic!("single output required")
        };
        let out = ids.len();
        ops.push((symbol, ids[&x.0], ids[&y.0], out));
        assert!(ids.insert(z.0, out).is_none(), "multiple definitions");
    }
    let outputs = targets.iter().map(|node| ids[&node.0]).collect();
    Circuit {
        inputs,
        outputs,
        ops,
    }
}

fn main() {
    let env = stdlib();
    let chain = compile(&env, residual(64));
    let (a, b, c) = (residual(17), residual(29), residual(18));
    assert_eq!(compile(&env, then(&then(&a, &b), &c)), chain);
    assert_eq!(compile(&env, then(&a, &then(&b, &c))), chain);
    let (a, b, c) = (compile(&env, a), compile(&env, b), compile(&env, c));
    assert_eq!(a.then(&b).then(&c), chain);
    assert_eq!(a.then(&b.then(&c)), chain);
    let id = compile(&env, residual(0));
    assert_eq!(id.then(&chain), chain);
    assert_eq!(chain.then(&id), chain);
    let other = compile(
        &env,
        Residual {
            depth: 64,
            rewire: Some(37),
        }
        .term()
        .unwrap(),
    );
    assert_eq!(chain.ops.len(), 256);
    assert_eq!(
        chain
            .ops
            .iter()
            .zip(&other.ops)
            .filter(|(a, b)| a != b)
            .count(),
        1
    );
    let circuit = match std::env::args().nth(1).as_deref() {
        None => chain,
        Some("--rewired") => other,
        _ => panic!("usage: run [--rewired]"),
    };
    println!(
        "{}",
        json!({"inputs":circuit.inputs,"outputs":circuit.outputs,"ops":circuit.ops})
    );
}
