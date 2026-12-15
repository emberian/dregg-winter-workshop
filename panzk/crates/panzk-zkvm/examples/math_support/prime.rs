//! Public interface to the verified prime article. Both clients use
//! the same pinned theory, namespace and independent target construction.
use dsig_binfield::BinZkProfile;
use panzk_zkvm::zkhol::{Builder, Tables};
use panzk_zkvm::zolean::{
    ZoleanDomain, ZoleanSmoothBucket, hol_sequent_hash48, search::Claim, zkhol_semvm_program,
};

pub(super) fn library_builder() -> Builder {
    let mut b = Builder::new();
    for (i, name) in include_str!("prime.names").lines().enumerate() {
        assert_eq!(b.name(&name.split('.').collect::<Vec<_>>()), i as u32);
    }
    b.str_handle("A");
    b.str_handle("B");
    b
}
// Verifier-owned projection of the approved OpenTheory library.
// Cold replay checks both the root and every symbol number. It preserves
// the complete name tables when remapping private handles. A returning
// verifier needs no intermediate proof terms, search plan or article.
pub(super) const PRIME_ROOT: dsig_binfield::BinDigest = [
    8, 227, 127, 159, 211, 206, 60, 64, 227, 7, 50, 229, 118, 180, 141, 198, 79, 30, 1, 104, 9,
    140, 130, 238, 45, 174, 28, 36, 55, 59, 183, 164, 197, 24, 167, 227, 91, 21, 3, 69, 2, 109, 89,
    203, 22, 121, 243, 110,
];
const NAT: u32 = 4;
const ZERO: u32 = 6;
const BIT0: u32 = 27;
const BIT1: u32 = 9;
const EXISTS: u32 = 25;
const AND: u32 = 8;
const PRIME: u32 = 7;
const LE: u32 = 33;

pub(super) fn check_signature(table: &Tables) {
    assert_eq!(&library_builder().finish().w.tb, table);
    assert_eq!(table.names[NAT as usize], ["Number", "Natural", "natural"]);
    assert_eq!(table.names[ZERO as usize], ["Number", "Natural", "zero"]);
    assert_eq!(table.names[BIT0 as usize], ["Number", "Natural", "bit0"]);
    assert_eq!(table.names[BIT1 as usize], ["Number", "Natural", "bit1"]);
    assert_eq!(table.names[EXISTS as usize], ["Data", "Bool", "?"]);
    assert_eq!(table.names[AND as usize], ["Data", "Bool", "/\\"]);
    assert_eq!(table.names[PRIME as usize], ["Number", "Natural", "prime"]);
    assert_eq!(table.names[LE as usize], ["Number", "Natural", "<="]);
}

// Independent of the producer's binary string traversal.
fn expected_numeral(b: &mut Builder, nat: u32, bound: u32) -> u32 {
    if bound == 0 {
        return b.konst(ZERO, nat);
    }
    let prefix = expected_numeral(b, nat, bound >> 1);
    let endo = b.arrow(nat, nat);
    let op = b.konst(if bound & 1 == 0 { BIT0 } else { BIT1 }, endo);
    b.app(op, prefix)
}

pub(super) fn terms(b: &mut Builder, bounds: &[u32]) -> Vec<u32> {
    let n = NAT;
    let nat = b.ty_op0(n);
    let bo = b.bool_ty();
    let pred = b.arrow(nat, bo);
    let cmp = b.arrow(nat, pred);
    let quant = b.arrow(pred, bo);
    let bb = b.arrow(bo, bo);
    let conn = b.arrow(bo, bb);
    let exists = b.konst(EXISTS, quant);
    let and = b.konst(AND, conn);
    let prime = b.konst(PRIME, pred);
    let le = b.konst(LE, cmp);
    let goals: Vec<_> = bounds
        .iter()
        .map(|&bound| {
            let arg = expected_numeral(b, nat, bound);
            let x = b.bvar(0, nat);
            let partial = b.app(le, arg);
            let lhs = b.app(partial, x);
            let rhs = b.app(prime, x);
            let conjunction = b.app(and, lhs);
            let body = b.app(conjunction, rhs);
            let abs = b.abs(nat, body);
            b.app(exists, abs)
        })
        .collect();
    goals
}
pub(super) fn requested_goal(bounds: &[u32]) -> dsig_binfield::BinDigest {
    let mut b = Builder::new();
    let goals = terms(&mut b, bounds);
    let goal = if goals.len() == 1 {
        goals[0]
    } else {
        b.bundle_goal(&goals).unwrap()
    };
    let nil = b.hlist(&[]);
    let witness = b.finish().w;
    // Only node semantic hashes are requested here. Name IDs refer to PRIME_ROOT.
    hol_sequent_hash48(&witness.ar, nil, goal)
}

pub(super) fn budgets(arity: usize, small: bool) -> Vec<(&'static str, ZoleanSmoothBucket)> {
    let class = |lanes: Vec<u8>, hash_log_instances| {
        let mut budget = ZoleanSmoothBucket {
            region_lane_vars: lanes,
            arena_log_k: if arity == 1 { 14 } else { 16 },
            hash_log_instances,
            fuel_bucket: 0,
        };
        let mut envelope = budget.to_envelope();
        envelope.fuel_bucket = None;
        budget.fuel_bucket = envelope
            .resolved_fuel_bucket(zkhol_semvm_program())
            .fuel_envelope;
        budget
    };
    let mut classes = vec![(
        "standard",
        class(vec![3, 7, 7, 10, 8, 8, 8, 7, 7, 7, 7, 3], 10),
    )];
    if arity > 1 {
        // Public bucket. The proof uses this same shape regardless of
        // repeated bounds, shared prefixes or internal rule choices.
        classes = vec![(
            "batch",
            class(vec![3, 5, 5, 12, 10, 10, 10, 8, 9, 5, 5, 3], 11),
        )];
    } else if small {
        classes.push(("small", class(vec![3, 5, 5, 9, 8, 8, 7, 5, 6, 5, 5, 3], 9)));
    }
    classes
}

pub(super) fn prime_claim(
    goal: dsig_binfield::BinDigest,
    classes: &[(&str, ZoleanSmoothBucket)],
) -> Claim {
    Claim {
        domain: ZoleanDomain::ZkHol,
        root: PRIME_ROOT,
        goal,
        profile: BinZkProfile::Everyday80,
        budgets: classes.iter().map(|x| x.1.clone()).collect(),
    }
}
