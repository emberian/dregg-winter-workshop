//! The tropical-dual and Farkas descriptors: honest HVZK proofs verify, forged certificates fail
//! with the specific verifier error.

use dsig_certs::atl_tropical::{DualCert, Edge, check_tropical_dual_cert};
use dsig_certs::farkas_circuit::FarkasCircuit;
use dsig_certs::lrat_farkas::{Inequality, check_farkas_unsat};
use dsig_certs::tropical_circuit::{TropicalAssignment, TropicalDualCircuit, TropicalStatement};
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;

fn e(src: usize, dst: usize, weight: i128) -> Edge {
    Edge { src, dst, weight }
}

/// `regression_suboptimal_path_rejected`'s graph: the direct edge (cost 4) beats the detour (cost 5).
fn triangle() -> Vec<Edge> {
    vec![e(0, 1, 2), e(1, 2, 3), e(0, 2, 4)]
}

fn stmt(graph: Vec<Edge>, src: usize, goal: usize, cost: i128) -> TropicalStatement {
    TropicalStatement { graph, src, goal, cost }
}

fn prove_verify(c: &TropicalDualCircuit, s: &TropicalStatement, a: &TropicalAssignment, seed: u8) -> Result<(), ZkVerifyError> {
    let mut zk = XofRng::from_seed([seed; 32]);
    c.verify(s, &c.prove(s, a, &mut zk))
}

#[test]
fn tropical_honest_triangle_verifies() {
    let c = TropicalDualCircuit::e16_v8();
    assert_eq!((c.edge_capacity(), c.node_capacity(), c.half()), (16, 8, 512));
    let (s, a) = c.synthesize(&triangle(), 0, 2).expect("certificate");
    assert_eq!(s.cost, 4);
    let proof = c.prove(&s, &a, &mut XofRng::from_seed([1; 32]));
    c.verify(&s, &proof).expect("honest proof verifies");
    let bad_goal = TropicalStatement { goal: usize::MAX, ..s.clone() };
    assert_eq!(c.verify(&bad_goal, &proof), Err(ZkVerifyError::Shape));
    let aliased_cost = TropicalStatement { cost: s.cost + i128::from(dsig_field::fp::P), ..s };
    assert_eq!(c.verify(&aliased_cost, &proof), Err(ZkVerifyError::Shape));
}

#[test]
fn tropical_honest_negative_weights_verify() {
    let c = TropicalDualCircuit::e16_v8();
    let g = vec![e(0, 1, 5), e(1, 2, -3), e(0, 2, 4), e(2, 3, 1), e(3, 1, 2), e(3, 4, -6), e(5, 6, -2), e(6, 5, 3)];
    let (s, a) = c.synthesize(&g, 0, 4).expect("certificate");
    assert_eq!(s.cost, -3);
    prove_verify(&c, &s, &a, 2).expect("honest proof verifies");
    let (s, a) = c.synthesize(&g, 0, 0).expect("trivial path");
    assert_eq!(s.cost, 0);
    prove_verify(&c, &s, &a, 3).expect("src = goal verifies");
}

#[test]
fn regression_tropical_potential_off_by_one_on_one_edge_rejected() {
    let c = TropicalDualCircuit::e16_v8();
    let (s, mut a) = c.synthesize(&triangle(), 0, 2).expect("certificate");
    a.potential[1] += 1;
    assert!(!check_tropical_dual_cert(&triangle(), 0, 2, &DualCert { potential: a.potential.clone(), path: vec![2] }));
    assert!(matches!(prove_verify(&c, &s, &a, 4), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_tropical_claimed_cost_below_shortest_rejected() {
    let c = TropicalDualCircuit::e16_v8();
    let (honest, a) = c.synthesize(&triangle(), 0, 2).expect("certificate");
    let low = stmt(triangle(), 0, 2, honest.cost - 1);
    // Honest potentials: the goal's potential disagrees with the public cost.
    assert!(matches!(prove_verify(&c, &low, &a, 5), Err(ZkVerifyError::ChannelBalance)));
    // Lower the goal's potential to match: every edge stays feasible, the path is no longer tight.
    let mut b = a.clone();
    b.potential[2] = low.cost;
    assert!(matches!(prove_verify(&c, &low, &b, 6), Err(ZkVerifyError::Zerocheck { .. })));
}

#[test]
fn regression_tropical_suboptimal_cost_rejected() {
    let c = TropicalDualCircuit::e16_v8();
    let s = stmt(triangle(), 0, 2, 5);
    let mut on = vec![false; 16];
    on[0] = true;
    on[1] = true;
    let mut potential = vec![0; 8];
    potential[1] = 2;
    potential[2] = 5;
    let a = TropicalAssignment { potential, on };
    assert!(matches!(prove_verify(&c, &s, &a, 7), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_tropical_missing_path_rejected() {
    let c = TropicalDualCircuit::e16_v8();
    let (s, mut a) = c.synthesize(&triangle(), 0, 2).expect("certificate");
    a.on = vec![false; 16];
    assert!(matches!(prove_verify(&c, &s, &a, 8), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_tropical_wrong_public_graph_rejected() {
    let c = TropicalDualCircuit::e16_v8();
    let (s, a) = c.synthesize(&triangle(), 0, 2).expect("certificate");
    let mut zk = XofRng::from_seed([9; 32]);
    let proof = c.prove(&s, &a, &mut zk);
    let mut other = s.clone();
    other.graph[2].weight = 3;
    assert!(c.verify(&other, &proof).is_err());
}

#[test]
fn tropical_no_certificate_for_negative_cycle_or_unreachable_goal() {
    let c = TropicalDualCircuit::e16_v8();
    assert!(c.synthesize(&[e(0, 1, 1), e(2, 3, -1), e(3, 2, -1)], 0, 1).is_none());
    assert!(c.synthesize(&[e(0, 1, 1)], 1, 0).is_none());
}

struct XorShift(u64);

impl XorShift {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

#[test]
fn tropical_random_graphs_verify() {
    let c = TropicalDualCircuit::e16_v8();
    let mut rng = XorShift(0x5eed_1234_abcd_0001);
    let mut proved = 0;
    while proved < 4 {
        let g: Vec<Edge> = (0..2 + rng.below(14))
            .map(|_| e(rng.below(8) as usize, rng.below(8) as usize, rng.below(20) as i128 - 4))
            .collect();
        let (src, goal) = (rng.below(8) as usize, rng.below(8) as usize);
        if let Some((s, a)) = c.synthesize(&g, src, goal) {
            prove_verify(&c, &s, &a, 10 + proved).expect("honest proof verifies");
            proved += 1;
        }
    }
}

fn row(coeff: &[i128], bound: i128) -> Inequality {
    Inequality { coeff: coeff.to_vec(), bound }
}

/// `#guard checkFarkasUnsat [⟨[2,-1],0⟩, ⟨[-1,1],-1⟩, ⟨[-1],0⟩] [1,1,1]`.
fn guard_system() -> Vec<Inequality> {
    vec![row(&[2, -1], 0), row(&[-1, 1], -1), row(&[-1], 0)]
}

fn farkas(c: &FarkasCircuit, sys: &[Inequality], y: &[i128], seed: u8) -> Result<(), ZkVerifyError> {
    let mut zk = XofRng::from_seed([seed; 32]);
    c.verify(sys, &c.prove(sys, y, &mut zk))
}

fn pad(y: &[i128]) -> Vec<i128> {
    let mut v = y.to_vec();
    v.resize(8, 0);
    v
}

#[test]
fn farkas_honest_guard_system_verifies() {
    let c = FarkasCircuit::r8_v3();
    assert_eq!((c.row_capacity(), c.var_capacity()), (8, 3));
    let y = c.synthesize(&guard_system()).expect("infeasible");
    assert!(check_farkas_unsat(&guard_system(), &y[..3]));
    let proof = c.prove(&guard_system(), &y, &mut XofRng::from_seed([20; 32]));
    c.verify(&guard_system(), &proof).expect("honest proof verifies");
    assert_eq!(c.verify(&[row(&[], i128::MIN)], &proof), Err(ZkVerifyError::Shape));
    farkas(&c, &guard_system(), &pad(&[1, 1, 1]), 21).expect("Lean guard multipliers verify");
}

#[test]
fn farkas_honest_three_variable_system_verifies() {
    let c = FarkasCircuit::r8_v3();
    // x + y + z <= 2, x >= 1, y >= 1, z >= 1.
    let sys = vec![row(&[1, 1, 1], 2), row(&[-1], -1), row(&[0, -1], -1), row(&[0, 0, -1], -1)];
    let y = c.synthesize(&sys).expect("infeasible");
    farkas(&c, &sys, &y, 22).expect("honest proof verifies");
}

#[test]
fn regression_farkas_negative_multiplier_on_feasible_system_rejected() {
    let c = FarkasCircuit::r8_v3();
    let sys = vec![row(&[1], 1), row(&[-1], 0)];
    assert!(c.synthesize(&sys).is_none());
    assert!(!check_farkas_unsat(&sys, &[-1, -1]));
    assert!(matches!(farkas(&c, &sys, &pad(&[-1, -1]), 23), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_farkas_wrong_combination_rejected() {
    let c = FarkasCircuit::r8_v3();
    assert!(!check_farkas_unsat(&guard_system(), &[1, 1, 0]));
    assert!(matches!(farkas(&c, &guard_system(), &pad(&[1, 1, 0]), 24), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_farkas_nonnegative_bound_rejected() {
    let c = FarkasCircuit::r8_v3();
    // x <= 1 and -x <= 1: the combination 1, 1 cancels x but leaves 0 <= 2.
    let sys = vec![row(&[1], 1), row(&[-1], 1)];
    assert!(!check_farkas_unsat(&sys, &[1, 1]));
    assert!(matches!(farkas(&c, &sys, &pad(&[1, 1]), 25), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn regression_farkas_multiplier_wraparound_rejected() {
    let c = FarkasCircuit::r8_v3();
    // y = p - 1 is -1 in the field: the same forged combination as the negative multiplier.
    let sys = vec![row(&[1], 1), row(&[-1], 0)];
    let p = dsig_field::fp::P as i128;
    assert!(matches!(farkas(&c, &sys, &pad(&[p - 1, p - 1]), 26), Err(ZkVerifyError::ChannelBalance)));
}

#[test]
fn farkas_random_infeasible_systems_verify() {
    let c = FarkasCircuit::r8_v3();
    let mut rng = XorShift(0xfa4c_a5ee_d000_0042);
    let mut proved = 0;
    for _ in 0..500 {
        if proved == 4 {
            break;
        }
        let sys: Vec<Inequality> = (0..2 + rng.below(7))
            .map(|_| {
                Inequality {
                    coeff: (0..1 + rng.below(3)).map(|_| rng.below(7) as i128 - 3).collect(),
                    bound: rng.below(8) as i128 - 4,
                }
            })
            .collect();
        if let Some(y) = c.synthesize(&sys) {
            farkas(&c, &sys, &y, 30 + proved).expect("honest proof verifies");
            proved += 1;
        }
    }
    assert_eq!(proved, 4);
}

/// The Rust Farkas witness equals `Dsig.Emit.Certs.farkasAssign` on `farkas_r8_v3.kat.txt`, column
/// for column (no proving).
#[test]
fn kat_farkas_witness_matches_lean() {
    let kat = include_str!("kat/farkas_r8_v3.kat.txt");
    let mut system = Vec::new();
    let mut y: Vec<i128> = Vec::new();
    let mut columns = Vec::new();
    for line in kat.lines() {
        let ws: Vec<&str> = line.split_whitespace().collect();
        match ws[0] {
            "system" => {
                let v: Vec<i128> = ws[1..].iter().map(|x| x.parse().unwrap()).collect();
                let (bound, coeff) = v.split_last().unwrap();
                system.push(Inequality { coeff: coeff.to_vec(), bound: *bound });
            }
            "y" => y = ws[1..].iter().map(|x| x.parse().unwrap()).collect(),
            "pub" | "wit" => {
                let vals: Vec<u64> = ws[3..].iter().map(|x| x.parse().unwrap()).collect();
                columns.push((ws[1].to_string(), ws[2].to_string(), vals));
            }
            other => panic!("unexpected KAT line kind {other}"),
        }
    }
    let c = FarkasCircuit::r8_v3();
    y.resize(c.row_capacity(), 0);
    let w = c.witness(&system, &y);
    assert!(!columns.is_empty());
    for (t, col, lean) in &columns {
        let ours: Vec<u64> = w.get(t, col).unwrap_or_else(|| panic!("column {t}.{col}")).iter().map(|v| v.value()).collect();
        assert_eq!(&ours, lean, "column {t}.{col}");
    }
}

/// `dsig-emit farkas` on `log_rows 3, vars 3, log_range 10` writes the pinned `farkas_r8_v3`
/// descriptor; `from_user` reads its dimensions back.
#[test]
fn kat_farkas_from_user_dimensions() {
    let c = FarkasCircuit::from_user(dsig_certs::pinned::Pinned::FarkasR8V3.load()).expect("farkas descriptor");
    assert_eq!((c.row_capacity(), c.var_capacity(), c.half()), (8, 3, 512));
    assert!(FarkasCircuit::from_user(dsig_certs::pinned::Pinned::DatalogPath.load()).is_err());
}
