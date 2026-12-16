//! Public selector and pair interfaces shared by the HOL producers and repository.
use super::prime;
use dsig_binfield::{BinDigest, BinZkProfile};
use panzk_zkvm::{
    zkhol::{Builder, Dag, check_dag},
    zolean::{
        HolTheory, ZoleanDomain, ZoleanSmoothBucket, expr_hash_to_digest48, search::Claim,
        zkhol_semvm_program,
    },
};

pub const EIGHT: [u32; 8] = [2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033];
// Verifier-specified capacity, shared by the two projections.
pub fn budget(join: bool) -> ZoleanSmoothBucket {
    let mut b = if join {
        ZoleanSmoothBucket {
            region_lane_vars: vec![3, 4, 4, 9, 7, 7, 7, 4, 4, 4, 4, 3],
            hash_log_instances: 9,
            arena_log_k: 14,
            fuel_bucket: 0,
        }
    } else {
        ZoleanSmoothBucket {
            region_lane_vars: vec![3, 4, 4, 11, 9, 9, 8, 8, 9, 4, 4, 3],
            hash_log_instances: 11,
            arena_log_k: 16,
            fuel_bucket: 0,
        }
    };
    let mut env = b.to_envelope();
    env.fuel_bucket = None;
    b.fuel_bucket = env
        .resolved_fuel_bucket(zkhol_semvm_program())
        .fuel_envelope;
    b
}

pub fn projection_input(with_single: bool) -> Result<(Builder, Vec<u32>), String> {
    let mut b = prime::library_builder();
    if with_single {
        let single = prime::terms(&mut b, &[EIGHT[0]])[0];
        b.axiom(&[], single);
    }
    let terms = prime::terms(&mut b, &EIGHT);
    let bundle = b.bundle_goal(&terms)?;
    b.axiom(&[], bundle);
    Ok((b, terms))
}

#[allow(dead_code)] // hol_linker only needs projection and link.
pub fn join_input(pair: &[u32; 2]) -> Builder {
    let mut b = prime::library_builder();
    for term in prime::terms(&mut b, pair) {
        b.axiom(&[], term);
    }
    b
}

/// Derive the ordered imports and verifier claim from the same checked theory.
pub fn local(
    interface: &Dag,
    goal: BinDigest,
    budget: ZoleanSmoothBucket,
) -> Result<(Claim, Vec<BinDigest>), String> {
    check_dag(interface)?;
    let theory = HolTheory::from_dag(interface);
    if theory.tables != prime::library_builder().finish().w.tb {
        return Err("incompatible HOL signature".into());
    }
    prime::check_signature(&theory.tables);
    let premises = theory
        .axiom_seq_hashes
        .into_iter()
        .map(expr_hash_to_digest48)
        .collect();
    Ok((
        Claim {
            domain: ZoleanDomain::ZkHol,
            root: theory.theory_root,
            goal,
            profile: BinZkProfile::Everyday80,
            budgets: vec![budget],
        },
        premises,
    ))
}

#[allow(dead_code)] // hol_diamond only needs projection and join.
pub fn link(index: usize) -> Result<(Claim, Vec<BinDigest>), String> {
    let selected = *EIGHT.get(index).ok_or("projection outside public tuple")?;
    let dag = projection_input(true)?.0.finish();
    local(
        &dag,
        prime::requested_goal(&[EIGHT[0], selected]),
        budget(false),
    )
}
