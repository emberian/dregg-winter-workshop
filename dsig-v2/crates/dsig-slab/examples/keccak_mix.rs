//! Compare direct and checkpointed permutations at the hash counts of a
//! depth-16 JoinSplit. Random states isolate the permutation checks, gathers
//! and one hiding opening. This does not prove the surrounding spend relation.
//!
//! cargo run --release -p dsig-slab --example keccak_mix --features dsig-binfield/opcount,dsig-field/opcount

use dsig_binfield::{BinTranscript, BinZkProfile, wire::Writer};
use dsig_field::{
    keccak::{RC, keccak_p, round},
    opcount,
    rng::XofRng,
};
use dsig_keccak_gkr::Variant;
use dsig_slab::{
    Layout, SegId,
    hidden::Coprocessor,
    keccak_in_place::{CheckpointPort, KeccakInPlaceCo, PermHost, PermPort},
    zk::{ZkSlabProver, ZkSlabVerifier},
};

const STRIDE: usize = 18;
const FULL: usize = 42;
const SHORT: usize = 6;
const DOMAIN: &[u8] = b"check";

fn host<P>(lane_vars: usize, ports: Vec<P>) -> PermHost<P> {
    PermHost {
        seg: SegId(0),
        lane_vars,
        stride_vars: STRIDE,
        ports,
    }
}

fn run(lane_vars: usize, checkpointed: bool) {
    let layout = Layout::new(&[("single", STRIDE + lane_vars)]).unwrap();
    let mut words = vec![0; layout.words()];
    let mut rng = XofRng::from_seed([51; 32]);
    let mut next = 0;
    let mut ports = Vec::new();
    for index in 0..FULL + SHORT {
        let full = index < FULL;
        let input = next;
        let mid = (full && checkpointed).then_some(input + 25);
        let output = mid.unwrap_or(input) + 25;
        next = output + 25;
        for lane in words.chunks_exact_mut(1 << (STRIDE - 6)) {
            let mut state = std::array::from_fn(|_| rng.next_u64());
            lane[input..input + 25].copy_from_slice(&state);
            if full {
                for &rc in &RC[..12] {
                    round(&mut state, rc);
                }
                if let Some(start) = mid {
                    lane[start..start + 25].copy_from_slice(&state);
                }
            }
            keccak_p(&mut state, 12);
            lane[output..output + 25].copy_from_slice(&state);
        }
        ports.push(CheckpointPort {
            port: PermPort {
                in_words: (input..input + 25).collect(),
                out_words: (output..output + 25).collect(),
            },
            midpoint: mid.map(|start| std::array::from_fn(|i| start + i)),
        });
    }
    let checks = if checkpointed {
        vec![KeccakInPlaceCo::checkpointed(&layout, vec![host(lane_vars, ports)]).unwrap()]
    } else {
        let mut full: Vec<_> = ports.into_iter().map(|p| p.port).collect();
        let short = full.split_off(FULL);
        vec![
            KeccakInPlaceCo::new(&layout, Variant::Keccak24, vec![host(lane_vars, full)]).unwrap(),
            KeccakInPlaceCo::new(&layout, Variant::TurboShake12, vec![host(lane_vars, short)])
                .unwrap(),
        ]
    };
    let shapes: Vec<_> = checks
        .iter()
        .map(|co| co.hidden_shape(&layout).mask_shape())
        .collect();
    let profile = BinZkProfile::Standard128;
    let mut t = BinTranscript::new(DOMAIN);
    let mut prover = ZkSlabProver::commit_uniform(
        layout.clone(),
        &words,
        &shapes,
        DOMAIN,
        profile,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut rng,
        &mut t,
    )
    .unwrap();
    let proofs: Vec<_> = checks
        .iter()
        .map(|co| prover.run_hidden(co, &mut rng, &mut t).unwrap())
        .collect();
    let opening = prover.open_uniform(&mut t).unwrap();
    let proof_bytes: usize = proofs
        .iter()
        .map(|p| {
            let mut w = Writer::new();
            p.write_with(&mut w, &p.inner().to_bytes());
            w.finish().len()
        })
        .sum();
    let open_bytes = opening.to_bytes().len();
    let mut t = BinTranscript::new(DOMAIN);
    let before = opcount::snapshot();
    let mut verifier =
        ZkSlabVerifier::new_uniform(layout, &shapes, &opening, DOMAIN, profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t).unwrap();
    for (co, proof) in checks.iter().zip(&proofs) {
        verifier.run_hidden(co, proof, &mut t).unwrap();
    }
    let split = opcount::snapshot()[0];
    verifier.finish_uniform(&opening, &mut t).unwrap();
    let end = opcount::snapshot();
    println!(
        "lanes={} checkpointed={checkpointed} bytes={proof_bytes}+{open_bytes}={} Ext320_muls={}+{}={} clmul={} perm12={}",
        1 << lane_vars,
        proof_bytes + open_bytes,
        split - before[0],
        end[0] - split,
        end[0] - before[0],
        end[4] - before[4],
        end[5] - before[5]
    );
}

fn main() {
    if !opcount::ENABLED {
        eprintln!(
            "Operation counters disabled. Use --features dsig-binfield/opcount,dsig-field/opcount"
        );
    }
    for lane_vars in [0, 4] {
        run(lane_vars, false);
        run(lane_vars, true);
    }
}
