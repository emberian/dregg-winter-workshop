//! Cost of the RAM portion of 1, 2 and 4 Pancake capability-ring pushes.
//! DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example umem_turn_profile
//!
//! All rows execute the same push sequence. Independent proofs reblind both
//! endpoints and establish no continuity. A chain publishes each intermediate
//! root and opens it once for both neighbors. Fusing the operations instead
//! omits intermediate roots and is only applicable within one uninterrupted
//! turn. No SemVM or .zolean proof is generated here. Counts exclude public
//! inputs, roots, boundary claims and outer framing. Test-only deterministic RNG.

use std::time::{Duration, Instant};

use dsig_binfield::{BinZkProfile, wire::Writer};
use dsig_field::rng::XofRng;
use dsig_slab::{
    Layout,
    twist::{UmemChainError, params, prove_umem_chain, segments, verify_umem_chain},
};
use dsig_twist::{Init, Op, TwistWitness, UmemError};
use panzk_zkvm::pancake_weld::{
    CAP_RING_LOG_K, CapRingState, CapRingTrace, RamEvent, trace_cap_ring_push,
};

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
/// Cycle bits of a push: a cycle per event, padded with reads of cell 0.
const PUSH_LOG_T: usize = 5;

fn cycles(push: &CapRingTrace) -> impl Iterator<Item = Op> {
    let ops = push.events.iter().map(|ev| match *ev {
        RamEvent { live: false, .. } => Op::Read(0),
        RamEvent { is_write: false, addr, .. } => Op::Read((addr / 8) as u32),
        RamEvent { addr, val, .. } => Op::Write((addr / 8) as u32, val),
    });
    ops.chain(core::iter::repeat(Op::Read(0))).take(1 << PUSH_LOG_T)
}

#[derive(Default)]
struct Stats {
    prove: Duration,
    verify: Duration,
    boundaries: usize,
    slabs: usize,
    twist: usize,
}

impl Stats {
    fn run(
        &mut self,
        trace: &[CapRingTrace],
        log_k: usize,
        fuse: usize,
        rng: &mut XofRng,
    ) -> Result<(), UmemChainError> {
        let p = params(log_k, PUSH_LOG_T + fuse.ilog2() as usize)?;
        let names = segments(&p).map(|(name, bits)| (format!("ram/{name}"), bits));
        let layout =
            Layout::new(&names.each_ref().map(|(name, bits)| (name.as_str(), *bits))).unwrap();
        let mut initial = trace[0].init_mem.to_vec();
        initial.resize(1 << log_k, 0);
        let mut memory = initial.clone();
        let mut witnesses = Vec::new();
        let mut snapshots = Vec::new();
        for chunk in trace.chunks(fuse) {
            let ops: Vec<_> = chunk
                .iter()
                .flat_map(cycles)
                .collect();
            let (witness, after) = TwistWitness::execute_ops(&p, &Init::Image(memory), &ops)?;
            let mut expected = chunk.last().unwrap().final_mem.to_vec();
            expected.resize(1 << log_k, 0);
            assert_eq!(after, expected);
            memory = after;
            witnesses.push(witness);
            snapshots.push(memory.clone());
        }
        let start = Instant::now();
        let chain = prove_umem_chain(
            &layout, "ram", &p, initial, &witnesses, snapshots, PROFILE, dsig_binfield::Destination::Offchain, rng,
        )?;
        self.prove += start.elapsed();
        let start = Instant::now();
        verify_umem_chain(&layout, "ram", &p, &chain, PROFILE, dsig_binfield::Destination::Offchain)?;
        self.verify += start.elapsed();
        assert_eq!(chain.turns.len(), trace.len() / fuse);
        assert_eq!(chain.boundary_openings.len(), chain.turns.len() + 1);
        for turn in &chain.turns {
            let mut out = Writer::new();
            let twist = &turn.twist.twist;
            twist.write_with(&mut out, &twist.inner().to_bytes());
            self.twist += out.finish().len();
            self.slabs += turn.opening.to_bytes().len();
        }
        self.boundaries += chain
            .boundary_openings
            .iter()
            .map(|b| b.to_bytes().len())
            .sum::<usize>();
        Ok(())
    }
}

fn main() {
    let mut state = CapRingState::new(1, 2, 5, [0x11, 0x22, 0, 0, 0, 0, 0, 0], 0xff);
    let mut trace = Vec::new();
    for i in 0..4 {
        let push = trace_cap_ring_push(&state, 0xcafe + i, 0x0f, 16).unwrap();
        assert!(push.accepted);
        state = CapRingState::from_vec(&push.final_mem).unwrap();
        assert!(state.is_safe());
        trace.push(push);
    }
    let mut rng = XofRng::from_seed([0x71; 32]);
    // Two claims require rank 1280. The ring has just 16 * 64 = 1024 blind
    // bits. Grow the page to 32 words for chains instead of relaxing the check.
    assert_eq!(
        Stats::default().run(&trace[..2], CAP_RING_LOG_K, 1, &mut rng),
        Err(UmemChainError::Umem(UmemError::BlindingSpan))
    );
    println!("RAM only, {PROFILE:?}. Byte counts include proof parts only.");
    println!("pushes words mode boundaries_B slabs_B twist_B subtotal_B prove_ms verify_ms");
    for n in [1, 2, 4] {
        for (label, extra, per_chain, per_turn) in [
            ("independent", 0, 1, 1),
            ("independent", 1, 1, 1),
            ("chained", 1, n, 1),
            ("fused", 0, n, n),
        ] {
            let log_k = CAP_RING_LOG_K + extra;
            let mut stats = Stats::default();
            for chunk in trace[..n].chunks(per_chain) {
                stats.run(chunk, log_k, per_turn, &mut rng).unwrap();
            }
            println!(
                "{n} {} {label} {} {} {} {} {:.2} {:.2}",
                1 << log_k,
                stats.boundaries,
                stats.slabs,
                stats.twist,
                stats.boundaries + stats.slabs + stats.twist,
                stats.prove.as_secs_f64() * 1e3,
                stats.verify.as_secs_f64() * 1e3
            );
        }
    }
}
