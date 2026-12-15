//! Measured transparent WHIR calls, followed by a deterministic queue model.
//! Public synthetic claims. No inference, hidden witness, settlement or new protocol.
use dsig_field::{Ext5, Fp, Transcript, poly::mle_eval_base, rng::XofRng};
use dsig_whir::{
    Commitment, ProverState, SecurityTier, WhirParams, WhirProof, commit, open, stacked_point,
    verify,
};
use std::time::Instant;

type Claim = (Vec<Ext5>, Ext5);
type Context = [u8; 32];
const VARS: usize = 16;
const JOBS: usize = 16;
// Per job one public prefix digest and a full point + value. No routing/framing.
const RECORD: usize = 32 + (VARS + 1) * 40;
const COUNT: usize = 4;

fn tr(ids: &[Context]) -> Transcript {
    let mut t = Transcript::new(b"workshop/public-opening-probe/v1");
    t.absorb(b"jobs", &(ids.len() as u32).to_le_bytes());
    for id in ids {
        t.absorb(b"prefix", id);
    }
    t
}

fn check(
    params: &WhirParams,
    root: &Commitment,
    ids: &[Context],
    list: &[Claim],
    bytes: &[u8],
) -> Option<Context> {
    if ids.len() != list.len() || ids.is_empty() || ids.windows(2).any(|w| w[0] >= w[1]) {
        return None;
    }
    let proof = WhirProof::from_bytes(bytes).ok()?;
    let mut t = tr(ids);
    verify(params, root, list, &proof, &mut t).ok()?;
    Some(t.challenge_bytes32())
}

#[derive(Default, Clone, Copy)]
struct Cost {
    prove: u64,
    check: u64,
    proof: usize,
}
impl Cost {
    fn packet(self, n: usize) -> usize {
        self.proof + COUNT + n * RECORD
    }
    fn elapsed(self, n: usize) -> u64 {
        // 100 Mbit/s symmetric per independent leg, 2 ms RTT.
        let us = |bytes: usize| (8 * bytes as u64).div_ceil(100);
        2_000 + us(RECORD) + self.prove + us(self.packet(n)) + self.check
    }
}

fn measure(
    params: &WhirParams,
    root: &Commitment,
    state: &ProverState,
    ids: &[Context],
    list: &[Claim],
) -> (Cost, Vec<u8>, Context) {
    let t0 = Instant::now();
    let mut t = tr(ids);
    let bytes = open(params, state.try_clone_transparent().unwrap(), list, &mut t)
        .unwrap()
        .to_bytes();
    let tail = t.challenge_bytes32();
    let prove = t0.elapsed().as_micros() as u64;
    let t1 = Instant::now();
    assert_eq!(check(params, root, ids, list, &bytes), Some(tail));
    let verify_us = t1.elapsed().as_micros() as u64;
    (
        Cost {
            prove,
            check: verify_us,
            proof: bytes.len(),
        },
        bytes,
        tail,
    )
}

fn controls(
    params: &WhirParams,
    root: &Commitment,
    weights: &[Fp],
    ids: &[Context],
    list: &[Claim],
    bytes: &[u8],
    tail: Context,
) {
    let mut changed = ids.to_vec();
    changed[1][31] ^= 1;
    assert!(check(params, root, &changed, list, bytes).is_none());
    changed[1] = changed[0];
    assert!(check(params, root, &changed, list, bytes).is_none());
    assert!(check(params, root, &ids[1..], &list[1..], bytes).is_none());
    let mut wrong = list.to_vec();
    wrong.swap(0, 1);
    assert!(check(params, root, ids, &wrong, bytes).is_none());
    wrong.clone_from_slice(list);
    wrong[1].1 += Ext5::ONE;
    assert!(check(params, root, ids, &wrong, bytes).is_none());
    // A new holder reconstructs the transparent checkpoint. No original
    // proving handle is passed in. A root is insufficient without the table.
    let (replica, other) = commit(params, weights, &mut XofRng::from_seed([79; 32]));
    assert_eq!(replica.root, root.root);
    let (_, recovered, end) = measure(params, root, &other, ids, list);
    assert_eq!(bytes, recovered);
    assert_eq!(end, tail);
    let (_, solo, solo_end) = measure(params, root, &other, &ids[..1], &list[..1]);
    assert_ne!(solo_end, tail);
    assert!(check(params, root, ids, list, &solo).is_none());
    // Vary the root while keeping the same supplied batch.
    let mut foreign = *root;
    foreign.root[0] ^= 1;
    assert!(check(params, &foreign, ids, list, bytes).is_none());
}

// One serial provider with independent 100 Mbit/s links. Each claim arrives
// at the service every GAP microseconds. Dispatch after the last claim in a
// group. The backup, if present, starts after the first dispatch plus delay.
const GAP: u64 = 10_000;
const DUE: u64 = 230_000;
type Matrix = [[Cost; JOBS + 1]; JOBS];
#[derive(Default, Debug, Copy, Clone)]
struct Route {
    parts: usize,
    sizes: u128,
    work: u64,
    checks: u64,
    egress: usize,
    worst: u64,
    timely: usize,
}

fn queue(costs: &Matrix, splits: u32, delay: u64) -> Route {
    let mut available = 0;
    let mut route = Route::default();
    let mut i = 0;
    for end in 1..=JOBS {
        if end != JOBS && splits & (1 << (end - 1)) == 0 {
            continue;
        }
        let ready = |j: usize| GAP * j as u64;
        let n = end - i;
        let start = available.max(ready(end - 1)) + if i == 0 { delay } else { 0 };
        let cost = costs[i][end];
        let finish = start + cost.elapsed(n);
        available = start + cost.prove;
        route.work += cost.prove;
        route.checks += cost.check * n as u64;
        route.egress += cost.packet(n) * n;
        route.sizes = route.sizes * 17 + n as u128;
        route.parts += 1;
        for j in i..end {
            let latency = finish - ready(j);
            route.worst = route.worst.max(latency);
            route.timely += usize::from(latency < DUE);
        }
        i = end;
    }
    route
}
fn describe(name: &str, route: Route) {
    let mut sizes = Vec::new();
    let mut n = route.sizes;
    for _ in 0..route.parts {
        sizes.push(n % 17);
        n /= 17;
    }
    sizes.reverse();
    println!(
        "{name} sizes={sizes:?} prove_us={} checks_us={} worst_us={} timely={} unicast_B={}",
        route.work, route.checks, route.worst, route.timely, route.egress
    );
}
fn plan(costs: &Matrix, delay: u64) {
    let all = (1u32 << (JOBS - 1)) - 1;
    println!("relay takeover delay_us {delay}");
    describe("solo", queue(costs, all, delay));
    describe("one", queue(costs, 0, delay));
    let routes = || (0..=all).map(|mask| queue(costs, mask, delay));
    describe(
        "least producer work",
        routes()
            .min_by_key(|r| (JOBS - r.timely, r.work, r.egress))
            .unwrap(),
    );
    describe(
        "least unicast",
        routes()
            .min_by_key(|r| (JOBS - r.timely, r.egress, r.work))
            .unwrap(),
    );
}

fn main() {
    let tier = if std::env::args().any(|x| x == "--standard128") {
        SecurityTier::Standard128
    } else {
        SecurityTier::Everyday80
    };
    let params = WhirParams::for_tier(VARS, false, tier).unwrap();
    let mut rng = XofRng::from_seed([82; 32]);
    let weights: Vec<Fp> = (0..1 << VARS).map(|_| rng.fp()).collect();
    let mut list = Vec::new();
    let mut ids = Vec::new();
    // One shared matrix slot, different points. A repeated selector mimics
    // parallel users reaching the same projection rather than adjacent layers.
    for i in 0..JOBS {
        let low: Vec<_> = (0..12).map(|_| rng.ext5()).collect();
        let val = mle_eval_base(&weights[..4096], &low);
        list.push((stacked_point(0, JOBS, &low), val));
        ids.push([i as u8 + 1; 32]);
    }
    let t0 = Instant::now();
    let (root, state) = commit(&params, &weights, &mut XofRng::from_seed([9; 32]));
    println!("{tier:?} commit_us {}", t0.elapsed().as_micros());
    let mut costs = [[Cost::default(); JOBS + 1]; JOBS];
    // Sample every contiguous group once. This gives a hindsight comparison,
    // not an online predictor or a service-level guarantee.
    for i in 0..JOBS {
        for end in i + 1..=JOBS {
            let (cost, bytes, tail) = measure(&params, &root, &state, &ids[i..end], &list[i..end]);
            costs[i][end] = cost;
            if i == 0 && end == JOBS {
                controls(&params, &root, &weights, &ids, &list, &bytes, tail);
            }
        }
    }
    let solo = queue(&costs, (1 << (JOBS - 1)) - 1, 0);
    let batch = costs[0][JOBS];
    let solo_proof = solo.egress - JOBS * (RECORD + COUNT);
    println!(
        "solo_proof_B {solo_proof} batch_proof_B {} batch_packet_B {} one_check_us {}",
        batch.proof,
        batch.packet(JOBS),
        batch.check
    );
    for delay in [0, 120_000, 200_000] {
        plan(&costs, delay)
    }
    // If no shared holder survives, independent warm solo workers can
    // all start at the same age of their own request. They need the table.
    for age in [120_000, 200_000] {
        let delay = (0..JOBS).map(|i| age + costs[i][i + 1].elapsed(1));
        let ok = delay.clone().filter(|&d| d < DUE).count();
        println!(
            "independent solo age_us={age} worst_us={} timely={ok} unicast_B={}",
            delay.max().unwrap(),
            solo.egress
        );
    }
    assert_eq!(queue(&costs, 0, DUE).timely, 0);
    assert_eq!(queue(&costs, 0, 0).egress, batch.packet(JOBS) * JOBS);
}
