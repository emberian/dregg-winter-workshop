#[path = "run_scaling_suite/cluster.rs"]
mod cluster;
use cluster::{enrollment, rss, Cluster};
use hfhss_validation::{
    custody::*,
    epoch::{adjoint_claim, adjoint_factors, check_round, Ext, Trace},
    matrix::MatrixSet,
    *,
};
use std::{
    env, io,
    time::{Duration, Instant},
};

struct Metrics {
    latency: Vec<u64>,
    prove: Vec<u64>,
    verify: Vec<u64>,
    wall: u64,
    steps: usize,
    bits: usize,
    bytes: u64,
    setup: u64,
    proof: usize,
    rss: u64,
}
impl Metrics {
    fn new() -> Self {
        Self {
            latency: vec![],
            prove: vec![],
            verify: vec![],
            wall: 0,
            steps: 0,
            bits: 0,
            bytes: 0,
            setup: 0,
            proof: 0,
            rss: 0,
        }
    }
    fn sample(&mut self, elapsed: Duration, steps: usize, bits: usize) {
        let ns = u64::try_from(elapsed.as_nanos()).unwrap();
        self.latency.push(ns);
        self.wall += ns;
        self.steps += steps;
        self.bits += bits;
    }
    fn print(
        &self,
        kind: &str,
        name: &str,
        d: usize,
        h: usize,
        t: usize,
        threads: usize,
        b: usize,
        rtt: usize,
    ) {
        let mut v = self.latency.clone();
        v.sort_unstable();
        let q = |n: usize| v[(v.len() * n).div_ceil(100) - 1] as f64 / 1e6;
        println!("{{\"sweep\":\"{kind}\",\"method\":\"{name}\",\"d\":{d},\"heads\":{h},\"horizon\":{t},\"threads\":{threads},\"batch\":{b},\"rtt_us\":{rtt},\"samples\":{},\"p50_ms\":{:.6},\"p95_ms\":{:.6},\"p99_ms\":{:.6},\"steps_s\":{:.4},\"payload_gbps\":{:.8},\"socket_gbps\":{:.8},\"socket_bytes\":{},\"setup_socket_bytes\":{},\"wall_ns\":{},\"proof_bytes_per_sample\":{},\"peak_rss_kib\":{},\"elapsed_ns\":{:?},\"prover_ns\":{:?},\"verifier_ns\":{:?}}}",
        v.len(),q(50),q(95),q(99),1e9*self.steps as f64/self.wall as f64,self.bits as f64/self.wall as f64,8.*self.bytes as f64/self.wall as f64,self.bytes,self.setup,self.wall,self.proof,self.rss,self.latency,self.prove,self.verify);
    }
}
fn matrix(name: &str, d: usize, h: usize, threads: usize, reps: usize) -> io::Result<()> {
    let bench = MatrixSet::new(name, d, h);
    bench.run(threads);
    let mut m = Metrics::new();
    for _ in 0..reps {
        let start = Instant::now();
        bench.run(threads);
        m.sample(
            start.elapsed(),
            1,
            16 * h * d * if name == "gemm" { d } else { 1 },
        );
    }
    m.rss = rss(std::process::id())?;
    m.print("matrix", name, d, h, 1, threads, 1, 0);
    Ok(())
}
fn epoch(name: &str, t: usize, reps: usize) -> io::Result<()> {
    let full = match name {
        "full" => true,
        "adjoint" => false,
        _ => return Err(invalid("unknown proof")),
    };
    let mut r = Entropy::open()?;
    let (d, h) = (128, 16);
    let traces = (0..h).map(|i| Trace::fixture(d, t, i)).collect::<Vec<_>>();
    let mut m = Metrics::new();
    for _ in 0..reps {
        let mut prover = Duration::ZERO;
        let mut verifier = Duration::ZERO;
        m.proof = 0;
        if full {
            let tic = Instant::now();
            let proofs = traces.iter().map(Trace::full_witness).collect::<Vec<_>>();
            prover = tic.elapsed();
            m.rss = m.rss.max(rss(std::process::id())?);
            m.proof = proofs.iter().map(Vec::len).sum();
            let check = Instant::now();
            for (tr, proof) in traces.iter().zip(&proofs) {
                ensure(tr.verify_full(proof), "full witness rejected")?;
            }
            verifier = check.elapsed();
        } else {
            for tr in &traces {
                let check = Instant::now();
                let mut sample = |n| (0..n).map(|_| Ext::random(&mut r)).collect::<Vec<_>>();
                let (vr, w, gamma) = (sample(d), sample(d), sample(t));
                let (mut oracle, a) = adjoint_factors(&tr.k, &tr.u, &tr.q, &vr, &w, &gamma);
                let mut claim = adjoint_claim(&tr.start, &tr.end, &tr.y, &vr, &w, &gamma, &a);
                verifier += check.elapsed();
                let tic = Instant::now();
                let (mut table, _) = adjoint_factors(&tr.k, &tr.u, &tr.q, &vr, &w, &gamma);
                prover += tic.elapsed();
                while table.remaining() > 1 {
                    let tic = Instant::now();
                    let msg = encode(
                        &table
                            .polynomial()
                            .into_iter()
                            .flat_map(|v| v.0)
                            .collect::<Vec<_>>(),
                    );
                    prover += tic.elapsed();
                    m.proof += msg.len();
                    let check = Instant::now();
                    let elems = decode(&msg)?;
                    let poly =
                        std::array::from_fn(|j| Ext(elems[5 * j..5 * j + 5].try_into().unwrap()));
                    let chal = Ext::random(&mut r);
                    claim = check_round(claim, poly, chal)?;
                    oracle.fold(chal);
                    verifier += check.elapsed();
                    let tic = Instant::now();
                    table.fold(chal);
                    prover += tic.elapsed();
                }
                let check = Instant::now();
                ensure(claim == oracle.terminal(), "adjoint terminal rejected")?;
                verifier += check.elapsed();
            }
            m.rss = m.rss.max(rss(std::process::id())?);
        }
        m.prove.push(prover.as_nanos() as u64);
        m.verify.push(verifier.as_nanos() as u64);
        m.sample(prover + verifier, t, 16 * h * d * t);
    }
    m.print("epoch", name, d, h, t, 1, 1, 0);
    Ok(())
}
fn network(threads: usize, rtt: usize, b: usize, reps: usize) -> io::Result<()> {
    let (h, d) = (16, 128);
    let mut c = Cluster::new()?;
    let mut rng = Entropy::open()?;
    let mut sets: [Vec<u64>; 3] = std::array::from_fn(|i| {
        vec![
            NETWORK,
            d as u64,
            h as u64,
            (threads / 3 + usize::from(i < threads % 3)).max(1) as u64,
            b as u64,
        ]
    });
    let mut queries = vec![];
    let mut expected = vec![];
    let mut secrets = vec![];
    let mut matrices = vec![];
    for head in 0..h {
        let secret = (0..d)
            .map(|_| Q::small((rng.word() % 3) as i64 - 1))
            .collect::<Vec<_>>();
        let w = (0..d * d)
            .map(|i| ((i * 71 + i / d + head) % 17) as i64 - 8)
            .collect::<Vec<_>>();
        for (out, parts) in sets.iter_mut().zip(enrollment(d, &w, &secret, &mut rng)) {
            out.extend_from_slice(&parts[2 * d..]);
        }
        secrets.push(secret);
        matrices.push(w);
    }
    for user in 0..b {
        for head in 0..h {
            let query = (0..d)
                .map(|i| ((user + i * 11 + i / 9 + head) % 13) as i64 - 6)
                .collect::<Vec<_>>();
            let (bb, aa) = connector(&secrets[head], &query, &mut rng);
            queries.extend(bb.iter().chain(&aa).flat_map(|v| v.words()));
            expected.extend(matrices[head].chunks_exact(d).map(|w| {
                w.iter()
                    .zip(&query)
                    .map(|(x, y)| x * y)
                    .sum::<i64>()
                    .rem_euclid(P as i64) as u64
            }));
        }
    }
    for (i, v) in sets.iter().enumerate() {
        c.write(i, v)?;
    }
    drop(sets);
    ensure(c.replies()?.iter().all(|v| v == &[0]), "network setup")?;
    use std::os::unix::net::UnixStream;
    use std::sync::Barrier;
    let attempts = reps.div_ceil(b);
    let mut sessions = Vec::new();
    let mut prep_bytes = c.bytes;
    for user in 0..b {
        let mut sockets = vec![];
        let pads = correlations(&mut rng, (1 + attempts) * h * d);
        for (i, pad) in pads.iter().enumerate() {
            let mut sock = UnixStream::connect(c.root.join(i.to_string()).join("network"))?;
            prep_bytes += send(&mut sock, pad)? as u64;
            ensure(recv(&mut sock)? == [0], "stale network session")?;
            prep_bytes += 16;
            sockets.push(sock);
        }
        let mut query = vec![0];
        query.extend_from_slice(&queries[user * 4 * h * d..(user + 1) * 4 * h * d]);
        sessions.push((sockets, query, &expected[user * h * d..(user + 1) * h * d]));
    }
    let barrier = Barrier::new(b);
    let results = std::thread::scope(|scope| -> io::Result<Vec<_>> {
        let mut clients = vec![];
        for (mut sockets, mut query, want) in sessions {
            let barrier = &barrier;
            clients.push(scope.spawn(move || -> io::Result<_> {
                let mut latencies = vec![];
                let mut bytes = 0;
                let mut first = Instant::now();
                let mut last = first;
                for rep in 0..=attempts {
                    if rep == 1 {
                        barrier.wait();
                    }
                    query[0] = rep as u64 + 1;
                    let tic = Instant::now();
                    if rep == 1 {
                        first = tic;
                    }
                    let mut count = 0;
                    for sock in &mut sockets {
                        count += send(sock, &query)?;
                    }
                    let mut z = vec![0; h * d];
                    for sock in &mut sockets {
                        let msg = recv(sock)?;
                        ensure(
                            msg.len() == z.len() && msg.iter().all(|&v| v < DELTA),
                            "invalid opening",
                        )?;
                        count += 8 + 8 * msg.len();
                        for (v, a) in z.iter_mut().zip(msg) {
                            *v = (*v + a) & LOW;
                        }
                    }
                    if rtt != 0 {
                        std::thread::sleep(Duration::from_micros(rtt as u64));
                    }
                    for sock in &mut sockets {
                        count += send(sock, &z)?;
                    }
                    let mut y = vec![0; h * d];
                    for sock in &mut sockets {
                        let msg = recv(sock)?;
                        ensure(
                            msg.len() == y.len() && msg.iter().all(|&v| v < P),
                            "invalid result",
                        )?;
                        count += 8 + 8 * msg.len();
                        for (v, x) in y.iter_mut().zip(msg) {
                            *v = add(*v, x);
                        }
                    }
                    ensure(y == want, "incorrect network readout")?;
                    last = Instant::now();
                    if rep > 0 {
                        latencies.push(last - tic);
                        bytes += count as u64;
                    }
                }
                Ok((latencies, bytes, first, last))
            }));
        }
        clients
            .into_iter()
            .map(|task| task.join().unwrap())
            .collect()
    })?;
    let mut m = Metrics::new();
    m.setup = prep_bytes;
    let first = results.iter().map(|v| v.2).min().unwrap();
    let last = results.iter().map(|v| v.3).max().unwrap();
    for (times, bytes, _, _) in results {
        for duration in times {
            m.sample(duration, 1, 16 * h * d);
        }
        m.bytes += bytes;
    }
    m.wall = (last - first).as_nanos() as u64;
    ensure(c.replies()?.iter().all(|v| v == &[OK]), "network shutdown")?;
    c.sample_rss()?;
    m.rss = c.peak;
    c.close()?;
    m.print("network", "tm", d, h, 1, threads, b, rtt);
    Ok(())
}
fn main() -> io::Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let n = |i: usize| -> io::Result<usize> {
        args.get(i)
            .ok_or_else(|| invalid("missing parameter"))?
            .parse()
            .map_err(io::Error::other)
    };
    match args.first().map(String::as_str){
        Some("validate") if args.len()==1=>cluster::validate(),
        Some("matrix") if args.len()==6=>matrix(&args[1],n(2)?,n(3)?,n(4)?,n(5)?),
        Some("epoch") if args.len()==4=>epoch(&args[1],n(2)?,n(3)?),
        Some("network") if args.len()==5=>network(n(1)?,n(2)?,n(3)?,n(4)?),
        _=>Err(invalid("usage: run_scaling_suite validate | matrix METHOD D H THREADS SAMPLES | epoch METHOD T SAMPLES | network THREADS RTT_US BATCH SAMPLES"))
    }
}
