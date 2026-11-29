#[path = "run_scaling_suite/cluster.rs"]
mod cluster;
use cluster::{enrollment, rss, Cluster};
use hfhss_validation::{
    custody::*,
    epoch::{adjoint_claim, adjoint_factors, check_round, small_state, Ext, Trace, Workload},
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
    extra: String,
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
            extra: String::new(),
        }
    }
    fn sample(&mut self, elapsed: Duration, steps: usize, bits: usize) {
        let ns = u64::try_from(elapsed.as_nanos()).unwrap();
        self.latency.push(ns);
        self.wall += ns;
        self.steps += steps;
        self.bits += bits;
    }
    #[allow(clippy::too_many_arguments)]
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
        println!(
            "{{\"sweep\":\"{kind}\",\"method\":\"{name}\",\"d\":{d},\"heads\":{h},\"horizon\":{t},\"threads\":{threads},\"batch\":{b},\"rtt_us\":{rtt},\"samples\":{},\"p50_ms\":{:.6},\"p95_ms\":{:.6},\"p99_ms\":{:.6},\"steps_s\":{:.4},\"payload_gbps\":{:.8},\"socket_gbps\":{:.8},\"socket_bytes\":{},\"setup_socket_bytes\":{},\"wall_ns\":{},\"proof_bytes_per_sample\":{},\"peak_rss_kib\":{},\"elapsed_ns\":{:?},\"prover_ns\":{:?},\"verifier_ns\":{:?}{}}}",
            v.len(),
            q(50),
            q(95),
            q(99),
            1e9 * self.steps as f64 / self.wall as f64,
            self.bits as f64 / self.wall as f64,
            8. * self.bytes as f64 / self.wall as f64,
            self.bytes,
            self.setup,
            self.wall,
            self.proof,
            self.rss,
            self.latency,
            self.prove,
            self.verify,
            self.extra
        );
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
    let traces = (0..h)
        .map(|i| {
            let start = small_state(d, i as u64);
            Trace::execute(&start, &Workload::delta_rule(&start, d, t, i as u64))
        })
        .collect::<Vec<_>>();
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
                let (vr, w, gamma, mu) = (sample(d), sample(d), sample(t), sample(t));
                let (mut oracle, a) =
                    adjoint_factors(&tr.k, &tr.u, &tr.q, &vr, &w, &gamma, &mu);
                let mut claim = adjoint_claim(
                    &tr.start, &tr.end, &tr.p, &tr.y, &vr, &w, &gamma, &mu, &a,
                );
                verifier += check.elapsed();
                let tic = Instant::now();
                let (mut table, _) =
                    adjoint_factors(&tr.k, &tr.u, &tr.q, &vr, &w, &gamma, &mu);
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
                    let poly = std::array::from_fn(|j| {
                        Ext(elems[5 * j..5 * j + 5].try_into().unwrap())
                    });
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
    let nsec = nsec_for(d);
    let ct_q_head = d + nsec;
    let mut c = Cluster::new()?;
    c.pcg_setup()?;
    let mut rng = Entropy::open()?;
    let attempts = reps.div_ceil(b);
    let mut sets: [Vec<u64>; 3] = std::array::from_fn(|i| {
        vec![
            NETWORK,
            d as u64,
            h as u64,
            (threads / 3 + usize::from(i < threads % 3)).max(1) as u64,
            b as u64,
            1 + attempts as u64,
        ]
    });
    let mut queries = vec![];
    let mut expected = vec![];
    let mut s_conjs = vec![];
    let mut matrices = vec![];
    for head in 0..h {
        let (s_slots, s_conj) = sample_subring_secret(d, &mut rng);
        let w = (0..d * d)
            .map(|i| ((i * 71 + i / d + head) % 17) as i64 - 8)
            .collect::<Vec<_>>();
        for (out, parts) in sets
            .iter_mut()
            .zip(enrollment(d, &w, &s_slots, &mut rng))
        {
            out.extend_from_slice(&parts[2 * nsec..]);
        }
        s_conjs.push(s_conj);
        matrices.push(w);
    }
    for user in 0..b {
        for head in 0..h {
            let query = (0..d)
                .map(|i| ((user + i * 11 + i / 9 + head) % 13) as i64 - 6)
                .collect::<Vec<_>>();
            let (bb, aa) = connector(&s_conjs[head], d, &query, &mut rng);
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
    let mut sessions = Vec::new();
    let mut prep_bytes = c.bytes;
    let query_words = 2 * h * ct_q_head;
    for user in 0..b {
        let mut sockets = vec![];
        for i in 0..3 {
            let mut sock = UnixStream::connect(c.root.join(i.to_string()).join("network"))?;
            prep_bytes += send(&mut sock, &[1 + attempts as u64])? as u64;
            ensure(recv(&mut sock)? == [0], "stale network session")?;
            prep_bytes += 16;
            sockets.push(sock);
        }
        let mut query = vec![0];
        query.extend_from_slice(&queries[user * query_words..(user + 1) * query_words]);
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

/// Full 3-OS-process `Dark-GDN` continual step benchmark (`q = 2^27 * p61`, `C_{127}^{(7)}` `N_sec = 4,608`):
/// executes BOTH encrypted `⊛` contractions (`p_t = S_{t-1} k_t` and `y_t = S_t q_t`), worker-private
/// `[u_t]_{p61} = [v_t]_{p61} - [p_t]_{p61}`, 2-round Riesel-slice lift `[u_t]_{p61} -> [u_t]_q`, and
/// zero-leakage Beaver dual-share rank-1 update in either `pubk` (`public-k / shared-u`) or
/// `shk` (`dual-shared (k_sh, u_sh)`) mode, plus amortized `T`-step epoch Adjoint + Sumcheck verification!
fn gdn(mode_name: &str, d: usize, h: usize, t_epoch: usize, threads: usize, reps: usize) -> io::Result<()> {
    let mode = match mode_name {
        "pubk" => 0u64,
        "shk" => 1u64,
        _ => return Err(invalid("gdn mode must be pubk or shk")),
    };
    let nsec = nsec_for(d);
    // 1 untimed warmup + `reps` timed continual steps; untimed tail steps fill the proved epoch
    let total_steps = (1 + reps).max(t_epoch);
    let mut c = Cluster::new()?;
    c.pcg_setup()?;
    let mut rng = Entropy::open()?;

    let mut setup_msgs: [Vec<u64>; 3] = std::array::from_fn(|i| {
        vec![
            GDN_BENCH,
            d as u64,
            h as u64,
            (threads / 3 + usize::from(i < threads % 3)).max(1) as u64,
            mode,
            total_steps as u64,
        ]
    });

    let mut s_conjs = Vec::with_capacity(h);
    let mut clear_states = Vec::with_capacity(h);
    let mut epoch_starts: Vec<Vec<u64>> = Vec::with_capacity(h);
    for head in 0..h {
        let (s_slots, s_conj) = sample_subring_secret(d, &mut rng);
        let w: Vec<i64> = (0..d * d)
            .map(|i| ((i * 37 + head) % 9) as i64 - 4)
            .collect();
        for (out, parts) in setup_msgs
            .iter_mut()
            .zip(enrollment(d, &w, &s_slots, &mut rng))
        {
            out.extend_from_slice(&parts);
        }
        s_conjs.push(s_conj);
        epoch_starts.push(w.iter().map(|&x| x.rem_euclid(P as i64) as u64).collect());
        clear_states.push(w);
    }
    let mut epoch_inputs: Vec<Workload> = (0..h)
        .map(|_| Workload { d, k: vec![], v: vec![], q: vec![] })
        .collect();

    let replies = c.send_each(&setup_msgs)?;
    ensure(replies.iter().all(|v| v == &[OK]), "GDN_BENCH setup failed")?;
    drop(setup_msgs);
    let setup_bytes = c.bytes;

    // Pre-encrypt queries and secret-share v_t (and k_t in shk mode) outside the custodian step timer
    let mut step_r1_msgs = Vec::with_capacity(total_steps);
    let mut step_ctq_words = Vec::with_capacity(total_steps);
    let mut step_want_p = Vec::with_capacity(total_steps);
    let mut step_want_y = Vec::with_capacity(total_steps);

    for step in 0..total_steps {
        let sgn = if step.is_multiple_of(2) { 1i64 } else { -1i64 };
        let mut ct_k_all = Vec::with_capacity(2 * h * (d + nsec));
        let mut ct_q_all = Vec::with_capacity(2 * h * (d + nsec));
        let mut v_sh_step: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(h * d));
        let mut k_pub_step = Vec::with_capacity(h * d);
        let mut k_sh_step: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(2 * h * d));
        let mut want_p = Vec::with_capacity(h * d);
        let mut want_y = Vec::with_capacity(h * d);

        for head in 0..h {
            let k_vec: Vec<i64> = (0..d)
                .map(|j| sgn * (((step + j * 5 + head) % 5) as i64 - 2))
                .collect();
            let q_vec: Vec<i64> = (0..d)
                .map(|j| ((step + j * 7 + head) % 7) as i64 - 3)
                .collect();
            let u_vec: Vec<i64> = (0..d)
                .map(|i| ((step + i * 3 + head) % 5) as i64 - 2)
                .collect();

            if step < t_epoch {
                let field = |v: &[i64]| v.iter().map(|&x| x.rem_euclid(P as i64) as u64).collect::<Vec<_>>();
                epoch_inputs[head].k.extend(field(&k_vec));
                epoch_inputs[head].q.extend(field(&q_vec));
            }
            let (bk, ak) = connector(&s_conjs[head], d, &k_vec, &mut rng);
            let (bq, aq) = connector(&s_conjs[head], d, &q_vec, &mut rng);
            ct_k_all.extend(bk.iter().chain(&ak).flat_map(|v| v.words()));
            ct_q_all.extend(bq.iter().chain(&aq).flat_map(|v| v.words()));

            let st = &mut clear_states[head];
            for i in 0..d {
                // p_t reads S_{t-1} and y_t reads S_t: both rows must stay inside the readout noise budget
                ensure(readout_budget_ok(&st[i * d..(i + 1) * d]), "S_{t-1} row past the readout noise budget")?;
                let mut pre = 0i64;
                for j in 0..d {
                    pre += st[i * d + j] * k_vec[j];
                }
                let p_f = pre.rem_euclid(P as i64) as u64;
                let u_f = u_vec[i].rem_euclid(P as i64) as u64;
                let v_f = add(p_f, u_f);
                if step < t_epoch {
                    epoch_inputs[head].v.push(v_f);
                }
                want_p.push(p_f);
                let sh_v = rng.shares(v_f);
                for c_idx in 0..3 {
                    v_sh_step[c_idx].push(sh_v[c_idx]);
                }

                let mut post = 0i64;
                for j in 0..d {
                    st[i * d + j] += u_vec[i] * k_vec[j];
                    post += st[i * d + j] * q_vec[j];
                }
                ensure(readout_budget_ok(&st[i * d..(i + 1) * d]), "S_t row past the readout noise budget")?;
                want_y.push(post.rem_euclid(P as i64) as u64);
            }

            if mode == 0 {
                for &kv in &k_vec {
                    k_pub_step.push(kv.rem_euclid(P as i64) as u64);
                }
            } else {
                let kq: Vec<Q> = k_vec.iter().map(|&kv| Q::small(kv)).collect();
                let ksh = share_q_vec(&kq, &mut rng);
                for c_idx in 0..3 {
                    k_sh_step[c_idx].extend(ksh[c_idx].iter().flat_map(|q| q.words()));
                }
            }
        }

        let r1_msgs: [Vec<u64>; 3] = std::array::from_fn(|i| {
            let mut m = Vec::with_capacity(
                ct_k_all.len() + h * d + if mode == 0 { h * d } else { 2 * h * d },
            );
            m.extend_from_slice(&ct_k_all);
            m.extend_from_slice(&v_sh_step[i]);
            if mode == 0 {
                m.extend_from_slice(&k_pub_step);
            } else {
                m.extend_from_slice(&k_sh_step[i]);
            }
            m
        });
        step_r1_msgs.push(r1_msgs);
        step_ctq_words.push(ct_q_all);
        step_want_p.push(want_p);
        step_want_y.push(want_y);
    }

    let mut step_durs = Vec::with_capacity(reps);
    let mut epoch_p: Vec<Vec<u64>> = Vec::with_capacity(t_epoch);
    let mut epoch_y: Vec<Vec<u64>> = Vec::with_capacity(t_epoch);
    let mut online_start_bytes = c.bytes;
    let mut online_end_bytes = c.bytes;
    let (mut offline_ns, mut offline_ctrl_bytes, mut peer_bytes) = (Vec::new(), 0u64, 0u64);
    for step in 0..total_steps {
        // Offline: every worker expands this step's pads and per-head Beaver sets from its
        // pair seeds (GGM batch `step + 1`, punctured after use).
        let b0 = c.bytes;
        let off = c.all(&[step as u64 + 1])?;
        ensure(off.iter().all(|v| v.len() == 3 && v[0] == OK), "GDN step expansion")?;
        peer_bytes += off.iter().map(|v| v[1]).sum::<u64>();
        offline_ns.push(off.iter().map(|v| v[2]).max().unwrap());
        if step == 1 {
            online_start_bytes = c.bytes;
        } else if step > 1 && step <= reps {
            offline_ctrl_bytes += c.bytes - b0;
        }
        let tic = Instant::now();

        // Round 1 -> Round 2 (z_p + optional ds, dk)
        let hd = h * d;
        let r_p = c.send_each(&step_r1_msgs[step])?;
        let mut r2_msg = Vec::with_capacity(
            hd + if mode == 0 { 0 } else { 2 * h * (nsec + d) },
        );
        for ((&a, &b), &cc) in r_p[0][..hd].iter().zip(&r_p[1][..hd]).zip(&r_p[2][..hd]) {
            r2_msg.push((a + b + cc) & LOW);
        }
        if mode == 1 {
            let q0 = read_q(&r_p[0][hd..])?;
            let q1 = read_q(&r_p[1][hd..])?;
            let q2 = read_q(&r_p[2][hd..])?;
            for idx in 0..q0.len() {
                r2_msg.extend(q0[idx].plus(q1[idx]).plus(q2[idx]).words());
            }
        }
        let r_l1 = c.all(&r2_msg)?;

        // Round 3 (z_l)
        let mut z_l = Vec::with_capacity(hd);
        for ((&a, &b), &cc) in r_l1[0][..hd].iter().zip(&r_l1[1][..hd]).zip(&r_l1[2][..hd]) {
            z_l.push((a + b + cc) & 0xffff);
        }
        let r_l2 = c.all(&z_l)?;

        // Round 4 (k_plus_rk)
        let mut kpr = Vec::with_capacity(hd);
        for ((&a, &b), &cc) in r_l2[0][..hd].iter().zip(&r_l2[1][..hd]).zip(&r_l2[2][..hd]) {
            let msum = a.wrapping_add(b).wrapping_add(cc) & MASK43;
            ensure(msum & 0xffff == 0, "GDN Riesel lift remainder nonzero")?;
            kpr.push((msum >> 16) & LOW);
        }
        let r_upd = c.all(&kpr)?;

        // Round 5 (du, dsk + ct_q)
        let dd0 = read_q(&r_upd[0])?;
        let dd1 = read_q(&r_upd[1])?;
        let dd2 = read_q(&r_upd[2])?;
        let mut r5_msg = Vec::with_capacity(2 * dd0.len() + step_ctq_words[step].len());
        for idx in 0..dd0.len() {
            r5_msg.extend(dd0[idx].plus(dd1[idx]).plus(dd2[idx]).words());
        }
        r5_msg.extend_from_slice(&step_ctq_words[step]);
        let r_y = c.all(&r5_msg)?;

        // Round 6 (z_y -> [p_sh || y_sh])
        let mut z_y = Vec::with_capacity(hd);
        for ((&a, &b), &cc) in r_y[0][..hd].iter().zip(&r_y[1][..hd]).zip(&r_y[2][..hd]) {
            z_y.push((a + b + cc) & LOW);
        }
        let r_fin = c.all(&z_y)?;

        let step_dur = tic.elapsed();

        let got_p: Vec<u64> = (0..hd).map(|j| add(add(r_fin[0][j], r_fin[1][j]), r_fin[2][j])).collect();
        let got_y: Vec<u64> =
            (0..hd).map(|j| add(add(r_fin[0][hd + j], r_fin[1][hd + j]), r_fin[2][hd + j])).collect();
        ensure(
            got_p == step_want_p[step] && got_y == step_want_y[step],
            "GDN 3-OS-process readout mismatch",
        )?;
        if step < t_epoch {
            epoch_p.push(got_p);
            epoch_y.push(got_y);
        }
        if (1..=reps).contains(&step) {
            step_durs.push(step_dur);
        }
        if step == reps {
            online_end_bytes = c.bytes;
        }
    }

    // Measure amortized T-step Epoch Reverse-Time Adjoint + Sumcheck Prover/Verifier
    // Prove the trace each head actually executed: `p_t`, `y_t` as opened by the workers.
    let epoch_traces: Vec<Trace> = (0..h)
        .map(|hh| {
            let take = |v: &[Vec<u64>]| -> Vec<u64> {
                v.iter().flat_map(|s| s[hh * d..(hh + 1) * d].iter().copied()).collect()
            };
            Trace::executed(&epoch_starts[hh], &epoch_inputs[hh], &take(&epoch_p), &take(&epoch_y))
        })
        .collect();
    let mut epoch_prove_ns = 0u64;
    let mut epoch_verify_ns = 0u64;
    let mut epoch_proof_bytes = 0usize;
    for tr in &epoch_traces {
        let t_v0 = Instant::now();
        let mut samp = |n| (0..n).map(|_| Ext::random(&mut rng)).collect::<Vec<_>>();
        let (vr, w, gamma, mu) = (samp(d), samp(d), samp(t_epoch), samp(t_epoch));
        let (mut oracle, a0) = adjoint_factors(&tr.k, &tr.u, &tr.q, &vr, &w, &gamma, &mu);
        let mut claim = adjoint_claim(
            &tr.start, &tr.end, &tr.p, &tr.y, &vr, &w, &gamma, &mu, &a0,
        );
        epoch_verify_ns += t_v0.elapsed().as_nanos() as u64;

        let t_p0 = Instant::now();
        let (mut table, _) = adjoint_factors(&tr.k, &tr.u, &tr.q, &vr, &w, &gamma, &mu);
        epoch_prove_ns += t_p0.elapsed().as_nanos() as u64;
        while table.remaining() > 1 {
            let t_p1 = Instant::now();
            let poly = table.polynomial();
            epoch_prove_ns += t_p1.elapsed().as_nanos() as u64;
            epoch_proof_bytes += 120;

            let t_v1 = Instant::now();
            let chal = Ext::random(&mut rng);
            claim = check_round(claim, poly, chal)?;
            oracle.fold(chal);
            epoch_verify_ns += t_v1.elapsed().as_nanos() as u64;

            let t_p2 = Instant::now();
            table.fold(chal);
            epoch_prove_ns += t_p2.elapsed().as_nanos() as u64;
        }
        let t_v2 = Instant::now();
        ensure(claim == oracle.terminal(), "gdn epoch adjoint rejected")?;
        epoch_verify_ns += t_v2.elapsed().as_nanos() as u64;
    }
    let amort_prove_ns = epoch_prove_ns / (t_epoch as u64);
    let amort_verify_ns = epoch_verify_ns / (t_epoch as u64);

    let mut m = Metrics::new();
    m.setup = setup_bytes;
    m.proof = epoch_proof_bytes / t_epoch.max(1);
    for dur in step_durs {
        m.prove.push(amort_prove_ns);
        m.verify.push(amort_verify_ns);
        m.sample(dur + Duration::from_nanos(amort_prove_ns + amort_verify_ns), 1, 16 * 2 * h * d);
    }
    m.bytes = online_end_bytes - online_start_bytes - offline_ctrl_bytes;
    // a consumed step's batch must not expand again on any worker
    ensure(c.all(&[1])?.iter().all(|v| v == &[STALE]), "consumed GDN correlations re-expanded")?;
    ensure(c.replies()?.iter().all(|v| v == &[OK]), "GDN_BENCH done")?;
    offline_ns.sort_unstable();
    m.extra = format!(
        ",\"correlations\":\"dealerless pairwise silent Ring-LPN PCG, fresh per step\",\"offline_steps\":{},\"offline_p50_ms\":{:.3},\"offline_max_ms\":{:.3},\"pcg_peer_bytes\":{peer_bytes},\"pcg_key_bytes_per_worker\":{},\"replayed_batch_refused\":true",
        offline_ns.len(),
        offline_ns[offline_ns.len() / 2] as f64 / 1e6,
        offline_ns[offline_ns.len() - 1] as f64 / 1e6,
        c.pcg.key_bytes
    );
    c.sample_rss()?;
    m.rss = c.peak;
    c.close()?;
    m.print("gdn", mode_name, d, h, t_epoch, threads, 1, 0);
    Ok(())
}

/// How this binary was compiled, for `measure.py`: the `RUSTFLAGS` cargo passed to rustc and the target features
/// enabled at compile time (a `-C target-cpu=native` build on x86_64 has `avx2`; a portable build does not).
fn buildinfo() {
    let rustflags = option_env!("RUSTFLAGS").unwrap_or("");
    let mut features = Vec::new();
    macro_rules! feat {
        ($($f:literal),*) => { $( if cfg!(target_feature = $f) { features.push(format!("\"{}\"", $f)); } )* };
    }
    feat!("sse4.2", "avx", "avx2", "bmi2", "adx", "fma", "avx512f", "avx512ifma", "neon", "aes", "sha3");
    println!(
        "{{\"arch\":\"{}\",\"rustflags\":{:?},\"target_features\":[{}]}}",
        std::env::consts::ARCH,
        rustflags,
        features.join(",")
    );
}

fn main() -> io::Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let n = |i: usize| -> io::Result<usize> {
        args.get(i)
            .ok_or_else(|| invalid("missing parameter"))?
            .parse()
            .map_err(io::Error::other)
    };
    match args.first().map(String::as_str) {
        Some("validate") if args.len() == 1 => cluster::validate(),
        Some("buildinfo") if args.len() == 1 => {
            buildinfo();
            Ok(())
        }
        Some("matrix") if args.len() == 6 => matrix(&args[1], n(2)?, n(3)?, n(4)?, n(5)?),
        Some("epoch") if args.len() == 4 => epoch(&args[1], n(2)?, n(3)?),
        Some("network") if args.len() == 5 => network(n(1)?, n(2)?, n(3)?, n(4)?),
        Some("gdn") if args.len() == 7 => gdn(&args[1], n(2)?, n(3)?, n(4)?, n(5)?, n(6)?),
        _ => Err(invalid(
            "usage: run_scaling_suite validate | buildinfo | matrix METHOD D H THREADS SAMPLES | epoch METHOD T SAMPLES | network THREADS RTT_US BATCH SAMPLES | gdn MODE D H T THREADS SAMPLES",
        )),
    }
}
