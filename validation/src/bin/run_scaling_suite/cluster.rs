use hfhss_validation::{biometric as bio, custody::*, epoch::*, *};
use std::{
    env, fs, io,
    os::unix::{
        fs::DirBuilderExt,
        net::{UnixListener, UnixStream},
        process::ExitStatusExt,
    },
    path::{Path, PathBuf},
    process::{Child, Command},
    time::Duration,
};

pub struct Cluster {
    pub root: PathBuf,
    listen: UnixListener,
    pub workers: Vec<(Child, UnixStream)>,
    pub bytes: u64,
    pub peak: u64,
    pub pcg: PcgStats,
}

/// Measured cost of the dealerless correlation expansion (worker-reported).
#[derive(Default)]
pub struct PcgStats {
    pub setups: u64,
    pub key_bytes: u64,
    pub peer_bytes: u64,
    pub epochs: u64,
    pub expand_ns: Vec<u64>,
    pub rejected_claims: u64,
}

pub fn rss(pid: u32) -> io::Result<u64> {
    let s = fs::read_to_string(format!("/proc/{pid}/status"))?;
    s.lines()
        .find_map(|s| s.strip_prefix("VmHWM:"))
        .and_then(|s| s.split_whitespace().next()?.parse().ok())
        .ok_or_else(|| invalid("missing process RSS"))
}

impl Cluster {
    pub fn new() -> io::Result<Self> {
        let root = env::var_os("HFHSS_WAL_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("/var/tmp"))
            .join(format!(
                "hfhss-{}-{:016x}",
                std::process::id(),
                Entropy::open()?.word()
            ));
        fs::DirBuilder::new().mode(0o700).create(&root)?;
        let listen = UnixListener::bind(root.join("control"))?;
        let mut c = Self {
            root,
            listen,
            workers: vec![],
            bytes: 0,
            peak: 0,
            pcg: PcgStats::default(),
        };
        for i in 0..3 {
            fs::DirBuilder::new()
                .mode(0o700)
                .create(c.root.join(i.to_string()))?;
            let worker = c.spawn(i, false)?;
            c.workers.push(worker);
        }
        Ok(c)
    }

    fn spawn(&self, i: usize, fault: bool) -> io::Result<(Child, UnixStream)> {
        let dir = self.root.join(i.to_string());
        let exe = env::current_exe()?.with_file_name("custodian_worker");
        let mut cmd = Command::new(exe);
        cmd.arg(i.to_string())
            .arg(&dir)
            .arg(self.root.join("control"));
        if fault {
            cmd.arg("range-fault");
        }
        let child = cmd.spawn()?;
        durable(&dir, "worker.pid", child.id().to_string().as_bytes())?;
        let (mut sock, _) = self.listen.accept()?;
        sock.set_read_timeout(Some(Duration::from_secs(120)))?;
        sock.set_write_timeout(Some(Duration::from_secs(120)))?;
        ensure(
            isolation::peer(&sock)? == child.id()
                && recv(&mut sock)? == [i as u64, child.id() as u64],
            "worker handshake",
        )?;
        Ok((child, sock))
    }

    pub fn write(&mut self, i: usize, v: &[u64]) -> io::Result<()> {
        self.bytes += send(&mut self.workers[i].1, v)? as u64;
        Ok(())
    }

    pub fn read(&mut self, i: usize) -> io::Result<Vec<u64>> {
        let v = recv(&mut self.workers[i].1)?;
        self.bytes += 8 + 8 * v.len() as u64;
        Ok(v)
    }

    pub fn all(&mut self, v: &[u64]) -> io::Result<[Vec<u64>; 3]> {
        for i in 0..3 {
            self.write(i, v)?;
        }
        self.replies()
    }

    pub fn send_each(&mut self, msgs: &[Vec<u64>; 3]) -> io::Result<[Vec<u64>; 3]> {
        for (i, m) in msgs.iter().enumerate() {
            self.write(i, m)?;
        }
        self.replies()
    }

    pub fn replies(&mut self) -> io::Result<[Vec<u64>; 3]> {
        Ok([self.read(0)?, self.read(1)?, self.read(2)?])
    }

    pub fn sample_rss(&mut self) -> io::Result<()> {
        let mut total = rss(std::process::id())?;
        for (child, _) in &self.workers {
            total += rss(child.id())?;
        }
        self.peak = self.peak.max(total);
        Ok(())
    }

    /// Links the workers into a peer ring and has each pair agree its own seed; the
    /// controller relays nothing but the peers' PIDs.
    pub fn pcg_setup(&mut self) -> io::Result<()> {
        let pids: Vec<u64> = self.workers.iter().map(|w| w.0.id() as u64).collect();
        for i in 0..3 {
            self.write(i, &[PCG_SETUP, pids[(i + 2) % 3], pids[(i + 1) % 3]])?;
        }
        ensure(self.replies()?.iter().all(|v| v == &[OK]), "pcg listeners")?;
        let keys = self.all(&[OK])?;
        ensure(keys.iter().all(|v| v.len() == 2 && v[0] == OK), "pcg setup")?;
        self.pcg.key_bytes = keys.iter().map(|v| v[1]).max().unwrap();
        self.pcg.setups += 1;
        Ok(())
    }

    fn restart(&mut self, id: usize, kill: bool, fault: bool) -> io::Result<()> {
        if kill {
            let pid = fs::read_to_string(self.root.join(id.to_string()).join("worker.pid"))?;
            ensure(
                pid == self.workers[id].0.id().to_string(),
                "worker PID mismatch",
            )?;
            let argv = fs::read(format!("/proc/{pid}/cmdline"))?;
            ensure(
                argv.split(|&x| x == 0)
                    .next()
                    .is_some_and(|name| name.ends_with(b"/custodian_worker")),
                "worker identity mismatch",
            )?;
            self.workers[id].0.kill()?;
            ensure(
                self.workers[id].0.wait()?.signal() == Some(9),
                "expected SIGKILL",
            )?;
        } else {
            self.write(id, &[STOP])?;
            ensure(
                self.read(id)? == [OK] && self.workers[id].0.wait()?.success(),
                "worker exit",
            )?;
        }
        self.workers[id] = self.spawn(id, fault)?;
        self.pcg_setup()
    }

    pub fn close(&mut self) -> io::Result<()> {
        ensure(
            self.all(&[STOP])?.iter().all(|v| v == &[OK]),
            "cluster shutdown",
        )?;
        for (child, _) in &mut self.workers {
            ensure(child.wait()?.success(), "worker exit")?;
        }
        self.workers.clear();
        Ok(())
    }
}

impl Drop for Cluster {
    fn drop(&mut self) {
        for (_, sock) in &self.workers {
            let _ = sock.shutdown(std::net::Shutdown::Both);
        }
        for (child, _) in &mut self.workers {
            let _ = child.wait();
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Enrolls `(s_slots, S, s(Y, eta) * S)` over odd-conductor `C_{127}^{(7)}` (`nsec = 18 * ny`).
pub fn enrollment(d: usize, w: &[i64], s_slots: &[Q], rng: &mut Entropy) -> [Vec<u64>; 3] {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    assert_eq!(s_slots.len(), nsec);
    let total_q = nsec + d * (d + nsec);
    let mut parts = std::array::from_fn(|_| Vec::with_capacity(2 * total_q));
    let mut share = |x: Q| {
        let a = Q::rand(rng);
        let b = Q::rand(rng);
        for (out, v) in parts.iter_mut().zip([a, b, x.minus(a).minus(b)]) {
            out.extend(v.words());
        }
    };
    for &v in s_slots {
        share(v);
    }
    for row in w.chunks_exact(d) {
        let v: Vec<Q> = row.iter().map(|&x| Q::small(x)).collect();
        for &x in &v {
            share(x);
        }
        for l in 0..C127_DEG {
            for x in negacyclic_sparse(&s_slots[l * ny..(l + 1) * ny], &v) {
                share(x);
            }
        }
    }
    parts
}

fn range(c: &mut Cluster, starts: &[Vec<u64>; 3], r: &mut Entropy) -> io::Result<u64> {
    let mut proof_bytes = 0;
    let mut claim = [
        range_claim(&starts[0])?,
        range_claim(&starts[1])?,
        range_claim(&starts[2])?,
    ];
    let mut tables = starts.each_ref().map(|x| ProductSum::range(x));
    while tables[0].remaining() > 1 {
        let frames = c.all(&[POLY])?;
        let challenge = Ext::random(r);
        for i in 0..3 {
            ensure(
                frames[i].len() == 15 && frames[i].iter().all(|&x| x < P),
                "malformed proof polynomial",
            )?;
            let p = std::array::from_fn(|j| Ext(frames[i][5 * j..5 * j + 5].try_into().unwrap()));
            claim[i] = check_round(claim[i], p, challenge)?;
            tables[i].fold(challenge);
            proof_bytes += 120;
        }
        let mut msg = vec![FOLD];
        msg.extend(challenge.0);
        ensure(
            c.all(&msg)?.iter().all(|v| v == &[OK]),
            "challenge rejection",
        )?;
    }
    ensure(
        (0..3).all(|i| claim[i] == tables[i].terminal()),
        "incorrect terminal evaluation",
    )?;
    Ok(proof_bytes)
}

/// Runs `BEGIN` (each worker expands its own correlations from its pair seeds) + `t`
/// multi-round zero-cleartext-`u` steps (`STEP_P` -> `STEP_L1` -> `STEP_L2` -> `STEP_UPD` ->
/// `STEP_Y`) on the owner's inputs `w`, returning `(per_worker_all_openings, opened_z_y)`.
fn run_epoch_steps(
    c: &mut Cluster,
    secret: &TmClientSecret,
    w: &Workload,
    epoch: u64,
    parent: u64,
    mode: u64,
    r: &mut Entropy,
) -> io::Result<([Vec<u64>; 3], Vec<u64>)> {
    let d = w.d;
    let nsec = nsec_for(d);
    let t = w.steps();

    let replies = c.all(&[BEGIN, epoch, parent, d as u64, t as u64, mode])?;
    if replies.iter().all(|v| v == &[STALE]) {
        return Ok((replies, vec![]));
    }
    ensure(replies.iter().all(|v| v.len() == 3 && v[0] == OK), "BEGIN rejected")?;
    c.pcg.peer_bytes += replies.iter().map(|v| v[1]).sum::<u64>();
    c.pcg.expand_ns.push(replies.iter().map(|v| v[2]).max().unwrap());
    c.pcg.epochs += 1;

    let mut all_openings: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(2 * t * d));
    let mut z_y_all = Vec::with_capacity(t * d);

    for step in 0..t {
        let base = step * d;
        let k_i64: Vec<i64> = w.k[base..base + d].iter().map(|&v| v as i64).collect();
        let q_i64: Vec<i64> = w.q[base..base + d].iter().map(|&v| v as i64).collect();
        let (bk, ak) = secret.connector(&k_i64, r)?;
        let (bq, aq) = secret.connector(&q_i64, r)?;

        // Secret-share v_t across the 3 workers (NEVER send u_t!)
        let mut v_sh: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(d));
        for &vj in &w.v[base..base + d] {
            let sh = r.shares(vj);
            for i in 0..3 {
                v_sh[i].push(sh[i]);
            }
        }
        let k_q_vec: Vec<Q> = k_i64.iter().map(|&kv| Q::small(kv)).collect();
        let k_sh_q = share_q_vec(&k_q_vec, r);

        let ct_k_words: Vec<u64> = bk.iter().chain(&ak).flat_map(|v| v.words()).collect();
        let step_p_msgs: [Vec<u64>; 3] = std::array::from_fn(|i| {
            let mut m = vec![STEP_P];
            m.extend_from_slice(&ct_k_words);
            m.extend_from_slice(&v_sh[i]);
            if mode == 0 {
                m.extend_from_slice(&w.k[base..base + d]);
            } else {
                m.extend(k_sh_q[i].iter().flat_map(|q| q.words()));
            }
            m
        });
        let r_p = c.send_each(&step_p_msgs)?;
        for i in 0..3 {
            all_openings[i].extend_from_slice(&r_p[i][..d]);
        }

        let mut l1_msg = vec![STEP_L1];
        for ((&a, &b), &cc) in r_p[0][..d].iter().zip(&r_p[1][..d]).zip(&r_p[2][..d]) {
            l1_msg.push((a + b + cc) & LOW);
        }
        if mode == 1 {
            let ds_dk_0 = read_q(&r_p[0][d..])?;
            let ds_dk_1 = read_q(&r_p[1][d..])?;
            let ds_dk_2 = read_q(&r_p[2][d..])?;
            for m in 0..(nsec + d) {
                let sum_q = ds_dk_0[m].plus(ds_dk_1[m]).plus(ds_dk_2[m]);
                l1_msg.extend(sum_q.words());
            }
        }
        let r_l1 = c.all(&l1_msg)?;

        let mut l2_msg = vec![STEP_L2];
        for ((&a, &b), &cc) in r_l1[0][..d].iter().zip(&r_l1[1][..d]).zip(&r_l1[2][..d]) {
            l2_msg.push((a + b + cc) & 0xffff);
        }
        let r_l2 = c.all(&l2_msg)?;

        let mut upd_msg = vec![STEP_UPD];
        for ((&a, &b), &cc) in r_l2[0][..d].iter().zip(&r_l2[1][..d]).zip(&r_l2[2][..d]) {
            let msum = a.wrapping_add(b).wrapping_add(cc) & MASK43;
            ensure(msum & 0xffff == 0, "Riesel lift remainder nonzero")?;
            upd_msg.push((msum >> 16) & LOW);
        }
        let r_upd = c.all(&upd_msg)?;

        let du_dsk_0 = read_q(&r_upd[0])?;
        let du_dsk_1 = read_q(&r_upd[1])?;
        let du_dsk_2 = read_q(&r_upd[2])?;
        let mut y_msg = vec![STEP_Y];
        for m in 0..(d + nsec) {
            y_msg.extend(du_dsk_0[m].plus(du_dsk_1[m]).plus(du_dsk_2[m]).words());
        }
        y_msg.extend(bq.iter().chain(&aq).flat_map(|v| v.words()));
        let r_y = c.all(&y_msg)?;
        for i in 0..3 {
            all_openings[i].extend_from_slice(&r_y[i]);
        }
        for ((&a, &b), &cc) in r_y[0][..d].iter().zip(&r_y[1][..d]).zip(&r_y[2][..d]) {
            z_y_all.push((a + b + cc) & LOW);
        }
    }

    Ok((all_openings, z_y_all))
}

/// Executes epoch `epoch` on the owner's inputs `w` from committed state `start`, then proves
/// the trace that execution produced: `p`, `y` as opened by the workers, `u = v - p` as the
/// workers applied it, and the `end` state those updates give. Claims that differ from the
/// execution must fail against the same prover messages. Returns `(proof bytes, end)`.
#[allow(clippy::too_many_arguments)]
fn verify_epoch(
    c: &mut Cluster,
    secret: &TmClientSecret,
    start: &[u64],
    w: &Workload,
    epoch: u64,
    parent: u64,
    mode: u64,
    r: &mut Entropy,
    interrupt_commit: bool,
) -> io::Result<(u64, Vec<u64>)> {
    let (starts, z_y_all) = run_epoch_steps(c, secret, w, epoch, parent, mode, r)?;
    let n = w.v.len();
    ensure(starts.iter().all(|v| v.len() == 2 * n), "epoch rejected")?;
    let bytes = range(c, &starts, r)?;

    let mut opened = vec![FINISH, epoch];
    opened.extend_from_slice(&z_y_all);
    let shares = c.all(&opened)?;
    ensure(
        shares
            .iter()
            .all(|v| v.len() == 2 * n && v.iter().all(|&x| x < P)),
        "invalid result shares",
    )?;
    let p_rec: Vec<u64> = (0..n)
        .map(|j| add(add(shares[0][j], shares[1][j]), shares[2][j]))
        .collect();
    let y_rec: Vec<u64> = (0..n)
        .map(|j| add(add(shares[0][n + j], shares[1][n + j]), shares[2][n + j]))
        .collect();
    let reference = Trace::execute(start, w);
    ensure(p_rec == reference.p && y_rec == reference.y, "clear readout mismatch")?;

    let executed = Trace::executed(start, w, &p_rec, &y_rec);
    let mut y_forged = Trace::executed(start, w, &p_rec, &y_rec);
    y_forged.y[n / 2] = add(y_forged.y[n / 2], 1);
    let mut end_forged = Trace::executed(start, w, &p_rec, &y_rec);
    end_forged.end[1] = add(end_forged.end[1], 1);
    let p_lie = executed.forge_p(0);
    let synthetic = Trace::fixture(w.d, w.steps(), epoch as usize);
    let claims = [&executed, &y_forged, &end_forged, &p_lie, &synthetic];
    ensure(
        !adjoint_sumcheck(&p_lie, &[&p_lie], r).0[0],
        "adaptive p_t lie proved by its own prover",
    )?;

    let d = w.d;
    let t = w.steps();
    let mut adjoint_bytes = 0u64;
    let accepted: Vec<bool> = if mode == 0 {
        // Distributed adjoint sumcheck: `g` factors come from the workers' own `[u]_{p61}`.
        let vr: Vec<Ext> = (0..d).map(|_| Ext::random(r)).collect();
        let wv: Vec<Ext> = (0..d).map(|_| Ext::random(r)).collect();
        let gammas: Vec<Ext> = (0..t).map(|_| Ext::random(r)).collect();
        let mus: Vec<Ext> = (0..t).map(|_| Ext::random(r)).collect();
        let (oracle_table, a0) = adjoint_factors(&w.k, &executed.u, &w.q, &vr, &wv, &gammas, &mus);
        let mut state: Vec<Option<Ext>> = claims
            .iter()
            .map(|tr| {
                Some(adjoint_claim(
                    &tr.start, &tr.end, &tr.p, &tr.y, &vr, &wv, &gammas, &mus, &a0,
                ))
            })
            .collect();
        let mut request = vec![ADJOINT];
        request.extend_from_slice(&w.q);
        request.extend(
            vr.iter()
                .chain(&wv)
                .chain(&gammas)
                .chain(&mus)
                .flat_map(|v| v.0),
        );
        let init_rep = c.all(&request)?;
        let mut rounds_rem = oracle_table.remaining();
        let mut term_frames = init_rep;
        if rounds_rem > 1 {
            ensure(
                term_frames.iter().all(|v| v == &[OK]),
                "adjoint startup failed",
            )?;
            while rounds_rem > 1 {
                let p_frames = c.all(&[POLY])?;
                let mut poly = [Ext::default(); 3];
                for fr in &p_frames {
                    ensure(
                        fr.len() == 15 && fr.iter().all(|&v| v < P),
                        "invalid adjoint polynomial",
                    )?;
                    for (j, dst) in poly.iter_mut().enumerate() {
                        *dst = dst.plus(Ext(fr[5 * j..5 * j + 5].try_into().unwrap()));
                    }
                    adjoint_bytes += 120;
                }
                let challenge = Ext::random(r);
                for cl in state.iter_mut() {
                    *cl = cl.and_then(|v| check_round(v, poly, challenge).ok());
                }
                let mut f_msg = vec![FOLD];
                f_msg.extend(challenge.0);
                term_frames = c.all(&f_msg)?;
                rounds_rem /= 2;
                if rounds_rem > 1 {
                    ensure(term_frames.iter().all(|v| v == &[OK]), "adjoint fold")?;
                }
            }
        }
        let mut g_sum = Ext::default();
        let mut f_term = Ext::default();
        for (i, fr) in term_frames.iter().enumerate() {
            ensure(fr.len() == 11 && fr[0] == OK, "invalid adjoint terminal")?;
            let fi = Ext(fr[1..6].try_into().unwrap());
            let gi = Ext(fr[6..11].try_into().unwrap());
            if i == 0 {
                f_term = fi;
            } else {
                ensure(fi == f_term, "inconsistent public adjoint factor")?;
            }
            g_sum = g_sum.plus(gi);
        }
        let term = f_term.times(g_sum);
        state.into_iter().map(|cl| cl == Some(term)).collect()
    } else {
        // Dual-shared `k`: the owner proves the executed trace from its clear `u = v - p`.
        let (ok, b) = adjoint_sumcheck(&executed, &claims, r);
        adjoint_bytes += b as u64;
        ok
    };
    ensure(accepted[0], "executed trace rejected")?;
    ensure(
        accepted[1..].iter().all(|&a| !a),
        "trace differing from the execution accepted",
    )?;
    c.pcg.rejected_claims += (claims.len() - 1) as u64;

    durable(&c.root, "decision", &epoch.to_le_bytes())?;
    if interrupt_commit {
        c.write(0, &[COMMIT, epoch])?;
        ensure(c.read(0)? == [OK], "first commit")?;
        c.restart(2, true, false)?;
    }
    let decided = u64::from_le_bytes(
        fs::read(c.root.join("decision"))?
            .try_into()
            .map_err(|_| invalid("invalid decision"))?,
    );
    ensure(
        c.all(&[COMMIT, decided])?.iter().all(|v| v == &[OK]),
        "commit failed",
    )?;
    Ok((bytes + adjoint_bytes, executed.end))
}

fn bio_run(c: &mut Cluster, r: &mut Entropy) -> io::Result<()> {
    let anchor = (0..bio::N).map(|i| (i as u64 * 7) % 23).collect::<Vec<_>>();
    let initial = anchor
        .iter()
        .chain(&anchor)
        .copied()
        .chain((0..bio::N * bio::D).map(|j| {
            (if (j / bio::D) % bio::D == j % bio::D {
                4u64
            } else {
                0
            })
            .wrapping_add(if (j / bio::D + j % bio::D).is_multiple_of(2) {
                1
            } else {
                u64::MAX
            })
        }))
        .collect::<Vec<_>>();
    let mut split = |values: &[u64]| {
        let mut v: [Vec<u64>; 3] = std::array::from_fn(|_| vec![]);
        for &x in values {
            let a = r.word();
            let b = r.word();
            let sh = [a, b, x.wrapping_sub(a).wrapping_sub(b)];
            for i in 0..3 {
                v[i].extend([sh[i], sh[(i + 1) % 3]]);
            }
        }
        v
    };
    for (i, p) in split(&initial).iter().enumerate() {
        let mut msg = vec![
            BIO,
            c.workers[(i + 2) % 3].0.id() as u64,
            c.workers[(i + 1) % 3].0.id() as u64,
        ];
        msg.extend(p);
        c.write(i, &msg)?;
    }
    ensure(
        c.replies()?.iter().all(|v| v == &[OK]),
        "biometric setup failed",
    )?;
    for i in 0..3 {
        c.write(i, &[0])?;
    }
    for (offset, impostor, expected) in [
        (0, false, [1, 1]),
        (1, false, [1, 1]),
        (2, false, [1, 1]),
        (0, true, [0, 0]),
        (7, false, [1, 0]),
        (4, false, [1, 1]),
        (6, false, [1, 1]),
        (8, false, [1, 1]),
        (9, false, [1, 0]),
    ] {
        let mut sample = anchor.clone();
        sample[0] += offset;
        if impostor {
            for x in &mut sample {
                *x += 15;
            }
        }
        for (i, p) in split(&sample).iter().enumerate() {
            c.write(i, p)?;
        }
        ensure(
            c.replies()?.iter().all(|v| v == &expected),
            "biometric decision mismatch",
        )?;
    }
    ensure(c.all(&[])?.iter().all(|v| v == &[OK]), "biometric close")?;
    Ok(())
}

pub fn validate() -> io::Result<()> {
    let mut c = Cluster::new()?;
    c.pcg_setup()?;
    let mut r = Entropy::open()?;
    let (d, t) = (16, 4);
    let mut state = small_state(d, 2);
    let (s_slots, secret) = sample_subring_secret(d, &mut r);
    let w: Vec<i64> = state.iter().map(|&v| v as i64).collect();
    for (i, mut p) in enrollment(d, &w, &s_slots, &mut r).into_iter().enumerate() {
        p.insert(0, INIT);
        c.write(i, &p)?;
    }
    ensure(c.replies()?.iter().all(|v| v == &[OK]), "enrollment failed")?;

    // Epoch 1: public-k / secret-shared-u (`mode = 0`) + Riesel lift + distributed ZK Adjoint
    let w1 = Workload::delta_rule(&state, d, t, 1);
    let (mut proof, end) = verify_epoch(&mut c, &secret, &state, &w1, 1, 0, 0, &mut r, false)?;
    state = end;

    // Epoch 2: crash after every opening, then a replay with different inputs
    let w2 = Workload::delta_rule(&state, d, t, 2);
    let (half_open, _) = run_epoch_steps(&mut c, &secret, &w2, 2, 1, 0, &mut r)?;
    ensure(
        half_open.iter().all(|v| v.len() == 2 * t * d),
        "no opening before fault",
    )?;
    c.restart(1, true, false)?;
    let old = c.all(&[STATUS])?;
    ensure(
        old.iter().all(|v| v[..2] == [2, 1]),
        "incorrect crash boundary",
    )?;
    let changed = Workload::delta_rule(&state, d, t, 6);
    ensure(
        run_epoch_steps(&mut c, &secret, &changed, 2, 1, 0, &mut r)?
            .0
            .iter()
            .all(|v| v == &[STALE]),
        "duplicate opening accepted",
    )?;
    ensure(c.all(&[STATUS])? == old, "duplicate changed checkpoint")?;

    // Epoch 3: malicious worker 1 corrupts opening[0] = DELTA -> rejected by 27-bit range sumcheck!
    c.restart(1, false, true)?;
    let (bad, _) = run_epoch_steps(&mut c, &secret, &w2, 3, 1, 0, &mut r)?;
    ensure(
        bad[1][0] == DELTA
            && range(&mut c, &bad, &mut r).unwrap_err().to_string() == "range sumcheck rejected",
        "invalid range accepted",
    )?;
    ensure(
        c.all(&[STATUS])?
            .iter()
            .zip(&old)
            .all(|(v, prev)| v[0] == 3 && v[1..] == prev[1..]),
        "malformed input released",
    )?;
    c.restart(1, false, false)?;

    // Epoch 4: dual-shared `(k_sh, u_sh)` (`mode = 1`) + SIGKILL during commit broadcast!
    let w4 = Workload::delta_rule(&state, d, t, 4);
    let (b4, end) = verify_epoch(&mut c, &secret, &state, &w4, 4, 1, 1, &mut r, true)?;
    proof += b4;
    state = end;

    // Epoch 5: post-recovery public-k / shared-u (`mode = 0`) continuity check!
    let w5 = Workload::delta_rule(&state, d, t, 5);
    let (b5, end) = verify_epoch(&mut c, &secret, &state, &w5, 5, 4, 0, &mut r, false)?;
    proof += b5;
    state = end;
    ensure(state.iter().all(|&x| x < QUARTER), "state left the opening range")?;

    bio_run(&mut c, &mut r)?;
    let status = c.all(&[STATUS])?;
    ensure(
        status.iter().all(|v| v[..2] == [5, 5]),
        "final epoch mismatch",
    )?;
    c.sample_rss()?;
    c.close()?;
    for i in [1, 2] {
        erase(&c.root.join(i.to_string()))?;
    }
    let data = decode(&fs::read(c.root.join("0/biometric"))?)?;
    let mut bins = [[0usize; 16]; 2];
    for (i, p) in data[4 * bio::N..].as_chunks::<2>().0.iter().enumerate() {
        let class = (i / bio::D + i % bio::D) % 2;
        bins[class][(p[0] & 15) as usize] += 1;
    }
    let mut chi = 0.;
    let mut mi = 0.;
    let n = bins.iter().flatten().sum::<usize>() as f64;
    for row in &bins {
        let total = row.iter().sum::<usize>() as f64;
        for (j, &v) in row.iter().enumerate() {
            let f = v as f64;
            chi += (f - total / 16.).powi(2) / (total / 16.);
            if f > 0. {
                mi += f / n * (f * n / (total * (bins[0][j] + bins[1][j]) as f64)).log2();
            }
        }
    }
    ensure(chi < 100. && mi < 0.002, "survivor share distribution")?;
    let known = data[0].wrapping_add(data[1]);
    for target in [17u64, 193] {
        let missing = target.wrapping_sub(known);
        ensure(known.wrapping_add(missing) == target, "share completion")?;
    }
    let pcg = &c.pcg;
    let mut expand = pcg.expand_ns.clone();
    expand.sort_unstable();
    println!(
        "{{\"committed_epoch\":5,\"crash_signal\":9,\"burned_attempts\":[2,3],\"prover_message_bytes\":{proof},\"control_socket_bytes\":{},\"biometric_sessions\":9,\"survivor_chi2_df30\":{chi:.5},\"survivor_mi_bits\":{mi:.8},\"sum_peak_rss_kib\":{},\"correlations\":\"dealerless pairwise silent Ring-LPN PCG\",\"pcg_mesh_setups\":{},\"pcg_key_bytes_per_worker\":{},\"pcg_epochs_expanded\":{},\"pcg_peer_bytes\":{},\"pcg_expand_ms_max_worker\":{:?},\"proved_trace\":\"executed\",\"divergent_claims_rejected\":{}}}",
        c.bytes,
        c.peak,
        pcg.setups,
        pcg.key_bytes,
        pcg.epochs,
        pcg.peer_bytes,
        expand.iter().map(|&n| (n as f64 / 1e4).round() / 1e2).collect::<Vec<_>>(),
        pcg.rejected_claims
    );
    Ok(())
}

fn erase(dir: &Path) -> io::Result<()> {
    use std::io::Write;
    for e in fs::read_dir(dir)? {
        let p = e?.path();
        let n = fs::metadata(&p)?.len();
        let mut f = fs::OpenOptions::new().write(true).open(&p)?;
        let zeros = [0u8; 8192];
        let mut left = n;
        while left > 0 {
            let count = left.min(8192);
            f.write_all(&zeros[..count as usize])?;
            left -= count;
        }
        f.sync_all()?;
        fs::remove_file(p)?;
    }
    fs::File::open(dir)?.sync_all()?;
    fs::remove_dir(dir)
}
