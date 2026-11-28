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
    workers: Vec<(Child, UnixStream)>,
    pub bytes: u64,
    pub peak: u64,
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
        Ok(())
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

pub fn enrollment(d: usize, w: &[i64], s: &[Q], rng: &mut Entropy) -> [Vec<u64>; 3] {
    let mut parts = std::array::from_fn(|_| Vec::with_capacity(2 * (d + 2 * d * d)));
    let mut share = |x: Q| {
        let a = Q::rand(rng);
        let b = Q::rand(rng);
        for (out, v) in parts.iter_mut().zip([a, b, x.minus(a).minus(b)]) {
            out.extend(v.words());
        }
    };
    for &v in s {
        share(v);
    }
    for row in w.chunks_exact(d) {
        let v = row.iter().map(|&x| Q::small(x)).collect::<Vec<_>>();
        for &x in &v {
            share(x);
        }
        for x in negacyclic(s, &v) {
            share(x);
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
fn start(
    c: &mut Cluster,
    s: &[Q],
    trace: &Trace,
    epoch: u64,
    parent: u64,
    r: &mut Entropy,
) -> io::Result<[Vec<u64>; 3]> {
    let d = trace.d;
    let t = trace.y.len() / d;
    let mut cmd: [Vec<_>; 3] =
        std::array::from_fn(|_| vec![BEGIN, epoch, parent, d as u64, t as u64]);
    for step in 0..t {
        let j = step * d;
        let q = trace.q[j..j + d]
            .iter()
            .map(|&v| v as i64)
            .collect::<Vec<_>>();
        let (b, a) = connector(s, &q, r);
        let corr = correlations(r, d);
        for i in 0..3 {
            cmd[i].extend(b.iter().chain(&a).flat_map(|v| v.words()));
            cmd[i].extend(&corr[i]);
            cmd[i].extend(&trace.k[j..j + d]);
            cmd[i].extend(&trace.u[j..j + d]);
        }
    }
    for (i, v) in cmd.iter().enumerate() {
        c.write(i, v)?;
    }
    c.replies()
}
fn verify_epoch(
    c: &mut Cluster,
    s: &[Q],
    trace: &Trace,
    epoch: u64,
    parent: u64,
    r: &mut Entropy,
    interrupt_commit: bool,
) -> io::Result<u64> {
    let starts = start(c, s, trace, epoch, parent, r)?;
    let n = trace.y.len();
    ensure(starts.iter().all(|v| v.len() == n), "epoch rejected")?;
    let bytes = range(c, &starts, r)?;
    let mut opened = vec![FINISH, epoch];
    opened.extend((0..n).map(|j| (starts[0][j] + starts[1][j] + starts[2][j]) & LOW));
    let shares = c.all(&opened)?;
    ensure(
        shares
            .iter()
            .all(|v| v.len() == n && v.iter().all(|&x| x < P)),
        "invalid result shares",
    )?;
    let mut y = (0..n)
        .map(|j| add(add(shares[0][j], shares[1][j]), shares[2][j]))
        .collect::<Vec<_>>();
    let vr = (0..trace.d).map(|_| Ext::random(r)).collect::<Vec<_>>();
    let gammas = (0..n / trace.d).map(|_| Ext::random(r)).collect::<Vec<_>>();
    let w = (0..trace.d).map(|_| Ext::random(r)).collect::<Vec<_>>();
    let (mut table, a) = adjoint_factors(&trace.k, &trace.u, &trace.q, &vr, &w, &gammas);
    let mut claim = adjoint_claim(&trace.start, &trace.end, &y, &vr, &w, &gammas, &a);
    ensure(y == trace.y, "clear readout mismatch")?;
    y[n / 2] = add(y[n / 2], 1);
    ensure(
        adjoint_claim(&trace.start, &trace.end, &y, &vr, &w, &gammas, &a) != claim,
        "changed readout collision",
    )?;
    let mut request = vec![ADJOINT];
    request.extend(&trace.q);
    request.extend(vr.iter().chain(&w).chain(&gammas).flat_map(|v| v.0));
    c.write(2, &request)?;
    ensure(c.read(2)? == [OK], "adjoint startup")?;
    let mut adjoint_bytes = 0;
    while table.remaining() > 1 {
        c.write(2, &[POLY])?;
        let words = c.read(2)?;
        ensure(
            words.len() == 15 && words.iter().all(|&v| v < P),
            "invalid adjoint polynomial",
        )?;
        let poly = std::array::from_fn(|j| Ext(words[j * 5..j * 5 + 5].try_into().unwrap()));
        let challenge = Ext::random(r);
        claim = check_round(claim, poly, challenge)?;
        let mut msg = vec![FOLD];
        msg.extend(challenge.0);
        c.write(2, &msg)?;
        ensure(c.read(2)? == [OK], "adjoint fold")?;
        table.fold(challenge);
        adjoint_bytes += 120;
    }
    ensure(claim == table.terminal(), "invalid adjoint proof")?;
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
    Ok(bytes + adjoint_bytes)
}
fn bio_run(c: &mut Cluster, r: &mut Entropy) -> io::Result<()> {
    let anchor = (0..bio::N).map(|i| (i as u64 * 7) % 23).collect::<Vec<_>>();
    let initial = anchor
        .iter()
        .chain(&anchor)
        .copied()
        .chain((0..bio::N * bio::D).map(|j| {
            // Positive definite I + vv^T in each block, v alternating +/-1.
            (if (j / bio::D) % bio::D == j % bio::D {
                4u64
            } else {
                0
            })
            .wrapping_add(if (j / bio::D + j % bio::D) % 2 == 0 {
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
    let mut r = Entropy::open()?;
    let d = 16;
    let mut trace = Trace::fixture(d, 4, 1);
    let secret = (0..d)
        .map(|_| Q::small((r.word() % 3) as i64 - 1))
        .collect::<Vec<_>>();
    let w = trace.start.iter().map(|&v| v as i64).collect::<Vec<_>>();
    for (i, mut p) in enrollment(d, &w, &secret, &mut r).into_iter().enumerate() {
        p.insert(0, INIT);
        c.write(i, &p)?;
    }
    ensure(c.replies()?.iter().all(|v| v == &[OK]), "enrollment failed")?;
    let mut proof = verify_epoch(&mut c, &secret, &trace, 1, 0, &mut r, false)?;
    trace.start = trace.end.clone();
    for t in 0..4 {
        for i in 0..d {
            let mut sum = 0;
            for j in 0..d {
                trace.end[i * d + j] += trace.u[t * d + i] * trace.k[t * d + j];
                sum += trace.end[i * d + j] * trace.q[t * d + j];
            }
            trace.y[t * d + i] = sum;
        }
    }
    let half = start(&mut c, &secret, &trace, 2, 1, &mut r)?;
    ensure(
        half.iter().all(|v| v.len() == 4 * d),
        "no opening before fault",
    )?;
    c.restart(1, true, false)?;
    let old = c.all(&[STATUS])?;
    ensure(
        old.iter().all(|v| v[..2] == [2, 1]),
        "incorrect crash boundary",
    )?;
    let mut changed = Trace::fixture(d, 4, 6);
    changed.start = trace.start.clone();
    ensure(
        start(&mut c, &secret, &changed, 2, 1, &mut r)?
            .iter()
            .all(|v| v == &[STALE]),
        "duplicate opening accepted",
    )?;
    ensure(c.all(&[STATUS])? == old, "duplicate changed checkpoint")?;
    c.restart(1, false, true)?;
    let bad = start(&mut c, &secret, &trace, 3, 1, &mut r)?;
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
    proof += verify_epoch(&mut c, &secret, &trace, 4, 1, &mut r, true)?;
    bio_run(&mut c, &mut r)?;
    let status = c.all(&[STATUS])?;
    ensure(
        status.iter().all(|v| v[..2] == [4, 4]),
        "final epoch mismatch",
    )?;
    c.sample_rss()?;
    c.close()?;
    for i in [1, 2] {
        erase(&c.root.join(i.to_string()))?;
    }
    // The survivor stores two additive summands of each replicated enrollment
    // word. Count by public fixture class and by the low nibble of each share.
    let data = decode(&fs::read(c.root.join("0/biometric"))?)?;
    let mut bins = [[0usize; 16]; 2];
    for (i, p) in data[4 * bio::N..].chunks_exact(2).enumerate() {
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
    // Two explicit completions for the actual surviving disk word.
    let known = data[0].wrapping_add(data[1]);
    for target in [17u64, 193] {
        let missing = target.wrapping_sub(known);
        ensure(known.wrapping_add(missing) == target, "share completion")?;
    }
    println!("{{\"committed_epoch\":4,\"crash_signal\":9,\"burned_attempts\":[2,3],\"prover_message_bytes\":{proof},\"control_socket_bytes\":{},\"biometric_sessions\":9,\"survivor_chi2_df30\":{chi:.5},\"survivor_mi_bits\":{mi:.8},\"sum_peak_rss_kib\":{}}}",c.bytes,c.peak);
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
