// q = 2^27 * p61 in its two CRT coordinates. Multiplication never needs a 176-bit temporary.
use crate::*;
use std::fs;
use std::io;
use std::os::unix::net::UnixStream;
use std::path::Path;

#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Q(pub u64, pub u64);
impl Q {
    pub fn small(x: i64) -> Self {
        Self(x as u64 & LOW, x.rem_euclid(P as i64) as u64)
    }
    pub fn rand(r: &mut Entropy) -> Self {
        Self(r.word() & LOW, r.field())
    }
    pub fn plus(self, b: Self) -> Self {
        Self((self.0 + b.0) & LOW, add(self.1, b.1))
    }
    pub fn minus(self, b: Self) -> Self {
        Self(self.0.wrapping_sub(b.0) & LOW, sub(self.1, b.1))
    }
    pub fn times(self, b: Self) -> Self {
        Self(self.0.wrapping_mul(b.0) & LOW, mul(self.1, b.1))
    }
    pub fn words(self) -> [u64; 2] {
        [self.0, self.1]
    }
}
pub fn negacyclic(a: &[Q], b: &[Q]) -> Vec<Q> {
    assert_eq!(a.len(), b.len());
    let n = a.len();
    let mut out = vec![Q::default(); n];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            let k = i + j;
            let v = x.times(y);
            if k < n {
                out[k] = out[k].plus(v)
            } else {
                out[k - n] = out[k - n].minus(v)
            }
        }
    }
    out
}
pub fn connector(secret: &[Q], query: &[i64], rng: &mut Entropy) -> (Vec<Q>, Vec<Q>) {
    let n = secret.len();
    let conjugate = (0..n)
        .map(|i| {
            if i == 0 {
                secret[0]
            } else {
                Q::default().minus(secret[n - i])
            }
        })
        .collect::<Vec<_>>();
    let a = (0..n).map(|_| Q::rand(rng)).collect::<Vec<_>>();
    let sa = negacyclic(&conjugate, &a);
    let b = (0..n)
        .map(|i| {
            let noise = (rng.word() & 1) as i64 - (rng.word() & 1) as i64;
            Q::small(DELTA as i64 * query[i] + noise).minus(sa[i])
        })
        .collect();
    (b, a)
}
pub fn contract(state: &[Q], b: &[Q], a: &[Q]) -> Vec<Q> {
    let d = b.len();
    state
        .chunks_exact(2 * d)
        .map(|row| {
            row[..d]
                .iter()
                .zip(b)
                .chain(row[d..].iter().zip(a))
                .fold(Q::default(), |s, (&x, &y)| s.plus(x.times(y)))
        })
        .collect()
}
pub fn correlations(rng: &mut Entropy, n: usize) -> [Vec<u64>; 3] {
    let mut out = std::array::from_fn(|_| Vec::with_capacity(3 * n));
    for _ in 0..n {
        let r = rng.word() & (HALF - 1);
        let b = rng.word() & 1;
        let pad = r + (HALF * b);
        let a0 = rng.word() & LOW;
        let a1 = rng.word() & LOW;
        let low = [a0, a1, pad.wrapping_sub(a0 + a1) & LOW];
        let rs = rng.shares(r);
        let bs = rng.shares(b);
        for i in 0..3 {
            out[i].extend([low[i], rs[i], bs[i]]);
        }
    }
    out
}

fn masked(x: &[Q], pads: &[u64]) -> Vec<u64> {
    x.iter()
        .zip(pads.chunks_exact(3))
        .map(|(v, c)| (v.0 + c[0]) & LOW)
        .collect()
}
fn extract(id: usize, x: &[Q], pads: &[u64], opened: &[u64], inv: u64) -> Vec<u64> {
    let public = u64::from(id == 0);
    x.iter()
        .zip(pads.chunks_exact(3))
        .zip(opened)
        .map(|((v, c), &z)| {
            let bit = if z & HALF == 0 {
                c[2]
            } else {
                sub(public, c[2])
            };
            let noise = sub(add(public * (z & (HALF - 1)), mul(HALF, bit)), c[1]);
            mul(sub(v.1, noise), inv)
        })
        .collect()
}
pub const INIT: u64 = 1;
pub const BEGIN: u64 = 2;
pub const FINISH: u64 = 3;
pub const COMMIT: u64 = 4;
pub const STATUS: u64 = 5;
pub const STOP: u64 = 6;
pub const BIO: u64 = 7;
pub const POLY: u64 = 8;
pub const FOLD: u64 = 9;
pub const STALE: u64 = 10;
pub const OK: u64 = 0;

fn read_q(words: &[u64]) -> io::Result<Vec<Q>> {
    ensure(words.len().is_multiple_of(2), "partial CRT word")?;
    words
        .chunks_exact(2)
        .map(|p| {
            ensure(p[0] < DELTA && p[1] < P, "invalid CRT residue")?;
            Ok(Q(p[0], p[1]))
        })
        .collect()
}
// The high-water mark is independent of the committed snapshot. A validated
// prepared snapshot survives a worker restart during the commit broadcast.
pub fn serve(id: usize, dir: &Path, mut ctrl: UnixStream, malicious_range: bool) -> io::Result<()> {
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("lock"))?;
    lock.try_lock().map_err(io::Error::other)?;
    let path = dir.join("checkpoint");
    let load = || -> io::Result<(u64, Vec<u64>, Vec<Q>)> {
        let v = decode(&fs::read(&path)?)?;
        ensure(
            v.len() >= 2 && v[1] <= v.len() as u64 - 2,
            "invalid checkpoint",
        )?;
        let cut = 2 + v[1] as usize;
        Ok((v[0], v[2..cut].to_vec(), read_q(&v[cut..])?))
    };
    let (mut base, mut previous, mut state) = if path.exists() {
        load()?
    } else {
        (0, vec![], vec![])
    };
    let mut high = if dir.join("spent").exists() {
        u64::from_le_bytes(
            fs::read(dir.join("spent"))?
                .try_into()
                .map_err(|_| invalid("torn latch"))?,
        )
    } else {
        0
    };
    ensure(high >= base, "lost epoch latch")?;
    let mut rank_vectors = None;
    let mut half = None;
    let mut range = None;
    let inv = pow(DELTA, P - 2);
    loop {
        let req = recv(&mut ctrl)?;
        let (&op, p) = req
            .split_first()
            .ok_or_else(|| invalid("missing command"))?;
        let response = match op {
            INIT => {
                ensure(!path.exists() && high == 0, "existing enrollment")?;
                state = read_q(p)?;
                ensure(!state.is_empty(), "empty enrollment")?;
                let mut record = vec![0, 0];
                record.extend(p);
                durable(dir, "checkpoint", &encode(&record))?;
                vec![OK]
            }
            STATUS => {
                let mut v = vec![high, base];
                v.extend(&previous);
                v
            }
            BEGIN => {
                ensure(p.len() >= 4, "short begin")?;
                let (epoch, parent, d, t) = (p[0], p[1], p[2] as usize, p[3] as usize);
                if epoch <= high || parent != base {
                    vec![STALE]
                } else {
                    ensure(
                        (1..=1024).contains(&d)
                            && (1..=1024).contains(&t)
                            && state.len() == d + 2 * d * d
                            && p.len() == 4 + 9 * d * t,
                        "invalid crossing shape",
                    )?;
                    high = epoch;
                    durable(dir, "spent", &high.to_le_bytes())?;
                    let mut next = state.clone();
                    let (mut keys, mut updates) = (vec![], vec![]);
                    let mut values = Vec::with_capacity(t * d);
                    let mut pads = Vec::with_capacity(3 * t * d);
                    let mut opening = Vec::with_capacity(t * d);
                    for step in p[4..].chunks_exact(9 * d) {
                        let ct = read_q(&step[..4 * d])?;
                        let (corr, rank) = step[4 * d..].split_at(3 * d);
                        let (k, u) = rank.split_at(d);
                        keys.extend_from_slice(k);
                        updates.extend_from_slice(u);
                        ensure(
                            k.iter().chain(u).all(|&x| x < 256)
                                && corr
                                    .chunks_exact(3)
                                    .all(|v| v[0] < DELTA && v[1] < P && v[2] < P),
                            "invalid step",
                        )?;
                        let key = k.iter().map(|&x| Q::small(x as i64)).collect::<Vec<_>>();
                        let sk = negacyclic(&next[..d], &key);
                        for (i, row) in next[d..].chunks_exact_mut(2 * d).enumerate() {
                            let v = Q::small(u[i] as i64);
                            for j in 0..d {
                                if id == 0 {
                                    row[j] = row[j].plus(v.times(key[j]));
                                }
                                row[d + j] = row[d + j].plus(v.times(sk[j]));
                            }
                        }
                        let mut x = contract(&next[d..], &ct[..d], &ct[d..]);
                        if id == 0 {
                            for v in &mut x {
                                *v = v.plus(Q::small((HALF / 2) as i64));
                            }
                        }
                        opening.extend(masked(&x, corr));
                        values.extend(x);
                        pads.extend_from_slice(corr);
                    }
                    if malicious_range {
                        opening[0] = DELTA;
                    }
                    range = Some(epoch::ProductSum::range(&opening));
                    half = Some((values, pads, next));
                    rank_vectors = Some((d, t, keys, updates));
                    opening
                }
            }
            POLY => {
                let table = range.as_ref().ok_or_else(|| invalid("no range instance"))?;
                ensure(table.remaining() > 1, "spent polynomial")?;
                table.polynomial().into_iter().flat_map(|e| e.0).collect()
            }
            FOLD => {
                let table = range.as_mut().ok_or_else(|| invalid("no range instance"))?;
                ensure(
                    p.len() == 5 && p.iter().all(|&x| x < P) && table.remaining() > 1,
                    "invalid challenge",
                )?;
                table.fold(epoch::Ext(p.try_into().unwrap()));
                vec![OK]
            }
            FINISH => {
                ensure(
                    p.first() == Some(&high) && range.as_ref().is_some_and(|t| t.remaining() == 1),
                    "incomplete opening",
                )?;
                let (x, corr, next) = half.take().ok_or_else(|| invalid("spent opening"))?;
                ensure(
                    p.len() == x.len() + 1 && p[1..].iter().all(|&v| v < DELTA),
                    "noncanonical opening",
                )?;
                let y = extract(id, &x, &corr, &p[1..], inv);
                let mut record = vec![high, y.len() as u64];
                record.extend(&y);
                record.extend(next.into_iter().flat_map(Q::words));
                durable(dir, "prepared", &encode(&record))?;
                range = None;
                y
            }
            ADJOINT => {
                let (d, t, keys, updates) = rank_vectors
                    .take()
                    .ok_or_else(|| invalid("missing rank updates"))?;
                ensure(
                    half.is_none()
                        && p.len() == d * t + 5 * (2 * d + t)
                        && p.iter().all(|&v| v < P),
                    "invalid adjoint challenge",
                )?;
                let (q, words) = p.split_at(d * t);
                let exts = words
                    .chunks_exact(5)
                    .map(|v| epoch::Ext(v.try_into().unwrap()))
                    .collect::<Vec<_>>();
                range = Some(
                    epoch::adjoint_factors(
                        &keys,
                        &updates,
                        q,
                        &exts[..d],
                        &exts[d..2 * d],
                        &exts[2 * d..],
                    )
                    .0,
                );
                vec![OK]
            }
            COMMIT => {
                ensure(p == [high] && high != 0, "wrong commit epoch")?;
                if base != high {
                    let prepared = dir.join("prepared");
                    let mut f = File::open(&prepared)?;
                    let mut tag = [0; 8];
                    f.read_exact(&mut tag)?;
                    ensure(tag == high.to_le_bytes(), "wrong prepared epoch")?;
                    fs::rename(prepared, &path)?;
                    File::open(dir)?.sync_all()?;
                    (base, previous, state) = load()?;
                }
                vec![OK]
            }
            NETWORK => {
                network(id, dir, &mut ctrl, p)?;
                vec![OK]
            }
            BIO => {
                crate::biometric::worker(id, dir, &mut ctrl, p)?;
                vec![OK]
            }
            STOP => {
                send(&mut ctrl, &[OK])?;
                return Ok(());
            }
            _ => return Err(invalid("unknown command")),
        };
        send(&mut ctrl, &response)?;
    }
}

// Independent socket sessions share a bounded head-computation pool inside
// this worker. Waiting for one client to return an opening never holds a core.
pub const NETWORK: u64 = 11;
pub const ADJOINT: u64 = 12;
fn network(id: usize, dir: &Path, c: &mut UnixStream, p: &[u64]) -> io::Result<()> {
    use std::os::unix::net::UnixListener;
    use std::sync::{mpsc, Arc, Mutex};
    ensure(p.len() >= 4, "network setup")?;
    let (d, h, threads, b) = (p[0] as usize, p[1] as usize, p[2] as usize, p[3] as usize);
    ensure(
        (1..=512).contains(&d)
            && (1..=64).contains(&h)
            && (1..=22).contains(&threads)
            && (1..=32).contains(&b)
            && p.len() == 4 + 4 * h * d * d,
        "network geometry",
    )?;
    let state = read_q(&p[4..])?;
    let controller = isolation::peer(c)?;
    let addr = dir.join("network");
    let listen = UnixListener::bind(&addr)?;
    send(c, &[OK])?;
    type Job = (usize, Arc<Vec<Q>>, mpsc::Sender<(usize, Vec<Q>)>);
    let (queue, jobs) = mpsc::channel::<Job>();
    let jobs = Mutex::new(jobs);
    std::thread::scope(|scope| -> io::Result<()> {
        for _ in 0..threads {
            scope.spawn(|| loop {
                let task = jobs.lock().unwrap().recv();
                let Ok((head, ct, reply)) = task else { break };
                let row = &state[head * 2 * d * d..(head + 1) * 2 * d * d];
                let start = head * 2 * d;
                let out = contract(row, &ct[start..start + d], &ct[start + d..start + 2 * d]);
                let _ = reply.send((head, out));
            });
        }
        let mut clients = Vec::with_capacity(b);
        for slot in 0..b {
            let (mut sock, _) = listen.accept()?;
            ensure(
                isolation::peer(&sock)? == controller,
                "network peer identity",
            )?;
            let q = queue.clone();
            clients.push(scope.spawn(move || -> io::Result<()> {
                let prep = recv(&mut sock)?;
                let stride = 3 * h * d;
                ensure(
                    !prep.is_empty()
                        && prep.len().is_multiple_of(stride)
                        && prep
                            .chunks_exact(3)
                            .all(|p| p[0] < DELTA && p[1] < P && p[2] < P),
                    "invalid masks",
                )?;
                let latch = format!("network-{slot}");
                let base = if dir.join(&latch).exists() {
                    u64::from_le_bytes(
                        fs::read(dir.join(&latch))?
                            .try_into()
                            .map_err(|_| invalid("torn network latch"))?,
                    )
                } else {
                    0
                };
                send(&mut sock, &[base])?;
                let inv = pow(DELTA, P - 2);
                for (round, pads) in prep.chunks_exact(stride).enumerate() {
                    let request = recv(&mut sock)?;
                    let epoch = base
                        .checked_add(1 + round as u64)
                        .ok_or_else(|| invalid("spent epoch space"))?;
                    ensure(
                        request.len() == 1 + 4 * h * d && request[0] == epoch,
                        "unexpected network request",
                    )?;
                    let ct = Arc::new(read_q(&request[1..])?);
                    let (tx, rx) = mpsc::channel();
                    for j in 0..h {
                        q.send((j, ct.clone(), tx.clone()))
                            .map_err(io::Error::other)?;
                    }
                    drop(tx);
                    let mut x = vec![Q::default(); h * d];
                    for (j, head) in rx {
                        x[j * d..(j + 1) * d].copy_from_slice(&head);
                    }
                    if id == 0 {
                        for v in &mut x {
                            *v = v.plus(Q::small((HALF / 2) as i64));
                        }
                    }
                    durable(dir, &latch, &epoch.to_le_bytes())?;
                    send(&mut sock, &masked(&x, pads))?;
                    let opened = recv(&mut sock)?;
                    ensure(
                        opened.len() == h * d && opened.iter().all(|&v| v < DELTA),
                        "invalid batch opening",
                    )?;
                    send(&mut sock, &extract(id, &x, pads, &opened, inv))?;
                }
                Ok(())
            }));
        }
        drop(queue);
        for task in clients {
            task.join().unwrap()?;
        }
        Ok(())
    })?;
    fs::remove_file(addr)
}
