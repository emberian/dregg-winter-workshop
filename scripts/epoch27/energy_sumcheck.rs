//! Interactive alternative to the quadratic Gram table, on the same 72
//! head rows as head_certificate.rs. Compile *that* file and pass "fold"
//! after the GGUF. No projected scores enter the terminal verifier.
//! See docs/notes/energy-fold.md. All challenges retire after one use.
use super::{center, dominates, exact, read, score, Row, ABS, K, N};
use std::time::Instant;
const P: u64 = (1 << 61) - 1;
const B: usize = 32;
const GROUPS: usize = N / B;
const NC: usize = 18;
const NP: usize = 1 << NC;
const NT: usize = 7;
const ROUNDS: usize = NC + NT;
const LANES: usize = 3;
const MAX_E: u64 = B as u64 * (2 * ABS as u64) * (2 * ABS as u64);

#[inline(always)]
fn reduce(v: u128) -> u64 {
    // v < 2^122. Fold at 61 bits, then subtract P at most once.
    let t = (v as u64 & P) + ((v >> 61) as u64);
    if t >= P {
        t - P
    } else {
        t
    }
}
#[inline(always)]
fn mul(a: u64, b: u64) -> u64 {
    reduce(a as u128 * b as u128)
}
#[inline(always)]
fn add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P {
        s - P
    } else {
        s
    }
}
#[inline(always)]
fn sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        P + a - b
    }
}
fn signed(x: i64) -> u64 {
    if x >= 0 {
        x as u64
    } else {
        P - (-x) as u64
    }
}
fn coins<const L: usize>(rng: &mut impl std::io::Read) -> [u64; L] {
    std::array::from_fn(|_| loop {
        let v = u64::from_le_bytes(read(rng)) & P;
        if v != P {
            return v;
        }
    })
}
fn tensor(r: &[u64]) -> Vec<u64> {
    let mut v = vec![1; 1 << r.len()];
    for (b, &a) in r.iter().enumerate() {
        for j in 0..1 << b {
            v[j + (1 << b)] = mul(a, v[j]);
        }
    }
    v
}
fn combine(a: &[u64], b: &[u64]) -> Vec<u64> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| mul(x, y)).collect()
}
struct Setup {
    // Beta and alpha may be revealed only after the energies are fixed.
    // r[i] stays private until the two messages at step i are fixed.
    group: [u64; NC - 5],
    row: [u64; NT],
    r: [u64; ROUNDS],
    image: Vec<u64>,
    sum: u64,
}
impl Setup {
    fn new(w: &[i8], order: &[usize], rng: &mut impl std::io::Read) -> Self {
        let group = coins(rng);
        let row = coins(rng);
        let r = coins(rng);
        let b = tensor(&group);
        let u = tensor(&r[..NC]);
        let mut coeff = vec![0; N];
        for (s, &j) in order.iter().enumerate() {
            coeff[j] = mul(b[s / B], u[s]);
        }
        let sum = coeff.iter().copied().fold(0, add);
        // Two limb accumulators avoid modular operations in the hot loop.
        // Per coordinate: 248320*127*2^31 < 2^56. Only the K-entry image
        // and one sum per lane have to survive private preprocessing.
        let image = std::thread::scope(|scope| {
            let jobs: Vec<_> = w
                .chunks_exact(N * K / 4)
                .zip(coeff.chunks_exact(N / 4))
                .map(|(cols, cc)| {
                    scope.spawn(move || {
                        let mut lo = vec![0i64; K];
                        let mut hi = vec![0i64; K];
                        for (col, &a) in cols.chunks_exact(K).zip(cc) {
                            let l = (a & 0x7fffffff) as i64;
                            let h = (a >> 31) as i64;
                            for k in 0..K {
                                let e = col[k] as i64;
                                lo[k] += e * l;
                                hi[k] += e * h;
                            }
                        }
                        lo.iter()
                            .zip(&hi)
                            .map(|(&a, &b)| add(signed(a), mul(signed(b), 1 << 31)))
                            .collect::<Vec<u64>>()
                    })
                })
                .collect();
            let mut out = vec![0; K];
            for j in jobs {
                for (s, v) in out.iter_mut().zip(j.join().unwrap()) {
                    *s = add(*s, v)
                }
            }
            out
        });
        Self {
            group,
            row,
            r,
            image,
            sum,
        }
    }

    // Computes the full terminal value from the fixed high inputs and
    // the private image of W, with no scores or group energies.
    fn terminal(&self, rows: &[Row], centers: &[i64]) -> u64 {
        let time = combine(&tensor(&self.row), &tensor(&self.r[NC..]));
        let mut total = 0;
        for (i, row) in rows.iter().enumerate() {
            let dot = row.x.iter().zip(&self.image).fold(0, |v, (&x, &w)| {
                add(v, mul(signed(x.div_euclid(4) as i64), w))
            });
            total = add(
                total,
                mul(time[i], sub(dot, mul(signed(centers[i]), self.sum))),
            );
        }
        mul(total, total)
    }
}

fn start(e: &[u64], a: &[u64], b: &[u64]) -> Option<u64> {
    if e.len() != 72 * GROUPS || e.iter().any(|&x| x > MAX_E) {
        return None;
    }
    let mut claim = 0;
    for (row, &r) in e.chunks_exact(GROUPS).zip(a) {
        let inner = row
            .iter()
            .zip(b)
            .fold(0, |d, (&v, &y)| add(d, mul(mul(y, y), v)));
        claim = add(claim, mul(mul(r, r), inner));
    }
    Some(claim)
}

fn table(p: &[Vec<i32>], order: &[usize], m: &[i64], a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut v = vec![0; 1 << ROUNDS];
    for (i, col) in p.iter().enumerate() {
        let row = &mut v[i * NP..][..N];
        for (j, &idx) in order.iter().enumerate() {
            row[j] = mul(mul(a[i], b[j / B]), signed(col[idx] as i64 - m[i]));
        }
    }
    v
}

fn polynomial(v: &[u64]) -> [u64; 2] {
    let mut cross = 0;
    let mut right = 0;
    for pair in v.chunks_exact(2) {
        cross = add(cross, mul(pair[0], pair[1]));
        right = add(right, mul(pair[1], pair[1]));
    }
    [cross, right]
}
fn update(claim: u64, [c, h]: [u64; 2], r: u64) -> Option<u64> {
    if c >= P || h >= P {
        return None;
    }
    Some(add(
        add(sub(claim, h), mul(add(r, r), c)),
        mul(mul(r, r), h),
    ))
}
fn fold(v: &mut Vec<u64>, r: u64) {
    let n = v.len() / 2;
    for i in 0..n {
        v[i] = add(v[2 * i], mul(r, v[2 * i + 1]));
    }
    v.truncate(n);
}

#[cfg(test)]
fn inverse(mut x: u64) -> u64 {
    assert!(x > 0);
    let mut z = 1;
    let mut n = P - 2;
    while n != 0 {
        if n & 1 == 1 {
            z = mul(z, x);
        }
        x = mul(x, x);
        n >>= 1;
    }
    z
}

type Error = Box<dyn std::error::Error>;
use std::io::{BufReader, BufWriter, Read, Write};
fn energies(p: &[Vec<i32>], order: &[usize], m: &[i64]) -> Vec<u64> {
    assert_eq!((p.len(), order.len(), m.len()), (72, N, 72));
    let mut e = vec![0; 72 * GROUPS];
    for (i, col) in p.iter().enumerate() {
        for (s, &j) in order.iter().enumerate() {
            assert!(i64::from(col[j]).abs() <= ABS);
            e[GROUPS * i + s / B] += (i64::from(col[j]) - m[i]).pow(2) as u64;
        }
    }
    e
}
pub(super) fn export(
    rows: &[Row],
    p: &[Vec<i32>],
    order: &[usize],
    sum: &[i32],
) -> Result<(), Error> {
    let m: Vec<_> = rows.iter().map(|r| center(r, sum)).collect();
    let e = energies(p, order, &m);
    fn put<const D: usize>(name: &str, xs: impl Iterator<Item = [u8; D]>) -> std::io::Result<()> {
        let mut f = BufWriter::new(std::fs::File::create_new(name)?);
        for v in xs {
            f.write_all(&v)?
        }
        f.flush()
    }
    put("m.i64", m.iter().map(|x| x.to_le_bytes()))?;
    put("E32.u64", e.iter().map(|x| x.to_le_bytes()))?;
    put("order.u32", order.iter().map(|&x| (x as u32).to_le_bytes()))?;
    put("p.i32", p.iter().flatten().map(|x| x.to_le_bytes()))?;
    put(
        "h.i8",
        rows.iter()
            .flat_map(|r| r.x.iter().map(|x| [(x.div_euclid(4)) as u8])),
    )?;
    Ok(())
}
fn receive(r: &mut impl Read) -> u64 {
    u64::from_le_bytes(read(r))
}
fn send(w: &mut impl Write, x: u64) {
    w.write_all(&x.to_le_bytes()).unwrap()
}

// Separate child sees the provider score fixture and released coins only.
// This benchmark measures a protocol order, not hostile process isolation.
pub(super) fn prove() -> Result<(), Error> {
    let mut rx = BufReader::new(std::io::stdin());
    let mut tx = BufWriter::new(std::io::stdout());
    let file = |s: &str| std::fs::File::open(s).map(BufReader::new);
    let mut f = file("p.i32")?;
    let p: Vec<Vec<_>> = (0..72)
        .map(|_| (0..N).map(|_| i32::from_le_bytes(read(&mut f))).collect())
        .collect();
    let mut f = file("m.i64")?;
    let m: Vec<_> = (0..72).map(|_| i64::from_le_bytes(read(&mut f))).collect();
    let mut f = file("order.u32")?;
    let order: Vec<_> = (0..N)
        .map(|_| u32::from_le_bytes(read(&mut f)) as usize)
        .collect();
    let start = Instant::now();
    let mut e = energies(&p, &order, &m);
    if std::env::args().nth(2).as_deref() == Some("tamper") {
        let i = (0..GROUPS).max_by_key(|&i| e[i]).unwrap();
        let j = (i + 1) % GROUPS;
        assert!(e[i] > 0);
        e[j] += e[i];
        e[i] = 0;
        assert!(e[j] <= MAX_E);
    }
    let energy_ms = start.elapsed().as_secs_f64() * 1e3;
    for &v in &e {
        send(&mut tx, v)
    }
    tx.flush()?;
    let mut time = 0.;
    let mut v = Vec::new();
    for _ in 0..LANES {
        let row: [_; NT] = std::array::from_fn(|_| receive(&mut rx));
        let group: [_; NC - 5] = std::array::from_fn(|_| receive(&mut rx));
        let start = Instant::now();
        v.push(table(&p, &order, &m, &tensor(&row), &tensor(&group)));
        time += start.elapsed().as_secs_f64() * 1e3;
    }
    for _ in 0..ROUNDS {
        let start = Instant::now();
        for a in &v {
            for x in polynomial(a) {
                send(&mut tx, x)
            }
        }
        time += start.elapsed().as_secs_f64() * 1e3;
        tx.flush()?;
        let challenges: [_; LANES] = std::array::from_fn(|_| receive(&mut rx));
        let start = Instant::now();
        for (a, r) in v.iter_mut().zip(challenges) {
            fold(a, r);
        }
        time += start.elapsed().as_secs_f64() * 1e3;
    }
    eprintln!("energy_ms={energy_ms:.3} prover_ms={time:.3}");
    Ok(())
}

pub(super) fn run(
    rows: &[Row],
    w: &[i8],
    order: &[usize],
    sum: &[i32],
    scales: &[f32],
    corr: &[i64],
    rng: &mut impl Read,
    tamper: bool,
) -> Result<(), Error> {
    use std::process::{Command, Stdio};
    assert_eq!(rows.len(), 72);
    assert_eq!(w.len(), K * N);
    assert!(rows.iter().all(|r| r.scale.is_finite()
        && r.scale >= 0.
        && r.x.iter().all(|x| (-511..=511).contains(x))));
    let prep = Instant::now();
    let keys: Vec<_> = (0..LANES).map(|_| Setup::new(w, order, rng)).collect();
    let setup_ms = prep.elapsed().as_secs_f64() * 1e3;
    let mut child = Command::new(std::env::current_exe()?)
        .args(["--prove-energy", if tamper { "tamper" } else { "honest" }])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut rx = BufReader::new(child.stdout.take().unwrap());
    let mut tx = BufWriter::new(child.stdin.take().unwrap());
    let start_wall = Instant::now();
    // Freeze the complete statement before exposing any of the three
    // independent sets of initial tensor weights.
    let e: Vec<_> = (0..72 * GROUPS).map(|_| receive(&mut rx)).collect();
    let t = Instant::now();
    let m: Vec<_> = rows.iter().map(|r| center(r, sum)).collect();
    assert!(m.iter().all(|&a| a.abs() <= ABS));
    let mut claim = [0; LANES];
    let mut terminal = [0; LANES];
    for (l, key) in keys.iter().enumerate() {
        claim[l] = start(&e, &tensor(&key.row), &tensor(&key.group)).ok_or("malformed energy")?;
        terminal[l] = key.terminal(rows, &m);
    }
    let mut verify_ms = t.elapsed().as_secs_f64() * 1e3;
    for key in &keys {
        for &x in key.row.iter().chain(&key.group) {
            send(&mut tx, x)
        }
    }
    tx.flush()?;
    for round in 0..ROUNDS {
        // Read *every* lane's coefficients before disclosing this round.
        let msgs: [[u64; 2]; LANES] = std::array::from_fn(|_| [receive(&mut rx), receive(&mut rx)]);
        let t = Instant::now();
        for (l, key) in keys.iter().enumerate() {
            claim[l] = update(claim[l], msgs[l], key.r[round]).ok_or("non-canonical proof")?;
        }
        verify_ms += t.elapsed().as_secs_f64() * 1e3;
        for key in &keys {
            send(&mut tx, key.r[round])
        }
        tx.flush()?;
    }
    drop(tx);
    assert_eq!(rx.read(&mut [0])?, 0);
    assert!(child.wait()?.success());
    let wall = start_wall.elapsed().as_secs_f64() * 1e3;
    if claim != terminal {
        return Err("energy proof rejected".into());
    }
    let mut counts = Vec::new();
    let t = Instant::now();
    for (i, row) in rows.iter().enumerate() {
        let winner = row.c;
        let best = exact(row, scales, w, winner);
        assert!(best.is_finite());
        let mut opened = 1;
        for (s, &j) in order.iter().enumerate() {
            if j == winner {
                continue;
            }
            let upper = score(
                row,
                scales,
                j,
                4 * (m[i] + e[i * GROUPS + s / B].isqrt() as i64) + corr[j],
            );
            if dominates(upper, j, best, winner) {
                let v = exact(row, scales, w, j);
                if !v.is_finite() || dominates(v, j, best, winner) {
                    return Err("wrong winner".into());
                }
                opened += 1;
            }
        }
        counts.push(opened);
    }
    let decision_ms = t.elapsed().as_secs_f64() * 1e3;
    println!("setup_ms={setup_ms:.3} verify_ms={verify_ms:.3} decision_ms={decision_ms:.3} pipe_wall_ms={wall:.3}");
    println!("openings={counts:?}");
    println!("PASS groups={} words={} rounds={ROUNDS} lanes={LANES} energy_bytes={} additional_prover_bytes={} verifier_bytes={} private_setup_bytes={}",
        GROUPS,72*N,e.len()*8,LANES*ROUNDS*16,LANES*(ROUNDS+ROUNDS-5)*8,LANES*(K+1+ROUNDS+ROUNDS-5)*8);
    Ok(())
}

#[test]
fn last_challenge_must_be_late() {
    // A false prior claim does not prevent satisfying the last equation
    // if its point is leaked. Both endpoints are bound in the real order.
    for r in [0, 1, 2, 99, P - 1] {
        let claim = 7;
        let terminal = 121;
        let want = sub(terminal, claim);
        let fake = if r == 0 {
            [0, sub(0, want)]
        } else {
            [mul(want, inverse(add(r, r))), 0]
        };
        assert_eq!(update(claim, fake, r), Some(terminal));
    }
    assert!(update(1, [P, 0], 1).is_none());
    assert!(start(&[u64::MAX], &[1], &[1]).is_none());
}
