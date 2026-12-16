// Two offline suppliers plus one online worker. Simulated roles on one host.
// Each packet must be confidential, authentic and allocated at most once.
// Privacy requires an honest supplier independent of the online worker.
include!("weights.rs");
mod kernel;
include!("io.rs");
use dark_pouw::xof::{ds, from_os_rng, Ts};
use std::collections::VecDeque;
const P: u64 = (1 << 31) - 1;
const CHECKS: usize = 4;
struct Packet {
    seed: [u8; 32],
    correction: Vec<u32>,
}
struct Pad {
    x: Vec<u32>,
    y: Vec<u32>,
}
struct Check {
    rho: Vec<[u32; CHECKS]>,
    u: Vec<[u32; CHECKS]>,
}
fn expand(seed: &[u8; 32], matrix: usize, slot: usize, supplier: usize, k: usize) -> Vec<u32> {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(b"epoch27/pad/v1")
        .absorb(seed)
        .absorb_u64(matrix as u64)
        .absorb_u64(slot as u64)
        .absorb_u64(supplier as u64);
    let mut st = h.reader();
    (0..k).map(|_| st.next_below(P) as u32).collect()
}
fn worker(w: &Matrix, x: &[u32]) -> Vec<u32> {
    w.scan::<4>(&x.iter().map(|&v| v as u64).collect::<Vec<_>>(), P)
        .into_iter()
        .map(|a| a as u32)
        .collect()
}
fn supply(w: &Matrix, i: usize, t: usize, supplier: usize) -> Packet {
    let seed = from_os_rng();
    let pad = expand(&seed, i, t, supplier, w.k);
    Packet {
        seed,
        correction: worker(w, &pad),
    }
}
impl Check {
    fn new(c: &Columns) -> Self {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"epoch27/probes/v1").absorb(&from_os_rng());
        let mut st = h.reader();
        let rho: Vec<[u32; CHECKS]> = (0..c.n)
            .map(|_| std::array::from_fn(|_| st.next_below(P) as u32))
            .collect();
        // Independent unpacked PTQ columns. Each absolute sum fits i64.
        let chunks = dark_pouw::par::par_map(c.k / 128, |g| {
            let mut sums = [[0i64; CHECKS]; 128];
            for (j, probes) in rho.iter().enumerate() {
                let sc = c.groups[j * (c.k / 128) + g] as i64;
                let coeff = probes.map(|v| v as i64 * sc);
                let start = j * c.k + g * 128;
                for (sum, &tr) in sums.iter_mut().zip(&c.tr[start..start + 128]) {
                    for b in 0..CHECKS {
                        sum[b] += coeff[b] * tr as i64;
                    }
                }
            }
            sums.map(|arr| arr.map(|s| s.rem_euclid(P as i64) as u32))
        });
        Self {
            rho,
            u: chunks.concat(),
        }
    }
    fn valid(&self, x: &[u32], y: &[u32]) -> bool {
        if x.len() != self.u.len()
            || y.len() != self.rho.len()
            || x.iter().chain(y).any(|&v| v >= P as u32)
        {
            return false;
        }
        let dot = |a: &[u32], r: &[[u32; CHECKS]]| {
            let mut s = [0u128; CHECKS];
            for (&v, rr) in a.iter().zip(r) {
                for b in 0..CHECKS {
                    s[b] += v as u128 * rr[b] as u128;
                }
            }
            s.map(|v| (v % (P as u128)) as u32)
        };
        let l = dot(x, &self.u);
        let r = dot(y, &self.rho);
        (0..CHECKS).fold(0u32, |d, b| d | (l[b] ^ r[b])) == 0
    }
}
fn add(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % P) as u32
}
fn redeem(check: &Check, i: usize, t: usize, packets: [Packet; 2]) -> Pad {
    let mut x = vec![0; check.u.len()];
    let mut y = vec![0; check.rho.len()];
    for (supplier, packet) in packets.into_iter().enumerate() {
        let r = expand(&packet.seed, i, t, supplier, x.len());
        assert!(
            check.valid(&r, &packet.correction),
            "supplier rejection at {i}/{t}/{supplier}"
        );
        for (a, b) in x.iter_mut().zip(r) {
            *a = add(*a, b);
        }
        for (a, b) in y.iter_mut().zip(packet.correction) {
            *a = add(*a, b);
        }
    }
    Pad { x, y }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut file = File::open(&args[1]).unwrap();
    let rows: usize = args[2].parse().unwrap();
    assert!((1..=64).contains(&rows));
    let idx = std::fs::read_to_string("index").unwrap();
    assert_eq!(idx.lines().count(), 256);
    let mut matrices = vec![];
    let mut packets = vec![];
    let mut load = 0.;
    let mut fill = [0.; 2];
    let mut bytes = 0;
    for (i, line) in idx.lines().enumerate() {
        let (w, d) = timed(|| Matrix::new(columns(&mut file, line)));
        load += d;
        assert!(
            w.col_l1() * 511 <= P / 2,
            "row bound at {i}: {}",
            w.col_l1()
        );
        let mut inventory = vec![];
        for t in 0..rows {
            inventory.push(std::array::from_fn(|supplier| {
                let (p, d) = timed(|| supply(&w, i, t, supplier));
                fill[supplier] += d;
                bytes += 32 + w.n * 4;
                p
            }));
        }
        packets.push(inventory);
        matrices.push(w);
        if i % 32 == 31 {
            eprintln!("offline {} load={load:.3} fill={fill:?}", i + 1);
        }
    }
    eprintln!(
        "stock rows={rows} weights={} packet_bytes={bytes} max_product={}",
        matrices.iter().map(Matrix::bytes).sum::<usize>(),
        matrices.iter().map(Matrix::col_l1).max().unwrap() * 511
    );
    // No verifier or prompt has been used up to this point.
    let mut checks = vec![];
    let mut pads = vec![];
    let mut verify_setup = 0.;
    let mut redeem_time = 0.;
    for ((i, line), inventory) in idx.lines().enumerate().zip(packets) {
        let (c, d) = timed(|| Check::new(&columns(&mut file, line)));
        verify_setup += d;
        let (q, d) = timed(|| {
            inventory
                .into_iter()
                .enumerate()
                .map(|(t, p)| redeem(&c, i, t, p))
                .collect::<VecDeque<_>>()
        });
        redeem_time += d;
        checks.push(c);
        pads.push(q);
        if i % 32 == 31 {
            eprintln!(
                "buyer {} setup={verify_setup:.3} redeem={redeem_time:.3}",
                i + 1
            );
        }
    }
    let mut scan = 0.;
    let mut total = 0.;
    let mut online_bytes = 0;
    serve(|i, t, k, n, x| {
        let w = &matrices[i];
        assert_eq!(pads[i].len() + t, rows);
        let (out, d) = timed(|| {
            project(w, k, n, x, |a, _| {
                let mut y = vec![];
                for row in a.chunks_exact(k) {
                    // Burn the material before producing the online query.
                    let pad = pads[i].pop_front().expect("empty stock");
                    let q: Vec<_> = row
                        .iter()
                        .zip(pad.x)
                        .map(|(&x, m)| (m as i64 + x as i64).rem_euclid(P as i64) as u32)
                        .collect();
                    let (r, d) = timed(|| worker(w, &q));
                    scan += d;
                    online_bytes += 4 * (k + n);
                    assert!(checks[i].valid(&q, &r), "online rejection");
                    for (v, m) in r.into_iter().zip(pad.y) {
                        let z = (v as i64 - m as i64).rem_euclid(P as i64);
                        y.push(if z > (P / 2) as i64 { z - P as i64 } else { z });
                    }
                }
                y
            })
        });
        total += d;
        if i == 255 {
            eprintln!(
                "pass t={t} cumulative scan={scan:.4} total={total:.4} online_bytes={online_bytes}"
            );
        }
        out
    });
    assert!(pads.iter().all(|p| p.is_empty()));
    eprintln!("stock depleted");
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn swapped_seed_bad_worker_and_cross_slot_replay() {
        let (k, n) = (128, 32);
        let c = Columns {
            k,
            n,
            tr: (0..k * n).map(|i| (i % 3) as i8 - 1).collect(),
            scales: vec![1.; n],
            groups: vec![100; n],
        };
        let check = Check::new(&c);
        let w = Matrix::new(c);
        let p = supply(&w, 5, 7, 0);
        let r = expand(&p.seed, 5, 7, 0, k);
        assert!(check.valid(&r, &p.correction));
        assert!(!check.valid(&expand(&p.seed, 5, 8, 0, k), &p.correction));
        assert!(!check.valid(&expand(&p.seed, 5, 7, 1, k), &p.correction));
        let mut bad = p.correction.clone();
        bad[0] = add(bad[0], 1);
        assert!(!check.valid(&r, &bad));
        bad[0] = P as u32;
        assert!(!check.valid(&r, &bad));
        let pad = redeem(&check, 5, 7, [p, supply(&w, 5, 7, 1)]);
        let x = vec![511; k];
        let q: Vec<_> = pad.x.iter().map(|&m| add(m, 511)).collect();
        let y = worker(&w, &q);
        assert!(check.valid(&q, &y));
        assert!(!check.valid(&q, &pad.y));
        assert_eq!(
            worker(&w, &x)
                .iter()
                .zip(pad.y)
                .map(|(&v, m)| add(v, m))
                .collect::<Vec<_>>(),
            y
        );
    }
}
