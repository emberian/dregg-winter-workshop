// Replicated three-party arithmetic for synthetic integer embeddings. Each worker
// stores two adjacent additive shares. Products use fresh pairwise zero shares.
use crate::*;
use std::fs;
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;

pub const D: usize = 128;
pub const N: usize = 4 * D;
pub const WORDS: usize = 2 * N + N * D; // anchor, current template, four precision blocks
pub const AUTH_LIMIT: u64 = 12000;
pub const DRIFT_LIMIT: u64 = 16;
pub const ANCHOR_LIMIT: u64 = 64;
#[derive(Clone, Copy, Default)]
struct Pair([u64; 2]);
impl Pair {
    fn minus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].wrapping_sub(b.0[i])))
    }
    fn plus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].wrapping_add(b.0[i])))
    }
    fn xor(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] ^ b.0[i]))
    }
    fn shl(self, n: u32) -> Self {
        Self(self.0.map(|a| a << n))
    }
}
struct Ring {
    id: usize,
    prev: UnixStream,
    next: UnixStream,
    rng: Entropy,
}
impl Ring {
    fn exchange(&mut self, v: &[u64]) -> io::Result<Vec<u64>> {
        let (tx, rx) = (&mut self.prev, &mut self.next);
        std::thread::scope(|s| {
            let writer = s.spawn(|| send(tx, v));
            let result = recv(rx);
            writer.join().unwrap()?;
            let data = result?;
            ensure(data.len() == v.len(), "peer frame shape")?;
            Ok(data)
        })
    }
    fn products(&mut self, a: &[Pair], b: &[Pair], binary: bool) -> io::Result<Vec<Pair>> {
        ensure(a.len() == b.len(), "product shape")?;
        let mask = (0..a.len()).map(|_| self.rng.word()).collect::<Vec<_>>();
        let other = self.exchange(&mask)?;
        let local = a
            .iter()
            .zip(b)
            .enumerate()
            .map(|(i, (a, b))| {
                let ([x, y], [u, v]) = (a.0, b.0);
                if binary {
                    (x & u) ^ (y & u) ^ (x & v) ^ mask[i] ^ other[i]
                } else {
                    x.wrapping_mul(u)
                        .wrapping_add(y.wrapping_mul(u))
                        .wrapping_add(x.wrapping_mul(v))
                        .wrapping_add(mask[i])
                        .wrapping_sub(other[i])
                }
            })
            .collect::<Vec<_>>();
        let next = self.exchange(&local)?;
        Ok(local
            .into_iter()
            .zip(next)
            .map(|(a, b)| Pair([a, b]))
            .collect())
    }
    fn bool_add(&mut self, a: Pair, b: Pair) -> io::Result<Pair> {
        let xor = a.xor(b);
        let mut propagate = xor;
        let mut generate = self.products(&[a], &[b], true)?[0];
        for n in [1, 2, 4, 8, 16, 32] {
            let t = self.products(
                &[propagate, propagate],
                &[generate.shl(n), propagate.shl(n)],
                true,
            )?;
            generate = generate.xor(t[0]);
            propagate = t[1];
        }
        Ok(xor.xor(generate.shl(1)))
    }
    // Bounded nonnegative scores fit 63 bits. Only the final sign bit is opened.
    fn at_most(&mut self, x: Pair, bound: u64) -> io::Result<Pair> {
        let mut a = x;
        for (j, aj) in a.0.iter_mut().enumerate() {
            if (self.id + j).is_multiple_of(3) {
                *aj = aj.wrapping_sub(bound + 1);
            }
        }
        let terms: [Pair; 3] = std::array::from_fn(|k| {
            Pair(std::array::from_fn(|j| {
                if (self.id + j) % 3 == k {
                    a.0[j]
                } else {
                    0
                }
            }))
        });
        let ab = self.bool_add(terms[0], terms[1])?;
        Ok(Pair(self.bool_add(ab, terms[2])?.0.map(|v| v >> 63)))
    }
    fn reveal_bit(&mut self, b: Pair) -> io::Result<bool> {
        let bit = b.0;
        let missing = self.exchange(&[bit[1]])?[0];
        Ok((bit[0] ^ bit[1] ^ missing) == 1)
    }
}
fn pairs(v: &[u64]) -> io::Result<Vec<Pair>> {
    ensure(v.len().is_multiple_of(2), "partial share")?;
    Ok(v.as_chunks::<2>().0.iter().map(|&p| Pair(p)).collect())
}
fn sum(xs: &[Pair]) -> Pair {
    xs.iter().copied().fold(Pair::default(), Pair::plus)
}

pub fn worker(id: usize, dir: &Path, ctrl: &mut UnixStream, initial: &[u64]) -> io::Result<()> {
    ensure(initial.len() >= 2, "missing peer identity")?;
    let (peers, initial) = initial.split_at(2);
    let path = dir.join("biometric");
    let mut state = if initial.is_empty() {
        pairs(&decode(&fs::read(&path)?)?)?
    } else {
        ensure(
            initial.len() == 2 * WORDS && !path.exists(),
            "invalid biometric enrollment",
        )?;
        durable(dir, "biometric", &encode(initial))?;
        pairs(initial)?
    };
    ensure(state.len() == WORDS, "incomplete biometric checkpoint")?;
    let addr = dir.join("peer");
    let listener = UnixListener::bind(&addr)?;
    send(ctrl, &[0])?;
    ensure(recv(ctrl)? == [0], "peer startup")?;
    let root = dir.parent().ok_or_else(|| invalid("private directory"))?;
    let next = UnixStream::connect(root.join(((id + 1) % 3).to_string()).join("peer"))?;
    let (prev, _) = listener.accept()?;
    ensure(
        isolation::peer(&prev)? as u64 == peers[0] && isolation::peer(&next)? as u64 == peers[1],
        "biometric peer identity",
    )?;
    let mut ring = Ring {
        id,
        prev,
        next,
        rng: Entropy::open()?,
    };
    loop {
        let request = recv(ctrl)?;
        if request.is_empty() {
            break;
        }
        ensure(request.len() == 2 * N, "invalid embedding")?;
        let sample = pairs(&request)?;
        let diff: Vec<_> = (0..N).map(|j| sample[j].minus(state[N + j])).collect();
        let anchor: Vec<_> = (0..N).map(|j| sample[j].minus(state[j])).collect();
        let features: Vec<_> = (0..N * D)
            .map(|i| diff[(i / (D * D)) * D + i % D])
            .collect();
        let terms = ring.products(&state[2 * N..], &features, false)?;
        let px = terms
            .as_chunks::<D>()
            .0
            .iter()
            .map(|ch| sum(ch))
            .collect::<Vec<_>>();
        let score = sum(&ring.products(&px, &diff, false)?);
        let gate = ring.at_most(score, AUTH_LIMIT)?;
        let norm = sum(&ring.products(&diff, &diff, false)?);
        let distance = sum(&ring.products(&anchor, &anchor, false)?);
        let drift = ring.at_most(norm, DRIFT_LIMIT)?;
        let anchor = ring.at_most(distance, ANCHOR_LIMIT)?;
        let within = ring.products(&[drift], &[anchor], true)?[0];
        let adapt = ring.products(&[gate], &[within], true)?[0];
        let accept = ring.reveal_bit(gate)?;
        let update = ring.reveal_bit(adapt)?;
        if update {
            let rows = (0..N * D).map(|i| diff[i / D]).collect::<Vec<_>>();
            let outer = ring.products(&rows, &features, false)?;
            for (p, v) in state[2 * N..].iter_mut().zip(outer) {
                *p = p.plus(v);
            }
            state[N..2 * N].copy_from_slice(&sample);
            let words: Vec<_> = state.iter().flat_map(|p| p.0).collect();
            durable(dir, "biometric", &encode(&words))?;
        }
        send(ctrl, &[accept as u64, update as u64])?;
    }
    fs::remove_file(addr)?;
    Ok(())
}
