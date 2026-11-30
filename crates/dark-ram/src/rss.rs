//! Replicated secret sharing over `Z_{2^64}` among three custodians, and the per-party network context.
//!
//! A value `v = X_0 + X_1 + X_2`. Component `X_k` is held by the two parties other than `P_k`, so party `j` holds
//! `X_{j+1}` (field `a`) and `X_{j+2}` (field `b`), indices mod 3. Any one party's view is two uniform
//! components; any two parties together hold all three.
//!
//! - **Open** (to everyone): party `j` sends `X_{j+1} - m_j` to both others for a mask `m` with
//!   `m_0 + m_1 + m_2 = m`; every party sums the three messages and learns `v - m`.
//! - **Reshare** a 3-out-of-3 additive sharing `o_0 + o_1 + o_2` to replicated form: party `j` adds its share of
//!   a pseudorandom zero sharing and sends `y_j = o_j + z_j` to `P_{j+1}`; then `X_{j+2} = y_j` is held by `P_j`
//!   and `P_{j+1}`. One message per party, one round.
//!
//! Pairwise PRF keys stand for the output of a key agreement run once at setup.

use dark_nonlin::aes_ggm::Aes128;
use crate::scan::RamError;
use dark_nonlin::dpf_dkg3::Chan3;

/// Replicated shares of a vector: `a = X_{me+1}`, `b = X_{me+2}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RssVec {
    pub a: Vec<u64>,
    pub b: Vec<u64>,
}

impl RssVec {
    pub fn zeros(n: usize) -> Self {
        Self { a: vec![0; n], b: vec![0; n] }
    }
    pub fn len(&self) -> usize {
        self.a.len()
    }
    pub fn is_empty(&self) -> bool {
        self.a.is_empty()
    }
    pub fn word(&self, i: usize) -> RssWord {
        RssWord { a: self.a[i], b: self.b[i] }
    }
    pub fn add(&self, o: &RssVec) -> RssVec {
        assert_eq!(self.len(), o.len(), "adding shares of different lengths");
        RssVec { a: self.a.iter().zip(&o.a).map(|(x, y)| x.wrapping_add(*y)).collect(), b: self.b.iter().zip(&o.b).map(|(x, y)| x.wrapping_add(*y)).collect() }
    }
    pub fn sub(&self, o: &RssVec) -> RssVec {
        assert_eq!(self.len(), o.len(), "subtracting shares of different lengths");
        RssVec { a: self.a.iter().zip(&o.a).map(|(x, y)| x.wrapping_sub(*y)).collect(), b: self.b.iter().zip(&o.b).map(|(x, y)| x.wrapping_sub(*y)).collect() }
    }
}

/// Replicated shares of one word.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct RssWord {
    pub a: u64,
    pub b: u64,
}

/// Share a plaintext vector among three parties (`[P0, P1, P2]`) with components drawn from `rnd`.
pub fn share_plain(v: &[u64], mut rnd: impl FnMut() -> u64) -> [RssVec; 3] {
    let n = v.len();
    let x1: Vec<u64> = (0..n).map(|_| rnd()).collect();
    let x2: Vec<u64> = (0..n).map(|_| rnd()).collect();
    let x0: Vec<u64> = (0..n).map(|i| v[i].wrapping_sub(x1[i]).wrapping_sub(x2[i])).collect();
    let x = [x0, x1, x2];
    std::array::from_fn(|j| RssVec { a: x[(j + 1) % 3].clone(), b: x[(j + 2) % 3].clone() })
}

/// Reconstruct from all three parties' shares, checking that each component's two copies agree.
pub fn reconstruct(s: &[RssVec; 3]) -> Result<Vec<u64>, ReplicaMismatch> {
    let n = s[0].len();
    // X_k is s[k+1].b and s[k+2].a.
    for k in 0..3 {
        let (p, q) = (&s[(k + 1) % 3].b, &s[(k + 2) % 3].a);
        if let Some(i) = (0..n).find(|&i| p[i] != q[i]) {
            return Err(ReplicaMismatch { component: k, index: i });
        }
    }
    Ok((0..n).map(|i| s[0].a[i].wrapping_add(s[0].b[i]).wrapping_add(s[1].b[i])).collect())
}

/// Two holders of the same component disagree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplicaMismatch {
    pub component: usize,
    pub index: usize,
}

/// Per-round traffic of one party.
#[derive(Clone, Debug, Default)]
pub struct NetStats {
    pub rounds: u64,
    pub sent_bytes: u64,
    pub sent_msgs: u64,
}

/// One party's network context: its index, its private PRG key, the pairwise PRF keys, the shared counter and
/// the stats.
pub struct PartyCtx {
    pub me: usize,
    /// `pair[j]`: PRF key shared with party `j` (`None` for `j == me`).
    pair: [Option<Aes128>; 3],
    own: Aes128,
    ctr: u64,
    dkg_batches: u64,
    pub stats: NetStats,
}

/// A counter-mode stream of words under one AES key and a 64-bit tag (block `tag << 64 | i`).
pub struct PrfStream {
    aes: Aes128,
    tag: u64,
    i: u64,
    buf: Vec<u64>,
}

impl PrfStream {
    fn new(aes: Aes128, tag: u64) -> Self {
        Self { aes, tag, i: 0, buf: Vec::new() }
    }
    fn refill(&mut self) {
        let mut blocks: Vec<[u8; 16]> = (0..64u64).map(|j| (((self.tag as u128) << 64) | (self.i + j) as u128).to_le_bytes()).collect();
        self.i += 64;
        self.aes.encrypt_blocks(&mut blocks);
        self.buf.clear();
        for b in blocks.iter().rev() {
            let v = u128::from_le_bytes(*b);
            self.buf.push((v >> 64) as u64);
            self.buf.push(v as u64);
        }
    }
    pub fn word(&mut self) -> u64 {
        if self.buf.is_empty() {
            self.refill();
        }
        self.buf.pop().unwrap()
    }
    pub fn bit(&mut self) -> bool {
        self.word() & 1 == 1
    }
    pub fn block(&mut self) -> [u8; 16] {
        ((self.word() as u128) | ((self.word() as u128) << 64)).to_le_bytes()
    }
}

/// Tags at and above this value are for [`PartyCtx::pair_stream`] and [`PartyCtx::own_stream`]; the zero-sharing
/// counter stays below it.
pub const STREAM_TAG_BASE: u64 = 1 << 63;

impl PartyCtx {
    /// `pair_seeds[j]` is the seed shared with party `j` (entry `me` is ignored); `own_seed` is private.
    pub fn new(me: usize, pair_seeds: [[u8; 16]; 3], own_seed: [u8; 16]) -> Self {
        assert!(me < 3);
        let pair = std::array::from_fn(|j| (j != me).then(|| Aes128::new(&pair_seeds[j])));
        Self { me, pair, own: Aes128::new(&own_seed), ctr: 0, dkg_batches: 0, stats: NetStats::default() }
    }

    /// Stream shared with `peer` (the peer gets the same stream for the same tag).
    pub fn pair_stream(&self, peer: usize, tag: u64) -> PrfStream {
        assert!(tag >= STREAM_TAG_BASE);
        PrfStream::new(self.pair[peer].clone().expect("no PRF with self"), tag)
    }

    /// Identifier for the next distributed key generation batch. All three parties call this in the same order, so
    /// they agree; it never repeats, including after an aborted access, so no commodity or private stream is reused.
    pub fn next_dkg_batch(&mut self) -> u64 {
        let b = self.dkg_batches;
        self.dkg_batches += 1;
        b
    }

    /// Private stream.
    pub fn own_stream(&self, tag: u64) -> PrfStream {
        assert!(tag >= STREAM_TAG_BASE);
        PrfStream::new(self.own.clone(), tag)
    }

    /// Send `msg` to `peer` only (counts bytes; rounds are counted by the caller's protocol step).
    pub fn send_to(&mut self, chan: &mut impl Chan3, peer: usize, msg: Vec<u8>) {
        self.stats.sent_bytes += msg.len() as u64;
        self.stats.sent_msgs += 1;
        chan.send(peer, msg);
    }

    /// Simultaneous exchange with one peer (one round).
    pub fn swap_with(&mut self, chan: &mut impl Chan3, peer: usize, msg: Vec<u8>) -> Vec<u8> {
        self.stats.rounds += 1;
        self.send_to(chan, peer, msg);
        chan.recv(peer)
    }

    pub fn next(&self) -> usize {
        (self.me + 1) % 3
    }
    pub fn prev(&self) -> usize {
        (self.me + 2) % 3
    }

    /// `n` words from the PRF shared with `peer` at the current counter (both sides must be at the same counter).
    fn pair_words(&self, peer: usize, ctr: u64, n: usize) -> Vec<u64> {
        let aes = self.pair[peer].as_ref().expect("no PRF with self");
        let mut blocks: Vec<[u8; 16]> = (0..n.div_ceil(2) as u64).map(|i| ((ctr as u128) << 64 | i as u128).to_le_bytes()).collect();
        aes.encrypt_blocks(&mut blocks);
        let mut out = Vec::with_capacity(n + 1);
        for b in blocks {
            let v = u128::from_le_bytes(b);
            out.push(v as u64);
            out.push((v >> 64) as u64);
        }
        out.truncate(n);
        out
    }

    /// This party's share of a pseudorandom 3-out-of-3 sharing of zero, `n` words.
    pub fn zero_share(&mut self, n: usize) -> Vec<u64> {
        let c = self.ctr;
        self.ctr += 1;
        let f = self.pair_words(self.next(), c, n);
        let g = self.pair_words(self.prev(), c, n);
        f.iter().zip(&g).map(|(x, y)| x.wrapping_sub(*y)).collect()
    }

    /// Send the same message to both peers and receive one from each (one round).
    pub fn broadcast(&mut self, chan: &mut impl Chan3, msg: Vec<u8>) -> [Vec<u8>; 2] {
        let (n, p) = (self.next(), self.prev());
        self.stats.rounds += 1;
        self.stats.sent_bytes += 2 * msg.len() as u64;
        self.stats.sent_msgs += 2;
        chan.send(n, msg.clone());
        chan.send(p, msg);
        [chan.recv(n), chan.recv(p)]
    }

    /// Send `msg` to the next party and receive from the previous one (one round).
    pub fn pass_forward(&mut self, chan: &mut impl Chan3, msg: Vec<u8>) -> Vec<u8> {
        self.stats.rounds += 1;
        self.stats.sent_bytes += msg.len() as u64;
        self.stats.sent_msgs += 1;
        chan.send(self.next(), msg);
        chan.recv(self.prev())
    }

    /// Open `v - mask` for replicated `v` and additive `mask` shares: every party learns `sum_j (X_{j+1} - m_j)`.
    pub fn open_masked(&mut self, chan: &mut impl Chan3, a_minus_mask: &[u64]) -> Result<Vec<u64>, RamError> {
        let [x, y] = self.broadcast(chan, words_to_bytes(a_minus_mask));
        let (x, y) = (bytes_to_words(&x)?, bytes_to_words(&y)?);
        if x.len() != a_minus_mask.len() || y.len() != a_minus_mask.len() {
            return Err(RamError::Malformed("peer opened a different number of words"));
        }
        Ok((0..a_minus_mask.len()).map(|i| a_minus_mask[i].wrapping_add(x[i]).wrapping_add(y[i])).collect())
    }

    /// Additive shares `o` (one per party) to replicated shares.
    pub fn reshare(&mut self, chan: &mut impl Chan3, o: &[u64]) -> Result<RssVec, RamError> {
        let z = self.zero_share(o.len());
        let y: Vec<u64> = o.iter().zip(&z).map(|(a, b)| a.wrapping_add(*b)).collect();
        let got = bytes_to_words(&self.pass_forward(chan, words_to_bytes(&y)))?;
        if got.len() != o.len() {
            return Err(RamError::Malformed("peer reshared a different number of words"));
        }
        Ok(RssVec { a: got, b: y })
    }
}

pub fn words_to_bytes(w: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * w.len());
    for x in w {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out
}

pub fn bytes_to_words(b: &[u8]) -> Result<Vec<u64>, RamError> {
    if b.len() % 8 != 0 {
        return Err(RamError::Malformed("message is not a whole number of words"));
    }
    Ok(b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect())
}

/// Private seed of party `me` for an in-process cluster.
pub fn local_own_seed(master: u64, me: usize) -> [u8; 16] {
    let mut b = [0u8; 16];
    b[..8].copy_from_slice(&master.to_le_bytes());
    b[8] = me as u8;
    b[10] = 0x3c;
    b
}

/// Pairwise seeds for an in-process cluster: `seeds[i][j] == seeds[j][i]`.
pub fn local_pair_seeds(master: u64) -> [[[u8; 16]; 3]; 3] {
    let s = |i: usize, j: usize| {
        let (lo, hi) = (i.min(j) as u64, i.max(j) as u64);
        let mut b = [0u8; 16];
        b[..8].copy_from_slice(&master.to_le_bytes());
        b[8] = lo as u8;
        b[9] = hi as u8;
        b[10] = 0xa5;
        b
    };
    std::array::from_fn(|i| std::array::from_fn(|j| s(i, j)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_nonlin::dpf_dkg3::mem_mesh;

    #[test]
    fn share_reconstruct_and_replica_check() {
        let mut c = 1u64;
        let v: Vec<u64> = (0..50).map(|i| i * 7 + 3).collect();
        let mut s = share_plain(&v, || {
            c = c.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            c
        });
        assert_eq!(reconstruct(&s).unwrap(), v);
        s[1].a[17] ^= 1; // P1's copy of X_2
        assert_eq!(reconstruct(&s), Err(ReplicaMismatch { component: 2, index: 17 }));
    }

    #[test]
    fn reshare_and_open_round_trip() {
        let seeds = local_pair_seeds(9);
        let chans = mem_mesh();
        let o = [vec![5u64, 1, u64::MAX], vec![10, 2, 3], vec![100, 3, 0]];
        let outs: Vec<(RssVec, Vec<u64>)> = std::thread::scope(|sc| {
            let hs: Vec<_> = chans
                .into_iter()
                .enumerate()
                .map(|(me, mut ch)| {
                    let o = o[me].clone();
                    sc.spawn(move || {
                        let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(9, me));
                        let r = ctx.reshare(&mut ch, &o).unwrap();
                        let opened = ctx.open_masked(&mut ch, &r.a).unwrap();
                        (r, opened)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let shares = [outs[0].0.clone(), outs[1].0.clone(), outs[2].0.clone()];
        let want = vec![115u64, 6, 2];
        assert_eq!(reconstruct(&shares).unwrap(), want);
        for (_, opened) in &outs {
            assert_eq!(opened, &want);
        }
    }

    /// A peer whose opening is not a whole number of words, or has the wrong count, is refused with an error
    /// rather than a panic in the receiving party.
    #[test]
    fn open_refuses_ragged_and_short_peer_messages() {
        for bad in [vec![1u8, 2, 3], vec![0u8; 8]] {
            let seeds = local_pair_seeds(2);
            let mut chans = mem_mesh().into_iter();
            let (mut c0, mut c1, mut c2) = (chans.next().unwrap(), chans.next().unwrap(), chans.next().unwrap());
            let r = std::thread::scope(|sc| {
                let bad1 = bad.clone();
                let h1 = sc.spawn(move || {
                    c1.send(0, bad1);
                    c1.recv(0)
                });
                let h2 = sc.spawn(move || {
                    c2.send(0, words_to_bytes(&[5, 6]));
                    c2.recv(0)
                });
                let mut ctx = PartyCtx::new(0, seeds[0], local_own_seed(2, 0));
                let r = ctx.open_masked(&mut c0, &[1, 2]);
                h1.join().unwrap();
                h2.join().unwrap();
                r
            });
            assert!(matches!(r, Err(RamError::Malformed(_))), "{bad:?} gave {r:?}");
        }
    }
}

