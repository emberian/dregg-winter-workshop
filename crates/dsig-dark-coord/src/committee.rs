//! Role-local protocol over caller-provided authenticated private ring links
//! and a consistent public bulletin board. Each instance starts with an OS
//! seed, sending it only to the preceding role. Roles never share a master seed.
use crate::Error;
use crate::circuit::{Circuit, Replicated, Shares};
use dsig_field::Fp;
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use std::{array, io};

pub trait Channels {
    /// Send the words to (i+2)%3 and receive the same number from (i+1)%3.
    /// Implementations must support simultaneous send/receive and propagate abort.
    fn rotate(&mut self, send: &[u64], recv: &mut [u64]) -> io::Result<()>;
    /// Send the words to (i+1)%3 and receive the same number from (i+2)%3.
    fn rotate_back(&mut self, send: &[u64], recv: &mut [u64]) -> io::Result<()>;
    /// Consistent broadcast of PUBLIC data, returned in authenticated party order.
    fn broadcast(&mut self, words: &[u64]) -> io::Result<[Vec<u64>; 3]>;
}

pub struct Role<L> {
    pub(crate) index: usize,
    links: L,
    tapes: [crate::circuit::Tape; 2],
    failed: bool,
    gates: u64,
    /// Chain over the components received in completions, and over the own component.
    views: (Chain, Chain),
}

/// A running hash over a sequence of words (one view chain), compared as a 32-byte digest.
#[derive(Clone)]
pub(crate) struct Chain(blake3::Hasher);
impl Default for Chain {
    fn default() -> Self {
        Self(blake3::Hasher::new_derive_key("dsig-dark-coord view chain v1"))
    }
}
impl Chain {
    pub fn extend(&mut self, words: impl Iterator<Item = u64>) {
        let mut buf = [0u8; 16384];
        let mut n = 0;
        for w in words {
            buf[n..n + 8].copy_from_slice(&w.to_le_bytes());
            n += 8;
            if n == buf.len() {
                self.0.update(&buf);
                n = 0;
            }
        }
        self.0.update(&buf[..n]);
    }
    pub fn digest(&self) -> [u64; 4] {
        let d = self.0.finalize();
        array::from_fn(|i| u64::from_le_bytes(d.as_bytes()[8 * i..8 * i + 8].try_into().expect("8 bytes")))
    }
}

pub(crate) trait Physical: Circuit<W = Shares<u64>> {
    fn products<const N: usize>(
        &mut self,
        a: [Shares<u64>; N],
        b: [Shares<u64>; N],
    ) -> [Shares<u64>; N] {
        array::from_fn(|i| self.and(a[i], b[i]))
    }
    /// Semi-honest word `AND`s of two equal-length vectors, in one round.
    fn and_vec(&mut self, a: &[Shares<u64>], b: &[Shares<u64>]) -> Vec<Shares<u64>>;
    /// A uniformly random shared word that no single party knows.
    fn coin_word(&mut self) -> Shares<u64>;
    /// Fill in the component this party lacks (`(i+2)%3`, sent by `(i+1)%3`), and extend the
    /// two view chains: the received components, and this party's own component `i`, which
    /// `(i+2)%3` also holds and [`Physical::compare_views`] checks it against.
    fn complete(&mut self, ws: &[Shares<u64>]) -> Vec<Shares<u64>>;
    /// Every party compares its chain of received components with the chain the other holder
    /// of those components kept over them, and all agree that every comparison passed. With at
    /// most one deviating party, each component was received from or hashed by an honest
    /// holder, so a forwarded value that differs from the shared one fails this check.
    fn compare_views(&mut self) -> Result<(), Error>;
    fn reveal(&mut self, w: Shares<u64>) -> Result<u64, Error> {
        Ok(self.reveal_vec(&[w])?[0])
    }
    /// Open shared words: [`Physical::complete`], then [`Physical::compare_views`], so a
    /// forwarded component that differs from the other holder's makes every party fail.
    fn reveal_vec(&mut self, ws: &[Shares<u64>]) -> Result<Vec<u64>, Error>;
    fn coin_fp(&mut self) -> Shares<Fp>;
    fn mul_fp_vec(&mut self, a: &[Shares<Fp>], b: &[Shares<Fp>]) -> Vec<Shares<Fp>>;
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Result<Vec<Fp>, Error>;
    fn count(&self) -> u64;
    fn status(&self) -> Result<(), Error>;
}
impl Physical for Replicated {
    fn and_vec(&mut self, a: &[Shares<u64>], b: &[Shares<u64>]) -> Vec<Shares<u64>> {
        assert_eq!(a.len(), b.len());
        a.iter().zip(b).map(|(&x, &y)| self.and(x, y)).collect()
    }
    fn coin_word(&mut self) -> Shares<u64> {
        self.random()
    }
    fn complete(&mut self, ws: &[Shares<u64>]) -> Vec<Shares<u64>> {
        let index = self.opens;
        self.opens += 1;
        // Party `i` receives component `(i+2)%3` from `(i+1)%3`.
        #[allow(unused_mut)]
        let mut received: [Vec<u64>; 3] = array::from_fn(|i| ws.iter().map(|w| w.0[(i + 2) % 3]).collect());
        #[cfg(test)]
        if let Some(crate::circuit::Deviation::Open { index: k, party, delta }) = self.deviation
            && k == index
        {
            for v in &mut received[(party + 2) % 3] {
                *v ^= delta;
            }
        }
        let _ = index;
        for i in 0..3 {
            let (recv, own) = &mut self.views[i];
            recv.extend(received[i].iter().copied());
            own.extend(ws.iter().map(|w| w.0[i]));
        }
        // The simulation continues with party 0's view.
        ws.iter()
            .zip(&received[0])
            .map(|(w, &third)| Shares([w.0[0], w.0[1], third]))
            .collect()
    }
    fn compare_views(&mut self) -> Result<(), Error> {
        if (0..3).all(|i| self.views[i].0.digest() == self.views[(i + 2) % 3].1.digest()) {
            Ok(())
        } else {
            Err(Error::Deviation)
        }
    }
    fn reveal_vec(&mut self, ws: &[Shares<u64>]) -> Result<Vec<u64>, Error> {
        self.status()?;
        let v = crate::active::open(self, ws);
        self.compare_views()?;
        Ok(v)
    }
    fn coin_fp(&mut self) -> Shares<Fp> {
        Shares(array::from_fn(|i| self.tapes[i].fp()))
    }
    fn mul_fp_vec(&mut self, a: &[Shares<Fp>], b: &[Shares<Fp>]) -> Vec<Shares<Fp>> {
        assert_eq!(a.len(), b.len());
        let first = self.gates;
        self.gates += a.len() as u64;
        #[allow(unused_mut)]
        let mut out: Vec<Shares<Fp>> = a
            .iter()
            .zip(b)
            .map(|(x, y)| {
                let r: [Fp; 3] = array::from_fn(|i| self.tapes[i].fp());
                Shares(array::from_fn(|i| {
                    let j = (i + 1) % 3;
                    x.0[i] * (y.0[i] + y.0[j]) + x.0[j] * y.0[i] + (r[i] - r[j])
                }))
            })
            .collect();
        #[cfg(test)]
        if let Some(
            crate::circuit::Deviation::Fp { index, party, delta } | crate::circuit::Deviation::Mul { index, party, delta },
        ) = self.deviation
            && (first..self.gates).contains(&index)
        {
            out[(index - first) as usize].0[party] += Fp::new(delta);
        }
        let _ = first;
        out
    }
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Result<Vec<Fp>, Error> {
        self.status()?;
        let v = crate::active::open(self, xs);
        self.compare_views()?;
        Ok(v)
    }
    fn count(&self) -> u64 {
        self.gates
    }
    fn status(&self) -> Result<(), Error> {
        Ok(())
    }
}
impl<L: Channels> Role<L> {
    pub fn new(index: usize, mut links: L) -> Result<Self, Error> {
        if index >= 3 {
            return Err(Error::Shape);
        }
        let mut rng = XofRng::from_os().map_err(|_| Error::Entropy)?;
        let own: [u64; 4] = array::from_fn(|_| rng.next_u64());
        let mut peer = [0; 4];
        links.rotate(&own, &mut peer).map_err(|_| Error::Channel)?;
        let tapes = [own, peer].map(|words| {
            let mut bytes = [0; 32];
            for (chunk, w) in bytes.chunks_exact_mut(8).zip(words) {
                chunk.copy_from_slice(&w.to_le_bytes());
            }
            crate::circuit::Tape::from_seed(bytes)
        });
        Ok(Self {
            index,
            links,
            tapes,
            failed: false,
            gates: 0,
            views: Default::default(),
        })
    }
    pub(crate) fn public_words(&mut self, v: &[u64]) -> Result<[Vec<u64>; 3], Error> {
        self.status()?;
        let values = self.links.broadcast(v).map_err(|_| Error::Channel)?;
        if values.iter().any(|w| w.len() != v.len()) || values[self.index] != v {
            return Err(Error::Channel);
        }
        Ok(values)
    }
    pub(crate) fn agree(&mut self, v: &[u64]) -> Result<(), Error> {
        if self.public_words(v)?.iter().all(|x| x == v) {
            Ok(())
        } else {
            Err(Error::Share)
        }
    }
    pub(crate) fn check_replicas(
        &mut self,
        own: &crate::Digest,
        adjacent: &crate::Digest,
    ) -> Result<(), Error> {
        let mut received = [0; 7];
        self.links
            .rotate(&crate::proof::to_words(own), &mut received)
            .map_err(|_| Error::Channel)?;
        let ok = u64::from(crate::proof::to_words(adjacent) == received);
        if self.public_words(&[ok])?.iter().all(|v| v == &[1]) {
            Ok(())
        } else {
            Err(Error::Share)
        }
    }
    pub(crate) fn zero_sum_ext(&mut self) -> dsig_field::Ext5 {
        self.tapes[0].ext5() - self.tapes[1].ext5()
    }
}
impl<L: Channels> Circuit for Role<L> {
    type W = Shares<u64>;
    fn and(&mut self, a: Self::W, b: Self::W) -> Self::W {
        self.products([a], [b])[0]
    }
}
impl<L: Channels> Physical for Role<L> {
    fn and_vec(&mut self, a: &[Shares<u64>], b: &[Shares<u64>]) -> Vec<Shares<u64>> {
        assert_eq!(a.len(), b.len());
        let i = self.index;
        let j = (i + 1) % 3;
        self.gates += a.len() as u64;
        let send: Vec<u64> = a
            .iter()
            .zip(b)
            .map(|(x, y)| {
                (x.0[i] & (y.0[i] ^ y.0[j])) ^ (x.0[j] & y.0[i]) ^ self.tapes[0].next_u64() ^ self.tapes[1].next_u64()
            })
            .collect();
        let mut recv = vec![0; a.len()];
        if !self.failed && !a.is_empty() && self.links.rotate(&send, &mut recv).is_err() {
            self.failed = true;
        }
        send.into_iter()
            .zip(recv)
            .map(|(s, r)| {
                let mut w = Shares::default();
                w.0[i] = s;
                w.0[j] = r;
                w
            })
            .collect()
    }
    fn coin_word(&mut self) -> Shares<u64> {
        let mut w = Shares::default();
        w.0[self.index] = self.tapes[0].next_u64();
        w.0[(self.index + 1) % 3] = self.tapes[1].next_u64();
        w
    }
    fn complete(&mut self, ws: &[Shares<u64>]) -> Vec<Shares<u64>> {
        let i = self.index;
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        let send: Vec<u64> = ws.iter().map(|w| w.0[j]).collect();
        let mut recv = vec![0; ws.len()];
        if !self.failed && !ws.is_empty() && self.links.rotate(&send, &mut recv).is_err() {
            self.failed = true;
        }
        self.views.0.extend(recv.iter().copied());
        self.views.1.extend(ws.iter().map(|w| w.0[i]));
        ws.iter()
            .zip(recv)
            .map(|(w, third)| {
                let mut out = *w;
                out.0[k] = third;
                out
            })
            .collect()
    }
    fn compare_views(&mut self) -> Result<(), Error> {
        self.status()?;
        let own = self.views.1.digest();
        let mut theirs = [0; 4];
        self.links.rotate_back(&own, &mut theirs).map_err(|_| Error::Channel)?;
        let ok = u64::from(self.views.0.digest() == theirs);
        if self.public_words(&[ok])?.iter().all(|v| v == &[1]) {
            Ok(())
        } else {
            Err(Error::Deviation)
        }
    }
    fn products<const N: usize>(
        &mut self,
        a: [Shares<u64>; N],
        b: [Shares<u64>; N],
    ) -> [Shares<u64>; N] {
        let i = self.index;
        let j = (i + 1) % 3;
        self.gates += N as u64;
        let send: [u64; N] = array::from_fn(|k| {
            (a[k].0[i] & (b[k].0[i] ^ b[k].0[j]))
                ^ (a[k].0[j] & b[k].0[i])
                ^ self.tapes[0].next_u64()
                ^ self.tapes[1].next_u64()
        });
        let mut recv = [0; N];
        if !self.failed && self.links.rotate(&send, &mut recv).is_err() {
            self.failed = true;
        }
        array::from_fn(|k| {
            let mut w = Shares::default();
            w.0[i] = send[k];
            w.0[j] = recv[k];
            w
        })
    }
    fn reveal_vec(&mut self, ws: &[Shares<u64>]) -> Result<Vec<u64>, Error> {
        self.status()?;
        let v = crate::active::open(self, ws);
        self.compare_views()?;
        Ok(v)
    }
    fn coin_fp(&mut self) -> Shares<Fp> {
        let mut w = Shares::default();
        w.0[self.index] = self.tapes[0].fp();
        w.0[(self.index + 1) % 3] = self.tapes[1].fp();
        w
    }
    fn mul_fp_vec(&mut self, a: &[Shares<Fp>], b: &[Shares<Fp>]) -> Vec<Shares<Fp>> {
        assert_eq!(a.len(), b.len());
        let i = self.index;
        let j = (i + 1) % 3;
        self.gates += a.len() as u64;
        let send: Vec<u64> = a
            .iter()
            .zip(b)
            .map(|(x, y)| {
                let z = x.0[i] * (y.0[i] + y.0[j]) + x.0[j] * y.0[i] + (self.tapes[0].fp() - self.tapes[1].fp());
                z.value()
            })
            .collect();
        let mut recv = vec![0u64; a.len()];
        if !self.failed && !a.is_empty() && self.links.rotate(&send, &mut recv).is_err() {
            self.failed = true;
        }
        send.into_iter()
            .zip(recv)
            .map(|(si, rj)| {
                let mut w = Shares::default();
                w.0[i] = Fp::new(si % P);
                w.0[j] = Fp::new(rj % P);
                w
            })
            .collect()
    }
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Result<Vec<Fp>, Error> {
        self.status()?;
        let v = crate::active::open(self, xs);
        self.compare_views()?;
        Ok(v)
    }
    fn count(&self) -> u64 {
        self.gates
    }
    fn status(&self) -> Result<(), Error> {
        if self.failed {
            Err(Error::Channel)
        } else {
            Ok(())
        }
    }
}

/// Three-party Unix stream adapter. The caller supplies connected authenticated
/// endpoints in ring order and sets its session deadlines. Echoing the ordered
/// public transcript directly to both peers detects inconsistent broadcasts.
#[cfg(unix)]
pub struct UnixRing {
    index: usize,
    previous: std::os::unix::net::UnixStream,
    next: std::os::unix::net::UnixStream,
}
#[cfg(unix)]
impl UnixRing {
    fn exchange(
        send: &mut std::os::unix::net::UnixStream,
        recv: &mut std::os::unix::net::UnixStream,
        src: &[u64],
        dst: &mut [u64],
    ) -> io::Result<()> {
        use std::io::{Read, Write};
        if src.len() != dst.len() {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        for (xs, ys) in src.chunks(128).zip(dst.chunks_mut(128)) {
            let mut bytes = [0; 1024];
            let frame = &mut bytes[..8 * xs.len()];
            for (b, x) in frame.chunks_exact_mut(8).zip(xs) {
                b.copy_from_slice(&x.to_le_bytes());
            }
            send.write_all(frame)?;
            recv.read_exact(frame)?;
            for (y, b) in ys.iter_mut().zip(frame.chunks_exact(8)) {
                *y = u64::from_le_bytes(b.try_into().unwrap());
            }
        }
        Ok(())
    }
}

#[cfg(unix)]
impl UnixRing {
    pub fn new(
        index: usize,
        previous: std::os::unix::net::UnixStream,
        next: std::os::unix::net::UnixStream,
    ) -> Result<Self, Error> {
        if index >= 3 {
            return Err(Error::Shape);
        }
        Ok(Self {
            index,
            previous,
            next,
        })
    }
}
#[cfg(unix)]
impl Channels for UnixRing {
    fn rotate(&mut self, src: &[u64], dst: &mut [u64]) -> io::Result<()> {
        UnixRing::exchange(&mut self.previous, &mut self.next, src, dst)
    }
    fn rotate_back(&mut self, src: &[u64], dst: &mut [u64]) -> io::Result<()> {
        UnixRing::exchange(&mut self.next, &mut self.previous, src, dst)
    }
    fn broadcast(&mut self, src: &[u64]) -> io::Result<[Vec<u64>; 3]> {
        use dsig_field::keccak::{DOMAIN_TRANSCRIPT, Sponge};
        let mut sizes = [0; 1];
        let n = src.len() as u64;
        self.rotate(&[n], &mut sizes)?;
        if sizes[0] != n {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let mut out = array::from_fn(|_| vec![0; src.len()]);
        out[self.index].copy_from_slice(src);
        self.rotate(src, &mut out[(self.index + 1) % 3])?;
        UnixRing::exchange(
            &mut self.next,
            &mut self.previous,
            src,
            &mut out[(self.index + 2) % 3],
        )?;
        let mut h = Sponge::new(12);
        h.absorb(b"dark-coord/broadcast/v1");
        for words in &out {
            for w in words {
                h.absorb(&w.to_le_bytes());
            }
        }
        let mut digest = [0; 32];
        h.finalize_into(DOMAIN_TRANSCRIPT, &mut digest);
        let own = crate::proof::to_words(&digest);
        let mut next = [0; 4];
        let mut prev = [0; 4];
        self.rotate(&own, &mut next)?;
        UnixRing::exchange(&mut self.next, &mut self.previous, &own, &mut prev)?;
        if next != own[..] || prev != own[..] {
            return Err(io::ErrorKind::InvalidData.into());
        }
        Ok(out)
    }
}
