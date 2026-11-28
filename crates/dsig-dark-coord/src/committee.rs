//! Role-local protocol over caller-provided authenticated private ring links
//! and a consistent public bulletin board. Each instance starts with an OS
//! seed, sending it only to the preceding role. Roles never share a master seed.
use crate::Error;
use crate::circuit::{Circuit, Replicated, Shares, open};
use dsig_field::Fp;
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use std::{array, io};

pub trait Channels {
    /// Send the words to (i+2)%3 and receive the same number from (i+1)%3.
    /// Implementations must support simultaneous send/receive and propagate abort.
    fn rotate(&mut self, send: &[u64], recv: &mut [u64]) -> io::Result<()>;
    /// Consistent broadcast of PUBLIC data, returned in authenticated party order.
    fn broadcast(&mut self, words: &[u64]) -> io::Result<[Vec<u64>; 3]>;
}

pub struct Role<L> {
    pub(crate) index: usize,
    links: L,
    tapes: [XofRng; 2],
    failed: bool,
    gates: u64,
}

pub(crate) trait Physical: Circuit<W = Shares<u64>> {
    fn products<const N: usize>(
        &mut self,
        a: [Shares<u64>; N],
        b: [Shares<u64>; N],
    ) -> [Shares<u64>; N] {
        array::from_fn(|i| self.and(a[i], b[i]))
    }
    fn reveal(&mut self, w: Shares<u64>) -> u64;
    fn reveal_vec(&mut self, ws: &[Shares<u64>]) -> Vec<u64> {
        ws.iter().map(|&w| self.reveal(w)).collect()
    }
    fn coin_fp(&mut self) -> Shares<Fp>;
    fn mul_fp_vec(&mut self, a: &[Shares<Fp>], b: &[Shares<Fp>]) -> Vec<Shares<Fp>>;
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Vec<Fp>;
    fn count(&self) -> u64;
    fn status(&self) -> Result<(), Error>;
}
impl Physical for Replicated {
    fn reveal(&mut self, w: Shares<u64>) -> u64 {
        open(w)
    }
    fn coin_fp(&mut self) -> Shares<Fp> {
        Shares(array::from_fn(|i| self.tapes[i].fp()))
    }
    fn mul_fp_vec(&mut self, a: &[Shares<Fp>], b: &[Shares<Fp>]) -> Vec<Shares<Fp>> {
        assert_eq!(a.len(), b.len());
        self.gates += a.len() as u64;
        a.iter()
            .zip(b)
            .map(|(x, y)| {
                let r: [Fp; 3] = array::from_fn(|i| self.tapes[i].fp());
                Shares(array::from_fn(|i| {
                    let j = (i + 1) % 3;
                    x.0[i] * (y.0[i] + y.0[j]) + x.0[j] * y.0[i] + (r[i] - r[j])
                }))
            })
            .collect()
    }
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Vec<Fp> {
        xs.iter().map(|w| w.0[0] + w.0[1] + w.0[2]).collect()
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
            XofRng::from_seed(bytes)
        });
        Ok(Self {
            index,
            links,
            tapes,
            failed: false,
            gates: 0,
        })
    }
    fn rotate_one(&mut self, x: u64) -> u64 {
        let mut y = [0];
        if !self.failed && self.links.rotate(&[x], &mut y).is_err() {
            self.failed = true;
        }
        y[0]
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
    fn reveal(&mut self, w: Shares<u64>) -> u64 {
        let local = w.0[self.index];
        let peer = w.0[(self.index + 1) % 3];
        local ^ peer ^ self.rotate_one(peer)
    }
    fn reveal_vec(&mut self, ws: &[Shares<u64>]) -> Vec<u64> {
        let j = (self.index + 1) % 3;
        let send: Vec<u64> = ws.iter().map(|w| w.0[j]).collect();
        let mut recv = vec![0u64; ws.len()];
        if !self.failed && !ws.is_empty() && self.links.rotate(&send, &mut recv).is_err() {
            self.failed = true;
        }
        ws.iter()
            .zip(recv)
            .map(|(w, third)| w.0[self.index] ^ w.0[j] ^ third)
            .collect()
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
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Vec<Fp> {
        let j = (self.index + 1) % 3;
        let send: Vec<u64> = xs.iter().map(|w| w.0[j].value()).collect();
        let mut recv = vec![0u64; xs.len()];
        if !self.failed && !xs.is_empty() && self.links.rotate(&send, &mut recv).is_err() {
            self.failed = true;
        }
        xs.iter()
            .zip(recv)
            .map(|(w, third)| w.0[self.index] + w.0[j] + Fp::new(third % P))
            .collect()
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
