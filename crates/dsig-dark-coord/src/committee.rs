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
    tapes: [crate::circuit::RandTape; 2],
    failed: bool,
    deviated: bool,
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
        v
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
        v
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
            crate::circuit::RandTape::from_seed(bytes)
        });
        Ok(Self {
            index,
            links,
            tapes,
            failed: false,
            deviated: false,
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
    /// Draw two replicated 32-byte seeds from `(tapes[0], tapes[1])` so that custodians `i` and
    /// `(i + 2) % 3` derive the exact same seed `seed_i` while custodian `(i + 1) % 3` never sees it.
    pub(crate) fn tape_seeds(&mut self) -> [[u8; 32]; 2] {
        array::from_fn(|t| {
            let mut seed = [0u8; 32];
            for chunk in seed.chunks_exact_mut(8) {
                chunk.copy_from_slice(&self.tapes[t].next_u64().to_le_bytes());
            }
            seed
        })
    }
    /// Replicated-shared uniform `Ext5` coin unknown to any single custodian.
    pub(crate) fn coin_ext5(&mut self) -> Shares<dsig_field::Ext5> {
        let mut w = Shares([dsig_field::Ext5::ZERO; 3]);
        w.0[self.index] = self.tapes[0].ext5();
        w.0[(self.index + 1) % 3] = self.tapes[1].ext5();
        w
    }
    /// Complete a replicated vector `(own = V_i, next = V_{(i+1)%3})` and compare view digests
    /// immediately across all three custodians, aborting with `Error::Deviation` on any mismatch.
    pub(crate) fn open_replicated_words(
        &mut self,
        own: &[u64],
        next: &[u64],
    ) -> Result<[Vec<u64>; 3], Error> {
        self.status()?;
        if own.len() != next.len() {
            return Err(Error::Shape);
        }
        let i = self.index;
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        let mut recv = vec![0u64; own.len()];
        if !own.is_empty() && self.links.rotate(next, &mut recv).is_err() {
            self.failed = true;
            return Err(Error::Channel);
        }
        self.views.0.extend(recv.iter().copied());
        self.views.1.extend(own.iter().copied());
        self.compare_views()?;
        let mut out: [Vec<u64>; 3] = array::from_fn(|_| Vec::new());
        out[i] = own.to_vec();
        out[j] = next.to_vec();
        out[k] = recv;
        Ok(out)
    }
    /// Open replicated `Ext5` shares with immediate view-chain verification.
    pub(crate) fn open_replicated_ext5(
        &mut self,
        xs: &[Shares<dsig_field::Ext5>],
    ) -> Result<Vec<dsig_field::Ext5>, Error> {
        let i = self.index;
        let j = (i + 1) % 3;
        let mut own_w = Vec::with_capacity(xs.len() * 5);
        let mut next_w = Vec::with_capacity(xs.len() * 5);
        for x in xs {
            for l in x.0[i].0 {
                own_w.push(l.value());
            }
            for l in x.0[j].0 {
                next_w.push(l.value());
            }
        }
        let all = self.open_replicated_words(&own_w, &next_w)?;
        let unpack = |ws: &[u64]| -> Result<Vec<dsig_field::Ext5>, Error> {
            ws.chunks_exact(5)
                .map(|c| {
                    let mut a = [Fp::ZERO; 5];
                    for (idx, &v) in c.iter().enumerate() {
                        if v >= P {
                            return Err(Error::Deviation);
                        }
                        a[idx] = Fp::new(v);
                    }
                    Ok(dsig_field::Ext5(a))
                })
                .collect()
        };
        let v0 = unpack(&all[0])?;
        let v1 = unpack(&all[1])?;
        let v2 = unpack(&all[2])?;
        Ok((0..xs.len()).map(|m| v0[m] + v1[m] + v2[m]).collect())
    }
    /// Raw single-rotation replicated `Ext5` dot products `<a_t, b_t>` (unverified; caller MUST
    /// verify via [`Self::verified_dot_ext5_batch`] before opening any dependent value).
    fn raw_dot_ext5_batch(
        &mut self,
        pairs: &[(&[Shares<dsig_field::Ext5>], &[Shares<dsig_field::Ext5>])],
    ) -> Result<Vec<Shares<dsig_field::Ext5>>, Error> {
        self.status()?;
        let i = self.index;
        let j = (i + 1) % 3;
        let mut send_e = Vec::with_capacity(pairs.len());
        let mut send_w = Vec::with_capacity(pairs.len() * 5);
        for &(a, b) in pairs {
            if a.len() != b.len() {
                return Err(Error::Shape);
            }
            let mut acc = self.zero_sum_ext();
            for (x, y) in a.iter().zip(b) {
                acc += x.0[i] * (y.0[i] + y.0[j]) + x.0[j] * y.0[i];
            }
            send_e.push(acc);
            for l in acc.0 {
                send_w.push(l.value());
            }
        }
        let mut recv_w = vec![0u64; send_w.len()];
        if !send_w.is_empty() && self.links.rotate(&send_w, &mut recv_w).is_err() {
            self.failed = true;
            return Err(Error::Channel);
        }
        let mut out = Vec::with_capacity(pairs.len());
        for (t, chunk) in recv_w.chunks_exact(5).enumerate() {
            let mut limbs = [Fp::ZERO; 5];
            for (idx, &v) in chunk.iter().enumerate() {
                if v >= P {
                    return Err(Error::Deviation);
                }
                limbs[idx] = Fp::new(v);
            }
            let mut sh = Shares([dsig_field::Ext5::ZERO; 3]);
            sh.0[i] = send_e[t];
            sh.0[j] = dsig_field::Ext5(limbs);
            out.push(sh);
        }
        Ok(out)
    }
    /// Actively-secure 304-bit verified replicated `Ext5` dot-product batch (`Dsig.DarkCoord.CollabProverPrivacy`).
    ///
    /// Computes `z_t = <a_t, b_t>` and verifies every product BEFORE returning by masking `a_t`
    /// with a fresh one-time replicated random vector `u_t` (`w_t = <u_t, b_t>`), opening
    /// `d_t = chi * a_t + u_t` with view-chain comparison, and verifying
    /// `chi * z_t + w_t - <d_t, b_t> == 0`. Any nonzero error `e_z` escapes with probability at
    /// most `1 / |Ext5| < 2^-304`, and `d_t` is uniform and independent of `(a_t, b_t)`.
    pub(crate) fn verified_dot_ext5_batch(
        &mut self,
        pairs: &[(&[Shares<dsig_field::Ext5>], &[Shares<dsig_field::Ext5>])],
    ) -> Result<Vec<Shares<dsig_field::Ext5>>, Error> {
        let i = self.index;
        let j = (i + 1) % 3;
        let zs = self.raw_dot_ext5_batch(pairs)?;
        let us: Vec<Vec<Shares<dsig_field::Ext5>>> = pairs
            .iter()
            .map(|&(a, _)| (0..a.len()).map(|_| self.coin_ext5()).collect())
            .collect();
        let u_pairs: Vec<(&[Shares<dsig_field::Ext5>], &[Shares<dsig_field::Ext5>])> = us
            .iter()
            .zip(pairs)
            .map(|(u, &(_, b))| (u.as_slice(), b))
            .collect();
        let ws = self.raw_dot_ext5_batch(&u_pairs)?;
        let chi_sh = self.coin_ext5();
        let chi = self.open_replicated_ext5(&[chi_sh])?[0];

        let total_len: usize = pairs.iter().map(|&(a, _)| a.len()).sum();
        let mut d_sh = Vec::with_capacity(total_len);
        for (&(a, _), u) in pairs.iter().zip(&us) {
            for (x, r) in a.iter().zip(u) {
                let mut sh = Shares([dsig_field::Ext5::ZERO; 3]);
                sh.0[i] = chi * x.0[i] + r.0[i];
                sh.0[j] = chi * x.0[j] + r.0[j];
                d_sh.push(sh);
            }
        }
        // View-checked opening of `d` BEFORE `check` prevents `<delta, b>` leakage.
        let d_pub = self.open_replicated_ext5(&d_sh)?;

        let mut checks_sh = Vec::with_capacity(pairs.len());
        let mut off = 0usize;
        for (t, &(_, b)) in pairs.iter().enumerate() {
            let mut db_i = dsig_field::Ext5::ZERO;
            let mut db_j = dsig_field::Ext5::ZERO;
            for (m, y) in b.iter().enumerate() {
                let dm = d_pub[off + m];
                db_i += dm * y.0[i];
                db_j += dm * y.0[j];
            }
            off += b.len();
            let mut chk = Shares([dsig_field::Ext5::ZERO; 3]);
            chk.0[i] = chi * zs[t].0[i] + ws[t].0[i] - db_i;
            chk.0[j] = chi * zs[t].0[j] + ws[t].0[j] - db_j;
            checks_sh.push(chk);
        }
        let checks = self.open_replicated_ext5(&checks_sh)?;
        if checks.iter().any(|&v| v != dsig_field::Ext5::ZERO) {
            return Err(Error::Deviation);
        }
        Ok(zs)
    }
    #[cfg(all(test, unix))]
    pub(crate) fn links_mut(&mut self) -> &mut L {
        &mut self.links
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
        v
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
                w.0[i] = Fp::from_canonical(si).unwrap_or_else(|| {
                    self.deviated = true;
                    Fp::ZERO
                });
                w.0[j] = Fp::from_canonical(rj).unwrap_or_else(|| {
                    self.deviated = true;
                    Fp::ZERO
                });
                w
            })
            .collect()
    }
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Result<Vec<Fp>, Error> {
        self.status()?;
        let v = crate::active::open(self, xs);
        self.compare_views()?;
        v
    }
    fn count(&self) -> u64 {
        self.gates
    }
    fn status(&self) -> Result<(), Error> {
        if self.failed {
            Err(Error::Channel)
        } else if self.deviated {
            Err(Error::Deviation)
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

#[cfg(all(test, unix))]
pub(crate) struct TamperRing {
    pub inner: UnixRing,
    pub rotates: usize,
    /// Optional `(rotate_index, word_index)` at which this custodian flips one bit
    /// (keeping values canonical mod `P`) on its outgoing `rotate` payload.
    pub flip_on_rotate: Option<(usize, usize)>,
}

#[cfg(all(test, unix))]
impl TamperRing {
    pub(crate) fn new(inner: UnixRing, flip_on_rotate: Option<(usize, usize)>) -> Self {
        Self {
            inner,
            rotates: 0,
            flip_on_rotate,
        }
    }
}

#[cfg(all(test, unix))]
impl Channels for TamperRing {
    fn rotate(&mut self, src: &[u64], dst: &mut [u64]) -> io::Result<()> {
        let call = self.rotates;
        self.rotates += 1;
        if let Some((target, word_idx)) = self.flip_on_rotate
            && call == target
            && word_idx < src.len()
        {
            let mut tampered = src.to_vec();
            tampered[word_idx] = if tampered[word_idx] == P - 1 {
                0
            } else {
                tampered[word_idx] ^ 1
            };
            return self.inner.rotate(&tampered, dst);
        }
        self.inner.rotate(src, dst)
    }
    fn rotate_back(&mut self, src: &[u64], dst: &mut [u64]) -> io::Result<()> {
        self.inner.rotate_back(src, dst)
    }
    fn broadcast(&mut self, src: &[u64]) -> io::Result<[Vec<u64>; 3]> {
        self.inner.broadcast(src)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use dsig_field::Ext5;
    use dsig_field::rng::XofRng;
    use std::os::unix::net::UnixStream;
    use std::thread;

    fn make_tamper_rings(flip_p0: Option<(usize, usize)>) -> [TamperRing; 3] {
        let (s0_next, s1_prev) = UnixStream::pair().unwrap();
        let (s1_next, s2_prev) = UnixStream::pair().unwrap();
        let (s2_next, s0_prev) = UnixStream::pair().unwrap();
        [
            TamperRing::new(UnixRing::new(0, s0_prev, s0_next).unwrap(), flip_p0),
            TamperRing::new(UnixRing::new(1, s1_prev, s1_next).unwrap(), None),
            TamperRing::new(UnixRing::new(2, s2_prev, s2_next).unwrap(), None),
        ]
    }

    fn share_ext5_vec(xs: &[Ext5], rng: &mut XofRng) -> [Vec<Shares<Ext5>>; 3] {
        let mut by_party: [Vec<Shares<Ext5>>; 3] = array::from_fn(|_| Vec::with_capacity(xs.len()));
        for &x in xs {
            let s0 = Ext5(array::from_fn(|_| rng.fp()));
            let s1 = Ext5(array::from_fn(|_| rng.fp()));
            let s2 = x - s0 - s1;
            let all = [s0, s1, s2];
            for p in 0..3 {
                let mut sh = Shares([Ext5::ZERO; 3]);
                sh.0[p] = all[p];
                sh.0[(p + 1) % 3] = all[(p + 1) % 3];
                by_party[p].push(sh);
            }
        }
        by_party
    }

    #[test]
    fn open_replicated_words_rejects_forwarded_share_tamper() {
        let mut rng = XofRng::from_seed([0x21; 32]);
        let secret = [0x1122_3344_5566_7788u64, 0x99aa_bbcc_ddee_ff00u64];
        let mut by_party: [(Vec<u64>, Vec<u64>); 3] = array::from_fn(|_| (Vec::new(), Vec::new()));
        let mut expected_shares: [Vec<u64>; 3] = array::from_fn(|_| Vec::new());
        for &w in &secret {
            let s0 = rng.next_u64();
            let s1 = rng.next_u64();
            let s2 = w ^ s0 ^ s1;
            let all = [s0, s1, s2];
            for p in 0..3 {
                expected_shares[p].push(all[p]);
                by_party[p].0.push(all[p]);
                by_party[p].1.push(all[(p + 1) % 3]);
            }
        }

        // Honest opening recovers exact replicated shares and XOR secret.
        let rings = make_tamper_rings(None);
        let handles: Vec<_> = rings
            .into_iter()
            .zip(by_party.clone())
            .enumerate()
            .map(|(p, (ring, (own, next)))| {
                thread::spawn(move || {
                    let mut role = Role::new(p, ring).unwrap();
                    role.open_replicated_words(&own, &next)
                })
            })
            .collect();
        for h in handles {
            let opened = h.join().unwrap().unwrap();
            assert_eq!(opened, expected_shares);
            let rec: Vec<u64> = (0..secret.len())
                .map(|k| opened[0][k] ^ opened[1][k] ^ opened[2][k])
                .collect();
            assert_eq!(rec, secret);
        }

        // Flipping 1 bit in party 0's forwarded share during `open_replicated_words`
        // aborts all 3 custodians with `Error::Deviation`.
        let rings = make_tamper_rings(None);
        let handles: Vec<_> = rings
            .into_iter()
            .zip(by_party)
            .enumerate()
            .map(|(p, (ring, (own, next)))| {
                thread::spawn(move || {
                    let mut role = Role::new(p, ring).unwrap();
                    if p == 0 {
                        let base = role.links_mut().rotates;
                        role.links_mut().flip_on_rotate = Some((base, 0));
                    }
                    role.open_replicated_words(&own, &next)
                })
            })
            .collect();
        for h in handles {
            assert_eq!(h.join().unwrap(), Err(Error::Deviation));
        }
    }

    #[test]
    fn verified_dot_ext5_batch_rejects_active_product_and_opening_tamper() {
        let mut rng = XofRng::from_seed([0x77; 32]);
        let rand_vec = |rng: &mut XofRng| -> Vec<Ext5> {
            (0..5)
                .map(|_| Ext5(array::from_fn(|_| rng.fp())))
                .collect()
        };
        let a0 = rand_vec(&mut rng);
        let b0 = rand_vec(&mut rng);
        let a1 = rand_vec(&mut rng);
        let b1 = rand_vec(&mut rng);
        let expected = [
            a0.iter().zip(&b0).fold(Ext5::ZERO, |s, (&x, &y)| s + x * y),
            a1.iter().zip(&b1).fold(Ext5::ZERO, |s, (&x, &y)| s + x * y),
        ];

        let sa0 = share_ext5_vec(&a0, &mut rng);
        let sb0 = share_ext5_vec(&b0, &mut rng);
        let sa1 = share_ext5_vec(&a1, &mut rng);
        let sb1 = share_ext5_vec(&b1, &mut rng);

        let run = |flip_offset_p0: Option<usize>| -> [Result<Vec<Ext5>, Error>; 3] {
            let rings = make_tamper_rings(None);
            let handles: Vec<_> = (0..3)
                .zip(rings)
                .map(|(p, ring)| {
                    let (va0, vb0, va1, vb1) = (
                        sa0[p].clone(),
                        sb0[p].clone(),
                        sa1[p].clone(),
                        sb1[p].clone(),
                    );
                    thread::spawn(move || {
                        let mut role = Role::new(p, ring)?;
                        if p == 0
                            && let Some(off) = flip_offset_p0
                        {
                            let base = role.links_mut().rotates;
                            role.links_mut().flip_on_rotate = Some((base + off, 0));
                        }
                        let zs = role.verified_dot_ext5_batch(&[(&va0, &vb0), (&va1, &vb1)])?;
                        role.open_replicated_ext5(&zs)
                    })
                })
                .collect();
            let mut out: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
            let r2 = out.pop().unwrap();
            let r1 = out.pop().unwrap();
            let r0 = out.pop().unwrap();
            [r0, r1, r2]
        };

        // Honest execution matches exact Ext5 inner products.
        for res in run(None) {
            assert_eq!(res.unwrap(), expected);
        }

        // Rotate schedule inside `verified_dot_ext5_batch` (relative to `base`):
        //   0: `raw_dot_ext5_batch` for `zs = <a, b>`
        //   1: `raw_dot_ext5_batch` for `ws = <u, b>`
        //   2: `open_replicated_ext5` for `chi`
        //   3: `open_replicated_ext5` for `d = chi * a + u`
        //   4: `open_replicated_ext5` for `checks = chi * z + w - <d, b>`
        // Tampering ANY of offsets 0..5 must abort every custodian with `Error::Deviation`
        // BEFORE the caller ever reaches `open_replicated_ext5(&zs)`.
        for target_off in 0..5 {
            let results = run(Some(target_off));
            for (p, res) in results.iter().enumerate() {
                assert_eq!(
                    *res,
                    Err(Error::Deviation),
                    "party {p} did not abort on verified_dot_ext5_batch rotate offset {target_off}"
                );
            }
        }
    }
}
