// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Byte encodings of every message, so that message sizes are measured on real bytes.
//! Residues modulo `Q5` take five bytes. Decoders reject trailing bytes, out-of-range residues and
//! non-canonical field elements.

use crate::coheld::{BatchCtx, BodyShare, DecCtx, PartialDec};
use crate::decrypt::{Release, RhoComponent};
use crate::party::ClientInput;
use crate::zq::Q5;
use dark_pouw::xof::Digest;

#[derive(Default)]
pub struct Enc(pub Vec<u8>);

impl Enc {
    pub fn u8(&mut self, v: u8) -> &mut Self {
        self.0.push(v);
        self
    }

    pub fn u32(&mut self, v: usize) -> &mut Self {
        self.0.extend_from_slice(&u32::try_from(v).expect("length fits u32").to_le_bytes());
        self
    }

    pub fn u64(&mut self, v: u64) -> &mut Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub fn digest(&mut self, d: &Digest) -> &mut Self {
        self.0.extend_from_slice(d);
        self
    }

    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u32(b.len());
        self.0.extend_from_slice(b);
        self
    }

    /// Residues modulo `Q5`, five bytes each.
    pub fn q5s(&mut self, v: &[u64]) -> &mut Self {
        self.u32(v.len());
        for &x in v {
            self.0.extend_from_slice(&x.to_le_bytes()[..5]);
        }
        self
    }

    pub fn i64s(&mut self, v: &[i64]) -> &mut Self {
        self.u32(v.len());
        for &x in v {
            self.0.extend_from_slice(&x.to_le_bytes());
        }
        self
    }

    pub fn i32s(&mut self, v: &[i32]) -> &mut Self {
        self.u32(v.len());
        for &x in v {
            self.0.extend_from_slice(&x.to_le_bytes());
        }
        self
    }
}

pub struct Dec<'a> {
    b: &'a [u8],
}

impl<'a> Dec<'a> {
    pub fn new(b: &'a [u8]) -> Self {
        Self { b }
    }

    pub fn finish(self) -> Option<()> {
        self.b.is_empty().then_some(())
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.b.len() < n {
            return None;
        }
        let (head, tail) = self.b.split_at(n);
        self.b = tail;
        Some(head)
    }

    pub fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    pub fn u32(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)
    }

    pub fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }

    pub fn digest(&mut self) -> Option<Digest> {
        self.take(32)?.try_into().ok()
    }

    pub fn bytes(&mut self) -> Option<Vec<u8>> {
        let n = self.u32()?;
        Some(self.take(n)?.to_vec())
    }

    pub fn q5s(&mut self) -> Option<Vec<u64>> {
        let n = self.u32()?;
        let raw = self.take(n.checked_mul(5)?)?;
        let out: Vec<u64> = raw
            .chunks_exact(5)
            .map(|c| {
                let mut w = [0u8; 8];
                w[..5].copy_from_slice(c);
                u64::from_le_bytes(w)
            })
            .collect();
        out.iter().all(|&v| v < Q5).then_some(out)
    }

    pub fn i64s(&mut self) -> Option<Vec<i64>> {
        let n = self.u32()?;
        Some(self.take(n.checked_mul(8)?)?.chunks_exact(8).map(|c| i64::from_le_bytes(c.try_into().unwrap())).collect())
    }

    pub fn i32s(&mut self) -> Option<Vec<i32>> {
        let n = self.u32()?;
        Some(self.take(n.checked_mul(4)?)?.chunks_exact(4).map(|c| i32::from_le_bytes(c.try_into().unwrap())).collect())
    }
}

fn enc_batch(e: &mut Enc, c: &BatchCtx) {
    e.digest(&c.key_id).digest(&c.seed_a).u64(c.batch).u32(c.t);
}

fn dec_batch(d: &mut Dec) -> Option<BatchCtx> {
    Some(BatchCtx { key_id: d.digest()?, seed_a: d.digest()?, batch: d.u64()?, t: d.u32()? })
}

fn enc_dec_ctx(e: &mut Enc, c: &DecCtx) {
    enc_batch(e, &c.batch);
    e.digest(&c.ct_digest).digest(&c.w_digest);
}

fn dec_dec_ctx(d: &mut Dec) -> Option<DecCtx> {
    Some(DecCtx { batch: dec_batch(d)?, ct_digest: d.digest()?, w_digest: d.digest()? })
}

pub fn body_bytes(m: &BodyShare) -> Vec<u8> {
    let mut e = Enc::default();
    e.u8(m.owner as u8);
    enc_batch(&mut e, &m.ctx);
    e.q5s(&m.body);
    e.0
}

pub fn body_from(b: &[u8]) -> Option<BodyShare> {
    let mut d = Dec::new(b);
    let m = BodyShare { owner: d.u8()? as usize, ctx: dec_batch(&mut d)?, body: d.q5s()? };
    d.finish()?;
    (m.owner < 3).then_some(m)
}

pub fn partial_bytes(m: &PartialDec) -> Vec<u8> {
    let mut e = Enc::default();
    e.u8(m.owner as u8);
    enc_dec_ctx(&mut e, &m.ctx);
    e.q5s(&m.d);
    e.0
}

pub fn partial_from(b: &[u8]) -> Option<PartialDec> {
    let mut d = Dec::new(b);
    let m = PartialDec { owner: d.u8()? as usize, ctx: dec_dec_ctx(&mut d)?, d: d.q5s()? };
    d.finish()?;
    (m.owner < 3).then_some(m)
}

pub fn release_bytes(r: &Release) -> Vec<u8> {
    let mut e = Enc::default();
    e.u8(r.from as u8);
    enc_dec_ctx(&mut e, &r.ctx);
    e.q5s(&r.v_pub).u32(r.rho.len());
    for c in &r.rho {
        e.u8(c.owner as u8).u8(c.holder as u8).q5s(&c.rho);
    }
    e.0
}

pub fn release_from(b: &[u8]) -> Option<Release> {
    let mut d = Dec::new(b);
    let (from, ctx, v_pub) = (d.u8()? as usize, dec_dec_ctx(&mut d)?, d.q5s()?);
    let n = d.u32()?;
    let rho = (0..n).map(|_| Some(RhoComponent { owner: d.u8()? as usize, holder: d.u8()? as usize, rho: d.q5s()? })).collect::<Option<Vec<_>>>()?;
    d.finish()?;
    (from < 3 && rho.iter().all(|c| c.owner < 3 && c.holder < 3)).then_some(Release { from, ctx, v_pub, rho })
}

pub fn client_input_bytes(c: &ClientInput) -> Vec<u8> {
    let mut e = Enc::default();
    e.q5s(&c.own).q5s(&c.held);
    e.0
}

pub fn client_input_from(b: &[u8]) -> Option<ClientInput> {
    let mut d = Dec::new(b);
    let c = ClientInput { own: d.q5s()?, held: d.q5s()? };
    d.finish()?;
    Some(c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coheld::BatchCtx;

    #[test]
    fn body_share_round_trips_and_damaged_frames_are_rejected() {
        let m = BodyShare { owner: 2, ctx: BatchCtx { key_id: [1; 32], seed_a: [2; 32], batch: 7, t: 2 }, body: vec![0, 5, Q5 - 1, 9] };
        let b = body_bytes(&m);
        assert_eq!(body_from(&b), Some(m));
        assert!(body_from(&b[..b.len() - 1]).is_none());
        let mut longer = b.clone();
        longer.push(0);
        assert!(body_from(&longer).is_none());
        // A residue of `Q5` or more is not decoded.
        let mut enc = Enc::default();
        enc.q5s(&[Q5]);
        assert!(Dec::new(&enc.0).q5s().is_none());
    }
}
