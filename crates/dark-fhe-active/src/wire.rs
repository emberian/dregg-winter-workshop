// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Byte encodings of every message, so that proof and message sizes are measured on real bytes.
//! Residues modulo `Q5` take five bytes. Decoders reject trailing bytes, out-of-range residues and
//! non-canonical field elements.

use crate::coheld::{BatchCtx, BodyShare, DecCtx, PartialDec};
use crate::decrypt::{Release, RhoComponent};
use crate::party::{ClientInput, ExplicitComponent};
use crate::wf::{BilinearProof, KeygenProof, PublishedKeyShare};
use crate::zq::Q5;
use dark_pouw::xof::Digest;
use dsig_field::ext5::{Ext5, EXT_BYTES};
use dsig_lattice_pcs::commit::AkitaCommitment;
use dsig_lattice_pcs::labrador::{LabradorProof, LabradorRoundProof};
use dsig_lattice_pcs::params::{ColumnKind, COMMIT_WIRE_BYTES};
use dsig_lattice_pcs::prover::AkitaProof;
use dsig_lattice_pcs::ring64::{Ring64Ntt, RING_WIRE_BYTES};
use dsig_lattice_pcs::sumcheck::Deg3RoundMsg;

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

    pub fn ext(&mut self, e: &Ext5) -> &mut Self {
        self.0.extend_from_slice(&e.to_bytes());
        self
    }

    pub fn exts(&mut self, v: &[Ext5]) -> &mut Self {
        self.u32(v.len());
        for e in v {
            self.ext(e);
        }
        self
    }

    pub fn commit(&mut self, c: &AkitaCommitment) -> &mut Self {
        self.0.extend_from_slice(&c.to_wire_bytes());
        self
    }

    pub fn commits(&mut self, v: &[AkitaCommitment]) -> &mut Self {
        self.u32(v.len());
        for c in v {
            self.commit(c);
        }
        self
    }

    pub fn rings(&mut self, v: &[Ring64Ntt]) -> &mut Self {
        self.u32(v.len());
        for r in v {
            self.0.extend_from_slice(&r.to_wire_bytes());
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

    pub fn ext(&mut self) -> Option<Ext5> {
        Ext5::from_bytes(self.take(EXT_BYTES)?.try_into().ok()?)
    }

    pub fn exts(&mut self) -> Option<Vec<Ext5>> {
        let n = self.u32()?;
        (0..n).map(|_| self.ext()).collect()
    }

    pub fn commit(&mut self) -> Option<AkitaCommitment> {
        AkitaCommitment::from_wire_bytes(self.take(COMMIT_WIRE_BYTES)?.try_into().ok()?)
    }

    pub fn commits(&mut self) -> Option<Vec<AkitaCommitment>> {
        let n = self.u32()?;
        (0..n).map(|_| self.commit()).collect()
    }

    pub fn rings(&mut self) -> Option<Vec<Ring64Ntt>> {
        let n = self.u32()?;
        (0..n).map(|_| Ring64Ntt::from_wire_bytes(self.take(RING_WIRE_BYTES)?.try_into().ok()?)).collect()
    }
}

fn enc_e4(e: &mut Enc, v: &[[Ext5; 4]]) {
    e.u32(v.len());
    for q in v {
        for x in q {
            e.ext(x);
        }
    }
}

fn dec_e4(d: &mut Dec) -> Option<Vec<[Ext5; 4]>> {
    let n = d.u32()?;
    (0..n).map(|_| Some([d.ext()?, d.ext()?, d.ext()?, d.ext()?])).collect()
}

fn enc_akita(e: &mut Enc, p: &AkitaProof) {
    assert_eq!(p.kind, ColumnKind::Ternary, "only ternary columns are opened here");
    e.u64(p.weight.expect("ternary openings carry a weight") as u64);
    e.u32(p.sumcheck_msgs.len());
    for m in &p.sumcheck_msgs {
        for x in &m.0 {
            e.ext(x);
        }
    }
    e.exts(&p.sumcheck_p4).ext(&p.sumcheck_final);
    enc_e4(e, &p.tier0_e4);
    for c in &p.t2_folded {
        e.commit(c);
    }
    for v in &p.tier1_e4 {
        enc_e4(e, v);
    }
    for c in &p.t1_folded {
        e.commit(c);
    }
    for lane in &p.eval_rings {
        e.rings(lane);
    }
    let lab = &p.labrador;
    e.commits(&lab.initial_blocks).u32(lab.rounds.len());
    for r in &lab.rounds {
        for lane in &r.laurent_cross {
            e.rings(lane);
        }
        match &r.next_blocks {
            Some(b) => e.u8(1).commits(b),
            None => e.u8(0),
        };
    }
    e.bytes(&lab.final_witness);
}

fn arr3<T>(mut f: impl FnMut() -> Option<T>) -> Option<[T; 3]> {
    Some([f()?, f()?, f()?])
}

fn dec_akita(d: &mut Dec) -> Option<AkitaProof> {
    let weight = Some(d.u64()? as u128);
    let n = d.u32()?;
    let sumcheck_msgs = (0..n).map(|_| Some(Deg3RoundMsg([d.ext()?, d.ext()?, d.ext()?]))).collect::<Option<Vec<_>>>()?;
    let sumcheck_p4 = d.exts()?;
    let sumcheck_final = d.ext()?;
    let tier0_e4 = dec_e4(d)?;
    let t2_folded = arr3(|| d.commit())?;
    let tier1_e4 = arr3(|| dec_e4(d))?;
    let t1_folded = arr3(|| d.commit())?;
    let eval_rings = arr3(|| {
        let v = d.rings()?;
        <[Ring64Ntt; 3]>::try_from(v).ok()
    })?;
    let initial_blocks = d.commits()?;
    let rounds_n = d.u32()?;
    let mut rounds = Vec::new();
    for _ in 0..rounds_n {
        let laurent_cross = arr3(|| d.rings())?;
        let next_blocks = match d.u8()? {
            0 => None,
            1 => Some(d.commits()?),
            _ => return None,
        };
        rounds.push(LabradorRoundProof { laurent_cross, next_blocks });
    }
    let final_witness = d.bytes()?;
    Some(AkitaProof {
        kind: ColumnKind::Ternary,
        weight,
        sumcheck_msgs,
        sumcheck_p4,
        sumcheck_final,
        tier0_e4,
        t2_folded,
        tier1_e4,
        t1_folded,
        eval_rings,
        labrador: LabradorProof { initial_blocks, rounds, final_witness },
    })
}

fn enc_bilinear(e: &mut Enc, b: &BilinearProof) {
    for rounds in [&b.col_rounds, &b.row_rounds] {
        e.u32(rounds.len());
        for r in rounds {
            e.ext(&r[0]).ext(&r[1]);
        }
    }
    e.ext(&b.t_at).ext(&b.w_at);
}

fn dec_bilinear(d: &mut Dec) -> Option<BilinearProof> {
    let mut rounds = || {
        let n = d.u32()?;
        (0..n).map(|_| Some([d.ext()?, d.ext()?])).collect::<Option<Vec<_>>>()
    };
    let (col_rounds, row_rounds) = (rounds()?, rounds()?);
    Some(BilinearProof { col_rounds, row_rounds, t_at: d.ext()?, w_at: d.ext()? })
}

pub fn keygen_proof_bytes(p: &KeygenProof) -> Vec<u8> {
    let mut e = Enc::default();
    e.ext(&p.v_s);
    enc_bilinear(&mut e, &p.sc_s);
    enc_bilinear(&mut e, &p.sc_ez);
    enc_akita(&mut e, &p.open_s);
    enc_akita(&mut e, &p.open_ez);
    e.0
}

pub fn keygen_proof_from(b: &[u8]) -> Option<KeygenProof> {
    let mut d = Dec::new(b);
    let p = KeygenProof { v_s: d.ext()?, sc_s: dec_bilinear(&mut d)?, sc_ez: dec_bilinear(&mut d)?, open_s: dec_akita(&mut d)?, open_ez: dec_akita(&mut d)? };
    d.finish()?;
    Some(p)
}

pub fn key_share_bytes(ks: &PublishedKeyShare) -> Vec<u8> {
    let mut e = Enc::default();
    e.u8(ks.owner as u8).commit(&ks.s_root).commit(&ks.ez_root).q5s(&ks.p);
    e.0
}

pub fn key_share_from(b: &[u8]) -> Option<PublishedKeyShare> {
    let mut d = Dec::new(b);
    let ks = PublishedKeyShare { owner: d.u8()? as usize, s_root: d.commit()?, ez_root: d.commit()?, p: d.q5s()? };
    d.finish()?;
    (ks.owner < 3).then_some(ks)
}

pub fn component_bytes(c: &ExplicitComponent) -> Vec<u8> {
    let mut e = Enc::default();
    e.u8(c.owner as u8).q5s(&c.s).q5s(&c.e);
    e.0
}

pub fn component_from(b: &[u8]) -> Option<ExplicitComponent> {
    let mut d = Dec::new(b);
    let c = ExplicitComponent { owner: d.u8()? as usize, s: d.q5s()?, e: d.q5s()? };
    d.finish()?;
    (c.owner < 3).then_some(c)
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
    e.q5s(&c.own[0]).q5s(&c.own[1]).q5s(&c.held[0]).q5s(&c.held[1]);
    e.0
}

pub fn client_input_from(b: &[u8]) -> Option<ClientInput> {
    let mut d = Dec::new(b);
    let c = ClientInput { own: [d.q5s()?, d.q5s()?], held: [d.q5s()?, d.q5s()?] };
    d.finish()?;
    Some(c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wf::{commit_key, prove_key_share, sample_key_error, verify_key_share, WfParams};
    use dark_pouw::bonsai_ternary_pouw::Mlwe5Key;

    #[test]
    fn keygen_proof_and_key_share_round_trip_and_reject_damage() {
        let k = 6;
        let params = WfParams::setup(k, &[3u8; 32]).unwrap();
        let s = Mlwe5Key::keygen_share(k, 1, &[9u8; 32]);
        let e = sample_key_error(&[9u8; 32], 1, k);
        let st = commit_key(&params, 1, &s, &[1u8; 32]).unwrap();
        let (ks, pf) = prove_key_share(&params, &st, &s, &e, &[5u8; 32], &[2u8; 32]).unwrap();
        let bytes = keygen_proof_bytes(&pf);
        let back = keygen_proof_from(&bytes).unwrap();
        assert_eq!(back, pf);
        assert_eq!(verify_key_share(&params, &[5u8; 32], &ks, &back), Ok(()));
        assert_eq!(key_share_from(&key_share_bytes(&ks)).unwrap(), ks);
        assert!(keygen_proof_from(&bytes[..bytes.len() - 1]).is_none());
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(keygen_proof_from(&longer).is_none());
        // A residue of `Q5` or more is not decoded.
        let mut enc = Enc::default();
        enc.q5s(&[Q5]);
        assert!(Dec::new(&enc.0).q5s().is_none());
    }
}
