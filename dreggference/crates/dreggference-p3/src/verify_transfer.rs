//! Verify the actual rate-8 S03 wire from the public statement alone.
//! Reconstruct the omitted PCS inputs, ordered salts and pruned Merkle paths.
use super::{
    F, ONE as I, PLAN, RATE, ZERO as Z, decode as field, draw, hash, p3_native_hiding,
    p3_native_pcs, p3_native_ring, p3_native_trace, p3_native_wire, round, salted,
};
use p3_binary_field::Poly64 as K;
use p3_merkle_tree::{MerkleCap, PrunedMerklePaths};
use p3_multilinear_util::poly::Poly;
use p3_sumcheck::{
    SumcheckData,
    ring_switch::bits::{BitRingSwitchDeferredProof, ClaimElements},
};
use p3_whir::{QueryOpenings, SharedProofOpening, WhirProof, WhirRoundProof};
type Paths = (Vec<Vec<Vec<K>>>, PrunedMerklePaths<u8, 32>);
use std::collections::BTreeSet;
type Result<T> = std::result::Result<T, String>;
struct Cursor<'a>(&'a [u8]);
impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (x, rest) = self.0.split_at_checked(n).ok_or("truncated packet")?;
        self.0 = rest;
        Ok(x)
    }
    fn fields(&mut self, n: usize) -> Result<Vec<F>> {
        Ok(self.take(24 * n)?.chunks_exact(24).map(field).collect())
    }
    fn base(&mut self, n: usize) -> Result<Vec<K>> {
        Ok(self
            .take(n * 8)?
            .chunks_exact(8)
            .map(|b| K::from_le_bytes(b.try_into().unwrap()))
            .collect())
    }
    fn sumcheck(&mut self, n: usize) -> Result<SumcheckData<K, F>> {
        Ok(SumcheckData {
            polynomial_evaluations: self
                .fields(n * 2)?
                .chunks_exact(2)
                .map(|p| [p[0], p[1]])
                .collect(),
            pow_witnesses: vec![],
        })
    }
}
fn siblings(indices: &[u32], depth: usize) -> usize {
    let mut set: BTreeSet<_> = indices.iter().copied().collect();
    let mut n = 0;
    for _ in 0..depth {
        let parents: BTreeSet<_> = set.iter().map(|i| i >> 1).collect();
        n += 2 * parents.len() - set.len();
        set = parents;
    }
    n
}

pub(crate) fn verify(statement: &[u8; 352], proof: &[u8]) -> Result<()> {
    let plan_bytes = PLAN;
    let program = &super::program()[..];
    let rate = RATE;
    let plan = p3_native_trace::Plan::parse(plan_bytes).map_err(str::to_owned)?;
    // This parser derives challenges and exact pruned frontier lengths. Its
    // masking rank diagnostic is deliberately NOT called or used as acceptance.
    let (meta, draws, indices, n0, n1) =
        p3_native_hiding::transcript(plan_bytes, program, statement, proof, rate, true)
            .map_err(|e| format!("packet binding/framing: {e:?}"))?;
    let mut c = Cursor(proof);
    let root: [u8; 32] = c.take(32)?.try_into().unwrap();
    let mut state = salted::digest::<4>(&[program, statement, &root].concat());
    let r: Vec<_> = (0..22).map(|_| draw(&mut state, &[])).collect();
    let mut claim = Z;
    let mut u = Vec::new();
    for j in 0..22 {
        let msg = c.fields(if j == 0 { 5 } else { 3 })?;
        let t = draw(&mut state, &msg);
        if j == 0 && (t == Z || t == I) {
            return Err("Boolean first gate challenge".into());
        }
        claim = round(claim, &msg, t);
        u.push(t);
    }
    let abc = c.fields(3)?;
    let eq = r.iter().zip(&u).fold(I, |a, (&r, &u)| a * (I + r + u));
    let mask = claim + eq * (abc[0] * abc[1] + abc[2]);
    let gamma = draw(&mut state, &abc);
    let eta = draw(&mut state, &[]);
    let mut base = abc[0] + gamma * (abc[1] + gamma * abc[2]) + eta * mask;
    let mut scale = I;
    let mut v = Vec::new();
    for j in 0..23 {
        let msg = c.fields(if j == 0 { 1 } else { 2 })?;
        let t = draw(&mut state, &msg);
        base = round(base, &msg, t);
        scale *= t;
        v.push(t);
    }
    v.rotate_left(1);
    let public: Vec<_> = statement
        .chunks_exact(8)
        .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
        .collect();
    let value = c.fields(1)?[0];
    let (constant, weight) = p3_native_wire::evaluate(&plan, &public, &u, gamma, eta, &v);
    if base + scale * constant != weight * value {
        return Err("outer wiring terminal".into());
    }
    if meta[..22] != u || meta[22] != gamma || meta[23] != eta || meta[24..] != v {
        return Err("inconsistent challenge derivation".into());
    }
    v.reverse(); // Upstream opening uses most-significant coordinate first.
    let body = c.take(3256)?;
    let mut b = Cursor(body);
    let tensor = b.base(192)?.try_into().map_err(|_| "tensor shape")?;
    let reduction = BitRingSwitchDeferredProof {
        claims: vec![ClaimElements {
            tensor,
            successor: None,
        }],
    };
    let initial_ood_answers = b.fields(1)?;
    let initial_sumcheck = b.sumcheck(4)?;
    let mut headers = Vec::new();
    for _ in 0..2 {
        let cap: [u8; 32] = b.take(32)?.try_into().unwrap();
        headers.push((MerkleCap::new(vec![cap]), b.fields(1)?, b.sumcheck(4)?));
    }
    let final_poly = Some(Poly::new(b.fields(32)?));
    let final_sumcheck = Some(b.sumcheck(5)?);
    if !b.0.is_empty() {
        return Err("PCS body framing".into());
    }
    {
        let sent = c.take(3624)?;
        let mut input = p3_native_pcs::fields(&[value]);
        input.extend(p3_native_pcs::fields(&v));
        input.extend_from_slice(&body[..1536]);
        input.extend(p3_native_pcs::fields(&draws));
        let expected = p3_native_ring::advice(&input, hash).ok_or("ring advice construction")?;
        if sent != expected {
            return Err("folded ring advice".into());
        }
    }
    let counts = [n0, n1, indices.len() - n0 - n1];
    // Wire order is all rows, all salts, then all frontiers. Every size
    // comes from the pinned schedule and locally rederived query indices.
    let mut rows = Cursor(c.take(128 * n0 + 384 * (counts[1] + counts[2]))?);
    let mut salts = Cursor(c.take(8 * salted::SALT * indices.len())?);
    let mut at = 0;
    let mut query = |j: usize| -> Result<QueryOpenings<K, F, Paths>> {
        let n = counts[j];
        let count = siblings(&indices[at..at + n], rate + [13, 11, 10][j]);
        at += n;
        let salt_rows = (0..n)
            .map(|_| Ok(vec![salts.base(salted::SALT)?]))
            .collect::<Result<_>>()?;
        let sibling_hashes = c
            .take(32 * count)?
            .chunks_exact(32)
            .map(|h| h.try_into().unwrap())
            .collect();
        let proof = (salt_rows, PrunedMerklePaths { sibling_hashes });
        if j == 0 {
            let rows = (0..n).map(|_| rows.base(16)).collect::<Result<_>>()?;
            Ok(QueryOpenings::Base(SharedProofOpening { rows, proof }))
        } else {
            let rows = (0..n).map(|_| rows.fields(16)).collect::<Result<_>>()?;
            Ok(QueryOpenings::Extension(SharedProofOpening { rows, proof }))
        }
    };
    let mut rounds = Vec::new();
    for (j, (cap, ood_answers, sumcheck)) in headers.into_iter().enumerate() {
        rounds.push(WhirRoundProof {
            commitment: Some(cap),
            ood_answers,
            sumcheck,
            pow_witness: K::new(0),
            openings: query(j)?,
        });
    }
    let final_openings = query(2)?;
    if !c.0.is_empty() || !rows.0.is_empty() || !salts.0.is_empty() {
        return Err("trailing proof bytes".into());
    }
    let opening = salted::Proof {
        reduction,
        opening: WhirProof {
            initial_ood_answers,
            initial_sumcheck,
            rounds,
            final_poly,
            final_pow_witness: K::new(0),
            final_openings,
            final_sumcheck,
        },
    };
    p3_native_pcs::verify_transfer(root, &v, value, &opening, [program, statement].concat())
}
