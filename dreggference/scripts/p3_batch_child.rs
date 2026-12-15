//! Complete public DirectP3Lab packet verifier. No private trace or live vault state.
//! Raw packets begin with the commitment root, with no DWW envelope marker.
//! Reconstructs the canonical upstream PCS proof, verifies it, and recomputes
//! all folded-ring advice. This is native verification, not a compression proof.
#![allow(dead_code)]
mod p3_native_hiding;
mod p3_native_pcs;
mod p3_native_ring;
mod p3_native_trace;
mod p3_native_wire;
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_keccak::Keccak256Hash;
use p3_symmetric::CryptographicHasher;
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::Path, time::Instant};
const Z: F = F::new([K::new(0); 3]);
const I: F = F::new([K::new(1), K::new(0), K::new(0)]);
type Result<T> = std::result::Result<T, String>;
fn hash(bytes: &[u8]) -> [u8; 32] {
    Keccak256Hash.hash_slice(bytes)
}
fn field(b: &[u8]) -> F {
    F::new(core::array::from_fn(|i| {
        K::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())
    }))
}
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
    fn sumcheck(&mut self, n: usize) -> Result<Value> {
        let f = self.fields(2 * n)?;
        Ok(
            json!({"polynomial_evaluations":f.chunks_exact(2).collect::<Vec<_>>(),"pow_witnesses":[]}),
        )
    }
}
fn draw(state: &mut [u8; 32], msg: &[F]) -> F {
    *state = hash(&[state.as_slice(), &p3_native_pcs::fields(msg)].concat());
    field(state)
}
fn round(s: F, msg: &[F], t: F) -> F {
    let p = msg[1..].iter().rev().fold(Z, |a, &x| a * t + x);
    let c1 = msg[1..].iter().fold(s, |a, &x| a + x);
    msg[0] + t * (c1 + t * p)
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
/// Verify a public packet under the caller-pinned plan and profile. Does not
/// authorize a payment: roots, nullifiers, reserves, scope and routing remain
/// live application/vault checks. Timings include native reconstruction.
pub fn verify(
    plan_bytes: &[u8],
    program: &[u8],
    statement: &[u8],
    proof: &[u8],
    rate: usize,
    folded: bool,
) -> Result<Value> {
    let start = Instant::now();
    let plan = p3_native_trace::Plan::parse(plan_bytes).map_err(str::to_owned)?;
    // This parser derives challenges and exact pruned frontier lengths. Its
    // masking rank diagnostic is deliberately NOT called or used as acceptance.
    let (meta, draws, indices, n0, n1) =
        p3_native_hiding::transcript(plan_bytes, program, statement, proof, rate, folded)
            .map_err(|e| format!("packet binding/framing: {e:?}"))?;
    let mut c = Cursor(proof);
    let root: [u8; 32] = c.take(32)?.try_into().unwrap();
    let mut state = hash(&[program, statement, &root].concat());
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
    let outer_ms = start.elapsed().as_secs_f64() * 1000.;
    let body = c.take(3256)?;
    let mut b = Cursor(body);
    let tensor: Vec<_> = b
        .take(1536)?
        .chunks_exact(8)
        .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
        .collect();
    let initial_ood = b.fields(1)?;
    let initial_sc = b.sumcheck(4)?;
    let mut rounds = Vec::new();
    for _ in 0..2 {
        let cap = b.take(32)?.to_vec();
        let ood = b.fields(1)?;
        let sc = b.sumcheck(4)?;
        rounds.push(json!({"commitment":{"cap":[cap],"_marker":null},"ood_answers":ood,"pow_witness":0,"sumcheck":sc}));
    }
    let final_poly = b.fields(32)?;
    let final_sc = b.sumcheck(5)?;
    if !b.0.is_empty() {
        return Err("PCS body framing".into());
    }
    let ring_start = Instant::now();
    if folded {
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
    let ring_ms = ring_start.elapsed().as_secs_f64() * 1000.;
    let counts = [n0, n1, indices.len() - n0 - n1];
    let mut rows = Vec::new();
    for (j, &n) in counts.iter().enumerate() {
        let raw = c.take(n * if j == 0 { 128 } else { 384 })?;
        let row = if j == 0 {
            json!(
                raw.chunks_exact(128)
                    .map(|row| row
                        .chunks_exact(8)
                        .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
                        .collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            )
        } else {
            json!(
                raw.chunks_exact(384)
                    .map(|row| row.chunks_exact(24).map(field).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            )
        };
        rows.push(row);
    }
    let mut queries = Vec::new();
    let mut sibling_counts = Vec::new();
    let mut at = 0;
    for (j, &n) in counts.iter().enumerate() {
        let count = siblings(&indices[at..at + n], rate + [13, 11, 10][j]);
        at += n;
        sibling_counts.push(count);
        let hashes: Vec<_> = c
            .take(32 * count)?
            .chunks_exact(32)
            .map(|x| x.to_vec())
            .collect();
        let q = json!({"rows":rows[j],"proof":{"sibling_hashes":hashes}});
        queries.push(if j == 0 {
            json!({"Base":q})
        } else {
            json!({"Extension":q})
        });
    }
    if !c.0.is_empty() {
        return Err("trailing proof bytes".into());
    }
    rounds[0]["openings"] = queries[0].clone();
    rounds[1]["openings"] = queries[1].clone();
    let raw = json!({"reduction":{"claims":[{"tensor":tensor,"successor":null}]},"opening":{
        "initial_ood_answers":initial_ood,"initial_sumcheck":initial_sc,"rounds":rounds,
        "final_poly":[final_poly,null],"final_pow_witness":0,"final_openings":queries[2],"final_sumcheck":final_sc}});
    let opening: p3_binary_pcs::whir::preset::keccak64::OpeningProof =
        serde_json::from_value(raw).map_err(|e| format!("PCS reconstruction: {e}"))?;
    let canonical = postcard::to_allocvec(&opening).map_err(|e| e.to_string())?;
    let pcs_start = Instant::now();
    p3_native_pcs::verify(root, rate, &v, value, &canonical)
        .map_err(|e| format!("PCS verification: {e}"))?;
    Ok(
        json!({"valid":true,"rate":rate,"folded":folded,"bytes":proof.len(),"outer_ms":outer_ms,"ring_ms":ring_ms,
        "pcs_ms":pcs_start.elapsed().as_secs_f64()*1000.,"total_ms":start.elapsed().as_secs_f64()*1000.,"query_counts":counts,"sibling_counts":sibling_counts,"live_vault_checked":false}),
    )
}
fn read(path: &Path, name: &str) -> Result<Vec<u8>> {
    std::fs::read(path.join(format!("{name}.bin"))).map_err(|e| e.to_string())
}
fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let plan = std::fs::read(
        args.next()
            .ok_or("usage: child PLAN RATE FOLDED PACKET...")?,
    )
    .map_err(|e| e.to_string())?;
    let rate: usize = args
        .next()
        .ok_or("rate missing")?
        .parse()
        .map_err(|_| "invalid rate")?;
    let folded = match args.next().as_deref() {
        Some("1") => true,
        Some("0") => false,
        _ => return Err("folded must be 0 or 1".into()),
    };
    let mut seen = 0;
    for path in args {
        let dir = Path::new(&path);
        let report = verify(
            &plan,
            &read(dir, "program")?,
            &read(dir, "public")?,
            &read(dir, "proof")?,
            rate,
            folded,
        )?;
        println!("{}", json!({"packet":path,"report":report}));
        seen += 1;
    }
    if seen == 0 {
        return Err("no packets supplied".into());
    }
    Ok(())
}
