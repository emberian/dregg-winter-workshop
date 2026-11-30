//! Where the bytes of a hiding-mode PIOP proof go: one line per part of
//! [`ZkPiopProof::to_bytes`], and per WHIR opening one line per round split into base fiber
//! values, extension values (zero-knowledge mask values in round 0, fiber values later), salts,
//! Merkle siblings and the round's own messages (sumcheck polynomials, mask claim, next root,
//! out-of-domain answers, length prefixes).
//!
//! The breakdown is measurement only: it reads the public fields of a proof and asserts that the
//! parts it prints add up to `to_bytes().len()`.

use std::fmt::Write as _;

use dsig_piop::ZkPiopProof;
use dsig_whir::WhirProof;

const EXT: usize = 40;
const DIGEST: usize = 50;
const SALT: usize = 32;

fn whir_lines(out: &mut String, name: &str, p: &WhirProof) -> usize {
    let total = p.to_bytes().len();
    let mut counted = 4 + EXT * p.ood.len() + 4 + 4 + EXT * p.final_poly.len();
    let _ = writeln!(out, "  {name}: {total} bytes, {} rounds, final poly {} coefficients", p.rounds.len(), p.final_poly.len());
    for (i, r) in p.rounds.iter().enumerate() {
        let o = &r.opening;
        let base = 8 * o.base.len();
        let ext = EXT * o.ext.len();
        let salts = SALT * o.salts.len();
        let sib = DIGEST * o.siblings.len();
        let msgs = 4 + 2 * EXT * r.sumcheck.len()
            + 1
            + r.mask_claim.map_or(0, |_| EXT)
            + 1
            + r.next_root.map_or(0, |_| DIGEST)
            + 4
            + EXT * r.next_ood.len()
            + 16;
        counted += base + ext + salts + sib + msgs;
        let fold = r.sumcheck.len();
        let leaves = if o.base.is_empty() { o.ext.len() >> fold } else { o.base.len() >> fold };
        let _ = writeln!(
            out,
            "    round {i}: fold {fold} | {leaves} leaves | base {base} | ext {ext} | salts {salts} | siblings {sib} ({} digests) | messages {msgs}",
            o.siblings.len(),
        );
    }
    assert_eq!(counted, total, "{name}: the WHIR parts must add up to its encoding");
    total
}

/// A multi-line report of `proof`'s bytes by part.
pub fn breakdown(label: &str, proof: &ZkPiopProof) -> String {
    let total = proof.to_bytes().len();
    let mut out = String::new();
    let sc_bytes = |rounds: &[Vec<dsig_field::Ext5>], evals: usize| -> usize {
        EXT + 4 + rounds.iter().map(|r| 4 + EXT * r.len()).sum::<usize>() + 4 + EXT * evals
    };
    let zc: usize = proof
        .zerochecks
        .iter()
        .map(|z| sc_bytes(&z.sumcheck.rounds, z.sumcheck.mask_evals.len()) + 4 + EXT * z.committed_evals.len())
        .sum();
    let ic: usize = proof
        .inv_checks
        .iter()
        .map(|c| sc_bytes(&c.sumcheck.rounds, c.sumcheck.mask_evals.len()) + 8 + EXT * (c.committed_evals.len() + c.psi_evals.len()))
        .sum();
    let cc: usize = proof.channel_check.as_ref().map_or(0, |c| {
        sc_bytes(&c.sumcheck.rounds, c.sumcheck.mask_evals.len())
            + 4
            + c.table_evals.iter().map(|(a, b)| 8 + EXT * (a.len() + b.len())).sum::<usize>()
    });
    let _ = writeln!(out, "{label}: proof {total} bytes");
    let mut lines = String::new();
    let batch = whir_lines(&mut lines, "batch WHIR", &proof.batch_whir_proof);
    let psi = proof.psi_whir_proof.as_ref().map_or(0, |p| whir_lines(&mut lines, "psi WHIR", p));
    let rest = total.checked_sub(batch + psi + zc + ic + cc).expect("the counted parts exceed the proof's encoding");
    let pct = |x: usize| 100.0 * x as f64 / total as f64;
    let _ = writeln!(
        out,
        "  WHIR batch {batch} ({:.1}%) | WHIR psi {psi} ({:.1}%) | zerochecks {zc} ({:.1}%) | inverse checks {ic} ({:.1}%) | channel {cc} ({:.1}%) | commitments, anchor, prefixes {rest}",
        pct(batch),
        pct(psi),
        pct(zc),
        pct(ic),
        pct(cc),
    );
    out.push_str(&lines);
    out
}
