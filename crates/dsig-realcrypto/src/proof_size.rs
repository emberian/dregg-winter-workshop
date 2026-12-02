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
use dsig_piop::zk::WhirOpenings;
use dsig_whir::Opening;
use dsig_whir::pair::PairProof;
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

fn opening_parts(o: &Opening) -> (usize, usize, usize, usize) {
    (8 * o.base.len(), EXT * o.ext.len(), SALT * o.salts.len(), DIGEST * o.siblings.len())
}

/// The pair opening: per commitment its round 0, then the rounds of the stacked oracle. Its
/// length is reported as the batch's, with `psi` at zero.
fn pair_lines(out: &mut String, p: &PairProof) -> usize {
    let total = p.to_bytes().len();
    let _ = writeln!(out, "  pair WHIR (batch and psi): {total} bytes, {} rounds after round 0", p.rounds.len());
    let mut counted = 0;
    for (x, name) in ["batch", "psi"].into_iter().enumerate() {
        let (base, ext, salts, sib) = opening_parts(&p.opening0[x]);
        let msgs = 4 + EXT * p.ood[x].len() + 4 + 2 * EXT * p.sumcheck0[x].len() + 1 + p.mask0[x].map_or(0, |_| EXT) + 16;
        counted += base + ext + salts + sib + msgs;
        let _ = writeln!(out, "    {name} round 0: base {base} | ext {ext} | salts {salts} | siblings {sib} | messages {msgs}");
    }
    counted += DIGEST + 4 + EXT * p.g_ood.len() + 4 + 4 + EXT * p.final_poly.len();
    for (i, r) in p.rounds.iter().enumerate() {
        let (_, ext, _, sib) = opening_parts(&r.opening);
        let msgs = 4 + 2 * EXT * r.sumcheck.len() + 1 + 1 + r.next_root.map_or(0, |_| DIGEST) + 4 + EXT * r.next_ood.len() + 16;
        counted += ext + sib + msgs;
        let _ = writeln!(out, "    G round {}: fold {} | ext {ext} | siblings {sib} | messages {msgs}", i + 1, r.sumcheck.len());
    }
    assert_eq!(counted, total, "pair WHIR: the parts must add up to its encoding");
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
    let (batch, psi) = match &proof.whir {
        WhirOpenings::Separate { batch, psi } => {
            (whir_lines(&mut lines, "batch WHIR", batch), psi.as_ref().map_or(0, |p| whir_lines(&mut lines, "psi WHIR", p)))
        }
        WhirOpenings::Pair(pp) => (pair_lines(&mut lines, pp), 0),
        WhirOpenings::Ring71Tail(tp) => {
            let n = tp.to_packed_bytes().len();
            let _ = writeln!(lines, "  WHIR-R0 + Ring71 tail: {n} B");
            (n, 0)
        }
    };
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
