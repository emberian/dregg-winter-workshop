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
use dsig_whir::pair::PairProof;
use dsig_whir::{Opening, RoundProof, WhirProof};

const EXT: usize = 40;
const DIGEST: usize = 50;
const SALT: usize = 32;

fn pow_nonces_bytes(nonces: &[u64]) -> usize {
    if nonces.is_empty() { 0 } else { 4 + 8 * nonces.len() }
}

fn round_parts(r: &RoundProof) -> (usize, usize, usize, usize, usize) {
    let (base, ext, salts, sib) = opening_parts(&r.opening);
    let msgs = 4 + 2 * EXT * r.sumcheck.len()
        + 1
        + r.mask_claim.map_or(0, |_| EXT)
        + 1
        + r.next_root.map_or(0, |_| DIGEST)
        + 4
        + EXT * r.next_ood.len()
        + 16;
    (base, ext, salts, sib, msgs)
}

fn whir_lines(out: &mut String, name: &str, p: &WhirProof) -> usize {
    let total = p.to_bytes().len();
    let pow = pow_nonces_bytes(&p.pow_nonces);
    let mut counted = 4 + EXT * p.ood.len() + 4 + 4 + EXT * p.final_poly.len() + pow;
    let _ = writeln!(
        out,
        "  {name}: {total} bytes, {} rounds, final poly {} coefficients, pow nonces {} ({pow} B)",
        p.rounds.len(),
        p.final_poly.len(),
        p.pow_nonces.len(),
    );
    for (i, r) in p.rounds.iter().enumerate() {
        let o = &r.opening;
        let (base, ext, salts, sib, msgs) = round_parts(r);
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

/// The pair opening: per commitment its round 0, optional prefix rounds and remainder opening,
/// then the rounds of the stacked oracle and PoW nonces. Its length is reported as the batch's,
/// with `psi` at zero.
fn pair_lines(out: &mut String, p: &PairProof) -> usize {
    let total = p.to_bytes().len();
    let pow = pow_nonces_bytes(&p.pow_nonces);
    let _ = writeln!(
        out,
        "  pair WHIR (batch and psi): {total} bytes, {} prefix rounds, {} rounds after merge, pow nonces {} ({pow} B)",
        p.prefix_rounds.len(),
        p.rounds.len(),
        p.pow_nonces.len(),
    );
    let mut counted = 0;
    for (x, name) in ["batch", "psi"].into_iter().enumerate() {
        let (base, ext, salts, sib) = opening_parts(&p.opening0[x]);
        let msgs = 4 + EXT * p.ood[x].len() + 4 + 2 * EXT * p.sumcheck0[x].len() + 1 + p.mask0[x].map_or(0, |_| EXT) + 16;
        counted += base + ext + salts + sib + msgs;
        let _ = writeln!(out, "    {name} round 0: base {base} | ext {ext} | salts {salts} | siblings {sib} | messages {msgs}");
    }
    counted += 4; // `prefix_rounds.len()`
    for (i, r) in p.prefix_rounds.iter().enumerate() {
        let (base, ext, salts, sib, msgs) = round_parts(r);
        counted += base + ext + salts + sib + msgs;
        let _ = writeln!(
            out,
            "    prefix round {}: fold {} | base {base} | ext {ext} | salts {salts} | siblings {sib} | messages {msgs}",
            i + 1,
            r.sumcheck.len(),
        );
    }
    counted += 1; // `rem_opening` presence flag
    if let Some(rm) = &p.rem_opening {
        let (base, ext, salts, sib) = opening_parts(&rm.opening0);
        let msgs = 4 + EXT * rm.ood.len() + 4 + 2 * EXT * rm.sumcheck0.len() + 1 + rm.mask0.map_or(0, |_| EXT) + 16;
        counted += base + ext + salts + sib + msgs;
        let _ = writeln!(out, "    rem round 0: base {base} | ext {ext} | salts {salts} | siblings {sib} | messages {msgs}");
    }
    counted += DIGEST + 4 + EXT * p.g_ood.len() + 4 + 4 + EXT * p.final_poly.len() + pow;
    for (i, r) in p.rounds.iter().enumerate() {
        let (base, ext, salts, sib, msgs) = round_parts(r);
        counted += base + ext + salts + sib + msgs;
        let _ = writeln!(
            out,
            "    G round {}: fold {} | base {base} | ext {ext} | salts {salts} | siblings {sib} | messages {msgs}",
            i + 1,
            r.sumcheck.len(),
        );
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
        WhirOpenings::Pair(pp) => {
            let unpacked = pair_lines(&mut lines, pp);
            if proof.unified.is_some() {
                let packed = pp.to_packed_bytes().len();
                let _ = writeln!(lines, "  pair WHIR (61-bit packed): {packed} B (unpacked {unpacked} B)");
                (packed, 0)
            } else {
                (unpacked, 0)
            }
        }
        WhirOpenings::Ring71Tail(tp) => {
            let n = tp.to_packed_bytes().len();
            let root_b = tp.root_g.to_wire_bytes().len();
            let outerlab_b = tp.outerlab_proof.wire_bytes();
            let _ = writeln!(lines, "  WHIR-R0 + Ring71 tail (61-bit packed): {n} B (root_g {root_b} B, outerlab {outerlab_b} B)");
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

#[cfg(test)]
mod tests {
    use dsig_field::rng::XofRng;
    use dsig_field::{Ext5, Fp, Transcript};
    use dsig_whir::pair::{PairParams, open_pair_with_rem};
    use dsig_whir::{WhirParams, commit, open};

    use super::*;

    fn eval_mle(table: &[Fp], z: &[Ext5]) -> Ext5 {
        dsig_field::poly::mle_eval_base(table, z)
    }

    #[test]
    fn whir_lines_counts_default_pow_nonces() {
        let mut rng = XofRng::from_seed([0xA1; 32]);
        let params = WhirParams::new(10, true).expect("10-var ZK WHIR params");
        let table: Vec<Fp> = (0..(1 << 10)).map(|_| rng.fp()).collect();
        let (comm, state) = commit(&params, &table, &mut rng);
        let z: Vec<Ext5> = (0..10).map(|_| rng.ext5()).collect();
        let v = eval_mle(&table, &z);
        let mut tr = Transcript::new(b"proof-size-whir");
        let proof = open(&params, state, &[(z, v)], &mut tr).expect("open");
        assert!(!proof.pow_nonces.is_empty(), "default WHIR carries PoW nonces");
        let mut out = String::new();
        assert_eq!(whir_lines(&mut out, "batch", &proof), proof.to_bytes().len());

        let zk = ZkPiopProof {
            batch_commit: comm,
            batch_rem_commit: None,
            psi_commit: None,
            zerochecks: Vec::new(),
            inv_checks: Vec::new(),
            channel_check: None,
            anchor_eval: None,
            batch_rem_anchor: None,
            whir: WhirOpenings::Separate { batch: proof, psi: None },
            phase2: None,
            unified: None,
        };
        let report = breakdown("separate-test", &zk);
        assert!(report.contains("pow nonces"));
    }

    #[test]
    fn pair_lines_counts_prefix_rounds_rem_opening_and_pow_nonces() {
        let mut saw_prefix = false;
        let mut saw_rem = false;
        for (na, nb, nrem) in [(16usize, 11usize, None), (15, 13, Some(12))] {
            let mut rng = XofRng::from_seed([(na + nb) as u8; 32]);
            let pp = PairParams::staggered_with_grinding(na, nb, nrem, 8).expect("staggered");
            let ta: Vec<Fp> = (0..(1 << na)).map(|_| rng.fp()).collect();
            let tb: Vec<Fp> = (0..(1 << nb)).map(|_| rng.fp()).collect();
            let (ca, sa) = commit(&pp.single(), &ta, &mut rng);
            let (cb, sb) = commit(&pp.b_single(), &tb, &mut rng);
            let za: Vec<Ext5> = (0..na).map(|_| rng.ext5()).collect();
            let zb: Vec<Ext5> = (0..nb).map(|_| rng.ext5()).collect();
            let va = eval_mle(&ta, &za);
            let vb = eval_mle(&tb, &zb);
            let (cr, rem_st, rem_cls) = match nrem {
                Some(nr) => {
                    let tr_tbl: Vec<Fp> = (0..(1 << nr)).map(|_| rng.fp()).collect();
                    let (cr, sr) = commit(&pp.rem_single().expect("rem"), &tr_tbl, &mut rng);
                    let zr: Vec<Ext5> = (0..nr).map(|_| rng.ext5()).collect();
                    let vr = eval_mle(&tr_tbl, &zr);
                    (Some(cr), Some(sr), Some(vec![(zr, vr)]))
                }
                None => (None, None, None),
            };
            let mut tr = Transcript::new(b"proof-size-pair");
            let proof = open_pair_with_rem(
                &pp,
                sa,
                sb,
                [&[(za, va)], &[(zb, vb)]],
                rem_st.map(|st| (st, rem_cls.as_ref().unwrap().as_slice())),
                &mut tr,
            )
            .expect("open_pair_with_rem");
            assert!(!proof.pow_nonces.is_empty(), "staggered pair has pow_nonces");
            saw_prefix |= !proof.prefix_rounds.is_empty();
            saw_rem |= proof.rem_opening.is_some();

            let mut out = String::new();
            assert_eq!(pair_lines(&mut out, &proof), proof.to_bytes().len());

            let zk = ZkPiopProof {
                batch_commit: ca,
                batch_rem_commit: cr,
                psi_commit: Some(cb),
                zerochecks: Vec::new(),
                inv_checks: Vec::new(),
                channel_check: None,
                anchor_eval: None,
                batch_rem_anchor: None,
                whir: WhirOpenings::Pair(proof),
                phase2: None,
                unified: None,
            };
            let report = breakdown("pair-test", &zk);
            assert!(report.contains("pow nonces"));
        }
        assert!(saw_prefix, "exercised prefix_rounds");
        assert!(saw_rem, "exercised rem_opening");
    }
}
