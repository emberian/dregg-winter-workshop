//! One staged OuterLab over concatenated MPF1 openings. Experimental, non-hiding.
//! See docs/foundations/norm-batch.md. This is not an MPF1 wire format.
//! Each optional input JL block checks squared norm <= 256 B². OuterLab
//! starts with squared budget K B². Its existing 256/30 extraction sizing
//! is unchanged for measurement. The one-block 128-bit theorem in PikkuFold
//! gives 256/27.37 instead. Standard128 names the plan, not a security result.
use dsig_field::{fp::Fp, rng::SplitMix64, transcript::Transcript};
use dsig_lattice_pcs::{
    jl::{JL_COPIES, JL_ROWS, JlMatrix},
    micro_payment_fold::{
        MicroPaymentCrs, MicroPaymentInstance as Row, MicroPaymentPlan, PaymentFoldMode,
    },
    outer_lab::{
        ExtraTrace, OuterJlMsg, OuterLabCrs, OuterLabPlan, OuterLabProof, absorb_round0_commit,
        commit_round0, pack_l2_witness, prove_after_round0_jl, prove_round0_jl, unpack_l2_witness,
        verify_after_round0_jl, verify_round0_jl,
    },
    ring71::{
        DEG71, Ring71Coeff as R, Ring71Ntt as N, SecurityTier, dot71, fp_from_signed,
        sample_uniform71,
    },
};
use std::time::Instant;

const NROW: usize = 16;
const B2: u128 = (NROW * DEG71 * 16) as u128;

struct Batch {
    rows: Vec<Row>,
    crs: MicroPaymentCrs,
    plan: OuterLabPlan,
    reps: usize,
}

impl Batch {
    fn start(&self) -> Transcript {
        let mut tr = Transcript::new(b"norm-batch/v1");
        tr.absorb(b"row-repetitions", &[self.reps as u8]);
        tr.absorb(b"count", &(self.rows.len() as u64).to_le_bytes());
        self.crs.absorb_into(&mut tr);
        for row in &self.rows {
            for x in &row.commit {
                tr.absorb(b"t", &x.to_wire_bytes());
            }
            tr.absorb(b"y", &row.rhs.to_wire_bytes());
            for x in &row.lane {
                tr.absorb(
                    b"lane",
                    &x.0.iter()
                        .flat_map(|c| c.value().to_le_bytes())
                        .collect::<Vec<_>>(),
                );
            }
        }
        tr
    }

    fn matrix(&self, tr: &mut Transcript) -> Option<JlMatrix> {
        tr.absorb(b"row-jl", &[]);
        (self.reps > 0).then(|| JlMatrix::sample_reps(tr, 0, NROW * DEG71, self.reps))
    }

    // One shared beta and independently weighted rows per copy. All draws
    // follow BOTH the row messages and the ordinary round-zero projection.
    fn extra(&self, tr: &mut Transcript, pi: &Option<JlMatrix>, p: &[i64]) -> Vec<ExtraTrace> {
        let Some(pi) = pi else { return vec![] };
        tr.absorb(b"extra-masks", &[]);
        let beta: Vec<Vec<Fp>> = (0..JL_COPIES)
            .map(|_| (0..pi.rows()).map(|_| tr.challenge_fp()).collect())
            .collect();
        let basis = pi.combine_all(&beta);
        p.chunks_exact(pi.rows())
            .enumerate()
            .map(|(i, row)| {
                let r: [Fp; JL_COPIES] = std::array::from_fn(|_| tr.challenge_fp());
                ExtraTrace {
                    offset_rings: i * NROW,
                    weights: std::array::from_fn(|t| basis[t].iter().map(|b| *b * r[t]).collect()),
                    targets: std::array::from_fn(|t| {
                        row.iter()
                            .zip(&beta[t])
                            .fold(Fp::ZERO, |a, (&x, &b)| a + fp_from_signed(x) * b)
                            * r[t]
                    }),
                }
            })
            .collect()
    }

    // The staged API leaves inclusion of the entire merged JL lane to us.
    // Give every public equation and every trace ring its own field weight.
    fn claim(
        &self,
        tr: &mut Transcript,
        jl: &OuterJlMsg,
        ws: &[Vec<Fp>; JL_COPIES],
    ) -> (Vec<N>, R) {
        let mut lane = vec![N::ZERO; self.plan.round0_padded_len()];
        let mut y = R::ZERO;
        for (row, block) in self.rows.iter().zip(lane.chunks_exact_mut(NROW)) {
            for (l, rhs) in self
                .crs
                .a_mat
                .iter()
                .zip(&row.commit)
                .chain(std::iter::once((&row.lane, &row.rhs)))
            {
                let a = sample_uniform71(tr, b"row-equation");
                y = y.add(&a.mul(rhs));
                let an = a.to_ntt();
                for (dst, x) in block.iter_mut().zip(l) {
                    dst.add_assign(&an.mul(x).reduce().to_ntt());
                }
            }
        }
        for (w, e) in ws.iter().zip(&jl.trace_elems) {
            let g = sample_uniform71(tr, b"trace-equation");
            y = y.add(&g.mul(e));
            for (dst, chunk) in lane.iter_mut().zip(w.chunks_exact(DEG71)) {
                dst.add_assign(&g.mul(&R::coeff_dual(chunk.try_into().unwrap())).to_ntt());
            }
        }
        (lane, y)
    }

    fn prove(&self, witness: &[R], opposite_errors: bool) -> (Vec<u8>, [u8; 32]) {
        let mut tr = self.start();
        let c = commit_round0(&self.crs.outer_crs, &self.plan, &mut tr, witness.to_vec());
        let pi = self.matrix(&mut tr);
        let mut p = vec![];
        if let Some(m) = &pi {
            for row in witness.chunks_exact(NROW) {
                let z: Vec<_> = row.iter().flat_map(|x| x.centered()).collect();
                p.extend(m.project(&z).into_iter().map(|x| i64::try_from(x).unwrap()));
            }
            // Negative control. Preserve every column sum and generate a
            // fresh proof, including all downstream transcript challenges.
            if opposite_errors {
                p[0] += 1;
                p[m.rows()] -= 1;
            }
        }
        assert!(within(&p));
        let data = if p.is_empty() {
            vec![]
        } else {
            pack_l2_witness(&p).unwrap()
        };
        tr.absorb(b"row-projections", &data);
        let (jl, ws) =
            prove_round0_jl(&self.plan, &mut tr, &c, |tr| self.extra(tr, &pi, &p)).unwrap();
        let (lane, y) = self.claim(&mut tr, &jl, &ws);
        let proof = prove_after_round0_jl(
            &self.crs.outer_crs,
            &self.plan,
            &mut tr,
            c,
            jl,
            lane,
            y,
            None,
        )
        .unwrap();
        let mut wire = (data.len() as u32).to_le_bytes().to_vec();
        wire.extend(data);
        wire.extend(proof.to_bytes());
        (wire, tr.challenge_bytes32())
    }

    fn verify(&self, wire: &[u8]) -> Option<[u8; 32]> {
        let len = u32::from_le_bytes(wire.get(..4)?.try_into().ok()?) as usize;
        let (data, body) = wire.get(4..)?.split_at_checked(len)?;
        let proof = OuterLabProof::from_bytes(&self.plan, body)?;
        let mut tr = self.start();
        absorb_round0_commit(&self.plan, &mut tr, &proof).ok()?;
        let pi = self.matrix(&mut tr);
        let p = if self.reps == 0 {
            if !data.is_empty() {
                return None;
            }
            vec![]
        } else {
            unpack_l2_witness(data, self.rows.len() * self.reps * JL_ROWS)?
        };
        if !within(&p) {
            return None;
        }
        tr.absorb(b"row-projections", data);
        let jl = &proof.rounds[0].jl;
        let ws = verify_round0_jl(&self.plan, &mut tr, jl, |tr| self.extra(tr, &pi, &p)).ok()?;
        let (lane, y) = self.claim(&mut tr, jl, &ws);
        verify_after_round0_jl(
            &self.crs.outer_crs,
            &self.plan,
            &mut tr,
            lane,
            y,
            &proof,
            None,
        )
        .ok()?;
        Some(tr.challenge_bytes32())
    }
}

fn within(p: &[i64]) -> bool {
    p.chunks(JL_ROWS).all(|row| {
        row.len() == JL_ROWS
            && row.iter().fold(0u128, |s, &x| {
                s.saturating_add((x as i128 * x as i128) as u128)
            }) <= 256 * B2
    })
}

fn main() {
    for k in [16, 64] {
        let mp =
            MicroPaymentPlan::build_standard_128(k, NROW, PaymentFoldMode::HeterogeneousLanes, B2)
                .unwrap();
        let plan =
            OuterLabPlan::build_for_tier(k * NROW, k as u128 * B2, SecurityTier::Standard128)
                .unwrap();
        let mut crs = MicroPaymentCrs::setup(&mp, [0x42; 32]);
        crs.outer_crs = OuterLabCrs::setup(&plan, [0x43; 32]);
        let mut rng = SplitMix64::new(0x5011_CAFE);
        let lanes: Vec<Vec<N>> = (0..k + 2)
            .map(|_| {
                (0..NROW)
                    .map(|_| R(std::array::from_fn(|_| rng.fp())).to_ntt())
                    .collect()
            })
            .collect();
        let witness: Vec<_> = (0..k * NROW)
            .map(|_| {
                R(std::array::from_fn(|_| {
                    fp_from_signed((rng.next_u64() % 9) as i64 - 4)
                }))
            })
            .collect();
        let rows = lanes
            .into_iter()
            .skip(2)
            .zip(witness.chunks_exact(NROW))
            .map(|(lane, w)| {
                let (commit, wn) = crs.commit_with_ntt(w);
                Row {
                    commit,
                    rhs: dot71(&lane, &wn),
                    lane,
                }
            })
            .collect();
        let mut batch = Batch {
            rows,
            plan,
            crs,
            reps: 0,
        };
        for reps in 0..=2 {
            batch.reps = reps;
            let start = Instant::now();
            let (wire, next) = batch.prove(&witness, false);
            let prove = start.elapsed();
            let start = Instant::now();
            assert_eq!(batch.verify(&wire), Some(next));
            let verify = start.elapsed();
            let n = u32::from_le_bytes(wire[..4].try_into().unwrap()) as usize;
            println!(
                "K={k} reps={reps} total={} rows={n} outer={} prove={prove:?} verify={verify:?}",
                wire.len(),
                wire.len() - n - 4
            );
            assert!(batch.verify(&wire[..wire.len() - 1]).is_none());
            if reps > 0 {
                let mut bad = wire.clone();
                bad[4 + n / 2] ^= 1;
                assert!(batch.verify(&bad).is_none());
                let (opposite, _) = batch.prove(&witness, true);
                assert!(batch.verify(&opposite).is_none());
            }
            let rhs = batch.rows[0].rhs;
            batch.rows[0].rhs = rhs.add(&R::one());
            assert!(batch.verify(&wire).is_none());
            let second = batch.rows[1].rhs;
            batch.rows[1].rhs = second.sub(&R::one());
            let (opposite, _) = batch.prove(&witness, false);
            assert!(batch.verify(&opposite).is_none());
            batch.rows[1].rhs = second;
            batch.rows[0].rhs = rhs;
            let t = batch.rows[0].commit[0];
            batch.rows[0].commit[0] = t.add(&R::one());
            assert!(batch.verify(&wire).is_none());
            batch.rows[0].commit[0] = t;
        }
    }
}
