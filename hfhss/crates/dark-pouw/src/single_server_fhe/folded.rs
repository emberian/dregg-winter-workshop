// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Private verification of a whole Fast30 FFN stack with public weights.
//! The verifier retains the original input, ring, model and evaluation keys.
//! Only one ciphertext per layer is supplied by the evaluator. No secret key
//! is used here. This does not provide circuit privacy or a public proof.
//!
//! Per layer recompute the tensor and center its third component once. For
//! the special prime and both dropped primes, reconstruct every channel of
//! the key switch to recover the exact rounding digits. On every surviving
//! prime, pull random output probes through W_out, then fold those centered
//! digits *before* basis extension, transforms and key multiplication.
//! Centering after folding would change the computation.

use super::*;
use crate::c127_coeff_gemm::coeff_gemm_residues;
use crate::c127_ctct_lora::{inv_mod_any, KsLayout, PrimeRing};

type Pair<T> = [Vec<T>; 2];
const BITS: usize = 20;
const PROBES: usize = 7;

// Integer weights in [-2^19,2^19). Coefficients to be folded are at most
// 30 bits. The fast path uses a checked L1 limit on the whole projection.
fn fold<T: Copy + Into<i128>>(coeffs: &[i64], rows: &[T], rl: usize) -> Vec<i128> {
    assert_eq!(rows.len(), coeffs.len() * rl);
    debug_assert!(rows.iter().all(|&v| v.into().unsigned_abs() < 1 << 30));
    // Rows are either centered digits or canonical Montgomery words,
    // both smaller in absolute value than 2^30. In the general case
    // d,k <= 2^20, so even the pulled-back sum fits in 97 signed bits.
    if coeffs
        .iter()
        .map(|c| c.unsigned_abs() as u128)
        .sum::<u128>()
        <= (1u128 << 33)
    {
        let mut out = vec![0i64; rl];
        for (&c, row) in coeffs.iter().zip(rows.chunks_exact(rl)) {
            for (r, &x) in out.iter_mut().zip(row) {
                *r += c * (x.into() as i64);
            }
        }
        return out.into_iter().map(i128::from).collect();
    }
    let mut out = vec![0i128; rl];
    for (&c, row) in coeffs.iter().zip(rows.chunks_exact(rl)) {
        for (r, &x) in out.iter_mut().zip(row) {
            *r += c as i128 * x.into();
        }
    }
    out
}

fn minus(a: u64, b: u64, p: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + p - b
    }
}
fn plus(a: u64, b: u64, p: u64) -> u64 {
    let x = a + b;
    if x >= p {
        x - p
    } else {
        x
    }
}
fn inverse(pr: &PrimeRing, p: u64) -> u64 {
    pr.ctx().to_mont(inv_mod_any(p, pr.p))
}

// Subtract the transformed centered digit and divide by the dropped prime.
fn descend<T: Copy + Into<i128>>(ring: &C127Ring, j: usize, data: &mut [u64], digit: &[T], p: u64) {
    let pr = &ring.pr[j];
    let inv = inverse(pr, p);
    let mut delta: Vec<_> = digit.iter().map(|&v| pr.from_i128(v.into())).collect();
    ring.fwd_r(j, &mut delta);
    for (x, d) in data.iter_mut().zip(delta) {
        *x = pr.ctx().mul(minus(*x, d, pr.p), inv);
    }
}

fn center(ring: &C127Ring, j: usize, mut data: Vec<u64>) -> Vec<i64> {
    ring.inv_r(j, &mut data);
    data.into_iter().map(|x| ring.pr[j].centered(x)).collect()
}

// One target prime, one channel (or one linear combination of channels).
// Use the same input digit for both components. No rounded output yet.
fn switch_at(
    ring: &C127Ring,
    keys: &CkksServerKeys,
    level: usize,
    j: usize,
    mut fill: impl FnMut(usize, &mut [u64]),
) -> Pair<u64> {
    let pr = &ring.pr[j];
    let rl = ring.rlen();
    let mut scratch = vec![0; rl];
    let [mut b, mut a] = [vec![0u64; rl], vec![0u64; rl]];
    for i in 0..level {
        fill(i, &mut scratch);
        ring.fwd_r(j, &mut scratch);
        let kb = &keys.relin.b[i][j];
        let ka = &keys.relin.a_r[i][j];
        for t in 0..rl {
            b[t] = plus(b[t], pr.ctx().mul(scratch[t], kb[t]), pr.p);
            a[t] = plus(a[t], pr.ctx().mul(scratch[t], ka[t]), pr.p);
        }
    }
    [b, a]
}

struct Tensor {
    raw: Pair<u64>,
    digit: Vec<i64>,
}

struct Carries {
    special: Pair<i64>,
    gate: Pair<i64>,
    down_input: Pair<u64>,
}

fn carries(ring: &C127Ring, keys: &CkksServerKeys, tensor: &[Tensor], channel: usize) -> Carries {
    let level = tensor.len();
    let s = ring.l;
    let h = level - 1;
    let g = level - 2;
    let rl = ring.rlen();
    let range = channel * rl..(channel + 1) * rl;
    let switch = |j| {
        switch_at(ring, keys, level, j, |i, buf| {
            for (dst, &v) in buf.iter_mut().zip(&tensor[i].digit[range.clone()]) {
                *dst = ring.pr[j].from_i64(v);
            }
        })
    };
    let special = switch(s).map(|v| center(ring, s, v));
    let raw = |j: usize| {
        let mut ks = switch(j);
        for z in 0..2 {
            descend(ring, j, &mut ks[z], &special[z], ring.pr[s].p);
            for (x, &d) in ks[z].iter_mut().zip(&tensor[j].raw[z][range.clone()]) {
                *x = plus(*x, d, ring.pr[j].p);
            }
        }
        ks
    };
    let gate = raw(h).map(|v| center(ring, h, v));
    let mut down_input = raw(g);
    for z in 0..2 {
        descend(ring, g, &mut down_input[z], &gate[z], ring.pr[h].p);
    }
    Carries {
        special,
        gate,
        down_input,
    }
}

struct Projection {
    probe: Vec<i64>,
    pullback: Vec<i64>,
    special: Pair<i128>,
    gate: Pair<i128>,
    down: Pair<i128>,
}

fn gather<T: Copy>(parts: &[Carries], get: impl Fn(&Carries) -> &[T]) -> Vec<T> {
    parts.iter().flat_map(|c| get(c).iter().copied()).collect()
}

impl SingleServerEvaluator<'_> {
    /// Verify all layer outputs for the client's own public FFN stack,
    /// ciphertext, and keys. Immutable outputs are fixed before fresh local
    /// randomness. For a wrong stack, take the first wrong layer, limb,
    /// component and coefficient. One nonzero residue fixes at most one
    /// choice of its probe coordinate given the others. Seven independent
    /// probes give <=2^-140 per fixed stack under ideal uniform challenges.
    /// The pinned arithmetic must agree exactly including rounding and metadata.
    /// Only the verifier generates probes. Use fresh ones per invocation.
    pub fn verify_ffn_stack(
        &self,
        input: &CkksChannelCt,
        layers: &[TransformerLayerWeights],
        outputs: &[CkksChannelCt],
    ) -> Result<(), String> {
        let ring = self.eng.ring;
        if layers.is_empty()
            || outputs.len() != layers.len()
            || self.k_drop != 1
            || ring.specials != [ring.l]
            || self.keys.layout != KsLayout::per_prime(ring, ring.l)
            || self.keys.relin.layout != self.keys.layout
            || ring.pr.iter().any(|p| p.p <= 1 << BITS || p.p >= 1 << 30)
        {
            return Err(
                "requires one ciphertext per FFN and the single-special Fast30 layout".into(),
            );
        }
        if input.ct.k == 0 || input.ct.k > 1 << 20 || input.ct.k.checked_mul(ring.rlen()).is_none()
        {
            return Err("invalid input shape".into());
        }
        check_canonical(
            ring,
            &[&input.ct.b, &input.ct.a],
            input.ct.k * ring.rlen(),
            "original input",
        )?;
        let mut prev = input;
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"c127/folded-ffn/v1")
            .absorb(&crate::xof::from_os_rng());
        let mut rng = h.reader();
        for (idx, (layer, y)) in layers.iter().zip(outputs).enumerate() {
            if layer.attn.is_some() {
                return Err("attention verification unavailable".into());
            }
            self.verify_layer(prev, &layer.ffn, y, &mut rng)
                .map_err(|e| format!("layer {idx}: {e}"))?;
            prev = y;
        }
        Ok(())
    }

    fn verify_layer(
        &self,
        x: &CkksChannelCt,
        w: &GatedFfnWeights,
        y: &CkksChannelCt,
        rng: &mut crate::xof::FieldStream,
    ) -> Result<(), String> {
        let eng = self.eng;
        let ring = eng.ring;
        let (lvl, k, d, rl) = (x.level(), w.d_ff, w.d_model, ring.rlen());
        if lvl <= 2
            || lvl > ring.l
            || d == 0
            || d > 1 << 20
            || k == 0
            || k > 1 << 20
            || x.ct.k != d
            || y.ct.k != d
            || y.level() != lvl - 2
            || y.ct.seed_a.is_some()
        {
            return Err("wrong FFN shape, level or output seed".into());
        }
        check_canonical(ring, &[&y.ct.b, &y.ct.a], d * rl, "layer output")?;
        let (s, h, g) = (ring.l, lvl - 1, lvl - 2);
        let linear = |weights: &[i8], bias: &Option<Vec<f64>>| {
            let a = eng.matmul_plain_grafted(x, weights, k, w.w_quant, None);
            if let Some(b) = bias {
                eng.add_bias_owned(a, b)
            } else {
                a
            }
        };
        let u = linear(&w.w1_i8, &w.b1);
        let v = linear(&w.w2_i8, &w.b2);
        let gate = eng.rescale_meta(&eng.bilinear_raw_meta(&u.meta(), &v.meta(), self.keys), 1);
        let (scale, raw) = eng.plain_gemm_meta(
            &gate,
            max_col_l1(&w.w_out_i8, k, d),
            d,
            w.w_quant,
            Some((1, x.scale)),
        );
        let scale = scale.ok_or("missing graft")?;
        let down = eng.rescale_meta(&raw, 1);
        let bias = if let Some(b) = &w.b_out {
            eng.bias_meta(&down, b)
        } else {
            down
        };
        let meta = eng.add_meta(&bias, &x.meta())?;
        if y.meta() != meta {
            return Err("FFN metadata mismatch".into());
        }
        let tensor = par_map(lvl, |j| {
            let pr = &ring.pr[j];
            let mul = |a, b| pr.ctx().mul(a, b);
            let (mut b, mut a, mut sq) = (
                Vec::with_capacity(k * rl),
                Vec::with_capacity(k * rl),
                Vec::with_capacity(k * rl),
            );
            for t in 0..k * rl {
                let (u0, u1, v0, v1) = (u.ct.b[j][t], u.ct.a[j][t], v.ct.b[j][t], v.ct.a[j][t]);
                b.push(mul(u0, v0));
                a.push(plus(mul(u0, v1), mul(u1, v0), pr.p));
                sq.push(mul(u1, v1));
            }
            for c in sq.chunks_exact_mut(rl) {
                ring.inv_r(j, c);
            }
            Tensor {
                raw: [b, a],
                digit: sq.into_iter().map(|v| pr.centered(v)).collect(),
            }
        });
        drop((u, v));

        // Only these three primes need full-width switch calculations.
        let parts = par_map(k, |c| carries(ring, self.keys, &tensor, c));
        let special: Pair<i64> = std::array::from_fn(|z| gather(&parts, |a| &a.special[z]));
        let gate: Pair<i64> = std::array::from_fn(|z| gather(&parts, |a| &a.gate[z]));
        let q = &ring.pr[g];
        let down_digit: Pair<i64> = std::array::from_fn(|z| {
            let input = gather(&parts, |a| &a.down_input[z]);
            let mut result = coeff_gemm_residues(q.ctx(), q.p, &input, k, rl, &w.w_out_i8, d);
            let sm = q.from_i64(scale);
            for a in &mut result {
                *a = q.ctx().mul(*a, sm);
            }
            for ch in result.chunks_exact_mut(rl) {
                ring.inv_r(g, ch);
            }
            result.into_iter().map(|a| q.centered(a)).collect()
        });
        drop(parts);
        let probes: Vec<Vec<i64>> = (0..PROBES)
            .map(|_| {
                (0..d)
                    .map(|_| rng.next_below(1 << BITS) as i64 - (1 << (BITS - 1)))
                    .collect()
            })
            .collect();
        let axes = par_map(PROBES, |i| {
            let r = &probes[i];
            let pull: Vec<i64> = w
                .w_out_i8
                .chunks_exact(d)
                .map(|row| row.iter().zip(r).map(|(&a, &b)| a as i64 * b).sum())
                .collect();
            Projection {
                special: std::array::from_fn(|z| fold(&pull, &special[z], rl)),
                gate: std::array::from_fn(|z| fold(&pull, &gate[z], rl)),
                down: std::array::from_fn(|z| fold(r, &down_digit[z], rl)),
                pullback: pull,
                probe: r.clone(),
            }
        });
        drop((special, gate, down_digit));
        let folded = par_map(PROBES * lvl, |id| {
            fold(&axes[id / lvl].pullback, &tensor[id % lvl].digit, rl)
        });
        let bias: Vec<_> = w
            .b_out
            .iter()
            .flatten()
            .map(|&v| eng.bias_planes(v, down.scale, g))
            .collect();
        let results = par_map(PROBES * g, |id| {
            let (r, j) = (id / g, id % g);
            let axis = &axes[r];
            let pr = &ring.pr[j];
            let mut ks = switch_at(ring, self.keys, lvl, j, |i, buf| {
                for (dst, &v) in buf.iter_mut().zip(&folded[r * lvl + i]) {
                    *dst = pr.from_i128(v);
                }
            });
            for z in 0..2 {
                descend(ring, j, &mut ks[z], &axis.special[z], ring.pr[s].p);
                let raw = fold(&axis.pullback, &tensor[j].raw[z], rl);
                for (v, x) in ks[z].iter_mut().zip(raw) {
                    // The raw tensor is already in Montgomery form.
                    *v = plus(*v, x.rem_euclid(pr.p as i128) as u64, pr.p);
                }
                descend(ring, j, &mut ks[z], &axis.gate[z], ring.pr[h].p);
                let sm = pr.from_i64(scale);
                for v in &mut ks[z] {
                    *v = pr.ctx().mul(*v, sm);
                }
                descend(ring, j, &mut ks[z], &axis.down[z], ring.pr[g].p);
                let (xa, ya) = if z == 0 {
                    (&x.ct.b[j], &y.ct.b[j])
                } else {
                    (&x.ct.a[j], &y.ct.a[j])
                };
                let mut delta = fold(&axis.probe, ya, rl);
                let initial = fold(&axis.probe, xa, rl);
                if z == 0 && !bias.is_empty() {
                    for (plane, chunk) in delta.chunks_exact_mut(ring.n).enumerate() {
                        let offset: i128 = bias
                            .iter()
                            .zip(&axis.probe)
                            .map(|(b, &w)| b[j][plane] as i128 * w as i128)
                            .sum();
                        for v in chunk {
                            *v -= offset;
                        }
                    }
                }
                for t in 0..rl {
                    // Both sides already use Montgomery representation.
                    if (delta[t] - initial[t]).rem_euclid(pr.p as i128) as u64 != ks[z][t] {
                        return false;
                    }
                }
            }
            true
        });
        if results.into_iter().all(|v| v) {
            Ok(())
        } else {
            Err("folded FFN relation failed".into())
        }
    }
}

impl SingleServerEvaluator<'_> {
    /// Check the final ciphertext alone. The verifier locally recomputes the
    /// encrypted prefix and folds only the last block. No intermediate wire
    /// traffic or server-side changes. Requires the same public model and keys.
    pub fn verify_ffn_final(
        &self,
        input: &CkksChannelCt,
        layers: &[TransformerLayerWeights],
        output: &CkksChannelCt,
    ) -> Result<(), String> {
        let (last, prefix) = layers.split_last().ok_or("empty FFN stack")?;
        if layers.iter().any(|l| l.attn.is_some())
            || self.k_drop != 1
            || self.eng.ring.specials != [self.eng.ring.l]
        {
            return Err("only single-special Fast30 FFN layers supported".into());
        }
        let mut prev = None;
        for layer in prefix {
            prev = Some(self.eval_ffn_layer(prev.as_ref().unwrap_or(input), &layer.ffn)?);
        }
        self.verify_ffn_stack(
            prev.as_ref().unwrap_or(input),
            std::slice::from_ref(last),
            std::slice::from_ref(output),
        )
    }
}

/// A checked result retains the consumed client, its budget and a borrow
/// of exactly the checked output. It cannot be retargeted before decryption.
pub struct CheckedFfnOutput<'ring, 'trace> {
    client: EphemeralSessionClient<'ring>,
    budget: ClientChannelBudget,
    output: &'trace CkksChannelCt,
}
impl CheckedFfnOutput<'_, '_> {
    pub fn decrypt_once(
        self,
        boundary: IndCpaDBoundary,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        self.client
            .decrypt_once_indcpad(self.output, &self.budget, boundary, seeds)
    }
}

impl<'ring> EphemeralSessionClient<'ring> {
    /// Supply the client's own input, keys and pinned model. Only the
    /// ciphertext list is provided by the evaluator. One result per block.
    pub fn check_ffn_stack<'trace>(
        self,
        input: &CkksChannelCt,
        keys: &CkksServerKeys,
        layers: &[TransformerLayerWeights],
        outputs: &'trace [CkksChannelCt],
    ) -> Result<CheckedFfnOutput<'ring, 'trace>, String> {
        if input.level() != self.eng.ring.l
            || input.scale != self.initial_scale()
            || self.inputs_encrypted.get() != 1
        {
            return Err("expected this session's one top-level input".into());
        }
        let server = SingleServerEvaluator::new(self.eng, keys, self.profile.limbs_per_rescale());
        server.verify_ffn_stack(input, layers, outputs)?;
        let budget = self.compute_circuit_budget(layers, input.slot_msg_bound, keys)?;
        budget.check_fits(self.eng.ring, self.eng.enc.phi_inv_inf_norm())?;
        Ok(CheckedFfnOutput {
            client: self,
            budget,
            output: outputs.last().ok_or("missing FFN output")?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_encrypted_transitions_or_rejection() -> Result<(), String> {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 10,
            l_special: 1,
            limbs_per_rescale: 1,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"folded-check");
        let policy = ProfilePolicy::AllowNonProductionForTestsAndBenchmarks;
        let (client, evk) = EphemeralSessionClient::new(&eng, profile, policy, 1, &seeds)?;
        let s = SingleServerEvaluator::new(&eng, &evk, 1);
        let ct = client.encrypt_input(
            &vec![0.125; 3 * eng.enc.slot_count()],
            3,
            eng.enc.seq_cap(),
            &seeds,
        );
        let mut layers: Vec<_> = (0..3)
            .map(|i| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(3, 7, 96., 3, i != 1, &[i]),
            })
            .collect();
        let mut trace = Vec::new();
        for l in &layers {
            trace.push(s.eval_ffn_layer(trace.last().unwrap_or(&ct), &l.ffn)?);
        }
        s.verify_ffn_stack(&ct, &layers, &trace)?;
        s.verify_ffn_final(&ct, &layers, &trace[2])?;
        assert!(s.verify_ffn_stack(&ct, &layers, &trace[..2]).is_err());
        let mut wrong = trace[2].clone();
        wrong.ct.a[0].pop();
        assert!(s.verify_ffn_final(&ct, &layers, &wrong).is_err());
        for i in 0..3 {
            let j = trace[i].level() - 1;
            let last = trace[i].ct.a[j].len() - 1;
            let a = trace[i].ct.a[j][last];
            let b = trace[i].ct.b[j][last];
            trace[i].ct.a[j][last] = plus(a, 1, ring.pr[j].p);
            trace[i].ct.b[j][last] = minus(b, 1, ring.pr[j].p);
            let why = s.verify_ffn_stack(&ct, &layers, &trace).unwrap_err();
            assert!(
                why.contains(&format!("layer {i}: folded FFN relation")),
                "{why}"
            );
            if i == 2 {
                assert!(s.verify_ffn_final(&ct, &layers, &trace[2]).is_err());
            }
            trace[i].ct.a[j][last] = a;
            trace[i].ct.b[j][last] = b;
        }
        // A changed boundary followed by a completely consistent suffix
        // still has to fail at the first changed block.
        let mut splice = vec![trace[0].clone()];
        splice[0].ct.a[1][7] = plus(splice[0].ct.a[1][7], 1, ring.pr[1].p);
        for l in &layers[1..] {
            splice.push(s.eval_ffn_layer(splice.last().unwrap(), &l.ffn)?);
        }
        assert!(s
            .verify_ffn_stack(&splice[0], &layers[1..], &splice[1..])
            .is_ok());
        assert!(s
            .verify_ffn_stack(&ct, &layers, &splice)
            .unwrap_err()
            .contains("layer 0"));
        // Pin the original input independently.
        let mut other = ct.clone();
        other.ct.a[9][1] = plus(other.ct.a[9][1], 1, ring.pr[9].p);
        assert!(s.verify_ffn_stack(&other, &layers, &trace).is_err());
        let (_, other_keys) = EphemeralSessionClient::new(
            &eng,
            profile,
            policy,
            1,
            &SeedSource::FixedForBenchmark(b"other-key"),
        )?;
        assert!(SingleServerEvaluator::new(&eng, &other_keys, 1)
            .verify_ffn_stack(&ct, &layers, &trace)
            .is_err());
        layers[1].ffn.w_out_i8.iter_mut().for_each(|v| *v = -*v);
        assert!(s.verify_ffn_stack(&ct, &layers, &trace).is_err());
        assert!(client.check_ffn_stack(&ct, &evk, &layers, &trace).is_err());
        Ok(())
    }

    #[test]
    fn channel_fold_exceeds_i64_when_needed() {
        let c = [1i64 << 33, -(1 << 33), 7];
        let p = (1i64 << 30) - 1;
        let values = [p, -p, -p, p, 17, 11];
        let got = fold(&c, &values, 2);
        let a = (p as i128) << 34;
        assert_eq!(got, [a + 119, -a + 77]);
    }
}
