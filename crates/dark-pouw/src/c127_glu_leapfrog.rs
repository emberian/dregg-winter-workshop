// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Several `BilinearGLU` blocks per client round trip on one untrusted server, with exact integer outputs, on the
//! leveled 30-bit `C127` RNS-CKKS stack of [`crate::single_server_fhe`].
//!
//! ## The block
//! `h' = h + W_down ((W_gate h) ⊙ (W_up h))` with public integer weights. It has degree `2` in `h` and no
//! activation polynomial to approximate. On ciphertexts the two input projections are coefficient GEMMs (no
//! level consumed), the Hadamard product is one relinearized multiplication, and the down projection carries the
//! scale back to the input's: `2` rescales, `4` primes per block at the double-limb scale `~2^60`.
//!
//! ## Leaps
//! The server evaluates `K_leap` consecutive blocks with no interaction, then the client decrypts, applies the
//! public requantization [`Requant`] and re-encrypts: `ceil(L / K_leap)` round trips for `L` blocks instead of
//! `L`. No custodians, no bootstrapping.
//!
//! ## Exactness
//! Weights and activations are integers, so the exact result of a leap is an integer tensor
//! ([`BilinearGlu::forward_exact`]). Before encrypting anything the client computes the worst-case slot error of
//! the leap from public data (ring, weights, input bound) and refuses the leap unless it is below `1/4`
//! ([`C127GluLeapfrogEngine::certify`]). Rounding the decryption to the integers then returns the exact result:
//! equality with the cleartext model, not an approximation of it. The same fact is what makes decryption under a
//! reused session key safe against `IND-CPA^D` ([`EphemeralSessionClient::decrypt_quantized_grid`]).
//!
//! ## What the certificate costs
//! The bound is worst-case, so activations grow with the product of the weight column norms at every block.
//! It certifies three consecutive blocks for ternary weights with two non-zeros per output column and ternary
//! inputs. Dense `int8` weights are not certified exact; the server's work does not depend on the weight values,
//! and their approximate accuracy is what [`crate::single_server_fhe::run_single_server_multilayer`] measures.
//!
//! ## Trust
//! Confidentiality against the server rests on RLWE ([`C127GluLeapfrogEngine::new`] admits only profiles that
//! [`SingleServerProfile::is_production_secure`] accepts).
//! Nothing here verifies the server's computation: a server that evaluates something else returns a wrong
//! plaintext.

use crate::c127_coeff_gemm::{max_col_l1, CkksEngine, CkksServerKeys, ClientChannelBudget};
use crate::single_server_fhe::{
    server_keys_wire_bytes, EphemeralSessionClient, GatedFfnWeights, ProfilePolicy, SingleServerEvaluator,
    SingleServerProfile, TransformerLayerWeights,
};
use crate::xof::{ds, SeedSource, Ts};
use std::time::Instant;

/// Deepest leap with a production parameter set.
pub const MAX_K_LEAP: usize = 3;
/// Primes consumed by one block: two rescales of two 30-bit primes.
pub const LIMBS_PER_BLOCK: usize = 4;

/// Public integer weights of one block. `w_gate`, `w_up` are `d_model x d_ff`, `w_down` is `d_ff x d_model`,
/// row-major with the input index first.
#[derive(Clone, Debug)]
pub struct BilinearGlu {
    pub d_model: usize,
    pub d_ff: usize,
    pub w_gate: Vec<i8>,
    pub w_up: Vec<i8>,
    pub w_down: Vec<i8>,
}

impl BilinearGlu {
    /// Ternary weights with exactly `nnz` entries `+-1` in every output column, derived from `label`.
    pub fn sparse_ternary(d_model: usize, d_ff: usize, nnz: usize, label: &[u8]) -> Self {
        assert!(nnz >= 1 && nnz <= d_model && nnz <= d_ff);
        let mut h = Ts::new(ds::SEED);
        h.absorb(b"hfhss/c127-glu-leapfrog/weights").absorb(label);
        let mut st = h.reader();
        let mut matrix = |rows: usize, cols: usize| {
            let mut w = vec![0i8; rows * cols];
            for col in 0..cols {
                let mut placed = 0;
                while placed < nnz {
                    let row = st.next_below(rows as u64) as usize;
                    if w[row * cols + col] == 0 {
                        w[row * cols + col] = if st.next_below(2) == 0 { 1 } else { -1 };
                        placed += 1;
                    }
                }
            }
            w
        };
        let w_gate = matrix(d_model, d_ff);
        let w_up = matrix(d_model, d_ff);
        let w_down = matrix(d_ff, d_model);
        Self { d_model, d_ff, w_gate, w_up, w_down }
    }

    fn check_shape(&self) -> Result<(), String> {
        let n = self.d_model.checked_mul(self.d_ff).ok_or("block shape overflow")?;
        if n == 0 || self.w_gate.len() != n || self.w_up.len() != n || self.w_down.len() != n {
            return Err("BilinearGlu weight shapes do not match (d_model, d_ff)".into());
        }
        Ok(())
    }

    /// Worst-case `|h'|_inf` from `|h|_inf <= bound`; `None` past `i128`.
    pub fn output_bound(&self, bound: u128) -> Option<u128> {
        let u = bound.checked_mul(max_col_l1(&self.w_gate, self.d_model, self.d_ff) as u128)?;
        let v = bound.checked_mul(max_col_l1(&self.w_up, self.d_model, self.d_ff) as u128)?;
        let y = u.checked_mul(v)?.checked_mul(max_col_l1(&self.w_down, self.d_ff, self.d_model) as u128)?;
        y.checked_add(bound).filter(|&b| b <= i128::MAX as u128)
    }

    /// The exact integer block on a channel-major buffer `h[c * slots + s]`.
    pub fn forward_exact(&self, h: &[i64], slots: usize) -> Result<Vec<i64>, String> {
        self.check_shape()?;
        if h.len() != self.d_model * slots {
            return Err("activation length does not match d_model * slots".into());
        }
        let mut out = vec![0i64; h.len()];
        let mut gated = vec![0i128; self.d_ff];
        for s in 0..slots {
            for (f, g) in gated.iter_mut().enumerate() {
                let (mut u, mut v) = (0i128, 0i128);
                for c in 0..self.d_model {
                    let x = h[c * slots + s] as i128;
                    u += x * self.w_gate[c * self.d_ff + f] as i128;
                    v += x * self.w_up[c * self.d_ff + f] as i128;
                }
                *g = u.checked_mul(v).ok_or("gate product overflows i128")?;
            }
            for c in 0..self.d_model {
                let mut acc = h[c * slots + s] as i128;
                for (f, &g) in gated.iter().enumerate() {
                    acc = g
                        .checked_mul(self.w_down[f * self.d_model + c] as i128)
                        .and_then(|t| acc.checked_add(t))
                        .ok_or("down projection overflows i128")?;
                }
                out[c * slots + s] = i64::try_from(acc).map_err(|_| "block output exceeds i64".to_string())?;
            }
        }
        Ok(out)
    }

    fn as_layer(&self) -> TransformerLayerWeights {
        TransformerLayerWeights {
            attn: None,
            ffn: GatedFfnWeights {
                d_model: self.d_model,
                d_ff: self.d_ff,
                w1_i8: self.w_gate.clone(),
                b1: None,
                w2_i8: self.w_up.clone(),
                b2: None,
                w_out_i8: self.w_down.clone(),
                b_out: None,
                w_quant: 1.0,
            },
        }
    }
}

/// The client's public requantization between leaps: `h -> clamp(round(h / 2^shift), -clamp, clamp)`, ties away
/// from zero. `clamp` is the public input bound of the next leap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Requant {
    pub shift: u32,
    pub clamp: u32,
}

impl Requant {
    pub fn apply(&self, v: i64) -> i64 {
        let half = if self.shift == 0 { 0 } else { 1u64 << (self.shift - 1) };
        let m = ((v.unsigned_abs() + half) >> self.shift).min(self.clamp as u64) as i64;
        if v < 0 { -m } else { m }
    }
}

/// Production parameters for a leap of `k_leap` blocks: ring degree `2048`, `4 k_leap + 4` data primes and `3`
/// special primes (at most `21` thirty-bit primes), leaving `4` primes at decryption.
pub fn leap_profile(k_leap: usize) -> Result<SingleServerProfile, String> {
    if !(1..=MAX_K_LEAP).contains(&k_leap) {
        return Err(format!("k_leap must be in 1..={MAX_K_LEAP}, got {k_leap}"));
    }
    Ok(SingleServerProfile::Flooded60 { ring_n: 2048, l_data: LIMBS_PER_BLOCK * k_leap + 4, l_special: 3 })
}

/// One leap's client certificate.
#[derive(Clone, Copy, Debug)]
pub struct LeapCertificate {
    pub budget: ClientChannelBudget,
    /// Worst-case decryption error in slot units; below `1/4` by construction.
    pub worst_slot_err: f64,
    /// Remaining worst-case modulus headroom.
    pub headroom_bits: f64,
}

/// Measurements of one leap.
#[derive(Clone, Copy, Debug)]
pub struct LeapReport {
    pub blocks: usize,
    pub worst_slot_err: f64,
    pub headroom_bits: f64,
    pub encrypt_ms: f64,
    pub server_ms: f64,
    pub decrypt_ms: f64,
    pub upload_bytes: usize,
    pub download_bytes: usize,
}

/// A whole stack run.
#[derive(Clone, Debug)]
pub struct StackReport {
    pub leaps: Vec<LeapReport>,
    /// Evaluation keys, uploaded once per session.
    pub eval_keys_bytes: usize,
    pub keygen_ms: f64,
    /// Exact output of the last leap (before any requantization).
    pub output: Vec<i64>,
}

impl StackReport {
    pub fn round_trips(&self) -> usize {
        self.leaps.len()
    }
    pub fn server_ms_per_block(&self) -> f64 {
        let blocks: usize = self.leaps.iter().map(|l| l.blocks).sum();
        self.leaps.iter().map(|l| l.server_ms).sum::<f64>() / blocks.max(1) as f64
    }
}

/// Client and server halves of the leapfrog protocol over one `C127` context.
pub struct C127GluLeapfrogEngine<'r> {
    pub eng: &'r CkksEngine<'r>,
    pub profile: SingleServerProfile,
    pub k_leap: usize,
    policy: ProfilePolicy,
}

impl<'r> C127GluLeapfrogEngine<'r> {
    /// Refuses a profile that is not production-secure, does not use the double-limb scale, does not match the
    /// ring, or is too shallow for `k_leap` blocks.
    pub fn new(eng: &'r CkksEngine<'r>, profile: SingleServerProfile, k_leap: usize) -> Result<Self, String> {
        Self::with_policy(eng, profile, ProfilePolicy::ProductionOnly, k_leap)
    }

    /// [`Self::new`] under an explicit [`ProfilePolicy`].
    pub fn with_policy(
        eng: &'r CkksEngine<'r>,
        profile: SingleServerProfile,
        policy: ProfilePolicy,
        k_leap: usize,
    ) -> Result<Self, String> {
        if !(1..=MAX_K_LEAP).contains(&k_leap) {
            return Err(format!("k_leap must be in 1..={MAX_K_LEAP}, got {k_leap}"));
        }
        if profile.limbs_per_rescale() != 2 {
            return Err("exact leaps need the double-limb (2^60) scale".into());
        }
        profile.admit(eng.ring, policy)?;
        if eng.ring.l <= LIMBS_PER_BLOCK * k_leap {
            return Err(format!("{} data primes cannot carry {k_leap} blocks", eng.ring.l));
        }
        Ok(Self { eng, profile, k_leap, policy })
    }

    /// Real token slots per channel ciphertext (`18` sequences of `n / 2` tokens).
    pub fn slots(&self) -> usize {
        self.eng.enc.slot_count()
    }

    /// The client's certificate for one leap, from public data only. Fails unless the leap is at most `k_leap`
    /// blocks, the output fits the remaining modulus, and the worst-case slot error is below `1/4`.
    pub fn certify(
        &self,
        client: &EphemeralSessionClient<'r>,
        keys: &CkksServerKeys,
        blocks: &[BilinearGlu],
        input_bound: u32,
    ) -> Result<LeapCertificate, String> {
        if blocks.is_empty() || blocks.len() > self.k_leap {
            return Err(format!("a leap is 1..={} blocks, got {}", self.k_leap, blocks.len()));
        }
        let mut bound = input_bound as u128;
        for b in blocks {
            b.check_shape()?;
            if b.d_model != blocks[0].d_model {
                return Err("blocks of one leap must share d_model".into());
            }
            bound = b.output_bound(bound).filter(|&v| v < 1 << 52).ok_or("exact outputs exceed 2^52")?;
        }
        let layers: Vec<TransformerLayerWeights> = blocks.iter().map(BilinearGlu::as_layer).collect();
        let budget = client.compute_circuit_budget(&layers, input_bound as f64, keys)?;
        let headroom_bits = budget.check_fits(self.eng.ring, self.eng.enc.phi_inv_inf_norm())?;
        let worst_slot_err = budget.slot_err_bound / budget.expected_scale;
        if !(worst_slot_err < 0.25) {
            return Err(format!("leap not certified exact: worst-case slot error {worst_slot_err:.3e} >= 1/4"));
        }
        Ok(LeapCertificate { budget, worst_slot_err, headroom_bits })
    }

    /// Round a certified decryption onto the integers.
    pub fn decrypt_leap(
        &self,
        client: &EphemeralSessionClient<'r>,
        ct: &crate::c127_coeff_gemm::CkksChannelCt,
        cert: &LeapCertificate,
        seeds: &SeedSource,
    ) -> Result<Vec<i64>, String> {
        Ok(client.decrypt_quantized_grid(ct, &cert.budget, 1.0, seeds)?.into_iter().map(|v| v as i64).collect())
    }

    /// Run `blocks` in leaps of `k_leap`: every leap is certified before the first encryption, the server
    /// evaluates it alone, and the client decrypts exactly, requantizes and re-encrypts.
    /// `h0` is channel-major, `d_model * slots()`, with `|h0| <= requant.clamp`.
    pub fn run(&self, blocks: &[BilinearGlu], h0: &[i64], requant: Requant, seeds: &SeedSource) -> Result<StackReport, String> {
        let d_model = blocks.first().ok_or("no blocks")?.d_model;
        if blocks.iter().any(|b| b.d_model != d_model) || h0.len() != d_model * self.slots() {
            return Err("activation or block shapes disagree".into());
        }
        if requant.clamp == 0 || requant.shift > 62 || h0.iter().any(|v| v.unsigned_abs() > requant.clamp as u64) {
            return Err("input exceeds the public bound requant.clamp".into());
        }
        let t = Instant::now();
        let (client, keys) = EphemeralSessionClient::new(self.eng, self.profile, self.policy, 1, seeds)?;
        let keygen_ms = t.elapsed().as_secs_f64() * 1e3;
        let certs: Vec<LeapCertificate> =
            blocks.chunks(self.k_leap).map(|leap| self.certify(&client, &keys, leap, requant.clamp)).collect::<Result<_, _>>()?;
        let server = SingleServerEvaluator::new(self.eng, &keys, self.profile.limbs_per_rescale());
        let mut h = h0.to_vec();
        let mut output = Vec::new();
        let mut leaps = Vec::with_capacity(certs.len());
        for (leap, cert) in blocks.chunks(self.k_leap).zip(&certs) {
            let t = Instant::now();
            let slots: Vec<f64> = h.iter().map(|&v| v as f64).collect();
            let ct = client.try_encrypt_input(&slots, d_model, self.eng.enc.seq_cap(), seeds).map_err(|e| format!("{e:?}"))?;
            let encrypt_ms = t.elapsed().as_secs_f64() * 1e3;
            let upload_bytes = ct.ct.wire_bytes(self.eng.ring);

            let t = Instant::now();
            let layers: Vec<TransformerLayerWeights> = leap.iter().map(BilinearGlu::as_layer).collect();
            let (out, _) = server.eval_stack(&ct, &layers)?;
            let server_ms = t.elapsed().as_secs_f64() * 1e3;
            let download_bytes = out.ct.wire_bytes(self.eng.ring);

            let t = Instant::now();
            output = self.decrypt_leap(&client, &out, cert, seeds)?;
            let decrypt_ms = t.elapsed().as_secs_f64() * 1e3;
            h = output.iter().map(|&v| requant.apply(v)).collect();
            leaps.push(LeapReport {
                blocks: leap.len(),
                worst_slot_err: cert.worst_slot_err,
                headroom_bits: cert.headroom_bits,
                encrypt_ms,
                server_ms,
                decrypt_ms,
                upload_bytes,
                download_bytes,
            });
        }
        Ok(StackReport { leaps, eval_keys_bytes: server_keys_wire_bytes(self.eng.ring, &keys), keygen_ms, output })
    }

    /// The cleartext model of [`Self::run`]: exact blocks, requantized after every `k_leap` of them.
    pub fn reference(&self, blocks: &[BilinearGlu], h0: &[i64], requant: Requant) -> Result<Vec<i64>, String> {
        let mut h = h0.to_vec();
        let mut output = Vec::new();
        for leap in blocks.chunks(self.k_leap) {
            for b in leap {
                h = b.forward_exact(&h, self.slots())?;
            }
            output = h.clone();
            h = output.iter().map(|&v| requant.apply(v)).collect();
        }
        Ok(output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c127_bootstrap::IndCpaDBoundary;

    const TERNARY: Requant = Requant { shift: 2, clamp: 1 };
    const TOY: ProfilePolicy = ProfilePolicy::AllowNonProductionForTestsAndBenchmarks;

    fn smoke(k: usize) -> SingleServerProfile {
        SingleServerProfile::SmokeTestOnly { ring_n: 16, l_data: LIMBS_PER_BLOCK * k + 4, l_special: 3, limbs_per_rescale: 2 }
    }

    fn blocks(n: usize, d_model: usize, d_ff: usize, nnz: usize) -> Vec<BilinearGlu> {
        (0..n).map(|i| BilinearGlu::sparse_ternary(d_model, d_ff, nnz, format!("block-{i}").as_bytes())).collect()
    }

    fn ternary_input(len: usize, seed: u64) -> Vec<i64> {
        let mut s = seed;
        (0..len)
            .map(|_| {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                ((s >> 33) % 3) as i64 - 1
            })
            .collect()
    }

    fn max_err(a: &[i64], b: &[i64]) -> u64 {
        assert_eq!(a.len(), b.len());
        a.iter().zip(b).map(|(x, y)| x.abs_diff(*y)).max().unwrap_or(0)
    }

    #[test]
    fn two_and_three_block_leaps_are_exact_across_several_round_trips() {
        for k in [2usize, 3] {
            let ring = smoke(k).build_ring();
            let eng = CkksEngine::new(&ring);
            let engine = C127GluLeapfrogEngine::with_policy(&eng, smoke(k), TOY, k).unwrap();
            // Seven blocks: full leaps and a short last one.
            let stack = blocks(7, 4, 8, 2);
            let h0 = ternary_input(4 * engine.slots(), 0xB10C + k as u64);
            let seeds = SeedSource::FixedForBenchmark(b"glu-leapfrog-smoke");
            let rep = engine.run(&stack, &h0, TERNARY, &seeds).expect("leapfrog stack");
            let want = engine.reference(&stack, &h0, TERNARY).unwrap();
            assert_eq!(max_err(&rep.output, &want), 0, "k = {k}");
            assert_eq!(rep.round_trips(), 7usize.div_ceil(k));
            assert!(rep.leaps.iter().all(|l| l.worst_slot_err < 0.25));
            assert!(want.iter().any(|&v| v.unsigned_abs() > 1), "the stack must do real arithmetic");
        }
    }

    /// Every leap's output, not only the last, equals the exact model; checked on one leap from random inputs.
    #[test]
    fn a_single_leap_equals_the_exact_integer_model_without_requantization() {
        let ring = smoke(3).build_ring();
        let eng = CkksEngine::new(&ring);
        let engine = C127GluLeapfrogEngine::with_policy(&eng, smoke(3), TOY, 3).unwrap();
        let stack = blocks(3, 6, 6, 2);
        for trial in 0..3u64 {
            let h0 = ternary_input(6 * engine.slots(), 91 + trial);
            let rep = engine.run(&stack, &h0, TERNARY, &SeedSource::FixedForBenchmark(b"glu-single-leap")).unwrap();
            let mut want = h0.clone();
            for b in &stack {
                want = b.forward_exact(&want, engine.slots()).unwrap();
            }
            assert_eq!(rep.round_trips(), 1);
            assert_eq!(max_err(&rep.output, &want), 0, "trial {trial}");
        }
    }

    #[test]
    fn forward_exact_matches_a_hand_computed_block_and_requant_rounds_symmetrically() {
        let b = BilinearGlu { d_model: 2, d_ff: 1, w_gate: vec![1, 1], w_up: vec![1, -1], w_down: vec![2, -1] };
        // u = 3 + 5 = 8, v = 3 - 5 = -2, g = -16, h' = (3 - 32, 5 + 16).
        assert_eq!(b.forward_exact(&[3, 5], 1).unwrap(), vec![-29, 21]);
        assert_eq!(b.output_bound(5), Some(5 + 10 * 10 * 2));
        let r = Requant { shift: 2, clamp: 3 };
        assert_eq!([r.apply(5), r.apply(-5), r.apply(6), r.apply(-6), r.apply(100), r.apply(-100)], [1, -1, 2, -2, 3, -3]);
    }

    #[test]
    fn client_refuses_uncertifiable_leaps_and_malformed_replies() {
        let profile = smoke(2);
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let engine = C127GluLeapfrogEngine::with_policy(&eng, profile, TOY, 2).unwrap();
        let seeds = SeedSource::FixedForBenchmark(b"glu-leapfrog-refuse");
        let (client, keys) = EphemeralSessionClient::new(&eng, profile, TOY, 1, &seeds).unwrap();
        let good = blocks(2, 4, 4, 2);
        let cert = engine.certify(&client, &keys, &good, 1).unwrap();

        // Deeper than the leap, mismatched widths, and an input bound or weights whose worst case is too large.
        assert!(engine.certify(&client, &keys, &blocks(3, 4, 4, 2), 1).is_err());
        assert!(engine.certify(&client, &keys, &[good[0].clone(), blocks(1, 6, 4, 2).remove(0)], 1).is_err());
        assert!(engine.certify(&client, &keys, &good, 1 << 20).is_err());
        let mut dense = good.clone();
        for b in &mut dense {
            b.w_gate.iter_mut().for_each(|w| *w = 127);
            b.w_up.iter_mut().for_each(|w| *w = 127);
            b.w_down.iter_mut().for_each(|w| *w = 127);
        }
        assert!(engine.certify(&client, &keys, &dense, 1).is_err());
        assert!(engine.run(&dense, &vec![0; 4 * engine.slots()], TERNARY, &seeds).is_err());
        // An input above the public bound.
        assert!(engine.run(&good, &vec![2; 4 * engine.slots()], TERNARY, &seeds).is_err());

        let h0 = ternary_input(4 * engine.slots(), 5);
        let slots: Vec<f64> = h0.iter().map(|&v| v as f64).collect();
        let ct = client.try_encrypt_input(&slots, 4, eng.enc.seq_cap(), &seeds).unwrap();
        let server = SingleServerEvaluator::new(&eng, &keys, 2);
        let layers: Vec<_> = good.iter().map(BilinearGlu::as_layer).collect();
        let (out, _) = server.eval_stack(&ct, &layers).unwrap();
        let mut want = h0.clone();
        for b in &good {
            want = b.forward_exact(&want, engine.slots()).unwrap();
        }
        assert_eq!(engine.decrypt_leap(&client, &out, &cert, &seeds).unwrap(), want);

        // A server that returns the wrong depth, drops a channel, or sends a non-canonical residue.
        let (shallow, _) = server.eval_stack(&ct, &layers[..1]).unwrap();
        assert!(engine.decrypt_leap(&client, &shallow, &cert, &seeds).is_err());
        assert!(engine.decrypt_leap(&client, &ct, &cert, &seeds).is_err());
        let mut narrow = out.clone();
        narrow.ct.k = 3;
        assert!(engine.decrypt_leap(&client, &narrow, &cert, &seeds).is_err());
        let mut noncanon = out.clone();
        noncanon.ct.b[0][0] = ring.pr[0].p;
        assert!(engine.decrypt_leap(&client, &noncanon, &cert, &seeds).is_err());
        // The server's own metadata does not enter decryption.
        let mut lying = out.clone();
        lying.scale = 1e30;
        lying.err_bound = 0.0;
        lying.slot_err_bound = 0.0;
        assert_eq!(engine.decrypt_leap(&client, &lying, &cert, &seeds).unwrap(), want);
        // A grid key stays usable, but a one-shot decryption is refused after a second encryption.
        let _ = client.try_encrypt_input(&slots, 4, eng.enc.seq_cap(), &seeds).unwrap();
        assert!(client.decrypt_once_indcpad(&out, &cert.budget, IndCpaDBoundary::OneShotEphemeral, &seeds).is_err());
    }

    #[test]
    fn engine_enforces_production_security_and_depth() {
        let ring = smoke(2).build_ring();
        let eng = CkksEngine::new(&ring);
        assert!(C127GluLeapfrogEngine::new(&eng, smoke(2), 2).is_err(), "a smoke profile is not production-secure");
        assert!(C127GluLeapfrogEngine::with_policy(&eng, smoke(2), TOY, 3).is_err(), "too shallow for three blocks");
        for k in 1..=MAX_K_LEAP {
            assert!(leap_profile(k).unwrap().is_production_secure(), "k = {k}");
        }
        assert!(leap_profile(MAX_K_LEAP + 1).is_err());
    }

    /// Production parameters (`n = 2048`): exactness and timing for leaps of one, two and three blocks over the
    /// same six-block stack. Run with `--release -- --nocapture`.
    #[test]
    #[cfg_attr(debug_assertions, ignore = "production ring: run with --release")]
    fn production_parameters_leap_exactly_and_report_ms_per_block() {
        let (d_model, d_ff, n_blocks) = (8usize, 16usize, 6usize);
        let stack = blocks(n_blocks, d_model, d_ff, 2);
        for k in 1..=MAX_K_LEAP {
            let profile = leap_profile(k).unwrap();
            let ring = profile.build_ring();
            let eng = CkksEngine::new(&ring);
            let engine = C127GluLeapfrogEngine::new(&eng, profile, k).unwrap();
            let h0 = ternary_input(d_model * engine.slots(), 0x9E37);
            let seeds = SeedSource::FixedForBenchmark(b"glu-leapfrog-production");
            let rep = engine.run(&stack, &h0, TERNARY, &seeds).expect("production leapfrog");
            let want = engine.reference(&stack, &h0, TERNARY).unwrap();
            assert_eq!(max_err(&rep.output, &want), 0, "k = {k}");
            assert_eq!(rep.round_trips(), n_blocks.div_ceil(k));
            let l = &rep.leaps[0];
            eprintln!(
                "K_leap={k}: {n_blocks} blocks d_model={d_model} d_ff={d_ff}, {} tokens/ct | {} round trips | server {:.0} ms/block ({:.3} ms/token/block) | max_err 0, worst slot err {:.3e}, headroom {:.1} b | per round trip: up {:.1} MB, down {:.1} MB, encrypt {:.0} ms, decrypt {:.0} ms | eval keys {:.1} MB once, keygen {:.0} ms",
                engine.slots(),
                rep.round_trips(),
                rep.server_ms_per_block(),
                rep.server_ms_per_block() / engine.slots() as f64,
                l.worst_slot_err,
                l.headroom_bits,
                l.upload_bytes as f64 / 1e6,
                l.download_bytes as f64 / 1e6,
                l.encrypt_ms,
                l.decrypt_ms,
                rep.eval_keys_bytes as f64 / 1e6,
                rep.keygen_ms,
            );
        }
    }
}
