/-!
# The secret and noise distributions the Compact-MLWE code samples (`CompactMlweDistributions.lean`)

`crates/dark-pouw/src/compact_mlwe.rs` (and `Mlwe5Key` in `bonsai_ternary_pouw.rs`; the C++ `cmlwe_keygen` /
`cmlwe_encrypt` of the llama.cpp Dark-PoUW fork use the same two rules) draw, per coordinate and per custodian, from a stream keyed by that custodian's own OS-random
seed:

* key share (`keygen_share`): `match next_mod(6) { 0 => -1, 1 => +1, _ => 0 }`;
* noise (`sample_noise`): `if next_mod(4) == 0 { 2 next_mod(2) - 1 } else { 0 }`.

`next_mod` rejection-samples, so with the stream modelled as uniform each draw is a uniform residue. The lattice
estimator (`spikes/compact_mlwe_lwe_estimate.py`, `validation/lattice_bound_certificates.py`) is fed
`σ_s² = 1, σ_e² = 3/4` for the joint key and noise, and `σ_s² = 2/3, σ_e² = 1/2` for an attacker who holds
one custodian's share. This file computes those numbers from the samplers themselves, by exhaustive count over
their uniform inputs (`8` noise inputs, `6` key inputs per custodian, all `8^3` / `6^3` joint tuples):

* `noise_pmf`, `secret_pmf`: the per-custodian pmfs (`±1` w.p. `1/8` / `1/6`).
* `joint_noise_variance`, `joint_secret_variance`: mean `0`, `E[(e_0 + e_1 + e_2)^2] = 3/4`,
  `E[(s_0 + s_1 + s_2)^2] = 1`.
* `one_corrupt_noise_variance`, `one_corrupt_secret_variance`: the two honest custodians' sums, `1/2` and `2/3`.

The step from OS entropy through `TurboSHAKE256` to uniform residues is not mechanized, and `noise` / `secret` are
transcriptions of the Rust rules, not extracted from them: a change to `sample_noise` is caught by the Rust side
(`compact_mlwe.rs` round-trip and worst-case tests), not by this file. Control:
`rejects_next_mod2_noise_variance` (a sampler that tests `next_mod(2) == 0` instead has variance `1/2`, so the
counts here do distinguish the deployed sampler).
-/

namespace Hfhss.CompactMlweDistributions

/-- `sample_noise` on its two uniform inputs `a = next_mod(4)`, `b = next_mod(2)` (`b` unused when `a ≠ 0`). -/
def noise (a : Fin 4) (b : Fin 2) : Int := if a.val = 0 then 2 * (b.val : Int) - 1 else 0

/-- `keygen_share` on its uniform input `c = next_mod(6)`. -/
def secret (c : Fin 6) : Int := if c.val = 0 then -1 else if c.val = 1 then 1 else 0

/-- All `8` noise inputs `(a, b)`, each of probability `1/8`. -/
def noiseInputs : List (Fin 4 × Fin 2) := (List.finRange 4).flatMap fun a => (List.finRange 2).map fun b => (a, b)

def noiseValues : List Int := noiseInputs.map fun ab => noise ab.1 ab.2

def secretValues : List Int := (List.finRange 6).map secret

/-- Values of the sum of `k` independent draws, one list entry per joint input tuple (equiprobable). -/
def sumOf (vals : List Int) : Nat → List Int
  | 0 => [0]
  | k + 1 => (sumOf vals k).flatMap fun s => vals.map fun v => s + v

def count (xs : List Int) (v : Int) : Nat := (xs.filter (· == v)).length

def sumSq (xs : List Int) : Int := (xs.map fun x => x * x).sum

theorem noise_pmf :
    noiseValues.length = 8 ∧ count noiseValues 1 = 1 ∧ count noiseValues (-1) = 1 ∧ count noiseValues 0 = 6 := by
  decide +kernel

theorem secret_pmf :
    secretValues.length = 6 ∧ count secretValues 1 = 1 ∧ count secretValues (-1) = 1 ∧ count secretValues 0 = 4 := by
  decide +kernel

/-- Three custodians' noise: `512` equiprobable tuples, sum `0`, sum of squares `384 = 512 · 3/4`. -/
theorem joint_noise_variance :
    (sumOf noiseValues 3).length = 512 ∧ (sumOf noiseValues 3).sum = 0 ∧ sumSq (sumOf noiseValues 3) = 384 := by
  decide +kernel

/-- Three custodians' key shares: `216` equiprobable tuples, sum `0`, sum of squares `216 = 216 · 1`. -/
theorem joint_secret_variance :
    (sumOf secretValues 3).length = 216 ∧ (sumOf secretValues 3).sum = 0 ∧ sumSq (sumOf secretValues 3) = 216 := by
  decide +kernel

/-- One corrupt custodian: the two honest noises have variance `32 / 64 = 1/2`. -/
theorem one_corrupt_noise_variance :
    (sumOf noiseValues 2).length = 64 ∧ (sumOf noiseValues 2).sum = 0 ∧ sumSq (sumOf noiseValues 2) = 32 := by
  decide +kernel

/-- One corrupt custodian: the two honest key shares have variance `24 / 36 = 2/3`. -/
theorem one_corrupt_secret_variance :
    (sumOf secretValues 2).length = 36 ∧ (sumOf secretValues 2).sum = 0 ∧ sumSq (sumOf secretValues 2) = 24 := by
  decide +kernel

/-- **Counterexample**: testing `next_mod(2) == 0` instead of `next_mod(4) == 0` gives `±1` w.p. `1/4` each, variance
    `2/4 = 1/2` per custodian, which the per-custodian count `2 / 8` above rules out. -/
theorem rejects_next_mod2_noise_variance :
    let bad : List Int := ((List.finRange 2).flatMap fun a => (List.finRange 2).map fun b =>
      if a.val = 0 then 2 * (b.val : Int) - 1 else 0)
    sumSq bad * 8 ≠ sumSq noiseValues * bad.length ∧ sumSq bad * 2 = (bad.length : Int) ∧
      sumSq noiseValues * 4 = (noiseValues.length : Int) := by
  decide +kernel

end Hfhss.CompactMlweDistributions
