-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-! # Masked integers of the zero-knowledge ML-DSA-65 presentation

The zero-knowledge presentation of an ML-DSA-65 signature (`dsig-realcrypto`,
`mldsa65_dovetail/zk.rs`, wire `MLDZ1`) sends three kinds of integer that depend on the signature,
each under a mask committed with it: the limb sums of the module equations, the lifted
coordinates of the hash claims, and nothing else. This module proves the integer facts that the
prover's rejection rule and the verifier's checks rest on. They use no library beyond the core.

**Module equations.** A module equation says that `S = Σ W w' + Σ W z + ⟨V, c⟩` is a multiple of
`q = 8380417`. The weights are split into six limbs of four bits, `S = Σ_l 16^l S_l`, and the
prover sends `T_l = S_l + q u_l + v_l - 16 v_(l+1)` (`v_0 = v_6 = 0`).

* `limb_masks_cancel`: `Σ 16^l T_l ≡ Σ 16^l S_l (mod q)`, so the verifier's check of the sent
  limbs is the module equation, whatever the masks are.
* `limb_window_reached_once`: the prover sends `T` only if `⌊T / q⌋` lies in
  `[-U + D, U - 1 - D]`, where `|⌊y / q⌋| ≤ D` for `y = S_l + v_l - 16 v_(l+1)`. Every `T` of the
  window with the residue of `y` is `y + q u` for exactly one `u` in `[-U, U)`: with `u` uniform
  there, what is sent is uniform on the window's integers of that residue, for every `y`.
* `limb_window_iff`: the rule depends on `u + ⌊y / q⌋` alone.
* `eq_of_congr_mod_p`: a congruence modulo `p = 2^61 - 2^54 + 1` between integers less than `p`
  apart is an equality, which is how a limb identity proved in `F_p` holds over the integers.

**The lift.** A claim over `GF(2^320)` on committed bits says, a coordinate, that an integer
`c = Σ_x G(x)_j b_x` has a given parity. The prover sends `u = c + 2 m` for a mask `m` in
`[0, M)` and only if `C ≤ u ≤ 2 M - 2`, where `0 ≤ c ≤ C`.

* `lift_parity`: `u` has the parity of `c`.
* `lift_window_reached_once`: every `u` of the window with the parity of `c` comes from exactly
  one mask in range, so what is sent is uniform on the window's integers of that parity. -/

namespace Dsig.Emit.MlDsaDovetailZk

/-- The sent limbs recombine to the module equation's value modulo `q`: the masks cancel. -/
theorem limb_masks_cancel
    (S0 S1 S2 S3 S4 S5 u0 u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 T0 T1 T2 T3 T4 T5 : Int)
    (h0 : T0 = S0 + 8380417 * u0 - 16 * v1)
    (h1 : T1 = S1 + 8380417 * u1 + v1 - 16 * v2)
    (h2 : T2 = S2 + 8380417 * u2 + v2 - 16 * v3)
    (h3 : T3 = S3 + 8380417 * u3 + v3 - 16 * v4)
    (h4 : T4 = S4 + 8380417 * u4 + v4 - 16 * v5)
    (h5 : T5 = S5 + 8380417 * u5 + v5) :
    (T0 + 16 * T1 + 256 * T2 + 4096 * T3 + 65536 * T4 + 1048576 * T5) % 8380417
      = (S0 + 16 * S1 + 256 * S2 + 4096 * S3 + 65536 * S4 + 1048576 * S5) % 8380417 := by
  omega

/-- If the sent limbs recombine to a multiple of `q`, the module equation holds modulo `q`. -/
theorem module_equation_of_limbs
    (S0 S1 S2 S3 S4 S5 u0 u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 T0 T1 T2 T3 T4 T5 : Int)
    (h0 : T0 = S0 + 8380417 * u0 - 16 * v1)
    (h1 : T1 = S1 + 8380417 * u1 + v1 - 16 * v2)
    (h2 : T2 = S2 + 8380417 * u2 + v2 - 16 * v3)
    (h3 : T3 = S3 + 8380417 * u3 + v3 - 16 * v4)
    (h4 : T4 = S4 + 8380417 * u4 + v4 - 16 * v5)
    (h5 : T5 = S5 + 8380417 * u5 + v5)
    (hT : (T0 + 16 * T1 + 256 * T2 + 4096 * T3 + 65536 * T4 + 1048576 * T5) % 8380417 = 0) :
    (S0 + 16 * S1 + 256 * S2 + 4096 * S3 + 65536 * S4 + 1048576 * S5) % 8380417 = 0 := by
  omega

/-- A sent limb of the window comes from exactly one mask in `[-U, U)`, whatever `y` is. -/
theorem limb_window_reached_once (y T D U : Int)
    (hD : -D ≤ y / 8380417 ∧ y / 8380417 ≤ D)
    (hmod : T % 8380417 = y % 8380417)
    (hwin : -U + D ≤ T / 8380417 ∧ T / 8380417 ≤ U - 1 - D) :
    ∃ u : Int, (-U ≤ u ∧ u < U ∧ T = y + 8380417 * u) ∧ ∀ u' : Int, T = y + 8380417 * u' → u' = u := by
  refine ⟨T / 8380417 - y / 8380417, ⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- Whether a limb is sent depends on the mask and on `⌊y / q⌋` alone. -/
theorem limb_window_iff (y u lo hi : Int) :
    (lo ≤ (y + 8380417 * u) / 8380417 ∧ (y + 8380417 * u) / 8380417 ≤ hi)
      ↔ (lo ≤ u + y / 8380417 ∧ u + y / 8380417 ≤ hi) := by
  constructor <;> intro h <;> omega

/-- A masked limb keeps the residue of `y`. -/
theorem limb_residue (y u : Int) : (y + 8380417 * u) % 8380417 = y % 8380417 := by
  omega

/-- Integers congruent modulo `p = 2^61 - 2^54 + 1` and less than `p` apart are equal. -/
theorem eq_of_congr_mod_p (a b : Int)
    (h : (a - b) % 2287828610704211969 = 0)
    (hlt : a - b < 2287828610704211969) (hgt : -2287828610704211969 < a - b) : a = b := by
  omega

/-- The lifted integer has the parity of the count it masks. -/
theorem lift_parity (c m u : Int) (h : c + 2 * m = u) : u % 2 = c % 2 := by
  omega

/-- A lifted integer of the window comes from exactly one mask in `[0, M)`, whatever the count. -/
theorem lift_window_reached_once (c u C M : Int)
    (hc : 0 ≤ c ∧ c ≤ C) (hpar : u % 2 = c % 2) (hwin : C ≤ u ∧ u ≤ 2 * M - 2) :
    ∃ m : Int, (0 ≤ m ∧ m < M ∧ c + 2 * m = u) ∧ ∀ m' : Int, c + 2 * m' = u → m' = m := by
  refine ⟨(u - c) / 2, ⟨?_, ?_, ?_⟩, ?_⟩ <;> omega


#assert_std_axioms limb_masks_cancel module_equation_of_limbs limb_window_reached_once limb_window_iff limb_residue eq_of_congr_mod_p lift_parity lift_window_reached_once

end Dsig.Emit.MlDsaDovetailZk
