-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.IntMulOrder
import Dsig.BinField.GF2_128

/-!
# A generator of GF(2^128) for the BitZ exponent checks

The modulus is `z^128 + z^7 + z^2 + z + 1`. The kernel checks that no prime
cofactor power of `z` is one. Multiplication uses polynomial-basis words,
transported to the field by `GF2_128.ofNat_gmul`.
-/

namespace Dsig.Spine.IntMulOrder.F128

set_option autoImplicit false

open Dsig.Piop Dsig.BinField CommRingOps
open Dsig.Compiler.SlabSum (order order_pos)
open Dsig.Spine.IntMulExponent (HasOrder)
open Dsig.Spine.IntMulOrder (powGoW powGoW_map powGo_eq_powGoW hasOrder_of_cofactors)
open Dsig.Sidecar.Prime (IsPrime Entry prodPow checkChain memB checkChain_sound memB_sound)

/-- The residue class of `z`. -/
def generator : GF2_128 := GF2_128.ofNat 2

private def factors : List (Nat × Nat) :=
  [(3, 1), (5, 1), (17, 1), (257, 1), (641, 1), (65537, 1), (274177, 1),
   (6700417, 1), (67280421310721, 1)]

private theorem factorization : prodPow factors = order 128 := by decide +kernel

private def cert : List Entry :=
  [.trial 2, .trial 3, .trial 5, .trial 17, .trial 257, .trial 641, .trial 65537,
   .trial 274177, .trial 6700417, .trial 2998279, .pock 67280421310721 3 [(2, 8), (2998279, 1)]]

private theorem factors_prime : ∀ f ∈ factors, IsPrime f.1 := by
  have checked : checkChain [] cert = true := by decide +kernel
  have inside : factors.all (fun f => memB f.1 (cert.map Entry.n)) = true := by decide +kernel
  intro f hf
  obtain ⟨e, he, eq⟩ := List.mem_map.mp (memB_sound (List.all_eq_true.mp inside f hf))
  rw [← eq]
  exact checkChain_sound checked (by simp) e he

/-- Square and multiply on the polynomial-basis words. -/
private def power (e : Nat) : Nat :=
  powGoW (fun x => Words.gmul 128 0x87 x x) (Words.gmul 128 0x87) (e.log2 + 1) 2 e 1

private theorem power_eq (e : Nat) : GF2_128.ofNat (power e) = npow generator e := by
  have eq := powGoW_map GF2_128.ofNat
    (sq := fun x => Words.gmul 128 0x87 x x) (mulW := Words.gmul 128 0x87)
    (sq' := fun x => mul x x) (mulW' := mul)
    (fun a => GF2_128.ofNat_gmul a a) GF2_128.ofNat_gmul (e.log2 + 1) 2 e 1
  rw [GF2_128.ofNat_one, ← powGo_eq_powGoW] at eq
  exact eq.trans (powBin_eq generator e)

private theorem cofactors : ∀ f ∈ factors, power (order 128 / f.1) ≠ 1 ∧
    power (order 128 / f.1) < 2 ^ 128 := by decide +kernel

private theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128)
    (he : GF2_128.ofNat x = GF2_128.ofNat y) : x = y := by
  with_unfolding_all exact Words.toKN_inj (w := 128) 0x87 (by decide) hx hy he

/-- All nine prime cofactor tests, with the full-order power by Fermat. -/
theorem generator_hasOrder : HasOrder generator (order 128) := by
  have full := npow_card_sub_one GF2_128.elems GF2_128.nodup_elems GF2_128.mem_elems
    (a := generator) (by decide +kernel)
  rw [GF2_128.length_elems] at full
  apply hasOrder_of_cofactors (order_pos (by decide)) full
  intro p hp hd he
  rw [← factorization] at hd
  obtain ⟨f, hf, div⟩ := hp.dvd_prodPow hd
  have eq := hp.eq_of_dvd (factors_prime f hf) div
  rw [eq, ← power_eq] at he
  apply (cofactors f hf).1
  exact ofNat_inj (cofactors f hf).2 (by decide)
    (he.trans GF2_128.ofNat_one.symm)

#assert_std_axioms generator_hasOrder

end Dsig.Spine.IntMulOrder.F128
