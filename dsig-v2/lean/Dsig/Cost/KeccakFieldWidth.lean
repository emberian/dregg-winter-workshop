import Dsig.Cost.FieldWidth
import Dsig.BinField.SwitchField

/-!
# The Keccak GKR's layer terms at `GF(2^192)`, and the switch to the opening's field

`crates/dsig-keccak-gkr/src/layer.rs` charges each layer `46` (step 2: the verifier evaluates
the prover's 47-coefficient product polynomial `U` at a drawn `s`), `3` per pack round and per
position round (cubic rounds after the `eq` factor; 11 position rounds) and `2` (step 6, the
`beta` batch), over the challenge field. Run over `K192 = GF(2^192)` instead of `GF(2^320)`,
each is the same count over `2^192`.

* `product_agree_le`: the `46`, counted. Two polynomials of at most `47` coefficients over
  `K192` that differ somewhere agree on at most `46` of its `2^192` elements, so a prover's `U`
  other than the true one passes the evaluation at `s` with probability at most `46 / 2^192`
  (from `schwartzZippel_roots_le_deg`; the drawn `s` is further restricted to generators, a
  subset).
* `layer_terms_admitted_192`: every round numerator of a layer, for any number of pack rounds,
  meets `Everyday80`'s level and envelope at width `192` (`CoTerm.admitsAt 192 .everyday80`).
* `least_width_46`: `174` bits is the least width admitting `46` for `Everyday80`
  (`46 / 2^b ≤ 2^-168` needs `2^b ≥ 46 · 2^168`), so the product round sets the floor; the
  layer's other rounds, `3` and `2`, alone would allow `170` (`least_width_3`, `least_width_2`;
  at `2` the envelope, not the level, binds).
* `switch_terms_admitted_320`: the switch from `K192` claims to the opening's points
  (`Dsig.Piop.FieldSwitch`, `Dsig.BinField.SwitchField`) draws its challenges from `E`, `2` per
  round and `1` for the batching coefficient over `2^320`; its total numerator
  `switchErrorNumerator n = 2 (n + 1) + 1` is admitted at `320` (example at `n = 64`).
-/

namespace Dsig.Cost.KeccakFieldWidth

set_option autoImplicit false

open Dsig.ConcreteSecurity Dsig.Cost.FieldWidth Dsig.Piop Dsig.BinField CommRingOps

/-! ## The `46`, counted -/

/-- Two polynomials of at most `d + 1` coefficients that differ somewhere agree on at most `d`
points of any duplicate-free list. -/
theorem poly_agree_le {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (d : Nat)
    (U V : UniPoly R) (S : List R) (hS : S.Nodup)
    (hU : U.coeffs.length ≤ d + 1) (hV : V.coeffs.length ≤ d + 1)
    (hne : ∃ s, U.eval s ≠ V.eval s) :
    (S.filter fun s => decide (U.eval s = V.eval s)).length ≤ d := by
  have hlen : (U.sub V).coeffs.length ≤ d + 1 := by
    have := UniPoly.subCoeffs_length_le U.coeffs V.coeffs
    show (UniPoly.subCoeffs U.coeffs V.coeffs).length ≤ d + 1
    omega
  have hnz : ∃ c ∈ (U.sub V).coeffs, c ≠ zero := by
    cases hb : (U.sub V).coeffs.all (fun c => decide (c = zero)) with
    | false => exact exists_ne_zero_of_all_false _ hb
    | true =>
      exfalso
      obtain ⟨s, hs⟩ := hne
      apply hs
      apply LawfulCommRing.eq_of_sub_eq_zero
      rw [← UniPoly.eval_sub]
      exact UniPoly.evalCoeffs_eq_zero_of_all_zero s _
        (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))
  have h := schwartzZippel_roots_le_deg d (U.sub V) S hS hlen hnz
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 1
  apply List.filter_congr
  intro s _
  rw [UniPoly.eval_sub]
  exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm

/-- **The product round over `GF(2^192)`.** A 47-coefficient `U` other than the true one (as a
function) agrees with it on at most `46` of the `2^192` elements of `K192`. -/
theorem product_agree_le (U V : UniPoly K192) (hU : U.coeffs.length ≤ 47)
    (hV : V.coeffs.length ≤ 47) (hne : ∃ s, U.eval s ≠ V.eval s) :
    (K192.elems.filter fun s => decide (U.eval s = V.eval s)).length ≤ 46 ∧
      K192.elems.length = 2 ^ 192 :=
  ⟨poly_agree_le 46 U V K192.elems K192.nodup_elems hU hV hne, K192.length_elems⟩

/-! ## The layer's round numerators at width `192` -/

/-- The round numerators of one layer with `packRounds` pack rounds, in transcript order. -/
def layerSchedule (packRounds : Nat) : List Nat :=
  [46] ++ List.replicate packRounds 3 ++ List.replicate 11 3 ++ [2]

def layerTerms (packRounds : Nat) : List CoTerm :=
  (layerSchedule packRounds).map fun k => ⟨"keccak gkr layer round", k⟩

theorem admits_46_192 : CoTerm.admitsAt 192 .everyday80 ⟨"keccak gkr layer round", 46⟩ = true := by
  decide +kernel

theorem admits_3_192 : CoTerm.admitsAt 192 .everyday80 ⟨"keccak gkr layer round", 3⟩ = true := by
  decide +kernel

theorem admits_2_192 : CoTerm.admitsAt 192 .everyday80 ⟨"keccak gkr layer round", 2⟩ = true := by
  decide +kernel

/-- **Every round of a Keccak GKR layer is admitted for `Everyday80` at `GF(2^192)`**, for any
number of pack rounds. -/
theorem layer_terms_admitted_192 (packRounds : Nat) :
    (layerTerms packRounds).all (CoTerm.admitsAt 192 .everyday80) = true := by
  simp only [layerTerms, layerSchedule, List.map_append, List.map_replicate, List.all_append,
    List.all_replicate, List.map_cons, List.map_nil, List.all_cons, List.all_nil, admits_46_192,
    admits_3_192, admits_2_192, Bool.and_true, Bool.true_and]
  split <;> rfl

/-- The least width in `0 .. 512` admitting numerator `k` for `Everyday80`. -/
def leastWidthFor (k : Nat) : Option Nat :=
  (List.range 513).find? fun b => CoTerm.admitsAt b .everyday80 ⟨"", k⟩

/-- **`174` bits is where `46` puts the floor**: admitted at `174`, at no narrower width. -/
theorem least_width_46 : leastWidthFor 46 = some 174 := by decide +kernel

theorem least_width_3 : leastWidthFor 3 = some 170 := by decide +kernel

theorem least_width_2 : leastWidthFor 2 = some 170 := by decide +kernel

/-! ## The switch, over `2^320` -/

/-- The switch's rounds: `2` each, and `1` for the batching coefficient. -/
def switchTerms (n : Nat) : List CoTerm :=
  [⟨"field switch round", 2⟩, ⟨"field switch batch", 1⟩,
    ⟨"field switch total", Dsig.Piop.FieldSwitch.switchErrorNumerator n⟩]

example : (switchTerms 64).all (CoTerm.admitsAt 320 .everyday80) = true := by decide +kernel

#assert_std_axioms poly_agree_le product_agree_le admits_46_192 admits_3_192 admits_2_192
  layer_terms_admitted_192 least_width_46 least_width_3 least_width_2

end Dsig.Cost.KeccakFieldWidth
