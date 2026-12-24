-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirRbr
import Dsig.Crypto.WhirProtocolKat
import Dsig.Piop.Ext5Field

/-!
# `Dsig.Crypto.WhirProxInstance` — the hypotheses of `WhirRbr` hold somewhere

`Prox` is met, with the trivial code bounds (every coefficient list in the list, every challenge
excluded), by the two-round parameter set `Kat.P1` over `F_p`: the generators have the orders the
rounds name, the dimensions link, and the script's forms end at `done`. So `whirRbr` is a state
function of an actual protocol, and its hypotheses are jointly satisfiable. The bounds here say
nothing about any code; they only inhabit the structure.
-/

namespace Dsig.Crypto.Whir.Instance

open Dsig.Piop CommRingOps Dsig.Crypto.Whir Dsig.Crypto.Whir.Kat
open Dsig.BinField (Fp61Elems.elems Fp61Elems.nodup_elems Fp61Elems.mem_elems Fp61Elems.length_elems)
open Dsig.Crypto.LiftWhir (tuples length_tuples)

set_option autoImplicit false

/-- A list of `n` entries of `S` is among the `n`-tuples of `S`. -/
theorem mem_tuples {A : Type} (S : List A) : ∀ (u : List A), (∀ a ∈ u, a ∈ S) → u ∈ tuples S u.length
  | [], _ => by simp [tuples]
  | a :: u, h => by
    simp only [List.length_cons, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨u, mem_tuples S u (fun b hb => h b (by simp [hb])), a, h a (by simp), rfl⟩

/-- Every coefficient list is in the list of all of them. -/
theorem listBound_all (w : K) (n D A : Nat) : ListBound w n D A (p61 ^ D) := by
  intro f
  refine ⟨tuples Fp61Elems.elems D, ?_, fun u hu _ => ?_⟩
  · rw [length_tuples, Fp61Elems.length_elems]; exact Nat.le_refl _
  · rw [← hu]; exact mem_tuples _ u (fun a _ => Fp61Elems.mem_elems a)

open Classical in
/-- Every challenge may be excluded. -/
theorem lineMca_all (w : K) (n D A : Nat) : LineMcaBound Fp61Elems.elems w n D A p61 := by
  intro g0 g1
  rw [← Fp61Elems.length_elems]
  exact List.countP_le_length

def an1 : Ana :=
  { A := fun i => if i = 0 then 5 else 3
    Dk := fun i => if i = 0 then 4 else 2
    ell := fun i => if i = 0 then p61 ^ 16 else p61 ^ 4
    e := fun _ => p61
    ellP := 0
    eMask := 0 }

theorem gen5 : IsGen (gen 5) 5 := ⟨by decide, by decide +kernel⟩
theorem gen4 : IsGen (gen 4) 4 := ⟨by decide, by decide +kernel⟩

theorem prox_P1 : Prox Fp61Elems.elems P1 an1 where
  nodup := Fp61Elems.nodup_elems
  two := by decide
  rounds := by decide
  claimVars := by decide
  gen := fun i hi => by
    match i, hi with
    | 0, _ => exact gen5
    | 1, _ => exact gen4
    | n + 2, h => exact absurd h (by show ¬ n + 2 < 2; omega)
  kd := fun i hi => by
    match i, hi with
    | 0, _ => decide
    | 1, _ => decide
    | n + 2, h => exact absurd h (by show ¬ n + 2 < 2; omega)
  vars := by decide
  dkPos := fun i _ => by
    show 1 ≤ (if i = 0 then 4 else 2)
    split <;> decide
  dkA := fun i _ => by
    show (if i = 0 then 4 else 2) ≤ (if i = 0 then 5 else 3)
    split <;> decide
  link := fun i hi => by
    match i, hi with
    | 0, _ => decide
    | n + 1, h => exact absurd h (by show ¬ n + 1 + 1 < 2; omega)
  final := by decide
  fits := fun i hi => by
    match i, hi with
    | 0, _ => decide
    | 1, _ => decide
    | n + 2, h => exact absurd h (by show ¬ n + 2 < 2; omega)
  list := fun i hi => by
    match i, hi with
    | 0, _ => exact listBound_all _ _ 16 _
    | 1, _ => exact listBound_all _ _ 4 _
    | n + 2, h => exact absurd h (by show ¬ n + 2 < 2; omega)
  mca := fun i _ j _ => lineMca_all _ _ _ _
  pair := fun h => absurd h (by decide)
  mask := fun h => absurd h (by decide)

theorem forms_P1 : formsOk P1 = true := by decide

/-- A phase has at least one challenge. -/
theorem chal_pos : ∀ ph, ph ∈ script P1 → 0 < (chal Fp61Elems.elems P1 ph).length := by
  intro ph _
  have hp : 0 < p61 := by decide
  cases ph <;>
    simp only [chal, List.length_map, length_tuples, Fp61Elems.length_elems,
      Dsig.ConcreteSecurity.Whir.groundChallenges_length, Dsig.ConcreteSecurity.length_words] <;>
    first
      | exact hp
      | exact Nat.pow_pos hp
      | exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- The state function of the two-round protocol over `F_p`. -/
noncomputable def rbr_P1 : RbrStateFunction (whirIop Fp61Elems.elems P1 an1 chal_pos) :=
  whirRbr Fp61Elems.elems P1 an1 prox_P1 forms_P1 chal_pos

/-- The scripts of the three test parameter sets end at `done`; one with no round does not. -/
theorem forms_tests : formsOk P2 = true ∧ formsOk P3 = true ∧ formsOk ({ P1 with rounds := [] } : Params K) = false := by
  decide

end Dsig.Crypto.Whir.Instance
