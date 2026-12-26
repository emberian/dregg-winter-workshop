-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentLinksLowered
import Dsig.Tooth

/-! # The pointer link's serialized exports

Stream 2 of `streamsOf` holds the part, host and pointer claims in that
order. Each coordinate and each value occupies six words. The decoder
reads the five field limbs of a cell and skips the sixth word. -/

namespace PanZk.Zkvm.TransparentLinksLowered

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks PanZk.Zkvm.TransparentLinksSpec PanZk.Zkvm.TransparentLinksSound
open Dsig.BinField Dsig.Piop.PointerLink

set_option autoImplicit false

variable (L : Link) (P : One.Prover BinExt320) (u : List BinExt320) (W : Nat → Nat)

/-- Read any contiguous block of the serialized points and values, including
blocks starting after earlier claims. The offset counts words. -/
theorem exportsAt_streamsOf (pre block rest : List BinExt320)
    (layout : (trueClaims L u W).flatten = pre ++ block ++ rest) :
    ExportsAt (streamsOf L P u W) (6 * pre.length) block := by
  have words : (streamsOf L P u W) 2 = cells 6 (fun j => (trueClaims L u W).flatten.getD j 0) := rfl
  intro i hi
  rw [← Nat.mul_add, extAt_cells 6 (by decide) _ _ 2 _ words, layout, List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]

/-- The three complete claims, at the offsets used by the verifier. -/
theorem exportsClaims_streamsOf :
    ExportsClaims (streamsOf L P u W) 0 (trueClaims L u W) := by
  suffices ∀ (cs : List (List BinExt320)) (pre : List BinExt320),
      (trueClaims L u W).flatten = pre ++ cs.flatten →
      ExportsClaims (streamsOf L P u W) (6 * pre.length) cs from this _ [] rfl
  intro cs
  induction cs with
  | nil => intro _ _; exact True.intro
  | cons c cs ih =>
    intro pre layout
    rw [List.flatten_cons, ← List.append_assoc] at layout
    refine ⟨exportsAt_streamsOf L P u W pre c cs.flatten layout, ?_⟩
    simpa only [List.length_append, Nat.mul_add] using ih (pre ++ c) layout

/-- Fixed claim widths determine the boundaries. Equal streams then determine
every coordinate and the final value of each claim. -/
theorem exportsClaims_unique {S : Streams} {e : Nat} {xs ys : List (List BinExt320)}
    (widths : xs.map List.length = ys.map List.length)
    (hx : ExportsClaims S e xs) (hy : ExportsClaims S e ys) : xs = ys := by
  induction xs generalizing e ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at widths
    | cons y ys =>
      obtain ⟨w, ws⟩ := List.cons.inj widths
      obtain ⟨a, as'⟩ := hx
      obtain ⟨b, bs⟩ := hy
      have eq : x = y := by
        refine List.ext_getElem w fun i hi hj => ?_
        have h := (a i hi).symm.trans (b i hj)
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hj, Option.getD_some] using h
      subst y
      exact congrArg (x :: ·) (ih ws as' bs)

/-- A model prover's three exports pass exactly when they are the lifted
slab claims. The prover supplying values can differ from the one whose
messages occupy stream 0. -/
theorem exportsClaims_iff_trueClaims (Q : One.Prover BinExt320) :
    ExportsClaims (streamsOf L P u W) 0 (claimsOf L Q u) ↔ claimsOf L Q u = trueClaims L u W := by
  constructor
  · intro h
    refine exportsClaims_unique ?_ h (exportsClaims_streamsOf L P u W)
    simp only [claimsOf, trueClaims, claimPts, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton]
  · intro eq
    rw [eq]
    exact exportsClaims_streamsOf L P u W

/-- Substituting even one coordinate or claimed value at the prescribed
widths fails the export check. -/
#tooth changed_export_refused : ∀ (L : Link) (P : One.Prover BinExt320) (u : List BinExt320)
    (W : Nat → Nat) (cs : List (List BinExt320)),
    cs.map List.length = (trueClaims L u W).map List.length → cs ≠ trueClaims L u W →
    ¬ ExportsClaims (streamsOf L P u W) 0 cs := by
  intro L P u W cs widths changed accepted
  exact changed (exportsClaims_unique widths accepted (exportsClaims_streamsOf L P u W))

#assert_std_axioms exportsAt_streamsOf exportsClaims_streamsOf exportsClaims_unique
  exportsClaims_iff_trueClaims changed_export_refused

end PanZk.Zkvm.TransparentLinksLowered
