import Dsig.Sheetpan.Target
import Dsig.Sheetpan.RegionSem

/-!
# `Dsig.Sheetpan.TargetSound`: what the target rows compute

`total_eq`: on every table satisfying `Target.template` at parameter words
`ps` with `np ≥ 1`, the total slot holds `alpha ^ np * acc + correction`, where `acc` is
the Horner accumulation of the module doc of `Dsig.Sheetpan.Target`. The
subject is the template `dsig-sheetpan` loads, for all parameter words.
-/

namespace Dsig.Sheetpan.TargetSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Target

set_option autoImplicit false

variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (ps : List Nat)

/-- Slot `i` of `main`. -/
def X (i : Nat) : F := cell d 9 w (i / 512) (i % 512)

def g (i : Nat) : Nat := ps.getD i 0

def alphaV : F := X d w (g ps 1)
def look : Nat := if g ps 0 = 0 then 0 else 3

def acc0 : F := alphaV d w ps * X d w (g ps 9) + X d w (g ps 8)

def accL : F :=
  if g ps 0 = 0 then acc0 d w ps
  else alphaV d w ps * (alphaV d w ps * (alphaV d w ps * acc0 d w ps + X d w (g ps 10)) +
    X d w (g ps 4)) + X d w (g ps 5)

def gam (k : Nat) : F := if k < g ps 7 then X d w (g ps 3) else X d w (g ps 2)

/-- Final triple `k`: `a + gamma * (b + gamma * c)`. -/
def tri (k : Nat) : F :=
  X d w (g ps (13 + 3 * k)) + gam d w ps k * (X d w (g ps (14 + 3 * k)) +
    gam d w ps k * X d w (g ps (15 + 3 * k)))

def acc : Nat → F
  | 0 => alphaV d w ps * accL d w ps
  | k + 1 => alphaV d w ps * acc k + tri d w ps k

variable {d w ps}

theorem at_eval (hd : d.Lawful) (env : List Nat) (e : Ex) :
    Term.eval d 9 w 0 ((atT e).inst ps env) = X d w (e.eval ps env) := by
  simp [atT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, X]
  grind

theorem at_eval2 (hd : d.Lawful) (env : List Nat) (e : Ex) :
    Term.eval d 9 w 0 ((atT e 2).inst ps env) = X d w (e.eval ps env) ^ 4 := by
  simp [atT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, X]

/-- A satisfied gate defines its destination. -/
theorem gate_eq (hd : d.Lawful) (env : List Nat) (a b c : TTerm) (dst : Ex) {r : TRow}
    (hr : r = gate a b c dst) (h : (r.inst ps env).Holds d 9 w) :
    X d w (dst.eval ps env) = Term.eval d 9 w 0 (a.inst ps env) * Term.eval d 9 w 0 (b.inst ps env) +
      Term.eval d 9 w 0 (c.inst ps env) := by
  subst hr
  have row := h 0 (Nat.le_refl 0) (by simp [gate, TRow.inst])
  simp only [gate, TRow.inst, TLin.inst, single, ite_true, ite_false, Bool.false_eq_true] at row
  rw [Lin.eval_canon d hd] at row
  simp [Lin.eval, Limbs.eval, hd.zero, List.map] at row
  rw [show Term.eval d 9 w 0 ((atT dst).inst ps env) = X d w (dst.eval ps env) from at_eval hd env dst] at row
  have := hd.char2 (X d w (dst.eval ps env))
  grind

/-- A satisfied `mul` row defines its destination. -/
theorem mul_eq (hd : d.Lawful) {env : List Nat} {a b : TTerm} {dst : Ex}
    (h : ((Target.mul a b dst).inst ps env).Holds d 9 w) :
    X d w (dst.eval ps env) = Term.eval d 9 w 0 (a.inst ps env) * Term.eval d 9 w 0 (b.inst ps env) := by
  have row := h 0 (Nat.le_refl 0) (by simp [Target.mul, TRow.inst])
  simp only [Target.mul, TRow.inst, TLin.inst, single, ite_true, ite_false, Bool.false_eq_true] at row
  rw [Lin.eval_canon d hd] at row
  simp [Lin.eval, Limbs.eval, hd.zero, List.map] at row
  rw [show Term.eval d 9 w 0 ((atT dst).inst ps env) = X d w (dst.eval ps env) from at_eval hd env dst] at row
  have := hd.char2 (X d w (dst.eval ps env))
  grind

theorem rows_eval :
    (region.inst ps []).rows = [first.inst ps []] ++
      ((if g ps 0 = 0 then [] else (List.range 3).map fun i => lookRow.inst ps [i]) ++
      ([scale.inst ps []] ++ ((List.range (g ps 6)).flatMap (fun k =>
        [innerRow.inst ps [k], tripleRow.inst ps [k], accRow.inst ps [k]]) ++
        ((List.range (g ps 12 - 1)).map (fun i => powRow.inst ps [i]) ++ [last.inst ps []])))) := by
  simp [region, TRegion.inst, Many.eval, lookups, triple, Ex.eval, Target.P, g]

theorem look_eval (env : List Nat) : Ex.eval ps env Target.look = look ps := by
  simp [look, Target.look, Ex.eval, Target.P, g]

theorem total_eq (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (Target.template.piece ps).Holds d seg) (hnp : 0 < g ps 12) :
    X d w (base + 3 + look ps + 3 * g ps 6) =
      alphaV d w ps ^ g ps 12 * acc d w ps (g ps 6) + X d w base := by
  have hr : (region.inst ps []).Holds d w := by
    have := h.1 (region.inst ps []) (by
      simp [Tmpl.piece, Target.template, Many.eval, TItem.inst, Piece.regions])
    simp only [region, TRegion.inst, Ex.eval] at this
    rw [hw] at this; exact this
  have mem : ∀ r ∈ (region.inst ps []).rows, r.Holds d 9 w := fun r m => hr.1 r m
  rw [rows_eval] at mem
  have ev := fun env e => @at_eval F _ d w ps hd env e
  -- the first accumulator
  have e1 : X d w (base + 1) = acc0 d w ps := by
    have r := gate_eq hd [] _ _ _ _ (r := first) rfl (mem (first.inst ps []) (by simp))
    simp only [ev] at r
    simpa [acc0, alphaV, g, Ex.eval, Target.P] using r
  -- after the lookup
  have eL : X d w (base + 1 + look ps) = accL d w ps := by
    by_cases h0 : g ps 0 = 0
    · simp [look, accL, h0, e1]
    · have lrow : ∀ i, i < 3 → X d w (base + 2 + i) =
          alphaV d w ps * X d w (base + 1 + i) +
            X d w (g ps (if i < 1 then 10 else if i < 2 then 4 else 5)) := by
        intro i hi
        have r := gate_eq hd [i] _ _ _ _ (r := lookRow) rfl (mem (lookRow.inst ps [i]) (by
            simp only [List.mem_append, List.mem_singleton, h0, ite_false, List.mem_map, List.mem_range]
            exact Or.inr (Or.inl ⟨i, hi, rfl⟩)))
        simp only [ev] at r
        simp only [Target.P, Target.v, Ex.eval, List.getD_cons_zero] at r
        have sel : (if (if i < 1 then 1 else 0) = 0 then if (if i < 2 then 1 else 0) = 0 then 5 else 4
            else 10) = (if i < 1 then 10 else if i < 2 then 4 else 5) := by
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
        rw [sel] at r
        exact r
      have a0 := lrow 0 (by omega)
      have a1 := lrow 1 (by omega)
      have a2 := lrow 2 (by omega)
      simp only [look, h0, ite_false]
      simp only [accL, h0, ite_false]
      simp at a0 a1 a2
      rw [show base + 1 + 3 = base + 2 + 2 by omega, a2, show base + 1 + 2 = base + 2 + 1 by omega, a1,
        show base + 1 + 1 = base + 2 + 0 by omega, a0, show base + 1 + 0 = base + 1 by omega, e1]
  -- the scaled accumulator
  have es : X d w (base + 2 + look ps) = acc d w ps 0 := by
    have hs := mem (scale.inst ps []) (by simp only [List.mem_append, List.mem_singleton]; simp)
    have row := hs 0 (Nat.le_refl 0) (by simp [Target.scale, TRow.inst])
    simp only [Target.scale, TRow.inst, TLin.inst, single, ite_true, ite_false,
      Bool.false_eq_true] at row
    rw [Lin.eval_canon d hd] at row
    simp [Lin.eval, Limbs.eval, hd.zero, ev, Ex.eval, Target.P, look_eval] at row
    have := hd.char2 (X d w (base + 2 + look ps))
    simp only [acc, alphaV, g, ← eL]
    grind
  -- every triple
  have step : ∀ k, k < g ps 6 →
      X d w (base + 2 + look ps + 3 * (k + 1)) =
        alphaV d w ps * X d w (base + 2 + look ps + 3 * k) + tri d w ps k := by
    intro k hk
    have m3 : ∀ r, r = innerRow.inst ps [k] ∨ r = tripleRow.inst ps [k] ∨ r = accRow.inst ps [k] →
        r.Holds d 9 w := fun r hr => mem r (by
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, by rcases hr with h | h | h <;> simp [h]⟩))))
    have r0 := gate_eq hd [k] _ _ _ _ (r := innerRow) rfl (m3 _ (Or.inl rfl))
    have r1 := gate_eq hd [k] _ _ _ _ (r := tripleRow) rfl (m3 _ (Or.inr (Or.inl rfl)))
    have r2 := gate_eq hd [k] _ _ _ _ (r := accRow) rfl (m3 _ (Or.inr (Or.inr rfl)))
    simp only [ev] at r0 r1 r2
    simp only [Ex.eval, Target.P, Target.cell, Target.gammaT, Target.at3, v, look_eval,
      eval_add, List.getD_cons_zero] at r0 r1 r2
    have gk : X d w (if k < g ps 7 then g ps 3 else g ps 2) = gam d w ps k := by
      simp only [gam]; split <;> rfl
    simp only [g] at gk
    have e2 : base + 2 + look ps + 3 * (k + 1) = base + 5 + look ps + 3 * k := by omega
    rw [e2]
    simp only [tri, alphaV, g, ← gk] at r0 r1 r2 ⊢
    rw [r2, r1, r0]
    have c2 := hd.char2
    have e3 : 12 + 3 * k + 1 = 13 + 3 * k := by omega
    have e4 : 12 + 3 * k + 2 = 14 + 3 * k := by omega
    have e5 : 12 + 3 * k + 3 = 15 + 3 * k := by omega
    simp only [e3, e4, e5]
    grind
  have all : ∀ k, k ≤ g ps 6 → X d w (base + 2 + look ps + 3 * k) = acc d w ps k := by
    intro k
    induction k with
    | zero => intro _; simpa using es
    | succ k ih => intro hk; rw [step k (by omega), ih (by omega), acc]
  -- the power of alpha
  have mp : ∀ i, i < g ps 12 - 1 → (powRow.inst ps [i]).Holds d 9 w := fun i hi => mem _ (by
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
  have pw : ∀ i, i < g ps 12 - 1 →
      X d w (base + 3 + look ps + 3 * g ps 6 + 1 + i) = alphaV d w ps ^ (i + 2) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have r := mul_eq hd (env := [0]) (mp 0 hi)
      simp only [Target.powCell, Target.resultT, ev, Ex.eval, Target.P, Target.v, look_eval,
        eval_add, eval_sub, List.getD_cons_zero] at r
      simp only [alphaV, g, ↓reduceIte] at r ⊢
      rw [r]; simp only [Nat.zero_add, Semiring.pow_succ, Semiring.pow_zero]; grind
    | succ i ih =>
      intro hi
      have r := mul_eq hd (env := [i + 1]) (mp (i + 1) hi)
      simp only [Target.powCell, Target.resultT, ev, Ex.eval, Target.P, Target.v, look_eval,
        eval_add, eval_sub, List.getD_cons_zero, Nat.add_one_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel] at r
      have ih' := ih (by omega)
      simp only [alphaV, g] at r ih' ⊢
      rw [r, ih']; simp only [Semiring.pow_succ]; grind
  have hpow : X d w (Ex.eval ps [] Target.powNp) = alphaV d w ps ^ g ps 12 := by
    simp only [Target.powNp, Target.powCell, Target.resultT, Ex.eval, Target.P, look_eval, 
      eval_sub]
    by_cases h1 : g ps 12 = 1
    · simp only [g] at h1; simp only [h1, Nat.sub_self, ↓reduceIte]; simp only [alphaV, g, h1, Semiring.pow_one]
    · have h1' : ps.getD 12 0 - 1 ≠ 0 := by simp only [g] at h1 hnp; omega
      simp only [h1', ↓reduceIte]
      have := pw (g ps 12 - 2) (by omega)
      simp only [g] at this h1 hnp ⊢
      rw [this, show ps.getD 12 0 - 2 + 2 = ps.getD 12 0 by omega]
  have fin := gate_eq hd [] _ _ _ _ (r := last) rfl (mem (last.inst ps []) (by
      simp only [List.mem_append, List.mem_singleton]; simp))
  simp only [ev] at fin
  rw [hpow] at fin
  simp only [Ex.eval, Target.resultT, Target.P, look_eval, eval_add] at fin
  have := all (g ps 6) (Nat.le_refl _)
  simp only [g, alphaV] at this fin ⊢
  rw [fin, this]

end Dsig.Sheetpan.TargetSound
