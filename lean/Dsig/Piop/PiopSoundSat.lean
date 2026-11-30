/-
# `Dsig.Piop.PiopSoundSat` — the clauses of `Sat` against the verifier, and `piop_sound`

1. `admissible_of_validate`: what `validateDescriptor` acceptance gives the soundness theorems
   (`Admissible`): row counts, gate degrees, resolved tables, affine bus terms, unit numerators,
   equal arities.
2. Booleanity: with every gate of `Sat` holding, a unit numerator (`isUnitNumerator`) is `0` or
   `1` on every row (`unit_value`), so a bus clause failing only through a selector or a
   multiplicity is a gate clause failing.
3. The bus clauses: a LogUp pull or Before bound with a tuple whose source and target weights
   differ, or a LinMem bus with a tuple pushed and popped a different number of times, gives
   the hypotheses of `verify_bus_sound` on that bus's rows.
4. `piop_sound`: `¬ Sat d pub C` bounds the accepting runs whose claims hold on `C`.
-/
import Dsig.Piop.PiopSoundBal

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Admissibility from `validateDescriptor` -/

section Validate

theorem throw_bind_ne {ε α β : Type} (e : ε) (f : α → Except ε β) (b : β) :
    ((throw e : Except ε α) >>= f) ≠ .ok b := by
  intro h; cases h

/-- A `for` loop over a list in `Except` whose body always yields: every body ran to `ok`. -/
theorem forIn_ok_all {α ε : Type} (P : α → Prop) (f : α → PUnit.{1} → Except ε (ForInStep PUnit.{1}))
    (hf : ∀ x s, f x PUnit.unit = .ok s → P x ∧ s = .yield PUnit.unit) :
    ∀ (l : List α) (r : PUnit.{1}), forIn l PUnit.unit f = .ok r → ∀ x ∈ l, P x
  | [], _, _, x, hx => by cases hx
  | a :: l, r, h, x, hx => by
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := bind_ok h
    obtain ⟨ha, rfl⟩ := hf a s hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact forIn_ok_all P f hf l r h x hx

theorem ite_jp {ε β : Type} {c : Prop} [Decidable c] {jp : Unit → Except ε β} {e : ε} {v : β}
    (h : (if c then jp () else ((throw e : Except ε Unit) >>= jp)) = .ok v) :
    c ∧ jp () = .ok v := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; cases h

theorem ite_last {ε β : Type} {c : Prop} [Decidable c] {y : β} {e : ε} {v : β}
    (h : (if c then pure y else ((throw e : Except ε Unit) >>= fun _ => pure y)) = .ok v) :
    c ∧ v = y := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h; cases h; exact ⟨hc, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; cases h

theorem validateTable_rows {t : EmitTable} (h : validateTable t = .ok ()) :
    1 ≤ t.logRows ∧ t.logRows ≤ 24 := by
  unfold validateTable at h
  obtain ⟨_, h⟩ := ite_jp h
  obtain ⟨hc, _⟩ := ite_jp h
  simpa using hc

/-- What the PIOP soundness theorems need of a descriptor; `validateDescriptor` establishes it. -/
structure Admissible (d : CanonicalDescriptor) : Prop where
  rows : ∀ t ∈ d.tables, 1 ≤ t.logRows ∧ t.logRows ≤ 24
  gates : ∀ g ∈ d.polyGates, (findTable d g.table).isSome ∧ exprDegree g.expr ≤ 8
  logup : ∀ p ∈ d.logupPulls, ∃ src tgt, findTable d p.source = some src ∧
    findTable d p.target = some tgt ∧ affineValidOn src p.selector = true ∧
    isUnitNumerator d src p.selector = true ∧ tupleValidOn src p.sourceTuple = true ∧
    tupleValidOn tgt p.targetTuple = true ∧ p.sourceTuple.length = p.targetTuple.length
  linmem : ∀ b ∈ d.linmemBuses, b.terms.length ≤ 64 ∧ ∃ first rest, b.terms = first :: rest ∧
    ∀ tm ∈ b.terms, (tm.op = "push" ∨ tm.op = "pop") ∧ ∃ t, findTable d tm.table = some t ∧
      affineValidOn t tm.multiplicity = true ∧ isUnitNumerator d t tm.multiplicity = true ∧
      tupleValidOn t tm.tuple = true ∧ tm.tuple.length = first.tuple.length
  before : ∀ bb ∈ d.beforeBounds, ∃ t rt, findTable d bb.table = some t ∧
    findTable d bb.rangeTable = some rt ∧ affineValidOn t bb.lower = true ∧
    affineValidOn t bb.upper = true ∧ affineValidOn t bb.selector = true ∧
    isUnitNumerator d t bb.selector = true

theorem admissible_of_validate (d : CanonicalDescriptor) (h : validateDescriptor d = .ok ()) :
    Admissible d := by
  unfold validateDescriptor at h
  obtain ⟨_, h⟩ := ite_jp h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ite_jp h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ite_jp h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨_, h4, h⟩ := bind_ok h
  obtain ⟨_, h5, _⟩ := bind_ok h
  refine ⟨forIn_ok_all _ _ (fun t s hs => by
      obtain ⟨_, hv, hs⟩ := bind_ok hs
      cases hs
      exact ⟨validateTable_rows hv, rfl⟩) _ _ h1,
    forIn_ok_all _ _ (fun g s hs => by
      obtain ⟨_, hs⟩ := ite_jp hs
      revert hs
      cases hft : findTable d g.table with
      | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
      | some t =>
        intro hs
        obtain ⟨_, hs⟩ := ite_jp hs
        obtain ⟨hc, rfl⟩ := ite_last hs
        simp at hc
        exact ⟨⟨rfl, hc.2⟩, rfl⟩) _ _ h2,
    forIn_ok_all _ _ (fun p s hs => by
      obtain ⟨_, hs⟩ := ite_jp hs
      revert hs
      cases hsrc : findTable d p.source with
      | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
      | some src =>
        cases htgt : findTable d p.target with
        | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
        | some tgt =>
          intro hs
          obtain ⟨hsel, hs⟩ := ite_jp hs
          obtain ⟨_, hs⟩ := ite_jp hs
          obtain ⟨htup, hs⟩ := ite_jp hs
          obtain ⟨har, rfl⟩ := ite_last hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hsel htup har
          exact ⟨⟨src, tgt, rfl, rfl, hsel.1, hsel.2, htup.1, htup.2, har⟩, rfl⟩) _ _ h3,
    forIn_ok_all _ _ (fun b s hs => by
      obtain ⟨_, hs⟩ := ite_jp hs
      revert hs
      cases hterms : b.terms with
      | nil => intro hs; exact absurd hs (throw_bind_ne _ _ _)
      | cons first rest =>
        intro hs
        obtain ⟨h64, hs⟩ := ite_jp hs
        obtain ⟨_, hin, hs⟩ := bind_ok hs
        cases hs
        refine ⟨⟨h64, first, rest, rfl, ?_⟩, rfl⟩
        rw [← hterms] at hin ⊢
        exact forIn_ok_all _ _ (fun tm s hs => by
          obtain ⟨hop, hs⟩ := ite_jp hs
          revert hs
          cases ht : findTable d tm.table with
          | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
          | some t =>
            intro hs
            obtain ⟨hm, hs⟩ := ite_jp hs
            obtain ⟨htup, rfl⟩ := ite_last hs
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hop hm htup
            exact ⟨⟨hop, t, rfl, hm.1, hm.2, htup.1, htup.2⟩, rfl⟩) _ _ hin) _ _ h4,
    forIn_ok_all _ _ (fun bb s hs => by
      obtain ⟨_, hs⟩ := ite_jp hs
      revert hs
      cases ht : findTable d bb.table with
      | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
      | some t =>
        cases hrt : findTable d bb.rangeTable with
        | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
        | some rt =>
          intro hs
          obtain ⟨hlu, hs⟩ := ite_jp hs
          obtain ⟨hsel, hs⟩ := ite_jp hs
          simp only [Bool.and_eq_true] at hlu hsel
          revert hs
          cases hfc : findColumn rt bb.rangeColumn with
          | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
          | some col =>
            cases col with
            | preprocessedIndex _ =>
              intro hs
              obtain ⟨_, rfl⟩ := ite_last hs
              exact ⟨⟨t, rt, rfl, rfl, hlu.1, hlu.2, hsel.1, hsel.2⟩, rfl⟩
            | _ => intro hs; exact absurd hs (throw_bind_ne _ _ _)) _ _ h5⟩

end Validate

/-! ## 2. What admissibility gives the soundness theorems -/

section Consequences

variable (d : CanonicalDescriptor)

theorem getD_mem_tables {ti : Nat} (h : ti < d.tables.length) :
    d.tables.getD ti ⟨"", 0, []⟩ ∈ d.tables := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem lt_of_mem_gkrTables {ti : Nat} (h : ti ∈ gkrTables d) : ti < d.tables.length := by
  simp only [gkrTables, List.mem_filter, List.mem_range] at h
  exact h.1

theorem lt_of_mem_zcTables {ti : Nat} (h : ti ∈ zcTables d) : ti < d.tables.length := by
  simp only [zcTables, List.mem_filter, List.mem_range] at h
  exact h.1

theorem Admissible.hN {d : CanonicalDescriptor} (ha : Admissible d) :
    ∀ ti ∈ gkrTables d, 1 ≤ (d.tables.getD ti ⟨"", 0, []⟩).logRows :=
  fun _ h => (ha.rows _ (getD_mem_tables d (lt_of_mem_gkrTables d h))).1

theorem affine_deg {t : EmitTable} {e : EmitExpr} (h : affineValidOn t e = true) :
    exprDegree e ≤ 1 := by
  unfold affineValidOn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem tuple_deg {t : EmitTable} {tup : List EmitExpr} (h : tupleValidOn t tup = true) :
    ∀ e ∈ tup, exprDegree e ≤ 1 := by
  unfold tupleValidOn at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact fun e he => affine_deg (h.2 e he)

theorem Admissible.affine {d : CanonicalDescriptor} (ha : Admissible d) :
    ∀ tm ∈ (buses d).flatten, TermAffine tm := by
  intro tm htm
  simp only [buses, List.flatten_append, List.mem_append, List.mem_flatten, List.mem_map] at htm
  rcases htm with (⟨_, ⟨p, hp, rfl⟩, htm⟩ | ⟨_, ⟨b, hb, rfl⟩, htm⟩) | ⟨_, ⟨bb, hbb, rfl⟩, htm⟩
  · obtain ⟨src, tgt, _, _, hsel, _, hst, htt, _⟩ := ha.logup p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at htm
    rcases htm with rfl | rfl
    · exact ⟨affine_deg hsel, tuple_deg hst⟩
    · exact ⟨by simp [exprDegree], tuple_deg htt⟩
  · obtain ⟨_, first, rest, _, hall⟩ := ha.linmem b hb
    obtain ⟨tm0, htm0, rfl⟩ := List.mem_map.mp htm
    obtain ⟨_, t, _, hm, _, htup, _⟩ := hall tm0 htm0
    refine ⟨?_, tuple_deg htup⟩
    have := affine_deg hm
    split <;> simp only [exprDegree] <;> omega
  · obtain ⟨t, rt, _, _, hlo, hup, hsel, _⟩ := ha.before bb hbb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at htm
    rcases htm with rfl | rfl
    · refine ⟨affine_deg hsel, ?_⟩
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      subst he
      have := affine_deg hlo
      have := affine_deg hup
      simp only [exprDegree]
      omega
    · refine ⟨by simp [exprDegree], ?_⟩
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      subst he
      simp [exprDegree]

theorem Admissible.termAffine {d : CanonicalDescriptor} (ha : Admissible d) (bk : Nat × Nat) :
    TermAffine (termAt d bk) := by
  obtain ⟨bi, k⟩ := bk
  by_cases hb : bi < (buses d).length
  · by_cases hk : k < ((buses d).getD bi []).length
    · exact ha.affine _ (termAt_mem d bi k hb hk)
    · unfold termAt
      rw [List.getD_eq_getElem?_getD (l := (buses d).getD bi []), List.getElem?_eq_none (by omega),
        Option.getD_none]
      exact ⟨by simp [exprDegree], by simp⟩
  · unfold termAt
    rw [List.getD_eq_getElem?_getD (l := buses d), List.getElem?_eq_none (by omega), Option.getD_none]
    simp only [List.getD_nil]
    exact ⟨by simp [exprDegree], by simp⟩

theorem foldr_max_le {α : Type} (f : α → Nat) (B : Nat) : ∀ l : List α, (∀ x ∈ l, f x ≤ B) →
    (l.map f).foldr max 0 ≤ B
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self, foldr_max_le f B l (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem Admissible.hdeg {d : CanonicalDescriptor} (ha : Admissible d) (ti : Nat) :
    zcDeg d ti + 1 ≤ p61 := by
  have : ((gatesOf d ti).map (fun g => exprDegree g.expr)).foldr max 0 ≤ 8 :=
    foldr_max_le _ 8 _ (fun g hg => (ha.gates g (List.mem_filter.mp hg).1).2)
  have hp : (10 : Nat) ≤ p61 := by decide
  show ((gatesOf d ti).map (fun g => exprDegree g.expr)).foldr max 0 + 1 + 1 ≤ p61
  omega

end Consequences

end Dsig.Piop.Verifier
