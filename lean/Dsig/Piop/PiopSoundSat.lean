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

/-! ## 3. Booleanity: unit numerators are `0` or `1` when the gates hold -/

section Bool

/-- `booleanityGateTarget`'s local `matchPair`. -/
def bgtPair (colNode subNode : EmitExpr) : Option String :=
  match colNode, subNode with
  | .col c, .sub (.col d) (.const 1) => if c == d then some c else none
  | .col c, .sub (.const 1) (.col d) => if c == d then some c else none
  | _, _ => none

theorem bgtPair_some {x y : EmitExpr} {c : String} (h : bgtPair x y = some c) :
    x = .col c ∧ (y = .sub (.col c) (.const 1) ∨ y = .sub (.const 1) (.col c)) := by
  unfold bgtPair at h
  split at h
  · split at h
    · cases h; rename_i hcd; simp at hcd; subst hcd; simp
    · cases h
  · split at h
    · cases h; rename_i hcd; simp at hcd; subst hcd; simp
    · cases h
  · cases h

theorem bgt_shape {e : EmitExpr} {c : String} (h : booleanityGateTarget e = some c) :
    ∃ a b, e = .mul [a, b] ∧ ((a = .col c ∧ (b = .sub (.col c) (.const 1) ∨ b = .sub (.const 1) (.col c))) ∨
      (b = .col c ∧ (a = .sub (.col c) (.const 1) ∨ a = .sub (.const 1) (.col c)))) := by
  unfold booleanityGateTarget at h
  split at h
  · rename_i a b
    refine ⟨a, b, rfl, ?_⟩
    have h' : (match bgtPair a b with | some c => some c | none => bgtPair b a) = some c := h
    revert h'
    cases hab : bgtPair a b with
    | some c' => intro h'; cases h'; exact Or.inl (bgtPair_some hab)
    | none => intro h'; exact Or.inr (bgtPair_some h')
  · cases h

theorem fp61_zero : (Fp61.ofNat 0 : Fp61) = CommRingOps.zero := rfl
theorem fp61_one : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl

/-- **A booleanity gate that vanishes makes its column `0` or `1`.** -/
theorem bgt_bool {e : EmitExpr} {c : String} (h : booleanityGateTarget e = some c)
    (env : String → Fp61) (h0 : evalEmitExpr env e = Fp61.ofNat 0) :
    env c = Fp61.ofNat 0 ∨ env c = Fp61.ofNat 1 := by
  obtain ⟨a, b, rfl, hab⟩ := bgt_shape h
  simp only [evalEmitExpr, evalEmitMul, mul_one] at h0
  rw [fp61_zero] at h0 ⊢
  rw [fp61_one]
  rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · rcases mul_eq_zero _ _ h0 with h | h
    · exact Or.inl h
    · exact Or.inr (eq_of_sub_eq_zero h)
  · rcases mul_eq_zero _ _ h0 with h | h
    · exact Or.inl h
    · exact Or.inr (eq_of_sub_eq_zero h).symm
  · rcases mul_eq_zero _ _ h0 with h | h
    · exact Or.inr (eq_of_sub_eq_zero h)
    · exact Or.inl h
  · rcases mul_eq_zero _ _ h0 with h | h
    · exact Or.inr (eq_of_sub_eq_zero h).symm
    · exact Or.inl h

variable (d : CanonicalDescriptor) (pub C : TableAssignment)

theorem find_name_of_findTable {name : String} {t : EmitTable} (ht : findTable d name = some t) :
    d.tables.find? (fun t' => t'.name == t.name) = some t := by
  have hn : t.name = name := by simpa using List.find?_some ht
  rw [hn]
  exact ht

theorem polyGateSat_rows {g : EmitPolyGate} {t : EmitTable}
    (hfind : d.tables.find? (fun t' => t'.name == g.table) = some t)
    (hg : polyGateSat d pub C g = true) (r : Nat) (hr : r < 2 ^ t.logRows) :
    evalEmitExpr (evalEmitColAt (d := d) pub C t r) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at hg
  rw [hfind] at hg
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hg
  exact hg r (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hr)

/-- **A boolean column is `0` or `1` on every row** when every gate holds. -/
theorem boolCol_value (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) {name : String}
    {t : EmitTable} (ht : findTable d name = some t) {c : String}
    (hb : isBooleanColumn d t c = true) (r : Nat) (hr : r < 2 ^ t.logRows) :
    evalEmitColAt (d := d) pub C t r c = Fp61.ofNat 0 ∨
      evalEmitColAt (d := d) pub C t r c = Fp61.ofNat 1 := by
  unfold isBooleanColumn at hb
  have hcol : ∀ col, findColumn t c = some col → evalEmitColAt (d := d) pub C t r c = match col with
      | .committed n => C t.name n r
      | .pubCol n => pub t.name n r
      | .preprocessedIndex _ => Fp61.ofNat r
      | .preprocessedValues _ vs => Fp61.ofNat (vs[r]?.getD 0) := by
    intro col hc
    unfold evalEmitColAt
    unfold findColumn at hc
    rw [hc]
    cases col <;> rfl
  have hgate : (d.polyGates.any (fun g => g.table == t.name && booleanityGateTarget g.expr == some c))
      = true → evalEmitColAt (d := d) pub C t r c = Fp61.ofNat 0 ∨
        evalEmitColAt (d := d) pub C t r c = Fp61.ofNat 1 := by
    intro hany
    obtain ⟨g, hgm, hgc⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hgc
    have hfind : d.tables.find? (fun t' => t'.name == g.table) = some t := by
      rw [hgc.1]; exact find_name_of_findTable d ht
    exact bgt_bool hgc.2 _ (polyGateSat_rows d pub C hfind (hg g hgm) r hr)
  revert hb
  cases hfc : findColumn t c with
  | none => intro hb; cases hb
  | some col =>
    cases col with
    | committed n => exact hgate
    | pubCol n => exact hgate
    | preprocessedIndex n => intro hb; cases hb
    | preprocessedValues n vs =>
      intro hb
      rw [hcol _ hfc]
      show Fp61.ofNat (vs[r]?.getD 0) = _ ∨ Fp61.ofNat (vs[r]?.getD 0) = _
      have hle : vs[r]?.getD 0 ≤ 1 := by
        by_cases hlt : r < vs.length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact of_decide_eq_true (List.all_eq_true.mp hb _ (List.getElem_mem hlt))
        · rw [List.getElem?_eq_none (by omega)]; simp
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])

/-- **A unit numerator is `0` or `1` on every row** when every gate holds. -/
theorem unit_value (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) {name : String}
    {t : EmitTable} (ht : findTable d name = some t) {e : EmitExpr}
    (hu : isUnitNumerator d t e = true) (r : Nat) (hr : r < 2 ^ t.logRows) :
    evalEmitExpr (evalEmitColAt (d := d) pub C t r) e = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt (d := d) pub C t r) e = Fp61.ofNat 1 := by
  unfold isUnitNumerator at hu
  split at hu
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact boolCol_value d pub C hg ht hu r hr
  · rename_i c
    show CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt (d := d) pub C t r c) = _ ∨
      CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt (d := d) pub C t r c) = _
    rcases boolCol_value d pub C hg ht hu r hr with h | h
    · rw [h, fp61_zero, sub_zero]; exact Or.inr rfl
    · rw [h, sub_self]; exact Or.inl rfl
  · cases hu

end Bool

/-! ## 4. `Sat`'s weights embedded in the verifier's field -/

section Embed

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

/-- `Sat`'s `(weight, tuple)` rows read in `F`. -/
def embedRows (rows : List (Fp61 × List Fp61)) : List (F × List F) :=
  rows.map (fun r => (ι r.1, r.2.map ι))

theorem map_inj_of (hι : NodeEmb ι) : ∀ (a b : List Fp61), a.map ι = b.map ι → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hι.inj x y h.1, map_inj_of hι a b h.2]

theorem tupleW_cons (w : F) (t : List F) (rows : List (F × List F)) (τ : List F) :
    tupleW ((w, t) :: rows) τ = add (if t = τ then w else zero) (tupleW rows τ) := by
  unfold tupleW
  by_cases h : t = τ
  · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right_of_eq_false _ _ (eq_false h),
      zero_add]

theorem tupleW_append (a b : List (F × List F)) (τ : List F) :
    tupleW (a ++ b) τ = add (tupleW a τ) (tupleW b τ) := by
  unfold tupleW
  rw [List.filter_append, List.map_append, sumF_append]

/-- **The embedded tuple weight is the embedded `tupleWeightSum`.** -/
theorem tupleW_embed (hι : FpHom ι) (τ : List Fp61) : ∀ rows : List (Fp61 × List Fp61),
    tupleW (embedRows ι rows) (τ.map ι) = ι (tupleWeightSum rows τ)
  | [] => hι.map_zero.symm
  | (w, t) :: rows => by
    show tupleW ((ι w, t.map ι) :: embedRows ι rows) (τ.map ι) = ι (CommRingOps.add _ _)
    rw [tupleW_cons, tupleW_embed hι τ rows, hι.map_add]
    congr 1
    by_cases h : t = τ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg (List.map ι) h)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simpa using h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => h (map_inj_of ι hι.toNodeEmb _ _ e))),
        ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h))]
      exact hι.map_zero.symm

theorem tupleWeightSum_append (a b : List (Fp61 × List Fp61)) (τ : List Fp61) :
    tupleWeightSum (a ++ b) τ = CommRingOps.add (tupleWeightSum a τ) (tupleWeightSum b τ) := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons r a ih =>
    obtain ⟨w, t⟩ := r
    show CommRingOps.add _ (tupleWeightSum (a ++ b) τ) = CommRingOps.add (CommRingOps.add _ _) _
    rw [ih, add_assoc]

theorem tupleWeightSum_neg (τ : List Fp61) : ∀ rows : List (Fp61 × List Fp61),
    tupleWeightSum (rows.map (fun r => (CommRingOps.neg r.1, r.2))) τ
      = CommRingOps.neg (tupleWeightSum rows τ)
  | [] => (neg_zero Fp61).symm
  | (w, t) :: rows => by
    show CommRingOps.add _ (tupleWeightSum (rows.map _) τ) = CommRingOps.neg (CommRingOps.add _ _)
    have e : (if (t == τ) = true then CommRingOps.neg w else Fp61.ofNat 0)
        = CommRingOps.neg (if (t == τ) = true then w else Fp61.ofNat 0) := by
      by_cases h : (t == τ) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
        exact (neg_zero Fp61).symm
    rw [tupleWeightSum_neg τ rows, neg_add, e]

/-- **An unequal source and target weight is a nonzero embedded weight.** -/
theorem embed_imbalance (hι : FpHom ι) (srcE tgtE : List (Fp61 × List Fp61)) (τ : List Fp61)
    (h : tupleWeightSum srcE τ ≠ tupleWeightSum tgtE τ) :
    tupleW (embedRows ι srcE ++ embedRows ι (tgtE.map (fun r => (CommRingOps.neg r.1, r.2))))
      (τ.map ι) ≠ zero := by
  rw [tupleW_append, tupleW_embed ι hι, tupleW_embed ι hι, tupleWeightSum_neg, ← hι.map_add]
  intro h0
  apply h
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg]
  exact hι.inj _ _ (h0.trans hι.map_zero.symm)

end Embed

/-! ## 5. Two-term buses: LogUp pulls and Before bounds -/

section Pull

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment)

theorem getD_tableIdx {name : String} {t : EmitTable} (ht : findTable d name = some t) :
    d.tables.getD (tableIdx d name) ⟨"", 0, []⟩ = t := by
  unfold findTable at ht
  rw [List.find?_eq_getElem?_findIdx] at ht
  rw [List.getD_eq_getElem?_getD]
  unfold tableIdx
  rw [ht]; rfl

theorem evalF_rowEnv (hι : FpHom ι) (ti x : Nat) (e : EmitExpr) :
    evalF ι (rowEnv ι d pub C [] ti x) e
      = ι (evalEmitExpr (evalEmitColAt (d := d) pub C (d.tables.getD ti ⟨"", 0, []⟩) x) e) := by
  rw [evalEmitExpr_hom ι hι]
  apply evalF_congr
  intro nm _
  exact colTab_evalEmitColAt ι hι d pub C ti nm x

/-- `Sat`'s entries of one bus term on table `t`: the weight `w` and the tuple on each row. -/
def satEntries (t : EmitTable) (w : EmitExpr) (tup : List EmitExpr) : List (Fp61 × List Fp61) :=
  (List.range (1 <<< t.logRows)).map (fun r =>
    (evalEmitExpr (evalEmitColAt (d := d) pub C t r) w,
     evalEmitTuple (evalEmitColAt (d := d) pub C t r) tup))

theorem satEntries_neg (t : EmitTable) (w : EmitExpr) (tup : List EmitExpr) :
    satEntries d pub C t (.neg w) tup
      = (satEntries d pub C t w tup).map (fun r => (CommRingOps.neg r.1, r.2)) := by
  unfold satEntries
  rw [List.map_map]
  rfl

theorem satEntries_len (t : EmitTable) (w : EmitExpr) (tup : List EmitExpr) :
    ∀ e ∈ satEntries d pub C t w tup, e.2.length = tup.length := by
  intro e he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
  simp [evalEmitTuple]

/-- The rows of term `k` of bus `bi` (one summand of `busRows`). -/
def termRows (deferred : List (Nat × Nat)) (bi k : Nat) : List (F × List F) :=
  (List.range (2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows)).map (fun x =>
    (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x) (termAt d (bi, k)).num,
     (termAt d (bi, k)).tuple.map (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x))))

theorem busRows_eq (deferred : List (Nat × Nat)) (bi : Nat) :
    busRows ι d pub C deferred bi
      = (List.range ((buses d).getD bi []).length).flatMap (termRows ι d pub C deferred bi) := rfl

/-- **A term's rows are `Sat`'s entries, embedded.** -/
theorem termRows_sat (hι : FpHom ι) (bi k : Nat) {name : String} {t : EmitTable}
    (htab : (termAt d (bi, k)).table = tableIdx d name) (ht : findTable d name = some t) :
    termRows ι d pub C [] bi k
      = embedRows ι (satEntries d pub C t (termAt d (bi, k)).num (termAt d (bi, k)).tuple) := by
  unfold termRows embedRows satEntries
  rw [List.map_map, htab, getD_tableIdx d ht, Nat.shiftLeft_eq, Nat.one_mul]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, evalF_rowEnv ι d pub C hι, getD_tableIdx d ht, evalEmitTuple,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, evalF_rowEnv ι d pub C hι, getD_tableIdx d ht]

theorem buses_getD_left (j : Nat) (hj : j < d.logupPulls.length) :
    (buses d).getD j [] =
      [⟨tableIdx d d.logupPulls[j].source, d.logupPulls[j].selector, d.logupPulls[j].sourceTuple⟩,
       ⟨tableIdx d d.logupPulls[j].target, .neg (.col d.logupPulls[j].multiplicity),
        d.logupPulls[j].targetTuple⟩] := by
  unfold buses
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj),
    List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem buses_getD_right (j : Nat) (hj : j < d.beforeBounds.length) :
    (buses d).getD (d.logupPulls.length + d.linmemBuses.length + j) [] =
      [⟨tableIdx d d.beforeBounds[j].table, d.beforeBounds[j].selector,
        [.sub (.sub d.beforeBounds[j].upper d.beforeBounds[j].lower) (.const 1)]⟩,
       ⟨tableIdx d d.beforeBounds[j].rangeTable, .neg (.col d.beforeBounds[j].multiplicity),
        [.col d.beforeBounds[j].rangeColumn]⟩] := by
  unfold buses
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_eq_getElem hj]
  rfl

/-- **A two-term bus with an imbalanced tuple has the hypotheses of `verify_bus_sound`.** -/
theorem pull_hyps (hι : FpHom ι) (j : Nat) (nS nT m : String) (sel : EmitExpr)
    (tupS tupT : List EmitExpr)
    (hbus : (buses d).getD j [] = [⟨tableIdx d nS, sel, tupS⟩, ⟨tableIdx d nT, .neg (.col m), tupT⟩])
    {src tgt : EmitTable} (hs : findTable d nS = some src) (ht : findTable d nT = some tgt)
    (hlen : tupS.length = tupT.length)
    (hbad : ∃ e ∈ satEntries d pub C src sel tupS ++ satEntries d pub C tgt (.col m) tupT,
      tupleWeightSum (satEntries d pub C src sel tupS) e.2
        ≠ tupleWeightSum (satEntries d pub C tgt (.col m) tupT) e.2) :
    (∀ r ∈ busRows ι d pub C [] j, r.2.length = tupS.length) ∧
    ∃ t : List F, t.length = tupS.length ∧ tupleW (busRows ι d pub C [] j) t ≠ zero := by
  have h0 : termAt d (j, 0) = ⟨tableIdx d nS, sel, tupS⟩ := by unfold termAt; rw [hbus]; rfl
  have h1 : termAt d (j, 1) = ⟨tableIdx d nT, .neg (.col m), tupT⟩ := by
    unfold termAt; rw [hbus]; rfl
  have hrows : busRows ι d pub C [] j = embedRows ι (satEntries d pub C src sel tupS)
      ++ embedRows ι ((satEntries d pub C tgt (.col m) tupT).map
          (fun r => (CommRingOps.neg r.1, r.2))) := by
    rw [busRows_eq, hbus]
    show termRows ι d pub C [] j 0 ++ (termRows ι d pub C [] j 1 ++ []) = _
    rw [List.append_nil, termRows_sat ι d pub C hι j 0 (by rw [h0]) hs,
      termRows_sat ι d pub C hι j 1 (by rw [h1]) ht, h0, h1, satEntries_neg]
  rw [hrows]
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      simp only [List.length_map]
      exact satEntries_len d pub C _ _ _ e he
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      simp only [List.length_map]
      rw [hlen]
      exact satEntries_len d pub C _ _ _ e' he'
  · obtain ⟨e, he, hne⟩ := hbad
    refine ⟨e.2.map ι, ?_, embed_imbalance ι hι _ _ _ hne⟩
    rw [List.length_map]
    rcases List.mem_append.mp he with he | he
    · exact satEntries_len d pub C _ _ _ e he
    · rw [hlen]; exact satEntries_len d pub C _ _ _ e he

end Pull

/-! ## 6. The LogUp and Before clauses of `Sat` -/

section SatPull

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment)

theorem unit_entries (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) {name : String}
    {t : EmitTable} (ht : findTable d name = some t) {e : EmitExpr}
    (hu : isUnitNumerator d t e = true) (tup : List EmitExpr) :
    (satEntries d pub C t e tup).all (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1)
      = true := by
  apply List.all_eq_true.mpr
  intro en hen
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hen
  have hr : r < 2 ^ t.logRows := by
    have := List.mem_range.mp hr; rwa [Nat.shiftLeft_eq, Nat.one_mul] at this
  rcases unit_value d pub C hg ht hu r hr with h | h <;> simp [h]

theorem imbalance_of_all_false {srcE tgtE : List (Fp61 × List Fp61)}
    (h : (srcE ++ tgtE).all (fun (_, tup) => tupleWeightSum srcE tup == tupleWeightSum tgtE tup)
      = false) :
    ∃ e ∈ srcE ++ tgtE, tupleWeightSum srcE e.2 ≠ tupleWeightSum tgtE e.2 := by
  obtain ⟨e, he, hne⟩ := List.all_eq_false.mp h
  exact ⟨e, he, by simpa using hne⟩

/-- **A failing LogUp clause, gates holding, is an imbalanced bus.** -/
theorem logup_hyps (hι : FpHom ι) (ha : Admissible d)
    (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) (j : Nat) (hj : j < d.logupPulls.length)
    (hsat : logupPullSat d pub C d.logupPulls[j] = false) :
    (∀ r ∈ busRows ι d pub C [] j, r.2.length = d.logupPulls[j].sourceTuple.length) ∧
    ∃ t : List F, t.length = d.logupPulls[j].sourceTuple.length ∧
      tupleW (busRows ι d pub C [] j) t ≠ zero := by
  obtain ⟨src, tgt, hs, ht, _, hu, _, _, hlen⟩ := ha.logup _ (List.getElem_mem hj)
  refine pull_hyps ι d pub C hι j _ _ _ _ _ _ (buses_getD_left d j hj) hs ht hlen ?_
  have hb := unit_entries d pub C hg hs hu d.logupPulls[j].sourceTuple
  unfold logupPullSat at hsat
  unfold findTable at hs ht
  rw [hs, ht] at hsat
  change ((satEntries d pub C src d.logupPulls[j].selector d.logupPulls[j].sourceTuple).all
      (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (satEntries d pub C src d.logupPulls[j].selector d.logupPulls[j].sourceTuple ++
      satEntries d pub C tgt (.col d.logupPulls[j].multiplicity) d.logupPulls[j].targetTuple).all
      (fun (_, tup) =>
        tupleWeightSum (satEntries d pub C src d.logupPulls[j].selector d.logupPulls[j].sourceTuple) tup
          == tupleWeightSum (satEntries d pub C tgt (.col d.logupPulls[j].multiplicity)
            d.logupPulls[j].targetTuple) tup)) = false at hsat
  rw [hb, Bool.true_and] at hsat
  exact imbalance_of_all_false hsat

/-- **A failing Before clause, gates holding, is an imbalanced bus.** -/
theorem before_hyps (hι : FpHom ι) (ha : Admissible d)
    (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) (j : Nat)
    (hj : j < d.beforeBounds.length) (hsat : beforeBoundSat d pub C d.beforeBounds[j] = false) :
    (∀ r ∈ busRows ι d pub C [] (d.logupPulls.length + d.linmemBuses.length + j), r.2.length = 1) ∧
    ∃ t : List F, t.length = 1 ∧
      tupleW (busRows ι d pub C [] (d.logupPulls.length + d.linmemBuses.length + j)) t ≠ zero := by
  obtain ⟨src, rng, hs, ht, _, _, _, hu⟩ := ha.before _ (List.getElem_mem hj)
  have := pull_hyps ι d pub C hι _ _ _ _ _ _ _ (buses_getD_right d j hj) hs ht rfl
  refine this ?_
  have hb := unit_entries d pub C hg hs hu
    [.sub (.sub d.beforeBounds[j].upper d.beforeBounds[j].lower) (.const 1)]
  unfold beforeBoundSat at hsat
  unfold findTable at hs ht
  rw [hs, ht] at hsat
  change ((satEntries d pub C src d.beforeBounds[j].selector
        [.sub (.sub d.beforeBounds[j].upper d.beforeBounds[j].lower) (.const 1)]).all
      (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (satEntries d pub C src d.beforeBounds[j].selector
        [.sub (.sub d.beforeBounds[j].upper d.beforeBounds[j].lower) (.const 1)] ++
      satEntries d pub C rng (.col d.beforeBounds[j].multiplicity)
        [.col d.beforeBounds[j].rangeColumn]).all
      (fun (_, tup) =>
        tupleWeightSum (satEntries d pub C src d.beforeBounds[j].selector
            [.sub (.sub d.beforeBounds[j].upper d.beforeBounds[j].lower) (.const 1)]) tup
          == tupleWeightSum (satEntries d pub C rng (.col d.beforeBounds[j].multiplicity)
            [.col d.beforeBounds[j].rangeColumn]) tup)) = false at hsat
  rw [hb, Bool.true_and] at hsat
  exact imbalance_of_all_false hsat

end SatPull

end Dsig.Piop.Verifier
