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

`Sat` has no Keccak conjunct and `verify` no Keccak step: a descriptor's `keccakCalls` are
outside both, and the Keccak relations are the caller's obligations (`KeccakObligation`).
-/
import Dsig.Piop.PiopSoundBal
import Dsig.Ir.LogUpBridge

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

/-- The part of `validateDescriptor`'s checks the PIOP soundness theorems use (it omits the name,
column-count, multiplicity-column and range-column checks, and the gate degree's lower bound). -/
structure Admissible (d : CanonicalDescriptor) : Prop where
  rows : ∀ t ∈ d.tables, 1 ≤ t.logRows ∧ t.logRows ≤ 24
  gates : ∀ g ∈ d.polyGates, (findTable d g.table).isSome ∧ exprDegree g.expr ≤ 8
  logup : ∀ p ∈ d.logupPulls, ∃ src tgt, findTable d p.source = some src ∧
    findTable d p.target = some tgt ∧ affineValidOn src p.selector = true ∧
    isUnitNumerator d src p.selector = true ∧ tupleValidOn src p.sourceTuple = true ∧
    tupleValidOn tgt p.targetTuple = true ∧ p.sourceTuple.length = p.targetTuple.length ∧
    p.extraSources.length < maxPullSources ∧ ∀ x ∈ p.extraSources, ∃ st, findTable d x.table = some st ∧
      affineValidOn st x.selector = true ∧ isUnitNumerator d st x.selector = true ∧
      tupleValidOn st x.tuple = true ∧ x.tuple.length = p.targetTuple.length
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
          obtain ⟨har, hs⟩ := ite_jp hs
          obtain ⟨hmax, hs⟩ := ite_jp hs
          obtain ⟨_, hex, hs⟩ := bind_ok hs
          cases hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hsel htup har hmax
          refine ⟨⟨src, tgt, rfl, rfl, hsel.1, hsel.2, htup.1, htup.2, har, hmax, ?_⟩, rfl⟩
          exact forIn_ok_all _ _ (fun x s hs => by
            revert hs
            cases hst : findTable d x.table with
            | none => intro hs; exact absurd hs (throw_bind_ne _ _ _)
            | some st =>
              intro hs
              obtain ⟨hxs, hs⟩ := ite_jp hs
              obtain ⟨hxt, hs⟩ := ite_jp hs
              obtain ⟨hxa, rfl⟩ := ite_last hs
              simp only [Bool.and_eq_true, beq_iff_eq] at hxs hxt hxa
              exact ⟨⟨st, rfl, hxs.1, hxs.2, hxt, hxa⟩, rfl⟩) _ _ hex) _ _ h3,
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
  · obtain ⟨src, tgt, _, _, hsel, _, hst, htt, _, _, hex⟩ := ha.logup p hp
    simp only [pullTerms, EmitLogUpPull.sources, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_nil_iff, or_false] at htm
    rcases htm with rfl | ⟨x, hx, rfl⟩ | rfl
    · exact ⟨affine_deg hsel, tuple_deg hst⟩
    · obtain ⟨st, _, hxs, _, hxt, _⟩ := hex x hx
      exact ⟨affine_deg hxs, tuple_deg hxt⟩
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

theorem tableIdx_lt_of_findTable {d : CanonicalDescriptor} {nm : String} {t : EmitTable}
    (h : findTable d nm = some t) : tableIdx d nm < d.tables.length := by
  unfold findTable at h
  rw [List.find?_eq_getElem?_findIdx] at h
  unfold tableIdx
  exact Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at h; cases h)

theorem Admissible.termTableLt_flatten {d : CanonicalDescriptor} (ha : Admissible d) :
    ∀ tm ∈ (buses d).flatten, tm.table < d.tables.length := by
  intro tm htm
  simp only [buses, List.flatten_append, List.mem_append, List.mem_flatten, List.mem_map] at htm
  rcases htm with (⟨_, ⟨p, hp, rfl⟩, htm⟩ | ⟨_, ⟨b, hb, rfl⟩, htm⟩) | ⟨_, ⟨bb, hbb, rfl⟩, htm⟩
  · obtain ⟨src, tgt, hsrc, htgt, _, _, _, _, _, _, hex⟩ := ha.logup p hp
    simp only [pullTerms, EmitLogUpPull.sources, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_nil_iff, or_false] at htm
    rcases htm with rfl | ⟨x, hx, rfl⟩ | rfl
    · exact tableIdx_lt_of_findTable hsrc
    · obtain ⟨st, hst, _⟩ := hex x hx
      exact tableIdx_lt_of_findTable hst
    · exact tableIdx_lt_of_findTable htgt
  · obtain ⟨_, first, rest, _, hall⟩ := ha.linmem b hb
    obtain ⟨tm0, htm0, rfl⟩ := List.mem_map.mp htm
    obtain ⟨_, t, ht, _⟩ := hall tm0 htm0
    exact tableIdx_lt_of_findTable ht
  · obtain ⟨t, rt, ht, hrt, _⟩ := ha.before bb hbb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at htm
    rcases htm with rfl | rfl
    · exact tableIdx_lt_of_findTable ht
    · exact tableIdx_lt_of_findTable hrt

theorem Admissible.termTableLt {d : CanonicalDescriptor} (ha : Admissible d) (bi k : Nat)
    (hbi : bi < (buses d).length) (hk : k < ((buses d).getD bi []).length) :
    (termAt d (bi, k)).table < d.tables.length :=
  ha.termTableLt_flatten _ (termAt_mem d bi k hbi hk)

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
    (buses d).getD j [] = pullTerms d d.logupPulls[j] := by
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

/-! ## 7. The LinMem clause of `Sat` -/

section SatLinMem

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment)

/-- The verifier's numerator of a LinMem term. -/
def lmNum (tm : EmitLinMemTerm) : EmitExpr :=
  if tm.op == "push" then tm.multiplicity else .neg tm.multiplicity

/-- The table a term names (the empty table if none). -/
def tblOf (name : String) : EmitTable := (findTable d name).getD ⟨"", 0, []⟩

theorem buses_getD_mid (j : Nat) (hj : j < d.linmemBuses.length) :
    (buses d).getD (d.logupPulls.length + j) [] =
      d.linmemBuses[j].terms.map (fun tm => ⟨tableIdx d tm.table, lmNum tm, tm.tuple⟩) := by
  unfold buses
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- `Sat`'s signed entries of a LinMem bus's terms, in term order. -/
def lmEntries (terms : List EmitLinMemTerm) : List (Fp61 × List Fp61) :=
  terms.flatMap (fun tm => satEntries d pub C (tblOf d tm.table) (lmNum tm) tm.tuple)

theorem embedRows_flatMap {α : Type} (f : α → List (Fp61 × List Fp61)) (l : List α) :
    embedRows ι (l.flatMap f) = l.flatMap (fun a => embedRows ι (f a)) := by
  unfold embedRows
  rw [List.map_flatMap]

theorem flatMap_range_getElem {α β : Type} : ∀ (T : List α) (f : α → List β) (g : Nat → List β),
    (∀ k (hk : k < T.length), g k = f T[k]) → (List.range T.length).flatMap g = T.flatMap f
  | [], _, _, _ => rfl
  | a :: T, f, g, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, h 0 (by simp)]
    congr 1
    exact flatMap_range_getElem T f (fun k => g (k + 1)) (fun k hk => h (k + 1) (by simpa using hk))

/-- **A LinMem bus's rows are its signed entries, embedded.** -/
theorem lm_rows (hι : FpHom ι) (j : Nat) (hj : j < d.linmemBuses.length)
    (hres : ∀ tm ∈ d.linmemBuses[j].terms, (findTable d tm.table).isSome) :
    busRows ι d pub C [] (d.logupPulls.length + j)
      = embedRows ι (lmEntries d pub C d.linmemBuses[j].terms) := by
  rw [busRows_eq, buses_getD_mid d j hj, List.length_map, lmEntries, embedRows_flatMap]
  generalize hT : d.linmemBuses[j].terms = T at hres
  have hk : ∀ k (hk : k < T.length), termRows ι d pub C [] (d.logupPulls.length + j) k
      = embedRows ι (satEntries d pub C (tblOf d T[k].table) (lmNum T[k]) T[k].tuple) := by
    intro k hk
    have hterm : termAt d (d.logupPulls.length + j, k) = ⟨tableIdx d T[k].table, lmNum T[k], T[k].tuple⟩ := by
      unfold termAt
      rw [buses_getD_mid d j hj, hT, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk]
      rfl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hres _ (List.getElem_mem hk))
    rw [termRows_sat ι d pub C hι _ k (by rw [hterm]) ht, hterm]
    unfold tblOf; rw [ht]; rfl
  exact flatMap_range_getElem T _ _ hk

theorem fp61_one_ne_zero : (Fp61.ofNat 1 : Fp61) ≠ Fp61.ofNat 0 := by decide

/-- **On boolean weights, the tuple weight is a count.** -/
theorem tupleWeightSum_bool (τ : List Fp61) : ∀ rows : List (Fp61 × List Fp61),
    (∀ r ∈ rows, r.1 = Fp61.ofNat 0 ∨ r.1 = Fp61.ofNat 1) →
    tupleWeightSum rows τ
      = Fp61.ofNat (((rows.filter (fun r => r.1 == Fp61.ofNat 1)).map Prod.snd).count τ)
  | [], _ => rfl
  | (w, t) :: rows, h => by
    have ih := tupleWeightSum_bool τ rows (fun r hr => h r (List.mem_cons_of_mem _ hr))
    show CommRingOps.add _ (tupleWeightSum rows τ) = _
    rw [ih]
    rcases h (w, t) List.mem_cons_self with hw | hw <;> simp only at hw <;> subst hw
    · rw [List.filter_cons_of_neg (by simpa using fp61_one_ne_zero.symm)]
      have : (if (t == τ) = true then Fp61.ofNat 0 else Fp61.ofNat 0) = CommRingOps.zero := by
        split <;> rfl
      rw [this, zero_add]
    · rw [List.filter_cons_of_pos (by simp), List.map_cons, List.count_cons, Fp61.ofNat_add,
        add_comm]
      show CommRingOps.add _ _ = CommRingOps.add _ _
      congr 1
      split <;> rfl

theorem collect_eq (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true)
    (tm : EmitLinMemTerm) {t : EmitTable} (ht : findTable d tm.table = some t)
    (hu : isUnitNumerator d t tm.multiplicity = true) :
    linmemTermCollect d pub C tm
      = some (((satEntries d pub C t tm.multiplicity tm.tuple).filter
          (fun r => r.1 == Fp61.ofNat 1)).map Prod.snd) := by
  have hb := unit_entries d pub C hg ht hu tm.tuple
  unfold linmemTermCollect
  unfold findTable at ht
  rw [ht]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (by
    unfold satEntries at hb
    rw [List.all_map] at hb
    exact eq_true hb)]
  unfold satEntries
  rw [List.filter_map, List.map_map]
  rfl

/-- The tuples a LinMem term collects, read off its entries. -/
def collOf (tm : EmitLinMemTerm) : List (List Fp61) :=
  ((satEntries d pub C (tblOf d tm.table) tm.multiplicity tm.tuple).filter
    (fun r => r.1 == Fp61.ofNat 1)).map Prod.snd

theorem collectOp_eq (want : String) : ∀ terms : List EmitLinMemTerm,
    (∀ tm ∈ terms, linmemTermCollect d pub C tm = some (collOf d pub C tm)) →
    collectLinMemOp d pub C want terms
      = some (terms.flatMap (fun tm => if tm.op == want then collOf d pub C tm else []))
  | [], _ => rfl
  | tm :: terms, h => by
    unfold collectLinMemOp
    rw [h tm List.mem_cons_self, collectOp_eq want terms (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    dsimp only
    rw [List.flatMap_cons]
    split <;> simp_all

theorem entries_bool (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true)
    (tm : EmitLinMemTerm) {t : EmitTable} (ht : findTable d tm.table = some t)
    (hu : isUnitNumerator d t tm.multiplicity = true) :
    ∀ r ∈ satEntries d pub C (tblOf d tm.table) tm.multiplicity tm.tuple,
      r.1 = Fp61.ofNat 0 ∨ r.1 = Fp61.ofNat 1 := by
  have hb := unit_entries d pub C hg ht hu tm.tuple
  have htb : tblOf d tm.table = t := by unfold tblOf; rw [ht]; rfl
  rw [htb]
  intro r hr
  have := List.all_eq_true.mp hb r hr
  obtain ⟨w, tu⟩ := r
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  exact this

theorem add_left_comm'' (a b c : Fp61) :
    CommRingOps.add a (CommRingOps.add b c) = CommRingOps.add b (CommRingOps.add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

/-- **A LinMem bus's signed weight is pushes minus pops.** -/
theorem lmEntries_weight (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) (τ : List Fp61) :
    ∀ terms : List EmitLinMemTerm,
    (∀ tm ∈ terms, (tm.op = "push" ∨ tm.op = "pop") ∧ ∃ t, findTable d tm.table = some t ∧
      isUnitNumerator d t tm.multiplicity = true) →
    tupleWeightSum (lmEntries d pub C terms) τ
      = CommRingOps.sub
          (Fp61.ofNat ((terms.flatMap (fun tm => if tm.op == "push" then collOf d pub C tm else [])).count τ))
          (Fp61.ofNat ((terms.flatMap (fun tm => if tm.op == "pop" then collOf d pub C tm else [])).count τ))
  | [], _ => by
    show Fp61.ofNat 0 = CommRingOps.sub (Fp61.ofNat 0) (Fp61.ofNat 0)
    exact (sub_self _).symm
  | tm :: terms, h => by
    obtain ⟨hop, t, ht, hu⟩ := h tm List.mem_cons_self
    have ih := lmEntries_weight hg τ terms (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hbool := entries_bool d pub C hg tm ht hu
    unfold lmEntries at ih ⊢
    rw [List.flatMap_cons, tupleWeightSum_append, ih, List.flatMap_cons, List.flatMap_cons,
      List.count_append, List.count_append, Fp61.ofNat_add, Fp61.ofNat_add]
    rcases hop with hop | hop
    · have hnp : (tm.op == "pop") = false := by rw [hop]; decide
      have hp : (tm.op == "push") = true := by rw [hop]; decide
      rw [show lmNum tm = tm.multiplicity by unfold lmNum; rw [hp]; rfl,
        tupleWeightSum_bool τ _ hbool, ite_eq_left_of_eq_true _ _ (eq_true hp),
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnp]; decide))]
      show CommRingOps.add _ (CommRingOps.sub _ _)
        = CommRingOps.sub (CommRingOps.add _ _) (CommRingOps.add (Fp61.ofNat 0) _)
      rw [show (Fp61.ofNat 0 : Fp61) = CommRingOps.zero from rfl, zero_add, sub_eq_add_neg,
        sub_eq_add_neg, add_assoc]
      rfl
    · have hnp : (tm.op == "push") = false := by rw [hop]; decide
      have hp : (tm.op == "pop") = true := by rw [hop]; decide
      rw [show lmNum tm = .neg tm.multiplicity by unfold lmNum; rw [hnp]; rfl, satEntries_neg,
        tupleWeightSum_neg, tupleWeightSum_bool τ _ hbool, ite_eq_left_of_eq_true _ _ (eq_true hp),
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnp]; decide))]
      show CommRingOps.add _ (CommRingOps.sub _ _)
        = CommRingOps.sub (CommRingOps.add (Fp61.ofNat 0) _) (CommRingOps.add _ _)
      rw [show (Fp61.ofNat 0 : Fp61) = CommRingOps.zero from rfl, zero_add, sub_eq_add_neg,
        sub_eq_add_neg, neg_add, add_left_comm'']
      rfl

theorem length_flatMap_le {α β : Type} (g : α → List β) (B : Nat) : ∀ l : List α,
    (∀ x ∈ l, (g x).length ≤ B) → (l.flatMap g).length ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := length_flatMap_le g B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

theorem fp61_ofNat_inj {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := by
  have := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

/-- **A failing LinMem clause, gates holding, is an imbalanced bus.** A tuple pushed and popped
a different number of times has nonzero weight: both counts are below `64 · 2^24 < p`. -/
theorem linmem_hyps (hι : FpHom ι) (ha : Admissible d)
    (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) (j : Nat) (hj : j < d.linmemBuses.length)
    (hsat : linmemBusSat d pub C d.linmemBuses[j] = false) :
    ∃ A, (∀ r ∈ busRows ι d pub C [] (d.logupPulls.length + j), r.2.length = A) ∧
    ∃ t : List F, t.length = A ∧ tupleW (busRows ι d pub C [] (d.logupPulls.length + j)) t ≠ zero := by
  obtain ⟨h64, first, rest, hterms, hall⟩ := ha.linmem _ (List.getElem_mem hj)
  generalize hT : d.linmemBuses[j].terms = T at h64 hterms hall
  have hres : ∀ tm ∈ T, (findTable d tm.table).isSome := by
    intro tm htm
    obtain ⟨_, t, ht, _⟩ := hall tm htm
    rw [ht]; rfl
  have hrows := lm_rows ι d pub C hι j hj (by rw [hT]; exact hres)
  rw [hT] at hrows
  have hcoll : ∀ tm ∈ T, linmemTermCollect d pub C tm = some (collOf d pub C tm) := by
    intro tm htm
    obtain ⟨_, t, ht, _, hu, _, _⟩ := hall tm htm
    rw [collect_eq d pub C hg tm ht hu]
    unfold collOf tblOf; rw [ht]; rfl
  -- the failing count
  unfold linmemBusSat at hsat
  rw [hT, collectOp_eq d pub C "push" T hcoll, collectOp_eq d pub C "pop" T hcoll] at hsat
  have hops : T.all (fun tm => tm.op == "push" || tm.op == "pop") = true :=
    List.all_eq_true.mpr (fun tm htm => by
      rcases (hall tm htm).1 with h | h <;> simp [h])
  rw [hops, Bool.true_and] at hsat
  dsimp only at hsat
  obtain ⟨τ, hτ, hne⟩ := List.all_eq_false.mp hsat
  simp only [decide_eq_true_eq] at hne
  -- the bounds
  have hcollB : ∀ tm ∈ T, (collOf d pub C tm).length ≤ 2 ^ 24 := by
    intro tm htm
    obtain ⟨_, t, ht, _⟩ := hall tm htm
    have htb : tblOf d tm.table = t := by unfold tblOf; rw [ht]; rfl
    have hr := (ha.rows t (List.mem_of_find?_eq_some ht)).2
    unfold collOf satEntries
    rw [htb, List.length_map]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [List.length_map, List.length_range, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_le_pow_right (by omega) hr
  have hB : ∀ want : String,
      (T.flatMap (fun tm => if tm.op == want then collOf d pub C tm else [])).count τ < p61 := by
    intro want
    have h1 := List.count_le_length (a := τ)
      (l := T.flatMap (fun tm => if tm.op == want then collOf d pub C tm else []))
    have h2 := length_flatMap_le (fun tm => if tm.op == want then collOf d pub C tm else []) (2 ^ 24) T
      (fun tm htm => by split <;> simp [hcollB tm htm])
    have h3 : T.length * 2 ^ 24 < p61 := by
      have : T.length * 2 ^ 24 ≤ 64 * 2 ^ 24 := Nat.mul_le_mul_right _ h64
      exact Nat.lt_of_le_of_lt this (by decide)
    omega
  have hweight := lmEntries_weight d pub C hg τ T (fun tm htm => by
    obtain ⟨hop, t, ht, _, hu, _, _⟩ := hall tm htm
    exact ⟨hop, t, ht, hu⟩)
  -- the arity: every row's tuple has the first term's arity
  have hlenE : ∀ e ∈ lmEntries d pub C T, e.2.length = first.tuple.length := by
    intro e he
    obtain ⟨tm, htm, he⟩ := List.mem_flatMap.mp he
    rw [satEntries_len d pub C _ _ _ e he, (hall tm htm).2.choose_spec.2.2.2.2]
  have hτlen : τ.length = first.tuple.length := by
    have : ∃ tm ∈ T, τ ∈ collOf d pub C tm := by
      rcases List.mem_append.mp hτ with h | h <;>
      · obtain ⟨tm, htm, hx⟩ := List.mem_flatMap.mp h
        split at hx
        · exact ⟨tm, htm, hx⟩
        · cases hx
    obtain ⟨tm, htm, hx⟩ := this
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, t, _, _, _, _, hl⟩ := hall tm htm
    rw [satEntries_len d pub C _ _ _ e (List.mem_filter.mp he).1, hl]
  refine ⟨first.tuple.length, ?_, τ.map ι, by rw [List.length_map, hτlen], ?_⟩
  · rw [hrows]
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rw [List.length_map]
    exact hlenE e he
  · rw [hrows, tupleW_embed ι hι, hweight]
    intro h0
    apply hne
    have h1 := hι.inj _ _ (h0.trans hι.map_zero.symm)
    exact fp61_ofNat_inj (hB "push") (hB "pop") (eq_of_sub_eq_zero h1)

end SatLinMem

/-! ## 7b. The LogUp clause of `Sat` -/

section SatLogUp

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment)

/-- A pull's target term, shaped as a source term whose selector is the negated multiplicity. -/
def pullTargetTerm (p : EmitLogUpPull) : EmitPullSource :=
  ⟨p.target, .neg (.col p.multiplicity), p.targetTuple⟩

theorem pullTerms_eq (p : EmitLogUpPull) :
    pullTerms d p = (p.sources ++ [pullTargetTerm p]).map
      (fun s => (⟨tableIdx d s.table, s.selector, s.tuple⟩ : Term)) := by
  simp [pullTerms, pullTargetTerm]

/-- `Sat`'s entries of a list of pull terms, in term order. -/
def pullEntries (ss : List EmitPullSource) : List (Fp61 × List Fp61) :=
  ss.flatMap (fun s => satEntries d pub C (tblOf d s.table) s.selector s.tuple)

theorem pullSourcesEntries_eq : ∀ ss : List EmitPullSource,
    (∀ s ∈ ss, (findTable d s.table).isSome) →
    pullSourcesEntries d pub C ss = some (pullEntries d pub C ss)
  | [], _ => rfl
  | s :: ss, h => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h s List.mem_cons_self)
    have e1 : pullSourceEntries d pub C s
        = some (satEntries d pub C (tblOf d s.table) s.selector s.tuple) := by
      have htb : tblOf d s.table = t := by unfold tblOf; rw [ht]; rfl
      rw [htb]
      unfold pullSourceEntries
      unfold findTable at ht
      rw [ht]
      rfl
    simp only [pullSourcesEntries_cons, e1,
      pullSourcesEntries_eq ss (fun x hx => h x (List.mem_cons_of_mem _ hx)), pullEntries,
      List.flatMap_cons]

/-- **A pull's bus rows are its terms' entries, embedded.** -/
theorem pull_rows (hι : FpHom ι) (j : Nat) (p : EmitLogUpPull)
    (hbus : (buses d).getD j [] = pullTerms d p)
    (hres : ∀ s ∈ p.sources ++ [pullTargetTerm p], (findTable d s.table).isSome) :
    busRows ι d pub C [] j = embedRows ι (pullEntries d pub C (p.sources ++ [pullTargetTerm p])) := by
  rw [busRows_eq, hbus, pullTerms_eq, List.length_map, pullEntries, embedRows_flatMap]
  generalize hT : p.sources ++ [pullTargetTerm p] = T at hres
  have hk : ∀ k (hk : k < T.length), termRows ι d pub C [] j k
      = embedRows ι (satEntries d pub C (tblOf d T[k].table) T[k].selector T[k].tuple) := by
    intro k hk
    have hterm : termAt d (j, k) = ⟨tableIdx d T[k].table, T[k].selector, T[k].tuple⟩ := by
      unfold termAt
      rw [hbus, pullTerms_eq, hT, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk]
      rfl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hres _ (List.getElem_mem hk))
    rw [termRows_sat ι d pub C hι _ k (by rw [hterm]) ht, hterm]
    unfold tblOf; rw [ht]; rfl
  exact flatMap_range_getElem T _ _ hk

/-- **A failing LogUp clause, gates holding, is an imbalanced bus**, for a pull with any number
of source terms: its bus is the source terms' entries followed by the target's, negated. -/
theorem logup_hyps (hι : FpHom ι) (ha : Admissible d)
    (hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true) (j : Nat) (hj : j < d.logupPulls.length)
    (hsat : logupPullSat d pub C d.logupPulls[j] = false) :
    ∃ A, (∀ r ∈ busRows ι d pub C [] j, r.2.length = A) ∧
    ∃ t : List F, t.length = A ∧ tupleW (busRows ι d pub C [] j) t ≠ zero := by
  have hbus := buses_getD_left d j hj
  have hmem := List.getElem_mem hj
  generalize d.logupPulls[j] = p at hbus hsat hmem
  obtain ⟨src, tgt, hs, ht, _, hu, _, _, hlen, _, hex⟩ := ha.logup p hmem
  have hsrcs : ∀ s ∈ p.sources, ∃ st, findTable d s.table = some st ∧
      isUnitNumerator d st s.selector = true ∧ s.tuple.length = p.targetTuple.length := by
    intro s hs'
    rcases List.mem_cons.mp hs' with rfl | hx
    · exact ⟨src, hs, hu, hlen⟩
    · obtain ⟨st, hst, _, hsu, _, hsl⟩ := hex s hx
      exact ⟨st, hst, hsu, hsl⟩
  have hres : ∀ s ∈ p.sources ++ [pullTargetTerm p], (findTable d s.table).isSome := by
    intro s hs'
    rcases List.mem_append.mp hs' with h | h
    · obtain ⟨st, hst, _⟩ := hsrcs s h
      rw [hst]; rfl
    · rw [List.mem_singleton.mp h]
      show (findTable d p.target).isSome = true
      rw [ht]; rfl
  have htb : tblOf d p.target = tgt := by unfold tblOf; rw [ht]; rfl
  have hrows := pull_rows ι d pub C hι j p hbus hres
  have htgtE : pullEntries d pub C [pullTargetTerm p]
      = (satEntries d pub C tgt (.col p.multiplicity) p.targetTuple).map
          (fun r => (CommRingOps.neg r.1, r.2)) := by
    unfold pullEntries
    rw [List.flatMap_singleton]
    show satEntries d pub C (tblOf d p.target) (.neg (.col p.multiplicity)) p.targetTuple = _
    rw [htb, satEntries_neg]
  have hsplit : pullEntries d pub C (p.sources ++ [pullTargetTerm p])
      = pullEntries d pub C p.sources ++ pullEntries d pub C [pullTargetTerm p] := by
    unfold pullEntries; rw [List.flatMap_append]
  rw [hsplit, htgtE] at hrows
  unfold embedRows at hrows
  rw [List.map_append] at hrows
  change busRows ι d pub C [] j = embedRows ι (pullEntries d pub C p.sources) ++
    embedRows ι ((satEntries d pub C tgt (.col p.multiplicity) p.targetTuple).map
      (fun r => (CommRingOps.neg r.1, r.2))) at hrows
  -- the failing clause, on these entries
  have hb : (pullEntries d pub C p.sources).all
      (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true := by
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨s, hs', he⟩ := List.mem_flatMap.mp he
    obtain ⟨st, hst, hsu, _⟩ := hsrcs s hs'
    have htbs : tblOf d s.table = st := by unfold tblOf; rw [hst]; rfl
    rw [htbs] at he
    exact List.all_eq_true.mp (unit_entries d pub C hg hst hsu s.tuple) e he
  unfold logupPullSat at hsat
  rw [pullSourcesEntries_eq d pub C p.sources (fun s h => hres s (List.mem_append_left _ h))] at hsat
  have ht' : d.tables.find? (fun t => t.name == p.target) = some tgt := ht
  rw [ht'] at hsat
  change ((pullEntries d pub C p.sources).all
      (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (pullEntries d pub C p.sources ++
      satEntries d pub C tgt (.col p.multiplicity) p.targetTuple).all
      (fun (_, tup) =>
        tupleWeightSum (pullEntries d pub C p.sources) tup
          == tupleWeightSum (satEntries d pub C tgt (.col p.multiplicity) p.targetTuple) tup))
      = false at hsat
  rw [hb, Bool.true_and] at hsat
  obtain ⟨e, he, hne⟩ := imbalance_of_all_false hsat
  have hlenS : ∀ e ∈ pullEntries d pub C p.sources, e.2.length = p.targetTuple.length := by
    intro e he
    obtain ⟨s, hs', he⟩ := List.mem_flatMap.mp he
    rw [satEntries_len d pub C _ _ _ e he, (hsrcs s hs').choose_spec.2.2]
  refine ⟨p.targetTuple.length, ?_, e.2.map ι, ?_, ?_⟩
  · rw [hrows]
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hr
      rw [List.length_map]; exact hlenS e' he'
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hr
      obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
      rw [List.length_map]; exact satEntries_len d pub C _ _ _ e'' he''
  · rw [List.length_map]
    rcases List.mem_append.mp he with he | he
    · exact hlenS e he
    · exact satEntries_len d pub C _ _ _ e he
  · rw [hrows]
    exact embed_imbalance ι hι _ _ _ hne

end SatLogUp

/-! ## 7c. Row extraction for a pull of a validated descriptor -/

section PullRows

theorem sum_le_mul_of_le {α : Type} (f : α → Nat) (B : Nat) : ∀ l : List α,
    (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_le_mul_of_le f B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

/-- **A pull of a validated descriptor has fewer than `p61` source rows**: at most
`maxPullSources` terms of at most `2^24` rows each. -/
theorem pullSourceRows_lt {d : CanonicalDescriptor} (ha : Admissible d) {p : EmitLogUpPull}
    (hp : p ∈ d.logupPulls) : pullSourceRows d p < p61 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hmax, _⟩ := ha.logup p hp
  have hrow : ∀ s ∈ p.sources, pullSourceRowCount d s ≤ 2 ^ 24 := by
    intro s _
    unfold pullSourceRowCount
    cases ht : findTable d s.table with
    | none => exact Nat.zero_le _
    | some t =>
      have hr := (ha.rows t (List.mem_of_find?_eq_some ht)).2
      show 1 <<< t.logRows ≤ 2 ^ 24
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_le_pow_right (by omega) hr
  have hsum := sum_le_mul_of_le (pullSourceRowCount d) (2 ^ 24) p.sources hrow
  have hlen : p.sources.length ≤ 4096 := by
    simp only [EmitLogUpPull.sources, List.length_cons]
    unfold maxPullSources at hmax
    omega
  have : p.sources.length * 2 ^ 24 ≤ 4096 * 2 ^ 24 := Nat.mul_le_mul_right _ hlen
  unfold pullSourceRows
  exact Nat.lt_of_le_of_lt (Nat.le_trans hsum this) (by decide)

/-- **Row extraction for a pull of a satisfied, validated descriptor
(`logupPull_source_row_of_sat`)**: for a pull `p` of `d`, any source term `s` of `p` (the first
or an extra one) and any row `r` of `s`'s table whose selector is `1`, some row `j` of `p`'s
target table has `s`'s tuple at `r` as its target tuple, with nonzero multiplicity. -/
theorem logupPull_source_row_of_sat {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} (hval : validateDescriptor d = .ok ()) (hSat : Sat d pub w)
    {p : EmitLogUpPull} (hp : p ∈ d.logupPulls) {s : EmitPullSource} (hs : s ∈ p.sources)
    {src : EmitTable} (hSrc : findTable d s.table = some src)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hActive : evalEmitExpr (evalEmitColAt pub w src r) s.selector = Fp61.ofNat 1) :
    ∃ tgt, findTable d p.target = some tgt ∧ ∃ j < 1 <<< tgt.logRows,
      evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple =
        evalEmitTuple (evalEmitColAt pub w src r) s.tuple ∧
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) ≠ Fp61.ofNat 0 := by
  have ha := admissible_of_validate d hval
  obtain ⟨_, tgt, _, ht, _⟩ := ha.logup p hp
  exact ⟨tgt, ht, logupPullSat_sound_source_row ht (pullSourceRows_lt ha hp) (hSat.2.1 p hp)
    hs hSrc r hr hActive⟩

end PullRows

/-! ## 8. `piop_sound` -/

section Main

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment)

/-- The zerocheck error of table `ti`: `(G - 1) + n + n · deg`. -/
def gateErr (ti : Nat) : Nat :=
  (gatesOf d ti).length - 1 + (zcTable d ti).logRows + (zcTable d ti).logRows * zcDeg d ti

/-- The error of the term-folded bus phase: all tables' GKRs plus the tagged LogUp count. -/
def allBusErr : Nat :=
  allBusGkrErr d + (allBusN d * maxArity d + (allBusN d - 1))

/-- **The error numerator of `piop_sound`**: the larger of the worst zerocheck and the bus phase. -/
def piopErr : Nat :=
  max (((zcTables d).map (gateErr d)).foldr max 0)
    (if (buses d).isEmpty then 0 else allBusErr d)

theorem arity_eq (deferred : List (Nat × Nat)) (bi : Nat) (A : Nat)
    (hA : ∀ r ∈ busRows ι d pub C deferred bi, r.2.length = A)
    (hpos : 0 < ((buses d).getD bi []).length) : A = (termAt d (bi, 0)).tuple.length := by
  have hmem : (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, 0)).table 0) (termAt d (bi, 0)).num,
      (termAt d (bi, 0)).tuple.map (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, 0)).table 0)))
      ∈ busRows ι d pub C deferred bi := by
    unfold busRows
    refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hpos, List.mem_map.mpr ⟨0, ?_, rfl⟩⟩
    exact List.mem_range.mpr (Nat.two_pow_pos _)
  have := hA _ hmem
  rw [List.length_map] at this
  exact this.symm

theorem le_foldr_max' {α : Type} (f : α → Nat) {l : List α} {a : α} (h : a ∈ l) (B : Nat)
    (hB : B ≤ f a) : B ≤ (l.map f).foldr max 0 :=
  Nat.le_trans hB (le_foldr_max f l a h)

/-- A bus clause with the hypotheses of `verify_bus_sound` is bounded by `piopErr`. -/
theorem bus_le_piopErr (deferred : List (Nat × Nat)) (hι : FpHom ι) (ha : Admissible d)
    (S : List F) (hS : S.Nodup) (bi : Nat)
    (hbi : bi < (buses d).length) (hpos : 0 < ((buses d).getD bi []).length) (A : Nat)
    (hA : ∀ r ∈ busRows ι d pub C deferred bi, r.2.length = A)
    (t : List F) (ht : t.length = A) (hW : tupleW (busRows ι d pub C deferred bi) t ≠ zero) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C deferred)).length * S.length
      ≤ piopErr d * S.length ^ numChallenges d := by
  have hAle : A ≤ maxArity d := by
    rw [arity_eq ι d pub C deferred bi A hA hpos]
    exact tuple_le_maxArity d bi 0 hbi hpos
  have h := verify_bus_sound ι P d pub C deferred hι S hS bi hbi
    (fun k hk => ha.termTableLt bi k hbi hk) ha.hN
    (fun _ _ bk _ => ha.termAffine bk) A hA hAle t ht hW
  refine Nat.le_trans h (Nat.mul_le_mul_right _ ?_)
  have hne : (buses d).isEmpty = false := by
    cases hb : buses d with
    | nil => rw [hb] at hbi; simp at hbi
    | cons _ _ => rfl
  unfold piopErr allBusErr
  rw [hne]
  exact Nat.le_max_right _ _

theorem buses_length : (buses d).length
    = d.logupPulls.length + d.linmemBuses.length + d.beforeBounds.length := by
  simp [buses]; omega

/-- **Soundness of the PIOP verifier against `Sat`.** For a descriptor `validateDescriptor`
accepts and a ring embedding `ι` of `Fp61` into the challenge field, if the committed tables `C`
(the extracted witness: `C` on the committed columns, no deferred columns) do not satisfy the
descriptor, then for any prover `P` the runs of `verify` on `numChallenges d` challenges from
`S` that accept with every output claim holding on `C` number at most `piopErr d` in `|S|`
(count form: `· |S| ≤ piopErr d · |S|^numChallenges d`). -/
theorem piop_sound (hι : FpHom ι) (hval : validateDescriptor d = .ok ()) (S : List F)
    (hS : S.Nodup) (hnot : ¬ Sat d pub C) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C [])).length * S.length
      ≤ piopErr d * S.length ^ numChallenges d := by
  have ha := admissible_of_validate d hval
  by_cases hg : ∀ g ∈ d.polyGates, polyGateSat d pub C g = true
  · -- every gate holds: a bus clause fails
    have hb : (∃ j, ∃ hj : j < d.logupPulls.length, logupPullSat d pub C d.logupPulls[j] = false) ∨
        (∃ j, ∃ hj : j < d.linmemBuses.length, linmemBusSat d pub C d.linmemBuses[j] = false) ∨
        (∃ j, ∃ hj : j < d.beforeBounds.length, beforeBoundSat d pub C d.beforeBounds[j] = false) := by
      refine Classical.byContradiction (fun hn => hnot ⟨hg, ?_, ?_, ?_⟩)
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        exact Classical.byContradiction (fun h => hn (Or.inl ⟨j, hj, by simpa using h⟩))
      · intro b hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        exact Classical.byContradiction (fun h => hn (Or.inr (Or.inl ⟨j, hj, by simpa using h⟩)))
      · intro bb hbb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbb
        exact Classical.byContradiction (fun h => hn (Or.inr (Or.inr ⟨j, hj, by simpa using h⟩)))
    rcases hb with ⟨j, hj, hsat⟩ | ⟨j, hj, hsat⟩ | ⟨j, hj, hsat⟩
    · obtain ⟨A, hA, t, ht, hW⟩ := logup_hyps ι d pub C hι ha hg j hj hsat
      exact bus_le_piopErr ι P d pub C [] hι ha S hS j (by rw [buses_length]; omega)
        (by rw [buses_getD_left d j hj]; simp [pullTerms]) A hA t ht hW
    · obtain ⟨A, hA, t, ht, hW⟩ := linmem_hyps ι d pub C hι ha hg j hj hsat
      obtain ⟨_, first, rest, hterms, _⟩ := ha.linmem _ (List.getElem_mem hj)
      exact bus_le_piopErr ι P d pub C [] hι ha S hS _ (by rw [buses_length]; omega)
        (by rw [buses_getD_mid d j hj, List.length_map, hterms]; simp) A hA t ht hW
    · obtain ⟨hA, t, ht, hW⟩ := before_hyps ι d pub C hι ha hg j hj hsat
      exact bus_le_piopErr ι P d pub C [] hι ha S hS _ (by rw [buses_length]; omega)
        (by rw [buses_getD_right d j hj]; simp) _ hA t ht hW
  · -- a gate fails
    obtain ⟨g, hgm, hgf⟩ : ∃ g ∈ d.polyGates, polyGateSat d pub C g = false := by
      refine Classical.byContradiction (fun hn => hg (fun g hgm => ?_))
      exact Classical.byContradiction (fun h => hn ⟨g, hgm, by simpa using h⟩)
    have h := verify_gate_sound_of_not_polyGateSat ι P d pub C hι S hS g hgm (ha.gates g hgm).1 hgf
      (ha.hdeg _)
    refine Nat.le_trans h (Nat.mul_le_mul_right _ ?_)
    exact Nat.le_trans (le_foldr_max' (gateErr d)
      (tableIdx_mem_zcTables d g hgm (ha.gates g hgm).1) _ (Nat.le_refl _)) (Nat.le_max_left _ _)

/-- **The knowledge form.** If more than a `piopErr d / |S|` fraction of the runs accept with
every output claim holding on the committed tables `C`, then `C` satisfies the descriptor. -/
theorem piop_extract (hι : FpHom ι) (hval : validateDescriptor d = .ok ()) (S : List F)
    (hS : S.Nodup)
    (hmany : piopErr d * S.length ^ numChallenges d
      < ((tuples S (numChallenges d)).filter (RunGood ι P d pub C [])).length * S.length) :
    Sat d pub C :=
  Classical.byContradiction (fun h => Nat.not_le.mpr hmany (piop_sound ι P d pub C hι hval S hS h))

end Main

/-! ## 9. Deferred public columns -/

section Deferred

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment)

theorem nodup_of_allUnique : ∀ l : List String, allUniqueStrings l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [allUniqueStrings, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_allUnique l h.2⟩

/-- Table names are distinct and, in each table, column names are. -/
theorem names_of_validate (h : validateDescriptor d = .ok ()) :
    (d.tables.map EmitTable.name).Nodup ∧ ∀ t ∈ d.tables, (t.columns.map EmitColumn.name).Nodup := by
  unfold validateDescriptor at h
  obtain ⟨_, h⟩ := ite_jp h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨hu, _⟩ := ite_jp h
  refine ⟨nodup_of_allUnique _ hu, forIn_ok_all _ _ (fun t s hs => by
      obtain ⟨_, hv, hs⟩ := bind_ok hs
      cases hs
      refine ⟨?_, rfl⟩
      unfold validateTable at hv
      obtain ⟨_, hv⟩ := ite_jp hv
      obtain ⟨_, hv⟩ := ite_jp hv
      obtain ⟨_, hv⟩ := ite_jp hv
      obtain ⟨hc, _⟩ := ite_jp hv
      exact nodup_of_allUnique _ hc) _ _ h1⟩

/-- The public assignment with the deferred columns read from `C`: the statement a run with
deferred columns establishes, the deferred columns being part of the extracted witness. -/
def pubWith (deferred : List (Nat × Nat)) : TableAssignment := fun tn cn =>
  if deferred.any (fun (ti, ci) => (d.tables.getD ti ⟨"", 0, []⟩).name == tn &&
      ((d.tables.getD ti ⟨"", 0, []⟩).columns.getD ci (.committed "")).name == cn)
  then C tn cn else pub tn cn

theorem nodup_map_inj {α : Type} (f : α → String) (z : α) : ∀ (l : List α), (l.map f).Nodup →
    ∀ {i j : Nat}, i < l.length → j < l.length → f (l.getD i z) = f (l.getD j z) → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: l, hl, i, j, hi, hj, h => by
    rw [List.map_cons, List.nodup_cons] at hl
    have hmem : ∀ k, k < l.length → f (l.getD k z) ∈ l.map f := fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.mem_map_of_mem (List.getElem_mem hk)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h
        exact absurd (h ▸ hmem j (by simpa using hj)) hl.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h
        exact absurd (h.symm ▸ hmem i (by simpa using hi)) hl.1
      | succ j =>
        simp only [List.getD_cons_succ] at h
        exact congrArg (· + 1) (nodup_map_inj f z l hl.2 (by simpa using hi) (by simpa using hj) h)

/-- **With deferred columns, the true columns are those of `pubWith` without any.** -/
theorem colTab_deferred (hval : validateDescriptor d = .ok ()) (deferred : List (Nat × Nat))
    (hok : deferredOk d deferred = true) :
    colTab ι d pub C deferred = colTab ι d (pubWith d pub C deferred) C [] := by
  obtain ⟨htn, hcn⟩ := names_of_validate d hval
  funext ti c
  unfold colTab
  generalize ht : d.tables.getD ti ⟨"", 0, []⟩ = t
  dsimp only
  cases hc : t.columns[c]? with
  | none => rfl
  | some col =>
    cases col with
    | committed _ => rfl
    | preprocessedIndex _ => rfl
    | preprocessedValues _ _ => rfl
    | pubCol nm =>
      dsimp only
      have hnil : ¬ (([] : List (Nat × Nat)).contains (ti, c) = true) := by simp
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnil)]
      have hcl : c < t.columns.length := by
        refine Nat.lt_of_not_le (fun hge => ?_); rw [List.getElem?_eq_none (by omega)] at hc; cases hc
      have hti : ti < d.tables.length := by
        refine Nat.lt_of_not_le (fun hge => ?_)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at ht
        subst ht; simp at hcl
      have hnm : (t.columns.getD c (.committed "")).name = nm := by
        rw [List.getD_eq_getElem?_getD, hc]; rfl
      have htm : t ∈ d.tables := by rw [← ht]; exact getD_mem_tables d hti
      by_cases hd : deferred.contains (ti, c) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
        funext j
        unfold pubWith
        rw [ite_eq_left_of_eq_true _ _ (eq_true (List.any_eq_true.mpr ⟨(ti, c),
          List.contains_iff_mem.mp hd, by
            simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨by rw [ht], by rw [ht, hnm]⟩⟩))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
        funext j
        unfold pubWith
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hany => by
          obtain ⟨⟨ti', c'⟩, hm, hmatch⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          have hok1 := hok
          unfold deferredOk at hok1
          simp only [Bool.and_eq_true] at hok1
          have hok2 := (List.all_eq_true.mp hok1.2) _ hm
          dsimp only at hok2
          cases hgt : d.tables[ti']? with
          | none => rw [hgt] at hok2; cases hok2
          | some t' =>
            rw [hgt] at hok2
            dsimp only at hok2
            have hti' : ti' < d.tables.length := by
              refine Nat.lt_of_not_le (fun hge => ?_); rw [List.getElem?_eq_none (by omega)] at hgt; cases hgt
            have hgd : d.tables.getD ti' ⟨"", 0, []⟩ = t' := by
              rw [List.getD_eq_getElem?_getD, hgt]; rfl
            have e1 : ti' = ti := nodup_map_inj EmitTable.name ⟨"", 0, []⟩ d.tables htn hti' hti
              (by rw [hmatch.1, ht])
            subst e1
            rw [hgd] at hmatch
            rw [hgd] at ht
            subst ht
            cases hgc : t'.columns[c']? with
            | none => rw [hgc] at hok2; cases hok2
            | some col' =>
              have hc' : c' < t'.columns.length := by
                refine Nat.lt_of_not_le (fun hge => ?_); rw [List.getElem?_eq_none (by omega)] at hgc; cases hgc
              have e2 : c' = c := nodup_map_inj EmitColumn.name (.committed "") t'.columns (hcn _ htm)
                hc' hcl (by rw [hmatch.2, hnm])
              subst e2
              exact hd (List.contains_iff_mem.mpr hm)))]

theorem rowEnv_deferred (hval : validateDescriptor d = .ok ()) (deferred : List (Nat × Nat))
    (hok : deferredOk d deferred = true) :
    rowEnv ι d pub C deferred = rowEnv ι d (pubWith d pub C deferred) C [] := by
  funext ti x
  unfold rowEnv
  rw [colTab_deferred ι d pub C hval deferred hok]

theorem busRows_deferred (hval : validateDescriptor d = .ok ()) (deferred : List (Nat × Nat))
    (hok : deferredOk d deferred = true) :
    busRows ι d pub C deferred = busRows ι d (pubWith d pub C deferred) C [] := by
  funext bi
  unfold busRows
  rw [rowEnv_deferred ι d pub C hval deferred hok]

theorem runGood_not_ok (deferred : List (Nat × Nat)) (hok : deferredOk d deferred = false)
    (u : List F) : RunGood ι P d pub C deferred u = false := by
  unfold RunGood verify
  simp [hok]
  rfl

/-- **`piop_sound` with deferred public columns.** The deferred columns are part of the
extracted witness: the statement is `Sat` of `pubWith`, `pub` with the deferred columns read
from `C`. -/
theorem piop_sound_deferred (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (deferred : List (Nat × Nat)) (S : List F) (hS : S.Nodup)
    (hnot : ¬ Sat d (pubWith d pub C deferred) C) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C deferred)).length * S.length
      ≤ piopErr d * S.length ^ numChallenges d := by
  by_cases hok : deferredOk d deferred = true
  · have ha := admissible_of_validate d hval
    have hct := colTab_deferred ι d pub C hval deferred hok
    have hbr := busRows_deferred ι d pub C hval deferred hok
    generalize pubWith d pub C deferred = pub' at hnot hct hbr
    by_cases hg : ∀ g ∈ d.polyGates, polyGateSat d pub' C g = true
    · have hb : (∃ j, ∃ hj : j < d.logupPulls.length, logupPullSat d pub' C d.logupPulls[j] = false) ∨
          (∃ j, ∃ hj : j < d.linmemBuses.length, linmemBusSat d pub' C d.linmemBuses[j] = false) ∨
          (∃ j, ∃ hj : j < d.beforeBounds.length, beforeBoundSat d pub' C d.beforeBounds[j] = false) := by
        refine Classical.byContradiction (fun hn => hnot ⟨hg, ?_, ?_, ?_⟩)
        · intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
          exact Classical.byContradiction (fun h => hn (Or.inl ⟨j, hj, by simpa using h⟩))
        · intro b hb
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          exact Classical.byContradiction (fun h => hn (Or.inr (Or.inl ⟨j, hj, by simpa using h⟩)))
        · intro bb hbb
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbb
          exact Classical.byContradiction (fun h => hn (Or.inr (Or.inr ⟨j, hj, by simpa using h⟩)))
      rcases hb with ⟨j, hj, hsat⟩ | ⟨j, hj, hsat⟩ | ⟨j, hj, hsat⟩
      · obtain ⟨A, hA, t, ht, hW⟩ := logup_hyps ι d pub' C hι ha hg j hj hsat
        rw [← hbr] at hA hW
        exact bus_le_piopErr ι P d pub C deferred hι ha S hS j (by rw [buses_length]; omega)
          (by rw [buses_getD_left d j hj]; simp [pullTerms]) A hA t ht hW
      · obtain ⟨A, hA, t, ht, hW⟩ := linmem_hyps ι d pub' C hι ha hg j hj hsat
        rw [← hbr] at hA hW
        obtain ⟨_, first, rest, hterms, _⟩ := ha.linmem _ (List.getElem_mem hj)
        exact bus_le_piopErr ι P d pub C deferred hι ha S hS _ (by rw [buses_length]; omega)
          (by rw [buses_getD_mid d j hj, List.length_map, hterms]; simp) A hA t ht hW
      · obtain ⟨hA, t, ht, hW⟩ := before_hyps ι d pub' C hι ha hg j hj hsat
        rw [← hbr] at hA hW
        exact bus_le_piopErr ι P d pub C deferred hι ha S hS _ (by rw [buses_length]; omega)
          (by rw [buses_getD_right d j hj]; simp) _ hA t ht hW
    · obtain ⟨g, hgm, hgf⟩ : ∃ g ∈ d.polyGates, polyGateSat d pub' C g = false := by
        refine Classical.byContradiction (fun hn => hg (fun g hgm => ?_))
        exact Classical.byContradiction (fun h => hn ⟨g, hgm, by simpa using h⟩)
      have hbad := zerocheck_hbad_of_not_polyGateSat ι hι d pub' C g hgm (ha.gates g hgm).1 hgf
      simp only [zcTab, ← hct] at hbad
      have h := verify_gate_sound ι P d pub C deferred hι.toNodeEmb S hS _
        (tableIdx_mem_zcTables d g hgm (ha.gates g hgm).1) (ha.hdeg _) hbad
      refine Nat.le_trans h (Nat.mul_le_mul_right _ ?_)
      exact Nat.le_trans (le_foldr_max' (gateErr d)
        (tableIdx_mem_zcTables d g hgm (ha.gates g hgm).1) _ (Nat.le_refl _)) (Nat.le_max_left _ _)
  · rw [List.filter_eq_nil_iff.mpr (fun u _ h => by
      rw [runGood_not_ok ι P d pub C deferred (by simpa using hok)] at h; cases h)]
    simp

end Deferred

end Dsig.Piop.Verifier
