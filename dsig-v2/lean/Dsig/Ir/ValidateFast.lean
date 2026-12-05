import Dsig.Ir.UnifiedSatAndDcbor

/-!
# `Dsig.Ir.ValidateFast` — Verified `ByteTrie` Reflection for Kernel `validateDescriptor` Proofs

Proving `validateDescriptor d = .ok ()` directly in the Lean kernel on large emitted descriptors
(such as `p256EcdsaDescriptorALinked` with `7,095` columns across `6` tables and `6,641` polynomial
gates) hits quadratic `O(N^2)` blowups in `allUniqueStrings` (`22M+` string comparisons) and linear
`findColumn` lookups inside `exprValidOn` (`30M+` string comparisons).

This module provides a structural `ByteTrie` over `strBytes` (`List UInt8`) and proves the
soundness theorem `validateDescriptor_of_fastValidate`: if the `O(total chars)` checker
`fastValidateDescriptor d = true`, then `validateDescriptor d = .ok ()` holds identically under
pure Lean kernel reduction (without compiler-trust axioms).
-/

namespace Dsig.Ir.ValidateFast

open Dsig.Ir Dsig.Piop

set_option autoImplicit false

/-! ## 1. Structural `ByteTrie` over `List UInt8` -/

inductive ByteTrie where
  | node (present : Bool) (children : List (UInt8 × ByteTrie))

def ByteTrie.empty : ByteTrie := .node false []

def ByteTrie.singleton : List UInt8 → ByteTrie
  | [] => .node true []
  | b :: bs => .node false [(b, ByteTrie.singleton bs)]

def ByteTrie.mem : ByteTrie → List UInt8 → Bool
  | .node present _, [] => present
  | .node _ kids, b :: bs =>
    match kids.find? (fun p => p.1 == b) with
    | some (_, t) => t.mem bs
    | none => false

def ByteTrie.insertChild (f : ByteTrie → Option ByteTrie) (b : UInt8) (bs : List UInt8) :
    List (UInt8 × ByteTrie) → Option (List (UInt8 × ByteTrie))
  | [] => some [(b, ByteTrie.singleton bs)]
  | (k, t) :: rest =>
    if k == b then (f t).map fun t' => (k, t') :: rest
    else (ByteTrie.insertChild f b bs rest).map fun rest' => (k, t) :: rest'

def ByteTrie.insert : List UInt8 → ByteTrie → Option ByteTrie
  | [], .node true _ => none
  | [], .node false kids => some (.node true kids)
  | b :: bs, .node present kids =>
    (ByteTrie.insertChild (ByteTrie.insert bs) b bs kids).map fun kids' => .node present kids'

def ByteTrie.insertAll (t : ByteTrie) : List String → Option ByteTrie
  | [] => some t
  | s :: ss =>
    match ByteTrie.insert (strBytes s) t with
    | some t' => ByteTrie.insertAll t' ss
    | none => none

/-! ## 2. `ByteTrie` Soundness & Uniqueness Proofs -/

theorem strBytes_inj {a b : String} (h : strBytes a = strBytes b) : a = b := by
  unfold strBytes at h
  have hArr : a.toByteArray.data = b.toByteArray.data := by
    have := congrArg List.toArray h
    simpa using this
  have hBA : a.toByteArray = b.toByteArray := by
    cases h1 : a.toByteArray
    cases h2 : b.toByteArray
    rw [h1, h2] at hArr
    simp only at hArr
    subst hArr
    rfl
  exact String.toByteArray_inj.mp hBA

theorem ByteTrie.mem_empty : ∀ bs : List UInt8, ByteTrie.empty.mem bs = false
  | [] => rfl
  | _ :: _ => rfl

theorem ByteTrie.mem_singleton : ∀ (bs ds : List UInt8),
    (ByteTrie.singleton bs).mem ds = decide (ds = bs)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, d :: ds => by
    simp only [ByteTrie.singleton, ByteTrie.mem, List.find?_cons]
    by_cases hbd : b = d
    · subst hbd
      simp only [beq_self_eq_true, ByteTrie.mem_singleton bs ds, List.cons.injEq, true_and]
    · have hne : (b == d) = false := beq_eq_false_iff_ne.mpr hbd
      have hne' : d ≠ b := fun h => hbd h.symm
      simp only [hne, List.find?_nil, List.cons.injEq, hne', false_and, decide_false]

private theorem ByteTrie.insertChild_spec (f : ByteTrie → Option ByteTrie) (b : UInt8) (bs : List UInt8)
    (hf : ∀ t t', f t = some t' → t.mem bs = false ∧ ∀ ds, t'.mem ds = (decide (ds = bs) || t.mem ds)) :
    ∀ (kids kids' : List (UInt8 × ByteTrie)),
      ByteTrie.insertChild f b bs kids = some kids' →
      (match kids.find? (fun p => p.1 == b) with | some (_, t) => t.mem bs | none => false) = false ∧
      ∀ (d : UInt8) (ds : List UInt8),
        (match kids'.find? (fun p => p.1 == d) with | some (_, t) => t.mem ds | none => false) =
          (decide (d :: ds = b :: bs) ||
            (match kids.find? (fun p => p.1 == d) with | some (_, t) => t.mem ds | none => false))
  | [], kids', h => by
    simp only [ByteTrie.insertChild, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun d ds => ?_⟩
    simp only [List.find?_cons, List.find?_nil, Bool.or_false]
    by_cases hbd : b = d
    · subst hbd
      simp only [beq_self_eq_true, ByteTrie.mem_singleton bs ds, List.cons.injEq, true_and]
    · have hne : (b == d) = false := beq_eq_false_iff_ne.mpr hbd
      have hne' : d ≠ b := fun h => hbd h.symm
      simp only [hne, List.cons.injEq, hne', false_and, decide_false]
  | (k, t) :: rest, kids', h => by
    simp only [ByteTrie.insertChild] at h
    by_cases hkb : k = b
    · subst hkb
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      obtain ⟨habs, hmem⟩ := hf t t' ht'
      refine ⟨by simp [habs], fun d ds => ?_⟩
      simp only [List.find?_cons]
      by_cases hkd : k = d
      · subst hkd
        simp only [beq_self_eq_true, hmem ds, List.cons.injEq, true_and]
      · have hne : (k == d) = false := beq_eq_false_iff_ne.mpr hkd
        have hne' : d ≠ k := fun h => hkd h.symm
        simp only [hne, List.cons.injEq, hne', false_and, decide_false, Bool.false_or]
    · have hkbF : (k == b) = false := beq_eq_false_iff_ne.mpr hkb
      simp only [hkbF, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨rest', hrest', rfl⟩ := h
      obtain ⟨habs, hmem⟩ := ByteTrie.insertChild_spec f b bs hf rest rest' hrest'
      refine ⟨by simp [hkbF, habs], fun d ds => ?_⟩
      simp only [List.find?_cons]
      by_cases hkd : k = d
      · subst hkd
        have hdb : k ≠ b := hkb
        simp only [beq_self_eq_true, List.cons.injEq, hdb, false_and, decide_false, Bool.false_or]
      · have hkdF : (k == d) = false := beq_eq_false_iff_ne.mpr hkd
        simp only [hkdF]
        exact hmem d ds

theorem ByteTrie.insert_spec : ∀ (bs : List UInt8) (t t' : ByteTrie),
    ByteTrie.insert bs t = some t' →
    t.mem bs = false ∧ ∀ ds, t'.mem ds = (decide (ds = bs) || t.mem ds)
  | [], .node true _, _, h => by simp [ByteTrie.insert] at h
  | [], .node false kids, t', h => by
    simp only [ByteTrie.insert, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun ds => ?_⟩
    cases ds with
    | nil => rfl
    | cons d ds => simp [ByteTrie.mem]
  | b :: bs, .node present kids, t', h => by
    simp only [ByteTrie.insert, Option.map_eq_some_iff] at h
    obtain ⟨kids', hkids', rfl⟩ := h
    obtain ⟨habs, hmem⟩ := ByteTrie.insertChild_spec (ByteTrie.insert bs) b bs
      (ByteTrie.insert_spec bs) kids kids' hkids'
    refine ⟨habs, fun ds => ?_⟩
    cases ds with
    | nil => simp [ByteTrie.mem]
    | cons d ds => exact hmem d ds

theorem ByteTrie.insertAll_spec : ∀ (xs : List String) (t t' : ByteTrie),
    ByteTrie.insertAll t xs = some t' →
    allUniqueStrings xs = true ∧
      (∀ s ∈ xs, t.mem (strBytes s) = false) ∧
      (∀ s, t'.mem (strBytes s) = true ↔ (s ∈ xs ∨ t.mem (strBytes s) = true))
  | [], t, t', h => by
    simp only [ByteTrie.insertAll, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hm => (by cases hm), fun _ => by simp⟩
  | s :: ss, t, t', h => by
    simp only [ByteTrie.insertAll] at h
    cases hins : ByteTrie.insert (strBytes s) t with
    | none => simp [hins] at h
    | some t1 =>
      simp only [hins] at h
      obtain ⟨habs, hmem1⟩ := ByteTrie.insert_spec (strBytes s) t t1 hins
      obtain ⟨huniq, habsSs, hmem'⟩ := ByteTrie.insertAll_spec ss t1 t' h
      have hnotMem : s ∉ ss := by
        intro hm
        have hfalse := habsSs s hm
        have htrue : t1.mem (strBytes s) = true := by simp [hmem1]
        rw [htrue] at hfalse
        cases hfalse
      refine ⟨by simp [allUniqueStrings, hnotMem, huniq], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | huSs
        · exact habs
        · have h1 := habsSs u huSs
          rw [hmem1, Bool.or_eq_false_iff] at h1
          exact h1.2
      · intro u
        rw [hmem' u, hmem1 (strBytes u), Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (hSs | hEq | hT)
          · exact Or.inl (List.mem_cons_of_mem s hSs)
          · exact Or.inl (by rw [strBytes_inj hEq]; exact List.mem_cons_self)
          · exact Or.inr hT
        · rintro (hCons | hT)
          · rcases List.mem_cons.mp hCons with rfl | hSs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hSs
          · exact Or.inr (Or.inr hT)

/-! ## 3. Fast `ByteTrie`-Accelerated Descriptor Validation & Kernel Soundness -/

mutual
def trieExprOk (tr : ByteTrie) : EmitExpr → Bool
  | .col c => tr.mem (strBytes c)
  | .const v => decide (v < p61)
  | .add xs | .mul xs => decide (2 ≤ xs.length) && trieExprListOk tr xs
  | .sub a b => trieExprOk tr a && trieExprOk tr b
  | .neg a => trieExprOk tr a
  | .pow a k => decide (2 ≤ k ∧ k ≤ 16) && trieExprOk tr a

def trieExprListOk (tr : ByteTrie) : List EmitExpr → Bool
  | [] => true
  | e :: es => trieExprOk tr e && trieExprListOk tr es
end

mutual
theorem trieExprOk_implies_exprValidOn (t : EmitTable) (tr : ByteTrie)
    (hmem : ∀ s, tr.mem (strBytes s) = true → (findColumn t s).isSome = true) :
    ∀ e, trieExprOk tr e = true → exprValidOn t e = true
  | .col c, h => hmem c h
  | .const _, h => h
  | .add xs, h => by
    simp only [trieExprOk, exprValidOn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, trieExprListOk_implies_exprListValidOn t tr hmem xs h.2⟩
  | .mul xs, h => by
    simp only [trieExprOk, exprValidOn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, trieExprListOk_implies_exprListValidOn t tr hmem xs h.2⟩
  | .sub a b, h => by
    simp only [trieExprOk, exprValidOn, Bool.and_eq_true] at h ⊢
    exact ⟨trieExprOk_implies_exprValidOn t tr hmem a h.1,
      trieExprOk_implies_exprValidOn t tr hmem b h.2⟩
  | .neg a, h => trieExprOk_implies_exprValidOn t tr hmem a h
  | .pow a k, h => by
    simp only [trieExprOk, exprValidOn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, trieExprOk_implies_exprValidOn t tr hmem a h.2⟩

theorem trieExprListOk_implies_exprListValidOn (t : EmitTable) (tr : ByteTrie)
    (hmem : ∀ s, tr.mem (strBytes s) = true → (findColumn t s).isSome = true) :
    ∀ es, trieExprListOk tr es = true → exprListValidOn t es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [trieExprListOk, exprListValidOn, Bool.and_eq_true] at h ⊢
    exact ⟨trieExprOk_implies_exprValidOn t tr hmem e h.1,
      trieExprListOk_implies_exprListValidOn t tr hmem es h.2⟩
end

def trieAffineOk (tr : ByteTrie) (e : EmitExpr) : Bool :=
  trieExprOk tr e && decide (exprDegree e ≤ 1)

def trieTupleOk (tr : ByteTrie) (tup : List EmitExpr) : Bool :=
  decide (1 ≤ tup.length ∧ tup.length ≤ maxTupleArity) && tup.all (trieAffineOk tr)

theorem trieAffineOk_implies_affineValidOn (t : EmitTable) (tr : ByteTrie)
    (hmem : ∀ s, tr.mem (strBytes s) = true → (findColumn t s).isSome = true)
    (e : EmitExpr) (h : trieAffineOk tr e = true) : affineValidOn t e = true := by
  simp only [trieAffineOk, affineValidOn, Bool.and_eq_true] at h ⊢
  exact ⟨trieExprOk_implies_exprValidOn t tr hmem e h.1, h.2⟩

theorem trieTupleOk_implies_tupleValidOn (t : EmitTable) (tr : ByteTrie)
    (hmem : ∀ s, tr.mem (strBytes s) = true → (findColumn t s).isSome = true)
    (tup : List EmitExpr) (h : trieTupleOk tr tup = true) : tupleValidOn t tup = true := by
  simp only [trieTupleOk, tupleValidOn, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun e he => trieAffineOk_implies_affineValidOn t tr hmem e (h.2 e he)⟩

def fastValidateTable (t : EmitTable) : Option ByteTrie :=
  if validIdent t.name &&
      decide (1 ≤ t.logRows && t.logRows ≤ 24) &&
      decide (1 ≤ t.columns.length && t.columns.length ≤ 4096) &&
      t.columns.all (fun col =>
        validIdent col.name &&
        match col with
        | .preprocessedValues _ vs =>
          (vs.length == (1 <<< t.logRows)) && vs.all (fun x => decide (x < p61))
        | _ => true)
  then ByteTrie.insertAll ByteTrie.empty (t.columns.map EmitColumn.name)
  else none

def fastValidateTables : List EmitTable → Option (List (EmitTable × ByteTrie))
  | [] => some []
  | t :: ts =>
    match fastValidateTable t, fastValidateTables ts with
    | some tr, some rest => some ((t, tr) :: rest)
    | _, _ => none

def findTableTrie (tries : List (EmitTable × ByteTrie)) (name : String) :
    Option (EmitTable × ByteTrie) :=
  tries.find? (fun p => p.1.name == name)

def fastValidateDescriptor (d : CanonicalDescriptor) : Bool :=
  if decide (1 ≤ d.tables.length && d.tables.length ≤ 256) &&
      allUniqueStrings (d.tables.map EmitTable.name) &&
      d.beforeBounds.isEmpty &&
      d.keccakCalls.isEmpty
  then
    match fastValidateTables d.tables with
    | none => false
    | some tries =>
      (ByteTrie.insertAll ByteTrie.empty (d.polyGates.map EmitPolyGate.name)).isSome &&
      (d.polyGates.all fun g =>
        validIdent g.name &&
        (match findTableTrie tries g.table with
         | some (_, tr) => trieExprOk tr g.expr
         | none => false) &&
        (let deg := exprDegree g.expr; decide (1 ≤ deg && deg ≤ 8))) &&
      (d.logupPulls.all fun p =>
        validIdent p.name &&
        (match findTableTrie tries p.source, findTableTrie tries p.target with
         | some (src, srcTr), some (_, tgtTr) =>
           trieAffineOk srcTr p.selector && isUnitNumerator d src p.selector &&
           tgtTr.mem (strBytes p.multiplicity) &&
           trieTupleOk srcTr p.sourceTuple && trieTupleOk tgtTr p.targetTuple &&
           (p.sourceTuple.length == p.targetTuple.length) &&
           decide (p.extraSources.length < maxPullSources) &&
           p.extraSources.all fun s =>
             match findTableTrie tries s.table with
             | some (st, stTr) =>
               trieAffineOk stTr s.selector && isUnitNumerator d st s.selector &&
               trieTupleOk stTr s.tuple && (s.tuple.length == p.targetTuple.length)
             | none => false
         | _, _ => false)) &&
      (d.linmemBuses.all fun b =>
        validIdent b.name &&
        match b.terms with
        | [] => false
        | first :: _ =>
          decide (b.terms.length ≤ 64) &&
          let arity := first.tuple.length
          b.terms.all fun term =>
            (term.op == "push" || term.op == "pop") &&
            match findTableTrie tries term.table with
            | some (t, tr) =>
              trieAffineOk tr term.multiplicity && isUnitNumerator d t term.multiplicity &&
              trieTupleOk tr term.tuple && (term.tuple.length == arity)
            | none => false) &&
      allUniqueStrings (d.logupPulls.map EmitLogUpPull.name ++ d.linmemBuses.map EmitLinMemBus.name)
  else false

/-! ## 4. Soundness of `fastValidateDescriptor` -/

private theorem forIn_except_eq_ok {α : Type} (xs : List α)
    (body : α → PUnit → Except String (ForInStep PUnit))
    (h : ∀ x ∈ xs, body x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) :
    forIn (m := Except String) xs PUnit.unit body = Except.ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem findColumn_isSome_of_mem (t : EmitTable) (s : String)
    (hm : s ∈ t.columns.map EmitColumn.name) : (findColumn t s).isSome = true := by
  unfold findColumn
  obtain ⟨c, hc, hname⟩ := List.mem_map.mp hm
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have h1 := List.find?_eq_none.mp hnone c hc
  simp [hname] at h1

private theorem fastValidateTable_sound (t : EmitTable) (tr : ByteTrie)
    (h : fastValidateTable t = some tr) :
    validateTable t = .ok () ∧
      ∀ s, tr.mem (strBytes s) = true → (findColumn t s).isSome = true := by
  unfold fastValidateTable at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    obtain ⟨⟨⟨hname, hlr⟩, hclen⟩, hcols⟩ := hcond
    obtain ⟨huniq, _, hmemTr⟩ := ByteTrie.insertAll_spec (t.columns.map EmitColumn.name) ByteTrie.empty tr h
    refine ⟨?_, fun s hs => ?_⟩
    · unfold validateTable
      simp only [hname, hlr, hclen, huniq, decide_true, Bool.and_self, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      rw [forIn_except_eq_ok t.columns _ fun col hcol => by
        have hc := hcols col hcol
        cases col with
        | preprocessedIndex nm =>
          simp [hc.1]
        | pubCol nm =>
          simp [hc.1]
        | committed nm =>
          simp [hc.1]
        | preprocessedValues nm vs =>
          have hvs := hc.2
          simp only [Bool.and_eq_true] at hvs
          simp [hc.1, hvs.1, hvs.2]]
    · have hm : s ∈ t.columns.map EmitColumn.name ∨ ByteTrie.empty.mem (strBytes s) = true :=
        (hmemTr s).mp hs
      rcases hm with hm | hemp
      · exact findColumn_isSome_of_mem t s hm
      · rw [ByteTrie.mem_empty] at hemp; cases hemp
  · cases h

private theorem fastValidateTables_sound :
    ∀ (ts : List EmitTable) (tries : List (EmitTable × ByteTrie)),
      fastValidateTables ts = some tries →
      (∀ t ∈ ts, validateTable t = .ok ()) ∧
      tries.map Prod.fst = ts ∧
      (∀ p ∈ tries, ∀ s, p.2.mem (strBytes s) = true → (findColumn p.1 s).isSome = true)
  | [], tries, h => by
    simp only [fastValidateTables, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hm => (by cases hm), rfl, fun _ hm => (by cases hm)⟩
  | t :: ts, tries, h => by
    simp only [fastValidateTables] at h
    cases ht : fastValidateTable t with
    | none => simp [ht] at h
    | some tr =>
      cases hts : fastValidateTables ts with
      | none => simp [ht, hts] at h
      | some rest =>
        simp only [ht, hts, Option.some.injEq] at h
        subst h
        obtain ⟨hvt, hmemt⟩ := fastValidateTable_sound t tr ht
        obtain ⟨hvts, hmap, hmemts⟩ := fastValidateTables_sound ts rest hts
        refine ⟨?_, by simp [hmap], ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hvt
          · exact hvts u hu'
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hmemt
          · exact hmemts p hp'

private theorem findTable_of_findTableTrie {ts : List EmitTable} {tries : List (EmitTable × ByteTrie)}
    (hmap : tries.map Prod.fst = ts) (nm : String) {t : EmitTable} {tr : ByteTrie}
    (h : findTableTrie tries nm = some (t, tr)) :
    ts.find? (fun u => u.name == nm) = some t ∧ (t, tr) ∈ tries := by
  have hmem : (t, tr) ∈ tries := List.mem_of_find?_eq_some h
  refine ⟨?_, hmem⟩
  subst hmap
  clear hmem
  induction tries with
  | nil => simp [findTableTrie] at h
  | cons p rest ih =>
    simp only [findTableTrie, List.find?_cons] at h
    simp only [List.map_cons, List.find?_cons]
    cases hc : (p.1.name == nm)
    · simp only [hc] at h
      exact ih h
    · simp only [hc, Option.some.injEq] at h
      subst h
      rfl

private theorem list_eq_nil_of_isEmpty {α : Type} : ∀ {xs : List α}, xs.isEmpty = true → xs = []
  | [], _ => rfl
  | _ :: _, h => by simp at h

/-- **Main Reflection Theorem (`validateDescriptor_of_fastValidate`)**:
Whenever the `ByteTrie`-accelerated validator `fastValidateDescriptor d` returns `true`,
the canonical specification `validateDescriptor d` returns `.ok ()` in the Lean kernel. -/
theorem validateDescriptor_of_fastValidate (d : CanonicalDescriptor)
    (h : fastValidateDescriptor d = true) :
    validateDescriptor d = .ok () := by
  unfold fastValidateDescriptor at h
  split at h
  · rename_i htop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
    obtain ⟨⟨⟨htlen, htuniq⟩, hbefB⟩, hkecB⟩ := htop
    have hbef : d.beforeBounds = [] := list_eq_nil_of_isEmpty hbefB
    have hkec : d.keccakCalls = [] := list_eq_nil_of_isEmpty hkecB
    cases htr : fastValidateTables d.tables with
    | none => simp [htr] at h
    | some tries =>
      simp only [htr, Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨gtr, hgtr⟩, hgates⟩, hlogups⟩, hlinmems⟩, hbusUniq⟩ := h
      obtain ⟨hvalTables, hmapTries, hmemTries⟩ := fastValidateTables_sound d.tables tries htr
      obtain ⟨hgateUniq, _, _⟩ := ByteTrie.insertAll_spec (d.polyGates.map EmitPolyGate.name)
        ByteTrie.empty gtr hgtr
      have hfind : ∀ nm t tr, findTableTrie tries nm = some (t, tr) →
          findTable d nm = some t ∧ ∀ s, tr.mem (strBytes s) = true → (findColumn t s).isSome = true := by
        intro nm t tr hf
        obtain ⟨hft, hmt⟩ := findTable_of_findTableTrie hmapTries nm hf
        exact ⟨hft, hmemTries (t, tr) hmt⟩
      unfold validateDescriptor
      simp only [htlen, decide_true, Bool.and_self, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [forIn_except_eq_ok d.tables _ fun t ht => by
        simp [hvalTables t ht]]
      simp only [htuniq, ↓reduceIte]
      rw [forIn_except_eq_ok d.polyGates _ fun g hg => by
        have hgi := hgates g hg
        simp only [decide_eq_true_eq] at hgi
        obtain ⟨⟨hgn, hge⟩, hgdeg⟩ := hgi
        cases hft : findTableTrie tries g.table with
        | none => simp [hft] at hge
        | some p =>
          obtain ⟨t, tr⟩ := p
          simp only [hft] at hge
          obtain ⟨hftD, hmemT⟩ := hfind g.table t tr hft
          have hev := trieExprOk_implies_exprValidOn t tr hmemT g.expr hge
          simp [hgn, hftD, hev, hgdeg]]
      simp only [hgateUniq, ↓reduceIte]
      rw [forIn_except_eq_ok d.logupPulls _ fun p hp => by
        have hpi := hlogups p hp
        obtain ⟨hpn, hpb⟩ := hpi
        cases hfs : findTableTrie tries p.source with
        | none => simp [hfs] at hpb
        | some ps =>
          obtain ⟨src, srcTr⟩ := ps
          cases hft : findTableTrie tries p.target with
          | none => simp [hfs, hft] at hpb
          | some pt =>
            obtain ⟨tgt, tgtTr⟩ := pt
            simp only [hfs, hft, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpb
            obtain ⟨⟨⟨⟨⟨⟨⟨hselAff, hselUnit⟩, hmult⟩, hsrcTup⟩, htgtTup⟩, harity⟩, hmaxEx⟩, hextras⟩ := hpb
            obtain ⟨hfsD, hmemSrc⟩ := hfind p.source src srcTr hfs
            obtain ⟨hftD, hmemTgt⟩ := hfind p.target tgt tgtTr hft
            have hselAff' := trieAffineOk_implies_affineValidOn src srcTr hmemSrc p.selector hselAff
            have hmult' := hmemTgt p.multiplicity hmult
            have hsrcTup' := trieTupleOk_implies_tupleValidOn src srcTr hmemSrc p.sourceTuple hsrcTup
            have htgtTup' := trieTupleOk_implies_tupleValidOn tgt tgtTr hmemTgt p.targetTuple htgtTup
            simp only [hpn, hfsD, hftD, hselAff', hselUnit, hmult', hsrcTup', htgtTup', harity, hmaxEx,
              Bool.and_self, ↓reduceIte]
            rw [forIn_except_eq_ok p.extraSources _ fun s hs => by
              have hsi := hextras s hs
              cases hfst : findTableTrie tries s.table with
              | none => simp [hfst] at hsi
              | some pst =>
                obtain ⟨st, stTr⟩ := pst
                simp only [hfst, Bool.and_eq_true] at hsi
                obtain ⟨⟨⟨hsa, hsu⟩, hst⟩, hsar⟩ := hsi
                obtain ⟨hfstD, hmemSt⟩ := hfind s.table st stTr hfst
                have hsa' := trieAffineOk_implies_affineValidOn st stTr hmemSt s.selector hsa
                have hst' := trieTupleOk_implies_tupleValidOn st stTr hmemSt s.tuple hst
                simp [hfstD, hsa', hsu, hst', hsar]]]
      dsimp only
      rw [forIn_except_eq_ok d.linmemBuses _ fun b hb => by
        have hbi := hlinmems b hb
        obtain ⟨hbn, hbb⟩ := hbi
        cases hterms : b.terms with
        | nil => simp [hterms] at hbb
        | cons first rest =>
          simp only [hterms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbb
          obtain ⟨hblen, htermAll⟩ := hbb
          simp only [hbn, hblen, ↓reduceIte]
          rw [forIn_except_eq_ok (first :: rest) _ fun term hterm => by
            have hti := htermAll term hterm
            obtain ⟨hop, htb⟩ := hti
            cases hft : findTableTrie tries term.table with
            | none => simp [hft] at htb
            | some pt =>
              obtain ⟨t, tr⟩ := pt
              simp only [hft, Bool.and_eq_true] at htb
              obtain ⟨⟨⟨hma, hmu⟩, htt⟩, htar⟩ := htb
              obtain ⟨hftD, hmemT⟩ := hfind term.table t tr hft
              have hma' := trieAffineOk_implies_affineValidOn t tr hmemT term.multiplicity hma
              have htt' := trieTupleOk_implies_tupleValidOn t tr hmemT term.tuple htt
              simp [hop, hftD, hma', hmu, htt', htar]]]
      simp only [hbef, hkec, List.map_nil, List.append_nil, hbusUniq, allUniqueStrings, ↓reduceIte]
      rfl
  · cases h

end Dsig.Ir.ValidateFast
