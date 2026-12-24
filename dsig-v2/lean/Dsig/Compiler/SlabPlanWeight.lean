import Dsig.Compiler.SlabPlan
import Dsig.Verifier.WordRowsBlocks
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabPlanWeight` — the receiver's evaluation of a plan's key

A receiver of a proof named by its plan (`SlabPlan.plan_received`) computes the key's
key-dependent values from the plan and hands them to the rest of the verification. For the
key's word rows those values are the word coprocessors' public weights at the proof's points
(`Dsig.Verifier.WordRowsSpec`): the step weight `WordSys.weight` and the constant offset
`WordSys.constSum` of the product rows of the key's word system at the outer point `r`, and the
same of its linear rows at their own point `τ` (`WordSys.splitLin`, `wordWiring`). These are the
values the compiled receiver `Dsig.Verifier.WordRowsC.receive` (what `dsig-slab` runs for
`WordAndCo`) is proved to compute at its model (`WordRowsCRun.receive_model`).

* `closedAt`: a system's two values sub-cube by sub-cube in closed form
  (`Dsig.Verifier.WordRowsBlocks`): a flat row's terms one by one, and a uniform block's template
  once with one strided instance sum (`WiringSums.strideSum`) per affine code, whatever its
  instance count. `wordEval` is `closedAt` of both parts after the receiver's checks of the
  points' lengths, and `wordEval_eq` proves it equal to `wordWiring` (`WordSys.weight_eq_items`,
  `constSum_eq_items`).
* `planEval lib insts` is `wordEval` of `planKey lib insts`, and `plan_received_words` is
  `plan_received` with its hypothesis `hw` discharged by it, at the real word-row wiring.

Because `planKey` lays each template's rows that read only its slot as one uniform block per
template (`SlabPlan.groupBlock`), the closed form evaluates those rows' terms once per distinct
template. `planKey_evalCount` counts what it evaluates, for every plan: the terms of each
template's slot-only rows once, plus per instance the terms of its rows that read an input port,
its pin rows and its multiplication rows' projection rows, plus one term per constant of the pool;
and one strided instance sum per slot word of each template with slot-only rows.

What stays outside: the rest of the key's values (multiplication rows, calls) have their own
coprocessors; that the Rust kernels compute the compiled receiver's operations is
`WordRowsC`'s contract.
-/

namespace Dsig.Compiler.SlabPlanWeight

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey (Word Rels Key Canon planned_child)
open Dsig.Compiler.SlabPlan
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WiringSpec (sumList)

set_option autoImplicit false

/-! ## The values -/

section Values

variable {F : Type} [LawfulCommRing F]

/-- The points the word coprocessors' verifier reads the key at: the side weights, the outer
point `r` (six bit coordinates, then the product rows' row), the inner point `ρ` (six bit
coordinates, then the word) and the linear rows' point `τ` (six bit coordinates, then their
row). -/
structure WPt (F : Type) where
  sides : List F
  r : List F
  ρ : List F
  τ : List F

/-- The key's word-row values at a point: the step weight and the constant offset of its product
rows at `r` and of its linear rows at `τ` (`WordSys.splitLin`). -/
def wordWiring (K : Key) (x : WPt F) : (F × F) × (F × F) :=
  ((K.base.wordSys.splitLin.1.weight x.sides x.r x.ρ, K.base.wordSys.splitLin.1.constSum x.sides x.r),
    (K.base.wordSys.splitLin.2.weight x.sides x.τ x.ρ, K.base.wordSys.splitLin.2.constSum x.sides x.τ))

/-- A system's two values at the row point `r` sub-cube by sub-cube in closed form. -/
def closedAt (S : WordSys) (sides r ρ : List F) : F × F :=
  (sumList (S.placed.map (S.itemAt sides (r.take 6) (r.drop 6) (ρ.take 6) (ρ.drop 6))),
    sumList (S.placed.map (S.itemConstAt sides (r.take 6) (r.drop 6))))

/-- The receiver's evaluation of a key: the closed form of both parts, at points of the lengths
the coprocessor draws (`6 + rowVars` of each part) and at most 64 row variables. -/
def wordEval (K : Key) (x : WPt F) : Option ((F × F) × (F × F)) :=
  if x.r.length = 6 + K.base.wordSys.splitLin.1.rowVars ∧ x.τ.length = 6 + K.base.wordSys.splitLin.2.rowVars ∧
      K.base.wordSys.splitLin.1.rowVars ≤ 64 ∧ K.base.wordSys.splitLin.2.rowVars ≤ 64 then
    some (closedAt K.base.wordSys.splitLin.1 x.sides x.r x.ρ, closedAt K.base.wordSys.splitLin.2 x.sides x.τ x.ρ)
  else none

/-- **The closed form is the key's word-row values**, for every key and every point the
evaluation accepts. Who discharges `h2`: the field (characteristic two). -/
theorem wordEval_eq (h2 : Char2 F) (K : Key) (x : WPt F) (v : (F × F) × (F × F))
    (h : wordEval K x = some v) : wordWiring K x = v := by
  unfold wordEval at h
  split at h
  · next hc =>
    obtain ⟨hr, hτ, h64, h64L⟩ := hc
    cases h
    simp only [wordWiring, closedAt, Prod.mk.injEq]
    exact ⟨⟨WordSys.weight_eq_items _ _ _ _ hr, WordSys.constSum_eq_items h2 _ _ _ hr h64⟩,
      ⟨WordSys.weight_eq_items _ _ _ _ hτ, WordSys.constSum_eq_items h2 _ _ _ hτ h64L⟩⟩
  · cases h

/-- The receiver's evaluation of a plan's key: from the library and the instances. -/
def planEval {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) (x : WPt F)
    (lay : Layout := .exact) : Option ((F × F) × (F × F)) :=
  (planKey lib insts lay).bind fun K => wordEval K x

theorem planEval_hw (h2 : Char2 F) {T : Type} {lay : Layout} (lib : T → Option Tmpl)
    (insts : List (Inst T)) (x : WPt F) (v : (F × F) × (F × F)) (h : planEval lib insts x lay = some v) :
    ∃ K, planKey lib insts lay = some K ∧ wordWiring K x = v := by
  unfold planEval at h
  obtain ⟨K, hK, hv⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨K, hK, wordEval_eq h2 K x v hv⟩

/-- **What a receiver establishes of a whole proof named by its plan, evaluating the key's word
rows from the plan.** `plan_received` at the word-row wiring, with `hw` discharged by
`planEval`. Who discharges the hypotheses: `h2` the field; `sound` the proof system's soundness
with the key entering through its word-row values (the verifier of `dsig_slab::slab_circuit`);
`refl`, `trans` and the tier's `sound` as in `plan_received`; `hval` and `hcheck` the
receiver's evaluation and check. -/
theorem plan_received_words (h2 : Char2 F) {State : Type} {Leads : State → State → Prop}
    {R : Rels} {I : Iface State} {T : Type} {lib : T → Option Tmpl}
    {tier : Tier Leads I T (libRel R lib)} {lay : Layout}
    (refl : ∀ s, Leads s s) (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃)
    {Proof : Type} {Bad : Key → List Word → Proof → Prop} {point : List Word → Proof → WPt F}
    {check : List Word → Proof → (F × F) × (F × F) → Prop}
    (sound : ∀ K pub π, check pub π (wordWiring K (point pub π)) → Bad K pub π ∨ K.proves R pub)
    {c : I.A × List tier.Region} {pub : List Word} {π : Proof} {v : (F × F) × (F × F)}
    (hval : ((tier.expand c.1 0 c.2).bind fun r => planEval lib r.2 (point pub π) lay) = some v)
    (hcheck : check pub π v) :
    (∃ K, ((tier.expand c.1 0 c.2).bind fun r => planKey lib r.2 lay) = some K ∧ Bad K pub π) ∨
      ∀ s, (∀ W, I.Desc c.1 W s) →
      ∃ a' insts W s', tier.expand c.1 0 c.2 = some (a', insts) ∧ Leads s s' ∧ I.Desc a' W s' ∧
        ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k := by
  refine plan_received (lay := lay) refl trans sound (weight := fun c x =>
    (tier.expand c.1 0 c.2).bind fun r => planEval lib r.2 x lay) ?_ hval hcheck
  intro c x v hv
  obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨K, hK, hw⟩ := planEval_hw h2 lib r.2 x v hv
  exact ⟨K, by rw [hr]; exact hK, hw⟩

end Values

/-! ## What the closed form evaluates -/

section Count

/-- The terms of a word row. -/
def rowN (R : Row) : Nat := R.a.terms.length + R.b.terms.length + R.c.terms.length

/-- The template terms of a block (each read once by the closed form). -/
def blockTerms (B : Block) : Nat := (B.rows.map rowN).sum

/-- A code that reads a witness word. -/
def affineRef : BlockRef → Bool
  | .affine _ _ => true
  | .index => false

/-- The strided instance sums of a block: one per affine code. -/
def blockSums (B : Block) : Nat := (B.refs.filter affineRef).length

/-- A cost `a` for the flat rows and `h B` for block `B`. -/
def kindCost (a : Nat) (h : Block → Nat) (S : WordSys) : Kind → Nat
  | .flat => a
  | .block b => h (S.blocks.getD b default)

def kindTerms (S : WordSys) : Kind → Nat := kindCost (S.flat.map rowN).sum blockTerms S

def kindSums (S : WordSys) : Kind → Nat := kindCost 0 blockSums S

/-- The terms the closed form of the step weight reads (`closedAt`'s first value): every term of
every flat row, and every template term of every placed block once. -/
def _root_.Dsig.Verifier.WordRowsSpec.WordSys.evalTerms (S : WordSys) : Nat := (S.placed.map fun P => kindTerms S P.kind).sum

/-- The strided instance sums it takes: one per affine code of every placed block. -/
def _root_.Dsig.Verifier.WordRowsSpec.WordSys.evalSums (S : WordSys) : Nat := (S.placed.map fun P => kindSums S P.kind).sum

theorem layoutFrom_map_kind (f : Kind → Nat) : ∀ (c : Nat) (its : List Item),
    ((layoutFrom c its).map fun P => f P.kind) = its.map fun it => f it.kind
  | _, [] => rfl
  | c, it :: rest => by simp [layoutFrom, layoutFrom_map_kind f _ rest]

theorem perm_sum {α : Type} (f : α → Nat) {l₁ l₂ : List α} (p : l₁.Perm l₂) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem filterMap_sum {α β : Type} (g : α → Option β) (h : β → Nat) :
    ∀ (l : List α), ((l.filterMap g).map h).sum = (l.map fun a => (g a).elim 0 h).sum
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons]
    cases hg : g a with
    | none => simp [filterMap_sum g h l, hg]
    | some b => simp [filterMap_sum g h l, hg]

theorem range_getD_sum (h : Block → Nat) : ∀ (bs : List Block),
    ((List.range bs.length).map fun i => h (bs.getD i default)).sum = (bs.map h).sum
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.sum_cons, List.map_cons, List.getD_cons_zero]
    congr 1
    rw [← range_getD_sum h bs]
    rfl

/-- **A system's evaluation count, sub-cube by sub-cube, is its flat rows' and blocks'.** Each
block that the placement keeps (instances and rows) counts once. -/
theorem placed_sum (S : WordSys) (a : Nat) (h : Block → Nat) (ha : S.flat = [] → a = 0) :
    (S.placed.map fun P => kindCost a h S P.kind).sum =
      a + (S.blocks.map fun B => if B.count = 0 ∨ B.rows = [] then 0 else h B).sum := by
  unfold WordSys.placed
  rw [layoutFrom_map_kind, WordSys.plan, perm_sum _ (List.mergeSort_perm _ _)]
  unfold WordSys.items
  rw [List.map_append, List.sum_append, filterMap_sum, ← range_getD_sum]
  congr 1
  · split
    · next he => simp at he; simp [ha he]
    · simp [kindCost]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hi' : i < S.blocks.length := List.mem_range.1 hi
    rw [List.getElem?_eq_getElem hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      Option.getD_some]
    dsimp only
    split <;> simp [kindCost, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- The terms of a list of flat rows. -/
def flatTerms (rs : List Row) : Nat := (rs.map rowN).sum

theorem evalTerms_eq (S : WordSys) :
    S.evalTerms = flatTerms S.flat +
      (S.blocks.map fun B => if B.count = 0 ∨ B.rows = [] then 0 else blockTerms B).sum := by
  unfold WordSys.evalTerms kindTerms
  exact placed_sum S _ blockTerms (fun h => by simp [h])

theorem evalSums_eq (S : WordSys) :
    S.evalSums = (S.blocks.map fun B => if B.count = 0 ∨ B.rows = [] then 0 else blockSums B).sum := by
  unfold WordSys.evalSums kindSums
  rw [placed_sum S 0 blockSums (fun _ => rfl), Nat.zero_add]

theorem flatTerms_split : ∀ rs : List Row,
    flatTerms (rs.filter fun R => !R.linear) + flatTerms ((rs.filter Row.linear).map fun R => ⟨{}, {}, R.c⟩) ≤
      flatTerms rs
  | [] => by simp [flatTerms]
  | R :: rs => by
    have ih := flatTerms_split rs
    unfold flatTerms at ih ⊢
    by_cases h : R.linear = true
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      simp only [rowN] at ih ⊢
      simp only [List.length_nil]
      omega
    · have h' : R.linear = false := by simpa using h
      simp only [List.filter_cons, h', Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega

/-- **The receiver reads no more terms of the split system than of the system**, and exactly its
strided instance sums: the linear rows keep only their `C` sides, and the blocks stay with the
product rows. So `planKey_evalCount` bounds what the receiver evaluates of a plan's key. -/
theorem splitLin_evalTerms (S : WordSys) :
    S.splitLin.1.evalTerms + S.splitLin.2.evalTerms ≤ S.evalTerms := by
  rw [evalTerms_eq, evalTerms_eq, evalTerms_eq S]
  have := flatTerms_split S.flat
  simp only [WordSys.splitLin, List.map_nil, List.sum_nil, Nat.add_zero] at this ⊢
  omega

theorem splitLin_evalSums (S : WordSys) :
    S.splitLin.1.evalSums + S.splitLin.2.evalSums = S.evalSums := by
  rw [evalSums_eq, evalSums_eq, evalSums_eq S]
  simp [WordSys.splitLin]

/-! ### The plan key's count -/

/-- The terms of a slab row. -/
def rowTerms (r : SlabAndRow) : Nat := r.a.terms.length + r.b.terms.length + r.c.terms.length

/-- The terms of a list of rows. -/
def rowsTerms (rs : List SlabAndRow) : Nat := (rs.map rowTerms).sum

/-- The terms of the projection row of a multiplication-row operand (`WordRowsSpec.slot`): none
for a bare word, else the operand's terms and the projection word. -/
def projCost (lin : SlabLin) : Nat :=
  match lin.terms with
  | [(_, .id)] => if lin.constWord = 0#64 then 0 else 2
  | _ => lin.terms.length + 1

/-- The projection terms of a template's multiplication rows. -/
def mulProj (t : Tmpl) : Nat :=
  ((t.key.base.mulRows.flatMap fun m => [m.lhs, m.rhs, m.lo, m.hi]).map projCost).sum

theorem nTerms_rowOf (r : SlabAndRow) : rowN (rowOf r) = rowTerms r := by
  simp [rowN, rowOf, sideOf, rowTerms]

theorem rowTerms_ren (ρ : Nat → Nat) (r : SlabAndRow) : rowTerms (renRow ρ r) = rowTerms r := by
  simp [rowTerms, renRow, renLin]

theorem rowTerms_eqConst (x : Nat) (c : Word) : rowTerms (eqConst x c) = 1 := by
  simp [rowTerms, eqConst, SlabAndRow.eqLin, SlabLin.zero, SlabLin.xor, SlabLin.word, SlabLin.const]

theorem slot_cost (st : Nat × List Row) (lin : SlabLin) :
    ((slot st lin).2.map rowN).sum = (st.2.map rowN).sum + projCost lin := by
  rcases lin with ⟨c, _ | ⟨⟨i, op⟩, _ | ⟨t, ts⟩⟩⟩
  · simp [slot, projCost, rowN]
  · cases op <;> by_cases hc : c = 0#64 <;> simp [slot, projCost, rowN, hc]
  · simp [slot, projCost, rowN]

theorem fold_cost : ∀ (lins : List SlabLin) (st : Nat × List Row),
    ((lins.foldl slot st).2.map rowN).sum = (st.2.map rowN).sum + (lins.map projCost).sum
  | [], _ => by simp
  | lin :: lins, st => by
    rw [List.foldl_cons, fold_cost lins, slot_cost, List.map_cons, List.sum_cons]
    omega

theorem projCost_ren (ρ : Nat → Nat) (l : SlabLin) : projCost (renLin ρ l) = projCost l := by
  rcases l with ⟨c, ts⟩
  rcases ts with _ | ⟨⟨i, op⟩, _ | ⟨t, ts⟩⟩
  · rfl
  · cases op <;> rfl
  · simp [projCost, renLin]

theorem filter_sum {α : Type} (q : α → Bool) (f : α → Nat) (l : List α)
    (h : ∀ x ∈ l, q x = false → f x = 0) : ((l.filter q).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hq : q x = true
    · simp [hq, ih']
    · simp [hq, ih', h x List.mem_cons_self (by simpa using hq)]

theorem posOf_isSome {α : Type} [DecidableEq α] (x : α) (l : List α) :
    (posOf x l).isSome = decide (x ∈ l) := by
  cases hp : posOf x l with
  | none =>
    have : x ∉ l := fun hm => by
      obtain ⟨p, hp'⟩ := posOf_of_mem x l hm
      rw [hp] at hp'
      cases hp'
    simp [this]
  | some p =>
    obtain ⟨hl, he⟩ := posOf_spec x l p hp
    simp [he ▸ List.getElem_mem hl]

/-- A group block takes one strided sum per word of the template's slot. -/
theorem groupBlock_sums (lay : Layout) (g : Tmpl × List Nat × Nat) :
    blockSums (blockOf (groupBlock lay g)) = g.1.free.length := by
  simp only [blockSums, blockOf, groupBlock, List.filter_map, List.length_map]
  generalize hF : g.1.free = fr
  have hfr : fr = (List.range g.1.key.base.numWords).filter fun x => !g.1.ins.contains x := by
    rw [← hF]; rfl
  conv => rhs; rw [hfr]
  congr 1
  apply List.filter_congr
  intro i hi
  have hmem := posOf_isSome i fr
  cases hp : posOf i fr with
  | none =>
    rw [hp, hfr] at hmem
    simp only [Option.isSome_none, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hmem
    simp only [Function.comp, affineRef, hp]
    by_cases hin : i ∈ g.1.ins
    · simp [hin]
    · simp [hin, List.mem_range.1 hi] at hmem
  | some r =>
    rw [hp, hfr] at hmem
    simp only [Option.isSome_some, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hmem
    simp only [Function.comp, affineRef, hp]
    by_cases hin : i ∈ g.1.ins
    · simp [hin] at hmem
    · simp [hin]

theorem sum_flatMap {α β : Type} (f : α → List β) (g : β → Nat) : ∀ (l : List α),
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap f g l]
    rfl

theorem rowsTerms_append (a b : List SlabAndRow) :
    rowsTerms (a ++ b) = rowsTerms a + rowsTerms b := by
  simp [rowsTerms]

theorem rowsTerms_ren (ρ : Nat → Nat) (rs : List SlabAndRow) :
    rowsTerms (rs.map (renRow ρ)) = rowsTerms rs := by
  simp [rowsTerms, Function.comp_def, rowTerms_ren]

theorem sum_one_map {α : Type} (l : List α) : (l.map fun _ => (1 : Nat)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem sum_ones (n : Nat) : ((List.range n).map fun _ => (1 : Nat)).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; rfl

theorem rowsTerms_pool (pool : List Word) : rowsTerms (poolRows pool) = pool.length := by
  simp [rowsTerms, poolRows, Function.comp_def, rowTerms_eqConst]
  exact sum_ones _

/-- **What the closed form evaluates for a plan's key**, for every plan with a key. Its terms: the
terms of each template's rows that read only its slot, once per group (one group per distinct
template, `SlabPlan.parts_groups`); one term per constant of the pool; and per instance the terms
of its template's rows that read an input port, one term per pin, and the projection terms of its
template's multiplication rows. Its strided instance sums: one per slot word of each template
that has rows reading only its slot. -/
theorem planKey_evalCount {T : Type} {lib : T → Option Tmpl} {insts : List (Inst T)} {lay : Layout}
    {L : List (Tmpl × List Nat × Nat)} {ss : List SlabPlan.Slot} (h : planParts lib insts lay = some (L, ss)) :
    (keyOf lay (constPool insts) L ss).base.wordSys.evalTerms =
      (L.map fun g => rowsTerms g.1.pureRows).sum + (constPool insts).length +
        (ss.map fun s => rowsTerms s.tm.portRows + s.rows.length + mulProj s.tm).sum ∧
    (keyOf lay (constPool insts) L ss).base.wordSys.evalSums =
      ((L.filter fun g => !g.1.pureRows.isEmpty).map fun g => g.1.free.length).sum := by
  have P := parts_ok h
  obtain ⟨_, hne⟩ := parts_groups h
  have hpins : ∀ s ∈ ss, rowsTerms s.rows = s.rows.length := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨_, hsl, -⟩ := placeOne_spec (P.placed k (P.len ▸ hk) hk)
    have hr : ss[k].rows = (insts[k]'(P.len ▸ hk)).pins.map
        (fun pn => eqConst (ss[k].outs.getD pn.1 0) pn.2) := by rw [hsl]; rfl
    rw [hr]
    simp only [rowsTerms, List.map_map, Function.comp_def, rowTerms_eqConst, List.length_map]
    exact sum_one_map _
  have hreads : (keyOf lay (constPool insts) L ss).base.allShoutReads = [] := by
    simp [keyOf, SlabCircuit.allShoutReads, UniformRowBlock.unrollReads, groupBlock]
    intro _ _ _ _ _ he _ _
    subst he
    rfl
  have hblocks : ∀ (c : Block → Nat),
      ((keyOf lay (constPool insts) L ss).base.wordSys.blocks.map fun B =>
        if B.count = 0 ∨ B.rows = [] then 0 else c B).sum =
      ((L.filter fun g => (groupBlock lay g).count != 0 && !(groupBlock lay g).templateAndRows.isEmpty).map
        fun g => c (blockOf (groupBlock lay g))).sum := by
    intro c
    simp only [SlabCircuit.wordSys, keyOf, List.map_map, List.filter_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g hg
    obtain ⟨_, hp⟩ := List.mem_filter.1 hg
    simp only [Function.comp, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hp
    simp [blockOf, hp.1, hp.2]
  have hkeep : ∀ g ∈ L, ((groupBlock lay g).count != 0 && !(groupBlock lay g).templateAndRows.isEmpty) =
      !g.1.pureRows.isEmpty := by
    intro g hg
    have : g.2.1.length ≠ 0 := by simpa using hne g hg
    simp [groupBlock, this]
  have hA : rowsTerms (keyOf lay (constPool insts) L ss).base.andRows = (constPool insts).length +
      (ss.map fun s => rowsTerms s.tm.portRows + s.rows.length).sum := by
    simp only [keyOf]
    rw [rowsTerms_append, rowsTerms_pool]
    congr 1
    unfold rowsTerms
    rw [sum_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    rw [← rowsTerms, rowsTerms_append, rowsTerms_ren, hpins s hs]
    rfl
  have hM : (((keyOf lay (constPool insts) L ss).base.mulRows.flatMap
      fun m => [m.lhs, m.rhs, m.lo, m.hi]).map projCost).sum = (ss.map fun s => mulProj s.tm).sum := by
    simp only [keyOf]
    rw [sum_flatMap, sum_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    unfold mulProj
    rw [sum_flatMap, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    simp [renMul, projCost_ren]
  have hsplit : ∀ (l : List SlabPlan.Slot),
      (l.map fun s => rowsTerms s.tm.portRows + s.rows.length + mulProj s.tm).sum =
        (l.map fun s => rowsTerms s.tm.portRows + s.rows.length).sum +
          (l.map fun s => mulProj s.tm).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  constructor
  · unfold WordSys.evalTerms kindTerms
    rw [placed_sum _ _ _ (fun he => by rw [he]; rfl), hblocks]
    rw [filter_sum _ _ _ (fun g hg hq => by
      rw [hkeep g hg] at hq
      simp only [Bool.not_eq_false', List.isEmpty_iff] at hq
      simp [blockOf, blockTerms, groupBlock, hq])]
    have hB : (L.map fun g => blockTerms (blockOf (groupBlock lay g))) =
        L.map fun g => rowsTerms g.1.pureRows := by
      apply List.map_congr_left
      intro g _
      simp [blockTerms, blockOf, groupBlock, rowsTerms, Function.comp_def, nTerms_rowOf]
    have hF : ((keyOf lay (constPool insts) L ss).base.wordSys.flat.map rowN).sum =
        rowsTerms (keyOf lay (constPool insts) L ss).base.andRows +
          (((keyOf lay (constPool insts) L ss).base.mulRows.flatMap
            fun m => [m.lhs, m.rhs, m.lo, m.hi]).map projCost).sum := by
      simp only [SlabCircuit.wordSys, hreads, List.flatMap_nil, List.append_nil, List.map_append,
        List.sum_append, fold_cost, List.map_nil, List.sum_nil, Nat.zero_add]
      simp [rowsTerms, Function.comp_def, nTerms_rowOf]
    rw [hB, hF, hA, hM, hsplit]
    omega
  · unfold WordSys.evalSums kindSums
    rw [placed_sum _ _ _ (fun _ => rfl), hblocks, Nat.zero_add, List.filter_congr hkeep]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g _
    exact groupBlock_sums lay g

end Count

/-! ## A template with a row that reads only its slot

`step` has words `0` (input), `1` (output) and `2` (its own): `w₂ = w₀ ^^^ 5` reads the input,
`w₁ = w₂ ^^^ 3` reads only the slot. Three chained instances: the second row is one uniform block
of three instances, the first is written per instance. -/

namespace Example

def step : Tmpl :=
  ⟨⟨{ numWords := 3, pubIoWords := [0, 1],
      andRows := [SlabAndRow.eqLin (SlabLin.word 2) ((SlabLin.word 0).xor (SlabLin.const 5)),
        SlabAndRow.eqLin (SlabLin.word 1) ((SlabLin.word 2).xor (SlabLin.const 3))] }, []⟩, 1⟩

def lib : Unit → Option Tmpl := fun _ => some step

def insts : List (Inst Unit) :=
  [⟨(), [.const 7], []⟩, ⟨(), [.out 0 0], []⟩, ⟨(), [.out 1 0], []⟩]

/-- One block (three instances of the slot-only row), and four flat rows (the pool's and three
input-reading rows). -/
example : (planKey lib insts).map (fun K => (K.base.blocks.map (·.count), K.base.andRows.length)) =
    some ([3], 4) := by decide

/-- The counts `planKey_evalCount` gives for this plan: the closed form reads `1 + 3 · 2` flat
terms and the block's `2` template terms once, `9`, and takes one strided sum per slot word, `2`. -/
example : (planParts lib insts).map (fun p =>
    ((p.1.map fun g => rowsTerms g.1.pureRows).sum + (constPool insts).length +
      (p.2.map fun s => rowsTerms s.tm.portRows + s.rows.length + mulProj s.tm).sum,
     ((p.1.filter fun g => !g.1.pureRows.isEmpty).map fun g => g.1.free.length).sum)) =
    some (9, 2) := by decide

/-- Under `Layout.pow2` the slot of two words keeps stride 2 and the group starts at word 2, the
first multiple of 2 after the pool's one word: eight words, against seven laid out exactly. -/
example : (planKey lib insts .pow2).map (fun K => (K.base.numWords, K.base.blocks.map (·.refs))) =
    some (8, [[.index, .affine 2 2, .affine 3 2]]) := by decide
example : (planKey lib insts).map (fun K => (K.base.numWords, K.base.blocks.map (·.refs))) =
    some (7, [[.index, .affine 1 2, .affine 2 2]]) := by decide

end Example

end Dsig.Compiler.SlabPlanWeight

#assert_std_axioms Dsig.Compiler.SlabPlanWeight.wordEval_eq Dsig.Compiler.SlabPlanWeight.planEval_hw
  Dsig.Compiler.SlabPlanWeight.splitLin_evalTerms Dsig.Compiler.SlabPlanWeight.splitLin_evalSums
  Dsig.Compiler.SlabPlanWeight.plan_received_words Dsig.Compiler.SlabPlanWeight.placed_sum
  Dsig.Compiler.SlabPlanWeight.planKey_evalCount
