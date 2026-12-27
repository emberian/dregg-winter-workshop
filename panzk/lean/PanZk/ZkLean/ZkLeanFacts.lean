import PanZk.ZkLean.ZkLeanCiteSem
import PanZk.ZkLean.ZkLeanRegionsNat
import PanZk.ZkLean.ZkLeanKernelRefine

/-!
# `PanZk.ZkLean.ZkLeanFacts`: every fact record of a run denotes

`CalleesOk` is what a rule row assumes of the calls it made. Over a run with certified tables its
fields about entries and universe lists hold outright (`entries_ok`). Its field about premises is the
induction: `R_13` only returns a derived record of strictly smaller rank, so the
derived records are a ranked table (`facts_ranked`), whichever region derived a record and whether it was
cited from the cut table or proved in place, and `facts_sound` is `rankedTable_sound` of that table.

Two classes carry more than their denotation while they travel: a context record is a context of the
table only at its own handle, and a schema is named by its handle. `FactInv` keeps what is true of the
record alone, and `denotes_of_premise` turns it into the denotation at the handle that `R_13` checked.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

section Decoded
variable (mem : Heap) (b : BitVec 64)

/-- The level table as one table of entries. -/
def entryAt (i : Nat) : LEntry :=
  if lvlTag' mem b i = 5 ∨ lvlTag' mem b i = 6 then .lst (lvlsAt mem b i) else .lvl (lvlAt mem b i)

/-- The cut record at a handle. -/
abbrev cutAt (i : Nat) : Hash256 := cutRec mem b (BitVec.ofNat 64 i)

end Decoded

section Facts
variable {H : Sponge64} {Q : Block64 → Prop} {env : Env} {entries : List EnvEntry} {mem : Heap} {b : BitVec 64}

theorem entryAt_lvl {i : Nat} (h : lvlTag' mem b i < 5) : entryAt mem b i = .lvl (lvlAt mem b i) := by
  unfold entryAt; rw [ite_eq_right]; omega

theorem entryAt_lst {i : Nat} (h : lvlTag' mem b i = 5 ∨ lvlTag' mem b i = 6) : entryAt mem b i = .lst (lvlsAt mem b i) := by
  unfold entryAt; rw [ite_eq_left h]

/-- Every level slot denotes, in the form the rule rows use. -/
theorem lvlEntry_ok (F : RunFacts H Q env entries mem b) {i p : BitVec 64} (hi : i.toNat < nLvl mem b)
    (hp : p = lvlPtr mem b i) : LvlEntryDenotes (entryAt mem b) mem i.toNat p := by
  subst hp
  have hrow := F.lvls i.toNat hi
  have hsnd := lvlTable_sound F.lvls i.toNat hi
  rw [bv64_ofNat_toNat] at hrow hsnd
  have no : ∀ {t t' : BitVec 64}, (readHash4 mem (lvlPtr mem b i)).1 &&& 0xFF#64 = t →
      entTag (readHash4 mem (lvlPtr mem b i)) = t' → t = t' := fun h h' => h.symm.trans h'
  have tagEq : ∀ t : BitVec 64, (readHash4 mem (lvlPtr mem b i)).1 &&& 0xFF#64 = t → lvlTag' mem b i.toNat = t.toNat := by
    intro t ht; simp only [lvlTag', bv64_ofNat_toNat]; exact congrArg BitVec.toNat ht
  have c1Eq : lvlC1 mem b i.toNat = (entK1 (readHash4 mem (lvlPtr mem b i))).toNat := by simp only [lvlC1, bv64_ofNat_toNat]
  have c2Eq : lvlC2 mem b i.toNat = (entK2 (readHash4 mem (lvlPtr mem b i))).toNat := by simp only [lvlC2, bv64_ofNat_toNat]
  have closed : entBit8 (readHash4 mem (lvlPtr mem b i)) = 0#64 → ∀ u, entryAt mem b i.toNat = .lvl u →
      u.params = [] ∧ ∀ σ, Level.eval σ u = (lvlVal (readHash4 mem (lvlPtr mem b i))).toNat := by
    intro h0 u hu
    by_cases ht : lvlTag' mem b i.toNat = 5 ∨ lvlTag' mem b i.toNat = 6
    · rw [entryAt_lst ht] at hu; cases hu
    · have h5 : lvlTag' mem b i.toNat < 5 := by
        cases hrow with
        | zero tag => rw [tagEq _ tag]; decide
        | succ _ tag => rw [tagEq _ tag]; decide
        | bin im _ _ tag => rw [tagEq _ tag]; cases im <;> decide
        | param tag => rw [tagEq _ tag]; decide
        | nil tag => exact absurd (Or.inl (tagEq _ tag)) ht
        | cons _ _ tag => exact absurd (Or.inr (tagEq _ tag)) ht
      rw [entryAt_lvl h5] at hu
      cases hu
      exact (hsnd.1 h5).closed h0
  have child : ∀ {c q : BitVec 64}, (c.toNat < nLvl mem b ∧ q = lvlPtr mem b c) → (recTag mem q).toNat < 5 →
      entryAt mem b c.toNat = .lvl (lvlAt mem b c.toNat) := by
    intro c q hq h5
    refine entryAt_lvl ?_
    simp only [lvlTag', bv64_ofNat_toNat, ← hq.2]; exact h5
  cases hrow with
  | zero tag =>
    have ht := tagEq _ tag
    refine ⟨fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, closed⟩
    · rw [entryAt_lvl (by rw [ht]; decide), lvlAt_zero ht]
    all_goals exact fun h => absurd (no tag h) (by decide)
  | succ p tag lt op lvl =>
    have ht := tagEq _ tag
    refine ⟨?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, closed⟩
    · exact fun h => absurd (no tag h) (by decide)
    · refine ⟨_, child op lvl, ?_⟩
      rw [entryAt_lvl (by rw [ht]; decide), lvlAt_succ ht (by rw [c1Eq]; exact lt), c1Eq]
    all_goals exact fun h => absurd (no tag h) (by decide)
  | bin im p q tag lt₁ lt₂ op₁ op₂ lvl₁ lvl₂ =>
    have ht := tagEq _ tag
    cases im
    · refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, closed⟩
      · exact fun h => absurd (no tag h) (by decide)
      · exact fun h => absurd (no tag h) (by decide)
      · refine ⟨_, _, child op₁ lvl₁, child op₂ lvl₂, ?_⟩
        rw [entryAt_lvl (by rw [ht]; decide), lvlAt_max ht (by rw [c1Eq]; exact lt₁) (by rw [c2Eq]; exact lt₂), c1Eq, c2Eq]
      all_goals exact fun h => absurd (no tag h) (by decide)
    · refine ⟨?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, closed⟩
      · exact fun h => absurd (no tag h) (by decide)
      · exact fun h => absurd (no tag h) (by decide)
      · exact fun h => absurd (no tag h) (by decide)
      · refine ⟨_, _, child op₁ lvl₁, child op₂ lvl₂, ?_⟩
        rw [entryAt_lvl (by rw [ht]; decide), lvlAt_imax ht (by rw [c1Eq]; exact lt₁) (by rw [c2Eq]; exact lt₂), c1Eq, c2Eq]
      all_goals exact fun h => absurd (no tag h) (by decide)
  | param tag =>
    have ht := tagEq _ tag
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, closed⟩
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · rw [entryAt_lvl (by rw [ht]; decide), lvlAt_param ht, c1Eq]
    all_goals exact fun h => absurd (no tag h) (by decide)
  | nil tag =>
    have ht := tagEq _ tag
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, closed⟩
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · exact fun h => absurd (no tag h) (by decide)
    · rw [entryAt_lst (Or.inl ht), lvlsAt_nil ht]
    · exact fun h => absurd (no tag h) (by decide)
  | cons p q tag lt₁ lt₂ op₁ op₂ lvl₁ lst₂ =>
    have ht := tagEq _ tag
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, closed⟩
    iterate 6 exact fun h => absurd (no tag h) (by decide)
    refine ⟨_, lvlsAt mem b (entK2 (readHash4 mem (lvlPtr mem b i))).toNat, child op₁ lvl₁, ?_, ?_⟩
    · refine entryAt_lst ?_
      simp only [lvlTag', bv64_ofNat_toNat, ← op₂.2]
      rcases lst₂ with h | h <;> rw [h] <;> decide
    · rw [entryAt_lst (Or.inr ht), lvlsAt_cons ht (by rw [c2Eq]; exact lt₂), c1Eq, c2Eq]

/-- Every expression slot denotes, in the form the rule rows use. -/
theorem exprEntry_ok (F : RunFacts H Q env entries mem b) {i p : BitVec 64} (hi : i.toNat < nExpr mem b)
    (hp : p = exprPtr mem b i) :
    ExprEntryDenotes H Q (entryAt mem b) (exprOf entries mem b) mem i.toNat p := by
  subst hp
  have hd := exprTable_sound F.envLeaf F.lvls F.exprs i.toNat hi
  obtain ⟨hch, hc3, hc9⟩ := exprTable_children F.exprs hi
  have hD : exprD mem b i.toNat = readHash4 mem (exprPtr mem b i) := by simp only [exprD, bv64_ofNat_toNat]
  rw [bv64_ofNat_toNat] at hd
  have tg : ∀ {t : BitVec 64}, entTag (readHash4 mem (exprPtr mem b i)) = t → exprT mem b i.toNat = t.toNat := by
    intro t ht; simp only [exprT, hD]; exact congrArg BitVec.toNat ht
  refine ⟨hd.hash, hd.rng, hd.fvb, hd.fv, hd.lp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [exprOf, exprAt_bvar (tg h), hD]
  · intro h; rw [exprOf, exprAt_fvar (tg h), hD]
  · intro h
    refine ⟨_, ?_, by rw [exprOf, exprAt_sort (tg h)]⟩
    -- the level handle of a sort row opens to a level
    have : lvlTag' mem b (exprX mem b i.toNat) < 5 := by
      have ht := tg h
      have no : ∀ t : BitVec 64, eTag (exprD mem b i.toNat).1 = t → t.toNat = 2 := fun _ h => (congrArg BitVec.toNat h).symm.trans ht
      cases F.exprs i.toNat hi with
      | sort p tag op lvl => simp only [lvlTag', exprX, bv64_ofNat_toNat, ← op.2]; exact lvl
      | bvar tag => exact absurd (no _ tag) (by decide)
      | fvar tag => exact absurd (no _ tag) (by decide)
      | const _ tag => exact absurd (no _ tag) (by decide)
      | lit tag => exact absurd (no _ tag) (by decide)
      | closedLeaf tag => exact absurd (no _ tag) (by decide)
      | app _ _ tag => exact absurd (no _ tag) (by decide)
      | binder pi _ _ tag => exact absurd (no _ tag) (by cases pi <;> decide)
      | letE _ _ _ tag => exact absurd (no _ tag) (by decide)
      | proj _ tag => exact absurd (no _ tag) (by decide)
    have he := entryAt_lvl this
    simp only [exprX, hD] at he ⊢
    exact he
  · intro h
    refine ⟨_, ?_, by rw [exprOf, exprAt_const (tg h), hD]⟩
    have hl := constRow_list F hi (tg h)
    have : lvlTag' mem b (exprX mem b i.toNat) = 5 ∨ lvlTag' mem b (exprX mem b i.toNat) = 6 := by
      simp only [lvlTag', exprX, bv64_ofNat_toNat]
      rcases hl with hl | hl <;> rw [hl] <;> decide
    have he := entryAt_lst this
    simp only [exprX, hD] at he ⊢
    exact he
  · intro h
    obtain ⟨c1, c2⟩ := hch (Or.inl (tg h))
    rw [exprOf, exprAt_app (tg h) c1 c2]; simp only [exprC1, exprC2, hD]
  · intro h
    obtain ⟨c1, c2⟩ := hch (Or.inr (Or.inl (tg h)))
    rw [exprOf, exprAt_lam (tg h) c1 c2]; simp only [exprC1, exprC2, hD]
  · intro h
    obtain ⟨c1, c2⟩ := hch (Or.inr (Or.inr (Or.inl (tg h))))
    rw [exprOf, exprAt_forallE (tg h) c1 c2]; simp only [exprC1, exprC2, hD]
  · intro h
    obtain ⟨c1, c2⟩ := hch (Or.inr (Or.inr (Or.inr (tg h))))
    rw [exprOf, exprAt_letE (tg h) c1 c2 (hc3 (tg h))]; simp only [exprC1, exprC2, exprC3, hD]
  · intro h; rw [exprOf, exprAt_lit (tg h), hD]
  · intro h
    rw [exprOf, exprAt_proj (tg h) (hc9 (tg h))]; simp only [exprC1, exprX, hD]

/-! ## The invariant of a fact record -/

/-- The handle of the empty context is outside the cut table, so it names the empty context. -/
theorem ctxAt_empty (E : Nat → Expr) : ctxAt E mem b emptyCtxSentinel.toNat = [] := by
  rw [ctxAt, ite_eq_right]
  have : nCut mem b < 65536 := cnt16_lt _
  have hs : emptyCtxSentinel.toNat = 4294967295 := by decide
  rw [hs]; omega

/-- The import variables sit behind the local declarations. A citation must open the
hash of the type at its own variable. -/
structure Imports (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (b : BitVec 64) (Δ : LCtx) : Prop where
  high : ∀ d ∈ Δ, importFVarBase.toNat ≤ d.id
  lookup : ∀ (slot schema : BitVec 64) (h : Hash256) (A : Expr),
    PortLeaf H Q (Ran H Q mem) mem b (domDrgLinkB, 1#64 ||| slot <<< 1, schema, h.1, h.2.1, h.2.2.1, h.2.2.2, 0#64) →
    HashOf H Q A h → Δ.find? (importFVarBase + slot).toNat = some (.cdecl (importFVarBase + slot).toNat A)

variable {Δ : LCtx}

/-- The denotation of a record over the run's tables. -/
abbrev Denotes (Δ : LCtx) (env : Env) (entries : List EnvEntry) (mem : Heap) (b : BitVec 64) (r : Hash256) : Prop :=
  FactRecDenotes ⟨env, []⟩ (fun i => ctxAt (exprOf entries mem b) mem b i ++ Δ) (exprOf entries mem b) (cutAt mem b) r

/-- What is true of a derived record wherever it is. -/
structure FactInv (Δ : LCtx) (env : Env) (entries : List EnvEntry) (mem : Heap) (b : BitVec 64) (r : Hash256) : Prop where
  ctx : factCls r = 2#64 → CtxOk (exprOf entries mem b) mem b r
  schema : factCls r = 6#64 → SchemaDenotes ⟨env, []⟩ (exprOf entries mem b) r
  other : factCls r ≠ 2#64 → factCls r ≠ 6#64 → Denotes Δ env entries mem b r

/-- **A premise denotes**: `R_13` returns a context or a schema only from the slot its handle names. -/
theorem denotes_of_premise (imp : Imports H Q mem b Δ) {r : Hash256} (hi : FactInv Δ env entries mem b r)
    (hc : factCls r = 2#64 → (factC r).toNat < nCut mem b ∧ cutRec mem b (factC r) = r)
    (hs : factCls r = 6#64 → cutRec mem b (factG r) = r) : Denotes Δ env entries mem b r := by
  by_cases h2 : factCls r = 2#64
  · have hp : CtxPrem (exprOf entries mem b) mem b r := ⟨h2, (hc h2).1, (hc h2).2, hi.ctx h2⟩
    constructor <;> intro h' <;> first | exact absurd (h2.symm.trans h') (by decide) | skip
    have fresh (hn : factN3 r ≠ 0#64) :
        LCtx.fresh (ctxAt (exprOf entries mem b) mem b (factG r).toNat ++ Δ) (factLo r).toNat = true := by
      rw [LCtx.fresh, List.all_append, Bool.and_eq_true]
      refine ⟨(hp.ok.parent hn).2.2, List.all_eq_true.mpr fun d hd => ?_⟩
      exact bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (hp.ok.localId hn) (imp.high d hd)))
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [hp.at, ctxOf_nil h0, ctxAt_empty]
    · have hn : factN3 r ≠ 0#64 := by rw [h1]; decide
      refine ⟨fresh hn, ?_⟩
      rw [hp.at, ctxOf_cons h2 hn hp.ok, List.cons_append, ctxDeclOf, ite_eq_right (by rw [h1]; decide)]
    · have hn : factN3 r ≠ 0#64 := by rw [h1]; decide
      refine ⟨fresh hn, ?_⟩
      rw [hp.at, ctxOf_cons h2 hn hp.ok, List.cons_append, ctxDeclOf, ite_eq_left h1]
  · by_cases h6 : factCls r = 6#64
    · constructor <;> intro h' <;> first | exact absurd (h6.symm.trans h') (by decide) | skip
      refine ⟨?_, hi.schema h6⟩
      show cutRec mem b (BitVec.ofNat 64 (factG r).toNat) = r
      rw [bv64_ofNat_toNat]; exact hs h6
    · exact hi.other h2 h6

/-! ## The rule regions -/

/-- The classes of the records the rule regions return: an equation, a typing, an operation or a walk. -/
def RuleCls (r : Hash256) : Prop := factCls r = 0#64 ∨ factCls r = 1#64 ∨ factCls r = 4#64 ∨ factCls r = 5#64

theorem RuleCls.ne {r : Hash256} (h : RuleCls r) : factCls r ≠ 2#64 ∧ factCls r ≠ 6#64 := by
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- Finds the class equation among a row's checks. -/
local syntax "row_cls" ident : tactic
local macro_rules
  | `(tactic| row_cls $h:ident) => `(tactic|
      first
      | exact Or.inl (And.left $h)
      | exact Or.inr (Or.inl (And.left $h))
      | exact Or.inr (Or.inr (Or.inl (And.left $h)))
      | exact Or.inr (Or.inr (Or.inr (And.left $h)))
      | (obtain ⟨_, $h:ident⟩ := $h; row_cls $h))

/-- A word is the numeral its value is. -/
theorem bv_of_toNat_eq {x : BitVec 64} {k : Nat} (h : x.toNat = k) : x = BitVec.ofNat 64 k := by
  rw [← h]; exact (bv64_ofNat_toNat x).symm

theorem eqStruct_cls {CallOk : SRec → Prop} {adv ret : BitVec 64} (h : ValidEqStructStep mem adv b ret CallOk) :
    RuleCls (readHash4 mem ret) := by
  obtain ⟨hle, hret, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [hret]
  match hs : ((mem adv).1 &&& 0xFF#64).toNat with
  | 0 => have h := h0 (bv_of_toNat_eq hs); row_cls h
  | 1 => have h := h1 (bv_of_toNat_eq hs); row_cls h
  | 2 => have h := h2 (bv_of_toNat_eq hs); row_cls h
  | 3 => have h := h3 (bv_of_toNat_eq hs); row_cls h
  | 4 => have h := h4 (bv_of_toNat_eq hs); row_cls h
  | 5 => have h := h5 (bv_of_toNat_eq hs); row_cls h
  | 6 => have h := h6 (bv_of_toNat_eq hs); row_cls h
  | 7 => have h := h7 (bv_of_toNat_eq hs); row_cls h
  | 8 => have h := h8 (bv_of_toNat_eq hs); row_cls h
  | n + 9 => rw [hs] at hle; omega

theorem structural_cls {CallOk : SRec → Prop} {adv ret : BitVec 64} (h : ValidStructuralStep mem adv b ret CallOk) :
    RuleCls (readHash4 mem ret) := by
  obtain ⟨⟨hle, hne⟩, hret, h0, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [hret]
  match hs : ((mem adv).1 &&& 0xFF#64).toNat with
  | 0 => have h := h0 (bv_of_toNat_eq hs); row_cls h
  | 1 => exact absurd (bv_of_toNat_eq hs) hne
  | 2 => have h := h2 (bv_of_toNat_eq hs); row_cls h
  | 3 => have h := h3 (bv_of_toNat_eq hs); row_cls h
  | 4 => have h := h4 (bv_of_toNat_eq hs); row_cls h
  | 5 => have h := h5 (bv_of_toNat_eq hs); row_cls h
  | 6 => have h := h6 (bv_of_toNat_eq hs); row_cls h
  | 7 => have h := h7 (bv_of_toNat_eq hs); row_cls h
  | 8 => have h := h8 (bv_of_toNat_eq hs); row_cls h
  | 9 => have h := h9 (bv_of_toNat_eq hs); row_cls h
  | 10 => have h := h10 (bv_of_toNat_eq hs); row_cls h
  | n + 11 => rw [hs] at hle; omega

theorem bindIota_cls {CallOk : SRec → Prop} {adv ret : BitVec 64} (h : ValidBindIotaStep mem adv b ret CallOk) :
    RuleCls (readHash4 mem ret) := by
  obtain ⟨hle, hret, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rw [hret]
  match hs : ((mem adv).1 &&& 0xFF#64).toNat with
  | 0 => have h := h0 (bv_of_toNat_eq hs); row_cls h
  | 1 => have h := h1 (bv_of_toNat_eq hs); row_cls h
  | 2 => have h := h2 (bv_of_toNat_eq hs); row_cls h
  | 3 => have h := h3 (bv_of_toNat_eq hs); row_cls h
  | 4 => have h := h4 (bv_of_toNat_eq hs); row_cls h
  | 5 => have h := h5 (bv_of_toNat_eq hs); row_cls h
  | 6 => have h := h6 (bv_of_toNat_eq hs); row_cls h
  | 7 => have h := h7 (bv_of_toNat_eq hs); row_cls h
  | 8 => have h := h8 (bv_of_toNat_eq hs); row_cls h
  | 9 => have h := h9 (bv_of_toNat_eq hs); row_cls h
  | 10 => have h := h10 (bv_of_toNat_eq hs); row_cls h
  | 11 => have h := h11 (bv_of_toNat_eq hs); row_cls h
  | 12 => have h := h12 (bv_of_toNat_eq hs); row_cls h
  | n + 13 => rw [hs] at hle; omega

/-- **The rule regions preserve the judgment over a run**: a call of `R_9`, `R_10` or `R_11` whose callees
are as `CalleesOk` says returns a denoting record, never a context or a schema. -/
theorem ruleRow_ok (F : RunFacts H Q env entries mem b) {reg adv ret : BitVec 64}
    (hreg : reg = 9#64 ∨ reg = 10#64 ∨ reg = 11#64) (h : Called (Ran H Q mem) reg adv b ret)
    (hc : CalleesOk H Q ⟨env, []⟩ (entryAt mem b) (fun i => ctxAt (exprOf entries mem b) mem b i ++ Δ) (exprOf entries mem b)
      (cutAt mem b) mem (Ran H Q mem) b (factRank (readHash4 mem ret))) :
    factCls (readHash4 mem ret) ≠ 2#64 ∧ factCls (readHash4 mem ret) ≠ 6#64 ∧ Denotes Δ env entries mem b (readHash4 mem ret) := by
  -- what every one of the three contracts gives: the class, the rank, and the refinement at that rank
  let Spec : BitVec 64 → BitVec 64 → BitVec 64 → Prop := fun adv b ret =>
    RuleCls (readHash4 mem ret) ∧ factRank (readHash4 mem ret) = (mem adv).2 >>> 32 ∧
      ∀ (T : TCtx) (L : Nat → LEntry) (G : Nat → LCtx) (E : Nat → Expr) (S : Nat → Hash256),
        CalleesOk H Q T L G E S mem (Ran H Q mem) b ((mem adv).2 >>> 32) →
          FactRecDenotes T G E S (readHash4 mem ret)
  have hS : Spec adv b ret := by
    rcases hreg with rfl | rfl | rfl
    · exact ran_region (k := 9) rfl (by decide) (Spec := Spec) (fun adv b f rs hok hlog => by
        have hv := zlCheckEqStructSrc_eval_sound mem _ _ adv b f rs hok hlog
        exact ⟨eqStruct_cls hv, by rw [hv.2.1], fun T L G E S hc =>
          zlCheckEqStructSrc_refines_kernel H Q T L G E S mem _ _ adv b f rs hc hok hlog⟩) h
    · exact ran_region (k := 10) rfl (by decide) (Spec := Spec) (fun adv b f rs hok hlog => by
        have hv := zlCheckStructuralSrc_eval_sound mem _ _ adv b f rs hok hlog
        exact ⟨structural_cls hv, by rw [hv.2.1], fun T L G E S hc =>
          zlCheckCongSubstAppSrc_refines_kernel H Q T L G E S mem _ _ adv b f rs F.inj hc hok hlog⟩) h
    · exact ran_region (k := 11) rfl (by decide) (Spec := Spec) (fun adv b f rs hok hlog => by
        have hv := zlCheckDefeqSrc_eval_sound mem _ _ adv b f rs hok hlog
        exact ⟨bindIota_cls hv, by rw [hv.2.1], fun T L G E S hc =>
          zlCheckBindIotaSrc_refines_kernel H Q T L G E S mem _ _ adv b f rs hc hok hlog⟩) h
  obtain ⟨hcls, hrank, hden⟩ := hS
  rw [hrank] at hc
  exact ⟨hcls.ne.1, hcls.ne.2, hden _ _ _ _ _ hc⟩

/-- The arities of a schema record, as `SchemaDenotes` reads them. -/
theorem sch_fields (w : BitVec 64) : lo32 w &&& 0xFFFF#64 = w &&& 0xFFFF#64 ∧ lo32 w >>> 16 = (w >>> 16) &&& 0xFFFF#64 ∧
    hi32 w &&& 0xFFFF#64 = (w >>> 32) &&& 0xFFFF#64 ∧ hi32 w >>> 16 = w >>> 48 := by
  have hl : (lo32 w).toNat = w.toNat % 2 ^ 32 := by
    show (w &&& 0xFFFFFFFF#64).toNat = _
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hm : ∀ x : BitVec 64, (x &&& 0xFFFF#64).toNat = x.toNat % 2 ^ 16 := fun x => by
    rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hw := w.isLt
  refine ⟨?_, ?_, rfl, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [hm, hm, hl]; omega
  · rw [hm, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, hl, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  · show ((w >>> 32) >>> 16).toNat = _
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- The `Nat` constants a bundle names are the environment's, and its addition and multiplication
compute on literals. -/
def NatOk (env : Env) (mem : Heap) (b : BitVec 64) : Prop :=
  (mem (b + 11#64)).2 ≠ 0#64 → env.natIds =
      some ((mem (mem (b + 11#64)).2).1.toNat, (mem (mem (b + 11#64)).2).2.toNat, (mem ((mem (b + 11#64)).2 + 1#64)).1.toNat) ∧
    NatOpOk env (mem ((mem (b + 11#64)).2 + 1#64)).2.toNat (· + ·) ∧ NatOpOk env (mem ((mem (b + 11#64)).2 + 2#64)).1.toNat (· * ·)

/-- **`R_14` returns a denoting equation.** -/
theorem natRow_ok (F : RunFacts H Q env entries mem b) (hNat : NatOk env mem b) {adv ret : BitVec 64}
    (h : Called (Ran H Q mem) 14#64 adv b ret)
    (hc : CalleesOk H Q ⟨env, []⟩ (entryAt mem b) (fun i => ctxAt (exprOf entries mem b) mem b i ++ Δ) (exprOf entries mem b)
      (cutAt mem b) mem (Ran H Q mem) b (factRank (readHash4 mem ret))) :
    factCls (readHash4 mem ret) = 0#64 ∧ Denotes Δ env entries mem b (readHash4 mem ret) := by
  obtain ⟨hret, hrow⟩ := ran_region (k := 14) rfl (by decide)
    (Spec := fun adv b ret => readHash4 mem ret = natFact mem adv ∧ NatRow (Ran H Q mem) mem adv b)
    (zlCheckNatMulSrc_row mem _ _) h
  rw [hret] at hc ⊢
  refine ⟨hrow.cls, .ofConv hrow.cls fun hctx => ?_⟩
  obtain ⟨p, ⟨f1, f2, hp⟩, hty, hg, ha, hC⟩ := hrow.typed
  have ht := (hc.facts _ rfl rfl rfl hp).typing hty (by rw [← hg]; exact hctx)
  dsimp only at ht
  rw [← hg, ← ha, ← hC] at ht
  obtain ⟨hids, hadd, hmul⟩ := hNat hrow.named
  obtain ⟨eL, e1, eF, eU, eA, eB, eR, oL, tL, o1, t1, oF, tF, oU, tU, oA, tA, oB, tB, oR, tR, hop⟩ := hrow.shape
  have ent : ∀ {i p : BitVec 64}, i.toNat < 2 ^ 32 → OpenAt (Ran H Q mem) b i p →
      ExprEntryDenotes H Q (entryAt mem b) (exprOf entries mem b) mem i.toNat p := by
    intro i p hi ho
    obtain ⟨hlt, hp⟩ := (ran_openEntry ho).2.1 (hi32_of_lt hi)
    rw [lo32_of_lt hi] at hlt hp
    exact exprEntry_ok F hlt hp
  obtain ⟨eC, eCU, oC, tC, dCId, oCU, tCU⟩ := hrow.natTy
  obtain ⟨usC, husC, dC⟩ := (ent (hi32_bound _) oC).const tC
  have hnilC : usC = [] := by
    obtain ⟨hlt, hpU⟩ := openLvl (ran_openEntry oCU) (hi32_bound _)
    have := (lvlEntry_ok F hlt hpU).nil tCU
    rw [this] at husC; cases husC; rfl
  subst hnilC
  have dL := (ent (lo32_bound _) oL).app tL
  have d1 := (ent (lo32_bound _) o1).app t1
  obtain ⟨us, hus, dF⟩ := (ent (lo32_bound _) oF).const tF
  have dA := (ent (hi32_bound _) oA).lit tA
  have dB := (ent (hi32_bound _) oB).lit tB
  have dR := (ent (hi32_bound _) oR).lit tR
  have hnil : us = [] := by
    obtain ⟨hlt, hpU⟩ := openLvl (ran_openEntry oU) (hi32_bound _)
    have := (lvlEntry_ok F hlt hpU).nil tU
    rw [this] at hus; cases hus; rfl
  subst hnil
  rw [dL, d1, dF, dA, dB, dC, dCId] at ht ⊢
  rw [dR]
  rcases hop with ⟨hid, hv⟩ | ⟨hid, hv⟩
  · rw [hid] at ht ⊢
    rw [show (entD1 (readHash4 mem eR)).toNat = _ from hv]
    exact hadd _ _ _ _ _ _ hids hctx ht
  · rw [hid] at ht ⊢
    rw [show (entD1 (readHash4 mem eR)).toNat = _ from hv]
    exact hmul _ _ _ _ _ _ hids hctx ht

/-- A row of the rank of `r` may cite `p`: `R_13` returned `p` to a caller of that rank. -/
def Cites (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (b : BitVec 64) (r p : Hash256) : Prop :=
  ∃ spec ret, Called (Ran H Q mem) 13#64 spec (packW b (factRank r)) ret ∧ readHash4 mem ret = p

/-- **What `R_13` returns to a caller of rank `rk`**: a derived record of smaller rank, and a context or a schema only
from the slot its handle names. -/
theorem premise_derived (hb : hi32 b = 0#64)
    (hCuts : ∀ i : BitVec 64, i.toNat < nCut mem b → Derived H Q mem b (cutRec mem b i))
    {spec p rk : BitVec 64} (hlt : rk.toNat < 2 ^ 32) (hc : Called (Ran H Q mem) 13#64 spec (packW b rk) p) :
    (factRank (readHash4 mem p)).toNat < rk.toNat ∧ Derived H Q mem b (readHash4 mem p) ∧
      (factCls (readHash4 mem p) = 2#64 → (factC (readHash4 mem p)).toNat < nCut mem b ∧
        cutRec mem b (factC (readHash4 mem p)) = readHash4 mem p) ∧
      (factCls (readHash4 mem p) = 6#64 → cutRec mem b (factG (readHash4 mem p)) = readHash4 mem p) := by
  have hblt : b.toNat < 2 ^ 32 := by
    have := congrArg BitVec.toNat hb
    change (b >>> 32).toNat = 0 at this
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    omega
  have h := ran_premise hc
  have u1 : lo32 (packW b rk) = b := (pack32_unpack _ _).1.trans (lo32_of_lt hblt)
  have u2 : hi32 (packW b rk) = rk := (pack32_unpack _ _).2.trans (lo32_of_lt hlt)
  unfold PremiseSpec at h
  rw [u1, u2] at h
  obtain ⟨hrank, h⟩ := h
  rcases h with ⟨hreg, hcall, h2, h6⟩ | ⟨hi, hret, _, h2, h6⟩
  · exact ⟨hrank, ⟨_, _, _, hreg, hcall, rfl⟩, fun h => absurd h h2, fun h => absurd h h6⟩
  · have hslot : cutRec mem b ((mem spec).1 >>> 8) = readHash4 mem p := by rw [hret]
    refine ⟨hrank, hslot ▸ hCuts _ hi, fun h => ?_, fun h => ?_⟩
    · rw [h2 h]; exact ⟨hi, hslot⟩
    · rw [h6 h]; exact hslot

/-- **The fact records of a run are a ranked table**: `R_13` returns only smaller ranks, and a derived record is what
`FactInv` says when the records its row may cite are, whichever region derived it. -/
theorem facts_ranked (imp : Imports H Q mem b Δ) (F : RunFacts H Q env entries mem b) (hb : hi32 b = 0#64) (hNat : NatOk env mem b)
    (hCuts : ∀ i : BitVec 64, i.toNat < nCut mem b → Derived H Q mem b (cutRec mem b i)) :
    RankedTableOk (fun r => (factRank r).toNat) (Cites H Q mem b)
      (fun r => Derived H Q mem b r → FactInv Δ env entries mem b r) := by
  intro r
  refine ⟨?_, fun ih hr => ?_⟩
  · rintro _ ⟨spec, ret, hc, rfl⟩
    exact (premise_derived hb hCuts (hi32_bound _) hc).1
  -- a premise of a row of this rank: its rank, its class facts and what `FactInv` says of it
  have prem : ∀ {spec p rk : BitVec 64}, rk = factRank r → Called (Ran H Q mem) 13#64 spec (packW b rk) p →
      (factRank (readHash4 mem p)).toNat < (factRank r).toNat ∧ FactInv Δ env entries mem b (readHash4 mem p) ∧
      (factCls (readHash4 mem p) = 2#64 → (factC (readHash4 mem p)).toNat < nCut mem b ∧
        cutRec mem b (factC (readHash4 mem p)) = readHash4 mem p) ∧
      (factCls (readHash4 mem p) = 6#64 → cutRec mem b (factG (readHash4 mem p)) = readHash4 mem p) := by
    rintro spec p _ rfl hc
    obtain ⟨hlt, hd, hcls⟩ := premise_derived hb hCuts (hi32_bound _) hc
    exact ⟨hlt, ih _ ⟨_, _, hc, rfl⟩ hd, hcls⟩
  obtain ⟨reg, adv, ret, hreg, hcall, rfl⟩ := hr
  rcases hreg with rfl | hreg
  · -- `R_8`
    obtain ⟨hrow, hc⟩ := ran_cite hcall
    have hrk : hi32 (mem adv).2 = factRank (readHash4 mem ret) := (congrArg factRank hrow).symm
    have hP : ∀ {spec p}, PremAt mem (Ran H Q mem) adv b spec p → _ := fun h => prem hrk h
    have hInst : ∀ p, PremAt mem (Ran H Q mem) adv b (mem (adv + 2#64)).2 p → IsOp (readHash4 mem p) 3#64 0#64 →
        InstPremise entries mem b (readHash4 mem p) := by
      intro p hp hop
      obtain ⟨_, hI, hc2, hc6⟩ := hP hp
      exact ((denotes_of_premise imp hI hc2 hc6).op hop.1).inst hop.2.1
    rw [hrow]
    have mk : ∀ {c : BitVec 64}, factCls (rowFact mem adv) = c → c ≠ 2#64 → c ≠ 6#64 →
        Denotes Δ env entries mem b (rowFact mem adv) → FactInv Δ env entries mem b (rowFact mem adv) :=
      fun h h2 h6 d => ⟨fun h' => absurd (h.symm.trans h') h2, fun h' => absurd (h.symm.trans h') h6, fun _ _ => d⟩
    have ctx : factCls (rowFact mem adv) = 2#64 → CtxOk (exprOf entries mem b) mem b (rowFact mem adv) →
        FactInv Δ env entries mem b (rowFact mem adv) :=
      fun h d => ⟨fun _ => d, fun h' => absurd (h.symm.trans h') (by decide), fun h' => absurd h h'⟩
    have ctxPrem : ∀ {spec p}, PremAt mem (Ran H Q mem) adv b spec p → factCls (readHash4 mem p) = 2#64 →
        CtxPrem (exprOf entries mem b) mem b (readHash4 mem p) := by
      intro spec p hp h2
      obtain ⟨_, hI, hc2, _⟩ := hP hp
      exact ⟨h2, (hc2 h2).1, (hc2 h2).2, hI.ctx h2⟩
    have memRow : factCls (rowFact mem adv) = 3#64 → MemSem Δ (exprOf entries mem b) mem b (rowFact mem adv) →
        FactInv Δ env entries mem b (rowFact mem adv) := by
      intro h d
      refine mk h (by decide) (by decide) ?_
      constructor <;> intro h' <;> first | exact d | exact absurd (h.symm.trans h') (by decide)
    cases hc with
    | typing ea el eb rh cls g common leaf =>
      refine mk cls (by decide) (by decide) ?_
      constructor <;> intro h' <;>
        first | exact citeTyping_sem F hInst common leaf | exact absurd (cls.symm.trans h') (by decide)
    | delta ea el eb rh cls own g common leaf =>
      refine mk cls (by decide) (by decide) ?_
      constructor <;> intro h' <;>
        first | exact citeDelta_sem F hInst common own leaf | exact absurd (cls.symm.trans h') (by decide)
    | schema ea el eb ec rh sch cls own common openC ctor schQ schH leaf =>
      refine ⟨fun h' => absurd (cls.symm.trans h') (by decide), fun _ => ?_, fun _ h' => absurd cls h'⟩
      obtain ⟨rn, kn, us, cus, lps, ri, rule, h1, h2, h3, h4, h5, w1, w2, w3, w4, h6⟩ :=
        citeSchema_sem F hInst common own openC ctor schQ schH leaf
      obtain ⟨f1, f2, f3, f4⟩ := sch_fields (rowFact mem adv).2.2.2
      exact ⟨rn, kn, us, cus, lps, ri, rule, h1, h2, h3, h4, h5, (congrArg BitVec.toNat f1).trans w1,
        (congrArg BitVec.toNat f2).trans w2, (congrArg BitVec.toNat f3).trans w3, (congrArg BitVec.toNat f4).trans w4, h6⟩
    | imported ea eb schema slot cls g openA isFVar var openB leaf =>
      obtain ⟨ia, pa⟩ := (ran_openEntry openA).2.1 (hi32_of_lt (lo32_bound _))
      rw [lo32_of_lt (lo32_bound _)] at ia pa
      have eaEq := (exprEntry_ok F ia pa).fvar isFVar
      obtain ⟨_, _, _, db⟩ := F.expr (hi32_bound _) openB
      refine mk cls (by decide) (by decide) (.ofTyping cls fun _ => ?_)
      rw [g, ctxAt_empty, List.nil_append, eaEq]
      change LowTyped _ Δ (.fvar (mem ea).2.toNat) _
      rw [var]
      exact .fvar (imp.lookup slot schema (entHash mem eb) _ leaf db.hash)
    | ctxNil cls n3 bound => exact ctx cls (ctxNil_ok n3)
    | ctxDecl p cls n3 pr pcls g above local' bound =>
      exact ctx cls (ctxDecl_ok cls n3 (ctxPrem pr pcls) (by rw [show factRank (rowFact mem adv) = hi32 (mem adv).2 from rfl, hrk]; exact (hP pr).1)
        g above local' bound)
    | memHere p cls pr pcls g pn3 x kind a b' => exact memRow cls (memHere_ok (ctxPrem pr pcls) g pn3 x kind a b')
    | memThere p q cls pr pcls g pn3 x pr2 qcls qg ab xk =>
      obtain ⟨_, hI, hc2, hc6⟩ := hP pr2
      exact memRow cls (memThere_ok (ctxPrem pr pcls) g pn3 x ((denotes_of_premise imp hI hc2 hc6).mem qcls) qg ab xk)
  · -- `R_9`, `R_10`, `R_11`, `R_14`
    have hcal : CalleesOk H Q ⟨env, []⟩ (entryAt mem b) (fun i => ctxAt (exprOf entries mem b) mem b i ++ Δ) (exprOf entries mem b)
        (cutAt mem b) mem (Ran H Q mem) b (factRank (readHash4 mem ret)) := by
      constructor
      · intro c h1 h2 h3 h4 h5
        have hc := ran_called h4 h2
        rw [h1, h3] at hc
        obtain ⟨hi, hp⟩ := (ran_openEntry hc).2.1 h5
        exact exprEntry_ok F hi hp
      · intro c h1 h2 h3 h4 h5
        have hc := ran_called h4 h2
        rw [h1, h3] at hc
        obtain ⟨hi, hp⟩ := (ran_openEntry hc).2.2 (by rw [show hi32 c.arg0 = 1#64 from h5]; decide)
        exact lvlEntry_ok F hi hp
      · intro c h1 h2 h3 h4
        have hc := ran_called h4 h2
        rw [h1, h3] at hc
        obtain ⟨_, hI, hc2, hc6⟩ := prem rfl hc
        exact denotes_of_premise imp hI hc2 hc6
      · intro c h1 h2 h3 h4 us vs hu hv
        have hc := ran_called h4 h2
        rw [h1, h3] at hc
        have hr := (ran_lvlList F.lvls _ rfl hc).1
        have pick : ∀ {i : Nat} {ls : List Level}, entryAt mem b i = .lst ls → ls = lvlsAt mem b i := by
          intro i ls h
          unfold entryAt at h
          split at h
          · cases h; rfl
          · cases h
        rw [pick hu, pick hv]; exact hr
      · exact fun h => (hNat h).1
    have hrow : factCls (readHash4 mem ret) ≠ 2#64 ∧ factCls (readHash4 mem ret) ≠ 6#64 ∧ Denotes Δ env entries mem b (readHash4 mem ret) := by
      rcases hreg with h | h | h | h
      · exact ruleRow_ok F (Or.inl h) hcall hcal
      · exact ruleRow_ok F (Or.inr (Or.inl h)) hcall hcal
      · exact ruleRow_ok F (Or.inr (Or.inr h)) hcall hcal
      · obtain ⟨h0, hd⟩ := natRow_ok F hNat (h ▸ hcall) hcal
        exact ⟨by rw [h0]; decide, by rw [h0]; decide, hd⟩
    exact ⟨fun h => absurd h hrow.1, fun h => absurd h hrow.2.1, fun _ _ => hrow.2.2⟩

/-- **Every derived fact record of a run is what `FactInv` says**, by induction on its rank. -/
theorem facts_sound (imp : Imports H Q mem b Δ) (F : RunFacts H Q env entries mem b) (hb : hi32 b = 0#64) (hNat : NatOk env mem b)
    (hCuts : ∀ i : BitVec 64, i.toNat < nCut mem b → Derived H Q mem b (cutRec mem b i))
    (r : Hash256) (hr : Derived H Q mem b r) : FactInv Δ env entries mem b r :=
  rankedTable_sound (facts_ranked imp F hb hNat hCuts) r hr

end Facts

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.lvlEntry_ok
  PanZk.ZkLean.SemVmBookSound.exprEntry_ok
  PanZk.ZkLean.SemVmBookSound.facts_ranked
  PanZk.ZkLean.SemVmBookSound.facts_sound
