import PanZk.Zkvm.GigacircuitSparseRamAlgebra
import PanZk.Zkvm.GigacircuitShardOps

/-!
# `PanZk.Zkvm.GigacircuitSparseRam` — Binary `DagPcd` Tree-Cancelled Sparse-Dictionary Mutable RAM Soundness, Negative Teeth, & `SemBook`s

Builds on `PanZk.Zkvm.GigacircuitSparseRamAlgebra` to prove `tree_cancelled_sparse_ram_sound`
and `tooth_stale_read_across_shards_fails_cancellation`, and authors the single-source `SemDsl`
books `gigacircuitSparseRamShardBook` (`gigacircuit_sparse_ram_shard.sembook`) and
`gigacircuitSparseRamMergeBook` (`gigacircuit_sparse_ram_merge.sembook`).
-/

namespace PanZk.Zkvm.GigacircuitSparseRam

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.DagPcdAndMegacircuit
open PanZk.Zkvm.FixedPointSemVmVerifier
open Dsig.Piop
open Dsig.Piop.LinearCapabilityChannel
open Dsig.BinField

set_option autoImplicit false

/-- Binary `DagPcd` tree over parallel mutable-RAM shards (`0` global timestamp sort). -/
inductive RamPcdTree where
  | leaf (slots : List BoundarySlot) (ops : List LocalRamOp)
  | merge (left right : RamPcdTree) (slots : List BoundarySlot) (cancelled : List RamEntry)
  deriving Repr

namespace RamPcdTree

def slots : RamPcdTree → List BoundarySlot
  | .leaf s _ => s
  | .merge _ _ s _ => s

def flattenOps : RamPcdTree → List LocalRamOp
  | .leaf _ ops => ops
  | .merge l r _ _ => l.flattenOps ++ r.flattenOps

def sumLeafBoundaryLen : RamPcdTree → Nat
  | .leaf s _ => s.length
  | .merge l r _ _ => l.sumLeafBoundaryLen + r.sumLeafBoundaryLen

def prodLeafAccs {F : Type} [LawfulField F] (γ : F) (enc : RamEntry → F) : RamPcdTree → F
  | .leaf s _ => sparseRamAcc γ enc s
  | .merge l r _ _ => CommRingOps.mul (l.prodLeafAccs γ enc) (r.prodLeafAccs γ enc)

def AllLeafPreNonzero {F : Type} [CommRingOps F] (γ : F) (enc : RamEntry → F) : RamPcdTree → Prop
  | .leaf s _ => evalRamDictProd γ enc (preDict s) ≠ CommRingOps.zero
  | .merge l r _ _ => l.AllLeafPreNonzero γ enc ∧ r.AllLeafPreNonzero γ enc

def TreeVerified : RamPcdTree → Prop
  | .leaf s ops => ShardRefinesRam s ops
  | .merge l r s c =>
      l.TreeVerified ∧ r.TreeVerified ∧ mergeBoundarySlots l.slots r.slots = some (s, c)

end RamPcdTree

/-- **Master Gigacircuit Tree-Cancelled Sparse-Dictionary RAM Theorem (`tree_cancelled_sparse_ram_sound`).** -/
theorem tree_cancelled_sparse_ram_sound (T : RamPcdTree) (hver : T.TreeVerified) :
    ShardRefinesRam T.slots T.flattenOps ∧
    T.slots.length ≤ T.sumLeafBoundaryLen ∧
    (∀ (γ : BinExt320) (enc : RamEntry → BinExt320),
      T.AllLeafPreNonzero γ enc →
      evalRamDictProd γ enc (preDict T.slots) ≠ CommRingOps.zero ∧
      sparseRamAcc γ enc T.slots = T.prodLeafAccs γ enc) ∧
    (∀ (enc : RamEntry → BinExt320) (claimed actual : List RamEntry),
      ¬ (claimed.map enc).Perm (actual.map enc) →
      (BinExt320.elems.filter fun γ =>
        decide (evalRamDictProd γ enc claimed = evalRamDictProd γ enc actual)).length ≤
        max claimed.length actual.length) := by
  have hcore : ShardRefinesRam T.slots T.flattenOps ∧
      T.slots.length ≤ T.sumLeafBoundaryLen ∧
      (∀ (γ : BinExt320) (enc : RamEntry → BinExt320),
        T.AllLeafPreNonzero γ enc →
        evalRamDictProd γ enc (preDict T.slots) ≠ CommRingOps.zero ∧
        sparseRamAcc γ enc T.slots = T.prodLeafAccs γ enc) := by
    induction T with
    | leaf s ops =>
      exact ⟨hver, Nat.le_refl _, fun _ _ hnz => ⟨hnz, rfl⟩⟩
    | merge l r s c ihl ihr =>
      rcases hver with ⟨hvl, hvr, hm⟩
      obtain ⟨hrL, hlenL, haccL⟩ := ihl hvl
      obtain ⟨hrR, hlenR, haccR⟩ := ihr hvr
      have hrM := mergeBoundarySlots_refines_seq l.slots r.slots s c l.flattenOps r.flattenOps hrL hrR hm
      obtain ⟨_, hlenM⟩ := mergeBoundarySlots_strictlySorted l.slots r.slots s c hrL.1 hrR.1 hm
      refine ⟨hrM, Nat.le_trans hlenM (Nat.add_le_add hlenL hlenR), ?_⟩
      intro γ enc hnz
      obtain ⟨hnzL, heqL⟩ := haccL γ enc hnz.1
      obtain ⟨hnzR, heqR⟩ := haccR γ enc hnz.2
      obtain ⟨hnzM, _, hcancel⟩ := mergeBoundarySlots_acc_cancel γ enc l.slots r.slots s c hm hnzL hnzR
      rw [heqL, heqR] at hcancel
      exact ⟨hnzM, hcancel⟩
  refine ⟨hcore.1, hcore.2.1, hcore.2.2, ?_⟩
  intro enc claimed actual hnotPerm
  have hact : ∀ l : List RamEntry, activeCaps (ramEntryRows enc l) = l.map enc := by
    intro l; induction l with | nil => rfl | cons e es ih => show enc e :: activeCaps (ramEntryRows enc es) = enc e :: es.map enc; rw [ih]
  have hne : ¬ (activeCaps (ramEntryRows enc claimed)).Perm (activeCaps (ramEntryRows enc actual)) := by
    rw [hact, hact]; exact hnotPerm
  have hsz := (ufd_channel_eval_sound_bound_field Dsig.BinField.bin320 (ramEntryRows enc claimed) (ramEntryRows enc actual) hne).1
  rw [hact, hact, List.length_map, List.length_map] at hsz
  exact hsz

/-- Input to bottom-up verification. A leaf contains the actual
dictionary and operation records. No intermediate boundary is trusted. -/
inductive ShardTree where
  | leaf (dict : List DictRec) (ops : List OpRec)
  | merge (left right : ShardTree)

def ShardTree.verify : ShardTree → Option RamPcdTree
  | .leaf dict ops =>
    if shardCheck dict ops then some (.leaf (dict.map (·.slot)) (ops.map OpRec.toOp)) else none
  | .merge l r => do
    let left ← l.verify
    let right ← r.verify
    let pair ← mergeBoundarySlots left.slots right.slots
    return .merge left right pair.1 pair.2

theorem ShardTree.verified {input : ShardTree} {t : RamPcdTree}
    (ok : input.verify = some t) : t.TreeVerified := by
  induction input generalizing t with
  | leaf dict ops =>
    rw [verify] at ok
    split at ok
    · rename_i pass
      cases ok
      exact shardCheck_sound dict ops pass
    · cases ok
  | merge l r ihl ihr =>
    simp only [verify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨left, hl, right, hr, ⟨s, c⟩, hm, rfl⟩ := ok
    exact ⟨ihl hl, ihr hr, hm⟩

/-- Verification supplies the entire premise of the composition theorem,
including the cancelled entries and the order of the leaf operations. -/
theorem ShardTree.sound {input : ShardTree} {T : RamPcdTree} (ok : input.verify = some T) :
    ShardRefinesRam T.slots T.flattenOps ∧
    T.slots.length ≤ T.sumLeafBoundaryLen ∧
    (∀ (γ : BinExt320) (enc : RamEntry → BinExt320),
      T.AllLeafPreNonzero γ enc →
      evalRamDictProd γ enc (preDict T.slots) ≠ CommRingOps.zero ∧
      sparseRamAcc γ enc T.slots = T.prodLeafAccs γ enc) ∧
    (∀ (enc : RamEntry → BinExt320) (claimed actual : List RamEntry),
      ¬ (claimed.map enc).Perm (actual.map enc) →
      (BinExt320.elems.filter fun γ =>
        decide (evalRamDictProd γ enc claimed = evalRamDictProd γ enc actual)).length ≤
        max claimed.length actual.length) :=
  tree_cancelled_sparse_ram_sound T (ShardTree.verified ok)

/-- In-circuit merge row witness (`prov`: `1 = OnlyL`, `2 = OnlyR`, `3 = BothLR`). -/
structure MergeRowWitness where
  addr : Nat
  prov : Nat
  preVal : Nat
  midL : Nat
  midR : Nat
  postVal : Nat
  deriving DecidableEq, Repr

def StrictlySortedMergeRows : List MergeRowWitness → Bool
  | [] => true
  | [r] => decide (1 ≤ r.prov && r.prov ≤ 3) && decide (r.prov = 3 → r.midL = r.midR)
  | r1 :: r2 :: rs =>
      decide (1 ≤ r1.prov && r1.prov ≤ 3) &&
      decide (r1.prov = 3 → r1.midL = r1.midR) &&
      decide (r1.addr < r2.addr) &&
      StrictlySortedMergeRows (r2 :: rs)

def reconPostL : List MergeRowWitness → List RamEntry
  | [] => []
  | r :: rs =>
      if r.prov == 1 then ⟨r.addr, r.postVal⟩ :: reconPostL rs
      else if r.prov == 3 then ⟨r.addr, r.midL⟩ :: reconPostL rs
      else reconPostL rs

def reconPreR : List MergeRowWitness → List RamEntry
  | [] => []
  | r :: rs =>
      if r.prov == 2 then ⟨r.addr, r.preVal⟩ :: reconPreR rs
      else if r.prov == 3 then ⟨r.addr, r.midR⟩ :: reconPreR rs
      else reconPreR rs

private theorem strictlySortedMergeRows_info :
    ∀ (rows : List MergeRowWitness),
      StrictlySortedMergeRows rows = true →
      (rows.map MergeRowWitness.addr).Nodup ∧
      ∀ r ∈ rows, (1 ≤ r.prov ∧ r.prov ≤ 3) ∧ (r.prov = 3 → r.midL = r.midR)
  | [], _ => ⟨List.nodup_nil, fun _ hm => nomatch hm⟩
  | [r], h => by
    simp only [StrictlySortedMergeRows, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by simp, fun x hx => by simp at hx; subst hx; exact h⟩
  | r1 :: r2 :: rs, h => by
    have hlt : ∀ (a : MergeRowWitness) (tl : List MergeRowWitness),
        StrictlySortedMergeRows (a :: tl) = true → ∀ x ∈ tl, a.addr < x.addr := by
      intro a tl
      induction tl generalizing a with
      | nil => intro _ _ hx; nomatch hx
      | cons b bs ihb =>
        intro hs x hx
        simp only [StrictlySortedMergeRows, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hx with rfl | hxb
        · exact hs.1.2
        · exact Nat.lt_trans hs.1.2 (ihb b hs.2 x hxb)
    have hheadLt := hlt r1 (r2 :: rs) h
    simp only [StrictlySortedMergeRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hndTail, hinfoTail⟩ := strictlySortedMergeRows_info (r2 :: rs) h.2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hndTail⟩
      rw [List.mem_map]; rintro ⟨x, hx, heq⟩; have := hheadLt x hx; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact h.1.1
      · exact hinfoTail x hxr

private theorem mem_reconPostL :
    ∀ (rows : List MergeRowWitness) (e : RamEntry),
      e ∈ reconPostL rows →
      ∃ r ∈ rows, r.addr = e.addr ∧ ((r.prov = 1 ∧ r.postVal = e.val) ∨ (r.prov = 3 ∧ r.midL = e.val))
  | [], _, hm => nomatch hm
  | r :: rs, e, hm => by
    unfold reconPostL at hm
    by_cases h1 : r.prov == 1
    · simp [h1] at hm
      rcases hm with rfl | hrest
      · exact ⟨r, List.mem_cons_self, rfl, Or.inl ⟨beq_iff_eq.mp h1, rfl⟩⟩
      · obtain ⟨x, hx, ha, hv⟩ := mem_reconPostL rs e hrest
        exact ⟨x, List.mem_cons_of_mem _ hx, ha, hv⟩
    · by_cases h3 : r.prov == 3
      · simp [h1, h3] at hm
        rcases hm with rfl | hrest
        · exact ⟨r, List.mem_cons_self, rfl, Or.inr ⟨beq_iff_eq.mp h3, rfl⟩⟩
        · obtain ⟨x, hx, ha, hv⟩ := mem_reconPostL rs e hrest
          exact ⟨x, List.mem_cons_of_mem _ hx, ha, hv⟩
      · simp [h1, h3] at hm
        obtain ⟨x, hx, ha, hv⟩ := mem_reconPostL rs e hm
        exact ⟨x, List.mem_cons_of_mem _ hx, ha, hv⟩

private theorem mem_reconPreR :
    ∀ (rows : List MergeRowWitness) (e : RamEntry),
      e ∈ reconPreR rows →
      ∃ r ∈ rows, r.addr = e.addr ∧ ((r.prov = 2 ∧ r.preVal = e.val) ∨ (r.prov = 3 ∧ r.midR = e.val))
  | [], _, hm => nomatch hm
  | r :: rs, e, hm => by
    unfold reconPreR at hm
    by_cases h2 : r.prov == 2
    · simp [h2] at hm
      rcases hm with rfl | hrest
      · exact ⟨r, List.mem_cons_self, rfl, Or.inl ⟨beq_iff_eq.mp h2, rfl⟩⟩
      · obtain ⟨x, hx, ha, hv⟩ := mem_reconPreR rs e hrest
        exact ⟨x, List.mem_cons_of_mem _ hx, ha, hv⟩
    · by_cases h3 : r.prov == 3
      · simp [h2, h3] at hm
        rcases hm with rfl | hrest
        · exact ⟨r, List.mem_cons_self, rfl, Or.inr ⟨beq_iff_eq.mp h3, rfl⟩⟩
        · obtain ⟨x, hx, ha, hv⟩ := mem_reconPreR rs e hrest
          exact ⟨x, List.mem_cons_of_mem _ hx, ha, hv⟩
      · simp [h2, h3] at hm
        obtain ⟨x, hx, ha, hv⟩ := mem_reconPreR rs e hm
        exact ⟨x, List.mem_cons_of_mem _ hx, ha, hv⟩

private theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α} {x y : α},
      (l.map f).Nodup → x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | hd :: tl, x, y, hnd, hx, hy, hfeq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exfalso; apply hnd.1; rw [hfeq]; exact List.mem_map_of_mem hyt
    · exfalso; apply hnd.1; rw [← hfeq]; exact List.mem_map_of_mem hxt
    · exact eq_of_nodup_map hnd.2 hxt hyt hfeq

/-- **Tooth 2 (`tooth_stale_read_across_shards_fails_cancellation`):**
Suppose Shard 0 mutates address `a` from `v₀` to `v₁` (`v₁ ≠ v₀`, `b₀ = [⟨a, v₀, v₁⟩]`), and
Shard 1 reads the **stale** value `v₀` at address `a` (`b₁ = [⟨a, v₀, v₂⟩]`):
1. `mergeBoundarySlots b₀ b₁ = none` (deterministic cancellation trap);
2. **Zero valid merge witnesses exist:** NO strictly-sorted `rows : List MergeRowWitness` passing
   local row checks (`StrictlySortedMergeRows rows = true`) can reconstruct both `postDict b₀` and
   `preDict b₁` up to `Perm`;
3. For any injective `enc : RamEntry → BinExt320`, any strictly-sorted `rows` fails UFD evaluation
   on either `post_0` or `pre_1` across all but at most `max deg 1` challenges out of `2^320`! -/
theorem tooth_stale_read_across_shards_fails_cancellation
    (a v₀ v₁ v₂ : Nat) (hstale : v₁ ≠ v₀) :
    let b₀ : List BoundarySlot := [⟨a, v₀, v₁⟩]
    let b₁ : List BoundarySlot := [⟨a, v₀, v₂⟩]
    mergeBoundarySlots b₀ b₁ = none ∧
    (∀ rows : List MergeRowWitness,
      StrictlySortedMergeRows rows = true →
      ¬ ((reconPostL rows).Perm (postDict b₀) ∧ (reconPreR rows).Perm (preDict b₁))) ∧
    (∀ (enc : RamEntry → BinExt320),
      Function.Injective enc →
      ∀ rows : List MergeRowWitness,
        StrictlySortedMergeRows rows = true →
        (BinExt320.elems.filter fun γ =>
          decide (evalRamDictProd γ enc (reconPostL rows) = evalRamDictProd γ enc (postDict b₀))).length ≤
          max (reconPostL rows).length 1 ∨
        (BinExt320.elems.filter fun γ =>
          decide (evalRamDictProd γ enc (reconPreR rows) = evalRamDictProd γ enc (preDict b₁))).length ≤
          max (reconPreR rows).length 1) := by
  dsimp only
  have hneq : (v₁ == v₀) = false := beq_eq_false_iff_ne.mpr hstale
  have hnone : mergeBoundarySlots [⟨a, v₀, v₁⟩] [⟨a, v₀, v₂⟩] = none := by
    simp [mergeBoundarySlots, hneq]
  have hnoWit : ∀ rows : List MergeRowWitness,
      StrictlySortedMergeRows rows = true →
      ¬ ((reconPostL rows).Perm [⟨a, v₁⟩] ∧ (reconPreR rows).Perm [⟨a, v₀⟩]) := by
    intro rows hsort ⟨hpL, hpR⟩
    obtain ⟨hnd, hinfo⟩ := strictlySortedMergeRows_info rows hsort
    have hmL : (⟨a, v₁⟩ : RamEntry) ∈ reconPostL rows := hpL.mem_iff.mpr List.mem_cons_self
    have hmR : (⟨a, v₀⟩ : RamEntry) ∈ reconPreR rows := hpR.mem_iff.mpr List.mem_cons_self
    obtain ⟨rL, hrLMem, hrLA, hrLV⟩ := mem_reconPostL rows ⟨a, v₁⟩ hmL
    obtain ⟨rR, hrRMem, hrRA, hrRV⟩ := mem_reconPreR rows ⟨a, v₀⟩ hmR
    have hsame : rL = rR := eq_of_nodup_map hnd hrLMem hrRMem (hrLA.trans hrRA.symm)
    subst hsame
    rcases hrLV with ⟨hp1, _⟩ | ⟨hp3, hmidL⟩ <;> rcases hrRV with ⟨hp2, _⟩ | ⟨hp3', hmidR⟩
    · omega
    · omega
    · omega
    · have hmidEq := (hinfo rL hrLMem).2 hp3
      dsimp only [] at hmidL hmidR
      omega
  refine ⟨hnone, hnoWit, ?_⟩
  intro enc hinj rows hsort
  have hact : ∀ l : List RamEntry, activeCaps (ramEntryRows enc l) = l.map enc := by
    intro l; induction l with | nil => rfl | cons e es ih => show enc e :: activeCaps (ramEntryRows enc es) = enc e :: es.map enc; rw [ih]
  have hpermInj : ∀ xs ys : List RamEntry, (xs.map enc).Perm (ys.map enc) → xs.Perm ys := by
    intro xs ys hp
    rw [List.perm_iff_count] at hp ⊢
    intro e
    have hc := hp (enc e)
    have hcnt : ∀ l : List RamEntry, (l.map enc).count (enc e) = l.count e := by
      intro l; induction l with
      | nil => rfl
      | cons x xs' ih =>
        by_cases hxe : x = e
        · subst hxe; simp [List.count_cons_self, ih]
        · have hneE : (enc x == enc e) = false := beq_eq_false_iff_ne.mpr (fun h => hxe (hinj h))
          have hneX : (x == e) = false := beq_eq_false_iff_ne.mpr hxe
          simp [List.count_cons, hneE, hneX, ih]
    rwa [hcnt, hcnt] at hc
  by_cases hL : (reconPostL rows).Perm [⟨a, v₁⟩]
  · right
    have hnotR : ¬ ((reconPreR rows).map enc).Perm ([⟨a, v₀⟩].map enc) :=
      fun hp => hnoWit rows hsort ⟨hL, hpermInj _ _ hp⟩
    have hne : ¬ (activeCaps (ramEntryRows enc (reconPreR rows))).Perm
        (activeCaps (ramEntryRows enc [⟨a, v₀⟩])) := by rw [hact, hact]; exact hnotR
    have hsz := (ufd_channel_eval_sound_bound_field Dsig.BinField.bin320
      (ramEntryRows enc (reconPreR rows)) (ramEntryRows enc [⟨a, v₀⟩]) hne).1
    rw [hact, hact, List.length_map, List.length_map] at hsz
    exact hsz
  · left
    have hnotL : ¬ ((reconPostL rows).map enc).Perm ([⟨a, v₁⟩].map enc) :=
      fun hp => hL (hpermInj _ _ hp)
    have hne : ¬ (activeCaps (ramEntryRows enc (reconPostL rows))).Perm
        (activeCaps (ramEntryRows enc [⟨a, v₁⟩])) := by rw [hact, hact]; exact hnotL
    have hsz := (ufd_channel_eval_sound_bound_field Dsig.BinField.bin320
      (ramEntryRows enc (reconPostL rows)) (ramEntryRows enc [⟨a, v₁⟩]) hne).1
    rw [hact, hact, List.length_map, List.length_map] at hsz
    exact hsz

#assert_std_axioms mergeBoundarySlots_cancel_perm mergeBoundarySlots_refines_seq
#assert_std_axioms mergeBoundarySlots_acc_cancel tree_cancelled_sparse_ram_sound ShardTree.sound
#assert_std_axioms tooth_stale_read_across_shards_fails_cancellation

/-! ## 4. Single-Source Lean-Authored `SemBook`s (`gigacircuitSparseRamShardBook` & `gigacircuitSparseRamMergeBook`) -/

def schemaGigaRamBus : BitVec 64 := 0x314D415241474947#64 -- "GIGARAM1"
def domGigaSummary : BitVec 64 := 0x314D555341474947#64   -- "GIGASUM1"

def gigaSummary256SP (sIdx eIdx : Nat) (preD postD : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let dr ← ts12Al (preD.getD 0 z) (preD.getD 1 z) (preD.getD 2 z) (preD.getD 3 z)
    (postD.getD 0 z) (postD.getD 1 z) (postD.getD 2 z) (postD.getD 3 z)
  ts12Al (← SP.const domGigaSummary) sIdx eIdx (dr.getD 0 z) (dr.getD 1 z) (dr.getD 2 z) (dr.getD 3 z) z

def ramFactorSP (alpha alpha2 gamma addr val : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let t1 ← SP.extMul alpha (← SP.extFromWords [addr, z, z, z, z])
  let t2 ← SP.extMul alpha2 (← SP.extFromWords [val, z, z, z, z])
  SP.extLin 0 [(gamma, 0), (t1, 0), (t2, 0)]

/-- Region 1 of `gigacircuit_sparse_ram_shard`: enforces strict address order `prevAddr < addr`,
checks that the slot's first op is an op of the list, on this slot, with no previous op
(`GigacircuitShardOps.dictRowOk`), hashes `(preDict, postDict)`, and evaluates `GF(2^320)` UFD
products. A dictionary record is `(addr, preVal, postVal, first)`, `first` an op index. -/
def gigaShardDictRowSrc : SemSrc := SP.regionC 1 "giga_shard_dict_row" 1 23 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let selfId ← SP.const 1#64
  let idx ← SP.arg0; let nDict ← SP.arg1
  let prevAddr ← SP.carryIn 0
  let preDig ← (List.range 4).mapM fun k => SP.carryIn (1 + k)
  let postDig ← (List.range 4).mapM fun k => SP.carryIn (5 + k)
  let preProdW ← (List.range 5).mapM fun k => SP.carryIn (9 + k)
  let postProdW ← (List.range 5).mapM fun k => SP.carryIn (14 + k)
  let pDict ← SP.carryIn 19; let pChalCell ← SP.carryIn 20
  let pOps ← SP.carryIn 21; let nOps ← SP.carryIn 22
  let sw ← readCells one (← SP.add pDict (← SP.shl idx 1)) 2
  let addr := sw.getD 0 z; let preV := sw.getD 1 z; let postV := sw.getD 2 z; let firstIdx := sw.getD 3 z
  let badOrder ← SP.and (← SP.neZero idx) (← SP.isZero (← SP.ltu prevAddr addr))
  let firstOk ← SP.ltu firstIdx nOps
  let fop ← readCells firstOk (← SP.add pOps (← SP.shl firstIdx 2)) 4
  let badFirstOp ← SP.or (← SP.isZero firstOk) (← neqWords [fop.getD 1 z, fop.getD 5 z] [idx, z])
  SP.trapIf (← SP.or badOrder badFirstOp)
  let cw ← readCells one pChalCell 5
  let alpha ← SP.extFromWords (cw.take 5); let gamma ← SP.extFromWords ((cw.drop 5).take 5)
  let alpha2 ← SP.extMul alpha alpha
  let nPreP ← SP.extToWords (← SP.extMul (← SP.extFromWords preProdW) (← ramFactorSP alpha alpha2 gamma addr preV))
  let nPostP ← SP.extToWords (← SP.extMul (← SP.extFromWords postProdW) (← ramFactorSP alpha alpha2 gamma addr postV))
  let nPreD ← ts12Al (preDig.getD 0 z) (preDig.getD 1 z) (preDig.getD 2 z) (preDig.getD 3 z) addr preV idx one
  let nPostD ← ts12Al (postDig.getD 0 z) (postDig.getD 1 z) (postDig.getD 2 z) (postDig.getD 3 z) addr postV idx (← SP.const 2#64)
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nDict; let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 nDict ([addr] ++ nPreD ++ nPostD ++ nPreP ++ nPostP ++ [pDict, pChalCell, pOps, nOps])
  let pD ← SP.consAlloc fin (← SP.hashAlloc fin (nPreD.getD 0 z) (nPreD.getD 1 z) (nPreD.getD 2 z) (nPreD.getD 3 z))
    (← SP.hashAlloc fin (nPostD.getD 0 z) (nPostD.getD 1 z) (nPostD.getD 2 z) (nPostD.getD 3 z))
  let pP ← SP.consAlloc fin (← packExt5 fin nPreP) (← packExt5 fin nPostP)
  SP.mux more r (← SP.consAlloc fin pD pP)

/-- Region 2 of `gigacircuit_sparse_ram_shard`: one local read or write a row, in time order. An op
record is `(isW, slot, addr, val, curV, prev1, next1)`: `prev1` is zero on its slot's first op and
otherwise one more than the index of the slot's previous op, and `next1` likewise names the next.
The row reads both neighbours inside the op list (`prev < opIdx < next < nOps`) and traps unless
they are on its slot and name it back, the first op is the one the dictionary names and starts
from the pre value, and the last ends at the post value: the trap conditions are
`GigacircuitShardOps.opRowOk`, and `shardCheck_sound` makes a list of records passing them a run
of the RAM from the pre dictionary to the post dictionary. The rows also chain a digest of the
ops in order, `d' = ts12 (d, isW, addr, val, opIdx)` from zero, which the entry
puts into the leaf's statement: a proof of an execution checks its loads and stores against it. -/
def gigaShardOpRowSrc : SemSrc := SP.regionC 2 "giga_shard_op_row" 1 7 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64; let selfId ← SP.const 2#64
  let opIdx ← SP.arg0; let nOps ← SP.arg1
  let pDict ← SP.carryIn 0; let pOps ← SP.carryIn 1; let nDict ← SP.carryIn 2
  let od ← (List.range 4).mapM fun k => SP.carryIn (3 + k)
  let ow ← readCells one (← SP.add pOps (← SP.shl opIdx 2)) 4
  let isW := ow.getD 0 z; let slot := ow.getD 1 z; let addr := ow.getD 2 z; let val := ow.getD 3 z
  let curV := ow.getD 4 z; let prev1 := ow.getD 5 z; let next1 := ow.getD 6 z
  let nod ← ts12Al (od.getD 0 z) (od.getD 1 z) (od.getD 2 z) (od.getD 3 z) isW addr val opIdx
  let slotOk ← SP.ltu slot nDict
  let dw ← readCells slotOk (← SP.add pDict (← SP.shl slot 1)) 2
  let afterV ← SP.mux (← SP.bit0 isW) val curV
  let opIdx1 ← SP.addK opIdx 1#64
  let hasPrev ← SP.neZero prev1; let isFirst ← SP.isZero prev1
  let prevIdx ← SP.subK prev1 1#64
  let prevOk ← SP.and hasPrev (← SP.ltu prevIdx opIdx)
  let pw ← readCells prevOk (← SP.add pOps (← SP.shl prevIdx 2)) 4
  let prevAfter ← SP.mux (← SP.bit0 (pw.getD 0 z)) (pw.getD 3 z) (pw.getD 4 z)
  let hasNext ← SP.neZero next1; let isLast ← SP.isZero next1
  let nextIdx ← SP.subK next1 1#64
  let nextOk ← SP.and hasNext (← SP.and (← SP.ltu opIdx nextIdx) (← SP.ltu nextIdx nOps))
  let nw ← readCells nextOk (← SP.add pOps (← SP.shl nextIdx 2)) 4
  SP.trapIf (← orAll [← SP.isZero (← SP.ltu isW two), ← SP.isZero slotOk,
    ← neqWords [dw.getD 0 z] [addr],
    ← SP.and (← SP.isZero isW) (← neqWords [val] [curV]),
    ← SP.and isFirst (← neqWords [curV, dw.getD 3 z] [dw.getD 1 z, opIdx]),
    ← SP.and hasPrev (← SP.or (← SP.isZero prevOk)
        (← neqWords [pw.getD 1 z, prevAfter, pw.getD 6 z] [slot, curV, opIdx1])),
    ← SP.and isLast (← neqWords [afterV] [dw.getD 2 z]),
    ← SP.and hasNext (← SP.or (← SP.isZero nextOk)
        (← neqWords [nw.getD 1 z, nw.getD 5 z] [slot, opIdx1]))])
  let more ← SP.ltu opIdx1 nOps; let fin ← SP.isZero more
  let r ← SP.callNext more selfId opIdx1 nOps ([pDict, pOps, nDict] ++ nod)
  SP.mux more r (← SP.hashAlloc fin (nod.getD 0 z) (nod.getD 1 z) (nod.getD 2 z) (nod.getD 3 z))

/-- Region 0 of `gigacircuit_sparse_ram_shard`. The arena's head is the header cells `0..3`
(`sIdx, nDict, pDict, nOps, pOps, pChal, pAcc`), the export salt at cells `4, 5`, the claimed
export commitment at `6..8` and the settled root's hash record at `10, 11` (a hash record starts
at an even cell: the statement reads cells `c` and `c ^ 1`). The entry runs the dictionary rows
and the op rows, derives `(alpha, gamma)` from the two dictionary digests, and states as its
settled root a chain over all six words of the export commitment and the four of the op-list
digest. The commitment is what a merge consumes; the op-list digest is what an execution is
checked against. -/
def gigaShardEntrySrc : SemSrc := SP.region 0 "giga_shard_entry" 1 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let rootCell ← SP.const 10#64
  let h ← readCells one z 4
  let sIdx := h.getD 0 z; let nDict := h.getD 1 z; let pDict := h.getD 2 z
  let nOps := h.getD 3 z; let pOps := h.getD 4 z; let pChal := h.getD 5 z; let pAcc := h.getD 6 z
  let salt ← readCells one (← SP.const 4#64) 2; let claimedBus48 ← readCells one (← SP.const 6#64) 3
  let topPtr ← SP.callC one (← SP.const 1#64) z nDict
    ([z] ++ List.replicate 8 z ++ [one, z, z, z, z, one, z, z, z, z, pDict, pChal, pOps, nOps])
  let opsPtr ← SP.callC one (← SP.const 2#64) z nOps [pDict, pOps, nDict, z, z, z, z]
  let (od0, od1, od2, od3) ← SP.hashRead one opsPtr
  let (pD, pP) ← SP.consRead one topPtr
  let (pPrD, pPoD) ← SP.consRead one pD; let (pPrP, pPoP) ← SP.consRead one pP
  let (prd0, prd1, prd2, prd3) ← SP.hashRead one pPrD; let (pod0, pod1, pod2, pod3) ← SP.hashRead one pPoD
  let preD := [prd0, prd1, prd2, prd3]; let postD := [pod0, pod1, pod2, pod3]
  let fsOut ← SP.perm ([sIdx, nDict] ++ preD ++ postD ++ [← SP.const 0x1F#64, ← SP.const 0x8000000000000000#64] ++ List.replicate 13 z)
  let chalW ← readCells one pChal 5
  let preP ← SP.extFromWords (← unpackExt5 one pPrP); let postP ← SP.extFromWords (← unpackExt5 one pPoP)
  let accE ← SP.extFromWords ((← readCells one pAcc 3).take 5)
  let sum256 ← gigaSummary256SP sIdx (← SP.addK sIdx 1#64) preD postD
  let bus48 ← drglinkCommit48AlSP (← SP.const schemaGigaRamBus) sum256 salt
  let rootMid ← ts12Al (bus48.getD 0 z) (bus48.getD 1 z) (bus48.getD 2 z) (bus48.getD 3 z)
    (bus48.getD 4 z) (bus48.getD 5 z) od0 od1
  let wantRoot ← ts12Al (rootMid.getD 0 z) (rootMid.getD 1 z) (rootMid.getD 2 z) (rootMid.getD 3 z)
    od2 od3 z z
  SP.trapIf (← orAll [← SP.isZero (← SP.ltu z nDict), ← SP.isZero (← SP.ltu z nOps),
    ← neqWords chalW (fsOut.take 10), ← SP.isZero (← extNonZeroMask preP),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul accE preP) postP),
    ← neqWords claimedBus48 bus48, ← neqWords (← readCells one rootCell 2) wantRoot])
  return rootCell

def gigacircuitSparseRamShardBook : SemBook :=
  { name := "gigacircuit_sparse_ram_shard", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [gigaShardEntrySrc, gigaShardDictRowSrc, gigaShardOpRowSrc] }

/-- Region 1 of `gigacircuit_sparse_ram_merge`: checks strict address order, `midL == midR` on
`BothLR`, and reconstructs all 6 (`L`, `R`, `N` pre/post) sparse dictionary digests in-circuit. -/
def gigaMergeDigestRowSrc : SemSrc := SP.regionC 1 "giga_merge_digest_row" 1 28 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64; let three ← SP.const 3#64
  let selfId ← SP.const 1#64; let idx ← SP.arg0; let nRows ← SP.arg1
  let prevAddr ← SP.carryIn 0; let lIdx ← SP.carryIn 1; let rIdx ← SP.carryIn 2
  let lPr ← (List.range 4).mapM fun k => SP.carryIn (3 + k)
  let lPo ← (List.range 4).mapM fun k => SP.carryIn (7 + k)
  let rPr ← (List.range 4).mapM fun k => SP.carryIn (11 + k)
  let rPo ← (List.range 4).mapM fun k => SP.carryIn (15 + k)
  let nPr ← (List.range 4).mapM fun k => SP.carryIn (19 + k)
  let nPo ← (List.range 4).mapM fun k => SP.carryIn (23 + k)
  let pRows ← SP.carryIn 27
  let rw ← readCells one (← SP.add pRows (← idx3 z idx)) 3
  let addr := rw.getD 0 z; let prov := rw.getD 1 z; let preV := rw.getD 2 z
  let midL := rw.getD 3 z; let midR := rw.getD 4 z; let postV := rw.getD 5 z
  let is1 ← SP.eq prov one; let is2 ← SP.eq prov two; let is3 ← SP.eq prov three
  let inL ← SP.or is1 is3; let inR ← SP.or is2 is3
  SP.trapIf (← orAll [← SP.and (← SP.neZero idx) (← SP.isZero (← SP.ltu prevAddr addr)),
    ← SP.isZero (← SP.or inL is2), ← SP.and is3 (← neqWords [midL] [midR])])
  let lPostV ← SP.mux is3 midL postV; let rPreV ← SP.mux is3 midR preV
  let nlPr0 ← ts12Al (lPr.getD 0 z) (lPr.getD 1 z) (lPr.getD 2 z) (lPr.getD 3 z) addr preV lIdx one
  let nlPo0 ← ts12Al (lPo.getD 0 z) (lPo.getD 1 z) (lPo.getD 2 z) (lPo.getD 3 z) addr lPostV lIdx two
  let nrPr0 ← ts12Al (rPr.getD 0 z) (rPr.getD 1 z) (rPr.getD 2 z) (rPr.getD 3 z) addr rPreV rIdx one
  let nrPo0 ← ts12Al (rPo.getD 0 z) (rPo.getD 1 z) (rPo.getD 2 z) (rPo.getD 3 z) addr postV rIdx two
  let nlPr ← (List.range 4).mapM fun k => SP.mux inL (nlPr0.getD k z) (lPr.getD k z)
  let nlPo ← (List.range 4).mapM fun k => SP.mux inL (nlPo0.getD k z) (lPo.getD k z)
  let nrPr ← (List.range 4).mapM fun k => SP.mux inR (nrPr0.getD k z) (rPr.getD k z)
  let nrPo ← (List.range 4).mapM fun k => SP.mux inR (nrPo0.getD k z) (rPo.getD k z)
  let nnPr ← ts12Al (nPr.getD 0 z) (nPr.getD 1 z) (nPr.getD 2 z) (nPr.getD 3 z) addr preV idx one
  let nnPo ← ts12Al (nPo.getD 0 z) (nPo.getD 1 z) (nPo.getD 2 z) (nPo.getD 3 z) addr postV idx two
  let nlIdx ← SP.mux inL (← SP.addK lIdx 1#64) lIdx; let nrIdx ← SP.mux inR (← SP.addK rIdx 1#64) rIdx
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nRows; let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 nRows ([addr, nlIdx, nrIdx] ++ nlPr ++ nlPo ++ nrPr ++ nrPo ++ nnPr ++ nnPo ++ [pRows])
  let pL ← SP.consAlloc fin (← SP.hashAlloc fin (nlPr.getD 0 z) (nlPr.getD 1 z) (nlPr.getD 2 z) (nlPr.getD 3 z))
    (← SP.hashAlloc fin (nlPo.getD 0 z) (nlPo.getD 1 z) (nlPo.getD 2 z) (nlPo.getD 3 z))
  let pR ← SP.consAlloc fin (← SP.hashAlloc fin (nrPr.getD 0 z) (nrPr.getD 1 z) (nrPr.getD 2 z) (nrPr.getD 3 z))
    (← SP.hashAlloc fin (nrPo.getD 0 z) (nrPo.getD 1 z) (nrPo.getD 2 z) (nrPo.getD 3 z))
  let pN ← SP.consAlloc fin (← SP.hashAlloc fin (nnPr.getD 0 z) (nnPr.getD 1 z) (nnPr.getD 2 z) (nnPr.getD 3 z))
    (← SP.hashAlloc fin (nnPo.getD 0 z) (nnPo.getD 1 z) (nnPo.getD 2 z) (nnPo.getD 3 z))
  SP.mux more r (← SP.consAlloc fin (← SP.consAlloc fin pL pR) pN)

/-- Region 2 of `gigacircuit_sparse_ram_merge`: evaluates `P_pre_L, P_post_L, P_pre_R, P_post_R, P_cancel, P_pre_N, P_post_N` in `GF(2^320)`. -/
def gigaMergeUfdRowSrc : SemSrc := SP.regionC 2 "giga_merge_ufd_row" 1 37 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let selfId ← SP.const 2#64
  let idx ← SP.arg0; let nRows ← SP.arg1
  let pPreLW ← (List.range 5).mapM SP.carryIn
  let pPostLW ← (List.range 5).mapM fun k => SP.carryIn (5 + k)
  let pPreRW ← (List.range 5).mapM fun k => SP.carryIn (10 + k)
  let pPostRW ← (List.range 5).mapM fun k => SP.carryIn (15 + k)
  let pCanW ← (List.range 5).mapM fun k => SP.carryIn (20 + k)
  let pPreNW ← (List.range 5).mapM fun k => SP.carryIn (25 + k)
  let pPostNW ← (List.range 5).mapM fun k => SP.carryIn (30 + k)
  let pRows ← SP.carryIn 35; let pChal ← SP.carryIn 36
  let rw ← readCells one (← SP.add pRows (← idx3 z idx)) 3
  let addr := rw.getD 0 z; let prov := rw.getD 1 z; let preV := rw.getD 2 z
  let midL := rw.getD 3 z; let midR := rw.getD 4 z; let postV := rw.getD 5 z
  let is1 ← SP.eq prov one; let is2 ← SP.eq prov (← SP.const 2#64); let is3 ← SP.eq prov (← SP.const 3#64)
  let inL ← SP.or is1 is3; let inR ← SP.or is2 is3
  let cw ← readCells one pChal 5
  let al ← SP.extFromWords (cw.take 5); let gm ← SP.extFromWords ((cw.drop 5).take 5); let al2 ← SP.extMul al al
  let oneE ← SP.extConst 1
  let fPre ← ramFactorSP al al2 gm addr preV; let fPost ← ramFactorSP al al2 gm addr postV
  let fLPo ← ramFactorSP al al2 gm addr (← SP.mux is3 midL postV)
  let fRPr ← ramFactorSP al al2 gm addr (← SP.mux is3 midR preV)
  let fCan ← ramFactorSP al al2 gm addr midL
  let muxE (m a b : Nat) : SP Nat := do
    let aw ← SP.extToWords a; let bw ← SP.extToWords b
    SP.extFromWords (← (List.range 5).mapM fun k => SP.mux m (aw.getD k z) (bw.getD k z))
  let nPreLW ← SP.extToWords (← SP.extMul (← SP.extFromWords pPreLW) (← muxE inL fPre oneE))
  let nPostLW ← SP.extToWords (← SP.extMul (← SP.extFromWords pPostLW) (← muxE inL fLPo oneE))
  let nPreRW ← SP.extToWords (← SP.extMul (← SP.extFromWords pPreRW) (← muxE inR fRPr oneE))
  let nPostRW ← SP.extToWords (← SP.extMul (← SP.extFromWords pPostRW) (← muxE inR fPost oneE))
  let nCanW ← SP.extToWords (← SP.extMul (← SP.extFromWords pCanW) (← muxE is3 fCan oneE))
  let nPreNW ← SP.extToWords (← SP.extMul (← SP.extFromWords pPreNW) fPre)
  let nPostNW ← SP.extToWords (← SP.extMul (← SP.extFromWords pPostNW) fPost)
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nRows; let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 nRows (nPreLW ++ nPostLW ++ nPreRW ++ nPostRW ++ nCanW ++ nPreNW ++ nPostNW ++ [pRows, pChal])
  let gL ← SP.consAlloc fin (← packExt5 fin nPreLW) (← packExt5 fin nPostLW)
  let gR ← SP.consAlloc fin (← packExt5 fin nPreRW) (← packExt5 fin nPostRW)
  let gN ← SP.consAlloc fin (← packExt5 fin nPreNW) (← packExt5 fin nPostNW)
  SP.mux more r (← SP.consAlloc fin (← SP.consAlloc fin gL gR) (← SP.consAlloc fin (← packExt5 fin nCanW) gN))

def gigaMergeEntrySrc : SemSrc := SP.region 0 "giga_merge_entry" 1 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let rootCell ← SP.const 34#64
  let h ← readCells one z 4
  let lStart := h.getD 0 z; let lEnd := h.getD 1 z; let rStart := h.getD 2 z; let rEnd := h.getD 3 z
  let nRows := h.getD 4 z; let pRows := h.getD 5 z; let pChal := h.getD 6 z; let pAccs := h.getD 7 z
  let lPreD ← readCells one (← SP.const 4#64) 2; let lPostD ← readCells one (← SP.const 6#64) 2
  let rPreD ← readCells one (← SP.const 8#64) 2; let rPostD ← readCells one (← SP.const 10#64) 2
  let lSalt ← readCells one (← SP.const 12#64) 2; let rSalt ← readCells one (← SP.const 14#64) 2
  let outSalt ← readCells one (← SP.const 16#64) 2
  let lBus48 ← readCells one (← SP.const 18#64) 3; let rBus48 ← readCells one (← SP.const 21#64) 3
  let outBus48 ← readCells one (← SP.const 24#64) 3
  let sch ← SP.const schemaGigaRamBus
  let wantLBus ← drglinkCommit48AlSP sch (← gigaSummary256SP lStart lEnd lPreD lPostD) lSalt
  let wantRBus ← drglinkCommit48AlSP sch (← gigaSummary256SP rStart rEnd rPreD rPostD) rSalt
  let fsOut ← SP.perm (lBus48 ++ rBus48 ++ lPreD ++ rPostD ++ [← SP.const 0x1F#64, ← SP.const 0x8000000000000000#64] ++ List.replicate 3 z)
  let dTop ← SP.callC one (← SP.const 1#64) z nRows (List.replicate 27 z ++ [pRows])
  let (dLR, dN) ← SP.consRead one dTop; let (dL, dR) ← SP.consRead one dLR
  let (lp1, lp2) ← SP.consRead one dL; let (rp1, rp2) ← SP.consRead one dR; let (np1, np2) ← SP.consRead one dN
  let (lp0, lp1', lp2', lp3') ← SP.hashRead one lp1; let (lq0, lq1, lq2, lq3) ← SP.hashRead one lp2
  let (rp0, rp1', rp2', rp3') ← SP.hashRead one rp1; let (rq0, rq1, rq2, rq3) ← SP.hashRead one rp2
  let (np0, np1', np2', np3') ← SP.hashRead one np1; let (nq0, nq1, nq2, nq3) ← SP.hashRead one np2
  let one5 := [one, z, z, z, z]
  let uTop ← SP.callC one (← SP.const 2#64) z nRows (one5 ++ one5 ++ one5 ++ one5 ++ one5 ++ one5 ++ one5 ++ [pRows, pChal])
  let (uLR, uCN) ← SP.consRead one uTop; let (uL, uR) ← SP.consRead one uLR; let (uCan, uN) ← SP.consRead one uCN
  let (uPrL, uPoL) ← SP.consRead one uL; let (uPrR, uPoR) ← SP.consRead one uR; let (uPrN, uPoN) ← SP.consRead one uN
  let pPreL ← SP.extFromWords (← unpackExt5 one uPrL); let pPostL ← SP.extFromWords (← unpackExt5 one uPoL)
  let pPreR ← SP.extFromWords (← unpackExt5 one uPrR); let pPostR ← SP.extFromWords (← unpackExt5 one uPoR)
  let pCan ← SP.extFromWords (← unpackExt5 one uCan)
  let pPreN ← SP.extFromWords (← unpackExt5 one uPrN); let pPostN ← SP.extFromWords (← unpackExt5 one uPoN)
  let aw ← readCells one pAccs 8
  let accL ← SP.extFromWords (aw.take 5); let accR ← SP.extFromWords ((aw.drop 5).take 5); let accN ← SP.extFromWords ((aw.drop 10).take 5)
  let wantOutBus ← drglinkCommit48AlSP sch (← gigaSummary256SP lStart rEnd [np0, np1', np2', np3'] [nq0, nq1, nq2, nq3]) outSalt
  let bL ← ts12Al lStart rEnd (lBus48.getD 0 z) (lBus48.getD 1 z) (lBus48.getD 2 z) (lBus48.getD 3 z)
    (lBus48.getD 4 z) (lBus48.getD 5 z)
  let bR ← ts12Al (bL.getD 0 z) (bL.getD 1 z) (bL.getD 2 z) (bL.getD 3 z)
    (rBus48.getD 0 z) (rBus48.getD 1 z) (rBus48.getD 2 z) (rBus48.getD 3 z)
  let bMid ← ts12Al (bR.getD 0 z) (bR.getD 1 z) (bR.getD 2 z) (bR.getD 3 z)
    (rBus48.getD 4 z) (rBus48.getD 5 z) (outBus48.getD 0 z) (outBus48.getD 1 z)
  let wantRoot ← ts12Al (bMid.getD 0 z) (bMid.getD 1 z) (bMid.getD 2 z) (bMid.getD 3 z)
    (outBus48.getD 2 z) (outBus48.getD 3 z) (outBus48.getD 4 z) (outBus48.getD 5 z)
  SP.trapIf (← orAll [← SP.isZero (← SP.ltu lStart lEnd), ← neqWords [lEnd] [rStart],
    ← SP.isZero (← SP.ltu rStart rEnd), ← SP.isZero (← SP.ltu z nRows),
    ← neqWords lBus48 wantLBus, ← neqWords rBus48 wantRBus, ← neqWords outBus48 wantOutBus,
    ← neqWords (← readCells one pChal 5) (fsOut.take 10),
    ← neqWords [lp0, lp1', lp2', lp3'] lPreD, ← neqWords [lq0, lq1, lq2, lq3] lPostD,
    ← neqWords [rp0, rp1', rp2', rp3'] rPreD, ← neqWords [rq0, rq1, rq2, rq3] rPostD,
    ← SP.isZero (← extNonZeroMask pPreL), ← SP.isZero (← extNonZeroMask pPreR),
    ← SP.isZero (← extNonZeroMask pPreN), ← SP.isZero (← extNonZeroMask pCan),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul pPostL pPostR) (← SP.extMul pPostN pCan)),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul pPreL pPreR) (← SP.extMul pPreN pCan)),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul accL pPreL) pPostL),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul accR pPreR) pPostR),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul accN pPreN) pPostN),
    ← extNonZeroMask (← SP.extAdd (← SP.extMul accL accR) accN),
    ← neqWords (← readCells one rootCell 2) wantRoot])
  return rootCell

def gigacircuitSparseRamMergeBook : SemBook :=
  { name := "gigacircuit_sparse_ram_merge", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [gigaMergeEntrySrc, gigaMergeDigestRowSrc, gigaMergeUfdRowSrc] }

def emitGigacircuitSparseRamArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, book) in [("gigacircuit_sparse_ram_shard.sembook", gigacircuitSparseRamShardBook),
      ("gigacircuit_sparse_ram_merge.sembook", gigacircuitSparseRamMergeBook)] do
    IO.FS.writeBinFile s!"{outDir}/{fname}" (encodeSemBook book)
    IO.println s!"EMIT {fname}: regions={book.regions.length}"

end PanZk.Zkvm.GigacircuitSparseRam
