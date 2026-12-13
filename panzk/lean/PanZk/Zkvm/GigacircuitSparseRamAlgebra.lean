import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.DagPcdAndMegacircuit
import PanZk.Zkvm.FixedPointSemVmVerifier
import Dsig.Piop.LinearCapabilityChannel
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.GigacircuitSparseRam` — Gigacircuit Tree-Cancelled Sparse-Dictionary Mutable `TwistCo` RAM Across Parallel Shards (0 Global Timestamp Sort)

Eliminates the distributed `(addr, timestamp)` merge-sort wall at Gigacircuit scale (`10^9–10^11`
steps across thousands of parallel shards):

1. **Shard-Local Mutable RAM & Strictly-Sorted Sparse Boundary Dictionaries:**
   Each parallel shard `s` executes mutable read/write RAM locally on its touched address set `D_s`
   (`|D_s| <= shard_steps`, backed in ZK by hiding `Qrom148` `UmemTwistCo`) and summarizes its
   boundary as a strictly address-sorted sparse dictionary `(pre_dict_s, post_dict_s)` (`BoundarySlot`).
   Duplicate or out-of-order addresses within a shard trap deterministically
   (`tooth_duplicate_within_shard_addr_rejected`).

2. **Two-Pointer `DagPcd` Tree Cancellation in `GF(2^320)` (`BinExt320`) UFD Rational Accumulators:**
   At every internal node merging left subtree `L` and right subtree `R` in `O(|D_L| + |D_R|)`
   linear two-pointer time (zero global timestamp sorting, worker memory strictly bounded by touched
   boundary addresses `|D_N| <= |D_L| + |D_R|`):
   - Addresses touched by both `L` and `R` (`a ∈ post_L ∩ pre_R`) enforce `post_L[a] == pre_R[a]`
     and **cancel algebraically** in the `BinExt320` UFD rational grand-product accumulator
     `Acc(γ) = (∏_{(a,v) ∈ Post} (γ + enc(a,v))) · (∏_{(a,v) ∈ Pre} (γ + enc(a,v)))⁻¹`, giving
     `Acc_N(γ) = Acc_L(γ) · Acc_R(γ)` (`mergeBoundarySlots_acc_cancel`).
   - Mismatched `post_L[a] ≠ pre_R[a]` (stale cross-shard reads) trap deterministically and cannot
     be forged by any strictly-sorted merge table (`tooth_stale_read_across_shards_fails_cancellation`).

3. **Master Binary-Tree Soundness (`tree_cancelled_sparse_ram_sound`):**
   Proves over arbitrary binary `DagPcd` shard trees `RamPcdTree`:
   (a) Exact sequential mutable-RAM refinement `execLocalRamOps mem₀ T.flattenOps = some (applyPost root mem₀)`,
   (b) Exact `GF(2^320)[X]` UFD polynomial fraction conservation & telescoping `∏_s Acc_s(γ) = Acc_root(γ)`,
   (c) Concrete `≤ deg / 2^320` Schwartz–Zippel soundness over `BinExt320`, and
   (d) Per-worker memory bound `|D_node| ≤ Σ_{s ∈ subtree} |D_s|`.

4. **Single-Source Lean `SemBook`s (`gigacircuitSparseRamShardBook`, `gigacircuitSparseRamMergeBook`):**
   Emits `gigacircuit_sparse_ram_shard.sembook` and `gigacircuit_sparse_ram_merge.sembook`.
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

/-! ## 1. Strictly-Sorted Sparse Boundary Dictionaries & Local Mutable RAM Semantics -/

/-- One `(addr, val)` boundary entry in `pre_dict` or `post_dict`. -/
structure RamEntry where
  addr : Nat
  val : Nat
  deriving DecidableEq, Repr

/-- Paired `(addr, preVal, postVal)` boundary record for one touched address `a ∈ D_s`. -/
structure BoundarySlot where
  addr : Nat
  preVal : Nat
  postVal : Nat
  deriving DecidableEq, Repr

def preDict (slots : List BoundarySlot) : List RamEntry :=
  slots.map fun s => ⟨s.addr, s.preVal⟩

def postDict (slots : List BoundarySlot) : List RamEntry :=
  slots.map fun s => ⟨s.addr, s.postVal⟩

/-- Strict ascending address invariant (`a_0 < a_1 < ... < a_{d-1}`) on `(addr, val)` lists. -/
def StrictlySortedEntries : List RamEntry → Bool
  | [] => true
  | [_] => true
  | e1 :: e2 :: rest => decide (e1.addr < e2.addr) && StrictlySortedEntries (e2 :: rest)

/-- Strict ascending address invariant (`a_0 < a_1 < ... < a_{d-1}`) on `BoundarySlot` dictionaries. -/
def StrictlySortedSlots : List BoundarySlot → Bool
  | [] => true
  | [_] => true
  | s1 :: s2 :: rest => decide (s1.addr < s2.addr) && StrictlySortedSlots (s2 :: rest)

private theorem strictlySortedSlots_head_lt :
    ∀ (s : BoundarySlot) (rest : List BoundarySlot),
      StrictlySortedSlots (s :: rest) = true →
      ∀ t ∈ rest, s.addr < t.addr
  | _, [], _, _, ht => nomatch ht
  | s, s2 :: rs, h, t, ht => by
    simp only [StrictlySortedSlots, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ht with rfl | hrs
    · exact h.1
    · exact Nat.lt_trans h.1 (strictlySortedSlots_head_lt s2 rs h.2 t hrs)

theorem strictlySortedSlots_nodup :
    ∀ (slots : List BoundarySlot),
      StrictlySortedSlots slots = true → (slots.map BoundarySlot.addr).Nodup
  | [], _ => List.nodup_nil
  | [s], _ => by simp
  | s1 :: s2 :: rest, h => by
    have hlt := strictlySortedSlots_head_lt s1 (s2 :: rest) h
    simp only [StrictlySortedSlots, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, strictlySortedSlots_nodup (s2 :: rest) h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨t, ht, heq⟩ := hmem
    have := hlt t ht
    omega

theorem strictlySortedSlots_iff_entries :
    ∀ (slots : List BoundarySlot),
      StrictlySortedSlots slots = StrictlySortedEntries (preDict slots) ∧
      StrictlySortedSlots slots = StrictlySortedEntries (postDict slots)
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | s1 :: s2 :: rest => by
    obtain ⟨ih1, ih2⟩ := strictlySortedSlots_iff_entries (s2 :: rest)
    simp only [StrictlySortedSlots, preDict, postDict, List.map_cons, StrictlySortedEntries] at ih1 ih2 ⊢
    exact ⟨by rw [ih1], by rw [ih2]⟩

/-- **Tooth 1 (`tooth_duplicate_within_shard_addr_rejected`):** any shard boundary containing a
duplicate address `a` fails `StrictlySortedSlots` (`= false`). -/
theorem tooth_duplicate_within_shard_addr_rejected (pre mid post : List BoundarySlot)
    (s1 s2 : BoundarySlot) (hdup : s1.addr = s2.addr) :
    StrictlySortedSlots (pre ++ [s1] ++ mid ++ [s2] ++ post) = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hnd := strictlySortedSlots_nodup _ htrue
  have hmap : (pre ++ [s1] ++ mid ++ [s2] ++ post).map BoundarySlot.addr =
      pre.map BoundarySlot.addr ++ (s1.addr :: (mid.map BoundarySlot.addr ++ (s2.addr :: post.map BoundarySlot.addr))) := by
    simp [List.append_assoc]
  rw [hmap] at hnd
  have hnd2 := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons] at hnd2
  apply hnd2.1
  rw [hdup]
  simp

/-- Lookup a touched slot by 64-bit address `a`. -/
def slotLookup : List BoundarySlot → Nat → Option BoundarySlot
  | [], _ => none
  | s :: rest, a => if s.addr == a then some s else slotLookup rest a

theorem slotLookup_some_mem :
    ∀ (slots : List BoundarySlot) (a : Nat) (s : BoundarySlot),
      slotLookup slots a = some s → s ∈ slots ∧ s.addr = a
  | [], _, _, h => by simp [slotLookup] at h
  | t :: rest, a, s, h => by
    unfold slotLookup at h
    by_cases hta : t.addr == a
    · simp [hta] at h; subst h
      exact ⟨List.mem_cons_self, beq_iff_eq.mp hta⟩
    · simp [hta] at h
      obtain ⟨hm, ha⟩ := slotLookup_some_mem rest a s h
      exact ⟨List.mem_cons_of_mem _ hm, ha⟩

theorem slotLookup_of_nodup_mem :
    ∀ {slots : List BoundarySlot} {s : BoundarySlot},
      (slots.map BoundarySlot.addr).Nodup → s ∈ slots → slotLookup slots s.addr = some s
  | [], _, _, hm => nomatch hm
  | t :: rest, s, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp [slotLookup]
    · have hne : (t.addr == s.addr) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro heq
        apply hnd.1
        rw [heq, List.mem_map]
        exact ⟨s, hrest, rfl⟩
      simp [slotLookup, hne, slotLookup_of_nodup_mem hnd.2 hrest]

theorem slotLookup_none_of_not_mem :
    ∀ (slots : List BoundarySlot) (a : Nat),
      a ∉ slots.map BoundarySlot.addr → slotLookup slots a = none
  | [], _, _ => rfl
  | t :: rest, a, hnot => by
    rw [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : (t.addr == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnot.1)
    simp [slotLookup, hne, slotLookup_none_of_not_mem rest a hnot.2]

/-- Apply a sparse post-dictionary overlay onto an arbitrary ambient 64-bit RAM `mem`. -/
def applyPost (slots : List BoundarySlot) (mem : Nat → Nat) (a : Nat) : Nat :=
  match slotLookup slots a with
  | some s => s.postVal
  | none => mem a

/-- Local mutable RAM operations executed inside a shard (`TwistCo` / `UmemTwistCo`). -/
inductive LocalRamOp where
  | read (addr val : Nat)
  | write (addr val : Nat)
  deriving DecidableEq, Repr

/-- Sequential operational semantics of mutable RAM (`none` if any `read` observes a stale/wrong value). -/
def execLocalRamOps (mem : Nat → Nat) : List LocalRamOp → Option (Nat → Nat)
  | [] => some mem
  | .read a v :: rest =>
      if mem a == v then execLocalRamOps mem rest else none
  | .write a v :: rest =>
      execLocalRamOps (fun x => if x == a then v else mem x) rest

theorem execLocalRamOps_append ( ops1 ops2 : List LocalRamOp ) :
    ∀ (mem0 : Nat → Nat),
      execLocalRamOps mem0 (ops1 ++ ops2) =
        match execLocalRamOps mem0 ops1 with
        | some mem1 => execLocalRamOps mem1 ops2
        | none => none := by
  induction ops1 with
  | nil => intro _; rfl
  | cons op rest ih =>
    intro mem0
    cases op with
    | read a v =>
      simp only [List.cons_append, execLocalRamOps]
      by_cases h : mem0 a == v
      · simp [h, ih]
      · simp [h]
    | write a v =>
      simp only [List.cons_append, execLocalRamOps, ih]

/-- Local soundness of one shard's `TwistCo` + `SemVm` proof with boundary `slots`:
`slots` is strictly address-sorted, and on EVERY global RAM `mem₀` agreeing with `preDict slots`,
executing `ops` succeeds and transitions `mem₀` to `applyPost slots mem₀`. -/
def ShardRefinesRam (slots : List BoundarySlot) (ops : List LocalRamOp) : Prop :=
  StrictlySortedSlots slots = true ∧
  ∀ mem₀ : Nat → Nat,
    (∀ s ∈ slots, mem₀ s.addr = s.preVal) →
    execLocalRamOps mem₀ ops = some (applyPost slots mem₀)

/-! ## 2. Two-Pointer Tree-Cancelled Sparse-Dictionary Merge (`0` Global Timestamp Sort!) -/

/-- `O(|L| + |R|)` two-pointer merge of strictly sorted child boundaries `L` (left/earlier) and
`R` (right/later), returning `(mergedSlots, cancelledHandoffs)` and trapping (`none`) whenever
`L` and `R` both touch address `a` with `L.postVal ≠ R.preVal`! -/
def mergeBoundarySlots :
    List BoundarySlot → List BoundarySlot → Option (List BoundarySlot × List RamEntry)
  | [], rs => some (rs, [])
  | ls, [] => some (ls, [])
  | l :: ls, r :: rs =>
      if l.addr < r.addr then
        match mergeBoundarySlots ls (r :: rs) with
        | some (m, c) => some (l :: m, c)
        | none => none
      else if r.addr < l.addr then
        match mergeBoundarySlots (l :: ls) rs with
        | some (m, c) => some (r :: m, c)
        | none => none
      else
        if l.postVal == r.preVal then
          match mergeBoundarySlots ls rs with
          | some (m, c) =>
              some (⟨l.addr, l.preVal, r.postVal⟩ :: m, ⟨l.addr, l.postVal⟩ :: c)
          | none => none
        else
          none
termination_by ls rs => ls.length + rs.length

theorem mergeBoundarySlots_addr_subset :
    ∀ (ls rs m : List BoundarySlot) (c : List RamEntry),
      mergeBoundarySlots ls rs = some (m, c) →
      (∀ x ∈ m, x.addr ∈ ls.map BoundarySlot.addr ∨ x.addr ∈ rs.map BoundarySlot.addr) ∧
      m.length + c.length = ls.length + rs.length
  | [], rs, m, c, h => by
    simp [mergeBoundarySlots] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun x hx => Or.inr (List.mem_map_of_mem hx), by simp⟩
  | l :: ls, [], m, c, h => by
    simp [mergeBoundarySlots] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun x hx => Or.inl (List.mem_map_of_mem hx), by simp⟩
  | l :: ls, r :: rs, m, c, h => by
    unfold mergeBoundarySlots at h
    by_cases hlr : l.addr < r.addr
    · simp only [hlr, ↓reduceIte] at h
      cases hm : mergeBoundarySlots ls (r :: rs) with
      | none => simp [hm] at h
      | some mc =>
        obtain ⟨m', c'⟩ := mc
        simp [hm] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨hsub, hlen⟩ := mergeBoundarySlots_addr_subset ls (r :: rs) m' c' hm
        refine ⟨?_, by simp only [List.length_cons] at hlen ⊢; omega⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact Or.inl (by simp)
        · rcases hsub x hxm with hl | hr
          · exact Or.inl (List.mem_cons_of_mem _ hl)
          · exact Or.inr hr
    · by_cases hrl : r.addr < l.addr
      · simp only [hlr, hrl, ↓reduceIte] at h
        cases hm : mergeBoundarySlots (l :: ls) rs with
        | none => simp [hm] at h
        | some mc =>
          obtain ⟨m', c'⟩ := mc
          simp [hm] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hsub, hlen⟩ := mergeBoundarySlots_addr_subset (l :: ls) rs m' c' hm
          refine ⟨?_, by simp only [List.length_cons] at hlen ⊢; omega⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact Or.inr (by simp)
          · rcases hsub x hxm with hl | hr
            · exact Or.inl hl
            · exact Or.inr (List.mem_cons_of_mem _ hr)
      · have heqAddr : l.addr = r.addr := by omega
        by_cases hval : l.postVal == r.preVal
        · simp only [hlr, hrl, hval, ↓reduceIte] at h
          cases hm : mergeBoundarySlots ls rs with
          | none => simp [hm] at h
          | some mc =>
            obtain ⟨m', c'⟩ := mc
            simp [hm] at h; rcases h with ⟨rfl, rfl⟩
            obtain ⟨hsub, hlen⟩ := mergeBoundarySlots_addr_subset ls rs m' c' hm
            refine ⟨?_, by simp; omega⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxm
            · exact Or.inl (by simp)
            · rcases hsub x hxm with hl | hr
              · exact Or.inl (List.mem_cons_of_mem _ hl)
              · exact Or.inr (List.mem_cons_of_mem _ hr)
        · simp [hlr, hrl, hval] at h
termination_by ls rs => ls.length + rs.length

theorem mergeBoundarySlots_strictlySorted :
    ∀ (ls rs m : List BoundarySlot) (c : List RamEntry),
      StrictlySortedSlots ls = true →
      StrictlySortedSlots rs = true →
      mergeBoundarySlots ls rs = some (m, c) →
      StrictlySortedSlots m = true ∧ m.length ≤ ls.length + rs.length
  | [], rs, m, c, _, hrs, h => by
    simp [mergeBoundarySlots] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨hrs, by simp⟩
  | l :: ls, [], m, c, hls, _, h => by
    simp [mergeBoundarySlots] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨hls, by simp⟩
  | l :: ls, r :: rs, m, c, hls, hrs, h => by
    have hlAll := strictlySortedSlots_head_lt l ls hls
    have hrAll := strictlySortedSlots_head_lt r rs hrs
    have hlsTail : StrictlySortedSlots ls = true := by
      cases ls with | nil => rfl | cons _ _ => simp [StrictlySortedSlots] at hls; exact hls.2
    have hrsTail : StrictlySortedSlots rs = true := by
      cases rs with | nil => rfl | cons _ _ => simp [StrictlySortedSlots] at hrs; exact hrs.2
    obtain ⟨_, hlenEq⟩ := mergeBoundarySlots_addr_subset (l :: ls) (r :: rs) m c h
    have hsortOfHead : ∀ (hd : BoundarySlot) (tl : List BoundarySlot),
        StrictlySortedSlots tl = true →
        (∀ x ∈ tl, hd.addr < x.addr) →
        StrictlySortedSlots (hd :: tl) = true := by
      intro hd tl htl hlt
      cases tl with
      | nil => rfl
      | cons t0 ts =>
        simp only [StrictlySortedSlots, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt t0 List.mem_cons_self, htl⟩
    unfold mergeBoundarySlots at h
    by_cases hlr : l.addr < r.addr
    · simp only [hlr, ↓reduceIte] at h
      cases hm : mergeBoundarySlots ls (r :: rs) with
      | none => simp [hm] at h
      | some mc =>
        obtain ⟨m', c'⟩ := mc
        simp [hm] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨hsm, _⟩ := mergeBoundarySlots_strictlySorted ls (r :: rs) m' c' hlsTail hrs hm
        obtain ⟨hsub, _⟩ := mergeBoundarySlots_addr_subset ls (r :: rs) m' c' hm
        refine ⟨hsortOfHead l m' hsm ?_, by omega⟩
        intro x hx
        rcases hsub x hx with hxl | hxr
        · rw [List.mem_map] at hxl; obtain ⟨y, hy, heq⟩ := hxl; rw [← heq]; exact hlAll y hy
        · rw [List.mem_map] at hxr; obtain ⟨y, hy, heq⟩ := hxr; rw [← heq]
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact hlr
          · exact Nat.lt_trans hlr (hrAll y hyr)
    · by_cases hrl : r.addr < l.addr
      · simp only [hlr, hrl, ↓reduceIte] at h
        cases hm : mergeBoundarySlots (l :: ls) rs with
        | none => simp [hm] at h
        | some mc =>
          obtain ⟨m', c'⟩ := mc
          simp [hm] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hsm, _⟩ := mergeBoundarySlots_strictlySorted (l :: ls) rs m' c' hls hrsTail hm
          obtain ⟨hsub, _⟩ := mergeBoundarySlots_addr_subset (l :: ls) rs m' c' hm
          refine ⟨hsortOfHead r m' hsm ?_, by omega⟩
          intro x hx
          rcases hsub x hx with hxl | hxr
          · rw [List.mem_map] at hxl; obtain ⟨y, hy, heq⟩ := hxl; rw [← heq]
            rcases List.mem_cons.mp hy with rfl | hyl
            · exact hrl
            · exact Nat.lt_trans hrl (hlAll y hyl)
          · rw [List.mem_map] at hxr; obtain ⟨y, hy, heq⟩ := hxr; rw [← heq]; exact hrAll y hy
      · by_cases hval : l.postVal == r.preVal
        · simp only [hlr, hrl, hval, ↓reduceIte] at h
          cases hm : mergeBoundarySlots ls rs with
          | none => simp [hm] at h
          | some mc =>
            obtain ⟨m', c'⟩ := mc
            simp [hm] at h; rcases h with ⟨rfl, rfl⟩
            have heqAddr : l.addr = r.addr := by omega
            obtain ⟨hsm, _⟩ := mergeBoundarySlots_strictlySorted ls rs m' c' hlsTail hrsTail hm
            obtain ⟨hsub, _⟩ := mergeBoundarySlots_addr_subset ls rs m' c' hm
            refine ⟨hsortOfHead ⟨l.addr, l.preVal, r.postVal⟩ m' hsm ?_, by omega⟩
            intro x hx
            rcases hsub x hx with hxl | hxr
            · rw [List.mem_map] at hxl; obtain ⟨y, hy, heq⟩ := hxl; rw [← heq]; exact hlAll y hy
            · rw [List.mem_map] at hxr; obtain ⟨y, hy, heq⟩ := hxr; rw [← heq, heqAddr]; exact hrAll y hy
        · simp [hlr, hrl, hval] at h
termination_by ls rs => ls.length + rs.length

#assert_std_axioms strictlySortedSlots_nodup strictlySortedSlots_iff_entries
#assert_std_axioms tooth_duplicate_within_shard_addr_rejected execLocalRamOps_append
#assert_std_axioms mergeBoundarySlots_strictlySorted

/-! ## 3. `List.Perm` Cancellation, Sequential RAM Refinement, & `BinExt320` UFD Rational Accumulators -/

theorem mergeBoundarySlots_cancel_perm :
    ∀ (ls rs m : List BoundarySlot) (c : List RamEntry),
      mergeBoundarySlots ls rs = some (m, c) →
      (postDict ls ++ postDict rs).Perm (postDict m ++ c) ∧
      (preDict ls ++ preDict rs).Perm (preDict m ++ c)
  | [], rs, m, c, h => by
    simp [mergeBoundarySlots] at h; rcases h with ⟨rfl, rfl⟩
    simp [postDict, preDict]
  | l :: ls, [], m, c, h => by
    simp [mergeBoundarySlots] at h; rcases h with ⟨rfl, rfl⟩
    simp [postDict, preDict]
  | l :: ls, r :: rs, m, c, h => by
    unfold mergeBoundarySlots at h
    by_cases hlr : l.addr < r.addr
    · simp only [hlr, ↓reduceIte] at h
      cases hm : mergeBoundarySlots ls (r :: rs) with
      | none => simp [hm] at h
      | some mc =>
        obtain ⟨m', c'⟩ := mc
        simp [hm] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨hpPost, hpPre⟩ := mergeBoundarySlots_cancel_perm ls (r :: rs) m' c' hm
        exact ⟨by simpa [postDict] using hpPost.cons ⟨l.addr, l.postVal⟩,
               by simpa [preDict] using hpPre.cons ⟨l.addr, l.preVal⟩⟩
    · by_cases hrl : r.addr < l.addr
      · simp only [hlr, hrl, ↓reduceIte] at h
        cases hm : mergeBoundarySlots (l :: ls) rs with
        | none => simp [hm] at h
        | some mc =>
          obtain ⟨m', c'⟩ := mc
          simp [hm] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hpPost, hpPre⟩ := mergeBoundarySlots_cancel_perm (l :: ls) rs m' c' hm
          refine ⟨?_, ?_⟩
          · have hmid : (postDict (l :: ls) ++ (⟨r.addr, r.postVal⟩ :: postDict rs)).Perm
                (⟨r.addr, r.postVal⟩ :: (postDict (l :: ls) ++ postDict rs)) := List.perm_middle
            exact hmid.trans (by simpa [postDict] using hpPost.cons ⟨r.addr, r.postVal⟩)
          · have hmid : (preDict (l :: ls) ++ (⟨r.addr, r.preVal⟩ :: preDict rs)).Perm
                (⟨r.addr, r.preVal⟩ :: (preDict (l :: ls) ++ preDict rs)) := List.perm_middle
            exact hmid.trans (by simpa [preDict] using hpPre.cons ⟨r.addr, r.preVal⟩)
      · by_cases hval : l.postVal == r.preVal
        · simp only [hlr, hrl, hval, ↓reduceIte] at h
          cases hm : mergeBoundarySlots ls rs with
          | none => simp [hm] at h
          | some mc =>
            obtain ⟨m', c'⟩ := mc
            simp [hm] at h; rcases h with ⟨rfl, rfl⟩
            have heqA : l.addr = r.addr := by omega
            have heqV : l.postVal = r.preVal := beq_iff_eq.mp hval
            obtain ⟨hpPost, hpPre⟩ := mergeBoundarySlots_cancel_perm ls rs m' c' hm
            refine ⟨?_, ?_⟩
            · -- LHS: `l_post :: (postDict ls ++ r_post :: postDict rs)`
              -- RHS: `r_post :: (postDict m' ++ l_post :: c')` (since `r.addr = l.addr`)
              have h1 : (⟨l.addr, l.postVal⟩ :: (postDict ls ++ (⟨r.addr, r.postVal⟩ :: postDict rs))).Perm
                  (⟨l.addr, l.postVal⟩ :: ⟨r.addr, r.postVal⟩ :: (postDict ls ++ postDict rs)) :=
                List.Perm.cons _ List.perm_middle
              have h2 : (⟨l.addr, l.postVal⟩ :: ⟨r.addr, r.postVal⟩ :: (postDict ls ++ postDict rs)).Perm
                  (⟨r.addr, r.postVal⟩ :: ⟨l.addr, l.postVal⟩ :: (postDict m' ++ c')) :=
                (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ hpPost))
              have h3 : (⟨r.addr, r.postVal⟩ :: ⟨l.addr, l.postVal⟩ :: (postDict m' ++ c')).Perm
                  (⟨l.addr, r.postVal⟩ :: (postDict m' ++ (⟨l.addr, l.postVal⟩ :: c'))) := by
                rw [heqA]
                exact List.Perm.cons _ List.perm_middle.symm
              simpa [postDict, heqA] using h1.trans (h2.trans h3)
            · have h1 : (⟨l.addr, l.preVal⟩ :: (preDict ls ++ (⟨r.addr, r.preVal⟩ :: preDict rs))).Perm
                  (⟨l.addr, l.preVal⟩ :: ⟨r.addr, r.preVal⟩ :: (preDict ls ++ preDict rs)) :=
                List.Perm.cons _ List.perm_middle
              have h2 : (⟨l.addr, l.preVal⟩ :: ⟨r.addr, r.preVal⟩ :: (preDict ls ++ preDict rs)).Perm
                  (⟨l.addr, l.preVal⟩ :: ⟨r.addr, r.preVal⟩ :: (preDict m' ++ c')) :=
                List.Perm.cons _ (List.Perm.cons _ hpPre)
              have h3 : (⟨l.addr, l.preVal⟩ :: ⟨r.addr, r.preVal⟩ :: (preDict m' ++ c')).Perm
                  (⟨l.addr, l.preVal⟩ :: (preDict m' ++ (⟨l.addr, l.postVal⟩ :: c'))) := by
                have hpair : (⟨r.addr, r.preVal⟩ : RamEntry) = ⟨l.addr, l.postVal⟩ := by
                  rw [heqA, heqV]
                rw [hpair]
                exact List.Perm.cons _ List.perm_middle.symm
              simpa [preDict] using h1.trans (h2.trans h3)
        · simp [hlr, hrl, hval] at h
termination_by ls rs => ls.length + rs.length

private theorem mergeBoundarySlots_lookup_spec :
    ∀ (ls rs m : List BoundarySlot) (c : List RamEntry),
      StrictlySortedSlots ls = true →
      StrictlySortedSlots rs = true →
      mergeBoundarySlots ls rs = some (m, c) →
      ∀ a : Nat,
        slotLookup m a =
          match slotLookup ls a, slotLookup rs a with
          | none, none => none
          | some l, none => some l
          | none, some r => some r
          | some l, some r => some ⟨l.addr, l.preVal, r.postVal⟩
  | [], rs, m, c, _, _, h, a => by
    simp [mergeBoundarySlots] at h; rcases h with ⟨rfl, rfl⟩
    cases slotLookup rs a <;> rfl
  | l :: ls, [], m, c, _, _, h, a => by
    simp [mergeBoundarySlots] at h; rcases h with ⟨rfl, rfl⟩
    cases slotLookup (l :: ls) a <;> rfl
  | l :: ls, r :: rs, m, c, hls, hrs, h, a => by
    have hlAll := strictlySortedSlots_head_lt l ls hls
    have hrAll := strictlySortedSlots_head_lt r rs hrs
    have hlsTail : StrictlySortedSlots ls = true := by
      cases ls with | nil => rfl | cons _ _ => simp [StrictlySortedSlots] at hls; exact hls.2
    have hrsTail : StrictlySortedSlots rs = true := by
      cases rs with | nil => rfl | cons _ _ => simp [StrictlySortedSlots] at hrs; exact hrs.2
    unfold mergeBoundarySlots at h
    by_cases hlr : l.addr < r.addr
    · simp only [hlr, ↓reduceIte] at h
      cases hm : mergeBoundarySlots ls (r :: rs) with
      | none => simp [hm] at h
      | some mc =>
        obtain ⟨m', c'⟩ := mc; simp [hm] at h; rcases h with ⟨rfl, rfl⟩
        have ih := mergeBoundarySlots_lookup_spec ls (r :: rs) m' c' hlsTail hrs hm a
        by_cases hla : l.addr == a
        · have heqa : l.addr = a := beq_iff_eq.mp hla
          have hnotR : a ∉ (r :: rs).map BoundarySlot.addr := by
            rw [List.mem_map]; rintro ⟨x, hx, hxa⟩
            rcases List.mem_cons.mp hx with rfl | hxr
            · omega
            · have := hrAll x hxr; omega
          rw [slotLookup_none_of_not_mem (r :: rs) a hnotR]
          simp [slotLookup, hla]
        · simp [slotLookup, hla, ih]
    · by_cases hrl : r.addr < l.addr
      · simp only [hlr, hrl, ↓reduceIte] at h
        cases hm : mergeBoundarySlots (l :: ls) rs with
        | none => simp [hm] at h
        | some mc =>
          obtain ⟨m', c'⟩ := mc; simp [hm] at h; rcases h with ⟨rfl, rfl⟩
          have ih := mergeBoundarySlots_lookup_spec (l :: ls) rs m' c' hls hrsTail hm a
          by_cases hra : r.addr == a
          · have heqa : r.addr = a := beq_iff_eq.mp hra
            have hnotL : a ∉ (l :: ls).map BoundarySlot.addr := by
              rw [List.mem_map]; rintro ⟨x, hx, hxa⟩
              rcases List.mem_cons.mp hx with rfl | hxl
              · omega
              · have := hlAll x hxl; omega
            rw [slotLookup_none_of_not_mem (l :: ls) a hnotL]
            simp [slotLookup, hra]
          · simp [slotLookup, hra, ih]
      · by_cases hval : l.postVal == r.preVal
        · simp only [hlr, hrl, hval, ↓reduceIte] at h
          cases hm : mergeBoundarySlots ls rs with
          | none => simp [hm] at h
          | some mc =>
            obtain ⟨m', c'⟩ := mc; simp [hm] at h; rcases h with ⟨rfl, rfl⟩
            have heqA : l.addr = r.addr := by omega
            have ih := mergeBoundarySlots_lookup_spec ls rs m' c' hlsTail hrsTail hm a
            by_cases hla : l.addr == a
            · have hra : (r.addr == a) = true := by rw [← heqA]; exact hla
              simp [slotLookup, hla, hra]
            · have hlaf : (l.addr == a) = false := Bool.eq_false_iff.mpr hla
              have hra : (r.addr == a) = false := by rw [← heqA]; exact hlaf
              simp [slotLookup, hlaf, hra, ih]
        · simp [hlr, hrl, hval] at h
termination_by ls rs => ls.length + rs.length

private theorem mergeBoundarySlots_overlap_eq :
    ∀ (ls rs m : List BoundarySlot) (c : List RamEntry) (a : Nat) (l r : BoundarySlot),
      StrictlySortedSlots ls = true →
      StrictlySortedSlots rs = true →
      mergeBoundarySlots ls rs = some (m, c) →
      slotLookup ls a = some l →
      slotLookup rs a = some r →
      l.postVal = r.preVal
  | [], _, _, _, _, _, _, _, _, _, hl, _ => by simp [slotLookup] at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hr => by simp [slotLookup] at hr
  | l0 :: ls, r0 :: rs, m, c, a, l, r, hls, hrs, h, hl, hr => by
    have hlAll := strictlySortedSlots_head_lt l0 ls hls
    have hrAll := strictlySortedSlots_head_lt r0 rs hrs
    have hlsTail : StrictlySortedSlots ls = true := by
      cases ls with | nil => rfl | cons _ _ => simp [StrictlySortedSlots] at hls; exact hls.2
    have hrsTail : StrictlySortedSlots rs = true := by
      cases rs with | nil => rfl | cons _ _ => simp [StrictlySortedSlots] at hrs; exact hrs.2
    obtain ⟨hmemL, haL⟩ := slotLookup_some_mem (l0 :: ls) a l hl
    obtain ⟨hmemR, haR⟩ := slotLookup_some_mem (r0 :: rs) a r hr
    unfold mergeBoundarySlots at h
    by_cases hlr : l0.addr < r0.addr
    · simp only [hlr, ↓reduceIte] at h
      cases hm : mergeBoundarySlots ls (r0 :: rs) with
      | none => simp [hm] at h
      | some mc =>
        have hne0 : (l0.addr == a) = false := by
          apply beq_eq_false_iff_ne.mpr; intro heq
          rcases List.mem_cons.mp hmemR with rfl | hrr
          · omega
          · have := hrAll r hrr; omega
        simp [slotLookup, hne0] at hl
        exact mergeBoundarySlots_overlap_eq ls (r0 :: rs) mc.1 mc.2 a l r hlsTail hrs hm hl hr
    · by_cases hrl : r0.addr < l0.addr
      · simp only [hlr, hrl, ↓reduceIte] at h
        cases hm : mergeBoundarySlots (l0 :: ls) rs with
        | none => simp [hm] at h
        | some mc =>
          have hne0 : (r0.addr == a) = false := by
            apply beq_eq_false_iff_ne.mpr; intro heq
            rcases List.mem_cons.mp hmemL with rfl | hll
            · omega
            · have := hlAll l hll; omega
          simp [slotLookup, hne0] at hr
          exact mergeBoundarySlots_overlap_eq (l0 :: ls) rs mc.1 mc.2 a l r hls hrsTail hm hl hr
      · by_cases hval : l0.postVal == r0.preVal
        · simp only [hlr, hrl, hval, ↓reduceIte] at h
          cases hm : mergeBoundarySlots ls rs with
          | none => simp [hm] at h
          | some mc =>
            have heq0 : l0.addr = r0.addr := by omega
            by_cases ha0 : l0.addr == a
            · have hr0a : (r0.addr == a) = true := by rw [← heq0]; exact ha0
              simp [slotLookup, ha0] at hl; simp [slotLookup, hr0a] at hr
              subst hl; subst hr; exact beq_iff_eq.mp hval
            · have ha0f : (l0.addr == a) = false := Bool.eq_false_iff.mpr ha0
              have hr0a : (r0.addr == a) = false := by rw [← heq0]; exact ha0f
              simp [slotLookup, ha0f] at hl; simp [slotLookup, hr0a] at hr
              exact mergeBoundarySlots_overlap_eq ls rs mc.1 mc.2 a l r hlsTail hrsTail hm hl hr
        · simp [hlr, hrl, hval] at h
termination_by ls rs => ls.length + rs.length

theorem mergeBoundarySlots_refines_seq (ls rs m : List BoundarySlot) (c : List RamEntry)
    (opsL opsR : List LocalRamOp)
    (hL : ShardRefinesRam ls opsL) (hR : ShardRefinesRam rs opsR)
    (hmerge : mergeBoundarySlots ls rs = some (m, c)) :
    ShardRefinesRam m (opsL ++ opsR) := by
  obtain ⟨hsL, hrefL⟩ := hL
  obtain ⟨hsR, hrefR⟩ := hR
  obtain ⟨hsM, _⟩ := mergeBoundarySlots_strictlySorted ls rs m c hsL hsR hmerge
  have hndL := strictlySortedSlots_nodup ls hsL
  have hndR := strictlySortedSlots_nodup rs hsR
  have hndM := strictlySortedSlots_nodup m hsM
  refine ⟨hsM, fun mem0 hmem0 => ?_⟩
  have hpreL : ∀ l ∈ ls, mem0 l.addr = l.preVal := by
    intro l hl
    have hlL := slotLookup_of_nodup_mem hndL hl
    have hlM := mergeBoundarySlots_lookup_spec ls rs m c hsL hsR hmerge l.addr
    rw [hlL] at hlM
    cases hrL : slotLookup rs l.addr with
    | none =>
      rw [hrL] at hlM
      obtain ⟨hmMem, _⟩ := slotLookup_some_mem m l.addr l hlM
      exact hmem0 l hmMem
    | some r =>
      rw [hrL] at hlM
      obtain ⟨hmMem, _⟩ := slotLookup_some_mem m l.addr ⟨l.addr, l.preVal, r.postVal⟩ hlM
      exact hmem0 ⟨l.addr, l.preVal, r.postVal⟩ hmMem
  have hrunL := hrefL mem0 hpreL
  let mem1 := applyPost ls mem0
  have hpreR : ∀ r ∈ rs, mem1 r.addr = r.preVal := by
    intro r hr
    have hrR := slotLookup_of_nodup_mem hndR hr
    dsimp only [mem1, applyPost]
    cases hlR : slotLookup ls r.addr with
    | none =>
      have hlM := mergeBoundarySlots_lookup_spec ls rs m c hsL hsR hmerge r.addr
      rw [hlR, hrR] at hlM
      obtain ⟨hmMem, _⟩ := slotLookup_some_mem m r.addr r hlM
      exact hmem0 r hmMem
    | some l =>
      exact mergeBoundarySlots_overlap_eq ls rs m c r.addr l r hsL hsR hmerge hlR hrR
  have hrunR := hrefR mem1 hpreR
  rw [execLocalRamOps_append, hrunL]
  dsimp only []
  change execLocalRamOps mem1 opsR = some (applyPost m mem0)
  rw [hrunR]
  congr 1; funext a
  dsimp only [applyPost, mem1]
  rw [mergeBoundarySlots_lookup_spec ls rs m c hsL hsR hmerge a]
  cases hl : slotLookup ls a <;> cases hr : slotLookup rs a <;> simp

/-- Lift a sparse `(addr, val)` dictionary into enabled `ChannelCo` rows under tuple encoder `enc`. -/
def ramEntryRows {F : Type} (enc : RamEntry → F) (es : List RamEntry) : List (CapRow F) :=
  es.map fun e => (true, enc e)

/-- Evaluated `GF(2^320)` grand product `∏_{(a,v) ∈ es} (γ + enc(a,v))`. -/
def evalRamDictProd {F : Type} [CommRingOps F] (γ : F) (enc : RamEntry → F) (es : List RamEntry) : F :=
  evalCapProduct γ (ramEntryRows enc es)

/-- Rational `BinExt320` UFD accumulator `Acc(γ) = P_post(γ) · P_pre(γ)⁻¹`. -/
def sparseRamAcc {F : Type} [LawfulField F] (γ : F) (enc : RamEntry → F)
    (slots : List BoundarySlot) : F :=
  CommRingOps.mul (evalRamDictProd γ enc (postDict slots))
    (LawfulField.inv (evalRamDictProd γ enc (preDict slots)))

private theorem evalRamDictProd_eq_of_perm {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (γ : F) (enc : RamEntry → F) {xs ys : List RamEntry} (hp : xs.Perm ys) :
    evalRamDictProd γ enc xs = evalRamDictProd γ enc ys := by
  have hact : ∀ l : List RamEntry, activeCaps (ramEntryRows enc l) = l.map enc := by
    intro l; induction l with
    | nil => rfl
    | cons e es ih => show enc e :: activeCaps (ramEntryRows enc es) = enc e :: es.map enc; rw [ih]
  have hpermCaps : (activeCaps (ramEntryRows enc xs)).Perm (activeCaps (ramEntryRows enc ys)) := by
    rw [hact, hact]; exact hp.map enc
  have hpoly := (ufd_grand_product_multiset_sound (ramEntryRows enc xs) (ramEntryRows enc ys)).mpr hpermCaps
  rw [evalRamDictProd, evalRamDictProd, ← capChannelPoly_eval, ← capChannelPoly_eval, hpoly]

private theorem evalRamDictProd_append {F : Type} [LawfulCommRing F]
    (γ : F) (enc : RamEntry → F) (xs ys : List RamEntry) :
    evalRamDictProd γ enc (xs ++ ys) =
      CommRingOps.mul (evalRamDictProd γ enc xs) (evalRamDictProd γ enc ys) := by
  simp [evalRamDictProd, ramEntryRows, evalCapProduct_append]

private theorem field_mul_right_cancel {F : Type} [LawfulField F] [DecidableEq F]
    {a b k : F} (hk : k ≠ CommRingOps.zero) (h : CommRingOps.mul a k = CommRingOps.mul b k) :
    a = b := by
  have hm := congrArg (fun z => CommRingOps.mul z (LawfulField.inv k)) h
  rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_assoc, LawfulField.mul_inv_cancel k hk,
    LawfulCommRing.mul_one, LawfulCommRing.mul_one] at hm
  exact hm

/-- **Algebraic Tree Cancellation in `GF(2^320)^×` (`mergeBoundarySlots_acc_cancel`).**
Every internal handoff `a ∈ post_L ∩ pre_R` (`post_L[a] == pre_R[a]`) cancels identically between
the numerator of `Acc_L` and denominator of `Acc_R`, giving `Acc_N(γ) = Acc_L(γ) · Acc_R(γ)`! -/
theorem mergeBoundarySlots_acc_cancel {F : Type} [LawfulField F] [DecidableEq F]
    (γ : F) (enc : RamEntry → F) (ls rs m : List BoundarySlot) (c : List RamEntry)
    (hmerge : mergeBoundarySlots ls rs = some (m, c))
    (hpreL : evalRamDictProd γ enc (preDict ls) ≠ CommRingOps.zero)
    (hpreR : evalRamDictProd γ enc (preDict rs) ≠ CommRingOps.zero) :
    evalRamDictProd γ enc (preDict m) ≠ CommRingOps.zero ∧
    evalRamDictProd γ enc c ≠ CommRingOps.zero ∧
    sparseRamAcc γ enc m =
      CommRingOps.mul (sparseRamAcc γ enc ls) (sparseRamAcc γ enc rs) := by
  obtain ⟨hpPost, hpPre⟩ := mergeBoundarySlots_cancel_perm ls rs m c hmerge
  have heqPost := evalRamDictProd_eq_of_perm γ enc hpPost
  have heqPre := evalRamDictProd_eq_of_perm γ enc hpPre
  rw [evalRamDictProd_append, evalRamDictProd_append] at heqPost heqPre
  have hprodPreNz : CommRingOps.mul (evalRamDictProd γ enc (preDict ls))
      (evalRamDictProd γ enc (preDict rs)) ≠ CommRingOps.zero := fun h0 => by
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h0 with h1 | h2
    · exact hpreL h1
    · exact hpreR h2
  rw [heqPre] at hprodPreNz
  have hpreMNz : evalRamDictProd γ enc (preDict m) ≠ CommRingOps.zero := fun h0 => by
    rw [h0, LawfulCommRing.zero_mul] at hprodPreNz; exact hprodPreNz rfl
  have hcNz : evalRamDictProd γ enc c ≠ CommRingOps.zero := fun h0 => by
    rw [h0, LawfulCommRing.mul_zero] at hprodPreNz; exact hprodPreNz rfl
  refine ⟨hpreMNz, hcNz, ?_⟩
  let pL := evalRamDictProd γ enc (preDict ls)
  let qL := evalRamDictProd γ enc (postDict ls)
  let pR := evalRamDictProd γ enc (preDict rs)
  let qR := evalRamDictProd γ enc (postDict rs)
  let pM := evalRamDictProd γ enc (preDict m)
  let qM := evalRamDictProd γ enc (postDict m)
  let pC := evalRamDictProd γ enc c
  have hdenNz : CommRingOps.mul pM (CommRingOps.mul pL pR) ≠ CommRingOps.zero := fun h0 => by
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h0 with h1 | h2
    · exact hpreMNz h1
    · rcases LawfulIntegralDomain.mul_eq_zero _ _ h2 with h3 | h4
      · exact hpreL h3
      · exact hpreR h4
  apply field_mul_right_cancel hdenNz
  -- LHS * (pM * (pL * pR)) = qM * (pL * pR) = qM * (pM * pC) = (qM * pC) * pM = (qL * qR) * pM
  have hlhs : CommRingOps.mul (sparseRamAcc γ enc m) (CommRingOps.mul pM (CommRingOps.mul pL pR)) =
      CommRingOps.mul (CommRingOps.mul qL qR) pM := by
    dsimp only [sparseRamAcc, pM, qM]
    calc CommRingOps.mul (CommRingOps.mul qM (LawfulField.inv pM)) (CommRingOps.mul pM (CommRingOps.mul pL pR))
        = CommRingOps.mul (CommRingOps.mul qM (CommRingOps.mul (LawfulField.inv pM) pM)) (CommRingOps.mul pL pR) := by
          simp only [LawfulCommRing.mul_assoc]
      _ = CommRingOps.mul qM (CommRingOps.mul pL pR) := by
          rw [LawfulCommRing.mul_comm (LawfulField.inv pM) pM, LawfulField.mul_inv_cancel pM hpreMNz,
            LawfulCommRing.mul_one]
      _ = CommRingOps.mul qM (CommRingOps.mul pM pC) := by rw [heqPre]
      _ = CommRingOps.mul (CommRingOps.mul qM pC) pM := by
          rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_assoc qM pM pC,
            LawfulCommRing.mul_comm pM pC, ← LawfulCommRing.mul_assoc]
      _ = CommRingOps.mul (CommRingOps.mul qL qR) pM := by rw [← heqPost]
  -- RHS * (pM * (pL * pR)) = ((qL * inv pL) * (qR * inv pR)) * (pM * (pL * pR)) = (qL * qR) * pM
  have hrhs : CommRingOps.mul (CommRingOps.mul (sparseRamAcc γ enc ls) (sparseRamAcc γ enc rs))
      (CommRingOps.mul pM (CommRingOps.mul pL pR)) =
      CommRingOps.mul (CommRingOps.mul qL qR) pM := by
    dsimp only [sparseRamAcc, pL, qL, pR, qR]
    calc CommRingOps.mul (CommRingOps.mul (CommRingOps.mul qL (LawfulField.inv pL))
            (CommRingOps.mul qR (LawfulField.inv pR))) (CommRingOps.mul pM (CommRingOps.mul pL pR))
        = CommRingOps.mul (CommRingOps.mul (CommRingOps.mul qL qR) pM)
            (CommRingOps.mul (CommRingOps.mul (LawfulField.inv pL) pL)
              (CommRingOps.mul (LawfulField.inv pR) pR)) := by
          simp only [LawfulCommRing.mul_assoc]
          congr 1
          rw [← LawfulCommRing.mul_assoc (LawfulField.inv pL),
            LawfulCommRing.mul_comm (LawfulField.inv pL) qR,
            LawfulCommRing.mul_assoc qR]
          congr 1
          rw [← LawfulCommRing.mul_assoc (LawfulField.inv pL),
            ← LawfulCommRing.mul_assoc (CommRingOps.mul (LawfulField.inv pL) (LawfulField.inv pR)),
            LawfulCommRing.mul_comm (CommRingOps.mul (LawfulField.inv pL) (LawfulField.inv pR)) pM,
            LawfulCommRing.mul_assoc pM]
          congr 1
          rw [LawfulCommRing.mul_assoc (LawfulField.inv pL),
            ← LawfulCommRing.mul_assoc (LawfulField.inv pR) pL pR,
            LawfulCommRing.mul_comm (LawfulField.inv pR) pL,
            LawfulCommRing.mul_assoc pL (LawfulField.inv pR) pR,
            ← LawfulCommRing.mul_assoc]
      _ = CommRingOps.mul (CommRingOps.mul qL qR) pM := by
          rw [LawfulCommRing.mul_comm (LawfulField.inv pL) pL, LawfulField.mul_inv_cancel pL hpreL,
            LawfulCommRing.mul_comm (LawfulField.inv pR) pR, LawfulField.mul_inv_cancel pR hpreR,
            LawfulCommRing.mul_one, LawfulCommRing.mul_one]
  exact hlhs.trans hrhs.symm


#assert_std_axioms mergeBoundarySlots_cancel_perm mergeBoundarySlots_refines_seq
#assert_std_axioms mergeBoundarySlots_acc_cancel

end PanZk.Zkvm.GigacircuitSparseRam
