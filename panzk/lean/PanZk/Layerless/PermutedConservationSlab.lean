import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Compiler.SlabGadgets
import PanZk.Layerless.ConservationKernel

/-!
# `PanZk.Layerless.PermutedConservationSlab` — `2K`-Leg Multiset Permutation + Strict-Run 128-Bit Conservation `SlabCircuit`

Closes `LAYERLESS-EXPERIMENTAL.md §3 / §11 #3`: composes an `O(K)` `SelfShout` multiset
permutation check over `2K = 8` unsorted turn legs directly in front of the strict-run 128-bit
conservation scan inside a single Lean-authored `SlabCircuit` (`SLBC` v1).

## Architecture (`K = 4`, `2K = 8` legs)
* **Public I/O (`27` words):**
  * words `0, 1, 2`: issuance target `(sp, mint, burn)` (`Target.fee native fee` is `(native, 0, fee)`);
  * words `3 .. 26`: `8` unsorted input legs `(asset_u, amt_u, isOut_u)` stored contiguously as
    `SelfShout` table `0` (`.witnessSlice 3`, `addrBits = 3`, `tupleWords = 3`).
* **Permutation witnesses & `SelfShout` bijection (`24` reads, `O(K)`):**
  * Table `1` (`.witnessSlice 27`, `addrBits = 3`, `tupleWords = 1`): permutation indices `perm[0..7]`.
  * Table `2` (`.witnessSlice 35`, `addrBits = 3`, `tupleWords = 1`): inverse indices `perm_inv[0..7]`.
  * `8` reads of Table `0` at `perm[s]` populate `sorted[s] = unsorted[perm[s]]`;
  * `8` reads of Table `2` at `perm[s]` enforce `perm_inv[perm[s]] = s`;
  * `8` reads of Table `1` at `perm_inv[u]` enforce `perm[perm_inv[u]] = u`.
* **Strict-run 128-bit conservation scan (`8` steps):**
  * Accumulates `(credLo, credHi)` and `(debLo, debHi)` with explicit 64-bit carry-out and
    no-overflow high-word addition (`SlabGadgets.addNoOverflowRows`), so `8` legs plus `mint`/`burn`
    never wrap (`hi ≤ 9 < 2^64`).
  * Enforces canonical runs (`sameNext = 1 → asset_s = asset_{s+1}`;
    `sameNext = 0 → asset_s < asset_{s+1}` strictly), run cancellation against `(sp, mint, burn)`,
    and `¬seen → mint = burn` at the end.

## Main Results (`0 sorry`, `0 native_decide`)
* `permutedConservationSlab_wf`: well-formedness (`SlabCircuit.WF`).
* `permutedConservationSlab_fitsU32` & `permutedConservationSlab_roundtrip`: exact `SLBC` v1
  serialization roundtrip (`decodeSlabCircuitSlbc (encodeSlabCircuitSlbc _) = some _`).
* `permutedConservationSlab_sat_iff`: satisfiability of `permutedConservationSlab` on public
  `(tgt, unsorted)` holds **iff** the unsorted turn legs conserve every asset
  (`Conserves tgt (unsortedLegs unsorted)`).
-/

namespace PanZk.Layerless.PermutedConservation

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open PanZk.Layerless.Conservation

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## 1. Unsorted Leg Inputs & Public I/O Encoding -/

/-- A raw 64-bit turn leg prior to sorting (without a prover-chosen `sameNext` flag). -/
structure RawLeg where
  asset : BitVec 64
  amt : BitVec 64
  isOut : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A 64-bit issuance target `(sp, mint, burn)`. -/
structure RawTarget where
  sp : BitVec 64
  mint : BitVec 64
  burn : BitVec 64
  deriving DecidableEq, Repr, Inhabited

def RawTarget.toTarget (t : RawTarget) : Target :=
  ⟨t.sp.toNat, t.mint.toNat, t.burn.toNat⟩

def RawLeg.toLeg (l : RawLeg) (sameNext : Bool := false) : Leg :=
  ⟨l.asset.toNat, l.amt.toNat, l.isOut, sameNext⟩

/-- The `2K = 8` unsorted turn legs as a `List Leg` for `Conservation.Conserves`. -/
def unsortedLegs (unsorted : Fin 8 → RawLeg) : List Leg :=
  (List.range 8).map fun i =>
    if h : i < 8 then (unsorted ⟨i, h⟩).toLeg false else ⟨0, 0, false, false⟩

/-- Public I/O words (`27` words): `[sp, mint, burn]` followed by `8 × (asset, amt, isOut)`. -/
def encodePubIo (tgt : RawTarget) (unsorted : Fin 8 → RawLeg) : List (BitVec 64) :=
  [tgt.sp, tgt.mint, tgt.burn] ++
    (List.range 8).flatMap fun i =>
      if h : i < 8 then
        let l := unsorted ⟨i, h⟩
        [l.asset, l.amt, if l.isOut then 1#64 else 0#64]
      else [0#64, 0#64, 0#64]

/-! ## 2. Permutation Invariance of `Conservation.Conserves` -/

theorem credit_perm (a : Nat) {l₁ l₂ : List Leg} (h : l₁.Perm l₂) :
    credit a l₁ = credit a l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [credit, ih]
  | swap x y l => simp [credit]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem debit_perm (a : Nat) {l₁ l₂ : List Leg} (h : l₁.Perm l₂) :
    debit a l₁ = debit a l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [debit, ih]
  | swap x y l => simp [debit]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem credit_sameNext_irrel (a : Nat) :
    ∀ (l₁ l₂ : List Leg),
      l₁.length = l₂.length →
      (∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i].asset = l₂[i].asset ∧ l₁[i].amt = l₂[i].amt ∧ l₁[i].isOut = l₂[i].isOut) →
      credit a l₁ = credit a l₂
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    have h0 := heq 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hrest := credit_sameNext_irrel a xs ys (by simpa using hlen) (fun i h1 h2 => by
      have hi := heq (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
      simpa using hi)
    simp only [credit, h0.1, h0.2.1, h0.2.2, hrest]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem debit_sameNext_irrel (a : Nat) :
    ∀ (l₁ l₂ : List Leg),
      l₁.length = l₂.length →
      (∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i].asset = l₂[i].asset ∧ l₁[i].amt = l₂[i].amt ∧ l₁[i].isOut = l₂[i].isOut) →
      debit a l₁ = debit a l₂
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    have h0 := heq 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hrest := debit_sameNext_irrel a xs ys (by simpa using hlen) (fun i h1 h2 => by
      have hi := heq (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
      simpa using hi)
    simp only [debit, h0.1, h0.2.1, h0.2.2, hrest]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem conserves_of_perm (t : Target) {l₁ l₂ : List Leg} (h : l₁.Perm l₂) :
    Conserves t l₁ ↔ Conserves t l₂ := by
  unfold Conserves
  constructor
  · intro hc a; rw [← credit_perm a h, ← debit_perm a h]; exact hc a
  · intro hc a; rw [credit_perm a h, debit_perm a h]; exact hc a

/-! ## 3. Bijection ↔ `List.Perm` & Constructive Sorting Permutation (Core Lean) -/

private theorem list_perm_swap_idx {α : Type} :
    ∀ (l : List α) (idx : Nat) (h : idx < l.length) (y : α),
      (l ++ [y]).Perm (l.set idx y ++ [l[idx]])
  | [], idx, h, _ => by simp at h
  | a :: as, 0, _, y => by
    simp only [List.set_cons_zero, List.getElem_cons_zero, List.cons_append]
    have h1 : (a :: (as ++ [y])).Perm (a :: (y :: as)) :=
      List.Perm.cons a (List.perm_append_singleton y as)
    have h2 : (a :: y :: as).Perm (y :: a :: as) := List.Perm.swap y a as
    have h3 : (y :: a :: as).Perm (y :: (as ++ [a])) :=
      List.Perm.cons y (List.perm_append_singleton a as).symm
    exact h1.trans (h2.trans h3)
  | a :: as, idx + 1, h, y => by
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.cons_append]
    exact List.Perm.cons a (list_perm_swap_idx as idx (by simpa using h) y)

/-- A two-sided bijection `(p, q)` on `{0 ..< n}` induces a `List.Perm` on `List.range n`. -/
theorem map_perm_of_bij {α : Type} (f : Nat → α) :
    ∀ (n : Nat) (p q : Nat → Nat),
      (∀ i, i < n → p i < n) →
      (∀ j, j < n → q j < n) →
      (∀ i, i < n → q (p i) = i) →
      (∀ j, j < n → p (q j) = j) →
      ((List.range n).map (fun i => f (p i))).Perm ((List.range n).map f)
  | 0, _, _, _, _, _, _ => List.Perm.nil
  | n + 1, p, q, hp, hq, hqp, hpq => by
    let k := p n
    let idx := q n
    have hk : k < n + 1 := hp n (by omega)
    have hidx : idx < n + 1 := hq n (by omega)
    let p' : Nat → Nat := fun i => if i = idx then k else p i
    let q' : Nat → Nat := fun j => if j = k then idx else q j
    have hp' : ∀ i, i < n → p' i < n := by
      intro i hi
      dsimp only [p']
      by_cases hii : i = idx
      · rw [if_pos hii]
        by_cases hkn : k = n
        · have : idx = n := by
            have := hqp n (by omega)
            simpa [k, idx, hkn] using this
          omega
        · omega
      · rw [if_neg hii]
        have hpi : p i < n + 1 := hp i (by omega)
        by_cases hpin : p i = n
        · have := hqp i (by omega)
          rw [hpin] at this
          exact absurd this.symm hii
        · omega
    have hq' : ∀ j, j < n → q' j < n := by
      intro j hj
      dsimp only [q']
      by_cases hjk : j = k
      · rw [if_pos hjk]
        by_cases hidn : idx = n
        · have : k = n := by
            have := hpq n (by omega)
            simpa [k, idx, hidn] using this
          omega
        · omega
      · rw [if_neg hjk]
        have hqj : q j < n + 1 := hq j (by omega)
        by_cases hqjn : q j = n
        · have := hpq j (by omega)
          rw [hqjn] at this
          exact absurd this.symm hjk
        · omega
    have hqp' : ∀ i, i < n → q' (p' i) = i := by
      intro i hi
      dsimp only [p', q']
      by_cases hii : i = idx
      · simp [hii]
      · rw [if_neg hii]
        by_cases hpk : p i = k
        · have : i = n := by
            have h1 := hqp i (by omega)
            have h2 := hqp n (by omega)
            rw [← h1, hpk]; exact h2
          omega
        · rw [if_neg hpk]
          exact hqp i (by omega)
    have hpq' : ∀ j, j < n → p' (q' j) = j := by
      intro j hj
      dsimp only [p', q']
      by_cases hjk : j = k
      · simp [hjk]
      · rw [if_neg hjk]
        by_cases hqi : q j = idx
        · have : j = n := by
            have h1 := hpq j (by omega)
            have h2 := hpq n (by omega)
            rw [← h1, hqi]; exact h2
          omega
        · rw [if_neg hqi]
          exact hpq j (by omega)
    have ih := map_perm_of_bij f n p' q' hp' hq' hqp' hpq'
    rw [List.range_succ, List.map_append, List.map_append, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil]
    by_cases hidn : idx = n
    · have hkn : k = n := by
        have := hpq n (by omega)
        simpa [k, idx, hidn] using this
      have hmapEq : (List.range n).map (fun i => f (p i)) = (List.range n).map (fun i => f (p' i)) := by
        apply List.map_congr_left
        intro i hi
        have hin : i < n := List.mem_range.1 hi
        have hne : i ≠ idx := by omega
        simp [p', hne]
      rw [hmapEq, show p n = n from hkn]
      exact ih.append_right [f n]
    · have hidxLt : idx < n := by omega
      have hlen : ((List.range n).map (fun i => f (p i))).length = n := by simp
      have hswap := list_perm_swap_idx ((List.range n).map (fun i => f (p i))) idx (by omega) (f (p n))
      have hget : ((List.range n).map (fun i => f (p i)))[idx]'(by omega) = f n := by
        simp only [List.getElem_map, List.getElem_range]
        exact congrArg f (hpq n (by omega))
      have hset : ((List.range n).map (fun i => f (p i))).set idx (f (p n)) =
          (List.range n).map (fun i => f (p' i)) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hin : i < n := by simpa using h2
          by_cases hii : i = idx
          · subst hii
            simp [p', k]
          · simp [List.getElem_set_ne (Ne.symm hii), p', hii]
      rw [hget, hset] at hswap
      exact hswap.trans (ih.append_right [f n])

/-- Insertion sort on `(index, key)` pairs by `key`. -/
def insertByKey (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.2 ≤ y.2 then x :: y :: ys else y :: insertByKey x ys

def sortByKey : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertByKey x (sortByKey xs)

def SortedKeys : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.2 ≤ y.2 ∧ SortedKeys (y :: rest)

theorem insertByKey_perm (x : Nat × Nat) : ∀ l : List (Nat × Nat), (insertByKey x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertByKey
    by_cases h : x.2 ≤ y.2
    · rw [if_pos h]
    · rw [if_neg h]
      exact (List.Perm.cons y (insertByKey_perm x ys)).trans (List.Perm.swap x y ys)

theorem sortByKey_perm : ∀ l : List (Nat × Nat), (sortByKey l).Perm l
  | [] => List.Perm.nil
  | x :: xs => (insertByKey_perm x (sortByKey xs)).trans (List.Perm.cons x (sortByKey_perm xs))

theorem insertByKey_sorted (x : Nat × Nat) :
    ∀ {l : List (Nat × Nat)}, SortedKeys l → SortedKeys (insertByKey x l)
  | [], _ => trivial
  | [y], _ => by
    unfold insertByKey
    by_cases h : x.2 ≤ y.2
    · rw [if_pos h]; exact ⟨h, trivial⟩
    · rw [if_neg h]; exact ⟨by omega, trivial⟩
  | y :: z :: rest, hs => by
    unfold insertByKey
    by_cases hxy : x.2 ≤ y.2
    · rw [if_pos hxy]; exact ⟨hxy, hs⟩
    · rw [if_neg hxy]
      have ih := insertByKey_sorted x hs.2
      unfold insertByKey at ih ⊢
      by_cases hxz : x.2 ≤ z.2
      · rw [if_pos hxz] at ih ⊢
        exact ⟨by omega, ih⟩
      · rw [if_neg hxz] at ih ⊢
        exact ⟨hs.1, ih⟩

theorem sortByKey_sorted : ∀ l : List (Nat × Nat), SortedKeys (sortByKey l)
  | [] => trivial
  | x :: xs => insertByKey_sorted x (sortByKey_sorted xs)

theorem sortedKeys_adj :
    ∀ {l : List (Nat × Nat)}, SortedKeys l →
      ∀ (i : Nat) (hi : i + 1 < l.length), l[i].2 ≤ l[i + 1].2
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, hs, 0, _ => hs.1
  | _ :: y :: rest, hs, i + 1, hi =>
    sortedKeys_adj hs.2 i (by simpa using hi)

/-- Index of the first occurrence of `u` in `l` (defaults to `0`). -/
def findPos (u : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = u then 0 else 1 + findPos u xs

theorem findPos_spec (u : Nat) :
    ∀ {l : List Nat}, u ∈ l →
      ∃ h : findPos u l < l.length, l[findPos u l]'h = u
  | [], hm => nomatch hm
  | x :: xs, hm => by
    by_cases hxu : x = u
    · refine ⟨by simp [findPos, hxu], ?_⟩
      simp [findPos, hxu]
    · have hmem : u ∈ xs := by
        rcases List.mem_cons.1 hm with rfl | htail
        · exact absurd rfl hxu
        · exact htail
      obtain ⟨hpos, heq⟩ := findPos_spec u hmem
      refine ⟨by simp [findPos, hxu]; omega, ?_⟩
      simp only [findPos, hxu, ↓reduceIte]
      have hidx : 1 + findPos u xs = findPos u xs + 1 := Nat.add_comm 1 _
      simp only [hidx, List.getElem_cons_succ]
      exact heq

theorem getElem_eq_of_nodup {α : Type} :
    ∀ {l : List α} (_ : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: as, hnd, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) hnd.1
  | a :: as, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) hnd.1
  | a :: as, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (getElem_eq_of_nodup hnd.2 (by simpa using hi) (by simpa using hj) heq)

/-- Given any key function `key : Nat → Nat` on `{0 ..< n}`, construct a sorting bijection `(p, q)`
on `{0 ..< n}` such that `key (p 0) ≤ ... ≤ key (p (n - 1))`. -/
theorem exists_sorting_bij (n : Nat) (key : Nat → Nat) :
    ∃ p q : Nat → Nat,
      (∀ i, i < n → p i < n) ∧
      (∀ j, j < n → q j < n) ∧
      (∀ i, i < n → q (p i) = i) ∧
      (∀ j, j < n → p (q j) = j) ∧
      (∀ i, i + 1 < n → key (p i) ≤ key (p (i + 1))) := by
  let pairs := (List.range n).map fun i => (i, key i)
  let sp := sortByKey pairs
  have hperm : sp.Perm pairs := sortByKey_perm pairs
  have hlenSp : sp.length = n := by
    rw [hperm.length_eq]; simp [pairs]
  have hfstPerm : (sp.map Prod.fst).Perm (List.range n) := by
    have h1 := hperm.map Prod.fst
    have h2 : pairs.map Prod.fst = List.range n := by
      simp [pairs, List.map_map, Function.comp_def]
    rwa [h2] at h1
  have hnd : (sp.map Prod.fst).Nodup := hfstPerm.nodup_iff.2 List.nodup_range
  have hfstLen : (sp.map Prod.fst).length = n := by simp [hlenSp]
  have hkeyOf : ∀ (i : Nat) (hi : i < sp.length), sp[i].2 = key sp[i].1 := by
    intro i hi
    have hmem : sp[i] ∈ pairs := hperm.subset (List.getElem_mem hi)
    rcases List.mem_map.1 hmem with ⟨k, _, hk⟩
    rw [← hk]
  let p : Nat → Nat := fun i => (sp.map Prod.fst).getD i 0
  let q : Nat → Nat := fun j => findPos j (sp.map Prod.fst)
  have hp_get : ∀ (i : Nat) (hi : i < n), p i = (sp.map Prod.fst)[i]'(by omega) := by
    intro i hi
    have hi' : i < (sp.map Prod.fst).length := by omega
    show (sp.map Prod.fst).getD i 0 = (sp.map Prod.fst)[i]'hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl
  have hp_lt : ∀ i, i < n → p i < n := by
    intro i hi
    rw [hp_get i hi]
    have hmem : (sp.map Prod.fst)[i]'(by omega) ∈ List.range n :=
      hfstPerm.subset (List.getElem_mem (by omega))
    exact List.mem_range.1 hmem
  have hq_spec : ∀ j, j < n → ∃ h : q j < n, p (q j) = j := by
    intro j hj
    have hmem : j ∈ sp.map Prod.fst := hfstPerm.symm.subset (List.mem_range.2 hj)
    obtain ⟨hpos, heq⟩ := findPos_spec j hmem
    have hpos' : q j < n := by simpa [q, hfstLen] using hpos
    refine ⟨hpos', ?_⟩
    rw [hp_get (q j) hpos']
    simpa [q] using heq
  have hpq : ∀ j, j < n → p (q j) = j := fun j hj => (hq_spec j hj).2
  have hq_lt : ∀ j, j < n → q j < n := fun j hj => (hq_spec j hj).1
  have hqp : ∀ i, i < n → q (p i) = i := by
    intro i hi
    have hpi := hp_lt i hi
    have h1 := hpq (p i) hpi
    have hqpi := hq_lt (p i) hpi
    have heq : (sp.map Prod.fst)[q (p i)]'(by omega) = (sp.map Prod.fst)[i]'(by omega) := by
      rw [← hp_get (q (p i)) hqpi, h1, hp_get i hi]
    exact getElem_eq_of_nodup hnd (by omega) (by omega) heq
  have hsorted : ∀ i, i + 1 < n → key (p i) ≤ key (p (i + 1)) := by
    intro i hi
    have hi1 : i < sp.length := by omega
    have hi2 : i + 1 < sp.length := by omega
    have hpi : p i = sp[i].1 := by rw [hp_get i (by omega)]; simp
    have hpi1 : p (i + 1) = sp[i + 1].1 := by rw [hp_get (i + 1) (by omega)]; simp
    rw [hpi, hpi1, ← hkeyOf i hi1, ← hkeyOf (i + 1) hi2]
    exact sortedKeys_adj (sortByKey_sorted pairs) i hi2
  exact ⟨p, q, hp_lt, hq_lt, hqp, hpq, hsorted⟩

/-! ## 4. Reusable `SlabCircuit` Word Gadgets (`0` Bit-Blasting) -/

/-- `w x &&& ~~~1#64 = 0#64` iff `w x ∈ {0, 1}`. -/
def boolRow (x : Nat) : SlabAndRow :=
  ⟨.word x, .const (~~~1#64), .zero⟩

/-- `w bHi = w b <<< 63`. -/
def maskHiRow (b bHi : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (.word bHi) (.shift b (.sll 63))

/-- `w out = if w b = 1 then w t else w e` (given `w b ∈ {0,1}` and `w bHi = w b <<< 63`). -/
def muxRow (bHi t e out : Nat) : SlabAndRow :=
  ⟨.shift bHi (.sar 63), (SlabLin.word t).xor (SlabLin.word e),
    (SlabLin.word out).xor (SlabLin.word e)⟩

/-- `w out = if w b = 1 then w t else 0` (given `w b ∈ {0,1}` and `w bHi = w b <<< 63`). -/
def muxZeroRow (bHi t out : Nat) : SlabAndRow :=
  ⟨.shift bHi (.sar 63), SlabLin.word t, SlabLin.word out⟩

/-- `w b = 1 → w x = w y` (given `w b ∈ {0,1}` and `w bHi = w b <<< 63`). -/
def guardEqRow (bHi x y : Nat) : SlabAndRow :=
  ⟨.shift bHi (.sar 63), (SlabLin.word x).xor (SlabLin.word y), SlabLin.zero⟩

/-- `w nb = w b ^^^ 1#64`. -/
def notBoolRow (b nb : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word nb) ((SlabLin.word b).xor (SlabLin.const 1#64))

/-- `w out = w a &&& w b`. -/
def andBoolRow (a b out : Nat) : SlabAndRow :=
  ⟨SlabLin.word a, SlabLin.word b, SlabLin.word out⟩

/-- `w out = w a ||| w b` (via `(a &&& b) ^^^ (a ^^^ b ^^^ out) = 0`). -/
def orBoolRow (a b out : Nat) : SlabAndRow :=
  ⟨SlabLin.word a, SlabLin.word b,
    ((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.word out)⟩

/-- Carry-out row of `lo + x`: extracts `BitVec.carry 64 (w lo) (w x) false` into `w carry ∈ {0, 1}`. -/
def addCarryOutRow (lo x lo' carry : Nat) : SlabAndRow :=
  ⟨(sr63 x).xor (sr63 lo'), (sr63 lo).xor (sr63 lo'),
    (((sr63 lo).xor (sr63 x)).xor (sr63 lo')).xor (.word carry)⟩

/-- 4 rows enforcing exact 128-bit addition `(lo, hi) + x = (lo', hi')` without 128-bit wrap. -/
def add128Rows (lo hi x lo' carry hi' : Nat) : List SlabAndRow :=
  [addCarryRow lo x lo', addCarryOutRow lo x lo' carry] ++ addNoOverflowRows hi carry hi'

/-- 4 rows enforcing strict 64-bit unsigned inequality `(w lhs).toNat < (w rhs).toNat` (given `w one = 1#64`). -/
def strictLtRows (lhs rhs one a1 diff : Nat) : List SlabAndRow :=
  addNoOverflowRows lhs one a1 ++ addNoOverflowRows a1 diff rhs

/-- 12 rows enforcing `w b ∈ {0, 1}` and `(w b = 1#64 ↔ w x = w y)` (given `w wZ = 0#64, w wO = 1#64`). -/
def eqBoolRows (x y wZ wO b bHi ltDir ltDirHi mxLo mxHi lo hi a1 diff : Nat) : List SlabAndRow :=
  [ boolRow b, maskHiRow b bHi,
    boolRow ltDir, maskHiRow ltDir ltDirHi,
    guardEqRow bHi x y,
    muxRow ltDirHi x y mxLo,
    muxRow ltDirHi y x mxHi,
    muxRow bHi wZ mxLo lo,
    muxRow bHi wO mxHi hi ] ++
  strictLtRows lo hi wO a1 diff

/-! ### Gadget Soundness & Completeness Lemmas -/

theorem boolRow_sat_iff (w : Nat → BitVec 64) (x : Nat) :
    (boolRow x).Sat w ↔ (w x = 0#64 ∨ w x = 1#64) := by
  unfold boolRow
  rw [andZero_sat_iff, eval_word, eval_const]
  constructor
  · intro h
    cases h0 : (w x).getLsbD 0
    · left
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hb := congrArg (fun v => v.getLsbD (j + 1)) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at hb
        have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
          simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt (show 1 < 2 ^ (j + 1) by
              have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega)]
        rw [h1] at hb
        simpa [show j + 1 < 64 by omega] using hb
    · right
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hb := congrArg (fun v => v.getLsbD (j + 1)) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at hb
        have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
          simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt (show 1 < 2 ^ (j + 1) by
              have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega)]
        rw [h1] at hb
        simpa [h1, show j + 1 < 64 by omega] using hb
  · rintro (h | h) <;> rw [h] <;> decide

theorem maskHiRow_sat_iff (w : Nat → BitVec 64) (b bHi : Nat) :
    (maskHiRow b bHi).Sat w ↔ w bHi = w b <<< 63 := by
  unfold maskHiRow
  rw [eqLin_sat_iff, eval_word, eval_shift, eval_sll _ _ (by decide)]
  rfl

theorem sar63_of_maskHi {b : BitVec 64} (hb : b = 0#64 ∨ b = 1#64) :
    (SlabShiftOp.sar 63).eval (b <<< 63) = if b = 1#64 then BitVec.allOnes 64 else 0#64 := by
  rcases hb with rfl | rfl <;> decide

theorem muxRow_sat_iff (w : Nat → BitVec 64) {b bHi t e out : Nat}
    (hb : w b = 0#64 ∨ w b = 1#64) (hhi : w bHi = w b <<< 63) :
    (muxRow bHi t e out).Sat w ↔ w out = if w b = 1#64 then w t else w e := by
  unfold SlabAndRow.Sat muxRow
  simp only [eval_shift, eval_xor, eval_word, hhi, sar63_of_maskHi hb]
  rcases hb with h0 | h1
  · rw [h0]
    simp only [show ¬ ((0#64 : BitVec 64) = 1#64) by decide, ↓reduceIte, BitVec.zero_and,
      BitVec.zero_xor, BitVec.xor_eq_zero_iff]
  · rw [h1]
    simp only [↓reduceIte, BitVec.allOnes_and]
    rw [BitVec.xor_eq_zero_iff]
    constructor
    · intro h
      have h' := congrArg (· ^^^ w e) h
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h'
      exact h'.symm
    · intro h; rw [h]

theorem muxZeroRow_sat_iff (w : Nat → BitVec 64) {b bHi t out : Nat}
    (hb : w b = 0#64 ∨ w b = 1#64) (hhi : w bHi = w b <<< 63) :
    (muxZeroRow bHi t out).Sat w ↔ w out = if w b = 1#64 then w t else 0#64 := by
  unfold SlabAndRow.Sat muxZeroRow
  simp only [eval_shift, eval_word, hhi, sar63_of_maskHi hb]
  rcases hb with h0 | h1
  · rw [h0]
    simp only [show ¬ ((0#64 : BitVec 64) = 1#64) by decide, ↓reduceIte, BitVec.zero_and,
      BitVec.zero_xor]
  · rw [h1]
    simp only [↓reduceIte, BitVec.allOnes_and, BitVec.xor_eq_zero_iff]
    exact eq_comm

theorem guardEqRow_sat_iff (w : Nat → BitVec 64) {b bHi x y : Nat}
    (hb : w b = 0#64 ∨ w b = 1#64) (hhi : w bHi = w b <<< 63) :
    (guardEqRow bHi x y).Sat w ↔ (w b = 1#64 → w x = w y) := by
  unfold SlabAndRow.Sat guardEqRow
  simp only [eval_shift, eval_xor, eval_word, eval_zero, BitVec.xor_zero, hhi, sar63_of_maskHi hb]
  rcases hb with h0 | h1
  · rw [h0]; simp [show ¬ ((0#64 : BitVec 64) = 1#64) by decide]
  · rw [h1]
    simp only [↓reduceIte, true_implies]
    rw [BitVec.allOnes_and, BitVec.xor_eq_zero_iff]

theorem notBoolRow_sat_iff (w : Nat → BitVec 64) {b nb : Nat} (hb : w b = 0#64 ∨ w b = 1#64) :
    (notBoolRow b nb).Sat w ↔ w nb = if w b = 1#64 then 0#64 else 1#64 := by
  unfold notBoolRow
  rw [eqLin_sat_iff, eval_word, eval_xor, eval_word, eval_const]
  rcases hb with h0 | h1
  · rw [h0]; simp [show ¬ ((0#64 : BitVec 64) = 1#64) by decide]
  · rw [h1]; simp

theorem andBoolRow_sat_iff (w : Nat → BitVec 64) {a b out : Nat}
    (ha : w a = 0#64 ∨ w a = 1#64) (hb : w b = 0#64 ∨ w b = 1#64) :
    (andBoolRow a b out).Sat w ↔ w out = if (w a = 1#64 ∧ w b = 1#64) then 1#64 else 0#64 := by
  unfold SlabAndRow.Sat andBoolRow
  simp only [eval_word, BitVec.xor_eq_zero_iff]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · change 0#64 = w out ↔ w out = 0#64; exact eq_comm
  · change 0#64 = w out ↔ w out = 0#64; exact eq_comm
  · change 0#64 = w out ↔ w out = 0#64; exact eq_comm
  · change 1#64 = w out ↔ w out = 1#64; exact eq_comm

theorem orBoolRow_sat_iff (w : Nat → BitVec 64) {a b out : Nat}
    (ha : w a = 0#64 ∨ w a = 1#64) (hb : w b = 0#64 ∨ w b = 1#64) :
    (orBoolRow a b out).Sat w ↔ w out = if (w a = 1#64 ∨ w b = 1#64) then 1#64 else 0#64 := by
  unfold SlabAndRow.Sat orBoolRow
  simp only [eval_xor, eval_word]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · rw [show (0#64 : BitVec 64) &&& 0#64 = 0#64 by decide,
        show (0#64 : BitVec 64) ^^^ 0#64 = 0#64 by decide, BitVec.zero_xor, BitVec.zero_xor]
    simp only [show ¬ ((0#64 : BitVec 64) = 1#64) by decide, or_self, ↓reduceIte]
  · rw [show (0#64 : BitVec 64) &&& 1#64 = 0#64 by decide,
        show (0#64 : BitVec 64) ^^^ 1#64 = 1#64 by decide, BitVec.zero_xor, BitVec.xor_eq_zero_iff]
    simp only [or_true, ↓reduceIte]; exact eq_comm
  · rw [show (1#64 : BitVec 64) &&& 0#64 = 0#64 by decide,
        show (1#64 : BitVec 64) ^^^ 0#64 = 1#64 by decide, BitVec.zero_xor, BitVec.xor_eq_zero_iff]
    simp only [true_or, ↓reduceIte]; exact eq_comm
  · rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 by decide,
        show (1#64 : BitVec 64) ^^^ 1#64 = 0#64 by decide, BitVec.zero_xor, BitVec.xor_eq_zero_iff]
    simp only [or_self, ↓reduceIte]; exact eq_comm

theorem addCarryOut_iff (lo x lo' carry : BitVec 64) (h1 : carryEq lo x lo') :
    (((x >>> 63 ^^^ lo' >>> 63) &&& (lo >>> 63 ^^^ lo' >>> 63)) ^^^
      (((lo >>> 63 ^^^ x >>> 63) ^^^ lo' >>> 63) ^^^ carry) = 0#64) ↔
      carry = if BitVec.carry 64 lo x false then 1#64 else 0#64 := by
  have hc63 := carryEq_carry h1 63 (by decide)
  have hc64_eq : BitVec.carry 64 lo x false = BitVec.carry (63 + 1) lo x false := rfl
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      have hb := congrArg (fun v => v.getLsbD 0) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero] at hb
      rw [hc64_eq, BitVec.carry_succ, ← hc63]
      revert hb
      cases lo.getLsbD 63 <;> cases x.getLsbD 63 <;> cases lo'.getLsbD 63 <;> cases carry.getLsbD 0 <;> decide
    | succ j =>
      have hb := congrArg (fun v => v.getLsbD (j + 1)) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, Bool.xor_false,
        Bool.and_false, Bool.false_xor] at hb
      rw [← hb]
      cases BitVec.carry 64 lo x false
      · simp
      · simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (show 1 < 2 ^ (j + 1) by
            have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)]
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero]
      rw [hc64_eq, BitVec.carry_succ, ← hc63]
      cases lo.getLsbD 63 <;> cases x.getLsbD 63 <;> cases lo'.getLsbD 63 <;> decide
    | succ j =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, Bool.xor_false,
        Bool.and_false, Bool.false_xor]
      cases BitVec.carry 64 lo x false
      · simp
      · simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (show 1 < 2 ^ (j + 1) by
            have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)]

theorem carry64_eq_decide (lo x : BitVec 64) :
    BitVec.carry 64 lo x false = decide (lo.toNat + x.toNat ≥ 2 ^ 64) := by
  have hl := lo.isLt
  have hx := x.isLt
  show decide (lo.toNat % 2 ^ 64 + x.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hx]
  simp

theorem add128Rows_sat_iff (w : Nat → BitVec 64) (lo hi x lo' carry hi' : Nat) :
    (∀ r ∈ add128Rows lo hi x lo' carry hi', r.Sat w) ↔
      (w lo' = w lo + w x ∧
       w carry = (if (w lo).toNat + (w x).toNat ≥ 2 ^ 64 then 1#64 else 0#64) ∧
       (w hi).toNat + (w carry).toNat = (w hi').toNat) := by
  unfold add128Rows
  rw [forall_mem_append', forall_mem_cons', forall_mem_singleton', addCarryRow_sat_iff,
    addNoOverflowRows_sat_iff]
  have hco : (addCarryOutRow lo x lo' carry).Sat w ↔
      (((w x >>> 63 ^^^ w lo' >>> 63) &&& (w lo >>> 63 ^^^ w lo' >>> 63)) ^^^
        (((w lo >>> 63 ^^^ w x >>> 63) ^^^ w lo' >>> 63) ^^^ w carry) = 0#64) := by
    simp only [SlabAndRow.Sat, addCarryOutRow, eval_xor, eval_sr63, eval_word]
  rw [hco]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hhi⟩
    have hs : w lo' = w lo + w x := carryEq_sum hc1
    have hcar := (addCarryOut_iff (w lo) (w x) (w lo') (w carry) hc1).1 hc2
    rw [carry64_eq_decide] at hcar
    by_cases hge : (w lo).toNat + (w x).toNat ≥ 2 ^ 64
    · simp only [hge, decide_true, ↓reduceIte] at hcar ⊢
      exact ⟨hs, hcar, hhi⟩
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hcar ⊢
      exact ⟨hs, hcar, hhi⟩
  · rintro ⟨hs, hcar, hhi⟩
    have hc1 : carryEq (w lo) (w x) (w lo') := by
      -- Build carryEq via the exact same bit proof as `add_no_overflow_complete` using `BitVec.getLsbD_add`.
      rw [hs]
      unfold carryEq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero =>
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero]
        rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero]
        cases (w lo).getLsbD 0 <;> cases (w x).getLsbD 0 <;> rfl
      | succ j =>
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi, BitVec.getLsbD_zero]
        rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add (by omega : j < 64), BitVec.carry_succ]
        cases (w lo).getLsbD j <;> cases (w x).getLsbD j <;> cases BitVec.carry j (w lo) (w x) false <;>
          cases (w lo).getLsbD (j + 1) <;> cases (w x).getLsbD (j + 1) <;> rfl
    refine ⟨⟨hc1, (addCarryOut_iff (w lo) (w x) (w lo') (w carry) hc1).2 ?_⟩, hhi⟩
    rw [carry64_eq_decide]
    by_cases hge : (w lo).toNat + (w x).toNat ≥ 2 ^ 64
    · simp [hge] at hcar ⊢; exact hcar
    · simp [hge] at hcar ⊢; exact hcar

theorem add128_toNat {lo hi x lo' carry hi' : BitVec 64}
    (hs : lo' = lo + x)
    (hcar : carry = if lo.toNat + x.toNat ≥ 2 ^ 64 then 1#64 else 0#64)
    (hhi : hi.toNat + carry.toNat = hi'.toNat) :
    lo'.toNat + 2 ^ 64 * hi'.toNat = lo.toNat + 2 ^ 64 * hi.toNat + x.toNat ∧
      hi'.toNat ≤ hi.toNat + 1 := by
  have hl := lo.isLt
  have hx := x.isLt
  rw [hs, BitVec.toNat_add]
  by_cases hge : lo.toNat + x.toNat ≥ 2 ^ 64
  · rw [if_pos hge] at hcar
    rw [hcar] at hhi
    have hc1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [hc1] at hhi
    have hmod : (lo.toNat + x.toNat) % 2 ^ 64 = lo.toNat + x.toNat - 2 ^ 64 := by
      have hde : lo.toNat + x.toNat = (lo.toNat + x.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      have hlt : lo.toNat + x.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      calc
        (lo.toNat + x.toNat) % 2 ^ 64 = ((lo.toNat + x.toNat - 2 ^ 64) + 2 ^ 64) % 2 ^ 64 :=
          congrArg (· % 2 ^ 64) hde
        _ = (lo.toNat + x.toNat - 2 ^ 64) % 2 ^ 64 := Nat.add_mod_right _ _
        _ = lo.toNat + x.toNat - 2 ^ 64 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    omega
  · rw [if_neg hge] at hcar
    rw [hcar] at hhi
    have hc0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [hc0] at hhi
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem strictLtRows_sat_iff (w : Nat → BitVec 64) {lhs rhs one a1 diff : Nat}
    (hone : w one = 1#64) :
    (∀ r ∈ strictLtRows lhs rhs one a1 diff, r.Sat w) ↔
      ((w lhs).toNat + 1 = (w a1).toNat ∧ (w a1).toNat + (w diff).toNat = (w rhs).toNat) := by
  unfold strictLtRows
  rw [forall_mem_append', addNoOverflowRows_sat_iff, addNoOverflowRows_sat_iff, hone]
  rfl

theorem eqBoolRows_sound (w : Nat → BitVec 64)
    {x y wZ wO b bHi ltDir ltDirHi mxLo mxHi lo hi a1 diff : Nat}
    (_hwZ : w wZ = 0#64) (hwO : w wO = 1#64)
    (hsat : ∀ r ∈ eqBoolRows x y wZ wO b bHi ltDir ltDirHi mxLo mxHi lo hi a1 diff, r.Sat w) :
    (w b = 0#64 ∨ w b = 1#64) ∧ (w b = 1#64 ↔ w x = w y) := by
  unfold eqBoolRows at hsat
  rw [forall_mem_append'] at hsat
  obtain ⟨hrows, hlt⟩ := hsat
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true] at hrows
  obtain ⟨hb0, hbHi, hd0, hdHi, hguard, hmxLo, hmxHi, hlo, hhi⟩ := hrows
  have hb := (boolRow_sat_iff w b).1 hb0
  have hbH := (maskHiRow_sat_iff w b bHi).1 hbHi
  have hd := (boolRow_sat_iff w ltDir).1 hd0
  have hdH := (maskHiRow_sat_iff w ltDir ltDirHi).1 hdHi
  have hg := (guardEqRow_sat_iff w hb hbH).1 hguard
  have h1 := (muxRow_sat_iff w hd hdH).1 hmxLo
  have h2 := (muxRow_sat_iff w hd hdH).1 hmxHi
  have h3 := (muxRow_sat_iff w hb hbH).1 hlo
  have h4 := (muxRow_sat_iff w hb hbH).1 hhi
  have h5 := (strictLtRows_sat_iff w hwO).1 hlt
  refine ⟨hb, hg, ?_⟩
  intro hxy
  rcases hb with h0 | h1b
  · exfalso
    rw [h0] at h3 h4
    simp only [show ¬ ((0#64 : BitVec 64) = 1#64) by decide, ↓reduceIte] at h3 h4
    rw [h3, h4, h1, h2, hxy] at h5
    rcases hd with hd0' | hd1'
    · simp [hd0'] at h5; omega
    · simp [hd1'] at h5; omega
  · exact h1b

/-! ## 5. Circuit Word Layout (`K = 4`, `2K = 8` Legs) -/

/-- Number of legs in the turn (`2K = 8`, `addrBits = 3`). -/
def numLegs : Nat := 8

-- Global words:
-- `0`: tgt.sp, `1`: tgt.mint, `2`: tgt.burn
-- `3 .. 26`: unsorted[0..7] × 3 (`asset, amt, isOut`) -> Table 0 (`.witnessSlice 3`)
-- `27 .. 34`: perm[0..7] -> Table 1 (`.witnessSlice 27`)
-- `35 .. 42`: perm_inv[0..7] -> Table 2 (`.witnessSlice 35`)
-- `43 .. 66`: sorted[0..7] × 3 (`asset, amt, isOut`)
-- `67`: const 0 (`wZero`), `68`: const 1 (`wOne`)
-- `69 .. 73`: initial scan state `(credLo, credHi, debLo, debHi, seen)` at step 0
-- Per step `s ∈ 0..7`: `stepStride = 45` words starting at `stepBase s = 74 + 45 * s`,
-- where the last 5 words (`stepBase s + 40 .. stepBase s + 44`) are the output state
-- `(credLo_{s+1}, credHi_{s+1}, debLo_{s+1}, debHi_{s+1}, seen_{s+1})`!
-- Final check after step 7: 2 words at `finalBase = 74 + 45 * 8 = 434`: `notSeen`, `notSeenHi`.
-- Total words: `totalWords = 436`.

def wSp : Nat := 0
def wMint : Nat := 1
def wBurn : Nat := 2
def unsortedOff : Nat := 3
def permOff : Nat := 27
def invOff : Nat := 35
def sortedOff : Nat := 43
def wZero : Nat := 67
def wOne : Nat := 68
def initStOff : Nat := 69
def stepOff : Nat := 74
def stepStride : Nat := 45
def finalOff : Nat := stepOff + 8 * stepStride
def totalWords : Nat := finalOff + 2

def uAsset (u : Nat) : Nat := unsortedOff + 3 * u
def uAmt (u : Nat) : Nat := unsortedOff + 3 * u + 1
def uIsOut (u : Nat) : Nat := unsortedOff + 3 * u + 2

def sAsset (s : Nat) : Nat := sortedOff + 3 * s
def sAmt (s : Nat) : Nat := sortedOff + 3 * s + 1
def sIsOut (s : Nat) : Nat := sortedOff + 3 * s + 2

/-- State entering step `s` (`0 ≤ s ≤ 8`): `(credLo, credHi, debLo, debHi, seen)`. -/
def stOff (s : Nat) : Nat :=
  if s = 0 then initStOff else stepOff + (s - 1) * stepStride + 40

def stCredLo (s : Nat) : Nat := stOff s
def stCredHi (s : Nat) : Nat := stOff s + 1
def stDebLo (s : Nat) : Nat := stOff s + 2
def stDebHi (s : Nat) : Nat := stOff s + 3
def stSeen (s : Nat) : Nat := stOff s + 4

/-- Local word offset `k` (`0 ≤ k < 45`) inside step `s`. -/
def loc (s k : Nat) : Nat := stepOff + s * stepStride + k

-- Local layout of step `s` (`45` words):
-- `0`: isOutHi, `1`: isIn, `2`: isInHi, `3`: addCred, `4`: addDeb
-- `5`: c1Lo, `6`: c1Car, `7`: c1Hi, `8`: d1Lo, `9`: d1Car, `10`: d1Hi
-- `11`: sameNext, `12`: sameHi, `13`: isClose, `14`: closeHi
-- `15`: bndLo, `16`: bndHi, `17`: bndA1, `18`: bndDiff
-- `19`: isTgt, `20`: isTgtHi, `21`: ltDir, `22`: ltDirHi, `23`: mxLo, `24`: mxHi,
-- `25`: eqLo, `26`: eqHi, `27`: eqA1, `28`: eqDiff
-- `29`: addMint, `30`: addBurn
-- `31`: cfLo, `32`: cfCar, `33`: cfHi, `34`: dfLo, `35`: dfCar, `36`: dfHi
-- `37`: closeTgt, `38`: unused0, `39`: unused1
-- `40..44`: next state `(credLo, credHi, debLo, debHi, seen)` = `stOff (s + 1)`.

/-- Rows for one step `s ∈ 0..7` of the strict-run 128-bit conservation scan. -/
def stepRows (s : Nat) : List SlabAndRow :=
  let b := fun k => loc s k
  let accRows : List SlabAndRow :=
    [ boolRow (sIsOut s),
      maskHiRow (sIsOut s) (b 0),
      notBoolRow (sIsOut s) (b 1),
      maskHiRow (b 1) (b 2),
      muxZeroRow (b 2) (sAmt s) (b 3),
      muxZeroRow (b 0) (sAmt s) (b 4) ] ++
    add128Rows (stCredLo s) (stCredHi s) (b 3) (b 5) (b 6) (b 7) ++
    add128Rows (stDebLo s) (stDebHi s) (b 4) (b 8) (b 9) (b 10)
  let bndRows : List SlabAndRow :=
    if s < 7 then
      [ boolRow (b 11),
        maskHiRow (b 11) (b 12),
        notBoolRow (b 11) (b 13),
        maskHiRow (b 13) (b 14),
        guardEqRow (b 12) (sAsset s) (sAsset (s + 1)),
        muxRow (b 12) wZero (sAsset s) (b 15),
        muxRow (b 12) wOne (sAsset (s + 1)) (b 16) ] ++
      strictLtRows (b 15) (b 16) wOne (b 17) (b 18)
    else
      [ SlabAndRow.eqLin (.word (b 11)) (.const 0#64),
        maskHiRow (b 11) (b 12),
        SlabAndRow.eqLin (.word (b 13)) (.const 1#64),
        maskHiRow (b 13) (b 14) ]
  let closeRows : List SlabAndRow :=
    eqBoolRows (sAsset s) wSp wZero wOne (b 19) (b 20) (b 21) (b 22) (b 23) (b 24)
      (b 25) (b 26) (b 27) (b 28) ++
    [ muxZeroRow (b 20) wMint (b 29),
      muxZeroRow (b 20) wBurn (b 30) ] ++
    add128Rows (b 5) (b 7) (b 29) (b 31) (b 32) (b 33) ++
    add128Rows (b 8) (b 10) (b 30) (b 34) (b 35) (b 36) ++
    [ guardEqRow (b 14) (b 31) (b 34),
      guardEqRow (b 14) (b 33) (b 36),
      andBoolRow (b 13) (b 19) (b 37),
      orBoolRow (stSeen s) (b 37) (b 44),
      muxRow (b 14) wZero (b 5) (b 40),
      muxRow (b 14) wZero (b 7) (b 41),
      muxRow (b 14) wZero (b 8) (b 42),
      muxRow (b 14) wZero (b 10) (b 43) ]
  accRows ++ bndRows ++ closeRows

/-- The `3` `SelfShout` `.witnessSlice` tables: unsorted legs (`8×3`), `perm` (`8×1`), `perm_inv` (`8×1`). -/
def permShoutTables : List ShoutTableDecl :=
  [ ⟨3, 3, .witnessSlice unsortedOff⟩,
    ⟨3, 1, .witnessSlice permOff⟩,
    ⟨3, 1, .witnessSlice invOff⟩ ]

/-- The `24` `SelfShout` reads establishing the bijection `sorted = unsorted ∘ perm` and `perm⁻¹ = perm_inv`. -/
def permShoutReads : List ShoutReadRow :=
  ((List.range 8).map fun s =>
    ⟨0, .word (permOff + s), [.word (sAsset s), .word (sAmt s), .word (sIsOut s)]⟩) ++
  ((List.range 8).map fun s =>
    ⟨2, .word (permOff + s), [.const (BitVec.ofNat 64 s)]⟩) ++
  ((List.range 8).map fun u =>
    ⟨1, .word (invOff + u), [.const (BitVec.ofNat 64 u)]⟩)

/-- Initial constant/state pinning rows and final `¬seen → mint = burn` guard. -/
def boundaryBookendRows : List SlabAndRow :=
  [ SlabAndRow.eqLin (.word wZero) (.const 0#64),
    SlabAndRow.eqLin (.word wOne) (.const 1#64),
    SlabAndRow.eqLin (.word (stCredLo 0)) (.const 0#64),
    SlabAndRow.eqLin (.word (stCredHi 0)) (.const 0#64),
    SlabAndRow.eqLin (.word (stDebLo 0)) (.const 0#64),
    SlabAndRow.eqLin (.word (stDebHi 0)) (.const 0#64),
    SlabAndRow.eqLin (.word (stSeen 0)) (.const 0#64),
    notBoolRow (stSeen 8) finalOff,
    maskHiRow finalOff (finalOff + 1),
    guardEqRow (finalOff + 1) wMint wBurn ]

/-- The unified `2K = 8`-leg multiset-permuted strict-run 128-bit conservation `SlabCircuit`. -/
def permutedConservationSlab : SlabCircuit where
  numWords := totalWords
  pubIoWords := List.range 27
  andRows := boundaryBookendRows ++ (List.range 8).flatMap stepRows
  mulRows := []
  shoutTables := permShoutTables
  shoutReads := permShoutReads

/-- Canonical `SLBC` v1 bytes of `permutedConservationSlab`. -/
def permutedConservationSlbc : ByteArray :=
  encodeSlabCircuitSlbc permutedConservationSlab

/-! ## 6. Well-Formedness & `SLBC` v1 Codec Roundtrip -/

instance (n : Nat) (lin : SlabLin) : Decidable (lin.Bounded n) := by
  delta SlabLin.Bounded; infer_instance

instance (n : Nat) (r : SlabAndRow) : Decidable (r.Bounded n) := by
  delta SlabAndRow.Bounded; infer_instance

instance (n : Nat) (r : SlabMul64Row) : Decidable (r.Bounded n) := by
  delta SlabMul64Row.Bounded; infer_instance

instance (n : Nat) (t : ShoutTableDecl) : Decidable (t.WF n) := by
  delta ShoutTableDecl.WF
  cases t.source with
  | publicTable rows => infer_instance
  | witnessSlice off => infer_instance

instance (nw nt : Nat) (rd : ShoutReadRow) : Decidable (rd.Bounded nw nt) := by
  delta ShoutReadRow.Bounded; infer_instance

instance (c : SlabCircuit) : Decidable c.WF := by
  delta SlabCircuit.WF; infer_instance

set_option maxRecDepth 200000 in
theorem permutedConservationSlab_wf : permutedConservationSlab.WF := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem permutedConservationSlab_fitsU32 : permutedConservationSlab.FitsU32 := by
  decide +kernel

theorem permutedConservationSlab_roundtrip :
    decodeSlabCircuitSlbc permutedConservationSlbc = some permutedConservationSlab :=
  decodeSlabCircuitSlbc_encode _ permutedConservationSlab_fitsU32

/-! ## 7. Decoding a Trace & Soundness (`Sat → Conserves`) -/

def targetOfTrace (w : Nat → BitVec 64) : Target :=
  ⟨(w wSp).toNat, (w wMint).toNat, (w wBurn).toNat⟩

def sortedLegOfTrace (w : Nat → BitVec 64) (s : Nat) : Leg :=
  ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64),
    if s < 7 then decide (w (loc s 11) = 1#64) else false⟩

def sortedLegsOfTrace (w : Nat → BitVec 64) : List Leg :=
  (List.range 8).map (sortedLegOfTrace w)

/-- State encoding invariant at step `s` (`0 ≤ s ≤ 8`). -/
structure ScanInv (w : Nat → BitVec 64) (s : Nat) (st : KSt) : Prop where
  credEq : (w (stCredLo s)).toNat + 2 ^ 64 * (w (stCredHi s)).toNat = st.cred
  debEq : (w (stDebLo s)).toNat + 2 ^ 64 * (w (stDebHi s)).toNat = st.deb
  credHiLe : (w (stCredHi s)).toNat ≤ s
  debHiLe : (w (stDebHi s)).toNat ≤ s
  seenEq : w (stSeen s) = if st.seen then 1#64 else 0#64
  okTrue : st.ok = true

private theorem stOff_succ (s : Nat) : stOff (s + 1) = loc s 40 := by
  simp [stOff, loc]

private theorem step_sound (w : Nat → BitVec 64) (s : Nat) (_hs : s < 8) (st : KSt)
    (hZero : w wZero = 0#64) (hOne : w wOne = 1#64)
    (hInv : ScanInv w s st)
    (hRows : ∀ r ∈ stepRows s, r.Sat w) :
    if _hs7 : s < 7 then
      ScanInv w (s + 1) (stepWith true (targetOfTrace w) (sortedLegOfTrace w s)
        (sortedLegOfTrace w (s + 1)).asset st)
    else
      ScanInv w (s + 1) (closeRun (targetOfTrace w) (sortedLegOfTrace w s).asset
        (addLeg (sortedLegOfTrace w s) st)) := by
  unfold stepRows at hRows
  rw [forall_mem_append', forall_mem_append'] at hRows
  obtain ⟨⟨hAcc, hBnd⟩, hClose⟩ := hRows
  rw [forall_mem_append', forall_mem_append'] at hAcc
  obtain ⟨⟨hAcc0, hAddC⟩, hAddD⟩ := hAcc
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true] at hAcc0
  obtain ⟨hIsOutB, hIsOutHi, hIsIn, hIsInHi, hAddCred, hAddDeb⟩ := hAcc0
  have hOutBool := (boolRow_sat_iff w (sIsOut s)).1 hIsOutB
  have hOutH := (maskHiRow_sat_iff w (sIsOut s) (loc s 0)).1 hIsOutHi
  have hInEq := (notBoolRow_sat_iff w hOutBool).1 hIsIn
  have hInBool : w (loc s 1) = 0#64 ∨ w (loc s 1) = 1#64 := by
    rw [hInEq]; split <;> simp
  have hInH := (maskHiRow_sat_iff w (loc s 1) (loc s 2)).1 hIsInHi
  have hAC := (muxZeroRow_sat_iff w hInBool hInH).1 hAddCred
  have hAD := (muxZeroRow_sat_iff w hOutBool hOutH).1 hAddDeb
  obtain ⟨hC1s, hC1car, hC1hi⟩ := (add128Rows_sat_iff w _ _ _ _ _ _).1 hAddC
  obtain ⟨hD1s, hD1car, hD1hi⟩ := (add128Rows_sat_iff w _ _ _ _ _ _).1 hAddD
  obtain ⟨hC1nat, hC1le⟩ := add128_toNat hC1s hC1car hC1hi
  obtain ⟨hD1nat, hD1le⟩ := add128_toNat hD1s hD1car hD1hi
  -- `addLeg` state relation
  have hCred1 : (w (loc s 5)).toNat + 2 ^ 64 * (w (loc s 7)).toNat =
      (addLeg (sortedLegOfTrace w s) st).cred := by
    rw [hC1nat, hInv.credEq, addLeg_cred, hAC, hInEq]
    simp only [sortedLegOfTrace]
    rcases hOutBool with h0 | h1
    · simp [h0]
    · simp [h1]
  have hDeb1 : (w (loc s 8)).toNat + 2 ^ 64 * (w (loc s 10)).toNat =
      (addLeg (sortedLegOfTrace w s) st).deb := by
    rw [hD1nat, hInv.debEq, addLeg_deb, hAD]
    simp only [sortedLegOfTrace]
    rcases hOutBool with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Unpack `closeRows`
  rw [forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_append'] at hClose
  obtain ⟨⟨⟨⟨hEqTgt, hMuxMB⟩, hAddM⟩, hAddB⟩, hTail⟩ := hClose
  obtain ⟨hTgtBool, hTgtIff⟩ := eqBoolRows_sound w hZero hOne hEqTgt
  have hTgtHi : w (loc s 20) = w (loc s 19) <<< 63 := by
    unfold eqBoolRows at hEqTgt
    rw [forall_mem_append'] at hEqTgt
    exact (maskHiRow_sat_iff w _ _).1 (hEqTgt.1 (maskHiRow (loc s 19) (loc s 20)) (by simp))
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true] at hMuxMB hTail
  obtain ⟨hAddMint, hAddBurn⟩ := hMuxMB
  obtain ⟨hEqLo, hEqHi, hAndCT, hOrSeen, hNxCLo, hNxCHi, hNxDLo, hNxDHi⟩ := hTail
  have hAM := (muxZeroRow_sat_iff w hTgtBool hTgtHi).1 hAddMint
  have hAB := (muxZeroRow_sat_iff w hTgtBool hTgtHi).1 hAddBurn
  obtain ⟨hCFs, hCFcar, hCFhi⟩ := (add128Rows_sat_iff w _ _ _ _ _ _).1 hAddM
  obtain ⟨hDFs, hDFcar, hDFhi⟩ := (add128Rows_sat_iff w _ _ _ _ _ _).1 hAddB
  obtain ⟨hCFnat, _⟩ := add128_toNat hCFs hCFcar hCFhi
  obtain ⟨hDFnat, _⟩ := add128_toNat hDFs hDFcar hDFhi
  have hTgtNatIff : w (loc s 19) = 1#64 ↔ (sortedLegOfTrace w s).asset = (targetOfTrace w).sp := by
    rw [hTgtIff]
    simp only [sortedLegOfTrace, targetOfTrace]
    exact ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩
  have hCFval : (w (loc s 31)).toNat + 2 ^ 64 * (w (loc s 33)).toNat =
      (addLeg (sortedLegOfTrace w s) st).cred +
        if (sortedLegOfTrace w s).asset = (targetOfTrace w).sp then (targetOfTrace w).mint else 0 := by
    rw [hCFnat, hCred1, hAM]
    by_cases ht : (sortedLegOfTrace w s).asset = (targetOfTrace w).sp
    · rw [if_pos ht, if_pos (hTgtNatIff.2 ht)]; rfl
    · rw [if_neg ht, if_neg (fun h => ht (hTgtNatIff.1 h))]; rfl
  have hDFval : (w (loc s 34)).toNat + 2 ^ 64 * (w (loc s 36)).toNat =
      (addLeg (sortedLegOfTrace w s) st).deb +
        if (sortedLegOfTrace w s).asset = (targetOfTrace w).sp then (targetOfTrace w).burn else 0 := by
    rw [hDFnat, hDeb1, hAB]
    by_cases ht : (sortedLegOfTrace w s).asset = (targetOfTrace w).sp
    · rw [if_pos ht, if_pos (hTgtNatIff.2 ht)]; rfl
    · rw [if_neg ht, if_neg (fun h => ht (hTgtNatIff.1 h))]; rfl
  have hSeenBool : w (stSeen s) = 0#64 ∨ w (stSeen s) = 1#64 := by
    rw [hInv.seenEq]; cases st.seen <;> simp
  have hStNext : stCredLo (s + 1) = loc s 40 ∧ stCredHi (s + 1) = loc s 41 ∧
      stDebLo (s + 1) = loc s 42 ∧ stDebHi (s + 1) = loc s 43 ∧ stSeen (s + 1) = loc s 44 := by
    simp [stCredLo, stCredHi, stDebLo, stDebHi, stSeen, stOff_succ, loc]
  by_cases hs7 : s < 7
  · rw [dif_pos hs7]
    rw [if_pos hs7] at hBnd
    rw [forall_mem_append'] at hBnd
    obtain ⟨hB0, hBLt⟩ := hBnd
    simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true] at hB0
    obtain ⟨hSmB, hSmHi, hClEq, hClHi, hGAsset, hBLo, hBHi⟩ := hB0
    have hSameBool := (boolRow_sat_iff w (loc s 11)).1 hSmB
    have hSameH := (maskHiRow_sat_iff w (loc s 11) (loc s 12)).1 hSmHi
    have hCloseEq := (notBoolRow_sat_iff w hSameBool).1 hClEq
    have hCloseBool : w (loc s 13) = 0#64 ∨ w (loc s 13) = 1#64 := by
      rw [hCloseEq]; split <;> simp
    have hCloseH := (maskHiRow_sat_iff w (loc s 13) (loc s 14)).1 hClHi
    have hGA := (guardEqRow_sat_iff w hSameBool hSameH).1 hGAsset
    have hBL := (muxRow_sat_iff w hSameBool hSameH).1 hBLo
    have hBH := (muxRow_sat_iff w hSameBool hSameH).1 hBHi
    have hLt := (strictLtRows_sat_iff w hOne).1 hBLt
    have hGCLo := (guardEqRow_sat_iff w hCloseBool hCloseH).1 hEqLo
    have hGCHi := (guardEqRow_sat_iff w hCloseBool hCloseH).1 hEqHi
    have hACT := (andBoolRow_sat_iff w hCloseBool hTgtBool).1 hAndCT
    have hCTBool : w (loc s 37) = 0#64 ∨ w (loc s 37) = 1#64 := by
      rw [hACT]; split <;> simp
    have hORS := (orBoolRow_sat_iff w hSeenBool hCTBool).1 hOrSeen
    have hNC0 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxCLo
    have hNC1 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxCHi
    have hND0 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxDLo
    have hND1 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxDHi
    rcases hSameBool with hS0 | hS1
    · -- Run boundary (`sameNext = false`, `isClose = 1`)
      have hCl1 : w (loc s 13) = 1#64 := by rw [hCloseEq, hS0]; decide
      have hLtA : (sortedLegOfTrace w s).asset < (sortedLegOfTrace w (s + 1)).asset := by
        rw [hS0] at hBL hBH
        simp only [show ¬ ((0#64 : BitVec 64) = 1#64) by decide, ↓reduceIte] at hBL hBH
        rw [hBL, hBH] at hLt
        simp only [sortedLegOfTrace]
        omega
      have hBal : (addLeg (sortedLegOfTrace w s) st).cred +
            (if (sortedLegOfTrace w s).asset = (targetOfTrace w).sp then (targetOfTrace w).mint else 0) =
          (addLeg (sortedLegOfTrace w s) st).deb +
            (if (sortedLegOfTrace w s).asset = (targetOfTrace w).sp then (targetOfTrace w).burn else 0) := by
        rw [← hCFval, ← hDFval, hGCLo hCl1, hGCHi hCl1]
      have hSameF : (sortedLegOfTrace w s).sameNext = false := by
        simp [sortedLegOfTrace, hs7, hS0]
      simp only [stepWith, hSameF, Bool.false_eq_true, ↓reduceIte, closeRun, boundaryOk]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hStNext.1, hStNext.2.1, hNC0, hNC1, if_pos hCl1, if_pos hCl1, hZero]; rfl
      · rw [hStNext.2.2.1, hStNext.2.2.2.1, hND0, hND1, if_pos hCl1, if_pos hCl1, hZero]; rfl
      · rw [hStNext.2.1, hNC1, if_pos hCl1, hZero]; exact Nat.zero_le _
      · rw [hStNext.2.2.2.1, hND1, if_pos hCl1, hZero]; exact Nat.zero_le _
      · rw [hStNext.2.2.2.2, hORS, hACT, hInv.seenEq, addLeg_seen]
        cases hstSeen : st.seen
        · by_cases ht : (sortedLegOfTrace w s).asset = (targetOfTrace w).sp
          · simp [ht, hCl1, hTgtNatIff.2 ht]
          · have hnt : w (loc s 19) ≠ 1#64 := fun h => ht (hTgtNatIff.1 h)
            simp [ht, hnt]
        · simp
      · simp only [addLeg_ok, hInv.okTrue, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨hBal, hLtA⟩
    · -- Run continuation (`sameNext = true`, `isClose = 0`)
      have hCl0 : w (loc s 13) = 0#64 := by rw [hCloseEq, hS1]; decide
      have hEqA : (sortedLegOfTrace w s).asset = (sortedLegOfTrace w (s + 1)).asset := by
        simp only [sortedLegOfTrace]
        exact congrArg BitVec.toNat (hGA hS1)
      have hSameT : (sortedLegOfTrace w s).sameNext = true := by
        simp [sortedLegOfTrace, hs7, hS1]
      simp only [stepWith, hSameT, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hStNext.1, hStNext.2.1, hNC0, hNC1, if_neg (by rw [hCl0]; decide),
          if_neg (by rw [hCl0]; decide)]
        exact hCred1
      · rw [hStNext.2.2.1, hStNext.2.2.2.1, hND0, hND1, if_neg (by rw [hCl0]; decide),
          if_neg (by rw [hCl0]; decide)]
        exact hDeb1
      · rw [hStNext.2.1, hNC1, if_neg (by rw [hCl0]; decide)]
        dsimp only at hC1le
        have := hInv.credHiLe; omega
      · rw [hStNext.2.2.2.1, hND1, if_neg (by rw [hCl0]; decide)]
        dsimp only at hD1le
        have := hInv.debHiLe; omega
      · rw [hStNext.2.2.2.2, hORS, hACT, hInv.seenEq, addLeg_seen, hCl0]
        cases st.seen <;> simp [show ¬ ((0#64 : BitVec 64) = 1#64) by decide]
      · simp [addLeg_ok, hInv.okTrue, hEqA]
  · -- Last leg (`s = 7`, always closes)
    rw [dif_neg hs7]
    rw [if_neg hs7] at hBnd
    simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true] at hBnd
    obtain ⟨_, _, hClEq, hClHi⟩ := hBnd
    have hCl1 : w (loc s 13) = 1#64 := by
      have := (eqLin_sat_iff w _ _).1 hClEq
      simpa [eval_word, eval_const] using this
    have hCloseBool : w (loc s 13) = 0#64 ∨ w (loc s 13) = 1#64 := Or.inr hCl1
    have hCloseH := (maskHiRow_sat_iff w (loc s 13) (loc s 14)).1 hClHi
    have hGCLo := (guardEqRow_sat_iff w hCloseBool hCloseH).1 hEqLo
    have hGCHi := (guardEqRow_sat_iff w hCloseBool hCloseH).1 hEqHi
    have hACT := (andBoolRow_sat_iff w hCloseBool hTgtBool).1 hAndCT
    have hCTBool : w (loc s 37) = 0#64 ∨ w (loc s 37) = 1#64 := by
      rw [hACT]; split <;> simp
    have hORS := (orBoolRow_sat_iff w hSeenBool hCTBool).1 hOrSeen
    have hNC0 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxCLo
    have hNC1 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxCHi
    have hND0 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxDLo
    have hND1 := (muxRow_sat_iff w hCloseBool hCloseH).1 hNxDHi
    have hBal : (addLeg (sortedLegOfTrace w s) st).cred +
          (if (sortedLegOfTrace w s).asset = (targetOfTrace w).sp then (targetOfTrace w).mint else 0) =
        (addLeg (sortedLegOfTrace w s) st).deb +
          (if (sortedLegOfTrace w s).asset = (targetOfTrace w).sp then (targetOfTrace w).burn else 0) := by
      rw [← hCFval, ← hDFval, hGCLo hCl1, hGCHi hCl1]
    simp only [closeRun]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hStNext.1, hStNext.2.1, hNC0, hNC1, if_pos hCl1, if_pos hCl1, hZero]; rfl
    · rw [hStNext.2.2.1, hStNext.2.2.2.1, hND0, hND1, if_pos hCl1, if_pos hCl1, hZero]; rfl
    · rw [hStNext.2.1, hNC1, if_pos hCl1, hZero]; exact Nat.zero_le _
    · rw [hStNext.2.2.2.1, hND1, if_pos hCl1, hZero]; exact Nat.zero_le _
    · rw [hStNext.2.2.2.2, hORS, hACT, hInv.seenEq, addLeg_seen]
      cases hstSeen : st.seen
      · by_cases ht : (sortedLegOfTrace w s).asset = (targetOfTrace w).sp
        · simp [ht, hCl1, hTgtNatIff.2 ht]
        · have hnt : w (loc s 19) ≠ 1#64 := fun h => ht (hTgtNatIff.1 h)
          simp [ht, hnt]
      · simp
    · simp only [addLeg_ok, hInv.okTrue, Bool.true_and, beq_iff_eq]
      exact hBal

/-- **Soundness of `permutedConservationSlab`**: any satisfying witness implies the unsorted turn
legs conserve every asset against `tgt`. -/
theorem permutedConservationSlab_sound (tgt : RawTarget) (unsorted : Fin 8 → RawLeg)
    (w : Nat → BitVec 64)
    (hsat : permutedConservationSlab.Sat (encodePubIo tgt unsorted) w) :
    Conserves tgt.toTarget (unsortedLegs unsorted) := by
  obtain ⟨hlen, hpub, hand, _, hshout⟩ := hsat
  -- 1. Extract public I/O bindings on words `0 .. 26`.
  have hpubGet : ∀ (k : Nat) (hk : k < 27), w k = (encodePubIo tgt unsorted)[k]'(by
      rw [hlen]; simpa [permutedConservationSlab] using hk) := by
    intro k hk
    have hk' : k < permutedConservationSlab.pubIoWords.length := by
      simpa [permutedConservationSlab] using hk
    have hp := hpub k (by rw [hlen]; exact hk') hk'
    simpa [permutedConservationSlab] using hp
  have hwSp : w wSp = tgt.sp := by simpa [wSp, encodePubIo] using hpubGet 0 (by decide)
  have hwMint : w wMint = tgt.mint := by simpa [wMint, encodePubIo] using hpubGet 1 (by decide)
  have hwBurn : w wBurn = tgt.burn := by simpa [wBurn, encodePubIo] using hpubGet 2 (by decide)
  have htgtEq : targetOfTrace w = tgt.toTarget := by
    simp [targetOfTrace, RawTarget.toTarget, hwSp, hwMint, hwBurn]
  have hUnsWord : ∀ (u : Nat) (hu : u < 8),
      w (uAsset u) = (unsorted ⟨u, hu⟩).asset ∧
      w (uAmt u) = (unsorted ⟨u, hu⟩).amt ∧
      w (uIsOut u) = (if (unsorted ⟨u, hu⟩).isOut then 1#64 else 0#64) := by
    intro u hu
    have h0 := hpubGet (3 + 3 * u) (by omega)
    have h1 := hpubGet (3 + 3 * u + 1) (by omega)
    have h2 := hpubGet (3 + 3 * u + 2) (by omega)
    have hFlat : ∀ (k : Nat) (hk : k < 8),
        (encodePubIo tgt unsorted)[3 + 3 * k]? = some (unsorted ⟨k, hk⟩).asset ∧
        (encodePubIo tgt unsorted)[3 + 3 * k + 1]? = some (unsorted ⟨k, hk⟩).amt ∧
        (encodePubIo tgt unsorted)[3 + 3 * k + 2]? = some (if (unsorted ⟨k, hk⟩).isOut then 1#64 else 0#64) := by
      intro k hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | (simp [encodePubIo, List.range_succ]; done) | omega
    obtain ⟨f0, f1, f2⟩ := hFlat u hu
    refine ⟨?_, ?_, ?_⟩
    · rw [uAsset, unsortedOff, h0]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem, f0])
    · rw [uAmt, unsortedOff, h1]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem, f1])
    · rw [uIsOut, unsortedOff, h2]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem, f2])
  -- 2. Extract permutation bijection from `ShoutReadRow`s.
  let p : Nat → Nat := fun s => (w (permOff + s)).toNat
  let q : Nat → Nat := fun u => (w (invOff + u)).toNat
  have hShoutAt : ∀ rd ∈ permShoutReads, rd.Sat permShoutTables w := hshout
  have hp_lt : ∀ s, s < 8 → p s < 8 ∧
      w (sAsset s) = w (uAsset (p s)) ∧
      w (sAmt s) = w (uAmt (p s)) ∧
      w (sIsOut s) = w (uIsOut (p s)) := by
    intro s hs
    have hmem : ⟨0, .word (permOff + s), [.word (sAsset s), .word (sAmt s), .word (sIsOut s)]⟩ ∈ permShoutReads := by
      unfold permShoutReads
      exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩))))
    rcases hShoutAt _ hmem with ⟨decl, hdecl, _, hlt, hvals⟩
    simp only [permShoutTables, List.getElem?_cons_zero, Option.some.injEq] at hdecl
    subst hdecl
    simp only [eval_word] at hlt hvals
    have h0 := hvals 0 (by simp)
    have h1 := hvals 1 (by simp)
    have h2 := hvals 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, eval_word, ShoutTableDecl.entryWord] at h0 h1 h2
    refine ⟨by simpa [p] using hlt, ?_, ?_, ?_⟩
    · simpa [uAsset, p, Nat.mul_comm] using h0
    · simpa [uAmt, p, Nat.mul_comm] using h1
    · simpa [uIsOut, p, Nat.mul_comm] using h2
  have hqp : ∀ s, s < 8 → q (p s) = s := by
    intro s hs
    have hmem : ⟨2, .word (permOff + s), [.const (BitVec.ofNat 64 s)]⟩ ∈ permShoutReads := by
      unfold permShoutReads
      exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩))))
    rcases hShoutAt _ hmem with ⟨decl, hdecl, _, _, hvals⟩
    simp only [permShoutTables, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hdecl
    subst hdecl
    have h0 := hvals 0 (by simp)
    simp only [List.getElem_cons_zero, eval_const, eval_word, ShoutTableDecl.entryWord, Nat.mul_one, Nat.add_zero] at h0
    have hto := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    exact hto.symm
  have hpq : ∀ u, u < 8 → q u < 8 ∧ p (q u) = u := by
    intro u hu
    have hmem : ⟨1, .word (invOff + u), [.const (BitVec.ofNat 64 u)]⟩ ∈ permShoutReads := by
      unfold permShoutReads
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩))
    rcases hShoutAt _ hmem with ⟨decl, hdecl, _, hlt, hvals⟩
    simp only [permShoutTables, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hdecl
    subst hdecl
    simp only [eval_word] at hlt hvals
    have h0 := hvals 0 (by simp)
    simp only [List.getElem_cons_zero, eval_const, ShoutTableDecl.entryWord, Nat.mul_one, Nat.add_zero] at h0
    have hto := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    exact ⟨by simpa [q] using hlt, hto.symm⟩
  -- 3. Unpack bookend rows & run the 8-step conservation scan.
  have hand' : (∀ r ∈ boundaryBookendRows, r.Sat w) ∧ (∀ r ∈ (List.range 8).flatMap stepRows, r.Sat w) :=
    (forall_mem_append').1 hand
  obtain ⟨hBook, hSteps⟩ := hand'
  simp only [boundaryBookendRows, forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true] at hBook
  obtain ⟨hZ, hO, hC0, hC1, hD0, hD1, hS0, hNS, hNSHi, hGMB⟩ := hBook
  have hZero : w wZero = 0#64 := by simpa [eval_word, eval_const] using (eqLin_sat_iff w _ _).1 hZ
  have hOne : w wOne = 1#64 := by simpa [eval_word, eval_const] using (eqLin_sat_iff w _ _).1 hO
  have hInv0 : ScanInv w 0 KSt.init := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
    · have a := (eqLin_sat_iff w _ _).1 hC0
      have b := (eqLin_sat_iff w _ _).1 hC1
      simp only [eval_word, eval_const] at a b; rw [a, b]; rfl
    · have a := (eqLin_sat_iff w _ _).1 hD0
      have b := (eqLin_sat_iff w _ _).1 hD1
      simp only [eval_word, eval_const] at a b; rw [a, b]; rfl
    · have b := (eqLin_sat_iff w _ _).1 hC1
      simp only [eval_word, eval_const] at b; rw [b]; exact Nat.le_refl 0
    · have b := (eqLin_sat_iff w _ _).1 hD1
      simp only [eval_word, eval_const] at b; rw [b]; exact Nat.le_refl 0
    · have s0 := (eqLin_sat_iff w _ _).1 hS0
      simpa [eval_word, eval_const, KSt.init] using s0
  have hStep : ∀ s, s < 8 → ∀ r ∈ stepRows s, r.Sat w := fun s hs r hr =>
    hSteps r (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, hr⟩)
  have hI1 := step_sound w 0 (by decide) _ hZero hOne hInv0 (hStep 0 (by decide))
  simp only [show (0 : Nat) < 7 by decide, ↓reduceDIte] at hI1
  have hI2 := step_sound w 1 (by decide) _ hZero hOne hI1 (hStep 1 (by decide))
  simp only [show (1 : Nat) < 7 by decide, ↓reduceDIte] at hI2
  have hI3 := step_sound w 2 (by decide) _ hZero hOne hI2 (hStep 2 (by decide))
  simp only [show (2 : Nat) < 7 by decide, ↓reduceDIte] at hI3
  have hI4 := step_sound w 3 (by decide) _ hZero hOne hI3 (hStep 3 (by decide))
  simp only [show (3 : Nat) < 7 by decide, ↓reduceDIte] at hI4
  have hI5 := step_sound w 4 (by decide) _ hZero hOne hI4 (hStep 4 (by decide))
  simp only [show (4 : Nat) < 7 by decide, ↓reduceDIte] at hI5
  have hI6 := step_sound w 5 (by decide) _ hZero hOne hI5 (hStep 5 (by decide))
  simp only [show (5 : Nat) < 7 by decide, ↓reduceDIte] at hI6
  have hI7 := step_sound w 6 (by decide) _ hZero hOne hI6 (hStep 6 (by decide))
  simp only [show (6 : Nat) < 7 by decide, ↓reduceDIte] at hI7
  have hI8 := step_sound w 7 (by decide) _ hZero hOne hI7 (hStep 7 (by decide))
  simp only [show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte] at hI8
  -- 4. Apply `Conservation.accepts_iff` on `sortedLegsOfTrace w`.
  have hRunEq : runKernel true (targetOfTrace w) (sortedLegsOfTrace w) KSt.init =
      closeRun (targetOfTrace w) (sortedLegOfTrace w 7).asset
        (addLeg (sortedLegOfTrace w 7)
          (stepWith true (targetOfTrace w) (sortedLegOfTrace w 6) (sortedLegOfTrace w 7).asset
            (stepWith true (targetOfTrace w) (sortedLegOfTrace w 5) (sortedLegOfTrace w 6).asset
              (stepWith true (targetOfTrace w) (sortedLegOfTrace w 4) (sortedLegOfTrace w 5).asset
                (stepWith true (targetOfTrace w) (sortedLegOfTrace w 3) (sortedLegOfTrace w 4).asset
                  (stepWith true (targetOfTrace w) (sortedLegOfTrace w 2) (sortedLegOfTrace w 3).asset
                    (stepWith true (targetOfTrace w) (sortedLegOfTrace w 1) (sortedLegOfTrace w 2).asset
                      (stepWith true (targetOfTrace w) (sortedLegOfTrace w 0) (sortedLegOfTrace w 1).asset
                        KSt.init)))))))) := rfl
  have hOk8 : (runKernel true (targetOfTrace w) (sortedLegsOfTrace w) KSt.init).ok = true := hI8.okTrue
  have hSeen8Eq : w (stSeen 8) =
      if (runKernel true (targetOfTrace w) (sortedLegsOfTrace w) KSt.init).seen then 1#64 else 0#64 :=
    hI8.seenEq
  have hSeen8Bool : w (stSeen 8) = 0#64 ∨ w (stSeen 8) = 1#64 := by
    rw [hSeen8Eq]; cases (runKernel true (targetOfTrace w) (sortedLegsOfTrace w) KSt.init).seen <;> simp
  have hNSEq := (notBoolRow_sat_iff w hSeen8Bool).1 hNS
  have hNSBool : w finalOff = 0#64 ∨ w finalOff = 1#64 := by
    rw [hNSEq]; split <;> simp
  have hNSH := (maskHiRow_sat_iff w finalOff (finalOff + 1)).1 hNSHi
  have hMBGuard := (guardEqRow_sat_iff w hNSBool hNSH).1 hGMB
  have hAcc : accepts true (targetOfTrace w) (sortedLegsOfTrace w) = true := by
    unfold accepts
    simp only [hOk8, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    cases hs8 : (runKernel true (targetOfTrace w) (sortedLegsOfTrace w) KSt.init).seen
    · right
      have hw0 : w (stSeen 8) = 0#64 := by rw [hSeen8Eq, hs8]; rfl
      have hns1 : w finalOff = 1#64 := by rw [hNSEq, hw0]; decide
      exact congrArg BitVec.toNat (hMBGuard hns1)
    · exact Or.inl rfl
  have hConsSorted : Conserves tgt.toTarget (sortedLegsOfTrace w) := by
    rw [← htgtEq]
    exact ((accepts_iff (targetOfTrace w) (sortedLegsOfTrace w)).1 hAcc).2
  -- 5. Transfer `Conserves` from `sortedLegsOfTrace w` to `unsortedLegs unsorted` via `map_perm_of_bij`.
  let fLeg : Nat → Leg := fun i =>
    if h : i < 8 then (unsorted ⟨i, h⟩).toLeg false else ⟨0, 0, false, false⟩
  have hPerm : ((List.range 8).map (fun i => fLeg (p i))).Perm (unsortedLegs unsorted) :=
    map_perm_of_bij fLeg 8 p q (fun s hs => (hp_lt s hs).1) (fun u hu => (hpq u hu).1) hqp
      (fun u hu => (hpq u hu).2)
  have hFieldsEq : ∀ (s : Nat) (h1 : s < (sortedLegsOfTrace w).length)
      (h2 : s < ((List.range 8).map (fun i => fLeg (p i))).length),
      (sortedLegsOfTrace w)[s].asset = ((List.range 8).map (fun i => fLeg (p i)))[s].asset ∧
      (sortedLegsOfTrace w)[s].amt = ((List.range 8).map (fun i => fLeg (p i)))[s].amt ∧
      (sortedLegsOfTrace w)[s].isOut = ((List.range 8).map (fun i => fLeg (p i)))[s].isOut := by
    intro s h1 h2
    have hs : s < 8 := by simpa [sortedLegsOfTrace] using h1
    obtain ⟨hpsLt, hA, hM, hO⟩ := hp_lt s hs
    obtain ⟨huA, huM, huO⟩ := hUnsWord (p s) hpsLt
    simp only [sortedLegsOfTrace, List.getElem_map, List.getElem_range, sortedLegOfTrace, fLeg,
      hpsLt, ↓reduceDIte, RawLeg.toLeg]
    rw [hA, huA, hM, huM, hO, huO]
    refine ⟨rfl, rfl, ?_⟩
    cases (unsorted ⟨p s, hpsLt⟩).isOut <;> decide
  have hConsPerm : Conserves tgt.toTarget ((List.range 8).map (fun i => fLeg (p i))) := by
    intro a
    rw [← credit_sameNext_irrel a (sortedLegsOfTrace w) _ (by simp [sortedLegsOfTrace]) hFieldsEq,
      ← debit_sameNext_irrel a (sortedLegsOfTrace w) _ (by simp [sortedLegsOfTrace]) hFieldsEq]
    exact hConsSorted a
  exact (conserves_of_perm tgt.toTarget hPerm).1 hConsPerm

/-! ## 8. Completeness (`Conserves → ∃ w, Sat`) -/

/-- Local word value `k` (`0 ≤ k < 45`) computed for step `s` from trace `w` and `sameNext`. -/
def stepLocalVal (s : Nat) (sameNext : Bool) (w : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  let outB := w (sIsOut s)
  let outHi := outB <<< 63
  let inB := outB ^^^ 1#64
  let inHi := inB <<< 63
  let amt := w (sAmt s)
  let addCred := if inB = 1#64 then amt else 0#64
  let addDeb := if outB = 1#64 then amt else 0#64
  let cLo := w (stCredLo s)
  let cHi := w (stCredHi s)
  let dLo := w (stDebLo s)
  let dHi := w (stDebHi s)
  let c1Lo := cLo + addCred
  let c1Car : BitVec 64 := if cLo.toNat + addCred.toNat ≥ 2 ^ 64 then 1#64 else 0#64
  let c1Hi := cHi + c1Car
  let d1Lo := dLo + addDeb
  let d1Car : BitVec 64 := if dLo.toNat + addDeb.toNat ≥ 2 ^ 64 then 1#64 else 0#64
  let d1Hi := dHi + d1Car
  let sm : BitVec 64 := if s < 7 then (if sameNext then 1#64 else 0#64) else 0#64
  let smHi := sm <<< 63
  let isCl : BitVec 64 := if s < 7 then sm ^^^ 1#64 else 1#64
  let clHi := isCl <<< 63
  let aCur := w (sAsset s)
  let aNxt := w (sAsset (s + 1))
  let bndLo : BitVec 64 := if sm = 1#64 then 0#64 else aCur
  let bndHi : BitVec 64 := if sm = 1#64 then 1#64 else aNxt
  let bndA1 := bndLo + 1#64
  let bndDiff := bndHi - bndA1
  let sp := w wSp
  let isTgt : BitVec 64 := if aCur = sp then 1#64 else 0#64
  let isTgtHi := isTgt <<< 63
  let ltDir : BitVec 64 := if aCur.toNat < sp.toNat then 1#64 else 0#64
  let ltDirHi := ltDir <<< 63
  let mxLo := if ltDir = 1#64 then aCur else sp
  let mxHi := if ltDir = 1#64 then sp else aCur
  let eqLo := if isTgt = 1#64 then 0#64 else mxLo
  let eqHi := if isTgt = 1#64 then 1#64 else mxHi
  let eqA1 := eqLo + 1#64
  let eqDiff := eqHi - eqA1
  let addMint := if isTgt = 1#64 then w wMint else 0#64
  let addBurn := if isTgt = 1#64 then w wBurn else 0#64
  let cfLo := c1Lo + addMint
  let cfCar : BitVec 64 := if c1Lo.toNat + addMint.toNat ≥ 2 ^ 64 then 1#64 else 0#64
  let cfHi := c1Hi + cfCar
  let dfLo := d1Lo + addBurn
  let dfCar : BitVec 64 := if d1Lo.toNat + addBurn.toNat ≥ 2 ^ 64 then 1#64 else 0#64
  let dfHi := d1Hi + dfCar
  let closeTgt := isCl &&& isTgt
  let nextSeen := w (stSeen s) ||| closeTgt
  let nxCLo := if isCl = 1#64 then 0#64 else c1Lo
  let nxCHi := if isCl = 1#64 then 0#64 else c1Hi
  let nxDLo := if isCl = 1#64 then 0#64 else d1Lo
  let nxDHi := if isCl = 1#64 then 0#64 else d1Hi
  match k with
  | 0 => outHi | 1 => inB | 2 => inHi | 3 => addCred | 4 => addDeb
  | 5 => c1Lo | 6 => c1Car | 7 => c1Hi | 8 => d1Lo | 9 => d1Car | 10 => d1Hi
  | 11 => sm | 12 => smHi | 13 => isCl | 14 => clHi
  | 15 => bndLo | 16 => bndHi | 17 => bndA1 | 18 => bndDiff
  | 19 => isTgt | 20 => isTgtHi | 21 => ltDir | 22 => ltDirHi | 23 => mxLo | 24 => mxHi
  | 25 => eqLo | 26 => eqHi | 27 => eqA1 | 28 => eqDiff
  | 29 => addMint | 30 => addBurn | 31 => cfLo | 32 => cfCar | 33 => cfHi
  | 34 => dfLo | 35 => dfCar | 36 => dfHi | 37 => closeTgt
  | 40 => nxCLo | 41 => nxCHi | 42 => nxDLo | 43 => nxDHi | 44 => nextSeen
  | _ => 0#64

/-- Fill the 45 local words of step `s` cleanly from the current trace `w` and `sameNext` flag. -/
def fillStep (s : Nat) (sameNext : Bool) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun k =>
    if stepOff + s * stepStride ≤ k ∧ k < stepOff + (s + 1) * stepStride then
      stepLocalVal s sameNext w (k - (stepOff + s * stepStride))
    else w k

private theorem fillStep_outside (s : Nat) (sm : Bool) (w : Nat → BitVec 64) {k : Nat}
    (hk : k < stepOff + s * stepStride ∨ stepOff + (s + 1) * stepStride ≤ k) :
    fillStep s sm w k = w k := by
  unfold fillStep
  split
  · exfalso; unfold stepStride at *; omega
  · rfl

private theorem fillStep_loc (s : Nat) (sm : Bool) (w : Nat → BitVec 64) {k : Nat} (hk : k < 45) :
    fillStep s sm w (loc s k) = stepLocalVal s sm w k := by
  unfold fillStep loc
  split
  · congr 1; unfold stepStride; omega
  · exfalso; unfold stepStride at *; omega

set_option maxRecDepth 200000 in
/-- Every `stepRows s` row only mentions words below `stepOff + (s + 1) * stepStride`. -/
private theorem stepRows_lt (s : Nat) (hs : s < 8) :
    ∀ r ∈ stepRows s, r.Bounded (stepOff + (s + 1) * stepStride) := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s
  all_goals first | decide +kernel | omega

private theorem eqBoolRows_complete (w : Nat → BitVec 64)
    {x y wZ wO b bHi ltDir ltDirHi mxLo mxHi lo hi a1 diff : Nat}
    (hZ : w wZ = 0#64) (hO : w wO = 1#64)
    (hb : w b = if w x = w y then 1#64 else 0#64)
    (hbH : w bHi = w b <<< 63)
    (hd : w ltDir = if (w x).toNat < (w y).toNat then 1#64 else 0#64)
    (hdH : w ltDirHi = w ltDir <<< 63)
    (hml : w mxLo = if w ltDir = 1#64 then w x else w y)
    (hmh : w mxHi = if w ltDir = 1#64 then w y else w x)
    (hl : w lo = if w b = 1#64 then 0#64 else w mxLo)
    (hh : w hi = if w b = 1#64 then 1#64 else w mxHi)
    (ha1 : w a1 = w lo + 1#64)
    (hdiff : w diff = w hi - w a1) :
    ∀ r ∈ eqBoolRows x y wZ wO b bHi ltDir ltDirHi mxLo mxHi lo hi a1 diff, r.Sat w := by
  have hbBool : w b = 0#64 ∨ w b = 1#64 := by rw [hb]; split <;> simp
  have hdBool : w ltDir = 0#64 ∨ w ltDir = 1#64 := by rw [hd]; split <;> simp
  unfold eqBoolRows
  rw [forall_mem_append']
  refine ⟨?_, ?_⟩
  · simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨(boolRow_sat_iff w b).2 hbBool, (maskHiRow_sat_iff w b bHi).2 hbH,
      (boolRow_sat_iff w ltDir).2 hdBool, (maskHiRow_sat_iff w ltDir ltDirHi).2 hdH,
      (guardEqRow_sat_iff w hbBool hbH).2 (fun h1 => by
        rw [hb] at h1; by_cases hxy : w x = w y
        · exact hxy
        · rw [if_neg hxy] at h1; exact absurd h1 (by decide)),
      (muxRow_sat_iff w hdBool hdH).2 hml,
      (muxRow_sat_iff w hdBool hdH).2 hmh,
      (muxRow_sat_iff w hbBool hbH).2 (by rwa [hZ]),
      (muxRow_sat_iff w hbBool hbH).2 (by rwa [hO])⟩
  · rw [strictLtRows_sat_iff w hO]
    have hlt : (w lo).toNat < (w hi).toNat := by
      by_cases hxy : w x = w y
      · have h1 : w b = 1#64 := by rw [hb, if_pos hxy]
        rw [hl, hh, if_pos h1, if_pos h1]; decide
      · have h0 : w b = 0#64 := by rw [hb, if_neg hxy]
        have hne : (w x).toNat ≠ (w y).toNat := fun e => hxy (BitVec.eq_of_toNat_eq e)
        rw [hl, hh, if_neg (by rw [h0]; decide), if_neg (by rw [h0]; decide), hml, hmh]
        by_cases hxyLt : (w x).toNat < (w y).toNat
        · have hd1 : w ltDir = 1#64 := by rw [hd, if_pos hxyLt]
          rw [if_pos hd1, if_pos hd1]; exact hxyLt
        · have hd0 : w ltDir = 0#64 := by rw [hd, if_neg hxyLt]
          rw [if_neg (by rw [hd0]; decide), if_neg (by rw [hd0]; decide)]; omega
    have hhiLt := (w hi).isLt
    have ha1Nat : (w a1).toNat = (w lo).toNat + 1 := by
      rw [ha1, BitVec.toNat_add]
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hdiffNat : (w diff).toNat = (w hi).toNat - (w a1).toNat := by
      rw [hdiff, BitVec.toNat_sub]
      have hsub : 2 ^ 64 - (w a1).toNat + (w hi).toNat = ((w hi).toNat - (w a1).toNat) + 2 ^ 64 := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem step_complete (s : Nat) (hs : s < 8) (sameNext : Bool)
    (w : Nat → BitVec 64) (st : KSt)
    (hZ : w wZero = 0#64) (hO : w wOne = 1#64)
    (hOutBool : w (sIsOut s) = 0#64 ∨ w (sIsOut s) = 1#64)
    (hInv : ScanInv w s st)
    (hGood : if _hs7 : s < 7 then
      let l : Leg := ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64), sameNext⟩
      (stepWith true (targetOfTrace w) l (w (sAsset (s + 1))).toNat st).ok = true
    else
      let l : Leg := ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64), false⟩
      (closeRun (targetOfTrace w) l.asset (addLeg l st)).ok = true) :
    let w' := fillStep s sameNext w
    (∀ r ∈ stepRows s, r.Sat w') ∧
    (if _hs7 : s < 7 then
      ScanInv w' (s + 1) (stepWith true (targetOfTrace w') (sortedLegOfTrace w' s)
        (sortedLegOfTrace w' (s + 1)).asset st)
    else
      ScanInv w' (s + 1) (closeRun (targetOfTrace w') (sortedLegOfTrace w' s).asset
        (addLeg (sortedLegOfTrace w' s) st))) := by
  intro w'
  -- Words below `stepOff + s * stepStride` are unchanged by `fillStep s`.
  have hPre : ∀ k, k < stepOff + s * stepStride → w' k = w k := fun k hk =>
    fillStep_outside s sameNext w (Or.inl hk)
  have hZ' : w' wZero = 0#64 := (hPre wZero (by simp [wZero, stepOff]; omega)).trans hZ
  have hO' : w' wOne = 1#64 := (hPre wOne (by simp [wOne, stepOff]; omega)).trans hO
  have hSp' : w' wSp = w wSp := hPre wSp (by simp [wSp, stepOff]; omega)
  have hMint' : w' wMint = w wMint := hPre wMint (by simp [wMint, stepOff]; omega)
  have hBurn' : w' wBurn = w wBurn := hPre wBurn (by simp [wBurn, stepOff]; omega)
  have hA' : w' (sAsset s) = w (sAsset s) := hPre _ (by simp [sAsset, sortedOff, stepOff]; omega)
  have hAn' : ∀ (_ : s < 7), w' (sAsset (s + 1)) = w (sAsset (s + 1)) := fun _ =>
    hPre _ (by simp [sAsset, sortedOff, stepOff]; omega)
  have hAmt' : w' (sAmt s) = w (sAmt s) := hPre _ (by simp [sAmt, sortedOff, stepOff]; omega)
  have hOut' : w' (sIsOut s) = w (sIsOut s) := hPre _ (by simp [sIsOut, sortedOff, stepOff]; omega)
  have hCLo' : w' (stCredLo s) = w (stCredLo s) := hPre _ (by
    unfold stCredLo stOff; split <;> simp [initStOff, stepOff, stepStride] <;> omega)
  have hCHi' : w' (stCredHi s) = w (stCredHi s) := hPre _ (by
    unfold stCredHi stOff; split <;> simp [initStOff, stepOff, stepStride] <;> omega)
  have hDLo' : w' (stDebLo s) = w (stDebLo s) := hPre _ (by
    unfold stDebLo stOff; split <;> simp [initStOff, stepOff, stepStride] <;> omega)
  have hDHi' : w' (stDebHi s) = w (stDebHi s) := hPre _ (by
    unfold stDebHi stOff; split <;> simp [initStOff, stepOff, stepStride] <;> omega)
  have hSeen' : w' (stSeen s) = w (stSeen s) := hPre _ (by
    unfold stSeen stOff; split <;> simp [initStOff, stepOff, stepStride] <;> omega)
  have hInv' : ScanInv w' s st :=
    ⟨by rw [hCLo', hCHi']; exact hInv.credEq,
     by rw [hDLo', hDHi']; exact hInv.debEq,
     by rw [hCHi']; exact hInv.credHiLe,
     by rw [hDHi']; exact hInv.debHiLe,
     by rw [hSeen']; exact hInv.seenEq,
     hInv.okTrue⟩
  have evalLoc : ∀ (k : Nat), k < 45 → w' (loc s k) = stepLocalVal s sameNext w k :=
    fun k hk => fillStep_loc s sameNext w hk
  -- Helper for 128-bit high-word no-overflow (`hi ≤ 8` -> `hi + 1 < 2^64`).
  have addHi_noOv : ∀ (hi car : BitVec 64), hi.toNat ≤ 9 → (car = 0#64 ∨ car = 1#64) →
      hi.toNat + car.toNat = (hi + car).toNat ∧ (hi + car).toNat ≤ hi.toNat + 1 := by
    intro hi car hhi hc
    have hcLe : car.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Prove all `stepRows s` hold on `w'`, then invoke `step_sound` to obtain `ScanInv w' (s + 1)` for free!
  have hRowsSat : ∀ r ∈ stepRows s, r.Sat w' := by
    unfold stepRows
    rw [forall_mem_append', forall_mem_append']
    have hOutBool' : w' (sIsOut s) = 0#64 ∨ w' (sIsOut s) = 1#64 := hOut' ▸ hOutBool
    have h0 : w' (loc s 0) = w (sIsOut s) <<< 63 := evalLoc 0 (by decide)
    have h1 : w' (loc s 1) = w (sIsOut s) ^^^ 1#64 := evalLoc 1 (by decide)
    have h2 : w' (loc s 2) = w' (loc s 1) <<< 63 := by rw [h1]; exact evalLoc 2 (by decide)
    have h3 : w' (loc s 3) = if w' (loc s 1) = 1#64 then w (sAmt s) else 0#64 := by rw [h1]; exact evalLoc 3 (by decide)
    have h4 : w' (loc s 4) = if w (sIsOut s) = 1#64 then w (sAmt s) else 0#64 := evalLoc 4 (by decide)
    have h5 : w' (loc s 5) = w (stCredLo s) + w' (loc s 3) := by rw [h3, h1]; exact evalLoc 5 (by decide)
    have h6 : w' (loc s 6) = if (w (stCredLo s)).toNat + (w' (loc s 3)).toNat ≥ 2 ^ 64 then 1#64 else 0#64 := by
      rw [h3, h1]; exact evalLoc 6 (by decide)
    have h7 : w' (loc s 7) = w (stCredHi s) + w' (loc s 6) := by rw [h6, h3, h1]; exact evalLoc 7 (by decide)
    have h8 : w' (loc s 8) = w (stDebLo s) + w' (loc s 4) := by rw [h4]; exact evalLoc 8 (by decide)
    have h9 : w' (loc s 9) = if (w (stDebLo s)).toNat + (w' (loc s 4)).toNat ≥ 2 ^ 64 then 1#64 else 0#64 := by
      rw [h4]; exact evalLoc 9 (by decide)
    have h10 : w' (loc s 10) = w (stDebHi s) + w' (loc s 9) := by rw [h9, h4]; exact evalLoc 10 (by decide)
    have h11 : w' (loc s 11) = if s < 7 then (if sameNext then 1#64 else 0#64) else 0#64 := evalLoc 11 (by decide)
    have h12 : w' (loc s 12) = w' (loc s 11) <<< 63 := by rw [h11]; exact evalLoc 12 (by decide)
    have h13 : w' (loc s 13) = if s < 7 then w' (loc s 11) ^^^ 1#64 else 1#64 := by rw [h11]; exact evalLoc 13 (by decide)
    have h14 : w' (loc s 14) = w' (loc s 13) <<< 63 := by rw [h13, h11]; exact evalLoc 14 (by decide)
    have h15 : w' (loc s 15) = if w' (loc s 11) = 1#64 then 0#64 else w (sAsset s) := by rw [h11]; exact evalLoc 15 (by decide)
    have h16 : w' (loc s 16) = if w' (loc s 11) = 1#64 then 1#64 else w (sAsset (s + 1)) := by rw [h11]; exact evalLoc 16 (by decide)
    have h17 : w' (loc s 17) = w' (loc s 15) + 1#64 := by rw [h15, h11]; exact evalLoc 17 (by decide)
    have h18 : w' (loc s 18) = w' (loc s 16) - w' (loc s 17) := by rw [h17, h16, h15, h11]; exact evalLoc 18 (by decide)
    have h19 : w' (loc s 19) = if w (sAsset s) = w wSp then 1#64 else 0#64 := evalLoc 19 (by decide)
    have h20 : w' (loc s 20) = w' (loc s 19) <<< 63 := by rw [h19]; exact evalLoc 20 (by decide)
    have h21 : w' (loc s 21) = if (w (sAsset s)).toNat < (w wSp).toNat then 1#64 else 0#64 := evalLoc 21 (by decide)
    have h22 : w' (loc s 22) = w' (loc s 21) <<< 63 := by rw [h21]; exact evalLoc 22 (by decide)
    have h23 : w' (loc s 23) = if w' (loc s 21) = 1#64 then w (sAsset s) else w wSp := by rw [h21]; exact evalLoc 23 (by decide)
    have h24 : w' (loc s 24) = if w' (loc s 21) = 1#64 then w wSp else w (sAsset s) := by rw [h21]; exact evalLoc 24 (by decide)
    have h25 : w' (loc s 25) = if w' (loc s 19) = 1#64 then 0#64 else w' (loc s 23) := by rw [h23, h21, h19]; exact evalLoc 25 (by decide)
    have h26 : w' (loc s 26) = if w' (loc s 19) = 1#64 then 1#64 else w' (loc s 24) := by rw [h24, h21, h19]; exact evalLoc 26 (by decide)
    have h27 : w' (loc s 27) = w' (loc s 25) + 1#64 := by rw [h25, h23, h21, h19]; exact evalLoc 27 (by decide)
    have h28 : w' (loc s 28) = w' (loc s 26) - w' (loc s 27) := by rw [h27, h26, h25, h24, h23, h21, h19]; exact evalLoc 28 (by decide)
    have h29 : w' (loc s 29) = if w' (loc s 19) = 1#64 then w wMint else 0#64 := by rw [h19]; exact evalLoc 29 (by decide)
    have h30 : w' (loc s 30) = if w' (loc s 19) = 1#64 then w wBurn else 0#64 := by rw [h19]; exact evalLoc 30 (by decide)
    have h31 : w' (loc s 31) = w' (loc s 5) + w' (loc s 29) := by rw [h5, h3, h1, h29, h19]; exact evalLoc 31 (by decide)
    have h32 : w' (loc s 32) = if (w' (loc s 5)).toNat + (w' (loc s 29)).toNat ≥ 2 ^ 64 then 1#64 else 0#64 := by
      rw [h5, h3, h1, h29, h19]; exact evalLoc 32 (by decide)
    have h33 : w' (loc s 33) = w' (loc s 7) + w' (loc s 32) := by
      rw [h32, h7, h6, h5, h3, h1, h29, h19]; exact evalLoc 33 (by decide)
    have h34 : w' (loc s 34) = w' (loc s 8) + w' (loc s 30) := by rw [h8, h4, h30, h19]; exact evalLoc 34 (by decide)
    have h35 : w' (loc s 35) = if (w' (loc s 8)).toNat + (w' (loc s 30)).toNat ≥ 2 ^ 64 then 1#64 else 0#64 := by
      rw [h8, h4, h30, h19]; exact evalLoc 35 (by decide)
    have h36 : w' (loc s 36) = w' (loc s 10) + w' (loc s 35) := by
      rw [h35, h10, h9, h8, h4, h30, h19]; exact evalLoc 36 (by decide)
    have h37 : w' (loc s 37) = w' (loc s 13) &&& w' (loc s 19) := by rw [h13, h11, h19]; exact evalLoc 37 (by decide)
    have h40 : w' (loc s 40) = if w' (loc s 13) = 1#64 then 0#64 else w' (loc s 5) := by
      rw [h13, h11, h5, h3, h1]; exact evalLoc 40 (by decide)
    have h41 : w' (loc s 41) = if w' (loc s 13) = 1#64 then 0#64 else w' (loc s 7) := by
      rw [h13, h11, h7, h6, h3, h1]; exact evalLoc 41 (by decide)
    have h42 : w' (loc s 42) = if w' (loc s 13) = 1#64 then 0#64 else w' (loc s 8) := by
      rw [h13, h11, h8, h4]; exact evalLoc 42 (by decide)
    have h43 : w' (loc s 43) = if w' (loc s 13) = 1#64 then 0#64 else w' (loc s 10) := by
      rw [h13, h11, h10, h9, h4]; exact evalLoc 43 (by decide)
    have h44 : w' (loc s 44) = w (stSeen s) ||| w' (loc s 37) := by
      rw [h37, h13, h11, h19]; exact evalLoc 44 (by decide)
    have hInBool' : w' (loc s 1) = 0#64 ∨ w' (loc s 1) = 1#64 := by
      rw [h1]; rcases hOutBool with h | h <;> rw [h] <;> decide
    have hC1carBool : w' (loc s 6) = 0#64 ∨ w' (loc s 6) = 1#64 := by rw [h6]; split <;> simp
    have hD1carBool : w' (loc s 9) = 0#64 ∨ w' (loc s 9) = 1#64 := by rw [h9]; split <;> simp
    have hC1hiOk := addHi_noOv (w (stCredHi s)) (w' (loc s 6)) (by have := hInv.credHiLe; omega) hC1carBool
    have hD1hiOk := addHi_noOv (w (stDebHi s)) (w' (loc s 9)) (by have := hInv.debHiLe; omega) hD1carBool
    have hC1hiLe : (w' (loc s 7)).toNat ≤ 9 := by rw [h7]; have := hInv.credHiLe; omega
    have hD1hiLe : (w' (loc s 10)).toNat ≤ 9 := by rw [h10]; have := hInv.debHiLe; omega
    have hCFcarBool : w' (loc s 32) = 0#64 ∨ w' (loc s 32) = 1#64 := by rw [h32]; split <;> simp
    have hDFcarBool : w' (loc s 35) = 0#64 ∨ w' (loc s 35) = 1#64 := by rw [h35]; split <;> simp
    have hCFhiOk := addHi_noOv (w' (loc s 7)) (w' (loc s 32)) hC1hiLe hCFcarBool
    have hDFhiOk := addHi_noOv (w' (loc s 10)) (w' (loc s 35)) hD1hiLe hDFcarBool
    have hTgtBool' : w' (loc s 19) = 0#64 ∨ w' (loc s 19) = 1#64 := by rw [h19]; split <;> simp
    have hCloseBool' : w' (loc s 13) = 0#64 ∨ w' (loc s 13) = 1#64 := by
      rw [h13]; split
      · rw [h11, if_pos ‹s < 7›]; cases sameNext <;> decide
      · exact Or.inr rfl
    have hSeenBool' : w' (stSeen s) = 0#64 ∨ w' (stSeen s) = 1#64 := by
      rw [hInv'.seenEq]; cases st.seen <;> simp
    have hCloseTgtBool' : w' (loc s 37) = 0#64 ∨ w' (loc s 37) = 1#64 := by
      rw [h37]
      rcases hCloseBool' with ha | ha <;> rcases hTgtBool' with hb | hb <;> rw [ha, hb] <;> decide
    -- 128-bit sums of `cf` and `df` match `closeRun`
    have hC1nat : (w' (loc s 5)).toNat + 2 ^ 64 * (w' (loc s 7)).toNat =
        (addLeg ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64), false⟩ st).cred := by
      have h128 := add128_toNat (lo := w (stCredLo s)) (hi := w (stCredHi s))
        (x := w' (loc s 3)) (lo' := w' (loc s 5)) (carry := w' (loc s 6)) (hi' := w' (loc s 7))
        h5 h6 (by rw [h7]; exact hC1hiOk.1)
      rw [h128.1, hInv.credEq, addLeg_cred, h3, h1]
      rcases hOutBool with ho | ho <;> simp [ho]
    have hD1nat : (w' (loc s 8)).toNat + 2 ^ 64 * (w' (loc s 10)).toNat =
        (addLeg ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64), false⟩ st).deb := by
      have h128 := add128_toNat (lo := w (stDebLo s)) (hi := w (stDebHi s))
        (x := w' (loc s 4)) (lo' := w' (loc s 8)) (carry := w' (loc s 9)) (hi' := w' (loc s 10))
        h8 h9 (by rw [h10]; exact hD1hiOk.1)
      rw [h128.1, hInv.debEq, addLeg_deb, h4]
      rcases hOutBool with ho | ho <;> simp [ho]
    have hCFnat : (w' (loc s 31)).toNat + 2 ^ 64 * (w' (loc s 33)).toNat =
        (addLeg ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64), false⟩ st).cred +
          if (w (sAsset s)).toNat = (w wSp).toNat then (w wMint).toNat else 0 := by
      have h128 := add128_toNat (lo := w' (loc s 5)) (hi := w' (loc s 7))
        (x := w' (loc s 29)) (lo' := w' (loc s 31)) (carry := w' (loc s 32)) (hi' := w' (loc s 33))
        h31 h32 (by rw [h33]; exact hCFhiOk.1)
      rw [h128.1, hC1nat, h29, h19]
      by_cases ht : w (sAsset s) = w wSp
      · have ht' : (w (sAsset s)).toNat = (w wSp).toNat := congrArg BitVec.toNat ht
        simp [ht, ht']
      · have ht' : ¬ (w (sAsset s)).toNat = (w wSp).toNat := fun e => ht (BitVec.eq_of_toNat_eq e)
        simp [ht, ht']
    have hDFnat : (w' (loc s 34)).toNat + 2 ^ 64 * (w' (loc s 36)).toNat =
        (addLeg ⟨(w (sAsset s)).toNat, (w (sAmt s)).toNat, decide (w (sIsOut s) = 1#64), false⟩ st).deb +
          if (w (sAsset s)).toNat = (w wSp).toNat then (w wBurn).toNat else 0 := by
      have h128 := add128_toNat (lo := w' (loc s 8)) (hi := w' (loc s 10))
        (x := w' (loc s 30)) (lo' := w' (loc s 34)) (carry := w' (loc s 35)) (hi' := w' (loc s 36))
        h34 h35 (by rw [h36]; exact hDFhiOk.1)
      rw [h128.1, hD1nat, h30, h19]
      by_cases ht : w (sAsset s) = w wSp
      · have ht' : (w (sAsset s)).toNat = (w wSp).toNat := congrArg BitVec.toNat ht
        simp [ht, ht']
      · have ht' : ¬ (w (sAsset s)).toNat = (w wSp).toNat := fun e => ht (BitVec.eq_of_toNat_eq e)
        simp [ht, ht']
    have hCloseBal : w' (loc s 13) = 1#64 → w' (loc s 31) = w' (loc s 34) ∧ w' (loc s 33) = w' (loc s 36) := by
      intro hcl1
      have heq128 : (w' (loc s 31)).toNat + 2 ^ 64 * (w' (loc s 33)).toNat =
          (w' (loc s 34)).toNat + 2 ^ 64 * (w' (loc s 36)).toNat := by
        rw [hCFnat, hDFnat]
        by_cases hs7 : s < 7
        · rw [dif_pos hs7] at hGood
          have hsm0 : sameNext = false := by
            rw [h13, if_pos hs7, h11, if_pos hs7] at hcl1
            cases hsn : sameNext
            · rfl
            · simp [hsn] at hcl1
          simp only [stepWith, hsm0, Bool.false_eq_true, ↓reduceIte, closeRun, boundaryOk,
            Bool.and_eq_true, beq_iff_eq, targetOfTrace] at hGood
          exact hGood.1.2
        · rw [dif_neg hs7] at hGood
          simp only [closeRun, Bool.and_eq_true, beq_iff_eq, targetOfTrace] at hGood
          exact hGood.2
      have hlo1 := (w' (loc s 31)).isLt
      have hlo2 := (w' (loc s 34)).isLt
      exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
    refine ⟨⟨?acc, ?bnd⟩, ?cls⟩
    case acc =>
      rw [forall_mem_append', forall_mem_append']
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨(boolRow_sat_iff w' _).2 hOutBool',
          (maskHiRow_sat_iff w' _ _).2 (by rw [h0, hOut']),
          (notBoolRow_sat_iff w' hOutBool').2 (by rw [h1, hOut']; rcases hOutBool with h | h <;> simp [h]),
          (maskHiRow_sat_iff w' _ _).2 h2,
          (muxZeroRow_sat_iff w' hInBool' h2).2 (by rw [h3, hAmt']),
          (muxZeroRow_sat_iff w' hOutBool' (by rw [h0, hOut'])).2 (by rw [h4, hOut', hAmt'])⟩
      · rw [add128Rows_sat_iff]
        refine ⟨by rw [h5, hCLo'], by rw [h6, hCLo'], by rw [hCHi', h7]; exact hC1hiOk.1⟩
      · rw [add128Rows_sat_iff]
        refine ⟨by rw [h8, hDLo'], by rw [h9, hDLo'], by rw [hDHi', h10]; exact hD1hiOk.1⟩
    case bnd =>
      by_cases hs7 : s < 7
      · rw [if_pos hs7]
        rw [dif_pos hs7] at hGood
        have hSmBool' : w' (loc s 11) = 0#64 ∨ w' (loc s 11) = 1#64 := by
          rw [h11, if_pos hs7]; cases sameNext <;> simp
        rw [forall_mem_append']
        refine ⟨?_, ?_⟩
        · simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
          refine ⟨(boolRow_sat_iff w' _).2 hSmBool',
            (maskHiRow_sat_iff w' _ _).2 h12,
            (notBoolRow_sat_iff w' hSmBool').2 (by
              rw [h13, if_pos hs7, h11, if_pos hs7]; cases sameNext <;> decide),
            (maskHiRow_sat_iff w' _ _).2 h14,
            (guardEqRow_sat_iff w' hSmBool' h12).2 (fun hsm1 => by
              rw [h11, if_pos hs7] at hsm1
              cases hsn : sameNext
              · simp [hsn] at hsm1
              · simp only [stepWith, hsn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hGood
                rw [hA', hAn' hs7]
                exact BitVec.eq_of_toNat_eq hGood.2),
            (muxRow_sat_iff w' hSmBool' h12).2 (by rw [h15, hZ', hA']),
            (muxRow_sat_iff w' hSmBool' h12).2 (by rw [h16, hO', hAn' hs7])⟩
        · rw [strictLtRows_sat_iff w' hO']
          have hltB : (w' (loc s 15)).toNat < (w' (loc s 16)).toNat := by
            rw [h15, h16, h11, if_pos hs7]
            cases hsn : sameNext
            · simp only [hsn, Bool.false_eq_true, ↓reduceIte,
                show ¬ ((0#64 : BitVec 64) = 1#64) by decide]
              simp only [stepWith, hsn, Bool.false_eq_true, ↓reduceIte, boundaryOk,
                Bool.and_eq_true, decide_eq_true_eq] at hGood
              exact hGood.2
            · simp [hsn]
          have hhiLt := (w' (loc s 16)).isLt
          have ha1Nat : (w' (loc s 17)).toNat = (w' (loc s 15)).toNat + 1 := by
            rw [h17, BitVec.toNat_add]
            have h1v : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [h1v, Nat.mod_eq_of_lt (by omega)]
          have hdiffNat : (w' (loc s 18)).toNat = (w' (loc s 16)).toNat - (w' (loc s 17)).toNat := by
            rw [h18, BitVec.toNat_sub]
            have hsub : 2 ^ 64 - (w' (loc s 17)).toNat + (w' (loc s 16)).toNat =
                ((w' (loc s 16)).toNat - (w' (loc s 17)).toNat) + 2 ^ 64 := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp only
          omega
      · rw [if_neg hs7]
        simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨(eqLin_sat_iff w' _ _).2 (by simp [eval_word, eval_const, h11, if_neg hs7]),
          (maskHiRow_sat_iff w' _ _).2 h12,
          (eqLin_sat_iff w' _ _).2 (by simp [eval_word, eval_const, h13, if_neg hs7]),
          (maskHiRow_sat_iff w' _ _).2 h14⟩
    case cls =>
      rw [forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_append']
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact eqBoolRows_complete w' hZ' hO'
          (by rw [h19, hA', hSp']) h20
          (by rw [h21, hA', hSp']) h22
          (by rw [h23, hA', hSp']) (by rw [h24, hA', hSp'])
          h25 h26 h27 h28
      · simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨(muxZeroRow_sat_iff w' hTgtBool' h20).2 (by rw [h29, hMint']),
          (muxZeroRow_sat_iff w' hTgtBool' h20).2 (by rw [h30, hBurn'])⟩
      · rw [add128Rows_sat_iff]
        refine ⟨h31, h32, by rw [h33]; exact hCFhiOk.1⟩
      · rw [add128Rows_sat_iff]
        refine ⟨h34, h35, by rw [h36]; exact hDFhiOk.1⟩
      · simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨(guardEqRow_sat_iff w' hCloseBool' h14).2 (fun h => (hCloseBal h).1),
          (guardEqRow_sat_iff w' hCloseBool' h14).2 (fun h => (hCloseBal h).2),
          (andBoolRow_sat_iff w' hCloseBool' hTgtBool').2 (by
            rw [h37]; rcases hCloseBool' with ha | ha <;> rcases hTgtBool' with hb | hb <;> rw [ha, hb] <;> decide),
          (orBoolRow_sat_iff w' hSeenBool' hCloseTgtBool').2 (by
            rw [h44, ← hSeen']; rcases hSeenBool' with ha | ha <;> rcases hCloseTgtBool' with hb | hb <;> rw [ha, hb] <;> decide),
          (muxRow_sat_iff w' hCloseBool' h14).2 (by rw [h40, hZ']),
          (muxRow_sat_iff w' hCloseBool' h14).2 (by rw [h41, hZ']),
          (muxRow_sat_iff w' hCloseBool' h14).2 (by rw [h42, hZ']),
          (muxRow_sat_iff w' hCloseBool' h14).2 (by rw [h43, hZ'])⟩
  exact ⟨hRowsSat, step_sound w' s hs st hZ' hO' hInv' hRowsSat⟩

/-- **Completeness of `permutedConservationSlab`**: whenever the unsorted turn legs conserve every
asset against `tgt`, there exists a satisfying word trace `w`. -/
theorem permutedConservationSlab_complete (tgt : RawTarget) (unsorted : Fin 8 → RawLeg)
    (hcons : Conserves tgt.toTarget (unsortedLegs unsorted)) :
    ∃ w : Nat → BitVec 64, permutedConservationSlab.Sat (encodePubIo tgt unsorted) w := by
  let key : Nat → Nat := fun u =>
    if h : u < 8 then (unsorted ⟨u, h⟩).asset.toNat else 0
  obtain ⟨p, q, hp, hq, hqp, hpq, hord⟩ := exists_sorting_bij 8 key
  let sameNextFn : Nat → Bool := fun s =>
    if s < 7 then decide (key (p s) = key (p (s + 1))) else false
  let sLeg : Nat → Leg := fun s =>
    let u := p s
    if h : u < 8 then (unsorted ⟨u, h⟩).toLeg (sameNextFn s) else ⟨0, 0, false, false⟩
  let sLegs : List Leg := (List.range 8).map sLeg
  have hWellRun : WellRun sLegs := by
    have hstep : ∀ s, s < 7 →
        (if (sLeg s).sameNext then (sLeg s).asset = (sLeg (s + 1)).asset
         else (sLeg s).asset < (sLeg (s + 1)).asset) := by
      intro s hs
      have hps := hp s (by omega)
      have hps1 := hp (s + 1) (by omega)
      have hle := hord s (by omega)
      simp only [sLeg, hps, hps1, ↓reduceDIte, RawLeg.toLeg, sameNextFn, hs, ↓reduceIte]
      simp only [key, hps, hps1, ↓reduceDIte] at hle ⊢
      by_cases heq : (unsorted ⟨p s, hps⟩).asset.toNat = (unsorted ⟨p (s + 1), hps1⟩).asset.toNat
      · simp [heq]
      · simp [heq]; omega
    simp only [sLegs, List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, List.cons_append, WellRun]
    exact ⟨hstep 0 (by decide), hstep 1 (by decide), hstep 2 (by decide), hstep 3 (by decide),
      hstep 4 (by decide), hstep 5 (by decide), hstep 6 (by decide), trivial⟩
  let fLeg : Nat → Leg := fun u =>
    if h : u < 8 then (unsorted ⟨u, h⟩).toLeg false else ⟨0, 0, false, false⟩
  have hPerm : ((List.range 8).map (fun s => fLeg (p s))).Perm (unsortedLegs unsorted) :=
    map_perm_of_bij fLeg 8 p q hp hq hqp hpq
  have hConsPerm : Conserves tgt.toTarget ((List.range 8).map (fun s => fLeg (p s))) :=
    (conserves_of_perm tgt.toTarget hPerm).2 hcons
  have hConsSorted : Conserves tgt.toTarget sLegs := by
    have hFEq : ∀ (s : Nat) (h1 : s < sLegs.length)
        (h2 : s < ((List.range 8).map (fun i => fLeg (p i))).length),
        sLegs[s].asset = ((List.range 8).map (fun i => fLeg (p i)))[s].asset ∧
        sLegs[s].amt = ((List.range 8).map (fun i => fLeg (p i)))[s].amt ∧
        sLegs[s].isOut = ((List.range 8).map (fun i => fLeg (p i)))[s].isOut := by
      intro s h1 h2
      have hs : s < 8 := by simpa [sLegs] using h1
      have hps := hp s hs
      simp [sLegs, sLeg, fLeg, hps, RawLeg.toLeg]
    intro a
    rw [credit_sameNext_irrel a sLegs _ (by simp [sLegs]) hFEq,
      debit_sameNext_irrel a sLegs _ (by simp [sLegs]) hFEq]
    exact hConsPerm a
  have hAcc : accepts true tgt.toTarget sLegs = true :=
    (accepts_iff tgt.toTarget sLegs).2 ⟨hWellRun, hConsSorted⟩
  -- Every intermediate `stepWith` state in `runKernel` has `ok = true`.
  let st0 := KSt.init
  obtain ⟨st1, hst1⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 0) (sLeg 1).asset st0 := ⟨_, rfl⟩
  obtain ⟨st2, hst2⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 1) (sLeg 2).asset st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 2) (sLeg 3).asset st2 := ⟨_, rfl⟩
  obtain ⟨st4, hst4⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 3) (sLeg 4).asset st3 := ⟨_, rfl⟩
  obtain ⟨st5, hst5⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 4) (sLeg 5).asset st4 := ⟨_, rfl⟩
  obtain ⟨st6, hst6⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 5) (sLeg 6).asset st5 := ⟨_, rfl⟩
  obtain ⟨st7, hst7⟩ : ∃ s, s = stepWith true tgt.toTarget (sLeg 6) (sLeg 7).asset st6 := ⟨_, rfl⟩
  obtain ⟨st8, hst8⟩ : ∃ s, s = closeRun tgt.toTarget (sLeg 7).asset (addLeg (sLeg 7) st7) := ⟨_, rfl⟩
  have hRunVal : runKernel true tgt.toTarget sLegs KSt.init = st8 := by
    simp only [sLegs, List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, List.cons_append, runKernel]
    rw [← hst1, ← hst2, ← hst3, ← hst4, ← hst5, ← hst6, ← hst7, ← hst8]
  have hSt8Ok : st8.ok = true ∧ (st8.seen = true ∨ tgt.toTarget.mint = tgt.toTarget.burn) := by
    unfold accepts at hAcc
    rw [hRunVal] at hAcc
    simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hAcc
  have hOk7 : st7.ok = true := by
    cases h : st7.ok
    · have := hSt8Ok.1; rw [hst8] at this; simp [closeRun, h] at this
    · rfl
  have hOk6 : st6.ok = true := by
    cases h : st6.ok
    · have := hOk7; rw [hst7] at this; dsimp only [stepWith] at this; cases hsm : (sLeg 6).sameNext <;> simp [closeRun, h, hsm] at this
    · rfl
  have hOk5 : st5.ok = true := by
    cases h : st5.ok
    · have := hOk6; rw [hst6] at this; dsimp only [stepWith] at this; cases hsm : (sLeg 5).sameNext <;> simp [closeRun, h, hsm] at this
    · rfl
  have hOk4 : st4.ok = true := by
    cases h : st4.ok
    · have := hOk5; rw [hst5] at this; dsimp only [stepWith] at this; cases hsm : (sLeg 4).sameNext <;> simp [closeRun, h, hsm] at this
    · rfl
  have hOk3 : st3.ok = true := by
    cases h : st3.ok
    · have := hOk4; rw [hst4] at this; dsimp only [stepWith] at this; cases hsm : (sLeg 3).sameNext <;> simp [closeRun, h, hsm] at this
    · rfl
  have hOk2 : st2.ok = true := by
    cases h : st2.ok
    · have := hOk3; rw [hst3] at this; dsimp only [stepWith] at this; cases hsm : (sLeg 2).sameNext <;> simp [closeRun, h, hsm] at this
    · rfl
  have hOk1 : st1.ok = true := by
    cases h : st1.ok
    · have := hOk2; rw [hst2] at this; dsimp only [stepWith] at this; cases hsm : (sLeg 1).sameNext <;> simp [closeRun, h, hsm] at this
    · rfl
  -- Base trace `w0` populates `0..73` (public inputs, `perm`, `perm_inv`, `sorted`, constants, `initSt`).
  let w0 : Nat → BitVec 64 := fun k =>
    if k < 27 then (encodePubIo tgt unsorted).getD k 0#64
    else if permOff ≤ k ∧ k < permOff + 8 then BitVec.ofNat 64 (p (k - permOff))
    else if invOff ≤ k ∧ k < invOff + 8 then BitVec.ofNat 64 (q (k - invOff))
    else if sortedOff ≤ k ∧ k < sortedOff + 24 then
      let s := (k - sortedOff) / 3
      let j := (k - sortedOff) % 3
      (encodePubIo tgt unsorted).getD (unsortedOff + 3 * p s + j) 0#64
    else if k = wOne then 1#64
    else 0#64
  obtain ⟨w1, hw1⟩ : ∃ w, w = fillStep 0 (sameNextFn 0) w0 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w, w = fillStep 1 (sameNextFn 1) w1 := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w, w = fillStep 2 (sameNextFn 2) w2 := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w, w = fillStep 3 (sameNextFn 3) w3 := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ w, w = fillStep 4 (sameNextFn 4) w4 := ⟨_, rfl⟩
  obtain ⟨w6, hw6⟩ : ∃ w, w = fillStep 5 (sameNextFn 5) w5 := ⟨_, rfl⟩
  obtain ⟨w7, hw7⟩ : ∃ w, w = fillStep 6 (sameNextFn 6) w6 := ⟨_, rfl⟩
  obtain ⟨w8, hw8⟩ : ∃ w, w = fillStep 7 false w7 := ⟨_, rfl⟩
  let ns : BitVec 64 := w8 (stSeen 8) ^^^ 1#64
  let wF : Nat → BitVec 64 := fun k =>
    if k = finalOff then ns
    else if k = finalOff + 1 then ns <<< 63
    else w8 k
  -- Helper: prefix invariance of `w0 .. w8 .. wF`.
  have hPre_wF : ∀ k, k < finalOff → wF k = w8 k := fun k hk => by
    simp only [wF]; rw [if_neg (by omega), if_neg (by omega)]
  have hP1 : ∀ k, k < stepOff → w1 k = w0 k := fun k hk => by
    rw [hw1]; exact fillStep_outside 0 _ w0 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))
  have hP2 : ∀ k, k < stepOff → w2 k = w0 k := fun k hk => by
    rw [hw2, fillStep_outside 1 _ w1 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP1 k hk
  have hP3 : ∀ k, k < stepOff → w3 k = w0 k := fun k hk => by
    rw [hw3, fillStep_outside 2 _ w2 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP2 k hk
  have hP4 : ∀ k, k < stepOff → w4 k = w0 k := fun k hk => by
    rw [hw4, fillStep_outside 3 _ w3 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP3 k hk
  have hP5 : ∀ k, k < stepOff → w5 k = w0 k := fun k hk => by
    rw [hw5, fillStep_outside 4 _ w4 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP4 k hk
  have hP6 : ∀ k, k < stepOff → w6 k = w0 k := fun k hk => by
    rw [hw6, fillStep_outside 5 _ w5 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP5 k hk
  have hP7 : ∀ k, k < stepOff → w7 k = w0 k := fun k hk => by
    rw [hw7, fillStep_outside 6 _ w6 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP6 k hk
  have hP8 : ∀ k, k < stepOff → w8 k = w0 k := fun k hk => by
    rw [hw8, fillStep_outside 7 _ w7 (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]; exact hP7 k hk
  -- Evaluate `w0` on key regions (`< 74`).
  have hPubLen : (encodePubIo tgt unsorted).length = 27 := by
    simp [encodePubIo, List.range_succ]
  have hw0_pub : ∀ k, k < 27 → w0 k = (encodePubIo tgt unsorted).getD k 0#64 := fun k hk => by
    simp [w0, hk]
  have hw0_perm : ∀ s, s < 8 → w0 (permOff + s) = BitVec.ofNat 64 (p s) := fun s hs => by
    have h1 : ¬ (permOff + s < 27) := by unfold permOff; omega
    have h2 : permOff ≤ permOff + s ∧ permOff + s < permOff + 8 := by omega
    simp [w0, h1, h2]
  have hw0_inv : ∀ u, u < 8 → w0 (invOff + u) = BitVec.ofNat 64 (q u) := fun u hu => by
    have h1 : ¬ (invOff + u < 27) := by unfold invOff; omega
    have h2 : ¬ (permOff ≤ invOff + u ∧ invOff + u < permOff + 8) := by unfold invOff permOff; omega
    have h3 : invOff ≤ invOff + u ∧ invOff + u < invOff + 8 := by omega
    simp [w0, h1, h2, h3]
  have hw0_sorted : ∀ s, s < 8 → ∀ j, j < 3 →
      w0 (sortedOff + 3 * s + j) = (encodePubIo tgt unsorted).getD (unsortedOff + 3 * p s + j) 0#64 := by
    intro s hs j hj
    have h1 : ¬ (sortedOff + 3 * s + j < 27) := by simp [sortedOff]; omega
    have h2 : ¬ (permOff ≤ sortedOff + 3 * s + j ∧ sortedOff + 3 * s + j < permOff + 8) := by
      simp [sortedOff, permOff]; omega
    have h3 : ¬ (invOff ≤ sortedOff + 3 * s + j ∧ sortedOff + 3 * s + j < invOff + 8) := by
      simp [sortedOff, invOff]; omega
    have h4 : sortedOff ≤ sortedOff + 3 * s + j ∧ sortedOff + 3 * s + j < sortedOff + 24 := by
      simp [sortedOff]; omega
    simp only [w0, h1, h2, h3, h4, ↓reduceIte, and_self]
    have hd : (sortedOff + 3 * s + j - sortedOff) / 3 = s := by omega
    have hm : (sortedOff + 3 * s + j - sortedOff) % 3 = j := by omega
    rw [hd, hm]
  have hw0_uns : ∀ (u : Nat) (hu : u < 8),
      (encodePubIo tgt unsorted).getD (unsortedOff + 3 * u) 0#64 = (unsorted ⟨u, hu⟩).asset ∧
      (encodePubIo tgt unsorted).getD (unsortedOff + 3 * u + 1) 0#64 = (unsorted ⟨u, hu⟩).amt ∧
      (encodePubIo tgt unsorted).getD (unsortedOff + 3 * u + 2) 0#64 =
        if (unsorted ⟨u, hu⟩).isOut then 1#64 else 0#64 := by
    intro u hu
    rcases u with _ | _ | _ | _ | _ | _ | _ | _ | u
    all_goals first | (simp [encodePubIo, unsortedOff, List.range_succ]; done) | omega
  have hw0_tgt : targetOfTrace w0 = tgt.toTarget := by
    simp [targetOfTrace, RawTarget.toTarget, wSp, wMint, wBurn, hw0_pub, encodePubIo]
  have hw0_sLeg : ∀ (s : Nat) (hs : s < 8),
      w0 (sAsset s) = (unsorted ⟨p s, hp s hs⟩).asset ∧
      w0 (sAmt s) = (unsorted ⟨p s, hp s hs⟩).amt ∧
      w0 (sIsOut s) = (if (unsorted ⟨p s, hp s hs⟩).isOut then 1#64 else 0#64) := by
    intro s hs
    obtain ⟨a, m, o⟩ := hw0_uns (p s) (hp s hs)
    exact ⟨by simpa [sAsset] using (hw0_sorted s hs 0 (by decide)).trans a,
           by simpa [sAmt] using (hw0_sorted s hs 1 (by decide)).trans m,
           by simpa [sIsOut] using (hw0_sorted s hs 2 (by decide)).trans o⟩
  have hw0_Z : w0 wZero = 0#64 := by
    simp [w0, wZero, permOff, invOff, sortedOff, wOne]
  have hw0_O : w0 wOne = 1#64 := by
    simp [w0, wOne, permOff, invOff, sortedOff]
  have hInv0 : ScanInv w0 0 st0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      simp [st0, KSt.init, stCredLo, stCredHi, stDebLo, stDebHi, stSeen, stOff, initStOff,
        w0, permOff, invOff, sortedOff, wOne]
  -- Helper showing `w_k` matches `w0` on all `< 74` words and therefore `targetOfTrace` and `sLeg`.
  have hSameBase : ∀ (wk : Nat → BitVec 64), (∀ k, k < stepOff → wk k = w0 k) →
      wk wZero = 0#64 ∧ wk wOne = 1#64 ∧ targetOfTrace wk = tgt.toTarget ∧
      ∀ s, s < 8 →
        (wk (sIsOut s) = 0#64 ∨ wk (sIsOut s) = 1#64) ∧
        (⟨(wk (sAsset s)).toNat, (wk (sAmt s)).toNat, decide (wk (sIsOut s) = 1#64), sameNextFn s⟩ : Leg) = sLeg s ∧
        (wk (sAsset s)).toNat = (sLeg s).asset := by
    intro wk hbase
    refine ⟨(hbase wZero (by decide)).trans hw0_Z, (hbase wOne (by decide)).trans hw0_O, ?_, ?_⟩
    · unfold targetOfTrace
      rw [hbase wSp (by decide), hbase wMint (by decide), hbase wBurn (by decide)]
      exact hw0_tgt
    · intro s hs
      obtain ⟨hA, hM, hO⟩ := hw0_sLeg s hs
      have ha : wk (sAsset s) = (unsorted ⟨p s, hp s hs⟩).asset := (hbase _ (by simp [sAsset, sortedOff, stepOff]; omega)).trans hA
      have hm : wk (sAmt s) = (unsorted ⟨p s, hp s hs⟩).amt := (hbase _ (by simp [sAmt, sortedOff, stepOff]; omega)).trans hM
      have ho : wk (sIsOut s) = if (unsorted ⟨p s, hp s hs⟩).isOut then 1#64 else 0#64 :=
        (hbase _ (by simp [sIsOut, sortedOff, stepOff]; omega)).trans hO
      refine ⟨by rw [ho]; cases (unsorted ⟨p s, hp s hs⟩).isOut <;> simp, ?_, ?_⟩
      · simp only [sLeg, hp s hs, ↓reduceDIte, RawLeg.toLeg, ha, hm, ho]
        cases (unsorted ⟨p s, hp s hs⟩).isOut <;> simp
      · simp [sLeg, hp s hs, RawLeg.toLeg, ha]
  -- Helper: preserve `r.Sat` across later `fillStep`s using `stepRows_lt`.
  have sat_of_agree : ∀ {n : Nat} {rs : List SlabAndRow} {u v : Nat → BitVec 64},
      (∀ r ∈ rs, r.Bounded n) → (∀ k, k < n → u k = v k) →
      (∀ r ∈ rs, r.Sat u) → (∀ r ∈ rs, r.Sat v) := by
    intro n rs u v hb heq hu r hr
    have hEval : ∀ lin : SlabLin, lin.Bounded n → lin.eval u = lin.eval v := by
      intro lin hlin
      unfold SlabLin.eval
      suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
          (∀ t ∈ ts, t.1 < n) →
          ts.foldl (fun a t => a ^^^ t.2.eval (u t.1)) acc =
            ts.foldl (fun a t => a ^^^ t.2.eval (v t.1)) acc from this lin.terms lin.constWord hlin
      intro ts
      induction ts with
      | nil => intro _ _; rfl
      | cons t ts ih =>
        intro acc hts
        simp only [List.foldl_cons]
        rw [heq t.1 (hts t List.mem_cons_self)]
        exact ih _ (fun z hz => hts z (List.mem_cons_of_mem _ hz))
    have hbr := hb r hr
    have hru := hu r hr
    unfold SlabAndRow.Sat at hru ⊢
    rwa [← hEval r.a hbr.1, ← hEval r.b hbr.2.1, ← hEval r.c hbr.2.2]
  -- Chain `step_complete` across steps `0 .. 7`.
  have hB0 := hSameBase w0 (fun _ _ => rfl)
  have hC0 := step_complete 0 (by decide) (sameNextFn 0) w0 st0 hB0.1 hB0.2.1 (hB0.2.2.2 0 (by decide)).1 hInv0 (by
    simp only [show (0 : Nat) < 7 by decide, ↓reduceDIte, hB0.2.2.1,
      (hB0.2.2.2 0 (by decide)).2.1, (hB0.2.2.2 1 (by decide)).2.2]
    rw [← hst1]; exact hOk1)
  rw [← hw1] at hC0
  have hS0 : ∀ r ∈ stepRows 0, r.Sat w1 := hC0.1
  have hB1 := hSameBase w1 hP1
  have hI1 : ScanInv w1 1 st1 := by
    have hi : ScanInv w1 1 (stepWith true (targetOfTrace w1) (sortedLegOfTrace w1 0) (sortedLegOfTrace w1 1).asset st0) := by
      have h := hC0.2; simp only [show (0 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL0 : sortedLegOfTrace w1 0 = sLeg 0 := by
      have h11 : w1 (loc 0 11) = if sameNextFn 0 then 1#64 else 0#64 := by
        rw [hw1]; simpa [stepLocalVal] using fillStep_loc 0 (sameNextFn 0) w0 (k := 11) (by decide)
      have h := (hB1.2.2.2 0 (by decide)).2.1
      simp only [sortedLegOfTrace, show (0 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 0 <;> simp
    have hA1 : (sortedLegOfTrace w1 1).asset = (sLeg 1).asset := (hB1.2.2.2 1 (by decide)).2.2
    rw [hB1.2.2.1, hL0, hA1, ← hst1] at hi; exact hi

  have hC1 := step_complete 1 (by decide) (sameNextFn 1) w1 st1 hB1.1 hB1.2.1 (hB1.2.2.2 1 (by decide)).1 hI1 (by
    simp only [show (1 : Nat) < 7 by decide, ↓reduceDIte, hB1.2.2.1,
      (hB1.2.2.2 1 (by decide)).2.1, (hB1.2.2.2 2 (by decide)).2.2]
    rw [← hst2]; exact hOk2)
  rw [← hw2] at hC1
  have hS1 : ∀ r ∈ stepRows 1, r.Sat w2 := hC1.1
  have hB2 := hSameBase w2 hP2
  have hI2 : ScanInv w2 2 st2 := by
    have hi : ScanInv w2 2 (stepWith true (targetOfTrace w2) (sortedLegOfTrace w2 1) (sortedLegOfTrace w2 2).asset st1) := by
      have h := hC1.2; simp only [show (1 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL1 : sortedLegOfTrace w2 1 = sLeg 1 := by
      have h11 : w2 (loc 1 11) = if sameNextFn 1 then 1#64 else 0#64 := by
        rw [hw2]; simpa [stepLocalVal] using fillStep_loc 1 (sameNextFn 1) w1 (k := 11) (by decide)
      have h := (hB2.2.2.2 1 (by decide)).2.1
      simp only [sortedLegOfTrace, show (1 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 1 <;> simp
    have hA2 : (sortedLegOfTrace w2 2).asset = (sLeg 2).asset := (hB2.2.2.2 2 (by decide)).2.2
    rw [hB2.2.2.1, hL1, hA2, ← hst2] at hi; exact hi

  have hC2 := step_complete 2 (by decide) (sameNextFn 2) w2 st2 hB2.1 hB2.2.1 (hB2.2.2.2 2 (by decide)).1 hI2 (by
    simp only [show (2 : Nat) < 7 by decide, ↓reduceDIte, hB2.2.2.1,
      (hB2.2.2.2 2 (by decide)).2.1, (hB2.2.2.2 3 (by decide)).2.2]
    rw [← hst3]; exact hOk3)
  rw [← hw3] at hC2
  have hS2 : ∀ r ∈ stepRows 2, r.Sat w3 := hC2.1
  have hB3 := hSameBase w3 hP3
  have hI3 : ScanInv w3 3 st3 := by
    have hi : ScanInv w3 3 (stepWith true (targetOfTrace w3) (sortedLegOfTrace w3 2) (sortedLegOfTrace w3 3).asset st2) := by
      have h := hC2.2; simp only [show (2 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL2 : sortedLegOfTrace w3 2 = sLeg 2 := by
      have h11 : w3 (loc 2 11) = if sameNextFn 2 then 1#64 else 0#64 := by
        rw [hw3]; simpa [stepLocalVal] using fillStep_loc 2 (sameNextFn 2) w2 (k := 11) (by decide)
      have h := (hB3.2.2.2 2 (by decide)).2.1
      simp only [sortedLegOfTrace, show (2 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 2 <;> simp
    have hA3 : (sortedLegOfTrace w3 3).asset = (sLeg 3).asset := (hB3.2.2.2 3 (by decide)).2.2
    rw [hB3.2.2.1, hL2, hA3, ← hst3] at hi; exact hi

  have hC3 := step_complete 3 (by decide) (sameNextFn 3) w3 st3 hB3.1 hB3.2.1 (hB3.2.2.2 3 (by decide)).1 hI3 (by
    simp only [show (3 : Nat) < 7 by decide, ↓reduceDIte, hB3.2.2.1,
      (hB3.2.2.2 3 (by decide)).2.1, (hB3.2.2.2 4 (by decide)).2.2]
    rw [← hst4]; exact hOk4)
  rw [← hw4] at hC3
  have hS3 : ∀ r ∈ stepRows 3, r.Sat w4 := hC3.1
  have hB4 := hSameBase w4 hP4
  have hI4 : ScanInv w4 4 st4 := by
    have hi : ScanInv w4 4 (stepWith true (targetOfTrace w4) (sortedLegOfTrace w4 3) (sortedLegOfTrace w4 4).asset st3) := by
      have h := hC3.2; simp only [show (3 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL3 : sortedLegOfTrace w4 3 = sLeg 3 := by
      have h11 : w4 (loc 3 11) = if sameNextFn 3 then 1#64 else 0#64 := by
        rw [hw4]; simpa [stepLocalVal] using fillStep_loc 3 (sameNextFn 3) w3 (k := 11) (by decide)
      have h := (hB4.2.2.2 3 (by decide)).2.1
      simp only [sortedLegOfTrace, show (3 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 3 <;> simp
    have hA4 : (sortedLegOfTrace w4 4).asset = (sLeg 4).asset := (hB4.2.2.2 4 (by decide)).2.2
    rw [hB4.2.2.1, hL3, hA4, ← hst4] at hi; exact hi

  have hC4 := step_complete 4 (by decide) (sameNextFn 4) w4 st4 hB4.1 hB4.2.1 (hB4.2.2.2 4 (by decide)).1 hI4 (by
    simp only [show (4 : Nat) < 7 by decide, ↓reduceDIte, hB4.2.2.1,
      (hB4.2.2.2 4 (by decide)).2.1, (hB4.2.2.2 5 (by decide)).2.2]
    rw [← hst5]; exact hOk5)
  rw [← hw5] at hC4
  have hS4 : ∀ r ∈ stepRows 4, r.Sat w5 := hC4.1
  have hB5 := hSameBase w5 hP5
  have hI5 : ScanInv w5 5 st5 := by
    have hi : ScanInv w5 5 (stepWith true (targetOfTrace w5) (sortedLegOfTrace w5 4) (sortedLegOfTrace w5 5).asset st4) := by
      have h := hC4.2; simp only [show (4 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL4 : sortedLegOfTrace w5 4 = sLeg 4 := by
      have h11 : w5 (loc 4 11) = if sameNextFn 4 then 1#64 else 0#64 := by
        rw [hw5]; simpa [stepLocalVal] using fillStep_loc 4 (sameNextFn 4) w4 (k := 11) (by decide)
      have h := (hB5.2.2.2 4 (by decide)).2.1
      simp only [sortedLegOfTrace, show (4 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 4 <;> simp
    have hA5 : (sortedLegOfTrace w5 5).asset = (sLeg 5).asset := (hB5.2.2.2 5 (by decide)).2.2
    rw [hB5.2.2.1, hL4, hA5, ← hst5] at hi; exact hi

  have hC5 := step_complete 5 (by decide) (sameNextFn 5) w5 st5 hB5.1 hB5.2.1 (hB5.2.2.2 5 (by decide)).1 hI5 (by
    simp only [show (5 : Nat) < 7 by decide, ↓reduceDIte, hB5.2.2.1,
      (hB5.2.2.2 5 (by decide)).2.1, (hB5.2.2.2 6 (by decide)).2.2]
    rw [← hst6]; exact hOk6)
  rw [← hw6] at hC5
  have hS5 : ∀ r ∈ stepRows 5, r.Sat w6 := hC5.1
  have hB6 := hSameBase w6 hP6
  have hI6 : ScanInv w6 6 st6 := by
    have hi : ScanInv w6 6 (stepWith true (targetOfTrace w6) (sortedLegOfTrace w6 5) (sortedLegOfTrace w6 6).asset st5) := by
      have h := hC5.2; simp only [show (5 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL5 : sortedLegOfTrace w6 5 = sLeg 5 := by
      have h11 : w6 (loc 5 11) = if sameNextFn 5 then 1#64 else 0#64 := by
        rw [hw6]; simpa [stepLocalVal] using fillStep_loc 5 (sameNextFn 5) w5 (k := 11) (by decide)
      have h := (hB6.2.2.2 5 (by decide)).2.1
      simp only [sortedLegOfTrace, show (5 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 5 <;> simp
    have hA6 : (sortedLegOfTrace w6 6).asset = (sLeg 6).asset := (hB6.2.2.2 6 (by decide)).2.2
    rw [hB6.2.2.1, hL5, hA6, ← hst6] at hi; exact hi

  have hC6 := step_complete 6 (by decide) (sameNextFn 6) w6 st6 hB6.1 hB6.2.1 (hB6.2.2.2 6 (by decide)).1 hI6 (by
    simp only [show (6 : Nat) < 7 by decide, ↓reduceDIte, hB6.2.2.1,
      (hB6.2.2.2 6 (by decide)).2.1, (hB6.2.2.2 7 (by decide)).2.2]
    rw [← hst7]; exact hOk7)
  rw [← hw7] at hC6
  have hS6 : ∀ r ∈ stepRows 6, r.Sat w7 := hC6.1
  have hB7 := hSameBase w7 hP7
  have hI7 : ScanInv w7 7 st7 := by
    have hi : ScanInv w7 7 (stepWith true (targetOfTrace w7) (sortedLegOfTrace w7 6) (sortedLegOfTrace w7 7).asset st6) := by
      have h := hC6.2; simp only [show (6 : Nat) < 7 by decide, ↓reduceDIte] at h; exact h
    have hL6 : sortedLegOfTrace w7 6 = sLeg 6 := by
      have h11 : w7 (loc 6 11) = if sameNextFn 6 then 1#64 else 0#64 := by
        rw [hw7]; simpa [stepLocalVal] using fillStep_loc 6 (sameNextFn 6) w6 (k := 11) (by decide)
      have h := (hB7.2.2.2 6 (by decide)).2.1
      simp only [sortedLegOfTrace, show (6 : Nat) < 7 by decide, ↓reduceIte, h11]
      rw [← h]; cases sameNextFn 6 <;> simp
    have hA7 : (sortedLegOfTrace w7 7).asset = (sLeg 7).asset := (hB7.2.2.2 7 (by decide)).2.2
    rw [hB7.2.2.1, hL6, hA7, ← hst7] at hi; exact hi

  have hC7 := step_complete 7 (by decide) false w7 st7 hB7.1 hB7.2.1 (hB7.2.2.2 7 (by decide)).1 hI7 (by
    simp only [show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte, hB7.2.2.1]
    have h7 := (hB7.2.2.2 7 (by decide)).2.1
    have hsn7 : sameNextFn 7 = false := by simp [sameNextFn]
    rw [hsn7] at h7
    rw [h7, (hB7.2.2.2 7 (by decide)).2.2, ← hst8]
    exact hSt8Ok.1)
  rw [← hw8] at hC7
  have hS7 : ∀ r ∈ stepRows 7, r.Sat w8 := hC7.1
  have hI8 : ScanInv w8 8 st8 := by
    have hi : ScanInv w8 8 (closeRun (targetOfTrace w8) (sortedLegOfTrace w8 7).asset (addLeg (sortedLegOfTrace w8 7) st7)) := by
      have h := hC7.2; simp only [show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte] at h; exact h
    have hB8 := hSameBase w8 hP8
    have hL7 : sortedLegOfTrace w8 7 = sLeg 7 := by
      have h7 := (hB8.2.2.2 7 (by decide)).2.1
      have hsn7 : sameNextFn 7 = false := by simp [sameNextFn]
      rw [hsn7] at h7
      simpa [sortedLegOfTrace, show ¬ ((7 : Nat) < 7) by decide] using h7
    rw [hB8.2.2.1, hL7, ← hst8] at hi; exact hi

  -- Witness `wF` agrees with `w0` on `< 74`, with `w_{s+1}` on `< stepOff + (s+1)*stepStride`, and holds bookends + shout reads!
  have hAgree : ∀ (s : Nat) (k : Nat), s < 8 → k < stepOff + (s + 1) * stepStride →
      (match s with
       | 0 => w1 k | 1 => w2 k | 2 => w3 k | 3 => w4 k
       | 4 => w5 k | 5 => w6 k | 6 => w7 k | _ => w8 k) = wF k := by
    intro s k hs8 hk
    have hltF : k < finalOff :=
      Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (Nat.mul_le_mul_right stepStride hs8) stepOff)
    rw [hPre_wF k hltF]
    have hOut : ∀ (j : Nat) (sm : Bool) (u : Nat → BitVec 64), s + 1 ≤ j →
        fillStep j sm u k = u k := fun j sm u hsj =>
      fillStep_outside j sm u (Or.inl (Nat.lt_of_lt_of_le hk
        (Nat.add_le_add_left (Nat.mul_le_mul_right stepStride hsj) stepOff)))
    rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s
    · rw [hw8, hOut 7 _ _ (by decide), hw7, hOut 6 _ _ (by decide),
          hw6, hOut 5 _ _ (by decide), hw5, hOut 4 _ _ (by decide),
          hw4, hOut 3 _ _ (by decide), hw3, hOut 2 _ _ (by decide),
          hw2, hOut 1 _ _ (by decide)]
      rfl
    · rw [hw8, hOut 7 _ _ (by decide), hw7, hOut 6 _ _ (by decide),
          hw6, hOut 5 _ _ (by decide), hw5, hOut 4 _ _ (by decide),
          hw4, hOut 3 _ _ (by decide), hw3, hOut 2 _ _ (by decide)]
      rfl
    · rw [hw8, hOut 7 _ _ (by decide), hw7, hOut 6 _ _ (by decide),
          hw6, hOut 5 _ _ (by decide), hw5, hOut 4 _ _ (by decide),
          hw4, hOut 3 _ _ (by decide)]
      rfl
    · rw [hw8, hOut 7 _ _ (by decide), hw7, hOut 6 _ _ (by decide),
          hw6, hOut 5 _ _ (by decide), hw5, hOut 4 _ _ (by decide)]
      rfl
    · rw [hw8, hOut 7 _ _ (by decide), hw7, hOut 6 _ _ (by decide),
          hw6, hOut 5 _ _ (by decide)]
      rfl
    · rw [hw8, hOut 7 _ _ (by decide), hw7, hOut 6 _ _ (by decide)]
      rfl
    · rw [hw8, hOut 7 _ _ (by decide)]
      rfl
    · rfl
    · omega
  have hBaseF : ∀ k, k < stepOff → wF k = w0 k := fun k hk =>
    (hPre_wF k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))).trans (hP8 k hk)
  refine ⟨wF, ?_, ?_, ?_, ?_, ?_⟩
  · simp [permutedConservationSlab, hPubLen]
  · intro k hk hkw
    have hk27 : k < 27 := by simpa [permutedConservationSlab] using hkw
    have heq := (hBaseF k (by simp [stepOff]; omega)).trans (hw0_pub k hk27)
    simp only [permutedConservationSlab, List.getElem_range]
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  · -- All `andRows` hold on `wF`.
    show ∀ r ∈ boundaryBookendRows ++ (List.range 8).flatMap stepRows, r.Sat wF
    rw [forall_mem_append']
    refine ⟨?_, ?_⟩
    · -- `boundaryBookendRows`
      have hSeen8F : wF (stSeen 8) = w8 (stSeen 8) :=
        hPre_wF _ (by simp [stSeen, stOff, finalOff, stepOff, stepStride])
      have hSeen8Bool : wF (stSeen 8) = 0#64 ∨ wF (stSeen 8) = 1#64 := by
        rw [hSeen8F, hI8.seenEq]; cases st8.seen <;> simp
      have hNSVal : wF finalOff = ns := by simp [wF]
      have hNSHiVal : wF (finalOff + 1) = ns <<< 63 := by
        simp [wF, show finalOff + 1 ≠ finalOff by omega]
      have hNSBool : wF finalOff = 0#64 ∨ wF finalOff = 1#64 := by
        rw [hNSVal]; simp only [ns]
        rw [hI8.seenEq]; cases st8.seen <;> decide
      have hInit0 : ∀ j, j < 5 → wF (initStOff + j) = 0#64 := fun j hj => by
        rw [hBaseF _ (by simp [initStOff, stepOff]; omega)]
        simp [w0, initStOff, permOff, invOff, sortedOff, wOne,
          show ¬ (69 + j < 27) by omega,
          show ¬ (27 ≤ 69 + j ∧ 69 + j < 35) by omega,
          show ¬ (35 ≤ 69 + j ∧ 69 + j < 43) by omega,
          show ¬ (43 ≤ 69 + j ∧ 69 + j < 67) by omega,
          show 69 + j ≠ 68 by omega]
      simp only [boundaryBookendRows, forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨(eqLin_sat_iff wF _ _).2 (by simp [eval_word, eval_const, hBaseF wZero (by decide), hw0_Z]),
        (eqLin_sat_iff wF _ _).2 (by simp [eval_word, eval_const, hBaseF wOne (by decide), hw0_O]),
        (eqLin_sat_iff wF _ _).2 (by simpa [eval_word, eval_const, stCredLo, stOff] using hInit0 0 (by decide)),
        (eqLin_sat_iff wF _ _).2 (by simpa [eval_word, eval_const, stCredHi, stOff] using hInit0 1 (by decide)),
        (eqLin_sat_iff wF _ _).2 (by simpa [eval_word, eval_const, stDebLo, stOff] using hInit0 2 (by decide)),
        (eqLin_sat_iff wF _ _).2 (by simpa [eval_word, eval_const, stDebHi, stOff] using hInit0 3 (by decide)),
        (eqLin_sat_iff wF _ _).2 (by simpa [eval_word, eval_const, stSeen, stOff] using hInit0 4 (by decide)),
        (notBoolRow_sat_iff wF hSeen8Bool).2 (by
          rw [hNSVal, hSeen8F]; simp only [ns]
          rw [hI8.seenEq]; cases st8.seen <;> decide),
        (maskHiRow_sat_iff wF finalOff (finalOff + 1)).2 (by rw [hNSHiVal, hNSVal]),
        (guardEqRow_sat_iff wF hNSBool (by rw [hNSHiVal, hNSVal])).2 (fun hns1 => by
          rw [hNSVal] at hns1
          have hsf : st8.seen = false := by
            cases hs : st8.seen
            · rfl
            · simp [ns, hI8.seenEq, hs] at hns1
          rcases hSt8Ok.2 with ht | hmb
          · rw [hsf] at ht; cases ht
          · rw [hBaseF wMint (by decide), hBaseF wBurn (by decide), hw0_pub wMint (by decide),
              hw0_pub wBurn (by decide)]
            simp only [encodePubIo, wMint, wBurn, List.getD_cons_zero, List.getD_cons_succ]
            exact BitVec.eq_of_toNat_eq hmb)⟩
    · -- All 8 `stepRows`
      intro r hr
      rcases List.mem_flatMap.1 hr with ⟨s, hs, hrs⟩
      have hs8 := List.mem_range.1 hs
      rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s
      · exact sat_of_agree (stepRows_lt 0 (by decide)) (fun k hk => hAgree 0 k (by decide) hk) hS0 r hrs
      · exact sat_of_agree (stepRows_lt 1 (by decide)) (fun k hk => hAgree 1 k (by decide) hk) hS1 r hrs
      · exact sat_of_agree (stepRows_lt 2 (by decide)) (fun k hk => hAgree 2 k (by decide) hk) hS2 r hrs
      · exact sat_of_agree (stepRows_lt 3 (by decide)) (fun k hk => hAgree 3 k (by decide) hk) hS3 r hrs
      · exact sat_of_agree (stepRows_lt 4 (by decide)) (fun k hk => hAgree 4 k (by decide) hk) hS4 r hrs
      · exact sat_of_agree (stepRows_lt 5 (by decide)) (fun k hk => hAgree 5 k (by decide) hk) hS5 r hrs
      · exact sat_of_agree (stepRows_lt 6 (by decide)) (fun k hk => hAgree 6 k (by decide) hk) hS6 r hrs
      · exact sat_of_agree (stepRows_lt 7 (by decide)) (fun k hk => hAgree 7 k (by decide) hk) hS7 r hrs
      · omega
  · intro r hr; cases hr
  · -- All `24` `ShoutReadRow`s hold on `wF`.
    intro rd hrd
    simp only [SlabCircuit.allShoutReads, permutedConservationSlab, permShoutReads,
      List.flatMap_nil, List.nil_append, List.mem_append, List.mem_map] at hrd
    rcases hrd with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨u, hu, rfl⟩
    · have hs8 := List.mem_range.1 hs
      have hps := hp s hs8
      have haddr : wF (permOff + s) = BitVec.ofNat 64 (p s) :=
        (hBaseF _ (by simp [permOff, stepOff]; omega)).trans (hw0_perm s hs8)
      have haddrNat : (wF (permOff + s)).toNat = p s := by
        rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨3, 3, .witnessSlice unsortedOff⟩, rfl, rfl, by simp [eval_word, haddrNat, hps], ?_⟩
      intro j hj
      have hj3 : j < 3 := by simpa using hj
      have hval : wF (sortedOff + 3 * s + j) = (encodePubIo tgt unsorted).getD (unsortedOff + 3 * p s + j) 0#64 :=
        (hBaseF _ (by simp [sortedOff, stepOff]; omega)).trans (hw0_sorted s hs8 j hj3)
      have htab : wF (unsortedOff + p s * 3 + j) = (encodePubIo tgt unsorted).getD (unsortedOff + 3 * p s + j) 0#64 := by
        rw [show unsortedOff + p s * 3 + j = unsortedOff + 3 * p s + j by omega]
        exact (hBaseF _ (by simp [unsortedOff, stepOff]; omega)).trans (hw0_pub _ (by simp [unsortedOff]; omega))
      rcases j with _ | _ | _ | j
      · simp only [List.getElem_cons_zero, eval_word, ShoutTableDecl.entryWord, haddrNat]
        simpa [sAsset] using hval.trans htab.symm
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_word, ShoutTableDecl.entryWord, haddrNat]
        simpa [sAmt] using hval.trans htab.symm
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_word, ShoutTableDecl.entryWord, haddrNat]
        simpa [sIsOut] using hval.trans htab.symm
      · omega
    · have hs8 := List.mem_range.1 hs
      have hps := hp s hs8
      have haddr : wF (permOff + s) = BitVec.ofNat 64 (p s) :=
        (hBaseF _ (by simp [permOff, stepOff]; omega)).trans (hw0_perm s hs8)
      have haddrNat : (wF (permOff + s)).toNat = p s := by
        rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨3, 1, .witnessSlice invOff⟩, rfl, rfl, by simp [eval_word, haddrNat, hps], ?_⟩
      intro j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      have htab : wF (invOff + p s) = BitVec.ofNat 64 s := by
        rw [(hBaseF _ (by simp [invOff, stepOff]; omega)).trans (hw0_inv (p s) hps), hqp s hs8]
      simp [eval_const, eval_word, ShoutTableDecl.entryWord, haddrNat, htab]
    · have hu8 := List.mem_range.1 hu
      have hqu := hq u hu8
      have haddr : wF (invOff + u) = BitVec.ofNat 64 (q u) :=
        (hBaseF _ (by simp [invOff, stepOff]; omega)).trans (hw0_inv u hu8)
      have haddrNat : (wF (invOff + u)).toNat = q u := by
        rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨3, 1, .witnessSlice permOff⟩, rfl, rfl, by simp [eval_word, haddrNat, hqu], ?_⟩
      intro j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      have htab : wF (permOff + q u) = BitVec.ofNat 64 u := by
        rw [(hBaseF _ (by simp [permOff, stepOff]; omega)).trans (hw0_perm (q u) hqu), hpq u hu8]
      simp [eval_const, eval_word, ShoutTableDecl.entryWord, haddrNat, htab]

/-- **Main Theorem (`permutedConservationSlab_sat_iff`)**: satisfiability of the `2K = 8`-leg
`SelfShout`-permuted strict-run 128-bit conservation `SlabCircuit` holds **iff** the unsorted turn
legs conserve every asset against `tgt`. -/
theorem permutedConservationSlab_sat_iff (tgt : RawTarget) (unsorted : Fin 8 → RawLeg) :
    (∃ w : Nat → BitVec 64, permutedConservationSlab.Sat (encodePubIo tgt unsorted) w) ↔
      Conserves tgt.toTarget (unsortedLegs unsorted) :=
  ⟨fun ⟨w, h⟩ => permutedConservationSlab_sound tgt unsorted w h,
   permutedConservationSlab_complete tgt unsorted⟩

/-! ## 9. Concrete Unsorted Teeth -/

/-- Unsorted 8-leg 2-asset honest turn (assets `9` and `1` interleaved out of order, native asset `1`,
fee `2`, with a 128-bit carry across `2^63 + 2^63`):
asset `1`: inputs `2^63 + 5, 2^63 + 5` = `2^64 + 10`, outputs `2^63 + 3, 2^63 + 5` + fee `2`;
asset `9`: inputs `40, 10`, outputs `30, 20`. -/
def unsortedHonestLegs : Fin 8 → RawLeg := fun i =>
  match i.val with
  | 0 => ⟨9#64, 40#64, false⟩
  | 1 => ⟨1#64, (BitVec.ofNat 64 (2 ^ 63 + 5)), false⟩
  | 2 => ⟨9#64, 30#64, true⟩
  | 3 => ⟨1#64, (BitVec.ofNat 64 (2 ^ 63 + 3)), true⟩
  | 4 => ⟨9#64, 10#64, false⟩
  | 5 => ⟨1#64, (BitVec.ofNat 64 (2 ^ 63 + 5)), false⟩
  | 6 => ⟨9#64, 20#64, true⟩
  | _ => ⟨1#64, (BitVec.ofNat 64 (2 ^ 63 + 5)), true⟩

def feeTarget : RawTarget := ⟨1#64, 0#64, 2#64⟩

/-- Unsorted 8-leg 64-bit-wrap inflation attack (`2^63 + 2^63 = 0 mod 2^64` created from nothing on asset `9`). -/
def unsortedWrapAttackLegs : Fin 8 → RawLeg := fun i =>
  match i.val with
  | 0 => ⟨9#64, BitVec.ofNat 64 (2 ^ 63), true⟩
  | 1 => ⟨1#64, 7#64, false⟩
  | 2 => ⟨9#64, BitVec.ofNat 64 (2 ^ 63), true⟩
  | 3 => ⟨1#64, 5#64, true⟩
  | 4 => ⟨5#64, 10#64, false⟩
  | 5 => ⟨5#64, 10#64, true⟩
  | 6 => ⟨3#64, 1#64, false⟩
  | _ => ⟨3#64, 1#64, true⟩

theorem tooth_unsorted_honest_satisfiable :
    ∃ w : Nat → BitVec 64, permutedConservationSlab.Sat (encodePubIo feeTarget unsortedHonestLegs) w := by
  rw [permutedConservationSlab_sat_iff]
  intro a
  simp only [unsortedLegs, unsortedHonestLegs, feeTarget, RawTarget.toTarget, RawLeg.toLeg,
    List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.cons_append, credit, debit]
  by_cases h1 : a = 1
  · subst h1; decide
  · by_cases h9 : a = 9
    · subst h9; decide
    · have h1' : (1 : Nat) ≠ a := fun e => h1 e.symm
      have h9' : (9 : Nat) ≠ a := fun e => h9 e.symm
      simp [h1, h1', h9, h9']

theorem tooth_unsorted_wrap_attack_unsatisfiable :
    ¬ ∃ w : Nat → BitVec 64, permutedConservationSlab.Sat (encodePubIo feeTarget unsortedWrapAttackLegs) w := by
  rw [permutedConservationSlab_sat_iff]
  intro h
  have h9 := h 9
  simp [unsortedLegs, unsortedWrapAttackLegs, feeTarget, RawTarget.toTarget, RawLeg.toLeg,
    List.range_succ, List.range_zero, credit, debit] at h9

end PanZk.Layerless.PermutedConservation
