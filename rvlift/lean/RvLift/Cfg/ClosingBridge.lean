-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Sound
import RvLift.Cfg.Received
import Dsig.Tactics.StdAxioms

/-!
# Soundness bridge from `SolanaSquared.RvCfgLeg` to `RvLift.Isa.Halts`

`PanZk.Zkvm.SolanaSquared.RvCfgLeg` verifies an `RVCFGK01` RV64IMC guest trace inside a
6-region `SemBook` child of `ClosingBook` by checking:
1. A deterministic bijection `inv : Fin M → Fin M` mapping chronological `ops[t]` to a sorted
   table `sorted[j] = (t_j, op_j)` (`MemInvSortedOk`):
   - `inv[t] < M` and `sorted[inv[t]] = (t, ops[t])` (`rvcfg_mem_perm`);
   - `sorted` is strictly increasing in `(addr, t)`, every `addr` satisfies `e.portKey`, the first
     access to each `addr` reads `e.cell addr`, and every subsequent access reads the prior write
     (`rvcfg_mem_sorted`).
2. `checksCfgFrames book input output ops frames = true` (`rvcfg_entry`, `rvcfg_frame_loop`,
   `rvcfg_rstep`, `rvcfg_merkle`).

Here we prove:
- `portValid_of_inv_sorted`: `MemInvSortedOk e ops sorted inv → Arx.PortValid e ops`.
- `rvcfg_closing_halts_sound`: `MemInvSortedOk` + `checksCfgFrames` → `Halts book.elf input output`.
- Four `#tooth` refuters (stale RAM read, duplicate `inv` slot, ROM write, unaligned access).
-/

namespace RvLift.Cfg.ClosingBridge

open RvLift RvLift.Isa RvLift.Cfg
open Dsig.Piop.MemCheck Dsig.Piop.MemTwist

set_option autoImplicit false

/-- Exact memory consistency predicate checked by `rvcfg_mem_perm` and `rvcfg_mem_sorted`:
`sorted` holds `(t, op)` pairs in strictly ascending `(op.key, t)` order, `inv[t]` witnesses a
left-invertible map `Fin ops.length → Fin sorted.length`, every address satisfies `e.portKey`,
the first entry of each address group reads `e.cell addr`, and each subsequent entry in the same
group reads the previous write. -/
structure MemInvSortedOk (e : Elf) (ops : List Arx.PW) (sorted : List (Nat × Arx.PW))
    (inv : List Nat) : Prop where
  lenEq : sorted.length = ops.length
  invLen : inv.length = ops.length
  perm : ∀ (t : Nat) (ht : t < ops.length),
    ∃ (hj : inv[t]'(by rw [invLen]; exact ht) < sorted.length),
      sorted[inv[t]'(by rw [invLen]; exact ht)]'hj = (t, ops[t]'ht)
  portKey : ∀ p ∈ sorted, e.portKey p.2.key = true
  firstInit : ∀ (j : Nat) (hj : j < sorted.length),
    (j = 0 ∨ ∀ hprev : j - 1 < sorted.length, (sorted[j - 1]'hprev).2.key ≠ (sorted[j]'hj).2.key) →
    (sorted[j]'hj).2.rd = e.cell (sorted[j]'hj).2.key
  step : ∀ (j : Nat) (hj : j + 1 < sorted.length),
    let a := sorted[j]'(Nat.lt_of_succ_lt hj)
    let b := sorted[j + 1]'hj
    a.2.key.toNat < b.2.key.toNat ∨
      (a.2.key = b.2.key ∧ a.1 < b.1 ∧ b.2.rd = a.2.wr)

/-! ## Finite-pigeonhole bijection from `inv` -/

private theorem fin_surj_of_inj : ∀ (n : Nat) (f : Fin n → Fin n),
    Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | n + 1, f, hinj => by
    intro y
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hy : f last = y
    · exact ⟨last, hy⟩
    · let fl := f last
      let swap : Fin (n + 1) → Fin (n + 1) := fun z =>
        if z = fl then last else if z = last then fl else z
      have hswap_inv : ∀ z, swap (swap z) = z := by
        intro z
        dsimp only [swap]
        by_cases h1 : z = fl
        · subst h1; by_cases h2 : last = fl <;> simp [h2]
        · by_cases h2 : z = last
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hswap_inj : Function.Injective swap := fun a b h => by
        have := congrArg swap h; rwa [hswap_inv, hswap_inv] at this
      have hlt : ∀ i : Fin n, (swap (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 < n := by
        intro i
        have hne : swap (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≠ last := by
          intro h
          have h1 : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = fl := by
            have := congrArg swap h
            rw [hswap_inv] at this
            simpa [swap] using this
          have h2 := hinj h1
          have : i.1 = n := congrArg Fin.val h2
          omega
        have := (swap (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).2
        have : (swap (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 ≠ n := fun he => hne (Fin.ext he)
        omega
      let g : Fin n → Fin n := fun i => ⟨(swap (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1, hlt i⟩
      have hginj : Function.Injective g := by
        intro a b hab
        have hv : (swap (f ⟨a.1, Nat.lt_succ_of_lt a.2⟩)).1 =
            (swap (f ⟨b.1, Nat.lt_succ_of_lt b.2⟩)).1 := congrArg Fin.val hab
        have heq := hinj (hswap_inj (Fin.ext hv))
        exact Fin.ext (congrArg Fin.val heq)
      have hsy_lt : (swap y).1 < n := by
        have hne : swap y ≠ last := by
          intro h
          have := congrArg swap h
          rw [hswap_inv] at this
          have hfl : swap last = fl := by
            dsimp only [swap]
            by_cases h' : last = fl <;> simp [h']
          rw [hfl] at this
          exact hy this.symm
        have := (swap y).2
        have : (swap y).1 ≠ n := fun he => hne (Fin.ext he)
        omega
      obtain ⟨i, hi⟩ := fin_surj_of_inj n g hginj ⟨(swap y).1, hsy_lt⟩
      refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
      exact hswap_inj (Fin.ext (congrArg Fin.val hi))

private theorem list_perm_of_bijective {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) (f : Fin l₁.length → Fin l₂.length)
    (hbij : Function.Bijective f)
    (heq : ∀ i : Fin l₁.length, l₂[(f i).1]'(f i).2 = l₁[i.1]'i.2) :
    l₂.Perm l₁ := by
  have hnodup₁ : (List.finRange l₁.length).Nodup := List.nodup_finRange _
  have hnodup₂ : (List.finRange l₂.length).Nodup := List.nodup_finRange _
  have hmap_nodup : ((List.finRange l₁.length).map f).Nodup := hnodup₁.map hbij.1
  have hperm_fin : (List.finRange l₂.length).Perm ((List.finRange l₁.length).map f) := by
    rw [List.perm_iff_count]
    intro y
    have hc₂ : List.count y (List.finRange l₂.length) = 1 :=
      List.count_eq_one_of_mem hnodup₂ (List.mem_finRange y)
    obtain ⟨x, rfl⟩ := hbij.2 y
    have hc₁ : List.count (f x) ((List.finRange l₁.length).map f) = 1 :=
      List.count_eq_one_of_mem hmap_nodup (List.mem_map_of_mem (List.mem_finRange x))
    rw [hc₁, hc₂]
  have h1 : l₂ = (List.finRange l₂.length).map (fun j : Fin l₂.length => l₂[j.1]'j.2) := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  have h2 : l₁ = (List.finRange l₁.length).map (fun i : Fin l₁.length => l₁[i.1]'i.2) := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [h1, h2]
  have hmp := hperm_fin.map (fun j : Fin l₂.length => l₂[j.1]'j.2)
  rw [List.map_map] at hmp
  have heq_map : ((List.finRange l₁.length).map (fun i => l₂[(f i).1]'(f i).2)) =
      (List.finRange l₁.length).map (fun i => l₁[i.1]'i.2) :=
    List.map_congr_left fun i _ => heq i
  rw [← heq_map]
  exact hmp

/-- Convert `(t, pw)` to a `MemCheck.Access` at time `t + 1`. -/
private def toAcc (p : Nat × Arx.PW) : Access Word Word :=
  ⟨p.2.key, p.2.rd, p.2.wr, p.1 + 1⟩

private theorem accs_eq_zipIdx_map : ∀ (t0 : Nat) (ops : List Arx.PW),
    accs t0 (ops.map Arx.PW.top) =
      (ops.zipIdx t0).map (fun p => Access.mk p.1.key p.1.rd p.1.wr (p.2 + 1))
  | _, [] => rfl
  | t0, o :: os => by
    simp only [List.map_cons, accs, List.zipIdx_cons, Arx.PW.top]
    congr 1
    exact accs_eq_zipIdx_map (t0 + 1) os

private theorem sorted_perm_accs {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) :
    (sorted.map toAcc).Perm (accs 0 (ops.map Arx.PW.top)) := by
  let n := ops.length
  let f : Fin n → Fin n := fun t =>
    ⟨inv[t.1]'(by rw [h.invLen]; exact t.2), by
      have ⟨hj, _⟩ := h.perm t.1 t.2
      rw [h.lenEq] at hj; exact hj⟩
  have hfst : ∀ t : Fin n, (sorted[(f t).1]'(by rw [h.lenEq]; exact (f t).2)) = (t.1, ops[t.1]'t.2) :=
    fun t => (h.perm t.1 t.2).2
  have hinj : Function.Injective f := by
    intro a b hab
    have hs : sorted[(f a).1]'(by rw [h.lenEq]; exact (f a).2) =
        sorted[(f b).1]'(by rw [h.lenEq]; exact (f b).2) := by
      congr 1; exact congrArg Fin.val hab
    rw [hfst a, hfst b] at hs
    exact Fin.ext (Prod.mk.inj hs).1
  have hsurj := fin_surj_of_inj n f hinj
  let src := (ops.zipIdx 0).map fun p => (p.2, p.1)
  have hlen_src : src.length = sorted.length := by simp [src, h.lenEq]
  let g : Fin src.length → Fin sorted.length := fun i =>
    ⟨(f ⟨i.1, by simp [src] at i; exact i.2⟩).1,
     by rw [h.lenEq]; exact (f ⟨i.1, by simp [src] at i; exact i.2⟩).2⟩
  have hgbij : Function.Bijective g := by
    constructor
    · intro a b hab
      have := hinj (Fin.ext (congrArg Fin.val hab))
      exact Fin.ext (congrArg Fin.val this)
    · intro y
      obtain ⟨x, hx⟩ := hsurj ⟨y.1, by rw [← h.lenEq]; exact y.2⟩
      refine ⟨⟨x.1, by simp [src]; exact x.2⟩, Fin.ext (congrArg Fin.val hx)⟩
  have hperm_raw : sorted.Perm src :=
    list_perm_of_bijective hlen_src g hgbij (fun i => by
      have hi : i.1 < ops.length := by simp [src] at i; exact i.2
      have hsrc : src[i.1]'i.2 = (i.1, ops[i.1]'hi) := by simp [src, List.getElem_zipIdx]
      rw [hsrc]
      exact hfst ⟨i.1, hi⟩)
  rw [accs_eq_zipIdx_map]
  have := hperm_raw.map toAcc
  simpa [src, List.map_map, toAcc, Function.comp] using this

/-! ## Group-level `VChain` extraction from sorted `(addr, t)` -/

private theorem sorted_keys_mono {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) :
    ∀ {i j : Nat} (hi : i < sorted.length) (hj : j < sorted.length),
      i ≤ j → (sorted[i]'hi).2.key.toNat ≤ (sorted[j]'hj).2.key.toNat := by
  intro i j hi hj hle
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; exact Nat.le_refl _
    · have hij : i ≤ j := by omega
      have h1 := ih (Nat.lt_of_succ_lt hj) hij
      rcases h.step j hj with hlt | ⟨heq, _, _⟩
      · omega
      · rw [← heq]; exact h1

/-- Final value of key `k` after `sorted` (last write in `sorted`, or `e.cell k` if never accessed). -/
private def finalVal (e : Elf) (sorted : List (Nat × Arx.PW)) (k : Word) : Word :=
  match (sorted.filter (fun p => p.2.key == k)).getLast? with
  | some p => p.2.wr
  | none => e.cell k

/-- Filter of a suffix of `sorted` where every entry has key `> k` is empty. -/
private theorem filter_drop_gt_nil {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) (k : Word) :
    ∀ (m i : Nat), i + m = sorted.length →
      (∀ hi : i < sorted.length, k.toNat < (sorted[i]'hi).2.key.toNat) →
      (sorted.drop i).filter (fun p => p.2.key == k) = []
  | 0, i, hm, _ => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | m + 1, i, hm, hgt => by
    have hi : i < sorted.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    have hne : (sorted[i]'hi).2.key ≠ k := fun heq => by
      have := hgt hi; rw [heq] at this; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact filter_drop_gt_nil h k m (i + 1) (by omega) (fun hi1 => by
      have hm' := sorted_keys_mono h hi hi1 (Nat.le_succ i)
      have := hgt hi; omega)

/-- Build `VChain` for key `k` from a suffix starting at index `i` where `sorted[i]` is either
already past `k` or belongs to the contiguous `k`-group with current value `cur` and time bound `b`. -/
private theorem vchain_after_start {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) (k : Word) :
    ∀ (m i : Nat) (hm : i + m = sorted.length) (cur : Word) (b : Nat),
      (∀ hi : i < sorted.length, (sorted[i]'hi).2.key = k →
        cur = (sorted[i]'hi).2.rd ∧ b < (sorted[i]'hi).1 + 1) →
      (∀ hi : i < sorted.length, k.toNat ≤ (sorted[i]'hi).2.key.toNat) →
      VChain (some cur) b (((sorted.drop i).filter (fun p => p.2.key == k)).map toAcc)
        (some (match ((sorted.drop i).filter (fun p => p.2.key == k)).getLast? with
               | some p => p.2.wr
               | none => cur))
  | 0, i, hm, cur, b, _, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | m + 1, i, hm, cur, b, hcur, hge => by
    have hi : i < sorted.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hk : (sorted[i]'hi).2.key = k
    · simp only [beq_iff_eq, hk, ↓reduceIte, List.map_cons]
      obtain ⟨hc, hb⟩ := hcur hi hk
      refine ⟨congrArg some hc, hb, ?_⟩
      have hge1 : ∀ hi1 : i + 1 < sorted.length, k.toNat ≤ (sorted[i + 1]'hi1).2.key.toNat := by
        intro hi1
        have := sorted_keys_mono h hi hi1 (Nat.le_succ i)
        rw [hk] at this; exact this
      have hcur1 : ∀ hi1 : i + 1 < sorted.length, (sorted[i + 1]'hi1).2.key = k →
          (sorted[i]'hi).2.wr = (sorted[i + 1]'hi1).2.rd ∧
            (sorted[i]'hi).1 + 1 < (sorted[i + 1]'hi1).1 + 1 := by
        intro hi1 hk1
        rcases h.step i hi1 with hlt | ⟨_, ht, hrd⟩
        · rw [hk, hk1] at hlt; omega
        · exact ⟨hrd.symm, Nat.succ_lt_succ ht⟩
      have ih := vchain_after_start h k m (i + 1) (by omega)
        (sorted[i]'hi).2.wr ((sorted[i]'hi).1 + 1) hcur1 hge1
      have hlast : (((sorted[i]'hi) :: (sorted.drop (i + 1)).filter (fun p => p.2.key == k)).getLast?) =
          match ((sorted.drop (i + 1)).filter (fun p => p.2.key == k)).getLast? with
          | some p => some p
          | none => some (sorted[i]'hi) := by
        cases hrest : (sorted.drop (i + 1)).filter (fun p => p.2.key == k) with
        | nil => rfl
        | cons x xs => simp [List.getLast?_cons_cons]
      rw [hlast]
      cases hrest : (sorted.drop (i + 1)).filter (fun p => p.2.key == k) with
      | nil => simpa [hrest] using ih
      | cons x xs =>
        have hgl : (x :: xs).getLast? = some ((x :: xs).getLast (List.cons_ne_nil _ _)) :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
        simpa [hrest, hgl] using ih
    · have hgt : k.toNat < (sorted[i]'hi).2.key.toNat := by
        have hle := hge hi
        have hne : (sorted[i]'hi).2.key.toNat ≠ k.toNat := fun he => hk (BitVec.eq_of_toNat_eq he)
        omega
      have hnil := filter_drop_gt_nil h k (m + 1) i hm (fun hi' => by simpa using hgt)
      rw [List.drop_eq_getElem_cons hi, List.filter_cons] at hnil
      simp only [beq_iff_eq, hk, ↓reduceIte] at hnil ⊢
      rw [hnil]; rfl

/-- Scan past all entries with key `< k`, then apply `vchain_after_start`. -/
private theorem vchain_from_any {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) (k : Word) :
    ∀ (m i : Nat) (hm : i + m = sorted.length),
      (i = 0 ∨ ∀ hprev : i - 1 < sorted.length, (sorted[i - 1]'hprev).2.key.toNat < k.toNat) →
      VChain (some (e.cell k)) 0 (((sorted.drop i).filter (fun p => p.2.key == k)).map toAcc)
        (some (match ((sorted.drop i).filter (fun p => p.2.key == k)).getLast? with
               | some p => p.2.wr
               | none => e.cell k))
  | 0, i, hm, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | m + 1, i, hm, hprev => by
    have hi : i < sorted.length := by omega
    by_cases hlt : (sorted[i]'hi).2.key.toNat < k.toNat
    · rw [List.drop_eq_getElem_cons hi, List.filter_cons]
      have hne : (sorted[i]'hi).2.key ≠ k := fun he => by rw [he] at hlt; omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      exact vchain_from_any h k m (i + 1) (by omega) (.inr fun hp => by simpa using hlt)
    · have hge : ∀ hi' : i < sorted.length, k.toNat ≤ (sorted[i]'hi').2.key.toNat := fun _ => by omega
      have hcur : ∀ hi' : i < sorted.length, (sorted[i]'hi').2.key = k →
          e.cell k = (sorted[i]'hi').2.rd ∧ 0 < (sorted[i]'hi').1 + 1 := by
        intro hi' hk
        refine ⟨?_, Nat.succ_pos _⟩
        have hfirst : i = 0 ∨ ∀ hp : i - 1 < sorted.length,
            (sorted[i - 1]'hp).2.key ≠ (sorted[i]'hi').2.key := by
          rcases hprev with rfl | hp
          · exact .inl rfl
          · exact .inr fun hp' heq => by
              have := hp hp'; rw [heq, hk] at this; omega
        have := h.firstInit i hi' hfirst
        rw [hk] at this
        exact this.symm
      exact vchain_after_start h k (m + 1) i hm (e.cell k) 0 hcur hge

/-- **Deterministic `inv`/`sorted` bijection + sorted address/time chain implies `Arx.PortValid`.** -/
theorem portValid_of_inv_sorted {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) :
    Arx.PortValid e ops := by
  let ks := sorted.map (·.2.key)
  refine ⟨ks, entries ks (finalVal e sorted), ?_, ?_⟩
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact h.portKey p hp
  · intro k
    have hperm_k : ((sorted.filter (fun p => p.2.key == k)).map toAcc).Perm
        (accOf (accs 0 (ops.map Arx.PW.top)) k) := by
      have hp := (sorted_perm_accs h).filter (fun a => a.key == k)
      have hfm : (sorted.map toAcc).filter (fun a => a.key == k) =
          (sorted.filter (fun p => p.2.key == k)).map toAcc := by
        induction sorted with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.filter_cons, toAcc]
          split <;> simp [ih]
      simpa [accOf, hfm] using hp
    refine ⟨(sorted.filter (fun p => p.2.key == k)).map toAcc, hperm_k, ?_⟩
    rw [lookup_entries, lookup_entries]
    by_cases hmem : k ∈ ks
    · simp only [hmem, ↓reduceIte, finalVal]
      simpa using vchain_from_any h k sorted.length 0 (Nat.zero_add _) (.inl rfl)
    · simp only [hmem, ↓reduceIte]
      have hnil : sorted.filter (fun p => p.2.key == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp heq
        simp only [beq_iff_eq] at heq
        exact hmem (List.mem_map.mpr ⟨p, hp, heq⟩)
      rw [hnil]; rfl

/-- **End-to-end RV64IMC guest soundness for `SolanaSquared.RvCfgLeg`**:
if the memory trace satisfies `MemInvSortedOk` and the ordered `R_step` frames pass
`checksCfgFrames`, then the registered RV64IMC ELF binary halts cleanly with exit 0 and
exact output bytes `output`. -/
theorem rvcfg_closing_halts_sound {e : Elf} {book : CfgBook} {input output : List UInt8}
    {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)} {inv : List Nat}
    {frames : List (Nat × Array Word)}
    (hOk : book = partitionElf e ∧ e.imageOk = true)
    (hMem : MemInvSortedOk e ops sorted inv)
    (hFrames : checksCfgFrames book input output ops frames = true) :
    Halts book.elf input output :=
  cfgCircuit_halts_sound hOk
    (cfgProofValid_of_checksCfgFrames (hOk.1 ▸ portValid_of_inv_sorted hMem) hFrames)

/-! ## Negative teeth -/

/-- A stale RAM read (reading `rd ≠ prev.wr` on the same address) violates `MemInvSortedOk`. -/
#tooth tooth_stale_ram_read_refused :
    ∀ (e : Elf) (ops : List Arx.PW) (t₀ t₁ : Nat) (k rd₀ wr₀ rd₁ wr₁ : Word) (inv : List Nat),
      rd₁ ≠ wr₀ →
      ¬ MemInvSortedOk e ops [(t₀, ⟨k, rd₀, wr₀⟩), (t₁, ⟨k, rd₁, wr₁⟩)] inv := by
  intro e ops t₀ t₁ k rd₀ wr₀ rd₁ wr₁ inv hne h
  have hs := h.step 0 (by simp)
  rcases hs with hlt | ⟨_, _, hrd⟩
  · exact Nat.lt_irrefl _ hlt
  · exact hne hrd

/-- A non-injective `inv` mapping two chronological indices to the same sorted slot violates `MemInvSortedOk`. -/
#tooth tooth_duplicate_inv_refused :
    ∀ (e : Elf) (o₀ o₁ : Arx.PW) (sorted : List (Nat × Arx.PW)) (slot : Nat),
      ¬ MemInvSortedOk e [o₀, o₁] sorted [slot, slot] := by
  intro e o₀ o₁ sorted slot h
  obtain ⟨hj0, he0⟩ := h.perm 0 (by simp)
  obtain ⟨hj1, he1⟩ := h.perm 1 (by simp)
  have heq : sorted[slot]'hj0 = sorted[slot]'hj1 := rfl
  rw [he0, he1] at heq
  exact absurd (Prod.mk.inj heq).1 (by decide)

/-- Accessing an address failing `e.portKey` (e.g. a ROM segment cell) violates `MemInvSortedOk`. -/
#tooth tooth_rom_write_refused :
    ∀ (e : Elf) (ops : List Arx.PW) (t : Nat) (o : Arx.PW) (inv : List Nat),
      e.portKey o.key = false →
      ¬ MemInvSortedOk e ops [(t, o)] inv := by
  intro e ops t o inv hbad h
  have hk := h.portKey (t, o) List.mem_cons_self
  rw [hbad] at hk
  exact Bool.false_ne_true hk

/-- Accessing an unaligned address violates `MemInvSortedOk`. -/
#tooth tooth_unaligned_ram_refused :
    ∀ (e : Elf) (ops : List Arx.PW) (t : Nat) (k rd wr : Word) (inv : List Nat),
      k &&& 7#64 ≠ 0#64 →
      ¬ MemInvSortedOk e ops [(t, ⟨k, rd, wr⟩)] inv := by
  intro e ops t k rd wr inv hbad h
  have hk := h.portKey (t, ⟨k, rd, wr⟩) List.mem_cons_self
  simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq] at hk
  exact hbad hk.1

#assert_std_axioms
  portValid_of_inv_sorted
  rvcfg_closing_halts_sound
  tooth_stale_ram_read_refused
  tooth_duplicate_inv_refused
  tooth_rom_write_refused
  tooth_unaligned_ram_refused

end RvLift.Cfg.ClosingBridge
