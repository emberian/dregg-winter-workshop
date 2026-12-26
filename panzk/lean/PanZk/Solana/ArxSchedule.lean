-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.ArxSlots

/-! # Recover the emitter's schedule

The schedule keeps a chunk and a block index or a subtree interval
on each instruction. The fast and exceptional cases of one family
can move past each other without changing the dependency order. -/

namespace PanZk.Solana.ArxFill
open PanZk.Solana.LatticeSlab PanZk.Solana.TermComplete
open PanZk.Solana.Blake3 hiding blockWords
open PanZk.Solana.Blake3Arx (inst)

set_option autoImplicit false

def Job.rank (len : Nat) : Job → Nat
  | .block _ j => j
  | .node a n => 15 + (if aligned a n then n else chunkCount len + n)

def Job.emit (len cb b : Nat) : Job → Inst
  | .block c j => (leafEmit cb (imageBase b) (xconstBase len b) len
      (flatPlace len b) c).2.insts.getD j ([], [])
  | .node a n => chainOfNode cb (imageBase b) (xconstBase len b) len (flatPlace len b) a n

def bandJobs (count : Nat) (use : Bool) (p : Nat → Bool) (f : Nat → Job) :=
  ((List.range count).filter fun i => use && p i).map f ++
  ((List.range count).filter fun i => use && !p i).map f

def blocks (len j : Nat) :=
  ((List.range (chunkCount len)).filter fun c => j + 1 < blocksIn len c).map fun c => Job.block c j

def leaves (len : Nat) :=
  bandJobs (chunkCount len) (2 ≤ chunkCount len) (fun c => chunkLen len c == 1024) (fun c => .node c 1)

def layer (len m : Nat) :=
  bandJobs (chunkCount len / 2 ^ m) (2 ^ m != chunkCount len) (regular len m)
    fun q => .node (q * 2 ^ m) (2 ^ m)

def edgeJobs (len : Nat) :=
  (((rightSpine 0 (chunkCount len)).filter fun p => p.2 != chunkCount len && !aligned p.1 p.2).reverse).map
    fun p => Job.node p.1 p.2

def schedule (len : Nat) :=
  (List.range 15).flatMap (blocks len) ++ leaves len ++
  (List.range' 1 (levels (chunkCount len))).flatMap (layer len) ++ edgeJobs len

theorem block_map (len cb b j : Nat) :
    (blocks len j).map (Job.emit len cb b) =
    blockFamily cb (imageBase b) (xconstBase len b) len (flatPlace len b) j := by
  unfold blocks blockFamily
  rw [List.map_map]
  generalize List.range (chunkCount len) = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    let l := (leafEmit cb (imageBase b) (xconstBase len b) len (flatPlace len b) c).2.insts
    have size : l.length = blocksIn len c - 1 := by
      simp [l, leafEmit, chunkEmit_length, chunkShape, blocksIn]
    rw [List.filter_cons, List.filterMap_cons]
    by_cases hj : j + 1 < blocksIn len c
    · have e := List.getElem?_eq_getElem (show j < l.length by omega)
      simp only [decide_eq_true hj, ↓reduceIte, List.map_cons, Function.comp_apply, Job.emit,
        List.getD_eq_getElem?_getD, ih]
      rw [e]; rfl
    · have e := List.getElem?_eq_none (show l.length ≤ j by omega)
      simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, ih]
      rw [e]

theorem emit_schedule (len cb b : Nat) :
    (schedule len).map (Job.emit len cb b) = termInsts len cb b := by
  simp only [schedule, List.map_append, List.map_flatMap, block_map, leaves, layer, bandJobs,
    edgeJobs, List.map_map, termInsts, treeInsts, finalInsts, spineInsts]
  rfl

theorem mem_band {count : Nat} {use : Bool} {p : Nat → Bool} {f : Nat → Job} {x : Job}
    (h : x ∈ bandJobs count use p f) : ∃ i, i < count ∧ use = true ∧ x = f i := by
  rcases List.mem_append.1 h with h | h <;>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h <;>
    obtain ⟨r, t⟩ := List.mem_filter.1 hi <;>
    exact ⟨i, List.mem_range.1 r, by rw [Bool.and_eq_true] at t; exact t.1, rfl⟩

theorem mem_blocks {len j : Nat} {x : Job} (h : x ∈ blocks len j) :
    x.valid len ∧ x.rank len = j := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  obtain ⟨r, t⟩ := List.mem_filter.1 hc
  exact ⟨⟨List.mem_range.1 r, of_decide_eq_true t⟩, rfl⟩

theorem mem_leaves {len : Nat} {x : Job} (h : x ∈ leaves len) :
    x.valid len ∧ x.rank len = 16 := by
  obtain ⟨i, hi, u, rfl⟩ := mem_band h
  have := of_decide_eq_true u
  exact ⟨⟨⟨by decide, hi, .inl rfl⟩, this⟩, by simp [Job.rank, aligned, Nat.mod_one]⟩

theorem mem_layer {len m : Nat} {x : Job} (h : x ∈ layer len m) :
    x.valid len ∧ x.rank len = 15 + 2 ^ m := by
  obtain ⟨q, hq, u, rfl⟩ := mem_band h
  have pos := Nat.two_pow_pos m
  have ne := bne_iff_ne.mp u
  have le := (Nat.le_div_iff_mul_le pos).1 hq
  rw [Nat.succ_mul] at le
  have al : aligned (q * 2^m) (2^m) = true :=
    (aligned_iff _ _).2 ⟨m, rfl, ⟨q, Nat.mul_comm _ _⟩⟩
  exact ⟨⟨⟨pos, le, .inr (.inl al)⟩, by omega⟩, by simp [Job.rank, al]⟩

theorem mem_edge {len : Nat} {x : Job} (h : x ∈ edgeJobs len) :
    x.valid len ∧ 15 + chunkCount len < x.rank len := by
  obtain ⟨⟨a,n⟩, r, rfl⟩ := List.mem_map.1 h
  obtain ⟨sp, t⟩ := List.mem_filter.1 (List.mem_reverse.1 r)
  obtain ⟨two, e, -⟩ := rightSpine_mem _ _ _ _ sp
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at t
  simp only [Job.rank, t.2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨⟨by omega, by omega, .inr (.inr sp)⟩, by omega⟩, by omega⟩

theorem valid_job {len : Nat} {x : Job} (h : x ∈ schedule len) : x.valid len := by
  simp only [schedule, List.mem_append, List.mem_flatMap] at h
  rcases h with ((⟨j,-,h⟩ | h) | ⟨m,-,h⟩) | h
  · exact (mem_blocks h).1
  · exact (mem_leaves h).1
  · exact (mem_layer h).1
  · exact (mem_edge h).1

def Earlier (len : Nat) (x y : Job) : Prop := x.rank len ≤ y.rank len ∧ x ≠ y

theorem earlier_lt {len : Nat} {x y : Job} (h : x.rank len < y.rank len) :
    Earlier len x y := ⟨Nat.le_of_lt h, fun e => by subst y; omega⟩

theorem band_sorted {count len r : Nat} {use : Bool} {p : Nat → Bool} {f : Nat → Job}
    (inj : ∀ i j, f i = f j → i = j) (rk : ∀ i, (f i).rank len = r) :
    (bandJobs count use p f).Pairwise (Earlier len) := by
  have pair : (List.range count).Pairwise (fun i j => Earlier len (f i) (f j)) :=
    List.pairwise_lt_range.imp fun {i j} lt =>
      ⟨by rw [rk, rk]; exact Nat.le_refl _, fun e => Nat.ne_of_lt lt (inj i j e)⟩
  apply List.pairwise_append.2
  refine ⟨List.pairwise_map.2 (pair.filter _), List.pairwise_map.2 (pair.filter _), ?_⟩
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  refine ⟨by rw [rk, rk]; exact Nat.le_refl _, fun e => ?_⟩
  obtain rfl := inj _ _ e
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  exact Bool.noConfusion (hi.2.2.symm.trans hj.2.2)

theorem spine_desc (n a : Nat) :
    (rightSpine a n).Pairwise (fun x y => y.2 < x.2) := by
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    rw [rightSpine]
    split
    · exact .nil
    · have lt := splitAt_lt (n := n) (by omega)
      have := splitAt_pos n
      refine .cons ?_ (ih _ (by omega) _)
      rintro ⟨u,v⟩ h
      have mem : ∀ t z, (u,v) ∈ rightSpine z t → z ≤ u := by
        intro t
        induction t using Nat.strongRecOn with
        | _ t rec =>
          intro z hz
          rw [rightSpine] at hz
          split at hz
          · cases hz
          · have tp := splitAt_pos t
            rcases List.mem_cons.1 hz with e | e
            · cases e; omega
            · have := rec (t - splitAt t) (by omega) _ e; omega
      have := mem _ _ h
      have := (rightSpine_mem _ _ _ _ h).2.1
      change v < n; omega

theorem edge_sorted (len : Nat) : (edgeJobs len).Pairwise (Earlier len) := by
  unfold edgeJobs
  rw [List.pairwise_map, List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ ((spine_desc _ _).filter _)
  rintro ⟨i,m⟩ ⟨j,n⟩ hi hj lt
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  apply earlier_lt
  simp only [Job.rank, hi.2.2, hj.2.2, Bool.false_eq_true, ↓reduceIte]
  change n < m at lt
  omega

theorem sorted_jobs (len : Nat) : (schedule len).Pairwise (Earlier len) := by
  have bs : ((List.range 15).flatMap (blocks len)).Pairwise (Earlier len) := by
    apply List.pairwise_flatMap.2
    constructor
    · intro j _
      rw [blocks, List.pairwise_map]
      exact (List.pairwise_lt_range.filter _).imp fun {x y} lt =>
        ⟨Nat.le_refl _, fun h => by cases h; omega⟩
    · apply List.pairwise_lt_range.imp
      intro j k lt x hx y hy
      apply earlier_lt
      rwa [(mem_blocks hx).2, (mem_blocks hy).2]
  have ls : (leaves len).Pairwise (Earlier len) :=
    band_sorted (r := 16) (fun i j e => by cases e; rfl)
      (fun i => by simp [Job.rank, aligned, Nat.mod_one])
  have hs : ((List.range' 1 (levels (chunkCount len))).flatMap (layer len)).Pairwise
      (Earlier len) := by
    apply List.pairwise_flatMap.2
    constructor
    · intro m _
      refine band_sorted (r := 15 + 2 ^ m) ?_ ?_
      · intro i j e
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) (Job.node.inj e).1
      · intro i
        have al := (aligned_iff (i * 2 ^ m) _).2 ⟨m, rfl, ⟨i, Nat.mul_comm _ _⟩⟩
        simp [Job.rank, al]
    · apply (List.pairwise_lt_range' 1).imp
      intro m n lt x hx y hy
      apply earlier_lt
      rw [(mem_layer hx).2, (mem_layer hy).2]
      exact Nat.add_lt_add_left (Nat.pow_lt_pow_of_lt (by decide) lt) _
  have first : ∀ x ∈ (List.range 15).flatMap (blocks len), Job.rank len x < 15 := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := List.mem_flatMap.1 hx
    rw [(mem_blocks hjx).2]
    exact List.mem_range.1 hj
  have small : ∀ x ∈ (List.range 15).flatMap (blocks len) ++ leaves len, Job.rank len x ≤ 16 := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · have := first x h; omega
    · rw [(mem_leaves h).2]; exact Nat.le_refl _
  apply List.pairwise_append.2
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨bs, ls, ?_⟩, hs, ?_⟩, edge_sorted _, ?_⟩
  · intro x hx y hy
    apply earlier_lt
    have := first x hx; rw [(mem_leaves hy).2]; omega
  · intro x hx y hy
    apply earlier_lt
    obtain ⟨m, hm, my⟩ := List.mem_flatMap.1 hy
    have := (List.mem_range'_1.1 hm).1
    have := small x hx
    have := Nat.one_lt_two_pow (n := m) (by omega)
    rw [(mem_layer my).2]; omega
  · intro x hx y hy
    apply earlier_lt
    have := (mem_edge hy).2
    have two : 2 ≤ chunkCount len := by
      obtain ⟨⟨_,_⟩, h, -⟩ := List.mem_map.1 hy
      obtain ⟨k,e,-⟩ := rightSpine_mem _ _ _ _ (List.mem_filter.1 (List.mem_reverse.1 h)).1
      omega
    rcases List.mem_append.1 hx with hx | hx
    · have := small x hx; omega
    · obtain ⟨m, -, mx⟩ := List.mem_flatMap.1 hx
      rw [(mem_layer mx).2]
      obtain ⟨q,hq,u,rfl⟩ := mem_band mx
      have le := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).1 hq
      rw [Nat.succ_mul] at le
      omega

#assert_std_axioms emit_schedule valid_job sorted_jobs
end PanZk.Solana.ArxFill
