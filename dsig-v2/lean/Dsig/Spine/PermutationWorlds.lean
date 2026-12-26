-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.FiatShamir
import Dsig.Emit.SpongeBlocks

/-!
# The finite sample space behind `FiatShamir.permFrac`

The list of worlds is duplicate free and contains precisely the permutations
of the 1600-bit states. In each world the two functions used by `Strategy.run`
are mutual inverses. Neither the default of `getD` nor a failed `findIdx` is
reachable. These facts allow counting subsets of actual worlds by injections.
-/

namespace Dsig.Spine.FiatShamir
open Dsig.Emit
set_option autoImplicit false
set_option exponentiation.threshold 2048

section Orderings
variable {α : Type} {a : α} {l t : List α}

private theorem insert_split :
    t ∈ orderings.insertAll a l ↔ ∃ u v, l = u ++ v ∧ t = u ++ a :: v := by
  induction l generalizing t with
  | nil =>
    simp only [orderings.insertAll, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨u, v, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
      rfl
  | cons b bs ih =>
    rw [orderings.insertAll, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨[], _, rfl, rfl⟩
      obtain ⟨u, v, rfl, rfl⟩ := ih.mp hs
      exact ⟨b :: u, v, rfl, rfl⟩
    · rintro ⟨_ | ⟨c, u⟩, v, h, rfl⟩
      · left
        rw [h]
        rfl
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact .inr ⟨_, ih.mpr ⟨u, v, rfl, rfl⟩, rfl⟩

theorem mem_orderings : t ∈ orderings l ↔ t.Perm l := by
  induction l generalizing t with
  | nil => simp [orderings, List.perm_nil]
  | cons a l ih =>
    rw [orderings, List.mem_flatMap]
    constructor
    · rintro ⟨s, hs, ht⟩
      obtain ⟨u, v, rfl, rfl⟩ := insert_split.mp ht
      exact List.perm_middle.trans ((ih.mp hs).cons a)
    · intro h
      obtain ⟨u, v, rfl⟩ := List.append_of_mem (h.symm.subset List.mem_cons_self)
      exact ⟨u ++ v, ih.mpr (List.perm_middle.symm.trans h).cons_inv,
        insert_split.mpr ⟨u, v, rfl, rfl⟩⟩

private theorem nodup_insert (ha : a ∉ l) : (orderings.insertAll a l).Nodup := by
  induction l with
  | nil => simp [orderings.insertAll]
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at ha
    rw [orderings.insertAll, List.nodup_cons]
    refine ⟨?_, (ih ha.2).map _ (fun _ _ h e => h (List.cons.inj e).2)⟩
    intro hm
    obtain ⟨_, _, h⟩ := List.mem_map.mp hm
    exact ha.1 (List.cons.inj h).1.symm

private theorem undo_insert [DecidableEq α] (ha : a ∉ l)
    (ht : t ∈ orderings.insertAll a l) : t.erase a = l := by
  obtain ⟨u, v, rfl, rfl⟩ := insert_split.mp ht
  rw [List.erase_append_right _ (show a ∉ u from fun h => ha (List.mem_append_left _ h)),
    List.erase_cons_head]

theorem nodup_orderings (h : l.Nodup) : (orderings l).Nodup := by
  classical
  induction l with
  | nil => simp [orderings]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    have absent : ∀ s ∈ orderings l, a ∉ s :=
      fun _ hs hmem => ha ((mem_orderings.mp hs).subset hmem)
    rw [orderings]
    refine List.pairwise_flatMap.mpr ⟨fun s hs => nodup_insert (absent s hs),
      (ih hl).imp_of_mem ?_⟩
    intro s t hs ht hne x hx y hy e
    subst y
    exact hne ((undo_insert (absent s hs) hx).symm.trans (undo_insert (absent t ht) hy))

theorem orderings_pos (xs : List α) : 0 < (orderings xs).length :=
  List.length_pos_of_mem (mem_orderings.mpr (List.Perm.refl xs))

end Orderings

private def pack (s : KeccakState) (is : List Nat) : Nat :=
  is.foldr (fun i acc => (getLaneKs s i).toNat + 2 ^ 64 * acc) 0

private theorem pack_lt (s : KeccakState) (is : List Nat) :
    pack s is < 2 ^ (64 * is.length) := by
  induction is with
  | nil => simp [pack]
  | cons i is ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.pow_add]
    change (getLaneKs s i).toNat + 2 ^ 64 * pack s is < _
    have := (getLaneKs s i).toNat_lt
    omega

theorem natOfState_lt (s : KeccakState) : natOfState s < 2 ^ 1600 := by
  have h := pack_lt s (List.range 25)
  rw [List.length_range] at h
  exact h

private theorem pack_inj {s t : KeccakState} {is : List Nat} (h : pack s is = pack t is) :
    ∀ i ∈ is, getLaneKs s i = getLaneKs t i := by
  induction is with
  | nil => simp
  | cons j js ih =>
    change (getLaneKs s j).toNat + 2 ^ 64 * pack s js =
      (getLaneKs t j).toNat + 2 ^ 64 * pack t js at h
    have := (getLaneKs s j).toNat_lt
    have := (getLaneKs t j).toNat_lt
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · apply UInt64.toNat_inj.mp
      omega
    · exact ih (by omega) i hi

theorem natOfState_inj {s t : KeccakState} (h : natOfState s = natOfState t) : s = t := by
  apply state_ext
  intro i hi
  unfold stateBit
  rw [pack_inj (is := List.range 25) (s := s) (t := t) h (i / 64)
    (List.mem_range.mpr (by omega))]

private theorem decode_lane (n i : Nat) (hi : i < 25) :
    (getLaneKs (stateOfNat n) i).toNat = n / 2 ^ (64 * i) % 2 ^ 64 := by
  let step := fun (s : KeccakState) (j : Nat) => xorLaneKs s j (UInt64.ofNat (n >>> (64 * j)))
  have aux (k : Nat) (hk : k ≤ 25) :
      getLaneKs ((List.range k).foldl step {}) i =
        if i < k then UInt64.ofNat (n >>> (64 * i)) else 0 := by
    induction k with
    | zero => simp [getLane_empty']
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold step at *
      rw [getLaneKs_xorLaneKs _ _ _ _ hk hi, ih (by omega)]
      by_cases e : i = k
      · subst i
        simp
      · simp only [e, ↓reduceIte, show i < k + 1 ↔ i < k by omega]
  change (getLaneKs ((List.range 25).foldl step {}) i).toNat = _
  rw [aux 25 (by decide), ite_eq_left hi, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat']

private theorem pack_decode (n k i : Nat) (hl : i + k = 25) (hn : n < 2 ^ 1600) :
    pack (stateOfNat n) (List.range' i k) = n / 2 ^ (64 * i) := by
  induction k generalizing i with
  | zero =>
    have : i = 25 := by omega
    subst i
    exact (Nat.div_eq_of_lt hn).symm
  | succ k ih =>
    rw [List.range'_succ]
    change (getLaneKs (stateOfNat n) i).toNat +
      2 ^ 64 * pack (stateOfNat n) (List.range' (i + 1) k) = _
    rw [decode_lane n i (by omega), ih (i + 1) (by omega), Nat.mul_succ, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

theorem natOfState_stateOfNat {n : Nat} (hn : n < 2 ^ 1600) :
    natOfState (stateOfNat n) = n := by
  change pack _ (List.range 25) = _
  rw [List.range_eq_range', pack_decode n 25 0 rfl hn, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

theorem stateOfNat_natOfState (s : KeccakState) : stateOfNat (natOfState s) = s :=
  natOfState_inj (natOfState_stateOfNat (natOfState_lt s))

theorem allStates_nodup : allStates.Nodup := by
  apply List.pairwise_map.mpr
  refine (List.nodup_range (n := 2 ^ 1600)).imp_of_mem ?_
  intro i j hi hj hne h
  exact hne ((natOfState_stateOfNat (List.mem_range.mp hi)).symm.trans
    ((congrArg natOfState h).trans (natOfState_stateOfNat (List.mem_range.mp hj))))

theorem allStates_mem (x : KeccakState) : x ∈ allStates :=
  List.mem_map.mpr ⟨natOfState x, List.mem_range.mpr (natOfState_lt x), stateOfNat_natOfState x⟩

theorem allStates_length : allStates.length = 2 ^ 1600 := by
  rw [allStates, List.length_map, List.length_range]

abbrev World := List KeccakState

variable {σ : World}

theorem world_index (hσ : σ ∈ orderings allStates) (x : KeccakState) :
    natOfState x < σ.length := by
  rw [(mem_orderings.mp hσ).length_eq, allStates_length]
  exact natOfState_lt x

theorem world_inj (hσ : σ ∈ orderings allStates) {x y : KeccakState}
    (h : ofOrdering σ x = ofOrdering σ y) : x = y := by
  simp only [ofOrdering, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (world_index hσ _),
    Option.getD_some] at h
  exact natOfState_inj ((mem_orderings.mp hσ).symm.nodup allStates_nodup |>.eq_of_getElem_eq
    (world_index hσ x) (world_index hσ y) h)

theorem world_right (hσ : σ ∈ orderings allStates) (x : KeccakState) :
    ofOrdering σ (ofOrderingInv σ x) = x := by
  let p := fun z => natOfState z == natOfState x
  have hi : σ.findIdx p < σ.length := List.findIdx_lt_length_of_exists
    ⟨x, (mem_orderings.mp hσ).symm.subset (allStates_mem x), by simp [p]⟩
  have hn := hi
  rw [(mem_orderings.mp hσ).length_eq, allStates_length] at hn
  change σ.getD (natOfState (stateOfNat (σ.findIdx p))) {} = x
  rw [natOfState_stateOfNat hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]
  exact natOfState_inj (beq_iff_eq.mp (List.findIdx_getElem (p := p) (w := hi)))

theorem world_left (hσ : σ ∈ orderings allStates) (x : KeccakState) :
    ofOrderingInv σ (ofOrdering σ x) = x :=
  world_inj hσ (world_right hσ _)

/-- The identity ordering is present, with both queries defined at every state. -/
theorem identity_world (x : KeccakState) :
    allStates ∈ orderings allStates ∧ ofOrdering allStates x = x ∧ ofOrderingInv allStates x = x := by
  have h := mem_orderings.mpr (List.Perm.refl allStates)
  have e : ofOrdering allStates x = x := by
    have atIndex (n i : Nat) (hi : i < n) :
        ((List.range n).map stateOfNat).getD i {} = stateOfNat i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show i < (List.range n).length by simpa),
        List.getElem_range, Option.map_some, Option.getD_some]
    exact (atIndex _ _ (natOfState_lt x)).trans (stateOfNat_natOfState x)
  exact ⟨h, e, by simpa only [e] using world_left h x⟩

#assert_std_axioms mem_orderings nodup_orderings orderings_pos allStates_nodup allStates_mem
  allStates_length world_inj world_right world_left identity_world

end Dsig.Spine.FiatShamir
