-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCFrame

/-! # The compiled WHIR verifier's sorted fiber indices are `sortDedup` of the drawn ones

What the sort of a round's drawn words computes at the model instance
(`Dsig.Verifier.WhirCModel.instModel`):

* `sortDedup_unique`: a strictly increasing list with the members of `l` is `Whir.sortDedup l`.
* `PW t t' ys`: `PushedWD` for some digests beside the words `ys`. `forN_pw`: a loop whose steps
  push lists of words, when it ends live, pushed them in order.
* `copyGo_pw`, `mergeGo_pw`: a copy pushes the run it reads, a merge pushes `List.merge` of its two
  runs.
* `msortGo_pw`: the merge sort pushes, last, an increasing permutation of the words it is given.
* `dedupGo_pw`, `dedupL_strict`, `mem_dedupL`: the removal of repeats pushes `dedupL` of its run, on
  an increasing run a strictly increasing list with the same members.
* `queriesC_eq`, `queries_model`: the words `queriesC` and `dedupGo` leave last are `Whir.sortDedup`
  of the round's drawn words cut to its mask.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

/-! ## Strictly increasing lists -/

/-- Two strictly increasing lists with the same members are equal. -/
theorem strict_ext : ∀ (l r : List Nat), l.Pairwise (· < ·) → r.Pairwise (· < ·) →
    (∀ x, x ∈ l ↔ x ∈ r) → l = r
  | [], [], _, _, _ => rfl
  | [], b :: r, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: l, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: l, b :: r, hl, hr, h => by
    obtain ⟨hl1, hl2⟩ := List.pairwise_cons.1 hl
    obtain ⟨hr1, hr2⟩ := List.pairwise_cons.1 hr
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with h1 | h1
      · exact h1
      · rcases List.mem_cons.1 ((h b).2 (by simp)) with h2 | h2
        · exact h2.symm
        · have := hl1 _ h2; have := hr1 _ h1; omega
    subst hab
    congr 1
    refine strict_ext l r hl2 hr2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with h1 | h1
      · have := hl1 _ hx; omega
      · exact h1
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with h1 | h1
      · have := hr1 _ hx; omega
      · exact h1

theorem mem_insertU (x z : Nat) : ∀ l : List Nat, z ∈ Whir.insertU x l ↔ z = x ∨ z ∈ l
  | [] => by simp [Whir.insertU]
  | y :: ys => by
    unfold Whir.insertU
    split
    · simp
    · split
      · rename_i h; subst h; simp
      · rw [List.mem_cons, mem_insertU x z ys, List.mem_cons]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem insertU_strict (x : Nat) : ∀ l : List Nat, l.Pairwise (· < ·) → (Whir.insertU x l).Pairwise (· < ·)
  | [], _ => by simp [Whir.insertU]
  | y :: ys, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold Whir.insertU
    split
    · rename_i hxy
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with h3 | h3
      · omega
      · have := h1 _ h3; omega
    · split
      · exact h
      · refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertU_strict x ys h2⟩
        rcases (mem_insertU x z ys).1 hz with h3 | h3
        · omega
        · exact h1 _ h3

theorem sortDedup_strict : ∀ l : List Nat, (Whir.sortDedup l).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | x :: l => insertU_strict x _ (sortDedup_strict l)

theorem mem_sortDedup (z : Nat) : ∀ l : List Nat, z ∈ Whir.sortDedup l ↔ z ∈ l
  | [] => Iff.rfl
  | x :: l => by
    show z ∈ Whir.insertU x (Whir.sortDedup l) ↔ _
    rw [mem_insertU, mem_sortDedup z l, List.mem_cons]

/-- A strictly increasing list with the members of `l` is `sortDedup l`. -/
theorem sortDedup_unique (l R : List Nat) (hinc : R.Pairwise (· < ·)) (hmem : ∀ x, x ∈ R ↔ x ∈ l) :
    R = Whir.sortDedup l :=
  strict_ext R _ hinc (sortDedup_strict l) fun x => (hmem x).trans (mem_sortDedup x l).symm

/-- A list of words without each word that equals its successor. -/
def dedupL : List UInt64 → List UInt64
  | [] => []
  | [a] => [a]
  | a :: b :: r => if a = b then dedupL (b :: r) else a :: dedupL (b :: r)

theorem mem_dedupL (z : UInt64) : ∀ l : List UInt64, z ∈ dedupL l ↔ z ∈ l
  | [] => Iff.rfl
  | [a] => Iff.rfl
  | a :: b :: r => by
    have ih := mem_dedupL z (b :: r)
    unfold dedupL
    split
    · rename_i h; subst h; rw [ih]; simp
    · rw [List.mem_cons, ih, List.mem_cons (a := z) (b := a)]

theorem dedupL_strict : ∀ l : List UInt64, l.Pairwise (· ≤ ·) → (dedupL l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => by simp [dedupL]
  | a :: b :: r, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := dedupL_strict (b :: r) h2
    unfold dedupL
    split
    · exact ih
    · rename_i hab
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih⟩
      have hz' := (mem_dedupL z _).1 hz
      have hb := UInt64.le_iff_toNat_le.1 (h1 b (by simp))
      have hne : a.toNat ≠ b.toNat := fun e => hab (UInt64.toNat_inj.1 e)
      have hbz : b.toNat ≤ z.toNat := by
        rcases List.mem_cons.1 hz' with h3 | h3
        · rw [h3]; exact Nat.le_refl _
        · exact UInt64.le_iff_toNat_le.1 ((List.pairwise_cons.1 h2).1 z h3)
      exact UInt64.lt_iff_toNat_lt.2 (by omega)

/-- `dedupL`, index by index. -/
theorem flatMap_dedupL : ∀ l : List UInt64,
    (List.range l.length).flatMap (fun j =>
      if j + 1 = l.length ∨ l.getD j 0 ≠ l.getD (j + 1) 0 then [l.getD j 0] else []) = dedupL l
  | [] => rfl
  | [a] => by simp [dedupL, List.range_succ]
  | a :: b :: r => by
    have ih := flatMap_dedupL (b :: r)
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hf : (fun j : Nat => if Nat.succ j + 1 = (b :: r).length + 1
          ∨ (a :: b :: r).getD (Nat.succ j) 0 ≠ (a :: b :: r).getD (Nat.succ j + 1) 0
        then [(a :: b :: r).getD (Nat.succ j) 0] else [])
        = (fun j => if j + 1 = (b :: r).length ∨ (b :: r).getD j 0 ≠ (b :: r).getD (j + 1) 0
            then [(b :: r).getD j 0] else []) := by
      funext j
      simp only [Nat.succ_eq_add_one, List.getD_cons_succ, Nat.add_right_cancel_iff]
    rw [hf, ih]
    by_cases hab : a = b
    · subst hab; simp [dedupL]
    · simp [dedupL, hab]

/-! ## Runs of a list -/

theorem sl_add {α : Type} (l : List α) (p m k : Nat) : sl l p (m + k) = sl l p m ++ sl l (p + m) k := by
  unfold sl
  rw [List.take_add, List.drop_drop]

theorem sl_mid {α : Type} (a b c : List α) (p n : Nat) (hp : p = a.length) (hn : n = b.length) :
    sl (a ++ b ++ c) p n = b := by
  subst hp hn
  rw [sl_append_left _ _ _ _ (by simp), sl_append_right]

theorem map_getD_sl (l : List UInt64) (p n : Nat) (h : p + n ≤ l.length) :
    (List.range n).map (fun j => l.getD (p + j) 0) = sl l p n := by
  induction n with
  | zero => rw [sl_zero]; rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih (by omega), sl_add, sl_succ _ _ 0 (by omega), sl_zero]
    simp only [List.map_cons, List.map_nil]
    rw [getD_lt _ _ _ (by omega)]

/-- The `n` words from index `i`, the indices taken as the code takes them. -/
def run (l : List UInt64) (i n : UInt64) : List UInt64 :=
  (List.range n.toNat).map fun j => l.getD (i + UInt64.ofNat j).toNat 0

theorem run_zero (l : List UInt64) (i n : UInt64) (h : ¬ 0 < n) : run l i n = [] := by
  have : n.toNat = 0 := by
    have h' := fun h' => h (UInt64.lt_iff_toNat_lt.2 h')
    simpa using h'
  simp [run, this]

theorem run_cons (l : List UInt64) (i n : UInt64) (h : 0 < n) :
    run l i n = l.getD i.toNat 0 :: run l (i + 1) (n - 1) := by
  have h' : 0 < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
  unfold run
  rw [toNat_pred h, hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp, Nat.succ_eq_add_one, add_one_ofNat]

theorem toNat_add_ofNat (i : UInt64) (j : Nat) (h : i.toNat + j < 2 ^ 64) :
    (i + UInt64.ofNat j).toNat = i.toNat + j := by
  have hj : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  rw [toNat_add_lt _ _ (by omega), hj]

/-- A run inside a list short enough for its indices not to wrap is the list's slice. -/
theorem run_eq_sl (l : List UInt64) (i n : UInt64) (h : i.toNat + n.toNat ≤ l.length)
    (hc : l.length < cap ∨ n.toNat = 0) : run l i n = sl l i.toNat n.toNat := by
  have hc' : cap < 2 ^ 33 := by decide
  rw [← map_getD_sl l _ _ h]
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.1 hj
  rw [toNat_add_ofNat i j (by omega)]

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-! ## Loops of word pushes -/

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem forN_zero {α : Type} (f : UInt64 → α → α) (i n : UInt64) (a : α) (h : n.toNat = 0) :
    forN f i n a = a := by
  rw [forN]; simp only [not_pos_of_toNat_zero h, ↓reduceDIte]

/-- `t'` is the live token `t` with the words `ys` appended to the word list, some digest beside
each, and nothing else changed. -/
def PW (t t' : Tok F Dg S) (ys : List UInt64) : Prop := ∃ zs, PushedWD t t' ys zs

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem PW.trans {t t' t'' : Tok F Dg S} {ys ys' : List UInt64} (h1 : PW t t' ys) (h2 : PW t' t'' ys') :
    PW t t'' (ys ++ ys') := by
  obtain ⟨z1, h1⟩ := h1
  obtain ⟨z2, h2⟩ := h2
  exact ⟨_, h1.trans h2⟩

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem PW.ws {t t' : Tok F Dg S} {ys : List UInt64} (h : PW t t' ys) : t'.ws = t.ws ++ ys :=
  h.elim fun _ h => h.ws

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem PW.live {t t' : Tok F Dg S} {ys : List UInt64} (h : PW t t' ys) : t.err = 0 :=
  h.elim fun _ h => h.live

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem PW.room {t t' : Tok F Dg S} {ys : List UInt64} (h : PW t t' ys) (hy : 0 < ys.length) :
    t'.ws.length < cap := by
  obtain ⟨_, h⟩ := h
  rcases h.cap with h | h
  · exact h
  · subst h; simp at hy

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
/-- **A loop of word pushes.** When the step at index `i + j`, from a token that extends `t`, pushes
the words `g j`, and the loop ends live, it pushed `g 0, g 1, …` in order. -/
theorem forN_pw (f : UInt64 → Tok F Dg S → Tok F Dg S) (g : Nat → List UInt64) (i n : UInt64) (t : Tok F Dg S)
    (hlv : ∀ j t', (f j t').err = 0 → t'.err = 0)
    (hf : ∀ j t' ys, j < n.toNat → PW t t' ys → (f (i + UInt64.ofNat j) t').err = 0 →
      PW t' (f (i + UInt64.ofNat j) t') (g j))
    (hl : (forN f i n t).err = 0) : PW t (forN f i n t) ((List.range n.toNat).flatMap g) := by
  generalize hk : n.toNat = k at hf
  induction k generalizing n with
  | zero =>
    rw [forN_zero f i n t hk] at hl ⊢
    exact ⟨_, PushedWD.refl t hl⟩
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt' (by have := n.toNat_lt; simp [UInt64.size]; omega)
    rw [forN_snoc f i n t k hk] at hl ⊢
    have h1 := ih (UInt64.ofNat k) (hlv _ _ hl) hk2 (fun j t' ys hj => hf j t' ys (by omega))
    have h2 := hf k _ _ (by omega) h1 hl
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact h1.trans h2

theorem pushW_pw (t : Tok F Dg S) (w : UInt64) (hl : (Ops.pushW (H := V W words claims pf) t w).err = 0) :
    PW t (Ops.pushW (H := V W words claims pf) t w) [w] :=
  ⟨_, pushDM_pushedWD (d := W.noDg) hl⟩

/-- **A copy pushes the run it reads.** -/
theorem copyGo_pw (t0 : Tok F Dg S) (b i n : UInt64) (t : Tok F Dg S)
    (hl : (copyGo (H := V W words claims pf) t0 b i n t).err = 0) :
    PW t (copyGo (H := V W words claims pf) t0 b i n t) (run t0.ws (b + i) n) := by
  unfold copyGo at hl ⊢
  have h := forN_pw _ (fun j => [t0.ws.getD (b + i + UInt64.ofNat j).toNat 0]) i n t
    (fun j t' h => (pushW_pw W words claims pf _ _ h).live)
    (fun j t' ys _ _ h => by
      have h2 := pushW_pw W words claims pf _ _ h
      rw [UInt64.add_assoc]
      exact h2) hl
  rw [← List.map_eq_flatMap] at h
  exact h

/-- **A merge pushes `List.merge` of the two runs it reads.** -/
theorem mergeGo_pw (t0 : Tok F Dg S) (i ni j nj : UInt64) (t : Tok F Dg S)
    (hl : (mergeGo (H := V W words claims pf) t0 i ni j nj t).err = 0) :
    PW t (mergeGo (H := V W words claims pf) t0 i ni j nj t)
      ((run t0.ws i ni).merge (run t0.ws j nj) (fun a b => decide (a ≤ b))) := by
  generalize hk : ni.toNat + nj.toNat = k
  induction k generalizing i ni j nj t with
  | zero =>
    have h1 : ¬ 0 < ni := not_pos_of_toNat_zero (by omega)
    have h2 : ¬ 0 < nj := not_pos_of_toNat_zero (by omega)
    rw [mergeGo] at hl ⊢
    simp only [h1, ↓reduceDIte] at hl ⊢
    have h := copyGo_pw W words claims pf _ _ _ _ _ hl
    rw [UInt64.zero_add] at h
    rw [run_zero _ _ _ h1, List.nil_merge]
    exact h
  | succ k ih =>
    rw [mergeGo] at hl ⊢
    by_cases h1 : 0 < ni
    · by_cases h2 : 0 < nj
      · simp only [h1, h2, ↓reduceDIte] at hl ⊢
        have p1 := toNat_pred h1
        have p2 := toNat_pred h2
        have q1 := UInt64.lt_iff_toNat_lt.1 h1
        have q2 := UInt64.lt_iff_toNat_lt.1 h2
        have z : (0 : UInt64).toNat = 0 := rfl
        rw [run_cons _ i ni h1, run_cons _ j nj h2, List.cons_merge_cons]
        by_cases hab : t0.ws.getD i.toNat 0 ≤ t0.ws.getD j.toNat 0
        · have hab' : Ops.getW (H := V W words claims pf) t0 i ≤ Ops.getW (H := V W words claims pf) t0 j := hab
          simp only [hab', ↓reduceIte] at hl ⊢
          simp only [hab, decide_true, ↓reduceIte]
          have h3 := ih _ _ _ _ _ hl (by omega)
          rw [run_cons _ j nj h2] at h3
          exact (pushW_pw W words claims pf _ _ h3.live).trans h3
        · have hab' : ¬ Ops.getW (H := V W words claims pf) t0 i ≤ Ops.getW (H := V W words claims pf) t0 j := hab
          simp only [hab', ↓reduceIte] at hl ⊢
          simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h3 := ih _ _ _ _ _ hl (by omega)
          rw [run_cons _ i ni h1] at h3
          exact (pushW_pw W words claims pf _ _ h3.live).trans h3
      · simp only [h1, h2, ↓reduceDIte] at hl ⊢
        have h := copyGo_pw W words claims pf _ _ _ _ _ hl
        rw [UInt64.zero_add] at h
        rw [run_zero _ _ _ h2, List.merge_right]
        exact h
    · simp only [h1, ↓reduceDIte] at hl ⊢
      have h := copyGo_pw W words claims pf _ _ _ _ _ hl
      rw [UInt64.zero_add] at h
      rw [run_zero _ _ _ h1, List.nil_merge]
      exact h

omit [DecidableEq F] [DecidableEq Dg] [LawfulField F] in
/-- The index `n` words before the end of a list with room. -/
theorem toNat_len_sub (l : List UInt64) (n : UInt64) (hn : n.toNat ≤ l.length) (hc : l.length < cap) :
    (UInt64.ofNat l.length - n).toNat = l.length - n.toNat := by
  have hc' : cap < 2 ^ 33 := by decide
  have h1 : (UInt64.ofNat l.length).toNat = l.length :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1]; exact hn)), h1]

/-- **`msortGo` is a sort**: when it ends live it only pushed words, and those pushed last are an
increasing permutation of the `n` words at `src`. -/
theorem msortGo_pw (src n : UInt64) (t : Tok F Dg S)
    (hl : (msortGo (H := V W words claims pf) src n t).err = 0) :
    ∃ pre R, PW t (msortGo (H := V W words claims pf) src n t) (pre ++ R)
      ∧ (src.toNat + n.toNat ≤ t.ws.length →
          R.Perm (sl t.ws src.toNat n.toNat) ∧ R.Pairwise (· ≤ ·)) := by
  have hc' : cap < 2 ^ 33 := by decide
  generalize hk : n.toNat = k
  induction k using Nat.strongRecOn generalizing src n t with
  | _ k ih =>
    rw [msortGo] at hl ⊢
    by_cases h : 1 < n
    · simp only [h, ↓reduceDIte] at hl ⊢
      have h1 : 1 < n.toNat := UInt64.lt_iff_toNat_lt.1 h
      have ha : (n / 2).toNat = n.toNat / 2 := by rw [UInt64.toNat_div]; rfl
      have hb : (n - n / 2).toNat = n.toNat - n.toNat / 2 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [ha]; omega)), ha]
      have hm := mergeGo_pw W words claims pf _ _ _ _ _ _ hl
      obtain ⟨pre2, R2, hp2, hs2⟩ := ih _ (by omega) (src + n / 2) (n - n / 2) _ hm.live hb
      obtain ⟨pre1, R1, hp1, hs1⟩ := ih _ (by omega) src (n / 2) t hp2.live ha
      generalize msortGo (H := V W words claims pf) src (n / 2) t = t1 at *
      generalize msortGo (H := V W words claims pf) (src + n / 2) (n - n / 2) t1 = t2 at *
      refine ⟨pre1 ++ R1 ++ (pre2 ++ R2), _, (hp1.trans hp2).trans hm, fun hb0 => ?_⟩
      obtain ⟨P1, S1⟩ := hs1 (by omega)
      have L1 : R1.length = n.toNat / 2 := by rw [P1.length_eq, sl_length _ _ _ (by omega)]
      have e1 := hp1.ws
      have len1 : t1.ws.length = t.ws.length + (pre1.length + R1.length) := by rw [e1]; simp
      have c1 := hp1.room (by rw [List.length_append]; omega)
      have hsa : (src + n / 2).toNat = src.toNat + n.toNat / 2 := by
        rw [toNat_add_lt _ _ (by omega), ha]
      obtain ⟨P2, S2⟩ := hs2 (by omega)
      have L2 : R2.length = n.toNat - n.toNat / 2 := by rw [P2.length_eq, sl_length _ _ _ (by omega)]
      have e2 := hp2.ws
      have len2 : t2.ws.length = t1.ws.length + (pre2.length + R2.length) := by rw [e2]; simp
      have c2 := hp2.room (by rw [List.length_append]; omega)
      have hia : (Ops.lenW (H := V W words claims pf) t1 - n / 2).toNat = t.ws.length + pre1.length := by
        have := toNat_len_sub t1.ws (n / 2) (by omega) c1
        exact this.trans (by omega)
      have hib : (Ops.lenW (H := V W words claims pf) t2 - (n - n / 2)).toNat = t1.ws.length + pre2.length := by
        have := toNat_len_sub t2.ws (n - n / 2) (by omega) c2
        exact this.trans (by omega)
      have r1 : run t2.ws (Ops.lenW (H := V W words claims pf) t1 - n / 2) (n / 2) = R1 := by
        rw [run_eq_sl _ _ _ (by omega) (Or.inl c2), hia, ha, e2, e1, ← List.append_assoc t.ws]
        exact sl_mid _ _ _ _ _ (by simp) L1.symm
      have r2 : run t2.ws (Ops.lenW (H := V W words claims pf) t2 - (n - n / 2)) (n - n / 2) = R2 := by
        rw [run_eq_sl _ _ _ (by omega) (Or.inl c2), hib, hb, e2, ← List.append_assoc]
        have := sl_mid (t1.ws ++ pre2) R2 [] (t1.ws.length + pre2.length) (n.toNat - n.toNat / 2)
          (by simp) L2.symm
        rwa [List.append_nil] at this
      rw [r1, r2]
      constructor
      · refine (List.merge_perm_append ..).trans ?_
        have hsplit : sl t.ws src.toNat k = sl t.ws src.toNat (n.toNat / 2)
            ++ sl t1.ws (src + n / 2).toNat (n.toNat - n.toNat / 2) := by
          rw [hsa, e1, sl_append_left _ _ _ _ (by omega), ← sl_add]
          congr 1; omega
        rw [hsplit]
        exact P1.append P2
      · have hs := List.pairwise_merge (le := fun a b : UInt64 => decide (a ≤ b))
          (fun a b c h1 h2 => by
            simp only [decide_eq_true_eq] at *; exact UInt64.le_trans h1 h2)
          (fun a b => by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact UInt64.le_total a b) R1 R2
          (S1.imp fun h => by simpa using h) (S2.imp fun h => by simpa using h)
        exact hs.imp fun h => by simpa using h
    · simp only [h, ↓reduceDIte] at hl ⊢
      have h1 : n.toNat ≤ 1 := by
        have h' : ¬ 1 < n.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.2 h')
        omega
      have hp := copyGo_pw W words claims pf _ _ _ _ _ hl
      rw [UInt64.add_zero] at hp
      refine ⟨[], run t.ws src n, hp, fun hb0 => ?_⟩
      have hlen : (run t.ws src n).length = n.toNat := by simp [run]
      have hroom : t.ws.length < cap ∨ n.toNat = 0 := by
        by_cases h0 : n.toNat = 0
        · exact Or.inr h0
        · left
          have := hp.room (by omega)
          rw [hp.ws, List.length_append] at this
          omega
      constructor
      · rw [run_eq_sl _ _ _ (by omega) hroom, hk]
      · match hr : run t.ws src n, hlen with
        | [], _ => exact List.Pairwise.nil
        | [a], _ => simp
        | a :: b :: r, hlen => simp only [List.length_cons] at hlen; omega

/-- **`dedupGo` pushes `dedupL`** of the `n` words of `t0` from `b`. -/
theorem dedupGo_pw (t0 : Tok F Dg S) (b n : UInt64) (t : Tok F Dg S)
    (hl : (dedupGo (H := V W words claims pf) t0 b n t).err = 0) :
    PW t (dedupGo (H := V W words claims pf) t0 b n t) (dedupL (run t0.ws b n)) := by
  have hlen : (run t0.ws b n).length = n.toNat := by simp [run]
  have hget : ∀ j, j < n.toNat → (run t0.ws b n).getD j 0 = t0.ws.getD (b + UInt64.ofNat j).toNat 0 := by
    intro j hj
    rw [getD_lt _ _ _ (by omega)]
    simp [run]
  rw [← flatMap_dedupL, hlen]
  unfold dedupGo at hl ⊢
  refine forN_pw _ _ 0 n t ?_ ?_ hl
  · intro j t' h
    dsimp only at h
    split at h
    · exact (pushW_pw W words claims pf _ _ h).live
    · exact h
  · intro j t' ys hj _ h
    have hn := n.toNat_lt
    have hj1 : (UInt64.ofNat j + 1).toNat = j + 1 := by
      rw [← UInt64.ofNat_one, ← UInt64.ofNat_add]
      exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hcond : ((UInt64.ofNat j + 1 == n
          || Ops.getW (H := V W words claims pf) t0 (b + UInt64.ofNat j)
            != Ops.getW (H := V W words claims pf) t0 (b + UInt64.ofNat j + 1)) = true)
        ↔ (j + 1 = n.toNat ∨ (run t0.ws b n).getD j 0 ≠ (run t0.ws b n).getD (j + 1) 0) := by
      rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ← UInt64.toNat_inj, hj1]
      by_cases he : j + 1 = n.toNat
      · simp [he]
      · rw [hget j hj, hget (j + 1) (by omega), UInt64.ofNat_add, UInt64.ofNat_one, ← UInt64.add_assoc]
        exact Iff.rfl
    dsimp only at h ⊢
    rw [UInt64.zero_add] at h ⊢
    by_cases hq : j + 1 = n.toNat ∨ (run t0.ws b n).getD j 0 ≠ (run t0.ws b n).getD (j + 1) 0
    · rw [ite_eq_left (hcond.2 hq)] at h ⊢
      rw [ite_eq_left hq, hget j hj]
      exact pushW_pw W words claims pf _ _ h
    · rw [ite_eq_right (fun h' => hq (hcond.1 h'))] at h ⊢
      rw [ite_eq_right hq]
      exact ⟨_, PushedWD.refl _ h⟩

/-! ## The fiber indices of a round -/

/-- The round's drawn words from `rawb`, each cut to `mask`, pushed, then sorted: `queriesC` with
its counts as arguments. -/
def queriesTok (n mask rawb : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  msortGo (H := V W words claims pf) (Ops.lenW (H := V W words claims pf) t) n
    (forN (fun j t => Ops.pushW (H := V W words claims pf) t
      (Ops.getW (H := V W words claims pf) t (rawb + j) &&& mask)) 0 n t)

/-- `queriesC` is `queriesTok` at the round's counts. -/
theorem queriesC_eq (i rawb : UInt64) (t : Tok F Dg S) :
    queriesC (H := V W words claims pf) i rawb t
      = queriesTok W words claims pf (tOf (V W words claims pf) i)
          (((1 : UInt64) <<< (dOf (V W words claims pf) i - kOf (V W words claims pf) i)) - 1) rawb t :=
  rfl

/-- **`queriesTok` pushes, last, the cut words sorted.** -/
theorem queriesTok_pw (n mask rawb : UInt64) (t : Tok F Dg S)
    (hraw : rawb.toNat + n.toNat ≤ t.ws.length)
    (hl : (queriesTok W words claims pf n mask rawb t).err = 0) :
    ∃ pre R, PW t (queriesTok W words claims pf n mask rawb t) (pre ++ R)
      ∧ R.Perm ((List.range n.toNat).map fun j => t.ws.getD (rawb.toNat + j) 0 &&& mask)
      ∧ R.Pairwise (· ≤ ·) := by
  have hc' : cap < 2 ^ 33 := by decide
  unfold queriesTok at hl ⊢
  obtain ⟨pre, R, hp, hs⟩ := msortGo_pw W words claims pf _ _ _ hl
  have hm := forN_pw _ (fun j => [t.ws.getD (rawb.toNat + j) 0 &&& mask]) 0 n t
    (fun j t' h => (pushW_pw W words claims pf _ _ h).live)
    (fun j t' ys hj hx h => by
      have h2 := pushW_pw W words claims pf _ _ h
      have hroom := h2.room (by simp)
      rw [h2.ws, hx.ws] at hroom
      simp only [List.length_append] at hroom
      have he : Ops.getW (H := V W words claims pf) t' (rawb + (0 + UInt64.ofNat j))
          = t.ws.getD (rawb.toNat + j) 0 := by
        obtain ⟨_, hx⟩ := hx
        show t'.ws.getD (rawb + (0 + UInt64.ofNat j)).toNat 0 = _
        rw [UInt64.zero_add, toNat_add_ofNat _ _ (by omega), hx.getW (by omega)]
      rw [he] at h2
      show PW t' (Ops.pushW (H := V W words claims pf) t'
        (Ops.getW (H := V W words claims pf) t' (rawb + (0 + UInt64.ofNat j)) &&& mask)) _
      rw [he]
      exact h2) hp.live
  rw [← List.map_eq_flatMap] at hm
  generalize forN (fun j t => Ops.pushW (H := V W words claims pf) t
      (Ops.getW (H := V W words claims pf) t (rawb + j) &&& mask)) 0 n t = t1 at *
  have hlenle : (Ops.lenW (H := V W words claims pf) t).toNat ≤ t.ws.length := by
    show (UInt64.ofNat t.ws.length).toNat ≤ _
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  have hlen1 : t1.ws.length = t.ws.length + n.toNat := by rw [hm.ws]; simp
  obtain ⟨P, Q⟩ := hs (by omega)
  have hsl : sl t1.ws (Ops.lenW (H := V W words claims pf) t).toNat n.toNat
      = (List.range n.toNat).map fun j => t.ws.getD (rawb.toNat + j) 0 &&& mask := by
    by_cases h0 : n.toNat = 0
    · rw [h0, sl_zero]; rfl
    · have hroom := hm.room (by simp; omega)
      have hle : (Ops.lenW (H := V W words claims pf) t).toNat = t.ws.length := by
        show (UInt64.ofNat t.ws.length).toNat = _
        exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
      rw [hle, hm.ws]
      have := sl_append_right t.ws ((List.range n.toNat).map fun j => t.ws.getD (rawb.toNat + j) 0 &&& mask)
      rwa [List.length_map, List.length_range] at this
  rw [hsl] at P
  refine ⟨((List.range n.toNat).map fun j => t.ws.getD (rawb.toNat + j) 0 &&& mask) ++ pre, R, ?_, P, Q⟩
  have := hm.trans hp
  rw [← List.append_assoc] at this
  exact this

/-- **The fiber indices of a round.** When the sort of the cut words and the removal of repeats end
live, they only pushed words onto a live token, and the words pushed last are `sortDedup` of the
cut words, as numbers. -/
theorem queries_model (n mask rawb : UInt64) (t : Tok F Dg S)
    (hraw : rawb.toNat + n.toNat ≤ t.ws.length)
    (hl : (dedupGo (H := V W words claims pf) (queriesTok W words claims pf n mask rawb t)
        (Ops.lenW (H := V W words claims pf) (queriesTok W words claims pf n mask rawb t) - n) n
        (queriesTok W words claims pf n mask rawb t)).err = 0) :
    ∃ (pre R : List UInt64) (zp zr : List Dg),
      PushedWD t (queriesTok W words claims pf n mask rawb t) pre zp
      ∧ PushedWD (queriesTok W words claims pf n mask rawb t)
          (dedupGo (H := V W words claims pf) (queriesTok W words claims pf n mask rawb t)
            (Ops.lenW (H := V W words claims pf) (queriesTok W words claims pf n mask rawb t) - n) n
            (queriesTok W words claims pf n mask rawb t)) R zr
      ∧ R.map (·.toNat)
          = Whir.sortDedup ((List.range n.toNat).map fun j => (t.ws.getD (rawb.toNat + j) 0 &&& mask).toNat) := by
  have hd := dedupGo_pw W words claims pf _ _ _ _ hl
  obtain ⟨pre, R, hp, P, Q⟩ := queriesTok_pw W words claims pf n mask rawb t hraw hd.live
  generalize queriesTok W words claims pf n mask rawb t = t1 at *
  have L : R.length = n.toNat := by rw [P.length_eq]; simp
  have hrun : run t1.ws (Ops.lenW (H := V W words claims pf) t1 - n) n = R := by
    by_cases h0 : n.toNat = 0
    · rw [run_zero _ _ _ (not_pos_of_toNat_zero h0)]
      exact (List.length_eq_zero_iff.1 (by omega)).symm
    · have hroom := hp.room (by rw [List.length_append]; omega)
      have hlen : t1.ws.length = t.ws.length + (pre.length + R.length) := by rw [hp.ws]; simp
      have hib : (Ops.lenW (H := V W words claims pf) t1 - n).toNat = t.ws.length + pre.length :=
        (toNat_len_sub t1.ws n (by omega) hroom).trans (by omega)
      rw [run_eq_sl _ _ _ (by omega) (Or.inl hroom), hib, hp.ws, ← List.append_assoc]
      have := sl_mid (t.ws ++ pre) R [] (t.ws.length + pre.length) n.toNat (by simp) L.symm
      rwa [List.append_nil] at this
  rw [hrun] at hd
  obtain ⟨zp, hp⟩ := hp
  obtain ⟨zr, hd⟩ := hd
  refine ⟨_, _, zp, zr, hp, hd, sortDedup_unique _ _ ?_ fun x => ?_⟩
  · exact List.pairwise_map.2 ((dedupL_strict R Q).imp fun h => UInt64.lt_iff_toNat_lt.1 h)
  · have hmm : ((List.range n.toNat).map fun j => (t.ws.getD (rawb.toNat + j) 0 &&& mask).toNat)
        = ((List.range n.toNat).map fun j => t.ws.getD (rawb.toNat + j) 0 &&& mask).map (·.toNat) := by
      rw [List.map_map]; rfl
    rw [hmm, List.mem_map, List.mem_map]
    simp only [mem_dedupL, P.mem_iff]

end model

#assert_std_axioms sortDedup_unique queriesC_eq queries_model

end Dsig.Verifier.WhirCModel
