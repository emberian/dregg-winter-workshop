-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BeepLinear
import Dsig.ConcreteSecurity.BinPcsAffine
import Dsig.Prelude.FinDist

/-! # Johnson list size for the BEEP reduction

The input to `BinPcsAffine.johnsonList n a b` is an agreement threshold
`a` and a bound `b` on pairwise agreement. Truncate each agreement set
to exactly `a` positions, then count intersections by columns and by rows.
This proves the calculator's floor bound for an arbitrary alphabet and
gives the list-decoding hypothesis used by BEEP from minimum distance.
-/

namespace Dsig.Crypto.Beep

open Classical Dsig.Prelude.FinDist Dsig.ConcreteSecurity.BinPcsAffine

set_option autoImplicit false

variable {I X F : Type}

private abbrev total (xs : List X) (f : X → Nat) := listSumNat (xs.map f)

private theorem addTotal (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g :=
  listSumNat_map_add xs f g

private theorem mulTotal (xs : List X) (f : X → Nat) (k : Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  simp only [Nat.mul_comm k, total, listSumNat_map_mul_right]

private theorem prodTotal (xs : List X) (f : X → Nat) :
    total xs f * total xs f = total xs (fun x => total xs (fun y => f x * f y)) := by
  simp only [mulTotal]
  exact (listSumNat_map_mul_right xs f (total xs f)).symm

private theorem cross (x y : Nat) : x*y + x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h <;> have diag := Nat.mul_le_mul h h
  · have e := Nat.mul_le_mul_right (y-x) h
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm y x] at e
    have := Nat.mul_le_mul_left x h
    omega
  · have e := Nat.mul_le_mul_right (x-y) h
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm y x] at e
    have t := Nat.mul_le_mul_left y h
    rw [Nat.mul_comm y x] at t
    omega

/-- Sum `2xy ≤ x²+y²` over all ordered pairs of columns. -/
private theorem secondMoment (xs : List X) (f : X → Nat) :
    total xs f * total xs f ≤ xs.length * total xs (fun x => f x * f x) := by
  let sq := fun x => f x * f x
  have h : total xs (fun x => total xs (fun y => f x * f y + f x * f y)) ≤
      total xs (fun x => total xs (fun y => sq x + sq y)) :=
    listSumNat_map_le _ _ _ (fun x _ => listSumNat_map_le _ _ _ (fun y _ => cross (f x) (f y)))
  simp only [addTotal, ← prodTotal] at h
  have const : ∀ k, total xs (fun _ => k) = xs.length * k := listSumNat_map_const xs
  simp only [const, mulTotal] at h
  change total xs f * total xs f ≤ xs.length * total xs sq
  omega

private theorem single (xs : List X) (hn : xs.Nodup) (x : X) (hx : x ∈ xs) (k : Nat) :
    total xs (fun y => if x = y then k else 0) = k := by
  have h : VecNodup xs := by
    clear hx
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 hn
      exact .cons ha (ih ht)
  exact listSumNat_map_single xs h x hx k

/-- The incidence matrix of any finite list of candidates. Its rows
have weight `a` and two distinct rows have inner product at most `b`. -/
private theorem matrixBound (dom : List I) (xs : List X) (hn : xs.Nodup)
    (w : X → I → Nat) {a b : Nat}
    (row : ∀ x ∈ xs, total dom (w x) = a)
    (inner : ∀ x ∈ xs, ∀ y ∈ xs,
      total dom (fun i => w x i * w y i) ≤ (if x = y then a-b else 0) + b) :
    xs.length * (a*a - dom.length*b) ≤ dom.length * (a-b) := by
  let col := fun i => total xs (fun x => w x i)
  have first : total dom col = xs.length * a := by
    unfold col total
    rw [listSumNat_map_swap dom xs (fun i x => w x i), ← listSumNat_map_const xs a]
    exact congrArg listSumNat (List.map_congr_left fun x hx => row x hx)
  have second : total dom (fun i => col i * col i) ≤ xs.length * (a-b + xs.length*b) := by
    have per : ∀ x ∈ xs, total dom (fun i => total xs (fun y => w x i * w y i)) ≤
        a-b + xs.length*b := by
      intro x hx
      unfold total
      rw [listSumNat_map_swap dom xs (fun i y => w x i * w y i)]
      refine Nat.le_trans (listSumNat_map_le xs _ _ (inner x hx)) ?_
      rw [listSumNat_map_add, listSumNat_map_const]
      exact Nat.add_le_add (Nat.le_of_eq (single xs hn x hx (a-b))) (Nat.le_refl _)
    simp only [col, prodTotal]
    unfold total
    rw [listSumNat_map_swap dom xs (fun i x => total xs (fun y => w x i * w y i)),
      ← listSumNat_map_const xs (a-b + xs.length*b)]
    exact listSumNat_map_le _ _ _ per
  have h := Nat.le_trans (secondMoment dom col) (Nat.mul_le_mul_left dom.length second)
  rw [first] at h
  by_cases hz : xs.length = 0
  · simp [hz]
  have le : xs.length * (a*a) ≤ dom.length * (a-b + xs.length*b) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    rw [Nat.mul_left_comm xs.length dom.length]
    have eq : xs.length * (xs.length * (a * a)) = xs.length * a * (xs.length * a) := by
      ac_rfl
    rw [eq]
    exact h
  rw [Nat.mul_add, Nat.mul_left_comm dom.length xs.length] at le
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  exact le

private theorem indicator (dom : List I) (p : I → Prop) [DecidablePred p] :
    total dom (fun i => if p i then 1 else 0) = dom.countP (fun i => decide (p i)) := by
  induction dom with
  | nil => rfl
  | cons i dom ih =>
    unfold total at *
    rw [List.countP_cons, List.map_cons, listSumNat, ih, Nat.add_comm]
    simp

private theorem partition (dom : List I) (f g : I → F) :
    dom.length = dom.countP (fun i => decide (f i = g i)) +
      dom.countP (fun i => decide (f i ≠ g i)) := by
  simpa using List.length_eq_countP_add_countP (fun i => decide (f i = g i)) (l := dom)

/-- A bound on all finite sublists produces a covering list, without
enumerating the entire alphabet. -/
private theorem boundedCover (p : X → Prop) (L : Nat)
    (bound : ∀ xs : List X, xs.Nodup → (∀ x ∈ xs, p x) → xs.length ≤ L) :
    ∃ xs : List X, xs.length ≤ L ∧ ∀ x, p x → x ∈ xs := by
  apply Classical.byContradiction
  intro bad
  have build : ∀ k : Nat, ∃ xs : List X, xs.Nodup ∧ (∀ x ∈ xs, p x) ∧ xs.length = k := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨xs, hn, hp, hk⟩ := ih
      have extra : ∃ x, p x ∧ x ∉ xs := by
        apply Classical.byContradiction
        intro h
        exact bad ⟨xs, bound xs hn hp, fun x hx =>
          Classical.byContradiction fun hm => h ⟨x, hx, hm⟩⟩
      obtain ⟨x, hx, hm⟩ := extra
      exact ⟨x::xs, List.nodup_cons.mpr ⟨hm,hn⟩, by simpa [hx] using hp, by simp [hk]⟩
  obtain ⟨xs, hn, hp, hk⟩ := build (L+1)
  have := bound xs hn hp
  omega

/-- The same list bound applies to codewords represented as polynomials,
messages or vectors. It only uses pairwise agreement of their readings. -/
theorem johnsonCover (dom : List I) (read : X → I → F) (u : I → F) {r b L : Nat}
    (hn : dom.Nodup)
    (hd : ∀ x y, x ≠ y → dom.countP (fun i => decide (read x i = read y i)) ≤ b)
    (hL : johnsonList dom.length (dom.length-r) b = some L) :
    ∃ cs : List X, cs.length ≤ L ∧
      ∀ c, dom.countP (fun i => decide (u i ≠ read c i)) ≤ r → c ∈ cs := by
  let a := dom.length-r
  have spec : b < a ∧ dom.length*b < a*a ∧ dom.length * (a-b) / (a*a - dom.length*b) = L := by
    unfold johnsonList at hL
    split at hL
    · contradiction
    split at hL
    · contradiction
    exact ⟨by unfold a; omega, by unfold a; omega, Option.some.inj hL⟩
  apply boundedCover
  intro xs hx near
  let set := fun c => (dom.filter fun i => decide (u i = read c i)).take a
  let w := fun c i => if i ∈ set c then 1 else 0
  have row : ∀ x ∈ xs, total dom (w x) = a := by
    intro x hm
    have sub : (set x).Sublist dom := (List.take_sublist _ _).trans List.filter_sublist
    have sz : (set x).length = a := by
      apply List.length_take_of_le
      rw [← List.countP_eq_length_filter]
      have := partition dom u (read x)
      have h := near x hm
      unfold a
      omega
    rw [show total dom (w x) = _ from indicator dom (fun i => i ∈ set x),
      List.countP_eq_length_filter, ← sz]
    apply Nat.le_antisymm
    · exact (hn.sublist List.filter_sublist).length_le_of_subset
        fun _ hi => of_decide_eq_true (List.mem_filter.1 hi).2
    · exact (hn.sublist sub).length_le_of_subset
        fun _ hi => List.mem_filter.2 ⟨sub.subset hi, decide_eq_true hi⟩
  rw [← spec.2.2]
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt spec.2.1)).2
  refine matrixBound dom xs hx w row ?_
  intro x hx y hy
  by_cases e : x = y
  · subst y
    rw [ite_eq_left rfl, Nat.sub_add_cancel (Nat.le_of_lt spec.1), ← row x hx]
    apply listSumNat_map_le
    intro i _
    unfold w
    split <;> decide
  rw [ite_eq_right e, Nat.zero_add]
  refine Nat.le_trans ?_ (hd x y e)
  rw [← indicator dom (fun i => read x i = read y i)]
  apply listSumNat_map_le
  intro i _
  unfold w
  split
  · rename_i h
    split
    · rename_i k
      have eq : read x i = read y i := by
        have matchAt : ∀ c, i ∈ set c → u i = read c i :=
          fun c hc => of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take hc)).2
        exact (matchAt x h).symm.trans (matchAt y k)
      simp [eq]
    · simp
  · simp

/-- A column is one symbol of the interleaved code. Distinct tuples
differ in at least one row, so their columns can agree only where that
row agrees. The list bound does not grow with the number of rows. -/
theorem interleavedCover (dom : List I) (read : X → I → F)
    {k r b L : Nat} (u : I → Fin k → F) (hn : dom.Nodup)
    (hd : ∀ x y, x ≠ y → dom.countP (fun i => decide (read x i = read y i)) ≤ b)
    (hL : johnsonList dom.length (dom.length-r) b = some L) :
    ∃ cs : List (Fin k → X), cs.length ≤ L ∧
      ∀ c, dom.countP (fun i => decide (u i ≠ fun j => read (c j) i)) ≤ r → c ∈ cs := by
  refine johnsonCover dom (fun (c : Fin k → X) i j => read (c j) i) u hn ?_ hL
  intro x y e
  have someRow : ∃ j, x j ≠ y j := by
    apply Classical.byContradiction
    intro h
    exact e (funext fun j => Classical.byContradiction fun hj => h ⟨j,hj⟩)
  obtain ⟨j,hj⟩ := someRow
  refine Nat.le_trans (List.countP_mono_left ?_) (hd _ _ hj)
  intro i _ he
  exact decide_eq_true (congrFun (of_decide_eq_true he) j)

variable [Dsig.Piop.LawfulField F] {n d r L : Nat}

theorem pairAgreement (C : Code F n)
    (dist : ∀ x y : CW C, x ≠ y → d ≤ (errors x.val y.val).length)
    (x y : CW C) (e : x ≠ y) :
    (List.finRange n).countP (fun i => decide (x.val i = y.val i)) ≤ n-d := by
  have h := dist x y e
  unfold errors at h
  rw [← List.countP_eq_length_filter] at h
  have p := partition (List.finRange n) x.val y.val
  rw [List.length_finRange] at p
  omega

/-- The list premise of BEEP, derived from a minimum Hamming distance
`d` at any integer radius accepted by the Johnson calculator. -/
theorem listDecodable_of_distance (C : Code F n)
    (dist : ∀ x y : CW C, x ≠ y → d ≤ (errors x.val y.val).length)
    (calcBound : johnsonList n (n-r) (n-d) = some L) :
    ListDecodable C r L := by
  intro u
  obtain ⟨cs, len, cover⟩ := johnsonCover (List.finRange n) (fun x : CW C => x.val)
    u (r := r) (L := L) (List.nodup_finRange n) (pairAgreement C dist) (by simpa using calcBound)
  refine ⟨cs, len, fun x hx => cover x ?_⟩
  rw [List.countP_eq_length_filter]
  exact hx

/-- The same certificate supplies both list bounds in a binary reduction
of a high-arity fold (BEEP, Theorem 4.3), at any interleaving width `k`. -/
theorem interleaved_of_distance (C : Code F n)
    (dist : ∀ x y : CW C, x ≠ y → d ≤ (errors x.val y.val).length)
    (calcBound : johnsonList n (n-r) (n-d) = some L) (k : Nat) (u : Fin n → Fin k → F) :
    ∃ cs : List (Fin k → CW C), cs.length ≤ L ∧ ∀ c,
      (errors u (fun i j => (c j).val i)).length ≤ r → c ∈ cs := by
  obtain ⟨cs, len, cover⟩ := interleavedCover (List.finRange n) (fun x : CW C => x.val)
    u (r := r) (L := L) (List.nodup_finRange n) (pairAgreement C dist) (by simpa using calcBound)
  refine ⟨cs, len, fun x hx => cover x ?_⟩
  rw [List.countP_eq_length_filter]
  exact hx

#assert_std_axioms johnsonCover interleavedCover listDecodable_of_distance interleaved_of_distance

end Dsig.Crypto.Beep
