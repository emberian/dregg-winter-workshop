import Std

/-!
# Two-query obstruction to pruning with one static center per row

Use Lean 4.37.0-rc2. The scalar inequalities below hold in any linearly
ordered field. Euclidean norm identities and Cauchy bounds are hypotheses.
No numerical row or floating-point bound is certified here.
-/
namespace ClusterPacking

open Lean.Grind Std

variable {F : Type} [Field F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F]

/-- nx, ny, nxy are norms of x,y,x+y. The two upper sphere tests bound
the product of query norm and row-center distance d by the slack plus
the inner product of the query with w−c. A larger radius also suffices.
The last hypothesis is Cauchy applied once to x+y. -/
theorem two_queries {nx ny nxy d sx sy dx dy : F}
    (x : nx*d ≤ sx + dx) (y : ny*d ≤ sy + dy) (both : dx + dy ≤ nxy*d) :
    (nx + ny - nxy)*d ≤ sx + sy := by
  grind

/-- Scaling each row by its own nonzero norm normalizes the row to unit
length and preserves the previous inequalities if d, both slacks, and
both offset inner products are divided by that norm too. -/
theorem near {D d s : F} (pos : 0 < D) (dist : 0 ≤ d)
    (sphere : D*d ≤ s) (selected : 8*s < 5*D) :
    64*d*d < 25 := by
  have close : 8*d < 5 := by
    apply Classical.byContradiction
    intro h
    have t := OrderedRing.mul_nonneg (show 0 ≤ D by grind) (show 0 ≤ 8*d-5 by grind)
    grind
  have prod := OrderedRing.mul_pos (show 0 < 5-8*d by grind) (show 0 < 5+8*d by grind)
  grind

/-- r = ‖c‖/‖w‖, a is the cosine of the angle between the row and center.
For c=0 take a=0. The distance hypothesis itself excludes this case. -/
theorem cap {r a : F} (hr : 0 ≤ r) (close : 64*(1+r*r-2*r*a)<25) :
    0 < a ∧ 39 < 64*a*a := by
  have s := OrderedRing.sq_nonneg (a:=r-a)
  have q := OrderedRing.sq_nonneg (a:=r)
  have u : 0 < r*a := by grind
  have t := OrderedRing.mul_pos_iff.mp u
  grind

private theorem lower {a b z : F} (ha : 0<a) (hb : a ≤ b)
    (h : 39 < 64*a*a) (c : (a+b)*(a+b) ≤ 2+2*z) : 7<32*z := by
  have p := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+3*a by grind)
  grind

/-- Common center implies pair cosine strictly greater than 7/32.
Cauchy here is for the sum of the two unit rows and the unit center. -/
theorem common_center {r t a b z : F}
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (u : 64*(1+r*r-2*r*a)<25) (v : 64*(1+t*t-2*t*b)<25)
    (cauchy : (a+b)*(a+b) ≤ 2+2*z) : 7 < 32*z := by
  have pa := cap hr u
  have pb := cap ht v
  by_cases le : a ≤ b
  · exact lower pa.1 le pa.2 cauchy
  · exact lower pb.1 (show b ≤ a by grind) pb.2 (by grind)

/-- Per-row data relative to the row's own assigned center. All distances,
slacks and offset inner products are divided by the row norm. -/
structure Row (F : Type) where
  d : F
  r : F
  a : F
  sx : F
  sy : F
  dx : F
  dy : F

def Witness (nx ny nxy : F) (u : Row F) : Prop :=
  0 ≤ u.d ∧ 0 ≤ u.r ∧ u.d*u.d = 1 + u.r*u.r - 2*u.r*u.a ∧
  nx*u.d ≤ u.sx + u.dx ∧ ny*u.d ≤ u.sy + u.dy ∧
  u.dx + u.dy ≤ nxy*u.d ∧ 8*(u.sx+u.sy) < 5*(nx+ny-nxy)

private theorem Witness.close {nx ny nxy : F} {u : Row F}
    (h : Witness nx ny nxy u) (gap : 0 < nx+ny-nxy) :
    64*(1+u.r*u.r-2*u.r*u.a) < 25 := by
  obtain ⟨hd,_,eq,hx,hy,cs,small⟩ := h
  have h := near gap hd (two_queries hx hy cs) small
  rw [← eq]
  grind

/-- For n selected rows with pair cosine at most 7/32, at most m may
pass both sphere-pruning tests when assigned to m fixed centers. Hence
across the two queries at least n−m row/query pairs cannot be pruned by
these tests. This is not a lower bound for other pruning mechanisms. -/
theorem packing {n m : Nat} {nx ny nxy : F} (gap : 0 < nx+ny-nxy)
    (row : Fin n → Row F) (center : Fin n → Fin m) (pair : Fin n → Fin n → F)
    (both : Fin n → Bool)
    (valid : ∀ i, both i = true → Witness nx ny nxy (row i))
    (cauchy : ∀ i j, center i = center j →
        ((row i).a + (row j).a)*((row i).a + (row j).a) ≤ 2 + 2*pair i j)
    (apart : ∀ i j, i ≠ j → 32*pair i j ≤ 7) :
    ((List.finRange n).filter both).length ≤ m := by
  let picked := (List.finRange n).filter both
  have inj : ∀ i ∈ picked, ∀ j ∈ picked, i ≠ j → center i ≠ center j := by
    intro i hi j hj diff same
    have u := valid i (List.mem_filter.mp hi).2
    have v := valid j (List.mem_filter.mp hj).2
    have gt := common_center u.2.1 v.2.1 (u.close gap) (v.close gap) (cauchy i j same)
    have le := apart i j diff
    grind
  have distinct : (picked.map center).Nodup := by
    apply List.pairwise_map.mpr
    have nd : picked.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
    exact List.Pairwise.imp_of_mem (fun hi hj ne => inj _ hi _ hj ne) nd
  have bound := distinct.length_le_of_subset (l₂ := List.finRange m)
    (fun {_} _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using bound

/-- Count the two sets of failed tests. Feed `packing` the predicate
`fun i => x i && y i` to establish the premise. -/
theorem worst_query {n m : Nat} (x y : Fin n → Bool)
    (bound : ((List.finRange n).filter (fun i => x i && y i)).length ≤ m) :
    (n-m+1)/2 ≤ max ((List.finRange n).filter (fun i => !(x i))).length
                    ((List.finRange n).filter (fun i => !(y i))).length := by
  have total (l : List (Fin n)) :
      l.length ≤ (l.filter (fun i => x i && y i)).length +
        (l.filter (fun i => !(x i))).length + (l.filter (fun i => !(y i))).length := by
    induction l with
    | nil => simp
    | cons a tail ih =>
      cases hx : x a <;> cases hy : y a <;>
        simp only [List.filter_cons, hx, hy, Bool.true_and, Bool.false_and,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have h := total (List.finRange n)
  rw [List.length_finRange] at h
  omega

theorem example_6554 (x y : Fin 6554 → Bool)
    (bound : ((List.finRange 6554).filter (fun i => x i && y i)).length ≤ 1024) :
    2765 ≤ max ((List.finRange 6554).filter (fun i => !(x i))).length
               ((List.finRange 6554).filter (fun i => !(y i))).length :=
  worst_query x y bound

#print axioms two_queries
#print axioms near
#print axioms common_center
#print axioms packing
#print axioms worst_query
#print axioms example_6554

end ClusterPacking
