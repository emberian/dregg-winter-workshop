import Dsig.Crypto.SmallWoodTeam

/-! The degree-test extraction step for an arbitrary subset of openable leaves.
The root fixes the evaluation and mask tables, the response fixes degree-bounded
polynomials R. The set of leaves consistent with R may depend on the seed. -/
namespace Dsig.Crypto.SmallWood
open Dsig.Piop CommRingOps Twist
open Dsig.ConcreteSecurity
set_option autoImplicit false
variable {F : Type}

theorem sublist_mem {xs ys : List F} (sublist : xs.Sublist ys) :
    xs ∈ subsets xs.length ys := by
  induction sublist with
  | slnil => exact List.mem_singleton.mpr rfl
  | @cons xs ys a _ ih =>
    cases xs with
    | nil => exact List.mem_singleton.mpr rfl
    | cons => rw [List.length_cons, subsets]; exact List.mem_append_right _ ih
  | cons_cons a _ ih =>
    rw [List.length_cons, subsets]
    exact List.mem_append_left _ (List.mem_map_of_mem ih)

variable [LawfulField F] [DecidableEq F]

private def nodes (xs : List F) (i : Nat) := xs.getD i zero

omit [DecidableEq F] in
private theorem node_eq (xs : List F) (i : Nat) (lt : i < xs.length) :
    nodes xs i = xs[i] := by simp [nodes, List.getD_eq_getElem?_getD, lt]

omit [DecidableEq F] in
private theorem distinct (xs : List F) (nd : xs.Nodup) (m : Nat) (le : m ≤ xs.length) :
    NodesDistinct (nodes xs) m := by
  intro i j hi hj eq
  rw [node_eq xs i (by omega), node_eq xs j (by omega)] at eq
  exact nd.getElem_inj.mp eq

def Low (d : Nat) (xs : List F) (f : F → F) : Prop :=
  ∃ p : UniPoly F, p.coeffs.length ≤ d+1 ∧ ∀ x ∈ xs, p.eval x = f x

omit [DecidableEq F] in
private theorem represent (xs : List F) (nd : xs.Nodup) (f : F → F) :
    ∃ p : UniPoly F, p.coeffs.length ≤ xs.length ∧ ∀ x ∈ xs, p.eval x = f x := by
  by_cases ne : 0 < xs.length
  · refine ⟨lagrangePoly (nodes xs) (f ∘ nodes xs) xs.length,
      lagrangePoly_length _ _ _ ne, ?_⟩
    intro x hx
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hx
    have h := lagrangePoly_eval_node (nodes xs) (f ∘ nodes xs) xs.length
      (distinct _ nd _ (Nat.le_refl _)) i lt
    simpa only [Function.comp_apply, node_eq xs i lt] using h
  · refine ⟨⟨[]⟩, Nat.zero_le _, ?_⟩
    intro x hx
    exact absurd (List.length_pos_of_mem hx) ne

/-- A failed degree-d interpolation on any number of distinct points
already fails on some d+2 of them. -/
theorem witness_subset (d : Nat) (xs : List F) (nd : xs.Nodup) (f : F → F) (fail : ¬ Low d xs f) :
    ∃ z : List F, z.Sublist xs ∧ z.length = d+2 ∧ ¬ Fits d (nodes z) (f ∘ nodes z) := by
  let base := xs.take (d+1)
  have hs : d+1 ≤ xs.length := by
    apply Classical.byContradiction; intro h
    obtain ⟨p,l,hp⟩ := represent xs nd f
    exact fail ⟨p, by omega, hp⟩
  have len : base.length = d+1 := by simp [base, List.length_take, Nat.min_eq_left hs]
  obtain ⟨p,pl,hp⟩ := represent base nd.take f
  have diff : ∃ x ∈ xs.drop (d+1), p.eval x ≠ f x := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨p, by omega, fun x hx => ?_⟩
    rw [← List.take_append_drop (d+1) xs] at hx
    rcases List.mem_append.mp hx with h | h
    · exact hp x h
    · exact Classical.byContradiction (fun e => no ⟨x,h,e⟩)
  obtain ⟨x,hx,hbad⟩ := diff
  let z := base ++ [x]
  have zs : z.Sublist xs := by
    have h := (List.Sublist.refl base).append (List.singleton_sublist.mpr hx)
    simpa only [base, List.take_append_drop] using h
  have zl : z.length = d+2 := by simp [z, len]
  refine ⟨z,zs,zl,?_⟩
  intro fits
  have hd := distinct z (nd.sublist zs) (d+1) (by omega)
  have agree : ∀ i, i < d+1 → p.eval (nodes z i) = (f ∘ nodes z) i := by
    intro i hi
    have lt : i < base.length := by omega
    have mem : nodes z i ∈ base := by
      rw [node_eq z i (by omega)]
      simp only [z, List.getElem_append_left lt]
      exact List.getElem_mem lt
    exact hp _ mem
  have last : nodes z (d+1) = x := by
    rw [node_eq z _ (by omega)]
    simp [z, List.getElem_append_right (show base.length ≤ d+1 by omega), len]
  have unique := eval_eq_interpAt _ _ _ (by omega) hd p (by omega) agree (nodes z (d+1))
  have eq := LawfulCommRing.eq_of_sub_eq_zero ((residual_zero_iff _ _ _ hd).mpr fits)
  have final := unique.trans eq.symm
  rw [Function.comp_apply, last] at final
  exact hbad final

def ExtractFail (d n h : Nat) (c : Snapshot F) (s : List F) : Prop :=
  ∃ xs : List F, xs.Sublist c.points ∧ xs.Nodup ∧
    (∀ i, i < h → Low d xs (fun x => add (c.masks x i)
      (dot (cells n (c.values x)) (s.drop i)))) ∧
    ∃ j, j < n ∧ ¬ Low d xs (fun x => c.values x j)

theorem extract_bad (d n h : Nat) (c : Snapshot F) (s : List F) :
    ExtractFail d n h c s → bad d n h c s := by
  rintro ⟨xs,subx,nd,ok,j,hj,fail⟩
  obtain ⟨z,zs,zl,no⟩ := witness_subset d xs nd (fun x => c.values x j) fail
  have mem := sublist_mem (zs.trans subx)
  rw [zl] at mem
  refine ⟨z,mem, distinct z (nd.sublist zs) (d+2) (by omega), ⟨j,hj,no⟩, ?_⟩
  intro i hi
  obtain ⟨p,pl,hp⟩ := ok i hi
  refine ⟨p,pl,fun r hr => hp _ (zs.subset ?_)⟩
  change nodes z r ∈ z
  rw [node_eq z r (by omega)]
  exact List.getElem_mem _

theorem extraction_bound (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h : Nat) (c : Snapshot F) :
    hits (tapes S (n-1+h)) (ExtractFail d n h c) ≤
      choose c.points.length (d+2) * S.length^(n-1) :=
  Nat.le_trans (hits_mono _ (extract_bad d n h c)) (degree_bound S nd full d n h c)

#assert_std_axioms witness_subset extract_bad extraction_bound

private theorem sum_le {A : Type} (l : List A) (f g : A → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
theorem team_extraction (cs : List (Snapshot Field16.F)) (cap : cs.length ≤ 22)
    (sizes : ∀ c ∈ cs, c.points.length = 2048)
    (reply : List Field16.F → Job Field16.F) :
    ((tapes Field16.elems 252).map (fun s => hits (tapes Field16.elems 624) (fun t =>
      (∃ c ∈ cs, ExtractFail 63 219 34 c s) ∨ FalseAnswer 219 34 616 9 (reply s) t))).sum * 2^128 ≤
      (tapes Field16.elems 252).length * (tapes Field16.elems 624).length := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (joint_example cs cap sizes reply)
  apply sum_le
  intro s
  apply hits_mono
  intro t ht
  rcases ht with ⟨c,hc,e⟩ | falseAnswer
  · exact Or.inl ⟨c,hc,extract_bad 63 219 34 c s e⟩
  · exact Or.inr falseAnswer

#assert_std_axioms team_extraction
end Dsig.Crypto.SmallWood
