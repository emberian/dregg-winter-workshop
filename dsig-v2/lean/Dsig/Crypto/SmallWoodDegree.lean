import Dsig.Crypto.SmallWoodField
import Dsig.Crypto.SmallWoodHankel
import Dsig.Piop.TwistNodes

/-! Reduction of a false degree claim to one Hankel fiber. The functions P,M
are arbitrary evaluation tables fixed before the challenge. A prover may
choose the offending subset and the response polynomial after seeing it.
This layer starts after extracting fixed leaves from the root. -/
namespace Dsig.Crypto.SmallWood
open Dsig.Piop CommRingOps LawfulCommRing Twist
open Dsig.ConcreteSecurity
set_option autoImplicit false

variable {F : Type}

def subsets : Nat → List F → List (List F)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => ((subsets k xs).map (x :: ·)) ++ subsets (k+1) xs

theorem num_subsets (k : Nat) (xs : List F) :
    (subsets k xs).length = choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [subsets, List.length_append, List.length_map, ih, List.length_cons, choose]

def cells : Nat → (Nat → F) → List F
  | 0, _ => []
  | n+1, v => v 0 :: cells n (fun j => v (j+1))

@[simp] theorem cells_length (n : Nat) (f : Nat → F) : (cells n f).length = n := by
  induction n generalizing f <;> simp_all [cells]

theorem cells_mem (n : Nat) (f : Nat → F) (i : Nat) (hi : i < n) : f i ∈ cells n f := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih (fun j => f (j+1)) i (by omega))

variable [LawfulField F]

/-- Through d+1 values, predict the last one. The residual is a nonzero
multiple of the degree-(d+1) coefficient when the nodes are distinct. -/
def residual (d : Nat) (node f : Nat → F) :=
  sub (f (d+1)) (interpAt node f (d+1) (node (d+1)))

def Fits (d : Nat) (node f : Nat → F) : Prop :=
  ∃ p : UniPoly F, p.coeffs.length ≤ d+1 ∧ ∀ i, i < d+2 → p.eval (node i) = f i

theorem residual_zero_iff [DecidableEq F] (d : Nat) (node f : Nat → F)
    (hd : NodesDistinct node (d+1)) :
    residual d node f = zero ↔ Fits d node f := by
  rw [residual, LawfulIntegralDomain.sub_eq_zero_iff]
  constructor
  · intro eq
    refine ⟨lagrangePoly node f (d+1), lagrangePoly_length _ _ _ (by omega), ?_⟩
    intro i hi
    by_cases lt : i < d+1
    · exact lagrangePoly_eval_node _ _ _ hd _ lt
    · rw [show i = d+1 by omega, lagrangePoly_eval, eq]
  · rintro ⟨p, hp, hv⟩
    exact (hv (d+1) (by omega)).symm.trans
      (eval_eq_interpAt node f (d+1) (by omega) hd p hp (fun i hi => hv i (by omega)) _)

private theorem sum_add (f g : Nat → F) (n : Nat) :
    sumTo (fun i => add (f i) (g i)) n = add (sumTo f n) (sumTo g n) := by
  induction n with
  | zero => simp [sumTo, zero_add]
  | succ n ih => simp only [sumTo, ih, add_add_add_comm (sumTo f n) (sumTo g n) (f n) (g n)]

private theorem sum_scale (f : Nat → F) (a : F) (n : Nat) :
    sumTo (fun i => mul a (f i)) n = mul a (sumTo f n) := by
  induction n with
  | zero => simp [sumTo, mul_zero]
  | succ n ih => simp only [sumTo, ih, left_distrib]

theorem residual_add (d : Nat) (node f g : Nat → F) :
    residual d node (fun i => add (f i) (g i)) = add (residual d node f) (residual d node g) := by
  simp only [residual, interpAt, right_distrib, sum_add, add_sub_sub_comm]

theorem residual_scale (d : Nat) (node f : Nat → F) (a : F) :
    residual d node (fun i => mul a (f i)) = mul a (residual d node f) := by
  simp only [residual, interpAt, mul_assoc, sum_scale, mul_sub]

private theorem residual_zero (d : Nat) (node : Nat → F) :
    residual d node (fun _ => zero) = zero := by
  simp only [residual, interpAt, zero_mul, sumTo_eq_zero _ (fun _ _ => rfl), sub_self]

/-- Commuting interpolation with the challenge map is what lets the
fixed-vector counting lemma apply to evaluation tables. -/
theorem residual_dot (d n : Nat) (node : Nat → F) (P : Nat → Nat → F) (s : List F) :
    residual d node (fun i => dot (cells n (P i)) s) =
      dot (cells n (fun j => residual d node (fun i => P i j))) s := by
  induction n generalizing P s with
  | zero => exact residual_zero d node
  | succ n ih =>
    cases s with
    | nil => exact residual_zero d node
    | cons x s =>
      simp only [cells, dot]
      simp only [mul_comm _ x, residual_add, residual_scale, ih (fun i j => P i (j+1)) s]

theorem hankel_eq (u : List F) (h : Nat) (s : List F) (y : Nat → F)
    (eq : ∀ i, i < h → dot u (s.drop i) = y i) : hankel u h s = cells h y := by
  induction h generalizing s y with
  | zero => rfl
  | succ h ih =>
    rw [hankel, cells, show dot u s = y 0 from eq 0 (by omega)]
    apply congrArg (List.cons (y 0))
    apply ih
    intro i hi
    have := eq (i+1) (by omega)
    cases s <;> simpa using this

/-- Failure on the selected d+2 distinct nodes. P has a column that cannot
fit degree d, yet every masked response column M + H P fits degree d. -/
def Miss (d n h : Nat) (node : Nat → F) (P M : Nat → Nat → F) (s : List F) : Prop :=
  NodesDistinct node (d+2) ∧
  (∃ j, j < n ∧ ¬ Fits d node (fun i => P i j)) ∧
  ∀ r, r < h → Fits d node (fun i => add (M i r) (dot (cells n (P i)) (s.drop r)))

open scoped Classical in
noncomputable def hits (l : List (List F)) (p : List F → Prop) : Nat :=
  l.countP (fun t => decide (p t))

omit [LawfulField F] in
theorem hits_mono (l : List (List F)) {p q : List F → Prop} (hp : ∀ t, p t → q t) :
    hits l p ≤ hits l q := by
  classical
  exact countP_mono fun t ht => decide_eq_true (hp t (of_decide_eq_true ht))

variable [DecidableEq F]

theorem one_subset (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h : Nat) (node : Nat → F) (P M : Nat → Nat → F) :
    hits (tapes S (n-1+h)) (Miss d n h node P M) ≤ S.length^(n-1) := by
  classical
  let u := cells n (fun j => residual d node (fun i => P i j))
  let y := fun r => neg (residual d node (fun i => M i r))
  by_cases hn : ∃ t, Miss d n h node P M t
  · obtain ⟨t, hd, ⟨j,hj,bad⟩, _⟩ := hn
    have hd' : NodesDistinct node (d+1) := fun i k hi hk => hd i k (by omega) (by omega)
    have nz : ∃ a ∈ u, a ≠ zero := ⟨_, cells_mem n _ j hj,
      fun eq => bad ((residual_zero_iff _ _ _ hd').mp eq)⟩
    have hf := fiber S nd full u (cells h y) nz
    rw [show u.length = n from cells_length _ _, cells_length] at hf
    rw [← hf]
    apply countP_mono
    intro s hs
    obtain ⟨_,_,ok⟩ := of_decide_eq_true hs
    apply decide_eq_true
    apply hankel_eq
    intro r hr
    have h0 := (residual_zero_iff _ _ _ hd').mpr (ok r hr)
    rw [residual_add, residual_dot] at h0
    apply add_left_cancel (a := residual d node (fun i => M i r))
    exact h0.trans (add_right_neg _).symm
  · have hz : hits (tapes S (n-1+h)) (Miss d n h node P M) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun s _ hs => hn ⟨s, of_decide_eq_true hs⟩
    rw [hz]; exact Nat.zero_le _

omit [LawfulField F] [DecidableEq F] in
theorem union_hits {A : Type} (l : List (List F)) (events : List A)
    (p : A → List F → Prop) (bound : Nat) (he : ∀ e ∈ events, hits l (p e) ≤ bound) :
    hits l (fun t => ∃ e ∈ events, p e t) ≤ events.length * bound := by
  classical
  induction events with
  | nil => simp [hits]
  | cons e es ih =>
    have hu := countP_or_le l (fun s => decide (p e s))
      (fun s => @decide (∃ a ∈ es, p a s) (Classical.propDecidable _))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (es.length * bound)]
    refine Nat.le_trans ?_ (Nat.le_trans hu (Nat.add_le_add (he e List.mem_cons_self)
      (ih (fun a ha => he a (List.mem_cons_of_mem _ ha)))))
    apply countP_mono
    intro t ht
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    obtain ⟨a,ha,ha'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ht
    rcases List.mem_cons.mp ha with h | h
    · exact Or.inl (h ▸ ha')
    · exact Or.inr ⟨a,h,ha'⟩

/-- A table before the matrix is sampled. Rows are indexed by domain point. -/
structure Snapshot (K : Type) where
  points : List K
  values : K → Nat → K
  masks : K → Nat → K

def bad (d n h : Nat) (c : Snapshot F) (s : List F) : Prop :=
  ∃ z ∈ subsets (d+2) c.points,
    let node := fun i => z.getD i zero
    Miss d n h node (c.values ∘ node) (c.masks ∘ node) s

/-- Count over the entire challenge space. The existential choice of subset
and response polynomials is inside the event, so it may depend on s. -/
theorem degree_bound (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h : Nat) (c : Snapshot F) :
    hits (tapes S (n-1+h)) (bad d n h c) ≤
      choose c.points.length (d+2) * S.length^(n-1) := by
  rw [← num_subsets]
  unfold bad
  apply union_hits
  exact fun z _ => one_subset S nd full d n h _ _ _

/-- Even where participants deliberately use the same matrix and choose
which participant to open after seeing it, count each failure separately.
All of the snapshots must be fixed before the fresh seed. -/
theorem team_bound (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h N : Nat) (cs : List (Snapshot F)) (sizes : ∀ c ∈ cs, c.points.length = N) :
    hits (tapes S (n-1+h)) (fun s => ∃ c ∈ cs, bad d n h c s) ≤
      cs.length * (choose N (d+2) * S.length^(n-1)) := by
  apply union_hits
  intro c hc
  rw [← sizes c hc]
  exact degree_bound S nd full d n h c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem budget : choose 2048 65 * 2^128 ≤ 65536^34 ∧
    65536^33 < choose 2048 65 * 2^128 := by
  rw [choose_eq_div]
  decide +kernel

set_option maxRecDepth 4096
theorem example_bound (c : Snapshot Field16.F) (size : c.points.length = 2048) :
    hits (tapes Field16.elems 252) (bad 63 219 34 c) * 2^128 ≤
      (tapes Field16.elems 252).length := by
  have b := degree_bound _ Field16.nodup Field16.full 63 219 34 c
  rw [size, Field16.card] at b
  rw [tapes_length, Field16.card]
  refine Nat.le_trans (Nat.mul_le_mul_right (2^128) b) ?_
  rw [Nat.mul_comm (choose 2048 65) (65536^218), Nat.mul_assoc]
  rw [show (252 : Nat) = 218+34 from rfl, Nat.pow_add 65536 218 34]
  exact Nat.mul_le_mul_left (65536^218) budget.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem team_budget : 22 * (choose 2048 65 * 2^128) ≤ 65536^34 ∧
    65536^34 < 23 * (choose 2048 65 * 2^128) := by
  rw [choose_eq_div]
  decide +kernel

theorem team_example (cs : List (Snapshot Field16.F)) (cap : cs.length ≤ 22)
    (size : ∀ c ∈ cs, c.points.length = 2048) :
    hits (tapes Field16.elems 252) (fun s => ∃ c ∈ cs, bad 63 219 34 c s) * 2^128 ≤
      (tapes Field16.elems 252).length := by
  have b := team_bound _ Field16.nodup Field16.full 63 219 34 2048 cs size
  rw [Field16.card] at b
  rw [tapes_length, Field16.card]
  refine Nat.le_trans (Nat.mul_le_mul_right (2^128) b) ?_
  rw [Nat.mul_comm (choose 2048 65) (65536^218), ← Nat.mul_assoc, Nat.mul_comm cs.length, Nat.mul_assoc,
      Nat.mul_assoc, show (252 : Nat) = 218+34 from rfl, Nat.pow_add 65536 218 34]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ cap) team_budget.1)

#assert_std_axioms team_budget team_example
#assert_std_axioms residual_zero_iff residual_dot one_subset degree_bound team_bound budget example_bound
end Dsig.Crypto.SmallWood
