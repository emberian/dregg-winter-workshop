import Dsig.Crypto.SmallWoodDegree

/-!
A helper supplies the evaluations R = M + H P that an ordinary verifier
would compute from already open columns. Bind P,M,R and their order before
drawing a fresh random Hankel matrix B on the column axis. Check
R Bᵀ = M Bᵀ + H (P Bᵀ). One bad row suffices to bound the whole event.
This is a second randomized test with its own error, not part of DECS.
-/
namespace Dsig.Crypto.SmallWood
open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.ConcreteSecurity
set_option autoImplicit false

variable {F : Type} [LawfulField F]

def project (q : Nat) (s : List F) (f : Nat → F) := dot (cells q f) s

theorem project_add (q : Nat) (s : List F) (f g : Nat → F) :
    project q s (fun j => add (f j) (g j)) = add (project q s f) (project q s g) := by
  induction q generalizing f g s with
  | zero => exact (zero_add _).symm
  | succ q ih =>
    cases s with
    | nil => exact (zero_add _).symm
    | cons x s =>
      simp only [project, cells, dot, right_distrib]
      rw [add_add_add_comm (mul (f 0) x) (dot _ s) (mul (g 0) x) (dot _ s)]
      exact congrArg (add _) (ih s (fun j => f (j+1)) (fun j => g (j+1)))

theorem project_scale (q : Nat) (s : List F) (a : F) (f : Nat → F) :
    project q s (fun j => mul a (f j)) = mul a (project q s f) := by
  induction q generalizing f s with
  | zero => exact (mul_zero _).symm
  | succ q ih =>
    cases s with
    | nil => exact (mul_zero _).symm
    | cons x s =>
      simp only [project, cells, dot, mul_assoc, left_distrib]
      exact congrArg (add _) (ih s (fun j => f (j+1)))

theorem project_zero (q : Nat) (s : List F) :
    project q s (fun _ => zero) = zero := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    cases s with
    | nil => rfl
    | cons x s =>
      simp only [project, cells, dot, zero_mul, zero_add]
      exact ih s

theorem project_dot (n q : Nat) (s t : List F) (P : Nat → Nat → F) :
    project q t (fun j => dot (cells n (P j)) s) =
      dot (cells n (fun i => project q t (fun j => P j i))) s := by
  induction n generalizing P s with
  | zero => exact project_zero q t
  | succ n ih =>
    cases s with
    | nil => exact project_zero q t
    | cons x s =>
      simp only [cells, dot]
      simp only [mul_comm _ x, project_add, project_scale, ih s (fun j i => P j (i+1))]

structure Job (K : Type) where
  challenge : List K
  P : Nat → Nat → K
  M : Nat → Nat → K
  R : Nat → Nat → K

-- P, M and R are indexed by column first. The matrix H is common to
-- all columns and B is drawn only after all alleged answers are fixed.
def expected (n : Nat) (job : Job F) (i j : Nat) : F :=
  add (job.M j i) (dot (cells n (job.P j)) (job.challenge.drop i))

def Wrong (n h q : Nat) (job : Job F) : Prop :=
  ∃ i, i < h ∧ ∃ j, j < q ∧ job.R j i ≠ expected n job i j

def Pass (n h q b : Nat) (job : Job F) (seed : List F) : Prop :=
  ∀ i, i < h → ∀ k, k < b →
    let B := project q (seed.drop k)
    B (fun j => job.R j i) = add (B (fun j => job.M j i))
      (dot (cells n (fun a => B (fun j => job.P j a))) (job.challenge.drop i))

theorem pass_iff (n h q b : Nat) (job : Job F) (s : List F) :
    Pass n h q b job s ↔ ∀ i, i < h → ∀ k, k < b →
      project q (s.drop k) (fun j => job.R j i) = project q (s.drop k) (fun j => expected n job i j) := by
  simp only [Pass, expected, project_add, project_dot]

private theorem project_congr (q : Nat) (s : List F) (f g : Nat → F)
    (he : ∀ j, j < q → f j = g j) : project q s f = project q s g := by
  induction q generalizing s f g with
  | zero => rfl
  | succ q ih =>
    cases s with
    | nil => rfl
    | cons x s =>
      simp only [project, cells, dot, he 0 (by omega)]
      exact congrArg (add _) (ih s (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => he _ (by omega)))

theorem honest_pass (n h q b : Nat) (job : Job F) (honest : ¬ Wrong n h q job) (s : List F) :
    Pass n h q b job s := by
  apply (pass_iff ..).mpr
  intro i hi k _
  apply project_congr
  exact fun j hj => Classical.byContradiction (fun ne => honest ⟨i,hi,j,hj,ne⟩)

theorem helper_bound [DecidableEq F] (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (n h q b : Nat) (job : Job F) (bad : Wrong n h q job) :
    hits (tapes S (q-1+b)) (Pass n h q b job) ≤ S.length^(q-1) := by
  classical
  obtain ⟨i,hi,j,hj,ne⟩ := bad
  let err := fun j => sub (job.R j i) (expected n job i j)
  let u := cells q err
  have nz : ∃ x ∈ u, x ≠ zero :=
    ⟨_, cells_mem q err j hj, fun hz => ne (eq_of_sub_eq_zero hz)⟩
  have hf := fiber S nd full u (cells b (fun _ => zero)) nz
  rw [show u.length = q from cells_length _ _, cells_length] at hf
  rw [← hf]
  apply countP_mono
  intro s hs
  have agree := (pass_iff ..).mp (of_decide_eq_true hs)
  apply decide_eq_true
  apply hankel_eq
  intro k hk
  change project q (s.drop k) err = zero
  have hm := project_add q (s.drop k) err (expected n job i)
  simp only [err, sub_add_cancel] at hm
  rw [agree i hi k hk] at hm
  exact add_right_cancel (hm.symm.trans (zero_add _).symm)

/-- An explicit shared entry of the two output vectors. Uniform marginals
do not imply that two independent input columns have independent outputs. -/
theorem correlated (a b c : F) :
    (hankel [one,zero] 2 [a,b,c])[1]? = (hankel [zero,one] 2 [a,b,c])[0]? := by
  simp [hankel, dot, zero_mul, one_mul, add_zero, zero_add]

/-- A fixed sum would miss cancelling errors with certainty. -/
theorem cancellation (x : F) (hx : x ≠ zero) :
    [x,neg x] ≠ [zero,zero] ∧ add x (neg x) = add (zero : F) zero := by
  simp [hx, add_right_neg, zero_add]

#assert_std_axioms project_dot pass_iff honest_pass helper_bound correlated cancellation

omit [LawfulField F] in
private theorem two_draws (a b : List (List F)) (first : List F → Prop)
    (second : List F → List F → Prop) (budget : Nat) (step : ∀ s, hits b (second s) ≤ budget) :
    (a.map (fun s => hits b (fun t => first s ∨ second s t))).sum ≤
      hits a first * b.length + a.length * budget := by
  classical
  induction a with
  | nil => simp [hits]
  | cons s a ih =>
    have single : hits b (fun t => first s ∨ second s t) ≤
        (if first s then b.length else 0) + budget := by
      by_cases hf : first s
      · simp [hf, hits]
      · simpa [hf] using step s
    have cnt : hits (s::a) first = hits a first + (if first s then 1 else 0) := by
      simp [hits, List.countP_cons]
    rw [List.map_cons, List.sum_cons, cnt, Nat.add_mul, List.length_cons, Nat.succ_mul]
    have h := Nat.add_le_add single ih
    by_cases hf : first s <;> simp only [hf, ↓reduceIte, Nat.one_mul, Nat.zero_mul] at h ⊢ <;> omega

def FalseAnswer (n h q b : Nat) (job : Job F) (s : List F) :=
  Wrong n h q job ∧ Pass n h q b job s

/-- The helper can see the first challenge before choosing every entry of
its answer. The packed verifier must pin that answer before the second draw. -/
theorem two_stage [DecidableEq F] (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h N q b : Nat) (cs : List (Snapshot F)) (sizes : ∀ c ∈ cs, c.points.length = N)
    (reply : List F → Job F) :
    ((tapes S (n-1+h)).map (fun s => hits (tapes S (q-1+b)) (fun t =>
      (∃ c ∈ cs, bad d n h c s) ∨ FalseAnswer n h q b (reply s) t))).sum ≤
      cs.length * (choose N (d+2) * S.length^(n-1)) * S.length^(q-1+b) +
      S.length^(n-1+h) * S.length^(q-1) := by
  classical
  have step : ∀ s, hits (tapes S (q-1+b)) (FalseAnswer n h q b (reply s)) ≤ S.length^(q-1) := by
    intro s
    by_cases hw : Wrong n h q (reply s)
    · exact Nat.le_trans (hits_mono _ (fun _ ht => ht.2))
        (helper_bound S nd full n h q b _ hw)
    · simp [FalseAnswer, hw, hits]
  refine Nat.le_trans (two_draws _ _ _ _ _ step) ?_
  rw [tapes_length, tapes_length]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (team_bound S nd full d n h N cs sizes)) (Nat.le_refl _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem joint_budget :
    (22 * choose 2048 65 * 65536^9 + 65536^34) * 2^128 ≤ 65536^34 * 65536^9 ∧
    65536^34 * 65536^8 < (choose 2048 65 * 65536^8 + 65536^34) * 2^128 := by
  rw [choose_eq_div]
  decide +kernel

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
/-- 22 jobs × 28 openings = 616 columns, nine fresh projection rows.
The bound is over both interactive challenges and just these two events. -/
theorem joint_example (cs : List (Snapshot Field16.F)) (cap : cs.length ≤ 22)
    (sizes : ∀ c ∈ cs, c.points.length = 2048)
    (reply : List Field16.F → Job Field16.F) :
    ((tapes Field16.elems 252).map (fun s => hits (tapes Field16.elems 624) (fun t =>
      (∃ c ∈ cs, bad 63 219 34 c s) ∨ FalseAnswer 219 34 616 9 (reply s) t))).sum * 2^128 ≤
      (tapes Field16.elems 252).length * (tapes Field16.elems 624).length := by
  have b := two_stage _ Field16.nodup Field16.full 63 219 34 2048 616 9 cs sizes reply
  rw [Field16.card] at b
  rw [tapes_length, tapes_length, Field16.card]
  refine Nat.le_trans (Nat.mul_le_mul_right (2^128) b) ?_
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)) (Nat.le_refl _))) ?_
  rw [choose_eq_div]
  decide +kernel

/-- An algebraic certificate for the square split in exit_smallwood.py.
A, B, C are the upper-left, common off-diagonal and lower-right blocks.
Subtraction is XOR in the concrete binary field. -/
theorem square_split (A B C x y : F) :
    let m := mul B (add x y)
    add m (mul (sub A B) x) = add (mul A x) (mul B y) ∧
    add m (mul (sub C B) y) = add (mul B x) (mul C y) := by
  simp only [left_distrib, sub_mul]
  constructor
  · rw [add_comm (mul B x), add_assoc, add_sub_cancel_left, add_comm]
  · rw [add_assoc, add_sub_cancel_left]

/-- A response chosen after seeing the projection has no such bound.
For a one-row projection [a,b] this nonzero error is always invisible. -/
theorem late_choice (a b : F) (ha : a ≠ zero) :
    [neg b,a] ≠ [zero,zero] ∧ dot [neg b,a] [a,b] = zero := by
  simp [ha, dot, add_zero, neg_mul, mul_comm b a, add_left_neg]

#assert_std_axioms square_split late_choice
#assert_std_axioms two_stage joint_budget joint_example
end Dsig.Crypto.SmallWood
