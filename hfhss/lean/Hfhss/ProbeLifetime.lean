import Hfhss.BonsaiComposition
import Dsig.Tactics.StdAxioms

/-!
# Lifetime of a private right-probe tuple

Fix all tapes except the verifier's single uniform tuple. A state contains the
entire public history and the current committed request. Only the verdict bit
can influence the next state via the verifier. The error event stops at the
first false acceptance. No independence between requests is assumed.
-/

namespace Hfhss.ProbeLifetime
open Hfhss.DarkPouw Hfhss.BonsaiReadout Hfhss.BonsaiComposition

abbrev Coins (p v t : Nat) := Fin t → Fin v → Fin p

variable {p v t : Nat} {State : Type}

/-- A union bound for two events on the *same* ordered tuple. -/
theorem count_union (a b c : Coins p v t → Bool)
    (sub : ∀ r, a r = true → b r = true ∨ c r = true) :
    tupleCount p v t a ≤ tupleCount p v t b + tupleCount p v t c := by
  have vec (n : Nat) (f g h : (Fin n → Fin p) → Nat) (le : ∀ x, f x ≤ g x + h x) :
      vecSum p n f ≤ vecSum p n g + vecSum p n h := by
    induction n with
    | zero => exact le _
    | succ n ih =>
      simp only [vecSum]
      rw [← natSum_add]
      exact natSum_le _ _ _ (fun _ => ih _ _ _ (fun _ => le _))
  induction t with
  | zero =>
    simp only [tupleCount, tupleSum]
    split
    · rename_i ha
      rcases sub _ ha with hb | hc <;> simp [*]
    · exact Nat.zero_le _
  | succ t ih =>
    unfold tupleCount
    simp only [tupleSum]
    apply vec
    intro x
    exact ih (fun r => a (vcons x r)) (fun r => b (vcons x r))
      (fun r => c (vcons x r)) (fun r => sub _)

theorem count_empty : tupleCount p v t (fun _ => false) = 0 := by
  have h := tupleSum_const_mul p v t (fun _ => 0) 0
  simpa [tupleCount] using h

structure Session (State : Type) (p v t : Nat) where
  valid : State → Prop
  verify : State → Coins p v t → Bool
  next : State → Bool → Option State
  sound : ∀ s, ¬valid s → tupleCount p v t (verify s) * p^t ≤ p^(v*t)

namespace Session
variable (G : Session State p v t)
open scoped Classical

/-- A wrong claim accepted at least once before the horizon or termination. -/
noncomputable def win : Nat → Option State → Coins p v t → Bool
  | 0, _, _ | _+1, none, _ => false
  | q+1, some s, r =>
    if G.verify s r then
      if G.valid s then win q (G.next s true) r else true
    else win q (G.next s false) r

/-- Follow the reference verdicts and collect only false claims along this
single path. The list is independent of the probe tuple. -/
noncomputable def suspects : Nat → Option State → List State
  | 0, _ | _+1, none => []
  | q+1, some s =>
    if G.valid s then suspects q (G.next s true)
    else s :: suspects q (G.next s false)

/-- A true request cannot steer later probes through a selective rejection.
Perfect completeness suffices. Retiring on rejection also suffices. -/
def Stable : Prop :=
  ∀ s, G.valid s → (∀ r, G.verify s r = true) ∨ G.next s false = none

theorem coupled (stable : G.Stable) (q : Nat) (start : Option State) (r : Coins p v t)
    (won : G.win q start r = true) :
    ∃ s ∈ G.suspects q start, ¬G.valid s ∧ G.verify s r = true := by
  induction q generalizing start with
  | zero => simp [win] at won
  | succ q ih =>
    cases start with
    | none => simp [win] at won
    | some s =>
      rw [win] at won
      rw [suspects]
      by_cases h : G.valid s
      · simp only [h, ↓reduceIte] at won ⊢
        split at won
        · exact ih _ won
        · rename_i rejected
          rcases stable s h with full | stop
          · exact False.elim (rejected (full r))
          · rw [stop] at won
            cases q <;> simp [win] at won
      · simp only [h, ↓reduceIte] at won ⊢
        split at won
        · exact ⟨s, List.mem_cons_self, h, by assumption⟩
        · obtain ⟨a, ha, rest⟩ := ih _ won
          exact ⟨a, List.mem_cons_of_mem _ ha, rest⟩

private theorem cover (xs : List State) (event : Coins p v t → Bool)
    (sub : ∀ r, event r = true → ∃ s ∈ xs, ¬G.valid s ∧ G.verify s r = true) :
    tupleCount p v t event * p^t ≤ xs.length * p^(v*t) := by
  induction xs generalizing event with
  | nil =>
    have eq : event = fun _ => false := by
      funext r
      cases e : event r with
      | false => rfl
      | true => simpa using sub r e
    rw [eq, count_empty]
    simp
  | cons s xs ih =>
    let tail := fun r => decide (∃ a ∈ xs, ¬G.valid a ∧ G.verify a r = true)
    have rem := ih tail (fun r hr => of_decide_eq_true hr)
    let head := if G.valid s then (fun _ => false) else G.verify s
    have one : tupleCount p v t head * p^t ≤ p^(v*t) := by
      unfold head
      split
      · rw [count_empty, Nat.zero_mul]; exact Nat.zero_le _
      · exact G.sound s (by assumption)
    have le := count_union event head tail (by
      intro r hr
      obtain ⟨a, ha, wrong, pass⟩ := sub r hr
      rcases List.mem_cons.mp ha with eq | mem
      · subst a; exact Or.inl (by simp [head, wrong, pass])
      · exact Or.inr (decide_eq_true ⟨a, mem, wrong, pass⟩))
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    rw [Nat.add_mul, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * p^(v*t))]
    exact Nat.add_le_add one rem

theorem lifetime (stable : G.Stable) (q : Nat) (start : Option State) :
    tupleCount p v t (G.win q start) * p^t ≤
      (G.suspects q start).length * p^(v*t) :=
  G.cover _ _ (G.coupled stable q start)

/-- Retries charged only for the false requests on the reference path. -/
theorem retries (stable : G.Stable) (q : Nat) (start : Option State) :
    tupleCount p v t (G.win q start) * p^t ≤ q * p^(v*t) := by
  apply Nat.le_trans (G.lifetime stable q start)
  apply Nat.mul_le_mul_right
  induction q generalizing start with
  | zero => simp [suspects]
  | succ q ih =>
    cases start with
    | none => simp [suspects]
    | some s =>
      rw [suspects]
      split
      · exact Nat.le_succ_of_le (ih _)
      · exact Nat.succ_le_succ (ih _)

/-- Retire the tuple after the first rejection. At most one false request
occurs on the reference path, even with selective aborts on true requests. -/
theorem retire (stop : ∀ s, G.next s false = none) (q : Nat) (start : Option State) :
    tupleCount p v t (G.win q start) * p^t ≤ p^(v*t) := by
  apply Nat.le_trans (G.lifetime (fun s _ => Or.inr (stop s)) q start)
  suffices h : (G.suspects q start).length ≤ 1 from
    Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq (Nat.one_mul _))
  induction q generalizing start with
  | zero => simp [suspects]
  | succ q ih =>
    cases start with
    | none => simp [suspects]
    | some s =>
      rw [suspects]
      split
      · exact ih _
      · rw [stop]; cases q <;> simp [suspects]

end Session

section Matrix
variable [NeZero p] {m k : Nat}

omit [NeZero p] in
theorem probes_true (f : (Fin v → Fin p) → Bool) (h : ∀ x, f x = true)
    (r : Coins p v t) : allProbes f t r = true := by
  induction t with
  | zero => rfl
  | succ t ih => rw [allProbes, h, ih]; rfl

theorem honest_product (X : DarkPouw.Mat (Fin p) m k) (W : DarkPouw.Mat (Fin p) k v)
    (r : Coins p v t) : allProbes (freivaldsAccept X W (X * W)) t r = true := by
  apply probes_true
  intro x
  have allRows (n : Nat) (f : Fin n → Bool) (h : ∀ i, f i = true) : allFin n f = true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [allFin, h, ih _ (fun _ => h _)]; rfl
  exact allRows m _ (fun i => decide_eq_true (matVec_assoc X W x i).symm)

variable (hp : IsPrime p) (W : DarkPouw.Mat (Fin p) k v)
  (X : State → DarkPouw.Mat (Fin p) m k) (Y : State → DarkPouw.Mat (Fin p) m v)
  (next : State → Bool → Option State)

/-- The same public W, the same secret tuple and the same cached W r at
each step. The projections check every returned row separately. -/
def matrices (t : Nat) (primeP : IsPrime p) : Session State p v t where
  valid s := Y s = X s * W
  verify s := allProbes (freivaldsAccept (X s) W (Y s)) t
  next := next
  sound s wrong := by
    apply tupleCount_allProbes_le
    apply freivalds_count_mul_le primeP
    exact Classical.byContradiction (fun h => wrong (mat_ext fun i j =>
      Classical.byContradiction (fun ne => h ⟨i,j,ne⟩)))

theorem matrix_retire (stop : ∀ s, next s false = none) (q : Nat) (start : Option State) :
    tupleCount p v t ((matrices W X Y next t hp).win q start) * p^t ≤ p^(v*t) :=
  Session.retire _ stop q start

theorem matrix_retries (q : Nat) (start : Option State) :
    tupleCount p v t ((matrices W X Y next t hp).win q start) * p^t ≤ q * p^(v*t) := by
  apply Session.retries
  intro s h
  left
  change Y s = X s * W at h
  change ∀ r, allProbes (freivaldsAccept (X s) W (Y s)) t r = true
  rw [h]
  exact honest_product _ _

end Matrix

section Model
open Hfhss.BonsaiTrace
variable {S : Type} {n m k u d : Nat}

/-- Each request can carry a different prompt, causal network and reference
answer. Fixed public weights are the special case that enables caching. -/
structure Request (S : Type) (n m k u d v : Nat) where
  network : Network S n m k u d v
  ref : Tokens m v
  causal : Causal (plan network)
  honest : Exact (plan network) (pins n ref)
  claim : Claim S n m u v

variable (job : State → Request S n m k u d v) (accept : State → Probes v → Bool)
  (checked : ∀ s r, accept s r = true → Pass (job s).network (job s).claim r)

/-- Whole-model verdicts need only imply Pass. Even a challenge-dependent
refusal on a faithful trace is safe here because every refusal is terminal. -/
def bonsai (ok : ∀ s r, accept s r = true → Pass (job s).network (job s).claim r)
    (advance : State → Option State) : Session State P v 5 where
  valid s := Faithful (job s).network (job s).claim (job s).ref
  verify := accept
  next s bit := if bit then advance s else none
  sound s := whole _ _ _ (job s).causal (job s).honest (accept s) (ok s)

theorem whole_retire (advance : State → Option State) (q : Nat) (start : Option State) :
    tupleCount P v 5 ((bonsai job accept checked advance).win q start) * P^5 ≤ Space v :=
  Session.retire _ (fun _ => rfl) q start

end Model

/-- Maximum number of charged false attempts allowed by the M31 bound at
two target error levels. Powers of two rounded up would overstate both. -/
theorem m31_budget (q : Nat) :
    (q * 2^128 ≤ P^5 ↔ q ≤ 134217727) ∧ (q * 2^148 ≤ P^5 ↔ q ≤ 127) := by
  unfold P
  omega

section Disclosure
open Lean.Grind

/-- A diagnostic that omits one coordinate of each projected identity row. -/
def partialView (b : Probes (v+1)) : Probes v :=
  fun i => vtail (DarkPouw.matVec (matOne (v+1)) (b i))

theorem identity_view (b : Probes (v+1)) (i : Fin 5) :
    partialView b i = vtail (b i) := by
  have hid (j : Fin (v+1)) : DarkPouw.matVec (matOne (v+1)) (b i) j = b i j := by
    unfold DarkPouw.matVec matOne
    rw [ringSum_single _ _ j (fun l h => by
      rw [ite_eq_right (Ne.symm h)]; exact Semiring.zero_mul _)]
    rw [ite_eq_left rfl, Semiring.one_mul]
  exact congrArg vtail (funext hid)

/-- On a successful honest identity job, revealing only the tail of each
cached projection suffices for a false second product with the SAME W.
The answer function sees only that partial view. This is an information
theoretic existence statement, with no runtime claim. -/
theorem partial_feedback (width : 155 < v) :
    let W : DarkPouw.Mat F (v+1) (v+1) := matOne (v+1)
    let X : DarkPouw.Mat F 1 (v+1) := fun _ _ => 0
    ∃ reply : Probes v → DarkPouw.Mat F 1 (v+1), ∀ b : Probes (v+1),
      allProbes (freivaldsAccept W W (W * W)) 5 b = true ∧
      reply (partialView b) ≠ X * W ∧
      allProbes (freivaldsAccept X W (reply (partialView b))) 5 b = true := by
  intro W X
  let row := fun c : Probes v => Classical.choose (exposed c width)
  let reply := fun c : Probes v => (fun _ => vcons 0 (row c 0) : DarkPouw.Mat F 1 (v+1))
  refine ⟨reply, fun b => ⟨honest_product W W b, ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := (Classical.choose_spec (exposed (partialView b) width)).1
    intro eq
    rw [show X * W = X from mat_mul_one X] at eq
    exact hj (show reply (partialView b) 0 j.succ = X 0 j.succ by rw [eq])
  · have ok (i : Fin 5) :
        freivaldsAccept X W (reply (partialView b)) (b i) = true := by
      have hit : DarkPouw.matVec (row (partialView b)) (partialView b i) 0 = 0 :=
        (Classical.choose_spec (exposed (partialView b) width)).2 i
      rw [identity_view] at hit
      have lhs : DarkPouw.matVec (reply (partialView b)) (b i) 0 = 0 := by
        unfold DarkPouw.matVec
        rw [ringSum_succ]
        change 0 * b i 0 + DarkPouw.matVec (row (partialView b)) (vtail (b i)) 0 = 0
        rw [Semiring.zero_mul, sr_zero_add, hit]
      have rhs : DarkPouw.matVec X (DarkPouw.matVec W (b i)) 0 = 0 := by
        simp only [DarkPouw.matVec, X, Semiring.zero_mul, ringSum_zero]
      change (decide (DarkPouw.matVec (reply (partialView b)) (b i) 0 =
        DarkPouw.matVec X (DarkPouw.matVec W (b i)) 0) && true) = true
      rw [lhs, rhs]; simp
    simp only [allProbes, vtail, ok, Bool.and_self]

end Disclosure

#assert_std_axioms Session.coupled Session.lifetime Session.retries Session.retire
  matrix_retire matrix_retries whole_retire m31_budget partial_feedback

end Hfhss.ProbeLifetime
