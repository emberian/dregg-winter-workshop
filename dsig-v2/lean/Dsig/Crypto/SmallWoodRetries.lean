import Dsig.Crypto.SmallWoodExtract

/-!
Adaptive repeats of the two interactive draws. Count every attempted
snapshot, even if the prover abandons the attempt upon seeing the first
draw. Unused draws may be sampled and ignored. No random oracle is modeled.
-/
namespace Dsig.Crypto.SmallWood.Retry
open Dsig.Piop Dsig.ConcreteSecurity
set_option autoImplicit false

variable {A X F : Type}

/-- Independent draws, enumerated in play order (first draw outermost). -/
def runs (space : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => space.flatMap fun a => (runs space k).map (a :: ·)

theorem runs_length (space : List A) (k : Nat) :
    (runs space k).length = space.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runs, Nat.pow_succ, ← ih]
    generalize runs space k = rest
    clear ih
    induction space with
    | nil => simp
    | cons a l ih' => rw [List.flatMap_cons, List.length_append, List.length_map, ih', List.length_cons, Nat.mul_succ, Nat.add_comm]

def ever (event : X → A → Prop) (step : X → A → X) : X → List A → Prop
  | _, [] => False
  | x, a :: rest => event x a ∨ ever event step (step x a) rest

open scoped Classical in
private theorem branch (space : List A) (rest : List (List A)) (event : A → Prop)
    (later : A → List A → Prop) (success : List A → Prop)
    (cons : ∀ a r, success (a :: r) = (event a ∨ later a r)) (den bound : Nat)
    (ih : ∀ a, hits rest (later a) * den ≤ bound) :
    hits (space.flatMap fun a => rest.map (a :: ·))
      success * den ≤
      space.countP (fun a => decide (event a)) * (rest.length * den) + space.length * bound := by
  induction space with
  | nil => simp [hits]
  | cons a l h =>
    unfold hits at *
    rw [List.flatMap_cons, List.countP_append, List.countP_map, Nat.add_mul,
      List.countP_cons, Nat.add_mul, List.length_cons, Nat.succ_mul]
    have ha := ih a
    by_cases e : event a <;>
      simp only [Function.comp_def, cons, e, true_or, false_or, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.countP_true, Nat.one_mul, Nat.zero_mul] at h ⊢ <;> omega

abbrev Draw (F : Type) := List F × List F

def pairs (S : List F) (n h q b : Nat) :=
  (tapes S (n-1+h)).flatMap fun s => (tapes S (q-1+b)).map (s, ·)

/-- State may contain the entire previous transcript. Only the reply may
see the current first tape. The next state may depend on both tapes. -/
structure Strategy (X F : Type) where
  batch : X → List (Snapshot F)
  reply : X → List F → Job F
  next : X → Draw F → X
  remaining : X → Nat
  spend : ∀ x a, (batch x).length + remaining (next x a) ≤ remaining x

variable [LawfulField F] [DecidableEq F]

def fails (p : Strategy X F) (d n h q b : Nat) (x : X) (a : Draw F) :=
  (∃ c ∈ p.batch x, ExtractFail d n h c a.1) ∨ FalseAnswer n h q b (p.reply x a.1) a.2

open scoped Classical in
theorem one_draw (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h N q b : Nat) (p : Strategy X F)
    (sizes : ∀ x, ∀ c ∈ p.batch x, c.points.length = N) (x : X) :
    (pairs S n h q b).countP (fun a => decide (fails p d n h q b x a)) ≤
      (p.batch x).length * (choose N (d+2) * S.length^(n-1) * S.length^(q-1+b)) +
      S.length^(n-1+h) * S.length^(q-1) := by
  rw [← Nat.mul_assoc]
  refine Nat.le_trans ?_ (two_stage S nd full d n h N q b (p.batch x) (sizes x) (p.reply x))
  unfold pairs
  generalize tapes S (n-1+h) = first
  induction first with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    apply countP_mono
    intro t ht
    simp only [Function.comp_def, decide_eq_true_eq] at ht ⊢
    rcases ht with ⟨c,hc,e⟩ | wrong
    · exact Or.inl ⟨c,hc,extract_bad d n h c s e⟩
    · exact Or.inr wrong

/-- Independent interactive attempts, allowing the attacker to pick any
successful one afterwards. Each snapshot costs one degree term. Each
attempt costs one helper term, including attempts with empty batches. -/
theorem adaptive (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (d n h N q b : Nat) (p : Strategy X F)
    (sizes : ∀ x, ∀ c ∈ p.batch x, c.points.length = N) (x : X) (r : Nat) :
    let space := pairs S n h q b
    hits (runs space r) (ever (fails p d n h q b) p.next x) * space.length ≤
      (p.remaining x * (choose N (d+2) * S.length^(n-1) * S.length^(q-1+b)) +
       r * (S.length^(n-1+h) * S.length^(q-1))) * space.length ^ r := by
  classical
  intro space
  let D := choose N (d+2) * S.length^(n-1) * S.length^(q-1+b)
  let H := S.length^(n-1+h) * S.length^(q-1)
  let ev := fails p d n h q b
  induction r generalizing x with
  | zero =>
    unfold hits
    rw [List.countP_eq_zero.mpr ?_, Nat.zero_mul]
    · exact Nat.zero_le _
    · intro a mem ha
      have e := of_decide_eq_true ha
      obtain rfl := List.mem_singleton.mp mem
      exact e
  | succ r ih =>
    let m := (p.batch x).length
    let unused := p.remaining x - m
    have tail : ∀ a, hits (runs space r) (ever ev p.next (p.next x a)) * space.length ≤
        (unused * D + r * H) * space.length ^ r := by
      intro a
      have cost : m + p.remaining (p.next x a) ≤ p.remaining x := p.spend x a
      have le : p.remaining (p.next x a) ≤ unused := by unfold unused; omega
      exact Nat.le_trans (ih _) (Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_right _ le) (Nat.le_refl _)))
    rw [runs]
    refine Nat.le_trans (branch space _ (ev x) _ (ever ev p.next x) (fun _ _ => by rw [ever]) _ _ tail) ?_
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _
      (one_draw S nd full d n h N q b p sizes x)) (Nat.le_refl _)) ?_
    rw [runs_length, Nat.pow_succ]
    have cost : m ≤ p.remaining x := Nat.le_trans (Nat.le_add_right _ _) (p.spend x ([],[]))
    have eq : m + unused = p.remaining x := Nat.add_sub_of_le cost
    change (m * D + H) * (space.length ^ r * space.length) +
      space.length * ((unused * D + r * H) * space.length ^ r) ≤
        (p.remaining x * D + (r+1) * H) * (space.length ^ r * space.length)
    rw [Nat.mul_comm space.length ((_ + _) * _), Nat.mul_assoc (unused * D + r * H), ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    have total := congrArg (· * D) eq
    rw [Nat.add_mul] at total
    rw [Nat.succ_mul]
    omega

#assert_std_axioms runs_length one_draw adaptive

omit [LawfulField F] [DecidableEq F] in
theorem pairs_length (S : List F) (n h q b : Nat) :
    (pairs S n h q b).length = S.length^(n-1+h) * S.length^(q-1+b) := by
  unfold pairs
  rw [← tapes_length, ← tapes_length]
  generalize tapes S (n-1+h) = first
  induction first with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

def Safe128 (p : Strategy X Field16.F) (x : X) (r h b : Nat) : Prop :=
  let sample := runs (pairs Field16.elems 219 h 616 b) r
  hits sample (ever (fails p 63 219 h 616 b) p.next x) * 2^128 ≤ sample.length

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem safe_of_budget (p : Strategy X Field16.F)
    (sizes : ∀ x, ∀ c ∈ p.batch x, c.points.length = 2048)
    (x : X) (r h b M R : Nat) (cap : p.remaining x ≤ M) (tries : r ≤ R)
    (budget : (M * (choose 2048 65 * 65536^218 * 65536^(615+b)) +
      R * (65536^(218+h) * 65536^615)) * 2^128 ≤ 65536^(218+h) * 65536^(615+b)) :
    Safe128 p x r h b := by
  let space := pairs Field16.elems 219 h 616 b
  have len : space.length = 65536^(218+h) * 65536^(615+b) := by
    unfold space
    rw [pairs_length, Field16.card]
  have pos : 0 < space.length := by
    rw [len]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have a := adaptive _ Field16.nodup Field16.full 63 219 h 2048 616 b p sizes x r
  dsimp only at a
  rw [Field16.card, show 63 + 2 = 65 from rfl, show 219 - 1 = 218 from rfl,
    show 616 - 1 = 615 from rfl] at a
  unfold Safe128
  dsimp only
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm, runs_length]
  refine Nat.le_trans (Nat.mul_le_mul_right _ a) ?_
  rw [Nat.mul_right_comm, Nat.mul_comm (space.length ^ r), len]
  apply Nat.mul_le_mul_right
  refine Nat.le_trans ?_ budget
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ cap)
    (Nat.mul_le_mul_right _ tries))

/-- Original geometry. Split a total of 22 snapshot attempts adaptively. -/
theorem original (p : Strategy X Field16.F)
    (sizes : ∀ x, ∀ c ∈ p.batch x, c.points.length = 2048)
    (x : X) (r : Nat) (cap : p.remaining x ≤ 22) (tries : r ≤ 22) :
    Safe128 p x r 34 9 := by
  apply safe_of_budget p sizes x r _ _ _ _ cap tries
  rw [choose_eq_div]
  decide +kernel

/-- One extra row on each axis supports 2^16 attempts with 22 snapshots
each, charging the actual total even when the batch sizes vary. -/
theorem expanded (p : Strategy X Field16.F)
    (sizes : ∀ x, ∀ c ∈ p.batch x, c.points.length = 2048)
    (x : X) (r : Nat) (cap : p.remaining x ≤ 22 * 65536) (tries : r ≤ 65536) :
    Safe128 p x r 35 10 := by
  apply safe_of_budget p sizes x r _ _ _ _ cap tries
  rw [choose_eq_div]
  decide +kernel

#assert_std_axioms pairs_length safe_of_budget original expanded
end Dsig.Crypto.SmallWood.Retry
