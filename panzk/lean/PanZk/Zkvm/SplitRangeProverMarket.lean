-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# Who proves a span of batches, and what each is paid

L1 settles the batches `[a, b)` of the log at once by one proof. Each batch has a proof (`Job.leaf`), two proofs of neighbouring spans are folded into one
(`Job.merge`), and the last is made into the one that L1 checks (`Job.decide`). What a fold is made with, a proof that checks two proofs or an accumulator that
defers their openings, does not matter here: it takes the proofs of its halves and gives one of the same kind.

**One tree for each span.** `[a, b)` is folded at `split a b`, the number strictly between that the largest power of two divides
(`split_is_most_divided`), so which proofs there are to make follows from the two ends. Provers who know nothing of each other make proofs that fit. The tree is
at most `log₂ (b - a) + 2` folds deep (`tree_depth`), and an aligned block is a node of the tree of every span that has it (`aligned_in_every_tree`), so its
proof is of use before anybody knows where a settlement begins or ends.

**A race and no lease.** The first good proof of a job is taken from whoever brings it (`step`). That somebody says he is at a job changes nothing.
* `dyadic_tree_race_liveness`: as long as each job that can be done is done by somebody within a round, whoever else claims, stalls, or sends what is no proof, a
  span of up to `2 ^ j` batches has its last proof after `j + 3` rounds, from any state. `spam_stops_nobody`: one prover is enough for that.
* `a_lease_nobody_ends_stops_everybody`: where only who claimed a job first may do it, one that is gone stops every other, however long they prove.

**What is paid.** Each job has a price by its kind, paid to who made its proof when the span is settled.
* `split_range_pay_exact_conservation`: what all provers are paid is the span's pool, which is known from the number of its batches before anybody proves.
  `never_overdrawn`: in no state is it more.
* `sybil_split_neutrality`: who proves a range under one key is paid what any number of keys are paid that share it.
* `funded_pay_within_fees`: beside those prices, what the span's batches paid for proving is shared by the same weights, all of it but less than a lamport a unit of work.

`prover_market.rs` has `split`, the tree and the prices as they are here. That a proof is good is for the verifier to say (`good` of `Event.submit`), and
that provers finish within a round is the premise of liveness: neither is shown here.
-/

namespace PanZk.Zkvm.SplitRangeProverMarket

set_option autoImplicit false

/-! ## The tree of a span -/

/-- Of the numbers above `a` and up to `c`, the one that the largest power of two divides. -/
def splitTo (a c : Nat) : Nat :=
  if a / 2 = c / 2 then c else if h : c = 0 then 0 else 2 * splitTo (a / 2) (c / 2)
termination_by c
decreasing_by omega

/-- Where the batches `[a, b)` are folded. -/
def split (a b : Nat) : Nat := splitTo a (b - 1)

/-- As the node computes it: `b - 1` without the bits below the highest in which it differs from `a`. -/
private def splitBits (a b : Nat) : Nat := let h := (a ^^^ (b - 1)).log2; (b - 1) >>> h <<< h

#guard (List.range 40).all fun a => (List.range 80).all fun n => split a (a + 2 + n) == splitBits a (a + 2 + n)
#guard [(0, 8), (3, 7), (5, 7), (7, 9), (1, 3)].map (fun x => split x.1 x.2) == [4, 4, 6, 8, 2]

theorem splitTo_bounds : ∀ (c a : Nat), a < c → a < splitTo a c ∧ splitTo a c ≤ c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro a h
    rw [splitTo]
    split
    · exact ⟨h, Nat.le_refl _⟩
    · rename_i ne
      rw [dite_eq_right (by omega)]
      have := ih (c / 2) (by omega) (a / 2) (by omega)
      omega

theorem split_bounds {a b : Nat} (h : a + 1 < b) : a < split a b ∧ split a b < b := by
  have := splitTo_bounds (b - 1) a (by omega)
  unfold split
  omega

private theorem splitTo_most : ∀ (c a x : Nat), a < x → x ≤ c → x ≠ splitTo a c → ∃ j, 2 ^ j ∣ splitTo a c ∧ ¬ 2 ^ j ∣ x := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro a x h₁ h₂ ne
    rw [splitTo] at ne ⊢
    split at ne
    · omega
    · rename_i d
      rw [ite_eq_right d]
      rw [dite_eq_right (by omega)] at ne ⊢
      by_cases odd : x % 2 = 1
      · exact ⟨1, Nat.dvd_mul_right 2 _, by omega⟩
      · obtain ⟨j, m, n⟩ := ih (c / 2) (by omega) (a / 2) (x / 2) (by omega) (by omega) (by omega)
        refine ⟨j + 1, ?_, fun ⟨q, e⟩ => n ⟨q, ?_⟩⟩
        · rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_dvd_mul_left 2 m
        · have : 2 ^ (j + 1) * q = 2 * (2 ^ j * q) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
          omega

/-- **Where a span is folded is the number inside that a larger power of two divides than any other.** -/
theorem split_is_most_divided {a b x : Nat} (h₁ : a < x) (h₂ : x < b) (ne : x ≠ split a b) :
    ∃ j, 2 ^ j ∣ split a b ∧ ¬ 2 ^ j ∣ x :=
  splitTo_most (b - 1) a x h₁ (by omega) ne

/-- A multiple of `2 ^ j` from which neither end is farther than that is where the span is folded. -/
private theorem split_eq {a b m j q : Nat} (h₁ : a < m) (h₂ : m < b) (e : m = q * 2 ^ j) (l : m ≤ a + 2 ^ j) (r : b ≤ m + 2 ^ j) :
    split a b = m := by
  by_cases ne : m = split a b
  · exact ne.symm
  · exfalso
    obtain ⟨i, d, n⟩ := split_is_most_divided h₁ h₂ ne
    obtain ⟨s₁, s₂⟩ := split_bounds (a := a) (b := b) (by omega)
    have ij : j < i := by
      apply Nat.lt_of_not_le
      intro le
      exact n (e ▸ Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 le) q)
    obtain ⟨t, k⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt ij)) d
    have pos : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [Nat.mul_comm] at k
    rcases Nat.lt_trichotomy t q with lt | eq | gt
    · have : (t + 1) * 2 ^ j ≤ q * 2 ^ j := Nat.mul_le_mul_right _ lt
      rw [Nat.succ_mul] at this
      omega
    · subst eq; omega
    · have : (q + 1) * 2 ^ j ≤ t * 2 ^ j := Nat.mul_le_mul_right _ gt
      rw [Nat.succ_mul] at this
      omega

/-- A proof that somebody can make: of the batch `i`, of `[a, b)` from those of `[a, m)` and `[m, b)`, or of `[a, b)` as L1 checks it. -/
inductive Job where
  | leaf (i : Nat)
  | merge (a m b : Nat)
  | decide (a b : Nat)
  deriving DecidableEq, Repr

inductive Tree where
  | leaf (i : Nat)
  | node (a m b : Nat) (l r : Tree)

/-- The tree of `[a, b)`. -/
def tree (a b : Nat) : Tree :=
  if h : a + 1 < b then
    have := split_bounds h
    .node a (split a b) b (tree a (split a b)) (tree (split a b) b)
  else .leaf a
termination_by b - a

def Tree.jobs : Tree → List Job
  | .leaf i => [.leaf i]
  | .node a m b l r => .merge a m b :: (l.jobs ++ r.jobs)

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .node _ _ _ l r => 1 + max l.depth r.depth

/-- All that is to be proved for a settlement of `[a, b)`. -/
def spanJobs (a b : Nat) : List Job := .decide a b :: (tree a b).jobs

theorem tree_leaf {a b : Nat} (h : ¬ a + 1 < b) : tree a b = .leaf a := by rw [tree, dite_eq_right h]

theorem tree_node {a b : Nat} (h : a + 1 < b) : tree a b = .node a (split a b) b (tree a (split a b)) (tree (split a b) b) := by
  rw [tree, dite_eq_left h]

private theorem depth_in_block : ∀ (j k a b : Nat), k * 2 ^ j ≤ a → a < b → b ≤ (k + 1) * 2 ^ j → (tree a b).depth ≤ j := by
  intro j
  induction j with
  | zero =>
    intro k a b h₁ h₂ h₃
    simp only [Nat.pow_zero, Nat.mul_one] at h₁ h₃
    rw [tree_leaf (by omega)]
    exact Nat.le_refl _
  | succ j ih =>
    intro k a b h₁ h₂ h₃
    have e₁ : k * 2 ^ (j + 1) = (2 * k) * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm k 2]
    have e₂ : (k + 1) * 2 ^ (j + 1) = (2 * k + 1 + 1) * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc]; congr 1; omega
    rw [e₁] at h₁
    rw [e₂] at h₃
    have s₁ : (2 * k + 1) * 2 ^ j = 2 * k * 2 ^ j + 2 ^ j := Nat.succ_mul _ _
    have s₂ : (2 * k + 1 + 1) * 2 ^ j = (2 * k + 1) * 2 ^ j + 2 ^ j := Nat.succ_mul _ _
    by_cases l : b ≤ (2 * k + 1) * 2 ^ j
    · exact Nat.le_succ_of_le (ih (2 * k) a b h₁ h₂ l)
    · by_cases r : (2 * k + 1) * 2 ^ j ≤ a
      · exact Nat.le_succ_of_le (ih (2 * k + 1) a b r h₂ h₃)
      · have at_ : split a b = (2 * k + 1) * 2 ^ j := split_eq (j := j) (q := 2 * k + 1) (by omega) (by omega) rfl (by omega) (by omega)
        rw [tree_node (by omega), at_]
        have x := ih (2 * k) a ((2 * k + 1) * 2 ^ j) h₁ (by omega) (Nat.le_refl _)
        have y := ih (2 * k + 1) ((2 * k + 1) * 2 ^ j) b (Nat.le_refl _) (by omega) h₃
        simp only [Tree.depth]
        omega

/-- **A span of up to `2 ^ j` batches is at most `j + 1` folds deep**, wherever it begins. -/
theorem tree_depth {a b j : Nat} (h : a < b) (w : b - a ≤ 2 ^ j) : (tree a b).depth ≤ j + 1 := by
  have pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have lo : a / 2 ^ j * 2 ^ j ≤ a := Nat.div_mul_le_self a _
  have hi : a < (a / 2 ^ j + 1) * 2 ^ j := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add pos
  have s : (a / 2 ^ j + 1 + 1) * 2 ^ j = (a / 2 ^ j + 1) * 2 ^ j + 2 ^ j := Nat.succ_mul _ _
  have s' : (a / 2 ^ j + 1) * 2 ^ j = a / 2 ^ j * 2 ^ j + 2 ^ j := Nat.succ_mul _ _
  by_cases l : b ≤ (a / 2 ^ j + 1) * 2 ^ j
  · exact Nat.le_succ_of_le (depth_in_block j _ a b lo h l)
  · have at_ : split a b = (a / 2 ^ j + 1) * 2 ^ j := split_eq (j := j) (q := a / 2 ^ j + 1) hi (by omega) rfl (by omega) (by omega)
    rw [tree_node (by omega), at_]
    have x := depth_in_block j _ a _ lo hi (Nat.le_refl _)
    have y := depth_in_block j _ _ b (Nat.le_refl ((a / 2 ^ j + 1) * 2 ^ j)) (by omega) (by omega)
    simp only [Tree.depth]
    omega

/-- **An aligned block is in the tree of every span that has it**: all that is proved for it is proved for each of them. -/
theorem aligned_in_every_tree (j k : Nat) : ∀ {a b : Nat}, a ≤ k * 2 ^ j → (k + 1) * 2 ^ j ≤ b →
    ∀ x ∈ (tree (k * 2 ^ j) ((k + 1) * 2 ^ j)).jobs, x ∈ (tree a b).jobs := by
  have pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have s : (k + 1) * 2 ^ j = k * 2 ^ j + 2 ^ j := Nat.succ_mul _ _
  suffices all : ∀ (n a b : Nat), b - a = n → a ≤ k * 2 ^ j → (k + 1) * 2 ^ j ≤ b →
      ∀ x ∈ (tree (k * 2 ^ j) ((k + 1) * 2 ^ j)).jobs, x ∈ (tree a b).jobs from fun {a b} h₁ h₂ => all (b - a) a b rfl h₁ h₂
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hn h₁ h₂ x hx
    by_cases whole : a = k * 2 ^ j ∧ b = (k + 1) * 2 ^ j
    · rw [whole.1, whole.2]; exact hx
    · have two : a + 1 < b := by omega
      obtain ⟨m₁, m₂⟩ := split_bounds two
      have cut : (k + 1) * 2 ^ j ≤ split a b ∨ split a b ≤ k * 2 ^ j := by
        apply Classical.byContradiction
        intro no
        -- One end of the block is inside the span and is a multiple of `2 ^ j`, so where the span is folded is one too, and none is inside the block.
        have multiple : 2 ^ j ∣ split a b := by
          have from_ : ∀ e, a < e → e < b → e ≠ split a b → 2 ^ j ∣ e → 2 ^ j ∣ split a b := by
            intro e e₁ e₂ ne d
            obtain ⟨i, di, ni⟩ := split_is_most_divided e₁ e₂ ne
            have ji : j ≤ i := by
              apply Nat.le_of_not_le
              intro le
              exact ni (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) d)
            exact Nat.dvd_trans (Nat.pow_dvd_pow 2 ji) di
          by_cases left : a < k * 2 ^ j
          · exact from_ (k * 2 ^ j) left (by omega) (by omega) (Nat.dvd_mul_left _ _)
          · exact from_ ((k + 1) * 2 ^ j) (by omega) (by omega) (by omega) (Nat.dvd_mul_left _ _)
        obtain ⟨t, e⟩ := multiple
        rw [Nat.mul_comm] at e
        have lo : k < t := Nat.lt_of_mul_lt_mul_right (a := 2 ^ j) (by omega)
        have hi : t < k + 1 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ j) (by omega)
        omega
      rw [tree_node two]
      simp only [Tree.jobs, List.mem_cons, List.mem_append]
      rcases cut with c | c
      · exact .inr (.inl (ih _ (by omega) a (split a b) rfl h₁ c x hx))
      · exact .inr (.inr (ih _ (by omega) (split a b) b rfl c h₂ x hx))

/-! ## The race -/

variable {K : Type}

/-- The proofs there are, the last first, each with who brought it. -/
abbrev Made (K : Type) := List (Job × K)

/-- Whose the proof of `j` is. -/
def who : Made K → Job → Option K
  | [], _ => none
  | (i, k) :: s, j => if i = j then some k else who s j

/-- The job whose proof is that of `[a, b)`. -/
def top (a b : Nat) : Job := if a + 1 < b then .merge a (split a b) b else .leaf a

def covers (s : Made K) (a b : Nat) : Bool := (who s (top a b)).isSome

/-- Whether what a job is made from is there. A fold elsewhere than at `split` is nobody's job. -/
def ready (s : Made K) : Job → Bool
  | .leaf _ => true
  | .merge a m b => decide (a + 1 < b) && decide (m = split a b) && covers s a m && covers s m b
  | .decide a b => covers s a b

/-- Whether a proof of `j` is taken. -/
def takes (s : Made K) (j : Job) : Bool := (who s j).isNone && ready s j

/-- What a prover does. `good`: whether the verifier takes what it sent. -/
inductive Event (K : Type) where
  | claim (k : K) (j : Job)
  | submit (k : K) (j : Job) (good : Bool)

/-- **The first good proof is taken, from whoever brings it**, and a claim is only said. -/
def step (s : Made K) : Event K → Made K
  | .claim _ _ => s
  | .submit k j good => if good && takes s j then (j, k) :: s else s

abbrev Round (K : Type) := List (Event K)

def run (s : Made K) (r : Round K) : Made K := r.foldl step s

def runs (s : Made K) (rs : List (Round K)) : Made K := rs.foldl run s

/-- **A proof stays whose it is**, whatever comes later. -/
theorem who_step {s : Made K} {j : Job} {k : K} (e : Event K) (h : who s j = some k) : who (step s e) j = some k := by
  cases e with
  | claim => exact h
  | submit k' i good =>
    simp only [step]
    split
    · rename_i t
      simp only [who]
      split
      · rename_i eq
        subst eq
        simp [takes, h] at t
      · exact h
    · exact h

theorem who_run {j : Job} {k : K} : ∀ (r : Round K) {s : Made K}, who s j = some k → who (run s r) j = some k
  | [], _, h => h
  | e :: r, _, h => who_run r (who_step e h)

theorem who_runs {j : Job} {k : K} : ∀ (rs : List (Round K)) {s : Made K}, who s j = some k → who (runs s rs) j = some k
  | [], _, h => h
  | r :: rs, _, h => who_runs rs (who_run r h)

private theorem some_run {j : Job} (r : Round K) {s : Made K} (h : (who s j).isSome) : (who (run s r) j).isSome := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  rw [who_run r e]; rfl

private theorem some_runs {j : Job} (rs : List (Round K)) {s : Made K} (h : (who s j).isSome) : (who (runs s rs) j).isSome := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  rw [who_runs rs e]; rfl

private theorem ready_run {j : Job} (r : Round K) {s : Made K} (h : ready s j = true) : ready (run s r) j = true := by
  cases j with
  | leaf => rfl
  | merge a m b =>
    simp only [ready, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, some_run r h.1.2⟩, some_run r h.2⟩
  | decide a b => exact some_run r h

/-- In the round `r` somebody brings a good proof of each job of `T` that can be done when it begins. Who that is may be another each time, and nothing is said of what else comes. -/
def Live (T : List Job) (s : Made K) (r : Round K) : Prop := ∀ j ∈ T, takes s j = true → ∃ k, Event.submit k j true ∈ r

def LiveRun (T : List Job) : Made K → List (Round K) → Prop
  | _, [] => True
  | s, r :: rs => Live T s r ∧ LiveRun T (run s r) rs

private theorem live_append {T : List Job} : ∀ (xs ys : List (Round K)) {s : Made K},
    LiveRun T s (xs ++ ys) → LiveRun T s xs ∧ LiveRun T (runs s xs) ys
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: xs, ys, _, h => ⟨⟨h.1, (live_append xs ys h.2).1⟩, (live_append xs ys h.2).2⟩

/-- What can be done when a round begins is done when it is over. -/
private theorem round_makes {T : List Job} {s : Made K} {r : Round K} (live : Live T s r) {j : Job} (m : j ∈ T) (h : ready s j = true) :
    (who (run s r) j).isSome := by
  by_cases had : (who s j).isSome
  · exact some_run r had
  · obtain ⟨k, e⟩ := live j m (by simp only [takes, h, Bool.and_true]; simpa using had)
    obtain ⟨p, q, rfl⟩ := List.append_of_mem e
    have cut : run s (p ++ Event.submit k j true :: q) = run (step (run s p) (.submit k j true)) q := by
      simp only [run, List.foldl_append, List.foldl_cons]
    rw [cut]
    apply some_run
    by_cases by_then : (who (run s p) j).isSome
    · obtain ⟨k', e'⟩ := Option.isSome_iff_exists.1 by_then
      rw [who_step _ e']; rfl
    · have t : takes (run s p) j = true := by
        simp only [takes, ready_run p h, Bool.and_true]; simpa using by_then
      simp [step, t, who]

private theorem tree_made {T : List Job} : ∀ (n a b : Nat), a < b → (tree a b).depth ≤ n → (∀ j ∈ (tree a b).jobs, j ∈ T) →
    ∀ (s : Made K) (rs : List (Round K)), LiveRun T s rs → n + 1 ≤ rs.length → covers (runs s rs) a b = true := by
  intro n
  induction n with
  | zero =>
    intro a b h d sub s rs live len
    have one : ¬ a + 1 < b := by
      intro two
      rw [tree_node two] at d
      simp only [Tree.depth] at d
      omega
    rw [tree_leaf one] at sub
    match rs, live, len with
    | r :: rs, live, _ =>
      simp only [covers, top, ite_eq_right one]
      exact some_runs rs (round_makes live.1 (sub _ (by simp [Tree.jobs])) rfl)
  | succ n ih =>
    intro a b h d sub s rs live len
    by_cases two : a + 1 < b
    · obtain ⟨m₁, m₂⟩ := split_bounds two
      rw [tree_node two] at d sub
      simp only [Tree.depth] at d
      simp only [Tree.jobs, List.mem_cons, List.mem_append] at sub
      have ne : rs ≠ [] := by intro e; subst e; simp at len
      have cut := List.dropLast_concat_getLast ne
      have short : n + 1 ≤ rs.dropLast.length := by simp only [List.length_dropLast]; omega
      rw [← cut] at live ⊢
      obtain ⟨before, last⟩ := live_append _ _ live
      have x := ih a (split a b) m₁ (by omega) (fun j m => sub j (.inr (.inl m))) s _ before short
      have y := ih (split a b) b m₂ (by omega) (fun j m => sub j (.inr (.inr m))) s _ before short
      have e : runs s (rs.dropLast ++ [rs.getLast ne]) = run (runs s rs.dropLast) (rs.getLast ne) := by
        simp only [runs, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e]
      simp only [covers, top, ite_eq_left two]
      exact round_makes last.1 (sub _ (.inl rfl)) (by simp only [ready, x, y, two, decide_true, Bool.and_self])
    · rw [tree_leaf two] at sub
      match rs, live, len with
      | r :: rs, live, _ =>
        simp only [covers, top, ite_eq_right two]
        exact some_runs rs (round_makes live.1 (sub _ (by simp [Tree.jobs])) rfl)

/-- **A span is proved after as many rounds as it is deep, and three, whoever stalls.** From any state, a span of up to `2 ^ j` batches has the proof that L1 checks after
`j + 3` rounds in each of which somebody does what can be done. Claims, silence and what is no proof change nothing, and no lease has to run out. -/
theorem dyadic_tree_race_liveness {a b j : Nat} (h : a < b) (w : b - a ≤ 2 ^ j) (s : Made K) (rs : List (Round K))
    (live : LiveRun (spanJobs a b) s rs) (long : j + 3 ≤ rs.length) : ∃ k, who (runs s rs) (.decide a b) = some k := by
  have ne : rs ≠ [] := by intro e; subst e; simp at long
  have cut := List.dropLast_concat_getLast ne
  have short : j + 1 + 1 ≤ rs.dropLast.length := by simp only [List.length_dropLast]; omega
  rw [← cut] at live ⊢
  obtain ⟨before, last⟩ := live_append _ _ live
  have x := tree_made (j + 1) a b h (tree_depth h w) (fun i m => List.mem_cons_of_mem _ m) s _ before short
  have e : runs s (rs.dropLast ++ [rs.getLast ne]) = run (runs s rs.dropLast) (rs.getLast ne) := by
    simp only [runs, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [e]
  exact Option.isSome_iff_exists.1 (round_makes last.1 List.mem_cons_self x)

/-- One prover who does its work, last in each round, after whatever others do. -/
def beside (k : K) (T : List Job) (others : List (Round K)) : List (Round K) := others.map (· ++ T.map (Event.submit k · true))

/-- **One prover is enough**, whatever others do and however many they are. -/
theorem spam_stops_nobody {a b j : Nat} (h : a < b) (w : b - a ≤ 2 ^ j) (s : Made K) (k : K) (others : List (Round K)) (long : j + 3 ≤ others.length) :
    ∃ k', who (runs s (beside k (spanJobs a b) others)) (.decide a b) = some k' := by
  refine dyadic_tree_race_liveness h w s _ ?_ (by simpa [beside] using long)
  clear long
  induction others generalizing s with
  | nil => trivial
  | cons r rs ih => exact ⟨fun j m _ => ⟨k, List.mem_append_right _ (List.mem_map.2 ⟨j, m, rfl⟩)⟩, ih _⟩

section leased

variable [DecidableEq K]

/-- The rule that is not the network's: the first claim of a job keeps everybody else from it. -/
def leased (s : Made K × (Job → Option K)) : Event K → Made K × (Job → Option K)
  | .claim k j => if (s.2 j).isNone then (s.1, fun i => if i = j then some k else s.2 i) else s
  | .submit k j good => if good && takes s.1 j && (s.2 j == none || s.2 j == some k) then ((j, k) :: s.1, s.2) else s

/-- **Where a claim keeps others out, one prover that is gone stops all the others for good**, whatever they do and for however long. -/
theorem a_lease_nobody_ends_stops_everybody (gone : K) (i : Nat) (es : List (Event K)) (others : ∀ e ∈ es, ∀ j good, e ≠ .submit gone j good) :
    who (es.foldl leased (leased ([], fun _ => none) (.claim gone (.leaf i)))).1 (.leaf i) = none := by
  suffices all : ∀ (es : List (Event K)) (s : Made K × (Job → Option K)), (∀ e ∈ es, ∀ j good, e ≠ .submit gone j good) →
      s.2 (.leaf i) = some gone → who s.1 (.leaf i) = none → who (es.foldl leased s).1 (.leaf i) = none from
    all es _ others (by simp [leased]) (by simp [leased, who])
  intro es
  induction es with
  | nil => intro s _ _ h; exact h
  | cons e es ih =>
    intro s o l n
    refine ih _ (fun e m => o e (List.mem_cons_of_mem _ m)) ?_ ?_
    · cases e with
      | claim k j =>
        simp only [leased]
        split
        · rename_i free
          by_cases q : Job.leaf i = j
          · subst q; simp [l] at free
          · simp only [ite_eq_right q]; exact l
        · exact l
      | submit k j good => simp only [leased]; split <;> exact l
    · cases e with
      | claim k j => simp only [leased]; split <;> exact n
      | submit k j good =>
        simp only [leased]
        split
        · rename_i t
          have q : j ≠ Job.leaf i := by
            intro q
            subst q
            have ne : gone ≠ k := fun e => o _ List.mem_cons_self _ _ (by rw [e])
            simp [l, ne] at t
          simp only [who, ite_eq_right q]
          exact n
        · exact n

end leased

/-! ## The pay -/

/-- Nothing is there without what it was made from. -/
def Closed (s : Made K) : Prop := ∀ j, (who s j).isSome → ready s j = true

private theorem closed_run : ∀ (r : Round K) {s : Made K}, Closed s → Closed (run s r)
  | [], _, h => h
  | e :: r, s, h => by
    refine closed_run r (s := step s e) fun j m => ?_
    have grows : ready s j = true → ready (step s e) j = true := fun x => ready_run [e] x
    cases e with
    | claim => exact h j m
    | submit k i good =>
      simp only [step] at m grows ⊢
      split at m
      · rename_i t
        rw [ite_eq_left t] at grows ⊢
        simp only [who] at m
        split at m
        · rename_i q
          subst q
          simp only [takes, Bool.and_eq_true] at t
          exact grows t.2.2
        · exact grows (h j m)
      · rename_i t
        rw [ite_eq_right t] at grows ⊢
        exact h j m

private theorem all_made {s : Made K} (c : Closed s) : ∀ (n a b : Nat), b - a = n → a < b → covers s a b = true → ∀ j ∈ (tree a b).jobs, (who s j).isSome := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hn h v j m
    by_cases two : a + 1 < b
    · obtain ⟨m₁, m₂⟩ := split_bounds two
      simp only [covers, top, ite_eq_left two] at v
      have r := c _ v
      simp only [ready, Bool.and_eq_true] at r
      rw [tree_node two] at m
      simp only [Tree.jobs, List.mem_cons, List.mem_append] at m
      rcases m with rfl | m | m
      · exact v
      · exact ih _ (by omega) a (split a b) rfl m₁ r.1.2 j m
      · exact ih _ (by omega) (split a b) b rfl m₂ r.2 j m
    · simp only [covers, top, ite_eq_right two] at v
      rw [tree_leaf two] at m
      simp only [Tree.jobs, List.mem_singleton] at m
      subst m; exact v

/-- What a proof of each kind is paid. -/
structure Price where
  leaf : Nat
  merge : Nat
  decide : Nat

def Price.of (p : Price) : Job → Nat
  | .leaf _ => p.leaf
  | .merge _ _ _ => p.merge
  | .decide _ _ => p.decide

/-- What a settlement of `n` batches pays for its proofs. -/
def pool (p : Price) (n : Nat) : Nat := n * p.leaf + (n - 1) * p.merge + p.decide

/-- What is paid for the jobs `T`, job by job. -/
def payouts (p : Price) (s : Made K) (T : List Job) : List (K × Nat) := T.filterMap fun j => (who s j).map fun k => (k, p.of j)

def total (l : List (K × Nat)) : Nat := (l.map (·.2)).sum

theorem tree_price (p : Price) : ∀ (n a b : Nat), b - a = n → a < b → ((tree a b).jobs.map p.of).sum = (b - a) * p.leaf + (b - a - 1) * p.merge := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hn h
    by_cases two : a + 1 < b
    · obtain ⟨m₁, m₂⟩ := split_bounds two
      rw [tree_node two]
      simp only [Tree.jobs, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      rw [ih _ (by omega) a (split a b) rfl m₁, ih _ (by omega) (split a b) b rfl m₂]
      obtain ⟨x, hx⟩ : ∃ x, split a b = a + 1 + x := ⟨split a b - a - 1, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, b = split a b + 1 + y := ⟨b - split a b - 1, by omega⟩
      have e₁ : split a b - a = x + 1 := by omega
      have e₂ : b - split a b = y + 1 := by omega
      have e₃ : b - a = x + 1 + (y + 1) := by omega
      have e₄ : x + 1 + (y + 1) - 1 = x + y + 1 := by omega
      rw [e₁, e₂, e₃, e₄]
      simp only [Nat.add_sub_cancel, Price.of, Nat.add_mul, Nat.one_mul]
      omega
    · have e : b - a = 1 := by omega
      rw [tree_leaf two, e]
      simp [Tree.jobs, Price.of]

/-- The pool is what all the proofs of the span cost, and it is known from how many batches there are. -/
theorem pool_is_the_spans (p : Price) {a b : Nat} (h : a < b) : ((spanJobs a b).map p.of).sum = pool p (b - a) := by
  simp only [spanJobs, List.map_cons, List.sum_cons, tree_price p _ a b rfl h, pool, Price.of]
  omega

private theorem payouts_all (p : Price) (s : Made K) : ∀ (T : List Job), (∀ j ∈ T, (who s j).isSome) → total (payouts p s T) = (T.map p.of).sum
  | [], _ => rfl
  | j :: T, h => by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (h j List.mem_cons_self)
    have := payouts_all p s T fun i m => h i (List.mem_cons_of_mem _ m)
    simp only [payouts, total] at this
    simp only [payouts, total, List.filterMap_cons, e, Option.map_some, List.map_cons, List.sum_cons, this]

private theorem payouts_most (p : Price) (s : Made K) : ∀ (T : List Job), total (payouts p s T) ≤ (T.map p.of).sum
  | [] => Nat.le_refl _
  | j :: T => by
    have := payouts_most p s T
    simp only [payouts, total] at this
    simp only [payouts, total, List.filterMap_cons, List.map_cons, List.sum_cons]
    cases who s j with
    | none => simp only [Option.map_none]; omega
    | some k => simp only [Option.map_some, List.map_cons, List.sum_cons]; omega

variable [DecidableEq K]

/-- What the prover `k` is paid of `l`. -/
def share (l : List (K × Nat)) (k : K) : Nat := total (l.filter fun x => x.1 = k)

private theorem share_cons (x : K × Nat) (l : List (K × Nat)) (k : K) : share (x :: l) k = (if x.1 = k then x.2 else 0) + share l k := by
  unfold share total
  by_cases e : x.1 = k <;> simp [e]

private theorem sum_one (k : K) (n : Nat) (f : K → Nat) : ∀ (ks : List K), ks.Nodup →
    (ks.map fun i => (if k = i then n else 0) + f i).sum = (if k ∈ ks then n else 0) + (ks.map f).sum
  | [], _ => by simp
  | i :: ks, nd => by
    obtain ⟨no, nd⟩ := List.nodup_cons.1 nd
    simp only [List.map_cons, List.sum_cons, sum_one k n f ks nd, List.mem_cons]
    by_cases e : k = i
    · subst e; simp [no]; omega
    · simp only [e, ite_false, false_or]; omega

/-- What all are paid together is what is paid. -/
private theorem shares_total : ∀ (l : List (K × Nat)) (ks : List K), ks.Nodup → (∀ x ∈ l, x.1 ∈ ks) → (ks.map (share l)).sum = total l
  | [], ks, _, _ => by
    have : ks.map (share ([] : List (K × Nat))) = ks.map fun _ => 0 := rfl
    rw [this]
    induction ks with
    | nil => rfl
    | cons _ _ ih => simp_all [total]
  | x :: l, ks, nd, h => by
    have e : ks.map (share (x :: l)) = ks.map fun i => (if x.1 = i then x.2 else 0) + share l i :=
      List.map_congr_left fun i _ => share_cons x l i
    rw [e, sum_one _ _ _ ks nd, ite_eq_left (h x List.mem_cons_self), shares_total l ks nd fun y m => h y (List.mem_cons_of_mem _ m)]
    simp [total]

omit [DecidableEq K] in
private theorem payees (p : Price) {s : Made K} {T : List Job} {ks : List K} (known : ∀ j ∈ T, ∀ k, who s j = some k → k ∈ ks) :
    ∀ x ∈ payouts p s T, x.1 ∈ ks := by
  intro x m
  obtain ⟨j, jm, e⟩ := List.mem_filterMap.1 m
  obtain ⟨k, w, rfl⟩ := Option.map_eq_some_iff.1 e
  exact known j jm k w

/-- What `k` is paid when `[a, b)` is settled. -/
def earned (p : Price) (s : Made K) (a b : Nat) (k : K) : Nat := share (payouts p s (spanJobs a b)) k

/-- **Every lamport of the pool is paid, and no other.** Whatever provers did to come to it, when a span has its last proof, what those are paid who made its proofs is together
the pool of so many batches. `ks` are the keys of all of them, each once. -/
theorem split_range_pay_exact_conservation (p : Price) {a b : Nat} (h : a < b) (r : Round K) (ks : List K) (nd : ks.Nodup)
    (known : ∀ j ∈ spanJobs a b, ∀ k, who (run [] r) j = some k → k ∈ ks) (done : (who (run [] r) (.decide a b)).isSome) :
    (ks.map (earned p (run [] r) a b)).sum = pool p (b - a) := by
  have c : Closed (run ([] : Made K) r) := closed_run r (by intro j m; simp [who] at m)
  have every : ∀ j ∈ spanJobs a b, (who (run [] r) j).isSome := by
    intro j m
    rcases List.mem_cons.1 m with rfl | m
    · exact done
    · exact all_made c _ a b rfl h (c _ done) j m
  rw [← pool_is_the_spans p h, ← payouts_all p _ _ every]
  exact shares_total _ ks nd (payees p known)

/-- **In no state is more paid than the pool**, whether or not the span is proved. -/
theorem never_overdrawn (p : Price) {a b : Nat} (h : a < b) (s : Made K) (ks : List K) (nd : ks.Nodup)
    (known : ∀ j ∈ spanJobs a b, ∀ k, who s j = some k → k ∈ ks) : (ks.map (earned p s a b)).sum ≤ pool p (b - a) := by
  rw [← pool_is_the_spans p h]
  have := shares_total _ ks nd (payees p known)
  exact this ▸ payouts_most p s _

/-- What `k` is paid for the range `[a, b)` of a longer span: for its leaves and folds. -/
def earnedOf (p : Price) (s : Made K) (a b : Nat) (k : K) : Nat := share (payouts p s (tree a b).jobs) k

/-- **More keys earn no more, and no less.** `k` proves the range `[a, b)` alone in one market, and the keys `ks` share its leaves and folds in any way in another: together they are paid
what `k` is, which follows from how long the range is. -/
theorem sybil_split_neutrality (p : Price) {a b : Nat} (h : a < b) (s s' : Made K) (k : K) (ks : List K) (nd : ks.Nodup)
    (alone : ∀ j ∈ (tree a b).jobs, who s j = some k) (shared : ∀ j ∈ (tree a b).jobs, ∃ i ∈ ks, who s' j = some i) :
    (ks.map (earnedOf p s' a b)).sum = earnedOf p s a b k ∧ earnedOf p s a b k = (b - a) * p.leaf + (b - a - 1) * p.merge := by
  have one : earnedOf p s a b k = (b - a) * p.leaf + (b - a - 1) * p.merge := by
    rw [← tree_price p _ a b rfl h, ← payouts_all p s _ fun j m => by rw [alone j m]; rfl]
    have := shares_total (payouts p s (tree a b).jobs) [k] (by simp) (payees p fun j m i w => by rw [alone j m] at w; simp_all)
    simpa [earnedOf] using this
  refine ⟨?_, one⟩
  rw [one, ← tree_price p _ a b rfl h, ← payouts_all p s' _ fun j m => by obtain ⟨i, _, w⟩ := shared j m; rw [w]; rfl]
  refine shares_total _ ks nd (payees p fun j m i w => ?_)
  obtain ⟨i', mem, w'⟩ := shared j m
  rw [w] at w'
  exact Option.some.inj w' ▸ mem

/-! ## A pool that the ledger's fees fill

The prices above are the operator's, known before anybody proves. What the batches of a span paid for their proving (`SequencerEconomics.split`, the prover's part) is
shared out beside them by the same weights: so many lamports for each unit of work, as many as the money gives whole. -/

/-- The work of a proof of each kind, in units. -/
def work : Price := ⟨2, 8, 8⟩

/-- The prices at which `fees` lamports pay for the proofs of a span of `n` batches. -/
def funded (fees n : Nat) : Price := let u := fees / pool work n; ⟨u * work.leaf, u * work.merge, u * work.decide⟩

theorem pool_funded (fees n : Nat) : pool (funded fees n) n = fees / pool work n * pool work n := by
  show n * (fees / pool work n * work.leaf) + (n - 1) * (fees / pool work n * work.merge) + fees / pool work n * work.decide =
    fees / pool work n * (n * work.leaf + (n - 1) * work.merge + work.decide)
  generalize fees / pool work n = u
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm n u, Nat.mul_left_comm (n - 1) u]

/-- **The provers of a span are paid out of what its batches paid for proving, and no more**: what all of them get at the funded prices is within the fees, and what is not
paid, because it does not go round, is less than one lamport a unit of work. That stays with whoever settled. -/
theorem funded_pay_within_fees (fees : Nat) {a b : Nat} (h : a < b) (r : Round K) (ks : List K) (nd : ks.Nodup)
    (known : ∀ j ∈ spanJobs a b, ∀ k, who (run [] r) j = some k → k ∈ ks) (done : (who (run [] r) (.decide a b)).isSome) :
    (ks.map (earned (funded fees (b - a)) (run [] r) a b)).sum ≤ fees ∧
      fees < (ks.map (earned (funded fees (b - a)) (run [] r) a b)).sum + pool work (b - a) := by
  rw [split_range_pay_exact_conservation _ h r ks nd known done, pool_funded]
  have pos : 0 < pool work (b - a) := by simp only [pool, work]; omega
  exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add pos⟩

#guard pool work 4 == 40 && pool (funded 1003 4) 4 == 1000 && (funded 1003 4).leaf == 50

/-! ## A race

Batches 3 to 6 settle together. A prover claims everything and does nothing, another sends no proofs, and two share the work with one race between them. -/

private def race : Round Nat :=
  (spanJobs 3 7).map (.claim 66) ++ (spanJobs 3 7).map (.submit 77 · false) ++
    [.submit 1 (.leaf 3) true, .submit 2 (.leaf 3) true, .submit 2 (.leaf 4) true, .submit 2 (.leaf 5) true, .submit 1 (.leaf 6) true,
     .submit 1 (.merge 5 6 7) true, .submit 2 (.merge 4 5 6) true, .submit 2 (.merge 4 6 7) true, .submit 1 (.merge 3 4 7) true, .submit 2 (.decide 3 7) true]

#guard (tree 3 7).jobs.length == 7
-- The proof of 5 and 6 is good and somebody's, but the tree of 3 to 6 has none of just those two, so this settlement does not pay for it.
#guard who (run [] race) (.merge 5 6 7) == some 1 && !(spanJobs 3 7).contains (.merge 5 6 7)
#guard [1, 2, 66, 77].map (earned ⟨2, 8, 8⟩ (run [] race) 3 7) == [12, 28, 0, 0]
#guard pool ⟨2, 8, 8⟩ 4 == 40

#assert_std_axioms split_is_most_divided tree_depth aligned_in_every_tree dyadic_tree_race_liveness spam_stops_nobody
  a_lease_nobody_ends_stops_everybody split_range_pay_exact_conservation never_overdrawn sybil_split_neutrality funded_pay_within_fees

end PanZk.Zkvm.SplitRangeProverMarket
