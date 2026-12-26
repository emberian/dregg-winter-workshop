import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Hfhss.BonsaiTrace
import Hfhss.BonsaiSampling

/-!
# A committed batch of 64 requests

The verifier fixes the batch and both parties' statements before drawing
two independent uniform offsets. Every request gets an audit, each layer
is scheduled once and exactly one of the 64 requests gets a complete replay.
The verifier can privately permute the frozen list first. Uniform marginals
require no assumption on that permutation. The 64 outcomes are correlated.

The transfer from a bad answer to sampling risk allows a provider to choose
its openings *after* learning the challenge. Only successful openings have to
bind to the committed inputs. The model, caller identity, authentic roots,
draw distribution and arithmetic agreement remain external premises.
-/
namespace Hfhss.BonsaiPolicy
open BonsaiSampling BonsaiTrace

abbrev Slot := Fin 64

/-- Offsets, in order, for layer and escalation. -/
def schedule (row a b : Slot) : Slot × Slot := (row + a, row + b)

def undo (goal shift : Slot) : Slot :=
  ⟨(goal.val + 64 - shift.val) % 64, by omega⟩

theorem undo_right (x y : Slot) : undo x y + y = x := by
  apply Fin.ext
  simp only [Fin.add_def, undo]
  omega

theorem undo_left (x y : Slot) : y + undo x y = x := by
  apply Fin.ext
  simp only [Fin.add_def, undo]
  omega

theorem recover (x y : Slot) : undo (x + y) x = y := by
  apply Fin.ext
  simp only [Fin.add_def, undo]
  omega

/-- A fixed request receives each possible pair of words exactly once
across the 4096 offset pairs. -/
theorem one_preimage (row i j a b : Slot) :
    schedule row a b = (i,j) ↔ a = undo i row ∧ b = undo j row := by
  simp only [schedule, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨(recover _ _).symm,(recover _ _).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨undo_left _ _,undo_left _ _⟩

theorem assigned_once (i a row : Slot) :
    row + a = i ↔ row = undo i a := by
  apply Iff.intro
  · rintro rfl
    apply Fin.ext
    simp only [Fin.add_def,undo]
    omega
  · rintro rfl
    exact undo_right _ _

def pass (jobs : Slot → Job) (row a b : Slot) : Bool :=
  accept (jobs row) (schedule row a b).1 (schedule row a b).2

/-- Even if only one error per request survives, a *persistent* wrong
layer cannot pass the whole batch, regardless of the offsets. -/
theorem fixed_layer (jobs : Slot → Job) (i a b : Slot)
    (bad : ∀ row, jobs row i = true) :
    pass jobs (undo i a) a b = false := by
  simp only [pass, schedule, undo_right]
  cases h : accept (jobs (undo i a)) i (undo i a + b) with
  | false => rfl
  | true =>
    have g : jobs (undo i a) i = false := by
      by_cases he : undo i a + b = 0
      · rw [he] at h
        exact (full_iff _ _ |>.mp h) i
      · exact (single_iff _ _ _ he).mp h
    rw [bad] at g
    contradiction

/-- Changing the faulty layer each time also fails if every job is faulty. -/
theorem moving_fault (jobs : Slot → Job) (a b : Slot)
    (bad : ∀ row, badCount (jobs row) ≠ 0) :
    pass jobs (undo 0 b) a b = false := by
  simp only [pass, schedule, undo_right]
  apply Bool.eq_false_iff.mpr
  intro h
  exact bad _ ((clean_iff _).mpr ((full_iff _ _).mp h))

section Chain
variable {S T H : Type} {k : Nat} [DecidableEq H] [DecidableEq T]
variable (M : Plan 64 k S T H) (p : Pins 64 k T H)

/-- A selected edge must have a valid opening, along with the embedding
and terminal checks. The terminal preimage may depend on the challenge. -/
def CanOpen (i : Slot) : Prop :=
  Matches M p 0 ∧
  (∃ z, Binds M p (Fin.last 64) z ∧
    M.boundary (Fin.last 64) z = p.layers (Fin.last 64) ∧ Readout M p z) ∧
  ∃ x, Binds M p i.castSucc x ∧ referee M p i (some x) = some true

omit [DecidableEq T] in
theorem all_open_exact (ok : ∀ i, CanOpen M p i) : Exact M p := by
  have good : ∀ j, Matches M p j := by
    refine Fin.induction (ok 0).1 ?_
    intro i prev
    obtain ⟨x,bind,opened⟩ := (ok i).2.2
    obtain ⟨hx,hy⟩ := (referee_pass M p i x).mp opened
    rw [bind hx prev, ← replay_succ] at hy
    exact hy
  obtain ⟨z,bind,opened,output⟩ := (ok 0).2.1
  rw [bind opened (good _)] at output
  exact ⟨good,output⟩

/-- An arbitrary strategy that passes only after successful independent replay.
False includes unavailable, malformed, late, divergent and rejected answers. -/
def Checked (strategy : Slot → Slot → Bool) : Prop :=
  ∀ i e, strategy i e = true →
    if e = 0 then locate M p = .pass else CanOpen M p i

def countWins (strategy : Slot → Slot → Bool) : Nat :=
  ((List.finRange 64).flatMap fun e => (List.finRange 64).map fun i =>
    strategy i e).countP id

private theorem monoWins (f g : Slot → Slot → Bool)
    (h : ∀ i e, f i e = true → g i e = true) : countWins f ≤ countWins g := by
  have step (is : List Slot) (e : Slot) :
      (is.map fun i => f i e).countP id ≤ (is.map fun i => g i e).countP id := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      simp only [List.map_cons,List.countP_cons,id_eq]
      specialize h i e
      split <;> split <;> first | contradiction | omega | solve_by_elim
  unfold countWins
  generalize List.finRange 64 = xs
  suffices aux : ∀ es : List Slot,
      (es.flatMap fun e => xs.map fun i => f i e).countP id ≤
      (es.flatMap fun e => xs.map fun i => g i e).countP id from aux xs
  intro es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.flatMap_cons,List.countP_append]
    exact Nat.add_le_add (step xs e) ih

/-- No fixed, well-formed global trace supplied by the provider is needed.
The set of indices that can be opened is determined by the pinned claim. -/
theorem adaptive_openings (strategy : Slot → Slot → Bool) (run : Checked M p strategy)
    (agree : BatchAgrees M p) (wrong : ¬Exact M p) :
    countWins strategy ≤ 3969 := by
  classical
  let bad : Job := fun i => decide (¬ CanOpen M p i)
  have affected : badCount bad ≠ 0 := by
    intro h
    apply wrong
    apply all_open_exact
    intro i
    simpa [bad] using ((clean_iff _).mp h i)
  refine Nat.le_trans (monoWins strategy (accept bad) ?_) (affected_bound bad affected)
  intro i e win
  have opened := run i e win
  split at opened
  · exact (wrong ((locate_pass_iff M p agree).mp opened)).elim
  · rename_i he
    exact (single_iff bad i e he).mpr (by simp [bad,opened])

/-- An answer mismatch against *one fixed causal execution plan* is a
special case of trace inconsistency. The same tokens with a different
committed trace were already covered by adaptive_openings. -/
theorem substituted_answer (q : Pins 64 k T H) (causal : Causal M)
    (reference : Exact M q) (different : p.answer ≠ q.answer)
    (strategy : Slot → Slot → Bool) (run : Checked M p strategy)
    (agree : BatchAgrees M p) : countWins strategy ≤ 3969 := by
  apply adaptive_openings M p strategy run agree
  exact fun h => different (exact_unique_answer M p q causal h reference)

/-- A batch accepting everywhere has at least one exact trace, including
the readout. This does not establish that *every* job is exact. -/
theorem one_exact_request (plans : Slot → Plan 64 k S T H)
    (pins : Slot → Pins 64 k T H)
    (strategies : Slot → Slot → Slot → Bool)
    (runs : ∀ r, Checked (plans r) (pins r) (strategies r))
    (agree : ∀ r, BatchAgrees (plans r) (pins r)) (a b : Slot)
    (all : ∀ r, strategies r (schedule r a b).1 (schedule r a b).2 = true) :
    Exact (plans (undo 0 b)) (pins (undo 0 b)) := by
  have full := runs (undo 0 b) _ _ (all (undo 0 b))
  simp only [schedule, undo_right, ite_true] at full
  exact (locate_pass_iff _ _ (agree _)).mp full

/-- The two preimages disclosed on a spot challenge are the complete
prefixes at the selected and terminal boundaries. -/
structure Opening (S : Type) where
  input : S
  terminal : S

/-- Escalation derives the entire trace from the signed pins. A spot check
needs both endpoints, including the token draws and the logit digest. -/
def screen (supply : Slot → Slot → Option (Opening S)) (i e : Slot) : Bool :=
  if e = 0 then
    match locate M p with
    | .pass => true
    | _ => false
  else
    match supply i e with
    | none => false
    | some q =>
      decide (M.boundary 0 (M.embed p.answer) = p.layers 0) &&
      decide (M.boundary (Fin.last 64) q.terminal = p.layers (Fin.last 64)) &&
      decide ((∀ j, (M.head q.terminal).1 j = p.answer j) ∧
        (M.head q.terminal).2 = p.logits) &&
      decide (referee M p i (some q.input) = some true)

/-- Binding is local to the supplied preimages. The verifier checks the
openings and execution, independently of that assumption. -/
def Bound (supply : Slot → Slot → Option (Opening S)) : Prop :=
  ∀ i e q, supply i e = some q →
    Binds M p i.castSucc q.input ∧ Binds M p (Fin.last 64) q.terminal

/-- A collision for this pin needs two *different* states at the
same boundary, both opening the signed value. -/
def CollisionAt (j : Fin 65) : Prop :=
  ∃ x y, x ≠ y ∧ M.boundary j x = p.layers j ∧ M.boundary j y = p.layers j

omit [DecidableEq H] [DecidableEq T] in
theorem bound_of_no_collision (supply : Slot → Slot → Option (Opening S))
    (no : ¬∃ j, CollisionAt M p j) : Bound M p supply := by
  have bind (j : Fin 65) (x : S) : Binds M p j x := by
    intro openX matched
    apply Classical.byContradiction
    intro ne
    exact no ⟨j, x, replay M p.answer j, ne, openX, matched⟩
  exact fun _ _ _ _ => ⟨bind _ _,bind _ _⟩

/-- The verifier obtains a particular edge from the submitted opening.
This also pins the terminal state to its signed readout. -/
theorem canOpen_of_screen (supply : Slot → Slot → Option (Opening S))
    (bind : Bound M p supply) (i e : Slot) (full : e ≠ 0)
    (win : screen M p supply i e = true) : CanOpen M p i := by
  cases h : supply i e with
  | none => simp [screen, full, h] at win
  | some q =>
    simp only [screen, ite_eq_right full, h, Bool.and_eq_true, decide_eq_true_eq] at win
    obtain ⟨⟨⟨embed, last⟩, out⟩, edge⟩ := win
    obtain ⟨firstBind,lastBind⟩ := bind i e q h
    exact ⟨by simpa [Matches] using embed, ⟨q.terminal,lastBind,last,out⟩,
      q.input,firstBind,edge⟩

theorem screen_checked (supply : Slot → Slot → Option (Opening S))
    (bind : Bound M p supply) : Checked M p (screen M p supply) := by
  intro i e win
  by_cases full : e = 0
  · rw [ite_eq_left full]
    cases l : locate M p <;> simp_all only [screen, ite_eq_left, l, Bool.false_eq_true]
  · rw [ite_eq_right full]
    exact canOpen_of_screen M p supply bind i e full win

/-- A supplier who beats the adaptive bound on a wrong pin must
have opened a boundary in two different ways. -/
theorem screen_wins (supply : Slot → Slot → Option (Opening S))
    (agree : BatchAgrees M p) (wrong : ¬Exact M p) :
    countWins (screen M p supply) ≤ 3969 ∨ ∃ j, CollisionAt M p j := by
  by_cases h : ∃ j, CollisionAt M p j
  · exact .inr h
  · exact .inl (adaptive_openings M p _
      (screen_checked M p supply (bound_of_no_collision M p supply h)) agree wrong)

/-- Count **whole-batch** wins by the challenged row's layer and
escalation words. one_preimage proves this enumerates every offset pair
exactly once. The other 63 decisions need not be independent. -/
theorem batch_wins (plans : Slot → Plan 64 k S T H) (pins : Slot → Pins 64 k T H)
    (supply : Slot → Slot → Slot → Option (Opening S))
    (row : Slot) (agree : BatchAgrees (plans row) (pins row))
    (wrong : ¬Exact (plans row) (pins row)) :
    countWins (fun i e => decide (∀ r, screen (plans r) (pins r) (supply r)
      (schedule r (undo i row) (undo e row)).1
      (schedule r (undo i row) (undo e row)).2 = true)) ≤ 3969 ∨
      ∃ j, CollisionAt (plans row) (pins row) j := by
  rcases screen_wins (plans row) (pins row) (supply row) agree wrong with bound | col
  · left
    refine Nat.le_trans (monoWins _ _ ?_) bound
    intro i e win
    have hit := of_decide_eq_true win row
    simpa only [schedule, undo_left] using hit
  · exact .inr col

theorem screen_batch (plans : Slot → Plan 64 k S T H) (pins : Slot → Pins 64 k T H)
    (supply : Slot → Slot → Slot → Option (Opening S))
    (bind : ∀ r, Bound (plans r) (pins r) (supply r))
    (agree : ∀ r, BatchAgrees (plans r) (pins r)) (a b : Slot)
    (accepted : ∀ r, screen (plans r) (pins r) (supply r)
      (schedule r a b).1 (schedule r a b).2 = true) :
    Exact (plans (undo 0 b)) (pins (undo 0 b)) :=
  one_exact_request plans pins (fun r => screen (plans r) (pins r) (supply r))
    (fun r => screen_checked _ _ _ (bind r)) agree a b accepted

end Chain

open BonsaiTrace.Controls in
#tooth rejects_changed_prefix :
    screen toy correct (fun _ _ => some ⟨0,0⟩) 37 1 = true ∧
    screen toy correct (fun _ _ => some ⟨1,0⟩) 37 1 = false ∧
    screen toy correct (fun _ _ => some ⟨0,1⟩) 37 1 = false ∧
    screen toy substituted (fun _ _ => some ⟨0,1⟩) 37 1 = false := by decide

#assert_std_axioms bound_of_no_collision screen_wins batch_wins canOpen_of_screen screen_checked screen_batch rejects_changed_prefix
  substituted_answer one_exact_request adaptive_openings moving_fault fixed_layer one_preimage
end Hfhss.BonsaiPolicy
