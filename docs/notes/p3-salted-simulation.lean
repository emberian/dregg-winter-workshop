-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Privacy

/-!
S03 in the independent-label hybrid. The tape may be selected by deterministic
replay from the measured view. See p3-salted-simulation.md for the hypotheses
needed to instantiate this hybrid and connect it to a cryptographic game.
-/
namespace Dreggference.Evm.P3Privacy.Salted
set_option autoImplicit false

variable {m n b v h q : Nat} {T O : Type}

/-- One externally fixed challenge tape, with its algebraic hypotheses.
The output test may use the entire measured view. None drops inconsistent
replays and any packet withheld by the screen. -/
structure Fiber (T O : Type) (m n b v h q : Nat) where
  maps : T → Maps b v h q
  release : T → View m n h q → Option O

structure Source (T : Type) (m n v : Nat) where
  gate : T → Gate m n
  offset : T → Fields m n → BitVec v

variable (f : Fiber T O m n b v h q) (w : Source T m n v)
variable (coins : List (Coins m n b v q))

def successful (ts : List T) : List O :=
  ts.flatMap fun t =>
    (coins.map (real (w.gate t) (f.maps t) (w.offset t))).filterMap (f.release t)

def simulated (ts : List T) : List O :=
  ts.flatMap fun t =>
    (coins.map (sim (f.maps t))).filterMap (f.release t)

/-- Multiplicities across all passing transcript fibers. No independence
between the release predicate and algebraic observations is required. -/
theorem replay (distinct : coins.Nodup) (full : ∀ r, r ∈ coins) (ts : List T) :
    (successful f w coins ts).Perm (simulated f coins ts) := by
  induction ts with
  | nil => exact List.Perm.nil
  | cons t ts ih =>
    have hp := P3Privacy.exact (w.gate t) (f.maps t) (w.offset t) id coins distinct full
    simp only [Function.id_comp] at hp
    simp only [successful, simulated, List.flatMap_cons] at *
    exact (hp.filterMap (f.release t)).append ih

/-- Pointwise implementation obligation. A publishing run has one
consistent replay. A withheld run has none. -/
def Implements (ts : List T) (run : Coins m n b v q → Option O) : Prop :=
  ∀ r, ts.filterMap (fun t => f.release t (real (w.gate t) (f.maps t) (w.offset t) r))
    = (run r).toList

private theorem commute (a b c d : List O) (ih : d.Perm (b ++ c)) :
    (a ++ d).Perm (b ++ (a ++ c)) := by
  apply (ih.append_left a).trans
  simp only [← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem regroup (ts : List T) :
    (successful f w coins ts).Perm
      (coins.flatMap fun r => ts.filterMap fun t =>
        f.release t (real (w.gate t) (f.maps t) (w.offset t) r)) := by
  have move (x : Coins m n b v q) (xs : List (Coins m n b v q)) (us : List T) :
      (successful f w (x :: xs) us).Perm
        ((us.filterMap fun t => f.release t (real (w.gate t) (f.maps t) (w.offset t) x))
          ++ successful f w xs us) := by
    induction us with
    | nil => simp [successful]
    | cons t us ih =>
      simp only [successful, List.flatMap_cons, List.map_cons, List.filterMap_cons] at *
      cases f.release t (real (w.gate t) (f.maps t) (w.offset t) x)
      · exact commute _ _ _ _ ih
      · exact List.Perm.cons _ (commute _ _ _ _ ih)
  induction coins with
  | nil => simp [successful]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact (move x xs ts).trans (ih.append_left _)

private theorem linked (ts : List T) (run : Coins m n b v q → Option O)
    (link : Implements f w ts run) :
    (successful f w coins ts).Perm (coins.filterMap run) := by
  apply (regroup f w coins ts).trans
  unfold Implements at link
  simp only [link]
  induction coins with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filterMap_cons]
    cases run x
    · exact ih
    · exact List.Perm.cons _ ih

theorem screened (distinct : coins.Nodup) (full : ∀ r, r ∈ coins)
    (ts : List T) (w' : Source T m n v) (run run' : Coins m n b v q → Option O)
    (link : Implements f w ts run) (link' : Implements f w' ts run') :
    (coins.filterMap run).Perm (coins.filterMap run') ∧
    coins.length - (coins.filterMap run).length =
      coins.length - (coins.filterMap run').length := by
  have p := ((linked f w coins ts run link).symm.trans (replay f w coins distinct full ts)).trans
    ((linked f w' coins ts run' link').symm.trans (replay f w' coins distinct full ts)).symm
  exact ⟨p, by rw [p.length_eq]⟩

/-- One uniform attempt, with one common observable refusal symbol. -/
def outcomes {C : Type} (cs : List C) (run : C → Option O) : List (Option O) :=
  let passed := cs.filterMap run
  passed.map some ++ List.replicate (cs.length - passed.length) none

/-- Full ordered traces. Sampling all attempts in advance keeps the
multiplicities of early successes correct under a stopping rule. -/
def traces (xs : List (Option O)) : Nat → List (List (Option O))
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (traces xs k).map (x :: ·)

private theorem products {xs ys : List (Option O)} (p : xs.Perm ys) (k : Nat) :
    (traces xs k).Perm (traces ys k) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [traces, traces]
    apply (p.flatMap_right (fun x => (traces xs k).map (x :: ·))).trans
    suffices ∀ zs : List (Option O),
        (zs.flatMap fun x => (traces xs k).map (x :: ·)).Perm
          (zs.flatMap fun x => (traces ys k).map (x :: ·)) from this ys
    intro zs
    induction zs with
    | nil => exact List.Perm.nil
    | cons z zs ht =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (ih.map (z :: ·)).append ht

/-- Any deterministic observation of k independent attempts, including
the retry count and the first released packet. Time and failure subtypes
are outside the observation model. -/
theorem retries {R : Type} (distinct : coins.Nodup) (full : ∀ r, r ∈ coins)
    (ts : List T) (w' : Source T m n v) (run run' : Coins m n b v q → Option O)
    (link : Implements f w ts run) (link' : Implements f w' ts run')
    (k : Nat) (observe : List (Option O) → R) :
    ((traces (outcomes coins run) k).map observe).Perm
      ((traces (outcomes coins run') k).map observe) := by
  obtain ⟨p, counts⟩ := screened f w coins distinct full ts w' run run' link link'
  apply List.Perm.map
  apply products
  unfold outcomes
  simp only [counts]
  exact (p.map some).append (List.Perm.refl _)

/-- A finite adaptive classical observer. Fix its private coins first. -/
inductive Observer (A D R : Type) where
  | done : R → Observer A D R
  | ask : A → (D → Observer A D R) → Observer A D R

variable {A D R : Type}

def Observer.run (H : A → D) : Observer A D R → R
  | .done r => r
  | .ask a k => (k (H a)).run H

def Observer.avoids (H : A → D) (hidden : A → Prop) : Observer A D R → Prop
  | .done _ => True
  | .ask a k => ¬ hidden a ∧ (k (H a)).avoids H hidden

/-- Check hits only in the game where omitted salt inputs are unused. -/
theorem untilHit (H H' : A → D) (hidden : A → Prop)
    (agree : ∀ a, ¬ hidden a → H a = H' a) (o : Observer A D R)
    (safe : o.avoids H hidden) : o.run H = o.run H' := by
  induction o with
  | done => rfl
  | ask a k ih =>
    rw [Observer.avoids] at safe
    rw [Observer.run, Observer.run, ← agree a safe.1]
    exact ih (H a) safe.2

end Dreggference.Evm.P3Privacy.Salted
#print axioms Dreggference.Evm.P3Privacy.Salted.screened
#print axioms Dreggference.Evm.P3Privacy.Salted.untilHit
#print axioms Dreggference.Evm.P3Privacy.Salted.retries
