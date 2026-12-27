-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningCompletion

/-!
# Select at most one start per verifier round

The prior log, including inverse edges, suffices to follow the prover
tree up to its output. From then on use the replay tape to silence all
intermediate absorptions, refills and Merkle queries. This also works on
paths which do not extend to a permutation, as required by Fits.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- The prover's result and the number of subsequent verifier calls.
The input is the chronological log. Absence means the prover is active. -/
def phase : Strategy Output → Log → Option (Output × Nat)
  | .done o, l => some (o,l.length)
  | .fwd _ _, [] | .inv _ _, [] => none
  | .fwd _ k, (_,y)::l => phase (k y) l
  | .inv _ k, (x,_)::l => phase (k x) l

theorem phase_after (A : Strategy Output) (p pinv : S → S) (tail : Log) :
    phase A ((A.run p pinv).2 ++ tail) = some ((A.run p pinv).1,tail.length) := by
  induction A with
  | done => rfl
  | fwd x k ih => exact ih _
  | inv y k ih => exact ih _

def markedAt (t : Tape) (n : Nat) : Bool := (t[n]?).any Prod.fst

def allow (r : Row) (A : Strategy Output) (l : Log) : Bool :=
  match phase A l.reverse with
  | none => true
  | some (o,n) => markedAt (tape r o) n

/-- During the prover's queries the supplied parser is unchanged.
Afterwards it only sees inputs at the scheduled starts. -/
def select (r : Row) (A : Strategy Output) (parse : Route) : Route :=
  fun l x => if allow r A l then parse l x else none

theorem select_after (r : Row) (A : Strategy Output) (p pinv : S → S)
    (parse : Route) (tail : Log) (x : S) :
    select r A parse (((A.run p pinv).2 ++ tail).reverse) x =
      if markedAt (tape r (A.run p pinv).1) tail.length then
        parse (((A.run p pinv).2 ++ tail).reverse) x else none := by
  simp only [select, allow, List.reverse_reverse, phase_after]

private theorem silent (route : Route) (B : Strategy Output) (l : Log) (a : Nat)
    (off : ∀ (more : Log) x, route (more ++ l) x = none) :
    Fits route B l a := by
  induction B generalizing l with
  | done => trivial
  | inv x k ih =>
    intro y
    apply ih
    intro more z
    simpa using off (more ++ [(y,x)]) z
  | fwd x k ih =>
    rw [Fits, show route l x = none from off [] x, cost, Nat.sub_zero]
    refine ⟨Nat.zero_le _,fun y => ih _ _ ?_⟩
    intro more z
    simpa using off (more ++ [(x,y)]) z

private theorem walk_fits (route : Route) (bs : Tape) (s : S) (k : Next) (l : Log) (a : Nat)
    (bound : paid bs ≤ a)
    (off : ∀ (more : Log) x, markedAt bs more.length = false → route (more ++ l) x = none) :
    Fits route (walk bs s k) l a := by
  induction bs generalizing s k l a with
  | nil => exact silent _ _ _ _ (fun more x => off more x (by simp [markedAt]))
  | cons b bs ih =>
    obtain ⟨flag,w⟩ := b
    let x := argument s w
    have cost_le : cost (route l x) + paid bs ≤ a := by
      cases flag with
      | false =>
        have h : route l x = none := off [] x rfl
        rw [h, cost, Nat.zero_add]
        exact bound
      | true =>
        rw [paid] at bound
        cases route l x <;> simp only [cost] <;> omega
    rw [walk, Fits]
    refine ⟨by change cost (route l x) ≤ a; omega, ?_⟩
    intro y
    apply ih
    · change paid bs ≤ a - cost (route l x)
      omega
    intro more z hz
    have h := off (more ++ [(x,y)]) z (by
      simp only [List.length_append, List.length_singleton, markedAt, List.getElem?_cons_succ]
      exact hz)
    simpa only [List.append_assoc, List.singleton_append] using h

theorem fits_mono (route : Route) (B : Strategy Output) (l : Log) (a b : Nat)
    (h : Fits route B l a) (hle : a ≤ b) : Fits route B l b := by
  induction B generalizing l a b with
  | done => trivial
  | inv x k ih => exact fun y => ih _ _ _ _ (h y) hle
  | fwd x k ih =>
    exact ⟨Nat.le_trans h.1 hle, fun y => ih _ _ _ _ (h.2 y) (Nat.sub_le_sub_right hle _)⟩

private theorem finish_fits (r : Row) (hr : r.shapeOk = true) (A : Strategy Output)
    (m : Merkle) (pre q : Nat) (ha : A.Within q) (route : Route) (l : Log)
    (off : ∀ (more : Log) x, allow r A more = false → route (more ++ l) x = none) :
    Fits route (finish (complete r pre m) A) l (q + openRounds r) := by
  induction A generalizing l q with
  | done o =>
    rw [finish, complete]
    split
    · exact walk_fits _ _ _ _ _ _ (by rw [tape_paid r hr]; omega) fun more x h =>
        off more x (by simp only [allow, phase, List.length_reverse]; exact h)
    · trivial
  | inv x k ih =>
    cases q with
    | zero => exact False.elim ha
    | succ q =>
      intro y
      apply fits_mono route _ _ (q + openRounds r) _ _ (by omega)
      apply ih y q (ha y)
      intro more z hz
      have h := off (more ++ [(y,x)]) z (by
        simp only [allow, List.reverse_append, List.reverse_singleton, List.singleton_append, phase]
        exact hz)
      simpa using h
  | fwd x k ih =>
    cases q with
    | zero => exact False.elim ha
    | succ q =>
      rw [finish, Fits]
      have c : cost (route l x) ≤ 1 := by cases route l x <;> simp [cost]
      refine ⟨by omega, ?_⟩
      intro y
      have off' (more : Log) (z : S) (hz : allow r (k y) more = false) :
          route (more ++ (x,y) :: l) z = none := by
        have h := off (more ++ [(x,y)]) z (by
          simp only [allow, List.reverse_append, List.reverse_singleton, List.singleton_append, phase]
          exact hz)
        simpa using h
      exact fits_mono route _ _ _ _ (ih y q (ha y) _ off') (by omega)

/-- At most Q starts can be selected during the prover run, plus exactly
one available slot for each of the verifier's interactive rounds. -/
theorem select_fits (r : Row) (hr : r.shapeOk = true) (A : Strategy Output)
    (m : Merkle) (pre Q : Nat) (ha : A.Within Q) (parse : Route) :
    Fits (select r A parse) (finish (complete r pre m) A) [] (Q + openRounds r) := by
  apply finish_fits _ hr _ _ _ _ ha
  intro more x h
  simp [select,h]

#assert_std_axioms phase_after select_after select_fits
end Dsig.Spine.OpeningFs.Query.Schedule
