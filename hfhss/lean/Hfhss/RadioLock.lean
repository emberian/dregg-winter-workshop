import Std

/-!
# A one-scalar certificate for a discretized radio head

Inspired by Arola-Fernández, Khadraoui and Arenas (arXiv:2611.13146,
equations 10–12). Use the squared bandwidth s as the unknown. Each context
item contributes a scaled numerator a and a strictly positive squared
detuning b+1. These are **new integer semantics** with termwise flooring.
They need no floating-point equality test. The verifier checks the greatest
grid point still reaching a fixed positive target, or silence below it.

The inputs must be derived from the committed computation separately.
This checks neither that derivation nor the value readout. No Bonsai layer
uses this rule. Storage is a constant number of arbitrary-precision integers.
-/
namespace Hfhss.RadioLock
abbrev Term := Nat × Nat

def power (t : Term) (s : Nat) := t.1 / (t.2 + 1 + s)

def mass (ts : List Term) (s : Nat) := (ts.map fun t => power t s).sum

theorem falls (ts : List Term) {s u : Nat} (h : s ≤ u) :
    mass ts u ≤ mass ts s := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (Nat.div_le_div_left (Nat.add_le_add_left h _) (by omega)) ih

theorem zeroAbove (ts : List Term) (s : Nat) (h : (ts.map Prod.fst).sum ≤ s) :
    mass ts s = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have z : power t s = 0 := Nat.div_eq_of_lt (by omega)
    change power t s + mass ts s = 0
    rw [z, ih (by omega), Nat.zero_add]

def scan (ts : List Term) (s : Nat) (init : Nat × Nat := (0,0)) : Nat × Nat :=
  ts.foldl (fun v t => (v.1 + power t s, v.2 + power t (s+1))) init

theorem scan_eq (ts : List Term) (s : Nat) (v : Nat × Nat) :
    scan ts s v = (v.1 + mass ts s, v.2 + mass ts (s+1)) := by
  induction ts generalizing v with
  | nil => simp [scan,mass]
  | cons t ts ih =>
    rw [show scan (t :: ts) s v = scan ts s (v.1 + power t s, v.2 + power t (s+1)) from rfl, ih]
    simp [mass, Nat.add_assoc]

/-- None denotes a silent head. A zero-width lock is a distinct grid outcome. -/
def check (ts : List Term) (threshold : Nat) : Option Nat → Bool
  | none => (scan ts 0).1 < threshold
  | some s =>
    let (a,b) := scan ts s
    decide (threshold ≤ a ∧ b < threshold)

theorem at_lock (ts : List Term) (T s : Nat) :
    check ts T (some s) = true ↔ T ≤ mass ts s ∧ mass ts (s+1) < T := by
  simp [check,scan_eq]

theorem at_silence (ts : List Term) (T : Nat) :
    check ts T none = true ↔ mass ts 0 < T := by
  simp [check,scan_eq]

theorem unique (ts : List Term) (T : Nat) (v w : Option Nat)
    (hv : check ts T v = true) (hw : check ts T w = true) : v = w := by
  cases v <;> cases w <;> simp only [at_lock,at_silence] at hv hw
  · rfl
  · rename_i u
    have := falls ts (Nat.zero_le u)
    omega
  · rename_i s
    have := falls ts (Nat.zero_le s)
    omega
  · rename_i s u
    have a := @falls ts (s+1) u
    have b := @falls ts (u+1) s
    congr 1
    omega

theorem exists_certificate (ts : List Term) (T : Nat) (pos : 0 < T) :
    ∃ v, check ts T v = true := by
  suffices step : ∀ s, mass ts s < T → ∃ v, check ts T v = true by
    exact step _ (by rw [zeroAbove ts _ (Nat.le_refl _)]; exact pos)
  intro s
  induction s with
  | zero => exact fun h => ⟨none,(at_silence _ _).mpr h⟩
  | succ s ih =>
    intro h
    by_cases h' : mass ts s < T
    · exact ih h'
    · exact ⟨some s,(at_lock _ _ _).mpr ⟨by omega,h⟩⟩

example : check [(60,1),(60,1)] 30 (some 2) = true := by decide
example : check [(60,1),(60,1)] 30 (some 1) = false := by decide
example : check [(60,1),(60,1)] 61 none = true := by decide
example : check [(60,1),(60,1)] 60 (some 0) = true := by decide
#print axioms scan_eq
#print axioms unique
#print axioms exists_certificate
end Hfhss.RadioLock
