-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.JsonRead

/-! # Scalar states of the public HTTPS JSON reader

The code of the numeric part of the scanner is the state of
`WitnessedCall.numStep` plus eleven. Literal prefixes use the lower codes,
with a common accepting code. The accepting predicate below is used at
both a delimiter and EOF. -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.WitnessedCall

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def nonzeroDigit (b : Nat) : Bool := decide (49 ≤ b) && decide (b ≤ 57)
def digit (b : Nat) : Bool := decide (b = 48) || nonzeroDigit b
def expByte (b : Nat) : Bool := decide (b = 101) || decide (b = 69)

def starts (b : Nat) : Bool :=
  (digit b || decide (b = 45)) || ((decide (b = 116) || decide (b = 102)) || decide (b = 110))

def initial (b : Nat) : Nat :=
  if b = 116 then 1 else if b = 102 then 5 else if b = 110 then 9
  else if b = 45 then 12 else if b = 48 then 13 else 14

/-- The guard and the parallel state selection of `jsonScalarDfa`. The
fallback 19 has meaning only when the guard is true. -/
def advance (k b : Nat) : Bool × Nat :=
  let go2 := decide (k = 1) && decide (b = 114)
  let go3 := decide (k = 2) && decide (b = 117)
  let go4 := ((decide (k = 3) && decide (b = 101)) || (decide (k = 8) && decide (b = 101))) ||
    (decide (k = 11) && decide (b = 108))
  let go6 := decide (k = 5) && decide (b = 97)
  let go7 := decide (k = 6) && decide (b = 108)
  let go8 := decide (k = 7) && decide (b = 115)
  let go10 := decide (k = 9) && decide (b = 117)
  let go11 := decide (k = 10) && decide (b = 108)
  let go13 := decide (k = 12) && decide (b = 48)
  let go14 := (decide (k = 12) && nonzeroDigit b) || (decide (k = 14) && digit b)
  let go15 := (decide (k = 13) || decide (k = 14)) && decide (b = 46)
  let go16 := (decide (k = 15) || decide (k = 16)) && digit b
  let go17 := ((decide (k = 13) || decide (k = 14)) || decide (k = 16)) && expByte b
  let go18 := decide (k = 17) && (decide (b = 43) || decide (b = 45))
  let go19 := ((decide (k = 17) || decide (k = 18)) || decide (k = 19)) && digit b
  ( (((go2 || go3) || (go4 || go6)) || ((go7 || go8) || (go10 || go11))) ||
      (((go13 || go14) || (go15 || go16)) || ((go17 || go18) || go19)),
    if go2 then 2 else if go3 then 3 else if go4 then 4 else if go6 then 6 else
    if go7 then 7 else if go8 then 8 else if go10 then 10 else if go11 then 11 else
    if go13 then 13 else if go14 then 14 else if go15 then 15 else if go16 then 16 else
    if go17 then 17 else if go18 then 18 else 19 )

def accepts (k : Nat) : Bool :=
  (decide (k = 4) || (decide (k = 13) || decide (k = 14))) ||
    (decide (k = 16) || decide (k = 19))

inductive ScalarPrefix : Nat → Bytes → Prop
  | t : ScalarPrefix 1 [116]
  | tr : ScalarPrefix 2 [116,114]
  | tru : ScalarPrefix 3 [116,114,117]
  | yes : ScalarPrefix 4 [116,114,117,101]
  | f : ScalarPrefix 5 [102]
  | fa : ScalarPrefix 6 [102,97]
  | fal : ScalarPrefix 7 [102,97,108]
  | fals : ScalarPrefix 8 [102,97,108,115]
  | no : ScalarPrefix 4 [102,97,108,115,101]
  | n : ScalarPrefix 9 [110]
  | nu : ScalarPrefix 10 [110,117]
  | nul : ScalarPrefix 11 [110,117,108]
  | null : ScalarPrefix 4 [110,117,108,108]
  | number {l : Bytes} {s : Nat} (bounds : 1 ≤ s ∧ s ≤ 8)
      (bytes : l.all isNumByte = true) (run : l.foldl numStep 0 = s) : ScalarPrefix (s + 11) l

theorem start_prefix {b : Nat} (h : starts b = true) : ScalarPrefix (initial b) [b] := by
  simp only [starts, digit, nonzeroDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ((h | h) | h)
  · subst b; exact .number (s := 2) (by decide) rfl rfl
  · simp [initial, show b ≠ 116 by omega, show b ≠ 102 by omega, show b ≠ 110 by omega,
      show b ≠ 45 by omega, show b ≠ 48 by omega]
    apply ScalarPrefix.number (s := 3) (by decide)
    · simp [isNumByte, show 48 ≤ b by omega, h.2]
    · simp [numStep, show b ≠ 45 by omega, show b ≠ 48 by omega, show 48 ≤ b by omega, h.2]
  · subst b; exact .number (s := 1) (by decide) rfl rfl
  · subst b; exact .t
  · subst b; exact .f
  · subst b; exact .n

private theorem number_step {s b : Nat} (hs : 1 ≤ s ∧ s ≤ 8)
    (h : (advance (s + 11) b).1 = true) :
    isNumByte b = true ∧ (1 ≤ numStep s b ∧ numStep s b ≤ 8) ∧
      (advance (s + 11) b).2 = numStep s b + 11 := by
  have cases_s : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases cases_s with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ <;> subst s <;>
    simp [advance, digit, nonzeroDigit, expByte, numStep, isNumByte] at h ⊢ <;>
    (repeat' split) <;> omega

theorem ScalarPrefix.step {k b : Nat} {l : Bytes} (p : ScalarPrefix k l)
    (h : (advance k b).1 = true) : ScalarPrefix (advance k b).2 (l ++ [b]) := by
  cases p with
  | number bounds bytes run =>
    obtain ⟨hb, hbounds, next⟩ := number_step bounds h
    rw [next]
    exact .number hbounds (by simp [bytes, hb]) (by simp [run])
  | yes | no | null => simp [advance] at h
  | _ =>
    simp [advance] at h
    subst b
    first | exact .tr | exact .tru | exact .yes | exact .fa | exact .fal | exact .fals |
      exact .no | exact .nu | exact .nul | exact .null

/-- Agreement with the existing canonical serialization, including the
number lexeme itself. -/
theorem ScalarPrefix.canonical {k : Nat} {l : Bytes} (p : ScalarPrefix k l)
    (h : accepts k = true) : ∃ v : JVal, v.NumsOk ∧ ser v = l := by
  cases p with
  | yes => exact ⟨.bool true, trivial, rfl⟩
  | no => exact ⟨.bool false, trivial, rfl⟩
  | null => exact ⟨.null, trivial, rfl⟩
  | number bounds bytes run =>
    refine ⟨.num _, ?_, rfl⟩
    simp [JVal.NumsOk, numLexOk, bytes, run]
    simp [accepts] at h
    omega
  | _ => contradiction

theorem ScalarPrefix.read {k : Nat} {l : Bytes} (p : ScalarPrefix k l)
    (h : accepts k = true) : ∃ v, readJson l = some v := by
  obtain ⟨v, ok, rfl⟩ := p.canonical h
  exact ⟨v, readJson_ser v ok⟩

#assert_std_axioms start_prefix ScalarPrefix.step ScalarPrefix.canonical ScalarPrefix.read
#print axioms ScalarPrefix.step
#print axioms ScalarPrefix.read

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
