-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3HidingWords

/-!
# The S03 hiding checker as it runs

`P3HidingPlan.s03_hiding_plan` takes `acceptsPlan pl (s03Free pub) …` as its
one hypothesis. This module states that hypothesis in the form the executable
`s03-hiding-check` (P3HidingRunMain.lean) evaluates:

* **The spare words, tabulated.** `s03Free pub w` builds the gate list and its
  word set at every call, since compiled code applies it with both arguments.
  `s03FreeArr pub` builds them once and lists the 65,536 answers;
  `readFree_s03`: reading that array is `s03Free pub`.
* **The conjuncts, named.** `planChecks` lists the five checks of
  `acceptsPlan` (the gate point's length, `quietOK`, `highOK`, `lowOK`, the
  wire check with its raw columns computed on machine words,
  `P3HidingWords.wiresW`) as thunks, so that a run times each one and a refusal
  names its check; `acceptsPlan_checks`: `acceptsPlan` is their conjunction.

`s03_hiding_checked` is the S03 hiding theorem whose hypothesis is that every
check of `planChecks` at the tabulated spare words returns `true`.
-/
namespace Dreggference.Evm.P3HidingRun
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingOpening Dreggference.Evm.P3HidingCert
open Dreggference.Evm.P3HidingWeights Dreggference.Evm.P3HidingPlan Dreggference.Evm.P3Privacy
open Dreggference.Evm.P3HidingWords (wiresW wiresW_eq)

/-- The spare words of S03 as an array: the gates' word set built once. -/
def s03FreeArr (pub : List (BitVec 64)) : Array Bool :=
  let set := Std.HashSet.ofList (readWords (P3S03Graph.gates pub))
  Array.ofFn (n := 65536) fun w => !maskWord P3S03Program.maskAt 71 w.val && !set.contains w.val

/-- A table of answers read as a predicate: `false` past its end. -/
def readFree (a : Array Bool) (w : Nat) : Bool := a.getD w false

theorem readFree_ofFn (n w : Nat) (m : Nat → Bool) (S : Std.HashSet Nat) :
    readFree (Array.ofFn (n := n) fun w => !m w.val && !S.contains w.val) w =
      (decide (w < n) && !m w && !S.contains w) := by
  unfold readFree
  rw [Array.getD_eq_getD_getElem?]
  by_cases h : w < n
  · rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn,
      Option.getD_some, decide_eq_true h, Bool.true_and]
  · rw [Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega), Option.getD_none,
      decide_eq_false h, Bool.false_and, Bool.false_and]

/-- **The tabulated spare words are `s03Free`.** -/
theorem readFree_s03 (pub : List (BitVec 64)) : readFree (s03FreeArr pub) = s03Free pub := by
  funext w
  exact readFree_ofFn _ _ _ _

/-- The checks of `acceptsPlan`, named, each a thunk. -/
def planChecks (pl : Plan) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F) :
    List (String × (Unit → Bool)) :=
  [("gate point has 22 coordinates", fun _ => u.length == 22),
   ("quietOK", fun _ => pl.cert.quietOK free (rowsOf v ood selected) low),
   ("highOK", fun _ => pl.cert.highOK free (rowsOf v ood selected)),
   ("lowOK", fun _ => pl.cert.lowOK free low),
   ("wires", fun _ => wiresW pl (weightArray basis pub u g e) v)]

/-- **`acceptsPlan` is the conjunction of `planChecks`.** -/
theorem acceptsPlan_checks (pl : Plan) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F) :
    acceptsPlan pl free basis pub u g e v ood selected low =
      (planChecks pl free basis pub u g e v ood selected low).all fun c => c.2 () := by
  unfold acceptsPlan planChecks
  simp only [wiresW_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- **Hiding at one S03 tape, for a plan every check of `planChecks` accepts
at the tabulated spare words.** The hypothesis is what `s03-hiding-check`
evaluates. -/
theorem s03_hiding_checked (pl : Plan) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (ok : ((planChecks pl (readFree (s03FreeArr pub)) basis pub u g e v ood selected low).all
      fun c => c.2 ()) = true)
    {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) (plain : P3GatePrivacy.Vec 3)
    (messages : P3GatePrivacy.Vec 3 → P3GatePrivacy.Vec 68)
    (offset : Fields (192*3) (192*68) → BitVec s03.bits)
    {O : Type} (observe : View (192*3) (192*68)
      (192 * (512 + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) → O)
    (coins : List (Coins (192*3) (192*68) s03.bits s03.bits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed s03 (s03Free pub) c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) := by
  rw [← acceptsPlan_checks, readFree_s03] at ok
  exact s03_hiding_plan pl basis pub u g e v ood selected low ok h₀ h₁ plain messages offset observe
    coins distinct full

end Dreggference.Evm.P3HidingRun

open Dreggference.Evm.P3HidingRun in
#assert_std_axioms readFree_s03 acceptsPlan_checks s03_hiding_checked
