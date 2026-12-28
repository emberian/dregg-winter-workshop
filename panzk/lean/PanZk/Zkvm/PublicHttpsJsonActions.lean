-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonGuards
import PanZk.Zkvm.PublicHttpsJsonTransitions

/-! # Complete case split for parser control on a successful logged step -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


/-- Names for disjoint actions of the installed scanner. -/
inductive Action where
  | space | obj | arr | str | scalar | emptyObj | key | emptyArr | elem
  | endKey | endValue | char | finishScalar | continueScalar | comma | endObj | endArr | colon
  deriving DecidableEq

def signals (V : Val) : List Bool := [
  bit V 293, bit V 307, bit V 308, bit V 309, bit V 310,
  bit V 332, bit V 333, bit V 350, bit V 352, bit V 409,
  bit V 411, bit V 415, bit V 437, bit V 439, bit V 582,
  bit V 583, bit V 584, bit V 608]

def Action.signals (a : Action) : List Bool := [
  decide (a = .space), decide (a = .obj), decide (a = .arr), decide (a = .str), decide (a = .scalar),
  decide (a = .emptyObj), decide (a = .key), decide (a = .emptyArr), decide (a = .elem), decide (a = .endKey),
  decide (a = .endValue), decide (a = .char), decide (a = .finishScalar), decide (a = .continueScalar), decide (a = .comma),
  decide (a = .endObj), decide (a = .endArr), decide (a = .colon)]

inductive Enabled (m : Heap) (x : SRec) (V : Val) : Action → Prop where
  | space (ws : skipSpace (cur x 1) (currentByte m x) = true) : Enabled m x V .space
  | obj (s : cur x 1 = 0#64) (b : currentByte m x = 123) : Enabled m x V .obj
  | arr (s : cur x 1 = 0#64) (b : currentByte m x = 91) : Enabled m x V .arr
  | str (s : cur x 1 = 0#64) (b : currentByte m x = 34) : Enabled m x V .str
  | scalar (s : cur x 1 = 0#64) (b : starts (currentByte m x) = true) : Enabled m x V .scalar
  | emptyObj (s : cur x 1 = 1#64) (b : currentByte m x = 125) : Enabled m x V .emptyObj
  | key (s : cur x 1 = 1#64 ∨ cur x 1 = 7#64) (b : currentByte m x = 34) : Enabled m x V .key
  | emptyArr (s : cur x 1 = 2#64) (b : currentByte m x = 93) : Enabled m x V .emptyArr
  | elem (s : cur x 1 = 2#64) (b : currentByte m x ≠ 93)
      (nw : white (currentByte m x) = false) : Enabled m x V .elem
  | endKey (s : cur x 1 = 3#64) (close : bit V 408 = true) (key : bit V 372 = true) :
      Enabled m x V .endKey
  | endValue (s : cur x 1 = 3#64) (close : bit V 408 = true) (key : bit V 372 = false) :
      Enabled m x V .endValue
  | char (s : cur x 1 = 3#64) (close : bit V 408 = false) : Enabled m x V .char
  | finishScalar (s : cur x 1 = 4#64) (del : delimiter (currentByte m x) = true) :
      Enabled m x V .finishScalar
  | continueScalar (s : cur x 1 = 4#64) (del : delimiter (currentByte m x) = false) :
      Enabled m x V .continueScalar
  | comma (s : cur x 1 = 5#64) (b : currentByte m x = 44) : Enabled m x V .comma
  | endObj (s : cur x 1 = 5#64) (b : currentByte m x = 125) : Enabled m x V .endObj
  | endArr (s : cur x 1 = 5#64) (b : currentByte m x = 93) : Enabled m x V .endArr
  | colon (s : cur x 1 = 6#64) (b : currentByte m x = 58) : Enabled m x V .colon

private theorem noOverlap {b : Nat} (h : starts b = true) : b ≠ 123 ∧ b ≠ 91 ∧ b ≠ 34 := by
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst b <;> contradiction

theorem Wiring.action (w : Wiring cell m sp x y V) (small : (cur x 1).toNat < 8) :
    ∃ a, Enabled m x V a ∧ signals V = a.signals := by
  have p := w.branches
  have u := w.stringBits
  have g := w.guards
  have eq : signals V = [
  bit V 293, bit V 307, bit V 308, bit V 309, bit V 310,
  bit V 332, bit V 333, bit V 350, bit V 352, bit V 409,
  bit V 411, bit V 415, bit V 437, bit V 439, bit V 582,
  bit V 583, bit V 584, bit V 608] := rfl
  simp only [p.space, p.obj, p.arr, p.str, p.scalar, p.emptyObj, p.key, p.emptyArr, p.elem, u.endKey, u.endValue, u.char, p.finishScalar, p.continueScalar, p.comma, p.endObj, p.endArr, p.colon, p.string, atState,
    activeAt, atByte] at eq
  have gate : bit V 408 = ((!skipSpace (cur x 1) (currentByte m x) &&
      decide (cur x 1 = 3#64)) && bit V 408) := by
    rw [p.close]
    simp only [atState, activeAt]
    cases skipSpace (cur x 1) (currentByte m x) <;> cases decide (cur x 1 = 3#64) <;> simp
  rw [gate] at eq
  by_cases skip : skipSpace (cur x 1) (currentByte m x) = true
  · refine ⟨.space, .space skip, ?_⟩
    rw [eq]
    simp [skip, Action.signals]
  have no : skipSpace (cur x 1) (currentByte m x) = false := by simpa using skip
  simp only [no, Bool.not_false, Bool.true_and] at eq
  have active : ∀ k, cur x 1 = k → atState m x k = true := by
    intro k e; unfold atState activeAt; rw [no, e]; simp
  have pc : cur x 1 = 0#64 ∨ cur x 1 = 1#64 ∨ cur x 1 = 2#64 ∨ cur x 1 = 3#64 ∨ cur x 1 = 4#64 ∨ cur x 1 = 5#64 ∨ cur x 1 = 6#64 ∨ cur x 1 = 7#64 := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  rcases pc with s|s|s|s|s|s|s|s
  · rcases g.value (active _ s) with b|b|b|b
    · refine ⟨.obj, .obj s b, ?_⟩; rw [eq]; simp [s, b, Action.signals] <;> rfl
    · refine ⟨.arr, .arr s b, ?_⟩; rw [eq]; simp [s, b, Action.signals] <;> rfl
    · refine ⟨.str, .str s b, ?_⟩; rw [eq]; simp [s, b, Action.signals] <;> rfl
    · obtain ⟨l,r,q⟩ := noOverlap b
      refine ⟨.scalar, .scalar s b, ?_⟩; rw [eq]; simp [s, b, l, r, q, Action.signals]
  · rcases g.first (active _ s) with b|b
    · refine ⟨.emptyObj, .emptyObj s b, ?_⟩; rw [eq]; simp [s, b, Action.signals]
    · refine ⟨.key, .key (.inl s) b, ?_⟩; rw [eq]; simp [s, b, Action.signals]
  · by_cases b : currentByte m x = 93
    · refine ⟨.emptyArr, .emptyArr s b, ?_⟩; rw [eq]; simp [s, b, Action.signals]
    · refine ⟨.elem, .elem s b (by simpa [skipSpace, s] using no), ?_⟩
      rw [eq]; simp [s, b, Action.signals]
  · cases close : bit V 408
    · refine ⟨.char, .char s close, ?_⟩; rw [eq]; simp [s, close, Action.signals]
    · cases k : bit V 372
      · refine ⟨.endValue, .endValue s close k, ?_⟩; rw [eq]; simp [s, close, k, Action.signals]
      · refine ⟨.endKey, .endKey s close k, ?_⟩; rw [eq]; simp [s, close, k, Action.signals]
  · cases d : delimiter (currentByte m x)
    · refine ⟨.continueScalar, .continueScalar s d, ?_⟩; rw [eq]; simp [s, d, Action.signals]
    · refine ⟨.finishScalar, .finishScalar s d, ?_⟩; rw [eq]; simp [s, d, Action.signals]
  · rcases g.afterValue (active _ s) with b|b|b
    · refine ⟨.comma, .comma s b, ?_⟩; rw [eq]; simp [s, b, Action.signals]
    · refine ⟨.endObj, .endObj s b, ?_⟩; rw [eq]; simp [s, b, Action.signals]
    · refine ⟨.endArr, .endArr s b, ?_⟩; rw [eq]; simp [s, b, Action.signals]
  · have b := g.colon (active _ s)
    refine ⟨.colon, .colon s b, ?_⟩; rw [eq]; simp [s, Action.signals]
  · have b := g.later (active _ s)
    refine ⟨.key, .key (.inr s) b, ?_⟩; rw [eq]; simp [s, b, Action.signals]

#assert_std_axioms Wiring.action
#print axioms Wiring.action
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
