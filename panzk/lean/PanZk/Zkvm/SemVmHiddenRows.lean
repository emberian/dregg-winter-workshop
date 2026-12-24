-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenBookSound

/-! Bringing the clear coprocessor bounds into the same hiding proof.
A false row needs one run of this chain with a clear soundness bound.
The same run can check many rows. No independence between failures is required. -/

namespace PanZk.Zkvm.HiddenRows

open SemVmLinks SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine HiddenBookSound
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false
variable {R : Type} [LawfulField R] [DecidableEq R] {S : List R} {Q : List R → R → Bool}
  {cs : List (Co R (List R))} {X : Nat} {P : Prop}

/-- A clear verifier bound, at a named program and coin count in the chain. -/
theorem of_run {p : VProg R (List R)} {n : Nat} (run : IsRun cs p n)
    (bound : ¬ P → ∀ msg, Bound Q msg S p 0 [] [] n X) : Checked S Q cs X P := by
  obtain ⟨i, hi, hp, hn⟩ := run
  refine fun bad => ⟨i, hi, fun msg => ?_⟩
  rw [hp, hn]
  exact bound bad msg

/-- The numerator for a false row includes one product challenge, paid once
even if several coprocessors reject. -/
def Few (S : List R) (Q : List R → R → Bool) (cs : List (Co R (List R))) (X : Nat)
    (bank : Nat → R) (A : List R → Adv R) : Prop :=
  ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length ≤
    (X + 1) * S.length ^ Co.total cs

theorem Few.mono {bank : Nat → R} {A : List R → Adv R} {Y : Nat} (h : Few S Q cs X bank A)
    (le : X ≤ Y) : Few S Q cs Y bank A :=
  Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))

theorem of_many (hS : S.Nodup) {bank : Nat → R} {A : List R → Adv R} {Y : Nat}
    (many : ¬ Few S Q cs Y bank A) (le : X ≤ Y) (check : Checked S Q cs X P) : P := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i, hi, hb⟩ := check bad
  exact many (Few.mono (X := X) (chain_hidden_sound S hS Q bank A X cs i hi hb []) le)

/-- Clear-run obligations for one word system. Integer multiplication
is a separate coprocessor, even when the word system is ragged. -/
structure CircuitRuns (S : List R) (Q : List R → R → Bool) (cs : List (Co R (List R))) (X : Nat)
    (c : WordCompile.WordCircuit) (w : Nat → BitVec 64) : Prop where
  word : ∀ r ∈ c.andRows, Checked S Q cs X (r.Sat w)
  mul : ∀ r ∈ c.mulRows, Checked S Q cs X (r.Sat w)

theorem CircuitRuns.sat {bank : Nat → R} {A : List R → Adv R} {Y : Nat} {c : WordCompile.WordCircuit}
    {w : Nat → BitVec 64} (h : CircuitRuns S Q cs X c w) (hS : S.Nodup) (many : ¬ Few S Q cs Y bank A)
    (le : X ≤ Y) : c.Sat w :=
  ⟨fun r hr => of_many hS many le (h.word r hr), fun r hr => of_many hS many le (h.mul r hr)⟩

/-- Every lane includes the field constraints and the slot padding check. -/
structure RegionRuns (S : List R) (Q : List R → R → Bool) (cs : List (Co R (List R))) (X : Nat)
    (T : Trace) : Prop where
  circuit : ∀ l ∈ tableLanes T.tabs, CircuitRuns S Q cs X (compile l.1).circuit l.2
  field : ∀ l ∈ tableLanes T.tabs, Checked S Q cs X ((compile l.1).FieldSat l.2)

theorem RegionRuns.sat {bank : Nat → R} {A : List R → Adv R} {Y : Nat} {T : Trace}
    (h : RegionRuns S Q cs X T) (hS : S.Nodup) (many : ¬ Few S Q cs Y bank A) (le : X ≤ Y) :
    ∀ l ∈ tableLanes T.tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2 :=
  fun l hl => ⟨(h.circuit l hl).sat hS many le, of_many hS many le (h.field l hl)⟩

#assert_std_axioms of_run Few.mono of_many CircuitRuns.sat RegionRuns.sat

open WordCompile

/-- A quick source check for word systems with no auxiliary arithmetic.
A hosted block can contain integer multiplication, so it is excluded. -/
def justWords : SOp → Bool
  | .mul .. | .block .. => false
  | op => op.noField

theorem mat_muls (v : WordLin) (s : RSt) : (materialize v s).2.muls = s.muls := by
  unfold materialize
  split
  · rfl
  · split <;> rfl

theorem list_muls : ∀ vs : List WordLin, ∀ s : RSt, (matList vs s).2.muls = s.muls
  | [], _ => rfl
  | v :: vs, s => (list_muls vs _).trans (mat_muls v s)

theorem mask_muls (v : WordLin) (s : RSt) : (asMask v s).2.muls = s.muls := (SemVmRefine.asMask_keep v s).2

theorem id_muls (v : WordLin) (s : RSt) : (asId v s).2.muls = s.muls := by
  unfold asId
  split
  · rfl
  · exact mat_muls v s

theorem enable_muls (v : WordLin) (s : RSt) : (enable v s).2.muls = s.muls := (SemVmRefine.enable_keep v s).2

theorem gate_muls (g : Gate) (a b : WordLin) (s : RSt) : (gate g a b s).2.muls = s.muls := (SemVmRefine.gate_keep g a b s).2

theorem step_words (sb : Nat) (p : RSt × XSt) (op : SOp) (h : justWords op = true) :
    (stepX sb p op).1.muls = p.1.muls ∧ (stepX sb p op).2 = p.2 := by
  refine ⟨?_, SemDsl.stepX_nslot_of_noField sb p op (by cases op <;> first | rfl | cases h)⟩
  cases op <;> first | rfl | cases h
  case shift =>
    simp only [stepX, stepOp, opShift]
    split <;> simp [pushVal, mat_muls]
  case and =>
    simp only [stepX, stepOp, opAnd]
    split <;> simp [pushVal, gate_muls]
  case or =>
    simp only [stepX, stepOp, opOr]
    split <;> simp [pushVal, gate_muls]
  case add | sub =>
    simp only [stepX, stepOp, opAdd]
    repeat' split
    all_goals simp [pushVal, gate_muls, id_muls]
  case isZero | neZero =>
    simp only [stepX, stepOp, opZero]
    split <;> simp [pushVal, gate_muls]
  case mux =>
    simp only [stepX, stepOp, opMux]
    split <;> simp [pushVal, mask_muls]
  all_goals
    simp [stepX, stepOp, opTrap, trapState, opLtu, opBit0, opRead, opAlloc, opHashRead, opHashAlloc,
      opHash, opHashAl, opCall, callState, opLook, opPeek, opTread, opTwistRd, opTwistWr, pushVal, pushVals,
      mat_muls, mask_muls, list_muls, gate_muls, enable_muls, List.foldl]

theorem fold_words (sb : Nat) : ∀ ops : List COp, ∀ p : RSt × XSt, ops.all (COp.holds justWords) = true →
    (ops.foldl (stepCOp sb) p).1.muls = p.1.muls ∧ (ops.foldl (stepCOp sb) p).2 = p.2
  | [], _, _ => ⟨rfl,rfl⟩
  | .op op :: ops, p, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have a := step_words sb p op h.1
    have b := fold_words sb ops (stepX sb p op) h.2
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  | .trapNz a :: ops, p, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact fold_words sb ops (stepCOp sb p (.trapNz a)) h.2

theorem justWords_sound (src : SemSrc) (h : src.ops.all justWords = true) :
    (compile src).circuit.mulRows = [] ∧ ∀ w, (compile src).FieldSat w := by
  have h0 : (run2 src).1.muls = [] ∧ (run2 src).2 = x0 :=
    fold_words src.slotBase _ (initSt src.regionId src.cost src.ncarry, x0) (tight_holds _ rfl src h)
  constructor
  · change (sealStatus (run2 src).1).2.muls.reverse = []
    rw [(SemVmRefine.sealStatus_keep _).2, h0.1]; rfl
  · intro w
    apply fieldSat_of_empty
    · change (run2 src).2.nslot = 0
      rw [h0.2]; rfl
    · change (run2 src).2.bx = []
      rw [h0.2]; rfl

/-- One clear check per AND row, possibly all by one batched verifier. -/
def WordRuns (S : List R) (Q : List R → R → Bool) (cs : List (Co R (List R))) (X : Nat)
    (c : WordCircuit) (w : Nat → BitVec 64) : Prop :=
  ∀ r ∈ c.andRows, Checked S Q cs X (r.Sat w)

theorem WordRuns.circuit {c : WordCircuit} {w : Nat → BitVec 64}
    (h : WordRuns S Q cs X c w) (hm : c.mulRows = []) : CircuitRuns S Q cs X c w :=
  ⟨h, by rw [hm]; simp⟩

theorem regions_of_words (T : Trace) (h : ∀ l ∈ tableLanes T.tabs, l.1.ops.all justWords = true)
    (runs : ∀ l ∈ tableLanes T.tabs, WordRuns S Q cs X (compile l.1).circuit l.2) : RegionRuns S Q cs X T :=
  ⟨fun l hl => (runs l hl).circuit (justWords_sound l.1 (h l hl)).1,
   fun l hl bad => absurd ((justWords_sound l.1 (h l hl)).2 l.2) bad⟩

#assert_std_axioms mat_muls list_muls mask_muls id_muls enable_muls step_words fold_words justWords_sound
  WordRuns.circuit regions_of_words

end PanZk.Zkvm.HiddenRows
