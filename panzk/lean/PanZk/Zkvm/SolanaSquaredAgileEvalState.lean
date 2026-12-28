-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalTms
import Dsig.Tooth

/-!
# When the interpreter's first tape suffices

The verifier's `own` repeats the state at every tape number. Reading only
literal tape zero suffices for agreement, with no condition on the other
seven headers. External calls are excluded from this syntactic criterion.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

def StateTm : Tm → Prop
  | .lit _ | .reg _ => True
  | .rd t i => (∃ b, t = .lit b ∧ bitsVal b = 0) ∧ StateTm i
  | .hash a b | .add a b | .mul a b | .op _ a b => StateTm a ∧ StateTm b
  | .sig k m r s => StateTm k ∧ StateTm m ∧ StateTm r ∧ StateTm s
  | .ext _ => False

def StateFm : Fm → Prop
  | .tt => True
  | .eq a b => StateTm a ∧ StateTm b
  | .and a b | .or a b => StateFm a ∧ StateFm b

def StateTms : Tms → Prop
  | .nil => True
  | .cons t ts => StateTm t ∧ StateTms ts

variable (I : Interp) (tp : Nat → Nat → Nat)

theorem StateTm.eval {t : Tm} (h : StateTm t) (st : Nat → Nat) :
    t.eval I tp st = t.eval I (own (tp 0)) st := by
  induction t with
  | lit _ | reg _ => rfl
  | rd t i _ ih =>
    obtain ⟨⟨b, rfl, zero⟩, hi⟩ := h
    rw [Tm.eval, Tm.eval, Tm.eval, zero, ih hi]
    rfl
  | hash a b ha hb | add a b ha hb | mul a b ha hb | op _ a b ha hb =>
    obtain ⟨l, r⟩ := h
    rw [Tm.eval, Tm.eval, ha l, hb r]
  | sig k m r s hk hm hr hs =>
    obtain ⟨a, b, c, d⟩ := h
    rw [Tm.eval, Tm.eval, hk a, hm b, hr c, hs d]
  | ext _ => exact False.elim h

theorem StateTm.commit {t : Tm} (h : StateTm t) :
    t.eval I tp zerosC = root I.H I.alu I.sg I.ex t (tp 0) := by
  rw [h.eval I tp, eval_val]
  rfl

theorem StateFm.check {f : Fm} (h : StateFm f) :
    f.check I tp zerosC = f.check I (own (tp 0)) zerosC := by
  induction f with
  | tt => rfl
  | eq a b =>
    obtain ⟨l, r⟩ := h
    rw [Fm.check, Fm.check, l.eval I tp, r.eval I tp]
  | and a b ha hb | or a b ha hb =>
    obtain ⟨l, r⟩ := h
    rw [Fm.check, Fm.check, ha l, hb r]

theorem StateFm.invariant {f : Fm} (h : StateFm f) (yes : f.check I tp zerosC = true) :
    holds I.H I.alu I.sg I.ex f (tp 0) := by
  rw [h.check I tp, check_sat] at yes
  exact yes

theorem StateTms.view {ts : Tms} (h : StateTms ts) :
    evalTable I tp ts = look I.H I.alu I.sg I.ex ts (tp 0) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, b⟩ := h
    funext i
    cases i with
    | zero =>
      have eq := a.commit I tp
      rw [eval_val] at eq
      exact eq
    | succ i => exact congrFun (ih b) i

structure StateImpl (im : Impl) : Prop where
  com : StateTm im.com
  inv : StateFm im.inv
  view : StateTms im.view

private theorem tapeZero (i : PanZk.ZkLean.VaultFloor.Bits) :
    StateTm (.rd (.lit .nil) (.lit i)) := ⟨⟨_, rfl, rfl⟩, trivial⟩

theorem direct_state : StateImpl directImpl :=
  ⟨⟨tapeZero _, tapeZero _, tapeZero _, trivial⟩, trivial, ⟨tapeZero _, tapeZero _, tapeZero _, trivial⟩⟩

theorem tree_state : StateImpl treeImpl :=
  ⟨⟨⟨tapeZero _, tapeZero _⟩, tapeZero _⟩, trivial, ⟨tapeZero _, tapeZero _, tapeZero _, trivial⟩⟩

theorem chainToTree_state : StateTms chainToTree.to :=
  ⟨tapeZero _, tapeZero _, tapeZero _, trivial⟩

/-- A message-dependent translation component cannot be substituted for the
state translation in this argument. -/
#tooth next_reads_another_tape : ¬ StateTms chainToTree.nxt := by
  intro h
  obtain ⟨⟨⟨_, eq, zero⟩, _⟩, _⟩ := h
  cases eq
  contradiction

#assert_std_axioms StateTm.eval StateTm.commit StateFm.check StateFm.invariant StateTms.view
  direct_state tree_state chainToTree_state next_reads_another_tape

end PanZk.Zkvm.SolanaSquared.Agile
