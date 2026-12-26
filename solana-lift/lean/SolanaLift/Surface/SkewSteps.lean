-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabTop

/-!
# Loop-free Surface regions with memory at their boundaries

At a cut the fixed variables still have their initial values. A region may change
any word of the input memory. The next region receives the resulting words. The
compiler uses zero rounds internally because every loop is outside these blocks.
-/

namespace SolanaLift.Surface.Skew
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler
open SolanaLift.Asm (Flat)
open ToSlab (noCalls bind_ok)

set_option autoImplicit false

def L (n : Nat) : Layout := List.replicate n .state

@[simp] theorem L_length (n : Nat) : (L n).length = n := by simp [L]

@[simp] theorem L_states (n : Nat) : (L n).states = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [L, List.replicate_succ, Layout.states] using ih

@[simp] theorem L_args (n : Nat) : (L n).args = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [L, List.replicate_succ, Layout.args] using ih

theorem L_words {n : Nat} {xs : List (BitVec 64)} (h : xs.length = n) :
    (L n).words [] xs = xs := by
  subst n
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a :: (L xs.length).words [] xs = a :: xs
    rw [ih]

/-- A branch may refuse. Only a block that continues may reach its exit. -/
def block : S → Bool
  | .skip | .st .. | .req .. | .reject _ => true
  | .seq a b | .ite _ a b => block a && block b
  | _ => false

variable {s : S}

theorem block_shape (hs : block s = true) (N : Nat) (M : GuestMem) :
    (∃ M', s.eval noCalls N start M = .next start M') ∨ s.eval noCalls N start M = .done .fail := by
  induction s generalizing M with
  | skip => exact .inl ⟨_, rfl⟩
  | reject => exact .inr rfl
  | st =>
    rw [S.eval]
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl
  | req =>
    rw [S.eval]
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl
  | seq a b ia ib =>
    simp only [block, Bool.and_eq_true] at hs
    obtain ⟨ha, hb⟩ := hs
    rw [S.eval]
    rcases ia ha M with ⟨m, e⟩ | e
    · rw [e]
      exact ib hb m
    · rw [e]
      exact .inr rfl
  | ite c a b ia ib =>
    simp only [block, Bool.and_eq_true] at hs
    obtain ⟨ha, hb⟩ := hs
    rw [S.eval]
    split
    · exact ia ha M
    · exact ib hb M
    · exact .inr rfl
  | _ => cases hs

/-- Three fixed registers, with a local accept marking a successful handover. -/
def stepProgram (s : S) : Program := ⟨3, .seq s .accept⟩

def compileStep (n : Nat) (s : S) : Except String (SlabCall.Circuit × List SlabCall.Def) :=
  (stepProgram s).compileSlab 0 (L n)

def FitsStep (n : Nat) (c : SlabCircuit) (x y : List (BitVec 64)) : Prop :=
  x.length = n ∧ y.length = n ∧ ∃ w, c.Sat (x ++ y) w

variable {n : Nat} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
  {G : GuestMem} {x : List (BitVec 64)}

theorem step_wf (hc : compileStep n s = .ok (c, ds)) : c.base.WF :=
  (Program.compileSlab_ok hc).1.wf

theorem step_ok (hs : block s = true) (N : Nat) (m M : GuestMem) :
    (stepProgram s).meaning noCalls 0 m = .ok M ↔ s.eval noCalls N start m = .next start M := by
  rw [ToSlab.meaning_ok]
  change (S.seq s .accept).eval noCalls 0 start m = .done (.ok M) ↔ _
  have e : s.eval noCalls N start m = s.eval noCalls 0 start m := by
    apply S.eval_mono noCalls (Nat.zero_le N)
    rcases block_shape hs 0 m with ⟨_, h⟩ | h <;> rw [h] <;> intro d <;> cases d
  rw [S.eval, e]
  rcases block_shape hs 0 m with ⟨_, h⟩ | h <;> rw [h] <;> simp [S.eval]

/-- Every accepted intermediate memory has a representation as the next input.
This uses the memory produced by the circuit builder before its final slimming. -/
private theorem post_words {p : Program} {M : GuestMem}
    (hc : p.compileSlab 0 (L n) = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * n)
    (hx : x.length = n) (hm : p.meaning noCalls 0 ((L n).guest G [] x) = .ok M) :
    ∃ y, y.length = n ∧ M = (L n).guest G [] y := by
  unfold Program.compileSlab at hc
  obtain ⟨_, h, _⟩ := bind_ok.mp hc
  unfold ToSlab.circuitOf at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_ok.mp h
  have ho : ToSlab.stepOf _ 0 p.body 0 (SlabLin.const WRegion.Slab.ones)
      (ToSlab.startSym p (L n)) { next := (L n).args + (L n).states } = .ok o := ho
  split at h
  · cases h
  rename_i σ t e
  obtain ⟨w, _, _, _, _, _, eq⟩ := ToSlab.run_complete ho e F (by simpa using hG)
    (by simp) (by simpa using hx) hm
  let y := σ.list.map fun v => v.eval w
  have hy : y.length = n := by
    unfold y
    rw [List.length_map, ToSlab.Sym.list, ToSlab.list_length, ToSlab.cellsOf_length, L_length]
  refine ⟨y, hy, ?_⟩
  rw [Layout.guest, L_words hy]
  exact eq

/-- The very same circuit describes this step at every source loop budget. -/
theorem step_iff (hc : compileStep n s = .ok (c, ds)) (hs : block s = true)
    (F : Flat G) (hG : G.input.data.size = 8 * n) (hx : x.length = n) (N : Nat) (M : GuestMem) :
    s.eval noCalls N start ((L n).guest G [] x) = .next start M ↔
      ∃ y, FitsStep n c.base x y ∧ M = (L n).guest G [] y := by
  rw [← step_ok hs]
  unfold compileStep at hc
  have fits : ∀ y : List (BitVec 64), y.length = n →
      ((∃ w, c.base.Sat (x ++ y) w) ↔
        (stepProgram s).meaning noCalls 0 ((L n).guest G [] x) = .ok ((L n).guest G [] y)) := by
    intro y hy
    simpa only [List.nil_append, Program.compileSlab_base hc] using
      (Program.compileSlab_iff_meaning hc F (by simpa using hG)
        (as := []) (pre := x) (post := y) (by simp) (by simpa using hx) (by simpa using hy))
  constructor
  · intro hm
    obtain ⟨y, hy, rfl⟩ := post_words hc F hG hx hm
    exact ⟨y, ⟨hx, hy, (fits y hy).mpr hm⟩, rfl⟩
  · rintro ⟨y, ⟨_, hy, h⟩, rfl⟩
    exact (fits y hy).mp h

#assert_std_axioms block_shape step_wf step_ok step_iff

end SolanaLift.Surface.Skew
