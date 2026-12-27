import Dsig.Tactics.StdAxioms

/-! A six-round solver for the strictly upward comparison rows in SemVM.
The identity is independent of the operands, including the incoming
carry and the high bit. The shift is on one full word. -/
namespace PanZk.Native.Feedback

abbrev Word := BitVec 64

structure Affine where
  g : Word
  p : Word
  shift : Nat

def Affine.eval (r : Affine) (d : Word) : Word :=
  r.g ^^^ (r.p &&& (d <<< r.shift))

def Affine.square (r : Affine) : Affine where
  g := r.eval r.g
  p := r.p &&& (r.p <<< r.shift)
  shift := r.shift + r.shift

private theorem distribute (g p a b c : Word) :
    (g ^^^ (p &&& a)) ^^^ ((p &&& b) &&& c) =
    g ^^^ (p &&& (a ^^^ (b &&& c))) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, Bool.and_xor_distrib_left,
    Bool.and_assoc, Bool.xor_assoc]

theorem square_eval (r : Affine) (d : Word) :
    r.square.eval d = r.eval (r.eval d) := by
  simp only [Affine.square, Affine.eval, BitVec.shiftLeft_add,
    BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_and_distrib]
  exact distribute ..

def rounds (r : Affine) : Nat → Affine
  | 0 => r
  | n+1 => (rounds r n).square

private theorem commute (r : Affine) (n : Nat) (d : Word) :
    (rounds r n).eval (r.eval d) = r.eval ((rounds r n).eval d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [rounds, square_eval, square_eval, ih, ih]

private theorem fixed (r : Affine) (d : Word) (h : r.eval d = d) (n : Nat) :
    (rounds r n).eval d = d := by
  induction n with
  | zero => exact h
  | succ n ih => rw [rounds, square_eval, ih, ih]

def solve (g p : Word) : Word := (rounds ⟨g, p, 1⟩ 6).g

theorem unique (g p d : Word) :
    g ^^^ (p &&& (d <<< 1)) = d ↔ d = solve g p := by
  let r : Affine := ⟨g,p,1⟩
  have const (x : Word) : (rounds r 6).eval x = solve g p := by
    have shift : (rounds r 6).shift = 64 := rfl
    unfold Affine.eval
    rw [shift, BitVec.shiftLeft_eq_zero (by decide), BitVec.and_zero, BitVec.xor_zero]
    rfl
  change r.eval d = d ↔ _
  constructor
  · intro h
    exact (fixed r d h 6).symm.trans (const d)
  · rintro rfl
    exact (congrArg r.eval (const 0)).symm.trans ((commute r 6 0).symm.trans (const _))

theorem right_row (a b c d : Word) :
    ((a &&& (b ^^^ (d <<< 1))) ^^^ c ^^^ (d <<< 1)) = d ↔
      d = solve ((a &&& b) ^^^ c) (~~~a) := by
  rw [← unique]
  refine iff_of_eq (congrArg (· = d) ?_)
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases (d <<< 1 : Word)[i] <;> cases a[i] <;> simp

theorem left_row (a b c d : Word) :
    (((a ^^^ (d <<< 1)) &&& b) ^^^ c ^^^ (d <<< 1)) = d ↔
      d = solve ((a &&& b) ^^^ c) (~~~b) := by
  rw [BitVec.and_comm _ b, BitVec.and_comm a b]
  exact right_row b a c d

theorem both_row (a b c d : Word) :
    (((a ^^^ (d <<< 1)) &&& (b ^^^ (d <<< 1))) ^^^ c ^^^ (d <<< 1)) = d ↔
      d = solve ((a &&& b) ^^^ c) (a ^^^ b) := by
  rw [← unique]
  refine iff_of_eq (congrArg (· = d) ?_)
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases (d <<< 1 : Word)[i] <;> cases a[i] <;> cases b[i] <;> simp

#assert_std_axioms distribute square_eval commute fixed unique right_row left_row both_row

end PanZk.Native.Feedback
