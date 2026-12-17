import Dsig.Curves.Verify

/-!
# `Dsig.Curves.Strict` — rejecting small-order points

`ed25519-dalek`'s `verify_strict` (what Solana runs) also refuses a key `A` or a nonce point `R`
of small order. A point `P` of edwards25519 has small order exactly when `[8] P` is the identity,
and on the curve that is `X([8] P) = 0` (the only other point with `X = 0` has order 2, which
`[8] P` cannot have).

`strictPoint xw yw base` computes `[8] P` for the affine point in the words `xw`, `yw` by three
doublings and constrains its `X` to be invertible: the prover supplies `inv` with `X * inv = 1`.
`strictPoint_sound`: on every satisfying trace, `X([8] P) ≠ 0`.
-/

namespace Dsig.Curves.Strict

open Dsig.Compiler.SlabCircuit Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg
open Dsig.Curves.Edwards Dsig.Curves.Ladder Dsig.Curves.Verify

set_option autoImplicit false

/-- The affine point `(x, y)` in extended coordinates. -/
def aff (x y : F) : Pt := ⟨x, y, 1, x * y⟩

/-- `[8] P` by three doublings. -/
def times8 (P : Pt) : Pt := edDbl (edDbl (edDbl P))

/-- Inputs: registers `0 = x`, `1 = y`. Register 42 is `X([8] P)`. -/
def eightProg : List FOp :=
  [.const 1, .mul 0 1] ++ relocate [0, 1, 2, 3] 4 dblProg ++ relocate [14, 15, 17, 16] 18 dblProg ++
    relocate [28, 29, 31, 30] 32 dblProg

/-- Inputs: registers `0 = X`, `1 = inv`. Register 4 is `X * inv - 1`. -/
def invProg : List FOp := [.const 1, .mul 0 1, .sub 3 2]

theorem eightProg_wf : ProgWF 2 eightProg := by decide
theorem invProg_wf : ProgWF 2 invProg := by decide

theorem eightProg_eval (w : Nat → BitVec 64) (x y : F) :
    (evalProg w [x, y] eightProg).getD 42 0 = (times8 (aff x y)).X := by
  let L : List F := [x, y, Fin.ofNat p 1, x * y]
  have h0 : evalProg w [x, y] [.const 1, .mul 0 1] = L := by simp [evalProg, evalOp, L]
  obtain ⟨t1, e1, l1, p1⟩ := dblBlock_eval w (vs := L) (q := [0, 1, 2, 3]) (by intro r hr; simp at hr; simp [L]; omega) rfl
  have hL : L.length = 4 := rfl
  rw [hL] at e1 p1
  have hP : ptAt L [0, 1, 2, 3] = aff x y := by simp [ptAt, L, aff, ofNat_one']
  rw [hP] at p1
  have hl1 : (L ++ t1).length = 18 := by simp [l1, L]
  obtain ⟨t2, e2, l2, p2⟩ := dblBlock_eval w (vs := L ++ t1) (q := [4 + 10, 4 + 11, 4 + 13, 4 + 12])
    (by intro r hr; simp at hr; rw [hl1]; omega) rfl
  rw [hl1] at e2 p2
  rw [p1] at p2
  have hl2 : (L ++ t1 ++ t2).length = 32 := by simp [l1, l2, L]
  obtain ⟨t3, e3, l3, p3⟩ := dblBlock_eval w (vs := L ++ t1 ++ t2) (q := [18 + 10, 18 + 11, 18 + 13, 18 + 12])
    (by intro r hr; simp at hr; rw [hl2]; omega) rfl
  rw [hl2] at e3 p3
  rw [p2] at p3
  have hev : evalProg w [x, y] eightProg = L ++ t1 ++ t2 ++ t3 := by
    rw [eightProg, evalProg_append, evalProg_append, evalProg_append, h0]
    rw [show relocate [0, 1, 2, 3] 4 dblProg = relocate [0, 1, 2, 3] 4 dblProg from rfl, e1]
    rw [show relocate [14, 15, 17, 16] 18 dblProg = relocate [4 + 10, 4 + 11, 4 + 13, 4 + 12] 18 dblProg from rfl, e2]
    rw [show relocate [28, 29, 31, 30] 32 dblProg = relocate [18 + 10, 18 + 11, 18 + 13, 18 + 12] 32 dblProg from rfl, e3]
  have := congrArg Pt.X p3
  simp only [ptAt, List.getD_cons_zero] at this
  rw [hev]
  exact this

theorem invProg_eval (w : Nat → BitVec 64) (x inv : F) :
    (evalProg w [x, inv] invProg).getD 4 0 = x * inv - 1 := by
  simp [evalProg, evalOp, invProg, ofNat_one', List.getD_eq_getElem?_getD]

/-- Hint 5: output word `k` of the inverse modulo `p` of the four words (zero for zero). -/
def invHint : Nat := 5

section Point

variable (xw yw : List Nat) (base : Nat)

def c1 : Piece × List (List Nat) × Nat := compile [xw, yw] base eightProg
def x8w : List Nat := (c1 xw yw base).2.1.getD 42 []
def invw : List Nat := (List.range 4).map fun i => (c1 xw yw base).2.2 + i
def c2 : Piece × List (List Nat) × Nat :=
  compile [x8w xw yw base, invw xw yw base] ((c1 xw yw base).2.2 + 4) invProg
def resw : List Nat := (c2 xw yw base).2.1.getD 4 []

def invSteps : Piece :=
  ⟨[], [], (List.range 4).map fun i =>
    ((c1 xw yw base).2.2 + i, WitOp.hint invHint (wordsLin (x8w xw yw base)) i)⟩

/-- Words from `base`; the next free word is `strictEnd`. -/
def strictPoint : Piece :=
  (c1 xw yw base).1 ++ invSteps xw yw base ++ (c2 xw yw base).1 ++
    zeroPiece (resw xw yw base) (c2 xw yw base).2.2

def strictEnd : Nat := (c2 xw yw base).2.2 + 6

theorem strictPoint_sound {w : Nat → BitVec 64} (hx : xw.length = 4) (hy : yw.length = 4)
    (h : (strictPoint xw yw base).Sat w) : (times8 (aff (fe w xw) (fe w yw))).X ≠ 0 := by
  simp only [strictPoint, Piece.sat_append] at h
  obtain ⟨⟨⟨h1, _⟩, h2⟩, hz⟩ := h
  have hin : Holds w [xw, yw] [fe w xw, fe w yw] := by
    refine ⟨rfl, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨hx, rfl⟩
    · exact ⟨hy, rfl⟩
  have hh1 := compile_sound w eightProg [xw, yw] [fe w xw, fe w yw] base hin eightProg_wf h1
  have hlen1 : 42 < (compile [xw, yw] base eightProg).2.1.length := by
    rw [compile_regs_length]; simp [eightProg, relocate, dblProg]
  obtain ⟨hl42, hf42⟩ := hh1.2 42 hlen1
  rw [eightProg_eval] at hf42
  have hl42' : (x8w xw yw base).length = 4 := by unfold x8w c1; exact hl42
  have hx8 : fe w (x8w xw yw base) = (times8 (aff (fe w xw) (fe w yw))).X := by unfold x8w c1; exact hf42
  have hin2 : Holds w [x8w xw yw base, invw xw yw base] [fe w (x8w xw yw base), fe w (invw xw yw base)] := by
    refine ⟨by simp only [List.length_cons, List.length_nil], fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · constructor
      · simpa only [List.getD_cons_zero] using hl42'
      · simp only [List.getD_cons_zero]
    · constructor
      · simp only [List.getD_cons_succ, List.getD_cons_zero, invw, List.length_map, List.length_range]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
  have hh2 := compile_sound w invProg _ _ ((c1 xw yw base).2.2 + 4) hin2 invProg_wf h2
  have hlen2 : 4 < (c2 xw yw base).2.1.length := by
    simp only [c2]; rw [compile_regs_length]; simp [invProg]
  obtain ⟨hl4, hf4⟩ := hh2.2 4 hlen2
  rw [invProg_eval] at hf4
  have hzero := zero_of_mod (zeroPiece_sound hl4 hz)
  have hres : fe w (x8w xw yw base) * fe w (invw xw yw base) - 1 = 0 := by
    rw [← hf4]; exact hzero
  rw [hx8] at hres
  intro h0
  rw [h0] at hres
  revert hres
  generalize fe w (invw xw yw base) = v
  have hne : ((0 : F) - 1) ≠ 0 := by decide
  intro hres
  have : (0 : F) * v = 0 := by
    apply Fin.ext; simp [Fin.val_mul]
  rw [this] at hres
  exact hne hres

end Point

end Dsig.Curves.Strict
