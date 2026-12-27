-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentVmSpec

/-! # The five-coefficient SemVM operation

`karatsuba5` uses the five diagonal and ten pair products of
`dsig-binfield/src/ext.rs`, with each base product already reduced
modulo X^64 + X^4 + X^3 + X + 1. The coefficients are little endian.
All five outputs are reduced by Y^5 = Y^2 + 1. -/

namespace PanZk.Zkvm.Transparent320

open Dsig.BinField Dsig.Piop
open TransparentRun TransparentVmSpec

set_option autoImplicit false

section Tower

open CommRingOps LawfulCommRing

private local instance : Std.Associative (add (R := GF2_64)) := ⟨add_assoc⟩
private local instance : Std.Commutative (add (R := GF2_64)) := ⟨add_comm⟩

private theorem cancel (a : GF2_64) : add a a = zero := by
  apply GF2_64.ext
  rw [GF2_64.add_val, Nat.xor_self]
  rfl

def pair (a b c d : GF2_64) : GF2_64 :=
  add (add (mul (add a b) (add c d)) (mul a c)) (mul b d)

theorem pair_eq (a b c d : GF2_64) : pair a b c d = add (mul a d) (mul b c) := by
  unfold pair
  rw [left_distrib, right_distrib, right_distrib]
  have regroup (x y z w : GF2_64) :
      add (add (add (add x y) (add z w)) x) w = add z y := by
    rw [add_assoc (add (add x y) (add z w)), add_assoc (add x y),
      add_comm x w, ← add_assoc (add z w), add_assoc z w w, cancel, add_zero,
      add_comm z x, ← add_assoc, add_assoc x y x, add_comm y x,
      ← add_assoc x x, cancel, zero_add, add_comm]
  exact regroup _ _ _ _

def five (a b c d e : GF2_64) : BinExt320 := ⟨[a,b,c,d,e], rfl⟩

def karatsuba5 (a b c d e f g h i j : GF2_64) : BinExt320 :=
  let c0 := mul a f
  let c1 := pair a b f g
  let c2 := add (pair a c f h) (mul b g)
  let c3 := add (pair a d f i) (pair b c g h)
  let c4 := add (add (pair a e f j) (pair b d g i)) (mul c h)
  let c5 := add (pair b e g j) (pair c d h i)
  let c6 := add (pair c e h j) (mul d i)
  let c7 := pair d e i j
  let c8 := mul e j
  five (add (add c0 c5) c8) (add c1 c6) (add (add (add c2 c5) c7) c8)
    (add (add c3 c6) c8) (add c4 c7)

set_option maxHeartbeats 2000000 in
theorem tower_product (a b c d e f g h i j : GF2_64) :
    mul (five a b c d e) (five f g h i j) = karatsuba5 a b c d e f g h i j := by
  apply K.ext
  rw [K.mul_val]
  have hn (x : GF2_64) : neg x = x := rfl
  simp only [karatsuba5, five, mExt, extLow, pair_eq, pmul, psmul, padd, modg, mulXmod,
    addHead, List.length_cons, List.length_nil, List.replicate, List.dropLast,
    List.getLastD_cons, List.getLastD_nil, mul_zero, mul_one, add_zero, zero_add,
    hn, List.cons.injEq, and_true]
  repeat' first | apply And.intro | ac_rfl

theorem tower_square (a b c d e : GF2_64) :
    mul (five a b c d e) (five a b c d e) =
      five (add (mul a a) (mul e e)) (mul d d) (add (mul b b) (mul e e))
        (add (mul d d) (mul e e)) (mul c c) := by
  have hs (x y : GF2_64) : pair x y x y = zero := by rw [pair_eq, mul_comm x y, cancel]
  rw [tower_product]
  simp only [karatsuba5, hs, add_zero, zero_add]

theorem tower_scale (w a b c d e : GF2_64) :
    mul (five w zero zero zero zero) (five a b c d e) =
      five (mul w a) (mul w b) (mul w c) (mul w d) (mul w e) := by
  rw [tower_product]
  simp only [karatsuba5, pair_eq, zero_mul, add_zero]

end Tower

open TransparentVm

def mul320 (a b : V) : VM bin320 V := mul a b
def sq320 (a : V) : VM bin320 V := mul a a
def scaleWord320 (w : BitVec 64) (a : V) : VM bin320 V := scale (bin320.base w.toNat) a

variable {S : Streams} {s : St bin320} {x y : V} {a b c d e f g h i j : GF2_64}

theorem mul320_spec (hs : Inv S s) (hx : Holds S s x (five a b c d e)) (hy : Holds S s y (five f g h i j)) :
    Spec S s (mul320 x y) True (Val S s (karatsuba5 a b c d e f g h i j)) := by
  rw [← tower_product]
  exact mul_spec hs hx hy

theorem sq320_spec (hs : Inv S s) (hx : Holds S s x (five a b c d e)) :
    Spec S s (sq320 x) True (Val S s
      (five (CommRingOps.add (CommRingOps.mul a a) (CommRingOps.mul e e)) (CommRingOps.mul d d)
        (CommRingOps.add (CommRingOps.mul b b) (CommRingOps.mul e e))
        (CommRingOps.add (CommRingOps.mul d d) (CommRingOps.mul e e)) (CommRingOps.mul c c))) := by
  rw [← tower_square]
  exact mul_spec hs hx hx

theorem scaleWord320_spec (w : BitVec 64) (hs : Inv S s) (hx : Holds S s x (five a b c d e)) :
    Spec S s (scaleWord320 w x) True (Val S s
      (let z := GF2_64.ofNat w.toNat
       five (CommRingOps.mul z a) (CommRingOps.mul z b) (CommRingOps.mul z c) (CommRingOps.mul z d) (CommRingOps.mul z e))) := by
  dsimp only
  rw [← tower_scale]
  exact scale_spec hs (bin320.base w.toNat) hx

#assert_std_axioms tower_product tower_square tower_scale mul320_spec sq320_spec scaleWord320_spec

end PanZk.Zkvm.Transparent320
