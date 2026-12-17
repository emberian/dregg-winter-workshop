import Dsig.Verifier.WiringC
import Dsig.Verifier.WiringSums

/-! # The compiled wiring kernels against their sums

`Dsig.Verifier.WiringC` is the scalar code `dsig-slab` links; its operations
act on handles and on tokens of a scratch list. Here they act on a field `F`
itself and on a `List F` (`Model`): the field operations, the coordinates of
a point, `eq` as `eqVec` of the coordinates it names, and the scratch list
with `push` appending and `get` reading an entry (zero past the end). That
the Rust operations compute these (products and sums of `GF(2^320)`, tables
of `eq`, a list that refuses a stale token) is outside the proof, as in
`PanZk.Zkvm.KeyWeightCSound`.
-/

namespace Dsig.Verifier.WiringCSound

open Dsig.Verifier.WiringC
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound

set_option autoImplicit false

/-! ## Loops -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using loop.induct n f with
  | case1 i acc h ih =>
    rw [loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

/-- A loop from zero is the fold over its indices. -/
theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-! ## The model: the operations on `F` and on `List F` -/

variable {F : Type} [LawfulCommRing F]

/-- A point and the words of an encoded statement. -/
structure Env (F : Type) where
  x : List F
  w : UInt64 → UInt64

/-- Field elements of the model: `F`, with the operations of `env`. -/
abbrev Model (_ : Env F) : Type := F

/-- Coordinates `b + u` for `u < n`, zero past the point. -/
def vec (x : List F) (b n : UInt64) : List F :=
  (List.range n.toNat).map fun u => x.getD (b + UInt64.ofNat u).toNat zero

instance instModel (env : Env F) : Ops (Model env) (List F) where
  mul a b := (mul a b : F)
  add a b := (add a b : F)
  zero := (zero : F)
  one := (one : F)
  coord i := env.x.getD i.toNat (zero : F)
  eq b n i := (eqVec (vec env.x b n) i.toNat : F)
  word := env.w
  push t h := t ++ [h]
  get t i := t.getD i.toNat (zero : F)
  len t := UInt64.ofNat t.length

section model

variable {env : Env F}

@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = (add (a : F) b : F) := rfl
@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = (mul (a : F) b : F) := rfl
@[simp] theorem zero_def : (WiringC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (WiringC.one : Model env) = (one : F) := rfl
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.x.getD i.toNat (zero : F) := rfl
@[simp] theorem eq_def (b n i : UInt64) :
    (Ops.eq b n i : Model env) = (eqVec (vec env.x b n) i.toNat : F) := rfl
@[simp] theorem push_def (t : List F) (h : Model env) : Ops.push t h = t ++ [(h : F)] := rfl
@[simp] theorem get_def (t : List F) (i : UInt64) :
    (Ops.get t i : Model env) = t.getD i.toNat (zero : F) := rfl
@[simp] theorem len_def (t : List F) : Ops.len (H := Model env) t = UInt64.ofNat t.length := rfl

end model

end Dsig.Verifier.WiringCSound
