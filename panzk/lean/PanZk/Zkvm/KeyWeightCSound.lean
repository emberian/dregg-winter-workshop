import Dsig.Sheetpan.KeyWeightC
import PanZk.Zkvm.KeyWeight
import PanZk.Zkvm.LineFold

/-! # The compiled key weight against `KeyWeight`

`Dsig.Sheetpan.KeyWeightC` is the scalar code `dsig-sheetpan` links; its
operations act on handles. Here they act on `E` itself (`Model`): the field
operations, the constants of a `KeyWeight.Consts`, the coordinates of a
point and the words of an encoded key. The equality and monomial reads are
`KeyWeight.eqIdx` and `KeyWeight.mono` of the coordinates they name. Rust
serves them from tables (`dsig_field::poly::eq_table`, and the product
table of `key_weight.rs`); that the tables hold those values is outside
the proof, as the field operations are.

Each loop of `KeyWeightC` is the list fold of `KeyWeight` it was written
from (`loop_eq`, `sum_eq`, `sumIf_eq`, `prod_eq`), and each state of the
shifted-range recurrence is the entry of `KeyWeight.shiftedStep`
(`shState_eq`).
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.LineFold (E)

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

theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-! ## The model: the operations on `E` -/

/-- A point, the words of an encoded key and the constants. The point is the
    query coordinates followed by the three ladders. -/
structure Env where
  x : List E
  w : UInt64 → UInt64
  c : KeyWeight.Consts E
  gf0 : c.gf 0 = 0
  gf1 : c.gf 1 = 1

/-- Field elements of the model: `E`, with the operations of `env`. -/
abbrev Model (_ : Env) : Type := E

/-- Coordinates `b + u` for `u < n` (`sp_eq`, `sp_mono` read these), zero past the point. -/
def vec (x : List E) (b n : UInt64) : List E :=
  (List.range n.toNat).map fun u => x.getD (b + UInt64.ofNat u).toNat 0

instance instModel (env : Env) : Ops (Model env) where
  mul a b := (a * b : E)
  add a b := (a + b : E)
  gf w := env.c.gf w
  ext o := env.c.ext ⟨env.w o, env.w (o + 1), env.w (o + 2), env.w (o + 3), env.w (o + 4)⟩
  xFrob t := env.c.xFrob t.toNat
  yPow f k := env.c.yPow f.toNat k.toNat
  coord i := env.x.getD i.toNat 0
  eq b n i := KeyWeight.eqIdx (vec env.x b n) i.toNat
  mono b n i := KeyWeight.mono (vec env.x b n) n.toNat i.toNat
  word := env.w

section model

variable {env : Env}

@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = ((a : E) + b : E) := rfl
@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = ((a : E) * b : E) := rfl
@[simp] theorem zero_def : (zero : Model env) = (0 : E) := env.gf0
@[simp] theorem one_def : (one : Model env) = (1 : E) := env.gf1
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.x.getD i.toNat 0 := rfl
@[simp] theorem eq_def (b n i : UInt64) :
    (Ops.eq b n i : Model env) = KeyWeight.eqIdx (vec env.x b n) i.toNat := rfl

theorem foldl_add {α : Type} (g : α → E) (xs : List α) (z : E) :
    xs.foldl (fun a k => a + g k) z = z + KeyWeight.sumMap xs g := by
  induction xs generalizing z with
  | nil => simp [KeyWeight.sumMap]; grind
  | cons a xs ih => simp only [List.foldl_cons, ih, KeyWeight.sumMap, List.foldr_cons]; grind

theorem foldl_mul {α : Type} (g : α → E) (xs : List α) (z : E) :
    xs.foldl (fun a k => a * g k) z = z * KeyWeight.prodMap xs g := by
  induction xs generalizing z with
  | nil => simp [KeyWeight.prodMap]; grind
  | cons a xs ih => simp only [List.foldl_cons, ih, KeyWeight.prodMap, List.foldr_cons]; grind

theorem sum_eq (n : UInt64) (f : UInt64 → Model env) :
    (sum (H := Model env) n f : E) = KeyWeight.sumMap (List.range n.toNat) fun k => (f (UInt64.ofNat k) : E) := by
  unfold sum; rw [loop_eq]
  simp only [add_def, zero_def]
  rw [foldl_add (fun k => (f (UInt64.ofNat k) : E))]; grind

theorem sumIf_eq (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → Model env) :
    (sumIf (H := Model env) n p f : E) = KeyWeight.sumMap (List.range n.toNat)
      fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : E) else 0 := by
  unfold sumIf; rw [loop_eq]
  simp only [add_def, zero_def]
  have : ∀ (xs : List Nat) (z : E), xs.foldl (fun a k => if p (UInt64.ofNat k) then
      (a + (f (UInt64.ofNat k) : E) : E) else a) z =
      z + KeyWeight.sumMap xs fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : E) else 0 := by
    intro xs; induction xs with
    | nil => intro z; simp [KeyWeight.sumMap]; grind
    | cons a xs ih =>
      intro z; simp only [List.foldl_cons, KeyWeight.sumMap, List.foldr_cons]
      split <;> rw [ih] <;> simp only [KeyWeight.sumMap] <;> grind
  rw [this]; grind

theorem prod_eq (n : UInt64) (f : UInt64 → Model env) :
    (prod (H := Model env) n f : E) = KeyWeight.prodMap (List.range n.toNat) fun k => (f (UInt64.ofNat k) : E) := by
  unfold prod; rw [loop_eq]
  simp only [mul_def, one_def]
  rw [foldl_mul (fun k => (f (UInt64.ofNat k) : E))]; grind

/-! ## The equality kernels -/

theorem sum16 (g : Nat → E) :
    KeyWeight.sumMap (List.range 16) g =
      KeyWeight.sumMap (List.range 8) fun s => KeyWeight.sumMap [false, true] fun xb => g (2 * s + xb.toNat) := by
  simp [KeyWeight.sumMap, List.range, List.range.loop]; grind

theorem sum8 (g : Nat → E) :
    KeyWeight.sumMap (List.range 8) g =
      KeyWeight.sumMap (List.range 4) fun s => KeyWeight.sumMap [false, true] fun xb => g (2 * s + xb.toNat) := by
  simp [KeyWeight.sumMap, List.range, List.range.loop]; grind

theorem sumMap_congr {α : Type} (xs : List α) (f g : α → E) (h : ∀ a ∈ xs, f a = g a) :
    KeyWeight.sumMap xs f = KeyWeight.sumMap xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [KeyWeight.sumMap, List.foldr_cons] at *
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem ofNat_beq (a : UInt64) (t : Nat) (ht : t < 2 ^ 64) : (a == UInt64.ofNat t) = (a.toNat == t) := by
  by_cases h : a.toNat = t
  · subst h
    have : UInt64.ofNat a.toNat = a := UInt64.ofNat_toNat
    rw [this]; simp
  · have : a ≠ UInt64.ofNat t := fun e => h (by rw [e]; exact UInt64.toNat_ofNat_of_lt' ht)
    rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]

/-- The transitions of `eq_shifted_range`, as `KeyWeight.shiftedStep` computes them. -/
theorem shNext_toNat : ∀ s < 8, ∀ xb d lo hi full : Bool,
    (shNext (UInt64.ofNat (2 * s + xb.toNat)) d lo hi full).toNat =
      (4 * ((xb.toNat + d.toNat + (s / 4 % 2 == 1).toNat) / 2) +
        2 * (if xb && !lo then true else if !xb && lo then false else s / 2 % 2 == 1).toNat +
        (if full then true else if !xb && hi then true else if xb && !hi then false else s % 2 == 1).toNat) := by
  decide

theorem shSum_odd : ∀ s < 8, ∀ xb d : Bool,
    (shSum (UInt64.ofNat (2 * s + xb.toNat)) d % 2 == 1) =
      ((xb.toNat + d.toNat + (s / 4 % 2 == 1).toNat) % 2 == 1) := by
  decide

theorem k_parts : ∀ s < 8, ∀ xb : Bool,
    (UInt64.ofNat (2 * s + xb.toNat) % 2 == 1) = xb ∧ UInt64.ofNat (2 * s + xb.toNat) / 2 = UInt64.ofNat s := by
  decide

theorem sel8_eq (s : Nat) (hs : s < 8) (d0 d1 d2 d3 d4 d5 d6 d7 : Model env) :
    sel8 (UInt64.ofNat s) d0 d1 d2 d3 d4 d5 d6 d7 = KeyWeight.at8 [d0, d1, d2, d3, d4, d5, d6, d7] s := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shState_eq (t : Nat) (ht : t < 8) (p00 p01 p10 p11 : Model env) (d lo hi full : Bool)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Model env) :
    (shState (H := Model env) (UInt64.ofNat t) p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7 : E) =
      (KeyWeight.shiftedStep [d0, d1, d2, d3, d4, d5, d6, d7]
        (fun xb yb => pick xb yb p00 p01 p10 p11) d lo hi full).getD t 0 := by
  unfold shState
  rw [sumIf_eq, show (16 : UInt64).toNat = 16 from rfl, sum16]
  simp only [KeyWeight.shiftedStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ht, Option.map_some, Option.getD_some]
  apply sumMap_congr
  intro s hs
  have hs : s < 8 := List.mem_range.1 hs
  apply sumMap_congr
  intro xb _
  have h1 := shNext_toNat s hs xb d lo hi full
  have h2 := shSum_odd s hs xb d
  obtain ⟨h3, h4⟩ := k_parts s hs xb
  rw [ofNat_beq _ _ (by omega), h1, h3, h4, h2, sel8_eq s hs]; rfl

end model

end PanZk.Zkvm.KeyWeightCSound
