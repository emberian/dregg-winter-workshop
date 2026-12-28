-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.UnifiedCSound

/-! # The transcript order of the compiled `dynK`

`Dsig.Verifier.UnifiedC.dynK` is the proof-dependent part of `UnifiedStepCo::verify_with` as scalar code: it calls
`Ops.recv` for each value the prover sent and `Ops.draw` for each challenge, and "the order of `recv` and `draw` calls
is the transcript's order" (`UnifiedC`). `order w` is that order on the statement words `w`, read off the code itself by
an instance whose scratch token is the list of calls made. `order_eq`: it is `closed w`, the outer sum-check's draws,
rounds and finals, the FFT-GKR argument's, the linear query's draws, the inner rounds and the table value. -/
namespace Dsig.Verifier.UnifiedCOrder

open Dsig.Verifier.UnifiedC
set_option autoImplicit false

/-- The handles of the recording instance: no value is computed. -/
def Rec (_ : UInt64 → UInt64) : Type := Unit

/-- The recording instance over the statement words `w`: the scratch token is the list of transcript calls so far,
`false` for a value received and `true` for a challenge drawn. -/
instance inst (w : UInt64 → UInt64) : Ops (Rec w) (List Bool) where
  mul _ _ := ()
  add _ _ := ()
  sub _ _ := ()
  zero := ()
  one := ()
  inv _ := ()
  node _ := ()
  word := w
  push t _ := t
  get _ _ := ()
  len _ := 0
  isZero _ := true
  recv t := t ++ [false]
  draw t := t ++ [true]
  assertZero t _ := t
  tw _ _ _ _ := ()
  basis _ _ _ _ := ()
  gf _ := ()
  corr _ _ _ := ()
  weight _ _ _ := ()

/-- The order of `dynK`'s transcript calls on the statement words `w`. -/
def order (w : UInt64 → UInt64) : List Bool := dynK (H := Rec w) (T := List Bool) []

/-- `n` rounds, each `c` values received and then one challenge drawn. -/
def rounds (c n : Nat) : List Bool := (List.replicate n (List.replicate c false ++ [true])).flatten

/-- The linear query's draws, as `dynK` counts them (its `nq` with the scratch length `a` at zero). -/
def queryDraws (w : UInt64 → UInt64) : UInt64 :=
  1 + (if w 0 == 0 then 0 else 1) + (if w 1 == 0 then 0 else 1) + w 3 + 6 + w 4 + w 5 + w 6 + 2 + 2 * w 14 + w 15

/-- The order in closed form. All arithmetic is `dynK`'s own, in `UInt64`. -/
def closed (w : UInt64 → UInt64) : List Bool :=
  let fw := fun i => if w 16 == 0 then (0 : UInt64) else w i
  let k := w 0 + w 1
  let m := maxOuterK (Rec w) k
  let d := fw 9 + fw 10
  (if k == 0 then [] else
    List.replicate (m + 1).toNat true ++ rounds 3 m.toNat ++ List.replicate (3 * k).toNat false) ++
  (if w 16 == 0 then [] else
    List.replicate (d + fw 11).toNat true ++ [false] ++
      (List.range (fw 9 / 2).toNat).flatMap fun l =>
        rounds 4 (d - 2 * UInt64.ofNat l - 2).toNat ++ List.replicate 4 false ++ [true, true]) ++
  List.replicate (queryDraws w).toNat true ++ rounds 2 (w 2).toNat ++ [false]

/-! ## Loops that only append -/

/-- A loop whose body leaves the accumulator alone returns it. -/
theorem loop_id {α : Type} (n : UInt64) (f : α → UInt64 → α) (h : ∀ a i, f a i = a) (a : α) :
    loop n f 0 a = a := by
  rw [UnifiedCSound.loop_eq]
  generalize List.range n.toNat = l
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, h, ih]

/-- A loop whose body appends `e i` at index `i` appends them in order. -/
theorem loop_app (n : UInt64) (f : List Bool → UInt64 → List Bool) (e : UInt64 → List Bool)
    (h : ∀ t i, f t i = t ++ e i) (t : List Bool) :
    loop n f 0 t = t ++ (List.range n.toNat).flatMap fun k => e (UInt64.ofNat k) := by
  rw [UnifiedCSound.loop_eq]
  generalize n.toNat = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [h, List.flatMap_append, List.append_assoc]

theorem flatMap_const (m : Nat) (e : List Bool) :
    ((List.range m).flatMap fun _ => e) = (List.replicate m e).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']
    simp

/-- A loop whose body appends the same `e` each time. -/
theorem loop_const (n : UInt64) (f : List Bool → UInt64 → List Bool) (e : List Bool)
    (h : ∀ t i, f t i = t ++ e) (t : List Bool) :
    loop n f 0 t = t ++ (List.replicate n.toNat e).flatten := by
  rw [loop_app n f (fun _ => e) h, flatMap_const]

theorem flatten_single (n : Nat) (b : Bool) : (List.replicate n [b]).flatten = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]; rfl

/-! ## The kernels at the recording instance -/

section kernels

variable (w : UInt64 → UInt64)

theorem push_eq (t : List Bool) (h : Rec w) : Ops.push (H := Rec w) t h = t := rfl
theorem assertZero_eq (t : List Bool) (h : Rec w) : Ops.assertZero (H := Rec w) t h = t := rfl
theorem recv_eq (t : List Bool) : Ops.recv (H := Rec w) t = t ++ [false] := rfl
theorem len_eq (t : List Bool) : Ops.len (H := Rec w) t = 0 := rfl
theorem wd_eq (i : UInt64) : wd (Rec w) i = w i := rfl
theorem fftW_eq (i : UInt64) : fftW (Rec w) i = if w 16 == 0 then 0 else w i := rfl

theorem draws_eq (t : List Bool) (n : UInt64) :
    draws (H := Rec w) t n = t ++ List.replicate n.toNat true := by
  have h := loop_const n (fun (t' : List Bool) (_ : UInt64) => Ops.draw (H := Rec w) t') [true]
    (fun _ _ => rfl) t
  rw [flatten_single] at h
  exact h

theorem recvs_eq (t : List Bool) (n : UInt64) :
    recvs (H := Rec w) t n = t ++ List.replicate n.toNat false := by
  have h := loop_const n (fun (t' : List Bool) (_ : UInt64) => Ops.recv (H := Rec w) t') [false]
    (fun _ _ => rfl) t
  rw [flatten_single] at h
  exact h

theorem gather_eq (t : List Bool) (b st n : UInt64) : gather (H := Rec w) t b st n = t :=
  loop_id n (fun (t' : List Bool) k => Ops.push t' (Ops.get t' (b + st * k) : Rec w)) (fun _ _ => rfl) t

theorem gatherRev_eq (t : List Bool) (b n : UInt64) : gatherRev (H := Rec w) t b n = t :=
  loop_id n (fun (t' : List Bool) k => Ops.push t' (Ops.get t' (b - k) : Rec w)) (fun _ _ => rfl) t

theorem cubicRound_eq (t : List Bool) :
    cubicRound (H := Rec w) t = t ++ (List.replicate 3 false ++ [true]) := by
  show (((t ++ [false]) ++ [false]) ++ [false]) ++ [true] = t ++ [false, false, false, true]
  simp [List.append_assoc]

theorem quadRound_eq (t : List Bool) :
    quadRound (H := Rec w) t = t ++ (List.replicate 2 false ++ [true]) := by
  show ((t ++ [false]) ++ [false]) ++ [true] = t ++ [false, false, true]
  simp [List.append_assoc]

theorem quartRound_eq (t : List Bool) :
    quartRound (H := Rec w) t = t ++ (List.replicate 4 false ++ [true]) := by
  show ((((t ++ [false]) ++ [false]) ++ [false]) ++ [false]) ++ [true] = t ++ [false, false, false, false, true]
  simp [List.append_assoc]

theorem cubicRounds_eq (t : List Bool) (c : Rec w) (n : UInt64) :
    cubicRounds (H := Rec w) t c n = t ++ rounds 3 n.toNat :=
  loop_const n (fun (t' : List Bool) (_ : UInt64) => cubicRound (H := Rec w) t') _
    (fun t' _ => cubicRound_eq w t') t

theorem quadRounds_eq (t : List Bool) (c : Rec w) (n : UInt64) :
    quadRounds (H := Rec w) t c n = t ++ rounds 2 n.toNat :=
  loop_const n (fun (t' : List Bool) (_ : UInt64) => quadRound (H := Rec w) t') _
    (fun t' _ => quadRound_eq w t') t

theorem quartRounds_eq (t : List Bool) (c : Rec w) (n : UInt64) :
    quartRounds (H := Rec w) t c n = t ++ rounds 4 n.toNat :=
  loop_const n (fun (t' : List Bool) (_ : UInt64) => quartRound (H := Rec w) t') _
    (fun t' _ => quartRound_eq w t') t

theorem outerK_eq (t : List Bool) (k m vb : UInt64) :
    outerK (H := Rec w) t k m vb =
      t ++ List.replicate (m + 1).toNat true ++ rounds 3 m.toNat ++ List.replicate (3 * k).toNat false := by
  simp only [outerK, assertZero_eq, gather_eq, recvs_eq, cubicRounds_eq, draws_eq]

theorem fftLayer_eq (d d0 nsub tf : UInt64) (t : List Bool) (l : UInt64) :
    fftLayer (H := Rec w) d d0 nsub tf t l =
      t ++ (rounds 4 (d - 2 * l - 2).toNat ++ List.replicate 4 false ++ [true, true]) := by
  simp only [fftLayer, push_eq, assertZero_eq, gather_eq, recvs_eq, quartRounds_eq, draws_eq]
  simp [List.append_assoc, List.replicate]

theorem fftK_eq (t : List Bool) (d bv d0 nsub tf nl : UInt64) :
    fftK (H := Rec w) t d bv d0 nsub tf nl =
      t ++ List.replicate (d + bv).toNat true ++ [false] ++
        (List.range nl.toNat).flatMap fun l =>
          rounds 4 (d - 2 * UInt64.ofNat l - 2).toNat ++ List.replicate 4 false ++ [true, true] := by
  simp only [fftK, push_eq, gather_eq, recv_eq, draws_eq]
  exact loop_app nl (fun (t' : List Bool) l => fftLayer (H := Rec w) d d0 nsub tf t' l)
    (fun l => rounds 4 (d - 2 * l - 2).toNat ++ List.replicate 4 false ++ [true, true])
    (fun t' l => fftLayer_eq w d d0 nsub tf t' l) _

end kernels

/-- **The compiled verifier's transcript order.** -/
theorem order_eq (w : UInt64 → UInt64) : order w = closed w := by
  simp only [order, closed, dynK, push_eq, assertZero_eq, gather_eq, gatherRev_eq, recv_eq, len_eq, wd_eq,
    fftW_eq, quadRounds_eq, draws_eq, outerK_eq, fftK_eq, queryDraws, UInt64.zero_add, UInt64.sub_zero]
  by_cases hk : (w 0 + w 1 == 0) = true <;> by_cases h16 : (w 16 == 0) = true <;>
    simp [hk, h16, List.append_assoc]

#assert_std_axioms order_eq

end Dsig.Verifier.UnifiedCOrder
