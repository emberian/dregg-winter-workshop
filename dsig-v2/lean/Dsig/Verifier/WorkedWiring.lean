-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WorkedForms
import Dsig.Verifier.HidEnd
import Dsig.Tooth

/-! # The wiring receiver's clauses are met by an evaluation

`WiringCEnd.OpsSound` and `HidEnd.WiringSound` are hypotheses about Rust's operations. Here some
operations meet every clause of them, at an evaluation that did not fail. The operations are those
of `Dsig.Verifier.WorkedForms`: handles are words that spell the carried value they name.

* `ops D`: the operations of the evaluation `D`, functions on words as the externs are.
* `ref`: the paired run (`WiringCEnd.pair`) with a Boolean beside every handle and token that says
  each call passed its check: an entry pushed is the final list's, a read is below the token, a
  received value's handle names it, a check is of a public zero or of a query kept, a product of
  two carried values is one kept. `ok` implies the call's clause, so a run that ends in `ok = true`
  proves the paired run's `g` (`sound`); and the kernel computes it.
* The zero test of `ref` is computed for a public handle and stays the model's for a carried one:
  a run that the kernel evaluates tests public handles only.
* `worked_hiding`, `worked_transparent`: a statement on which it does. -/

namespace Dsig.Verifier.WorkedWiring

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena Dsig.Verifier.WorkedForms
open Dsig.Verifier.WiringCEnd (PH PT Pair PairT)

set_option autoImplicit false

/-- `eq` of the drawn challenges `b .. b + n` at `i`. -/
def eqP (D : Data) (b n i : UInt64) : GF2 := eqVec (WiringCSound.vec D.ch b n) i.toNat

/-- The operations of the evaluation `D`. -/
@[reducible] def ops (D : Data) : WiringC.RecvOps UInt64 UInt64 where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  coord i := pubW (D.ch.getD i.toNat zero)
  eq b n i := pubW (eqP D b n i)
  word := D.w
  push t _ := t + 1
  get _ i := D.scr.getD i.toNat 0
  len t := t
  isZero := isZ
  addEqMul a h b n i := addW a (mulW D.prods h (pubW (eqP D b n i)))
  recv t _ k := t + k
  draw t := t + 1
  assertZero t _ := t

/-- The statement's environment; its messages are `D.Ph`. -/
def env (D : Data) : WiringCDyn.Env GF2 := ⟨D.w, fun _ => false, fun _ h => absurd h (by simp), fun _ _ => [], D.ch⟩

section ref

variable (D : Data) (b : Nat → GF2)

/-- A handle of the checked run. -/
abbrev RH : Type := Chk (PH (D.arena.at b)) PH.g

/-- A token of the checked run. -/
abbrev RT : Type := Chk (PT (D.arena.at b)) PT.g

/-- The checked run's handles and tokens, indexed by what its products and checks read: that the arena
holds at the bank. -/
def RHb (_ : D.arena.Holds b) : Type := RH D b
def RTb (_ : D.arena.Holds b) : Type := RT D b

variable {D b}

theorem val_eq (x : RH D b) (h : x.ok = true) : (carry x.p.a).eval b = x.p.v := x.p.agree (x.g h)

variable (hb : D.arena.Holds b)

/-- The zero test: computed on a public handle whose calls passed. -/
noncomputable def rIsZero (x : RH D b) : Bool :=
  if x.ok && !car x.p.a then !bb (cst x.p.a) else (wiClear (env D) D.Ph b).isZ x.p.v

theorem rIsZero_eq (x : RH D b) : (wiClear (env D) D.Ph b).isZ x.p.v = rIsZero x := by
  unfold rIsZero
  by_cases h : (x.ok && !car x.p.a) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [← val_eq x h.1]; exact zeroB_pub b _ h.2
  · rw [ite_eq_right h]

include hb in
theorem mulEq (x y : UInt64) (h : mulOk D.prods x y = true) :
    (carry (mulW D.prods x y)).eval b = mul ((carry x).eval b) ((carry y).eval b) := eval_mulW b _ hb.prods x y h

theorem mulOk_pub (x : UInt64) (v : GF2) : mulOk D.prods x (pubW v) = true := by
  unfold mulOk; rw [car_pubW]; simp

/-- **The checked run's operations.** -/
noncomputable instance ref : WiringC.RecvOps (RHb D b hb) (RTb D b hb) where
  mul x y := ⟨WiringC.Ops.mul (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) x.p y.p,
    x.ok && y.ok && mulOk D.prods x.p.a y.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1.1, y.g h.1.2, mulEq hb _ _ h.2⟩⟩
  add x y := ⟨WiringC.Ops.add (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  zero := ⟨WiringC.Ops.zero (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)), true, fun _ => by
    show (carry (WiringC.Ops.zero (H := UInt64) (self := (ops D).toOps))).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  one := ⟨WiringC.Ops.one (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)), true, fun _ => by
    show (carry (WiringC.Ops.one (H := UInt64) (self := (ops D).toOps))).eval b = (one : GF2)
    exact eval_pubW' b _⟩
  coord i := ⟨WiringC.Ops.coord (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) i, true, fun _ => eval_pubW' b _⟩
  eq c n i := ⟨WiringC.Ops.eq (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) c n i, true, fun _ => eval_pubW' b _⟩
  addEqMul x y c n i := ⟨WiringC.Ops.addEqMul (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) x.p y.p c n i,
    x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨x.g h.1, y.g h.2, ?_⟩
      show (carry (addW _ _)).eval b = _
      rw [eval_addW, mulEq hb _ _ (mulOk_pub _ _), eval_pubW']
      rfl⟩
  word := D.w
  push t x := ⟨WiringC.Ops.push (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) t.p x.p,
    t.ok && x.ok && small t.p.t && entryOk D t.p.t.toNat x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, x.g h.1.1.2, small_succ h.1.2, of_decide_eq_true h.2⟩⟩
  get t i := ⟨WiringC.Ops.get (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) t.p i,
    t.ok && decide (i.toNat < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, of_decide_eq_true h.2, rfl⟩⟩
  len t := if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
  isZero := rIsZero
  recv t tag k := ⟨WiringC.RecvOps.recv (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) t.p tag k,
    t.ok && small t.p.t && small k && recvOk D (D.Ph (D.ch.take t.p.σ.d) tag.toNat) t.p.t k, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, recv_of_ok h.2 b⟩⟩
  draw t := ⟨WiringC.RecvOps.draw (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) t.p,
    t.ok && small t.p.t && entryOk D t.p.t.toNat (pubW (D.ch.getD t.p.σ.d zero)), fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1, small_succ h.1.2, ?_⟩
      show (carry (D.scr.getD _ 0)).eval b = _
      rw [of_decide_eq_true h.2]; exact eval_pubW' b _⟩
  assertZero t x := ⟨WiringC.RecvOps.assertZero (H := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) t.p x.p,
    t.ok && x.ok && zeroOk D x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1, x.g h.1.2, rfl, zero_of_ok h.2 hb⟩⟩

/-- **The checked run is the paired run beside its checks.** -/
theorem refHom : WiringCRecv.RHom (H₁ := RHb D b hb) (T₁ := RTb D b hb)
    (H₂ := Pair (ops D) (wiClear (env D) D.Ph b) (D.arena.at b)) (T₂ := PairT (ops D) (wiClear (env D) D.Ph b) (D.arena.at b))
    (fun x => Chk.p x) (fun t => Chk.p t) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len t := by
    show UInt64.ofNat t.p.σ.s.length = if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
    by_cases h : t.ok = true
    · rw [ite_eq_left h, ← (t.p.inv (t.g h)).1, UInt64.ofNat_toNat]
    · rw [ite_eq_right h]
  isZero x := rIsZero_eq x
  addEqMul _ _ _ _ _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl

/-- The first token. -/
def rstart : RTb D b hb := ⟨WiringCEnd.start _, true, fun _ => trivial⟩

/-- **A checked run that ends in `ok = true`, at the scratch list's length, meets `OpsSound`.** -/
theorem sound (bw nB : UInt64)
    (h : ((WiringC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb) bw nB).ok &&
      decide (D.scr.length = (WiringC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb) bw nB).p.t.toNat)) = true) :
    WiringCEnd.OpsSound (ops D) (wiClear (env D) D.Ph b) (D.arena.at b) bw nB := by
  rw [Bool.and_eq_true] at h
  have e : (WiringC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb) bw nB).p =
      WiringCEnd.run (ops D) (wiClear (env D) D.Ph b) (D.arena.at b) bw nB :=
    WiringCRecv.receive_hom (refHom hb) (rstart hb) bw nB
  refine ⟨fun _ => rfl, fun x hx => ?_, fun _ => ?_, fun _ => ?_⟩
  · have hx' : car x = false := hx
    refine Eq.trans ?_ (zeroB_pub b x hx').symm
    show isZ x = _
    unfold isZ; rw [hx']; rfl
  · rw [← e]; exact (WiringC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb) bw nB).g h.1
  · rw [← e]; exact of_decide_eq_true h.2

end ref

/-! ## A statement on which the checked run ends in `ok = true` -/

/-- The recording run's handles. -/
def RecH (_ : Data) : Type := UInt64

/-- The operations of `ops D`, with the scratch list in the token. -/
instance recOps (D : Data) : WiringC.RecvOps (RecH D) Rec where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  coord i := pubW (D.ch.getD i.toNat zero)
  eq b n i := pubW (eqP D b n i)
  word := D.w
  push t h := { t with s := t.s ++ [@id UInt64 h] }
  get t i := t.s.getD i.toNat 0
  len t := UInt64.ofNat t.s.length
  isZero := isZ
  addEqMul a h b n i := addW a (mulW D.prods h (pubW (eqP D b n i)))
  recv t tag k := { t with s := t.s ++ msgW (D.Ph (D.ch.take t.d) tag.toNat) k }
  draw t := { t with s := t.s ++ [pubW (D.ch.getD t.d zero)], d := t.d + 1 }
  assertZero t h := if isZ h then t else { t with qs := t.qs ++ [@id UInt64 h] }

/-- Six bit variables; bit `0` equals bit `1`, bit `2` is one, and bits `8, 9, 12, 13` equal bits
`32, 33, 36, 37` (a strided copy, which the carry automaton sums); then one block, the whole table. -/
def words : List UInt64 :=
  [6, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 1, 8, 4, 32, 4, 2, 2, 0, 0, 0, 6]

/-- The evaluation: three challenges, then six rounds; the prover's fourteen values, each padded by its
own slot. -/
def base : Data where
  w := wordsOf words
  ch := [one, one, zero, one, zero, one, one, zero, zero]
  Ph := fun c tag =>
    if tag = 0 then [(one, some 0)]
    else if tag = 1 then [(g2 (c.length % 2 == 0), some (2 * c.length - 5)), (one, some (2 * c.length - 4))]
    else [(one, some 13)]
  scr := []
  prods := []
  qs := []

/-- The same with what its recording leaves. -/
def worked : Data := base.with (WiringC.receive (H := RecH base) Rec.start 22 1)
set_option maxRecDepth 100000 in
/-- **Some operations meet the wiring's clauses in the hiding mode**, at every bank at which the arena
holds, by an evaluation that did not fail. -/
theorem worked_hiding : HidEnd.WiringSound (ops worked) (env worked) worked.Ph worked.arena 22 1 :=
  fun _ hb => sound hb 22 1 (by kernel_rfl)

/-- A bank at which its arena holds. -/
def bank : Nat → GF2 := bankOf [0]
theorem worked_holds : worked.arena.Holds bank := holds_of (by kernel_rfl)

/-- The transparent evaluation: the same statement and challenges, the messages in the clear. -/
def workedClear : Data := (base.clear bank).with (WiringC.receive (H := RecH (base.clear bank)) Rec.start 22 1)

/-- Replay the checked receiver on the supplied record at this bank. -/
noncomputable def checkClear (D : Data) (hb : D.arena.Holds bank) : RTb D bank hb :=
  WiringC.receive (H := RHb D bank hb) (T := RTb D bank hb) (rstart hb) 22 1

set_option maxRecDepth 100000 in
theorem workedClear_holds : workedClear.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
/-- The checked receiver validates every call and consumes exactly the recorded scratch
length. These are the two checks used to establish the operations' contract. -/
theorem worked_transparent :
    let t := checkClear workedClear workedClear_holds
    workedClear.qs = [] ∧ t.ok = true ∧ workedClear.scr.length = t.p.t.toNat ∧
    WiringCEnd.OpsSound (ops workedClear) (wiClear (env workedClear) workedClear.Ph bank) (workedClear.arena.at bank) 22 1 := by
  intro t
  have h : (t.ok && decide (workedClear.scr.length = t.p.t.toNat)) = true := by kernel_rfl
  have hs := sound workedClear_holds 22 1 h
  rw [Bool.and_eq_true] at h
  exact ⟨by kernel_rfl, h.1, of_decide_eq_true h.2, hs⟩

set_option maxRecDepth 100000 in
/-- Erasing scratch preserves the arena flag and empty query list but fails replay. -/
#tooth tooth_empty_scratch :
    (checkClear { workedClear with scr := [] } (holds_of (by kernel_rfl))).ok = false := by
  kernel_rfl

#assert_std_axioms refHom sound worked_hiding worked_holds workedClear_holds worked_transparent tooth_empty_scratch

end Dsig.Verifier.WorkedWiring
