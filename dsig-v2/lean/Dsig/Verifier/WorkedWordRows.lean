-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WorkedWiring

/-! # The word-row receiver's clauses are met by an evaluation

As `Dsig.Verifier.WorkedWiring` for the wiring: some operations meet every clause of
`WordRowsCEnd.OpsSound` and `HidEnd.WordRowsSound`, at an evaluation that did not fail. The statement
is one product row; its hiding evaluation makes a product of two carried values, whose wire is the
arena's. The strided sum runs the wiring's checked run on the same arena. -/

namespace Dsig.Verifier.WorkedWordRows

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena Dsig.Verifier.WorkedForms
open Dsig.Verifier.WordRowsCEnd (PH PT Pair PairT)
open Dsig.Verifier.WorkedWiring (eqP)

set_option autoImplicit false

/-- The operations of the evaluation `D`. -/
@[reducible] def ops (D : Data) : WordRowsC.RecvOps UInt64 UInt64 where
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
  strideSum t zb K wb n base stride count := UInt64.ofNat (WiringC.strideSum (H := WorkedWiring.RecH D)
    (⟨D.scr.take t.toNat, 0, []⟩ : Rec) zb K wb n base stride count).s.length
  node _ := pubW zero
  inv h := h

/-- The statement's environment; its messages are `D.Ph`. Over `GF(2)` every domain node is `0`. -/
def env (D : Data) : WordRowsCDyn.Env GF2 :=
  ⟨D.w, fun _ => false, fun _ h => absurd h (by simp), fun _ => zero, fun _ _ => [], D.ch⟩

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
  if x.ok && !car x.p.a then !bb (cst x.p.a) else (wrClear (env D) D.Ph b).isZ x.p.v

theorem rIsZero_eq (x : RH D b) : (wrClear (env D) D.Ph b).isZ x.p.v = rIsZero x := by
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

/-- The wiring's checked run starts where this one stands. -/
def wtok (t : RT D b) : WorkedWiring.RTb D b hb :=
  ⟨WordRowsCEnd.wstart (D.arena.at b) t.p.t t.p.σ.s, t.ok, fun h =>
    let i := t.p.inv (t.g h); ⟨i.1, rfl, i.2.2⟩⟩

/-- **The checked run's operations.** -/
noncomputable instance ref : WordRowsC.RecvOps (RHb D b hb) (RTb D b hb) where
  mul x y := ⟨WordRowsC.Ops.mul (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) x.p y.p,
    x.ok && y.ok && mulOk D.prods x.p.a y.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1.1, y.g h.1.2, mulEq hb _ _ h.2⟩⟩
  add x y := ⟨WordRowsC.Ops.add (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  zero := ⟨WordRowsC.Ops.zero (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)), true, fun _ => by
    show (carry (WordRowsC.Ops.zero (H := UInt64) (self := (ops D).toOps))).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  one := ⟨WordRowsC.Ops.one (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)), true, fun _ => by
    show (carry (WordRowsC.Ops.one (H := UInt64) (self := (ops D).toOps))).eval b = (one : GF2)
    exact eval_pubW' b _⟩
  coord i := ⟨WordRowsC.Ops.coord (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) i, true, fun _ => eval_pubW' b _⟩
  eq c n i := ⟨WordRowsC.Ops.eq (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) c n i, true, fun _ => eval_pubW' b _⟩
  addEqMul x y c n i := ⟨WordRowsC.Ops.addEqMul (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) x.p y.p c n i,
    x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨x.g h.1, y.g h.2, ?_⟩
      show (carry (addW _ _)).eval b = _
      rw [eval_addW, mulEq hb _ _ (mulOk_pub _ _), eval_pubW']
      rfl⟩
  word := D.w
  push t x := ⟨WordRowsC.Ops.push (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) t.p x.p,
    t.ok && x.ok && small t.p.t && entryOk D t.p.t.toNat x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, x.g h.1.1.2, small_succ h.1.2, of_decide_eq_true h.2⟩⟩
  get t i := ⟨WordRowsC.Ops.get (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) t.p i,
    t.ok && decide (i.toNat < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, of_decide_eq_true h.2, rfl⟩⟩
  len t := if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
  isZero := rIsZero
  recv t tag k := ⟨WordRowsC.RecvOps.recv (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) t.p tag k,
    t.ok && small t.p.t && small k && recvOk D (D.Ph (D.ch.take t.p.σ.d) tag.toNat) t.p.t k, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, recv_of_ok h.2 b⟩⟩
  draw t := ⟨WordRowsC.RecvOps.draw (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) t.p,
    t.ok && small t.p.t && entryOk D t.p.t.toNat (pubW (D.ch.getD t.p.σ.d zero)), fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1, small_succ h.1.2, ?_⟩
      show (carry (D.scr.getD _ 0)).eval b = _
      rw [of_decide_eq_true h.2]; exact eval_pubW' b _⟩
  assertZero t x := ⟨WordRowsC.RecvOps.assertZero (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) t.p x.p,
    t.ok && x.ok && zeroOk D x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1, x.g h.1.2, rfl, zero_of_ok h.2 hb⟩⟩
  strideSum t zb K wb n base stride count := ⟨WordRowsC.Ops.strideSum (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b))
      t.p zb K wb n base stride count,
    t.ok && (WiringC.strideSum (H := WorkedWiring.RHb D b hb) (wtok hb t) zb K wb n base stride count).ok &&
      decide ((ops D).strideSum t.p.t zb K wb n base stride count =
        (WiringC.strideSum (H := WorkedWiring.RHb D b hb) (wtok hb t) zb K wb n base stride count).p.t), fun h => by
      simp only [Bool.and_eq_true] at h
      have e := WiringCRecord.strideSum_hom (WorkedWiring.refHom hb).toHom (wtok hb t) zb K wb n base stride count
      refine ⟨t.g h.1.1, WorkedWiring.ops D, ?_, ?_⟩
      · exact (of_decide_eq_true h.2).trans (congrArg WiringCEnd.PT.t e)
      · exact e ▸ (WiringC.strideSum (H := WorkedWiring.RHb D b hb) (wtok hb t) zb K wb n base stride count).g h.1.2⟩
  node i := ⟨WordRowsC.RecvOps.node (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) i, true, fun _ => by
    show (carry ((ops D).node i)).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  inv x := ⟨WordRowsC.RecvOps.inv (H := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) x.p, x.ok, fun h => ⟨x.g h, rfl⟩⟩

/-- **The checked run is the paired run beside its checks.** -/
theorem refHom : WordRowsCRecv.RHom (H₁ := RHb D b hb) (T₁ := RTb D b hb)
    (H₂ := Pair (ops D) (wrClear (env D) D.Ph b) (D.arena.at b)) (T₂ := PairT (ops D) (wrClear (env D) D.Ph b) (D.arena.at b))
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
  strideSum _ _ _ _ _ _ _ _ := rfl
  node _ := rfl
  inv := rfl

/-- The first token. -/
def rstart : RTb D b hb := ⟨WordRowsCEnd.start _, true, fun _ => trivial⟩

/-- **A checked run that ends in `ok = true`, at the scratch list's length, meets `OpsSound`.** -/
theorem sound
    (h : ((WordRowsC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).ok &&
      decide (D.scr.length = (WordRowsC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).p.t.toNat)) = true) :
    WordRowsCEnd.OpsSound (ops D) (wrClear (env D) D.Ph b) (D.arena.at b) := by
  rw [Bool.and_eq_true] at h
  have e : (WordRowsC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).p =
      WordRowsCEnd.run (ops D) (wrClear (env D) D.Ph b) (D.arena.at b) :=
    WordRowsCRecv.receive_hom (refHom hb) (WordRowsCRun.recvOk_words (fun _ => rfl)) (rstart hb)
  refine ⟨fun _ => rfl, fun x hx => ?_, fun _ => ?_, fun _ => ?_⟩
  · have hx' : car x = false := hx
    refine Eq.trans ?_ (zeroB_pub b x hx').symm
    show isZ x = _
    unfold isZ; rw [hx']; rfl
  · rw [← e]; exact (WordRowsC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).g h.1
  · rw [← e]; exact of_decide_eq_true h.2

end ref

/-! ## A statement on which the checked run ends in `ok = true` -/

/-- The recording run's handles. -/
def RecH (_ : Data) : Type := UInt64

/-- The operations of `ops D`, with the scratch list in the token. -/
instance recOps (D : Data) : WordRowsC.RecvOps (RecH D) Rec where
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
  strideSum t zb K wb n base stride count :=
    WiringC.strideSum (H := WorkedWiring.RecH D) t zb K wb n base stride count
  node _ := pubW zero
  inv h := h

/-- One product row over one word `x`: `x · x = x`, bit by bit (the terms read word `0` through the
identity shift). Words `0 .. 9` are the header, then the shift, the flat rows' table, its constants, its
term offsets and its terms. -/
def words : List UInt64 :=
  [1, 1, 1, 0, 9, 10, 0, 0, 0, 0, 1, 14, 17, 21, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0]

/-- The evaluation: six challenges, six rounds of three values, the finals, a challenge, six rounds of two
values, the segment's value: thirty-four values, each padded by its own slot, and one product of two
carried values (slot `34` pads its wire). -/
def base : Data where
  w := wordsOf words
  ch := [one, zero, one, one, zero, zero, one, zero, one, one, zero, zero, one, one, zero, one, one, zero, zero]
  Ph := fun c tag =>
    if tag = 0 then (List.range 3).map fun i => (g2 (i == 1), some (3 * (c.length - 6) + i))
    else if tag = 1 then (List.range 3).map fun i => (one, some (18 + i))
    else if tag = 2 then (List.range 2).map fun i => (g2 (i == 0), some (21 + 2 * (c.length - 13) + i))
    else [(one, some 33)]
  scr := []
  prods := [(wireW (one, some 18), wireW (one, some 19), wireW (one, some 34))]
  qs := []

/-- The same with what its recording leaves. -/
def worked : Data := base.with (WordRowsC.receive (H := RecH base) Rec.start)

set_option maxRecDepth 100000 in
/-- **Some operations meet the word rows' clauses in the hiding mode**, at every bank at which the arena
holds, by an evaluation that did not fail and multiplied two carried values. -/
theorem worked_hiding : HidEnd.WordRowsSound (ops worked) (env worked) worked.Ph worked.arena :=
  fun _ hb => sound hb (by kernel_rfl)

/-- A bank at which its arena holds. -/
def bank : Nat → GF2 := bankOf [0]

theorem worked_holds : worked.arena.Holds bank := holds_of (by kernel_rfl)

/-- The transparent evaluation: the same statement and challenges, the messages in the clear. -/
def workedClear : Data := (base.clear bank).with (WordRowsC.receive (H := RecH (base.clear bank)) Rec.start)

/-- Replay the checked receiver on the supplied record at this bank. -/
noncomputable def checkClear (D : Data) (hb : D.arena.Holds bank) : RTb D bank hb :=
  WordRowsC.receive (H := RHb D bank hb) (T := RTb D bank hb) (rstart hb)

set_option maxRecDepth 100000 in
theorem workedClear_holds : workedClear.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
/-- The checked receiver validates every call and consumes exactly the recorded scratch
length. These are the two checks used to establish the operations' contract. -/
theorem worked_transparent :
    let t := checkClear workedClear workedClear_holds
    workedClear.qs = [] ∧ t.ok = true ∧ workedClear.scr.length = t.p.t.toNat ∧
    WordRowsCEnd.OpsSound (ops workedClear) (wrClear (env workedClear) workedClear.Ph bank) (workedClear.arena.at bank) := by
  intro t
  have h : (t.ok && decide (workedClear.scr.length = t.p.t.toNat)) = true := by kernel_rfl
  have hs := sound workedClear_holds h
  rw [Bool.and_eq_true] at h
  exact ⟨by kernel_rfl, h.1, of_decide_eq_true h.2, hs⟩

set_option maxRecDepth 100000 in
/-- Erasing scratch preserves the arena flag and empty query list but fails replay. -/
#tooth tooth_empty_scratch :
    (checkClear { workedClear with scr := [] } (holds_of (by kernel_rfl))).ok = false := by
  kernel_rfl

#assert_std_axioms refHom sound worked_hiding worked_holds workedClear_holds worked_transparent tooth_empty_scratch

end Dsig.Verifier.WorkedWordRows
