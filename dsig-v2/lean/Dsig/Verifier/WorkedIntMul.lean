-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WorkedForms
import Dsig.Verifier.HidEnd
import Dsig.Tooth

/-! # The multiplier's clauses are met by an evaluation

As `Dsig.Verifier.WorkedWiring` for the wiring: some operations meet every clause of
`IntMulCEnd.OpsSound` and `HidEnd.IntMulSound`, at an evaluation that did not fail. -/

namespace Dsig.Verifier.WorkedIntMul

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Piop.Twist (eqTab)
open Dsig.BinField (npow sqIter)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena Dsig.Verifier.WorkedForms
open Dsig.Verifier.WiringCEnd (PH)
open Dsig.Verifier.IntMulCEnd (PT Pair PairT)

set_option autoImplicit false

/-- The statement's environment; its messages are `D.Ph`. The generator is `1` and every basis element
`1`: what `GF(2)` has. -/
def env (D : Data) : IntMulCSound.Env GF2 := ⟨one, fun _ => one, D.w, fun _ _ => [], D.ch⟩

/-- The entries `b .. b + n` of the final scratch list, as public values. -/
def entries (l : List UInt64) (b n : Nat) : List GF2 := (List.range n).map fun u => cst (l.getD (b + u) 0)

theorem sqIter_id (x : GF2) (j : Nat) : sqIter x j = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : mul x x = x := (by decide : ∀ v : Bool, mul (g2 v) (g2 v) = g2 v) x
    show sqIter (mul x x) j = x
    rw [h, ih]

/-- The operations of the evaluation `D`. -/
@[reducible] def ops (D : Data) : IntMulC.Ops UInt64 UInt64 where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  sub := addW
  frob h _ := h
  gpow o := pubW (npow (one : GF2) (IntMulCSound.weight (env D) o))
  basis _ j := pubW (sqIter (one : GF2) j.toNat)
  eqIdx _ b n i := pubW (eqTab (entries D.scr b.toNat n.toNat) i.toNat)
  word := D.w
  push t _ := t + 1
  get _ i := D.scr.getD i.toNat 0
  len t := t
  isZero := isZ
  recv t _ k := t + k
  draw t := t + 1
  assertZero t _ := t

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

include hb in
theorem mulEq (x y : UInt64) (h : mulOk D.prods x y = true) :
    (carry (mulW D.prods x y)).eval b = mul ((carry x).eval b) ((carry y).eval b) := eval_mulW b _ hb.prods x y h

theorem mulOk_pub (x : UInt64) (v : GF2) : mulOk D.prods x (pubW v) = true := by
  unfold mulOk; rw [car_pubW]; simp

/-- **The checked run's operations.** -/
noncomputable instance ref : IntMulC.Ops (RHb D b hb) (RTb D b hb) where
  mul x y := ⟨IntMulC.Ops.mul (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) x.p y.p,
    x.ok && y.ok && mulOk D.prods x.p.a y.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1.1, y.g h.1.2, mulEq hb _ _ h.2⟩⟩
  add x y := ⟨IntMulC.Ops.add (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  zero := ⟨IntMulC.Ops.zero (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)), true, fun _ => by
    show (carry (IntMulC.Ops.zero (H := UInt64) (self := ops D))).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  one := ⟨IntMulC.Ops.one (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)), true, fun _ => by
    show (carry (IntMulC.Ops.one (H := UInt64) (self := ops D))).eval b = (one : GF2)
    exact eval_pubW' b _⟩
  sub x y := ⟨IntMulC.Ops.sub (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  frob x j := ⟨IntMulC.Ops.frob (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) x.p j, x.ok, fun h => ⟨x.g h, (sqIter_id _ _).symm⟩⟩
  gpow o := ⟨IntMulC.Ops.gpow (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) o, true, fun _ => eval_pubW' b _⟩
  basis t j := ⟨IntMulC.Ops.basis (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t j, true, fun _ => eval_pubW' b _⟩
  eqIdx t c n i := ⟨IntMulC.Ops.eqIdx (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t.p c n i,
    t.ok && (List.range n.toNat).all fun u => decide (c.toNat + u < t.p.t.toNat) && !car (D.scr.getD (c.toNat + u) 0),
    fun h => by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true'] at h
      refine ⟨t.g h.1, ?_⟩
      obtain ⟨i1, -, i3⟩ := t.p.inv (t.g h.1)
      show (carry (pubW (eqTab (entries D.scr c.toNat n.toNat) i.toNat))).eval b = _
      rw [eval_pubW']
      refine congrArg (fun l => eqTab l i.toNat) (List.map_congr_left fun u hu => ?_)
      have hu' := h.2 u (List.mem_range.1 hu)
      exact (eval_pubW b _ hu'.2).symm.trans (i3 _ (i1 ▸ hu'.1))⟩
  word := D.w
  push t x := ⟨IntMulC.Ops.push (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t.p x.p,
    t.ok && x.ok && small t.p.t && entryOk D t.p.t.toNat x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, x.g h.1.1.2, small_succ h.1.2, of_decide_eq_true h.2⟩⟩
  get t i := ⟨IntMulC.Ops.get (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t.p i,
    t.ok && decide (i.toNat < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, of_decide_eq_true h.2, rfl⟩⟩
  len t := if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
  isZero _ := false
  recv t tag k := ⟨IntMulC.Ops.recv (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t.p tag k,
    t.ok && small t.p.t && small k && recvOk D (D.Ph (D.ch.take t.p.σ.d) tag.toNat) t.p.t k, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, recv_of_ok h.2 b⟩⟩
  draw t := ⟨IntMulC.Ops.draw (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t.p,
    t.ok && small t.p.t && entryOk D t.p.t.toNat (pubW (D.ch.getD t.p.σ.d zero)), fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1, small_succ h.1.2, ?_⟩
      show (carry (D.scr.getD _ 0)).eval b = _
      rw [of_decide_eq_true h.2]; exact eval_pubW' b _⟩
  assertZero t x := ⟨IntMulC.Ops.assertZero (H := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) t.p x.p,
    t.ok && x.ok && zeroOk D x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1, x.g h.1.2, rfl, zero_of_ok h.2 hb⟩⟩

/-- **The checked run is the paired run beside its checks.** -/
theorem refHom : IntMulCRecord.Hom (H₁ := RHb D b hb) (T₁ := RTb D b hb)
    (H₂ := Pair (ops D) (imClear (env D) D.Ph b) (D.arena.at b)) (T₂ := PairT (ops D) (imClear (env D) D.Ph b) (D.arena.at b))
    (fun x => Chk.p x) (fun t => Chk.p t) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  sub _ _ := rfl
  frob _ _ := rfl
  gpow _ := rfl
  basis _ _ := rfl
  eqIdx _ _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len t := by
    show UInt64.ofNat t.p.σ.s.length = if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
    by_cases h : t.ok = true
    · rw [ite_eq_left h, ← (t.p.inv (t.g h)).1, UInt64.ofNat_toNat]
    · rw [ite_eq_right h]
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl

/-- The first token. -/
def rstart : RTb D b hb := ⟨IntMulCEnd.start _, true, fun _ => trivial⟩

/-- **A checked run that ends in `ok = true`, at the scratch list's length, meets `OpsSound`.** -/
theorem sound
    (h : ((IntMulC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).ok &&
      decide (D.scr.length = (IntMulC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).p.t.toNat)) = true) :
    IntMulCEnd.OpsSound (ops D) (imClear (env D) D.Ph b) (D.arena.at b) := by
  rw [Bool.and_eq_true] at h
  have e : (IntMulC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).p =
      IntMulCEnd.run (ops D) (imClear (env D) D.Ph b) (D.arena.at b) :=
    IntMulCRecord.receive_hom (refHom hb) (rstart hb)
  refine ⟨fun _ => rfl, fun _ => ?_, fun _ => ?_⟩
  · rw [← e]; exact (IntMulC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).g h.1
  · rw [← e]; exact of_decide_eq_true h.2

end ref

/-! ## A statement on which the checked run ends in `ok = true` -/

/-- The recording run's handles. -/
def RecH (_ : Data) : Type := UInt64

/-- The operations of `ops D`, with the scratch list in the token. -/
instance recOps (D : Data) : IntMulC.Ops (RecH D) Rec where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  sub := addW
  frob h _ := h
  gpow o := pubW (npow (one : GF2) (IntMulCSound.weight (env D) o))
  basis _ j := pubW (sqIter (one : GF2) j.toNat)
  eqIdx t b n i := pubW (eqTab (entries t.s b.toNat n.toNat) i.toNat)
  word := D.w
  push t h := { t with s := t.s ++ [@id UInt64 h] }
  get t i := t.s.getD i.toNat 0
  len t := UInt64.ofNat t.s.length
  isZero := isZ
  recv t tag k := { t with s := t.s ++ msgW (D.Ph (D.ch.take t.d) tag.toNat) k }
  draw t := { t with s := t.s ++ [pubW (D.ch.getD t.d zero)], d := t.d + 1 }
  assertZero t h := if isZ h then t else { t with qs := t.qs ++ [@id UInt64 h] }

/-- One group of one row and one product of one-bit factors, `g^(a b) = g^c`: `a` is bit `0` of word `0`,
`b` of word `1`, `c` of word `0`. -/
def words : List UInt64 :=
  [0, 1, 1, 1, 5, 1, 1, 1, 0, 27, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0]

/-- The first slot of the message `tag` received after `d` challenges. -/
def slotAt (d tag : Nat) : Nat :=
  if tag = 0 then 0 else if tag = 11 then 1 else if tag = 4 then 5 else if tag = 5 then 6
  else if tag = 13 then 8 else if tag = 16 then 10 + 2 * (d - 6) else if tag = 19 then 22
  else if tag = 17 then 23 else if tag = 18 then 25 else if tag = 20 then 26 else 28

/-- The evaluation: fourteen challenges, thirty received values, each padded by its own slot but the column
`ŝ` (message `3`), which is sent in the clear. -/
def base : Data where
  w := wordsOf words
  ch := [one, one, zero, zero, zero, one, zero, zero, zero, zero, zero, zero, one, zero]
  Ph := fun c tag => if tag = 3 then [(zero, none)]
    else (List.range 4).map fun i => (g2 ((c.length + tag + i) % 2 == 0), some (slotAt c.length tag + i))
  scr := []
  prods := [(wireW (one, some 1), wireW (zero, some 2), wireW (zero, some 29)),
    (wireW (one, some 3), wireW (zero, some 4), wireW (zero, some 30)),
    (wireW (zero, some 7), wireW (zero, some 6), wireW (one, some 31)),
    (wireW (zero, some 8), wireW (one, some 9), wireW (one, some 32))]
  qs := []

/-- The same with what its recording leaves. -/
def worked : Data := base.with (IntMulC.receive (H := RecH base) Rec.start)

set_option maxRecDepth 100000 in
/-- **Some operations meet the multiplier's clauses in the hiding mode**, at every bank at which the arena
holds, by an evaluation that did not fail and made four products of two carried values. -/
theorem worked_hiding : HidEnd.IntMulSound (ops worked) (env worked) worked.Ph worked.arena :=
  fun _ hb => sound hb (by kernel_rfl)

/-- A bank at which its arena holds. -/
def bank : Nat → GF2 := bankOf [0, 6, 7, 10, 18, 32]

theorem worked_holds : worked.arena.Holds bank := holds_of (by kernel_rfl)

/-- The transparent evaluation: the same statement and challenges, the messages in the clear. -/
def workedClear : Data := (base.clear bank).with (IntMulC.receive (H := RecH (base.clear bank)) Rec.start)

/-- Replay the checked receiver on the supplied record at this bank. -/
noncomputable def checkClear (D : Data) (hb : D.arena.Holds bank) : RTb D bank hb :=
  IntMulC.receive (H := RHb D bank hb) (T := RTb D bank hb) (rstart hb)

set_option maxRecDepth 100000 in
theorem workedClear_holds : workedClear.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
/-- The checked receiver validates every call and consumes exactly the recorded scratch
length. These are the two checks used to establish the operations' contract. -/
theorem worked_transparent :
    let t := checkClear workedClear workedClear_holds
    workedClear.qs = [] ∧ t.ok = true ∧ workedClear.scr.length = t.p.t.toNat ∧
    IntMulCEnd.OpsSound (ops workedClear) (imClear (env workedClear) workedClear.Ph bank) (workedClear.arena.at bank) := by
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

end Dsig.Verifier.WorkedIntMul
