-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WorkedForms
import Dsig.Verifier.SealCEnd

/-! # The product check's and the bank fold's clauses are met by an evaluation

As `Dsig.Verifier.WorkedWiring` for the wiring: some operations meet every clause of
`SealCEnd.CheckSound` and of `SealCEnd.FoldSound`, at an evaluation that did not fail. The operations
are those of `Dsig.Verifier.WorkedForms`: a handle is a word that spells the carried value it names, so
a factor, a slot and a recorded query are handles like any other, and the queries a check keeps can be
folded by the same operations.

* `Seal`: an evaluation as data: the words, the messages by tag, the drawn challenge, the factors' and
  the recorded queries' handles, and what the arena holds at the end.
* `sops S`: its operations, functions on words as the externs `se_*` are.
* `sref`: the paired run (`SealCEnd.pair`) with a Boolean beside every handle and token that says each
  call passed its check; `check_sound`, `fold_sound`: a run that ends in `ok = true` proves the paired
  run's `g`, and the kernel computes it.
* `srec`: the same operations with the scratch list and the queries in the token, to record what an
  evaluation leaves.

`Dsig.Verifier.HidArena.Worked` is one product over any commutative ring, by hand. This module is over
`GF(2)` and for any number of products and queries; `Dsig.Verifier.WorkedFlatHid` runs it. -/

namespace Dsig.Verifier.WorkedSeal

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena Dsig.Verifier.WorkedForms
open Dsig.Verifier.WiringCEnd (PH)
open Dsig.Verifier.SealCEnd (PT Pair PairT)

set_option autoImplicit false

/-- An evaluation of the product check, or of the bank fold: the words (`base, sends, p`; the fold's
`[n]`), the messages by tag in the clear, the drawn challenge (`e`; the fold's `λ`), the handles of the
factors and of the recorded queries, and the arena's scratch list and queries at the end. -/
structure Seal where
  w : UInt64 → UInt64
  msg : Nat → List GF2
  e : GF2
  fac : Nat → Nat → UInt64
  q : Nat → UInt64
  scr : List UInt64
  qs : List UInt64

/-- The evaluation as `WorkedForms` reads one: no product of two carried values. -/
def Seal.data (S : Seal) : Data where
  w := S.w
  ch := [S.e]
  Ph := fun _ _ => []
  scr := S.scr
  prods := []
  qs := S.qs

/-- A message in the clear, as received values with no slot. -/
def clearMsg (l : List GF2) : List (GF2 × Option Nat) := l.map fun v => (v, none)

theorem clearMsg_padv (b : Nat → GF2) (l : List GF2) : (clearMsg l).map (padv b) = l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show padv b (v, none) :: (clearMsg l).map (padv b) = v :: l
    rw [ih]; rfl

/-- The operations of the evaluation `S`. -/
@[reducible] def sops (S : Seal) : SealC.Ops UInt64 UInt64 where
  mul := mulW []
  add := addW
  word := S.w
  get _ i := S.scr.getD i.toNat 0
  recv t _ k := t + k
  draw t := t + 1
  assertZero t _ := t
  factor j i := S.fac j.toNat i.toNat
  slot s := wireW (zero, some s.toNat)
  query i := S.q i.toNat

/-- The model's environment under the bank `b`: the factors' and the queries' values under it. -/
def senv (S : Seal) (b : Nat → GF2) : SealCModel.Env GF2 :=
  ⟨S.w, S.msg, S.e, fun j i => (carry (S.fac j i)).eval b, b, fun i => (carry (S.q i)).eval b⟩

section ref

variable (S : Seal) (b : Nat → GF2)

/-- A handle of the checked run. -/
abbrev SH : Type := Chk (PH (S.data.arena.at b)) PH.g

/-- A token of the checked run. -/
abbrev ST : Type := Chk (PT (S.data.arena.at b)) PT.g

/-- The checked run's handles and tokens, indexed by what its checks read: that the arena holds at the
bank. -/
def SHb (_ : S.data.arena.Holds b) : Type := SH S b
def STb (_ : S.data.arena.Holds b) : Type := ST S b

variable {S b}
variable (hb : S.data.arena.Holds b)

/-- **The checked run's operations.** -/
noncomputable instance sref : SealC.Ops (SHb S b hb) (STb S b hb) where
  mul x y := ⟨SealC.Ops.mul (H := Pair (sops S) (senv S b) (S.data.arena.at b)) x.p y.p,
    x.ok && y.ok && mulOk [] x.p.a y.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1.1, y.g h.1.2, eval_mulW b [] (fun _ hp => (List.not_mem_nil hp).elim) _ _ h.2⟩⟩
  add x y := ⟨SealC.Ops.add (H := Pair (sops S) (senv S b) (S.data.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  word := S.w
  get t i := ⟨SealC.Ops.get (H := Pair (sops S) (senv S b) (S.data.arena.at b)) t.p i,
    t.ok && decide (i.toNat < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, of_decide_eq_true h.2, rfl⟩⟩
  recv t tag k := ⟨SealC.Ops.recv (Pair (sops S) (senv S b) (S.data.arena.at b)) t.p tag k,
    t.ok && small t.p.t && small k && recvOk S.data (clearMsg (S.msg tag.toNat)) t.p.t k, fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, fun u hu => ?_⟩
      have := recv_of_ok h.2 b u hu
      rw [clearMsg_padv] at this
      exact this⟩
  draw t := ⟨SealC.Ops.draw (Pair (sops S) (senv S b) (S.data.arena.at b)) t.p,
    t.ok && small t.p.t && entryOk S.data t.p.t.toNat (pubW S.e), fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1, small_succ h.1.2, ?_⟩
      show (carry (S.scr.getD _ 0)).eval b = _
      rw [show S.scr.getD t.p.t.toNat 0 = pubW S.e from of_decide_eq_true h.2]; exact eval_pubW' b _⟩
  assertZero t x := ⟨SealC.Ops.assertZero (H := Pair (sops S) (senv S b) (S.data.arena.at b)) t.p x.p,
    t.ok && x.ok && zeroOk S.data x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1, x.g h.1.2, rfl, zero_of_ok h.2 hb⟩⟩
  factor j i := ⟨SealC.Ops.factor (H := Pair (sops S) (senv S b) (S.data.arena.at b))
    (T := PairT (sops S) (senv S b) (S.data.arena.at b)) j i, true, fun _ => rfl⟩
  slot s := ⟨SealC.Ops.slot (H := Pair (sops S) (senv S b) (S.data.arena.at b))
    (T := PairT (sops S) (senv S b) (S.data.arena.at b)) s, decide (s.toNat < 62), fun h => by
      show (carry (wireW (zero, some s.toNat))).eval b = b s.toNat
      rw [eval_wireW b (zero, some s.toNat) h]
      exact zero_add _⟩
  query i := ⟨SealC.Ops.query (H := Pair (sops S) (senv S b) (S.data.arena.at b))
    (T := PairT (sops S) (senv S b) (S.data.arena.at b)) i, true, fun _ => rfl⟩

/-- **The checked run is the paired run beside its checks.** -/
theorem refHom : SealCEnd.Hom (H₁ := SHb S b hb) (T₁ := STb S b hb)
    (H₂ := Pair (sops S) (senv S b) (S.data.arena.at b)) (T₂ := PairT (sops S) (senv S b) (S.data.arena.at b))
    (fun x => Chk.p x) (fun t => Chk.p t) where
  mul _ _ := rfl
  add _ _ := rfl
  word _ := rfl
  get _ _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  factor _ _ := rfl
  slot _ := rfl
  query _ := rfl

/-- The first token. -/
def sstart : STb S b hb := ⟨SealCEnd.start _, true, fun _ => trivial⟩

/-- **A checked product check that ends in `ok = true` meets `CheckSound`.** -/
theorem check_sound (h : (SealC.check (SHb S b hb) (T := STb S b hb) (sstart hb)).ok = true) :
    SealCEnd.CheckSound (sops S) (senv S b) (S.data.arena.at b) := by
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  have e : (SealC.check (SHb S b hb) (T := STb S b hb) (sstart hb)).p =
      SealC.check (Pair (sops S) (senv S b) (S.data.arena.at b)) (T := PairT (sops S) (senv S b) (S.data.arena.at b))
        (SealCEnd.start (S.data.arena.at b)) :=
    SealCEnd.check_hom (refHom hb) (sstart hb)
  rw [← e]; exact (SealC.check (SHb S b hb) (T := STb S b hb) (sstart hb)).g h

/-- **A checked bank fold that ends in `ok = true` meets `FoldSound`.** -/
theorem fold_sound (h : (SealC.fold (SHb S b hb) (T := STb S b hb) (sstart hb)).ok = true) :
    SealCEnd.FoldSound (sops S) (senv S b) (S.data.arena.at b) := by
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  have e : (SealC.fold (SHb S b hb) (T := STb S b hb) (sstart hb)).p =
      SealC.fold (Pair (sops S) (senv S b) (S.data.arena.at b)) (T := PairT (sops S) (senv S b) (S.data.arena.at b))
        (SealCEnd.start (S.data.arena.at b)) :=
    SealCEnd.fold_hom (refHom hb) (sstart hb)
  rw [← e]; exact (SealC.fold (SHb S b hb) (T := STb S b hb) (sstart hb)).g h

end ref

/-! ## Recording what the arena ends with -/

/-- The recording run's handles. -/
def RecH (_ : Seal) : Type := UInt64

/-- The operations of `sops S`, with the scratch list and the queries in the token. -/
instance srec (S : Seal) : SealC.Ops (RecH S) Rec where
  mul := mulW []
  add := addW
  word := S.w
  get t i := t.s.getD i.toNat 0
  recv t tag k := { t with s := t.s ++ msgW (clearMsg (S.msg tag.toNat)) k }
  draw t := { t with s := t.s ++ [pubW S.e], d := t.d + 1 }
  assertZero t h := if isZ h then t else { t with qs := t.qs ++ [@id UInt64 h] }
  factor j i := S.fac j.toNat i.toNat
  slot s := wireW (zero, some s.toNat)
  query i := S.q i.toNat

/-- The evaluation with the list and the queries of its recording. -/
def Seal.with (S : Seal) (r : Rec) : Seal := { S with scr := r.s, qs := r.qs }

#assert_std_axioms clearMsg_padv refHom check_sound fold_sound

end Dsig.Verifier.WorkedSeal
