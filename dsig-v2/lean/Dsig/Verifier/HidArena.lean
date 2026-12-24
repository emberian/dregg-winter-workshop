-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCHid
import Dsig.Verifier.SealCEnd
import Dsig.Verifier.ClaimBatchCEnd
import Dsig.Tactics.FieldAlg

/-! # The Rust arena of a hiding evaluation, and its reading under a mask bank

In the hiding mode a handle of `intmul_lean::Arena` names a public field element or a carried value
(`hidden::Hid`: a constant and a linear form in the bank's slots). Three of the arena's calls do
something a field element cannot show:

* a product of two carried values is the proof's next padded product wire, and the run's
  `Recorder` keeps the two factors (`HArena.prods`);
* a check of a carried value is a query on the bank, kept (`HArena.qs`);
* the zero test answers exactly for a public value and `false` for a carried one.

So an equation "the handle returned names the product" is true at the banks at which the product's
wire is the product of its factors, and "the checked handle is zero" at those at which the query
is zero. `HArena.Holds b` is both, for everything the evaluation kept, and `HArena.at b` is the
arena read at `b`: the arena of field values that the receivers' End modules speak of.
`Dsig.Verifier.HidEnd` states each receiver's trust as its `OpsSound` of `A.at b` for every `b` at
which `A.Holds b`.

What Rust does at a call names no bank: `Prod`, `Zero`. `Prod.at`, `Zero.at` read them at a bank
at which the arena holds, which is how the clauses `Call.mul` and `Call.assertZero` of the End
modules are met.

`Worked`: one product carried through the product check over any commutative ring: an arena and
operations on its handles that meet every clause of `SealCEnd.CheckSound` (`Worked.checkSound`), and
messages at which it holds, for any factors, challenge and bank (`Worked.holds`). -/

namespace Dsig.Verifier.HidArena

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCHid

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-- What the Rust arena of a hiding evaluation holds at its end: each handle's carried value, the
scratch list of handles, whether the evaluation did not fail, the products of two carried values
in the order made (the factors, then the wire), and the bank queries kept. -/
structure HArena (F : Type) where
  carry : UInt64 → BH F
  scr : List UInt64
  ok : Bool
  prods : List (BH F × BH F × BH F)
  qs : List (BH F)

/-- **The arena holds at the bank `b`**: every product's wire is the product of its factors, and
every query is zero. -/
structure HArena.Holds (A : HArena F) (b : Nat → F) : Prop where
  prods : ∀ p, p ∈ A.prods → p.2.2.eval b = mul (p.1.eval b) (p.2.1.eval b)
  qs : ∀ q, q ∈ A.qs → q.eval b = zero

/-- The arena read at the bank `b`. A handle is tested as zero only when it names a public value. -/
def HArena.at (A : HArena F) (b : Nat → F) : WiringCEnd.Arena F :=
  ⟨fun h => (A.carry h).eval b, A.scr, A.ok, fun h => (A.carry h).car = false⟩

/-- The same as the claim batch's End module writes it. -/
def HArena.atCb (A : HArena F) (b : Nat → F) : ClaimBatchCEnd.Arena F :=
  ⟨fun h => (A.carry h).eval b, A.scr, A.ok, fun h => (A.carry h).car = false⟩

/-- **What a product returns**, for the operands `a`, `c` and the handle `out`: the product at every
bank (an operand is public, `Arena::mul`), or the wire of a product the run kept
(`Recorder::mul`). -/
def Prod (A : HArena F) (a c out : UInt64) : Prop :=
  (∀ b, (A.carry out).eval b = mul ((A.carry a).eval b) ((A.carry c).eval b)) ∨
    (A.carry a, A.carry c, A.carry out) ∈ A.prods

/-- **What a check that did not fail the evaluation says of `h`**: zero at every bank (a public
zero), or a query kept (`Recorder::zero`). -/
def Zero (A : HArena F) (h : UInt64) : Prop := (∀ b, (A.carry h).eval b = zero) ∨ A.carry h ∈ A.qs

theorem Prod.at {A : HArena F} {a c out : UInt64} (h : Prod A a c out) {b : Nat → F} (hb : A.Holds b) :
    (A.at b).val out = mul ((A.at b).val a) ((A.at b).val c) := by
  rcases h with h | h
  · exact h b
  · exact hb.prods _ h

theorem Zero.at {A : HArena F} {h : UInt64} (hz : Zero A h) {b : Nat → F} (hb : A.Holds b) :
    (A.at b).val h = zero := by
  rcases hz with hz | hz
  · exact hz b
  · exact hb.qs _ hz

/-! ## A worked arena -/

namespace Worked

/-- One product: its factors `f`, `g`, the proof's wire `w`, cross term `x`, opened value `z`, and
the drawn `e`; the run's slots are `0` (the wire's pad), `1` and `2`. -/
structure Data (F : Type) where
  f : BH F
  g : BH F
  w : F
  x : F
  z : F
  e : F

/-- The value each handle of the product check names, in the order the check makes them. -/
def carry (D : Data F) (h : UInt64) : BH F :=
  match h.toNat with
  | 1 => BH.pub D.w
  | 2 => BH.pub D.x
  | 3 => BH.pub D.e
  | 4 => BH.pub D.z
  | 5 => D.f
  | 6 => D.g
  | 7 => BH.pad zero 0
  | 8 => BH.pad zero 1
  | 9 => BH.pad zero 2
  | 10 => BH.lift2 D.f (BH.pub D.e) mul
  | 11 => BH.lift2 (BH.lift2 D.f (BH.pub D.e) mul) (BH.pad zero 1) add
  | 12 => BH.lift2 (BH.lift2 (BH.lift2 D.f (BH.pub D.e) mul) (BH.pad zero 1) add) (BH.pub D.z) add
  | 13 => BH.lift2 D.g (BH.pub D.z) mul
  | 14 => BH.pad D.w 0
  | 15 => BH.lift2 (BH.pad D.w 0) (BH.pub D.e) mul
  | 16 => BH.lift2 (BH.lift2 D.g (BH.pub D.z) mul) (BH.lift2 (BH.pad D.w 0) (BH.pub D.e) mul) add
  | 17 => BH.pad D.x 2
  | 18 => BH.lift2 (BH.lift2 (BH.lift2 D.g (BH.pub D.z) mul) (BH.lift2 (BH.pad D.w 0) (BH.pub D.e) mul) add)
      (BH.pad D.x 2) add
  | _ => BH.pub zero

/-- The operations on those handles. -/
@[reducible] def ops : SealC.Ops UInt64 UInt64 where
  mul a c := if a = 5 ∧ c = 3 then 10 else if a = 6 ∧ c = 4 then 13 else if a = 14 ∧ c = 3 then 15 else 0
  add a c := if a = 10 ∧ c = 8 then 11 else if a = 11 ∧ c = 4 then 12 else if a = 1 ∧ c = 7 then 14
    else if a = 13 ∧ c = 15 then 16 else if a = 2 ∧ c = 9 then 17 else if a = 16 ∧ c = 17 then 18 else 0
  word i := if i = 2 then 1 else 0
  get _ i := i + 1
  recv t _ k := t + k
  draw t := t + 1
  assertZero t _ := t
  factor _ i := i + 5
  slot s := s + 7
  query _ := 0

/-- The arena at the check's end: the scratch list is the wire, the cross term, `e` and the opened
value, and the two facts are the queries kept. -/
def arena (D : Data F) : HArena F := ⟨carry D, [1, 2, 3, 4], true, [], [carry D 12, carry D 18]⟩

/-- The check's environment at the bank `b`. -/
def env (D : Data F) (b : Nat → F) : SealCModel.Env F :=
  ⟨ops.word, fun tag => if tag = 0 then [D.w] else if tag = 1 then [D.x] else [D.z], D.e,
    fun _ i => ((if i = 0 then D.f else D.g).eval b), b, fun _ => zero⟩

set_option maxHeartbeats 800000 in
/-- **The product check's clauses are met** by this evaluation, which did not fail and kept two
queries, at every bank at which its arena holds. -/
theorem checkSound (D : Data F) (b : Nat → F) (hb : (arena D).Holds b) :
    SealCEnd.CheckSound ops (env D b) ((arena D).at b) := by
  have q1 : (carry D 12).eval b = zero := hb.qs _ (by simp [arena])
  have q2 : (carry D 18).eval b = zero := hb.qs _ (by simp [arena])
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  let P := SealCEnd.Pair ops (env D b) ((arena D).at b)
  let T : SealCEnd.PairT ops (env D b) ((arena D).at b) :=
    SealC.Ops.recv P (SealC.Ops.draw P (SealC.Ops.recv P (SealC.Ops.recv P (SealCEnd.start _) 0 1) 1 1)) 2 1
  have e : SealC.check P (SealCEnd.start ((arena D).at b)) = SealC.checkFrom P (0 + 0) 1 0 T := rfl
  have e0 : SealC.checkFrom P (0 + 0) 1 0 T = SealC.checkFrom P (0 + 0) 1 (0 + 1)
      (SealC.Ops.assertZero (SealC.Ops.assertZero T
        (SealC.opens (0 + 0 + 3 * 0) (SealC.Ops.get T (2 * 1)) (SealC.Ops.get T (2 * 1 + 1 + 0)) 0 : P))
        (SealC.ties (0 + 0 + 3 * 0) (SealC.Ops.get T (2 * 1)) (SealC.Ops.get T (2 * 1 + 1 + 0))
          (SealC.Ops.get T 0) (SealC.Ops.get T (1 + 0)) 0 : P)) := by
    conv => lhs; rw [SealC.checkFrom]
    simp only [show (0 : UInt64) < 1 by decide, ↓reduceDIte]
  have e1 : ∀ t, SealC.checkFrom P (0 + 0) 1 (0 + 1) t = t := fun t => by
    rw [SealC.checkFrom]; simp only [show ¬ (0 : UInt64) + 1 < 1 by decide, ↓reduceDIte]
  show (SealC.check P (SealCEnd.start ((arena D).at b))).g
  rw [e, e0, e1]
  have hu : ∀ u : Nat, u < (1 : UInt64).toNat → u = 0 := fun u h => Nat.lt_one_iff.1 h
  have hT : T.g := ⟨⟨⟨⟨trivial, rfl, fun u h => by cases hu u h; rfl⟩, rfl, fun u h => by cases hu u h; rfl⟩,
    rfl, rfl⟩, rfl, fun u h => by cases hu u h; rfl⟩
  have g0 : (SealC.Ops.get T 0 : P).g := ⟨hT, (by decide : (0 : Nat) < 4), rfl⟩
  have g1 : (SealC.Ops.get T (1 + 0) : P).g := ⟨hT, (by decide : (1 : Nat) < 4), rfl⟩
  have g2 : (SealC.Ops.get T (2 * 1) : P).g := ⟨hT, (by decide : (2 : Nat) < 4), rfl⟩
  have g3 : (SealC.Ops.get T (2 * 1 + 1 + 0) : P).g := ⟨hT, (by decide : (3 : Nat) < 4), rfl⟩
  have pad : ∀ (v : F) (n : Nat), (BH.pad v n).eval b = add v ((BH.pad zero n).eval b) := fun v n => by
    show add v (b n) = add v (add zero (b n)); rw [zero_add]
  have cm : ∀ a c o : UInt64, ops.mul a c = o → carry D o = BH.lift2 (carry D a) (carry D c) mul →
      SealCEnd.Call.mul ops ((arena D).at b) a c := fun a c o h1 h2 => by
    show (carry D (ops.mul a c)).eval b = mul ((carry D a).eval b) ((carry D c).eval b)
    rw [h1, h2, eval_lift2]
  have ca : ∀ a c o : UInt64, ops.add a c = o → (carry D o).eval b = add ((carry D a).eval b) ((carry D c).eval b) →
      SealCEnd.Call.add ops ((arena D).at b) a c := fun a c o h1 h2 => by
    show (carry D (ops.add a c)).eval b = add ((carry D a).eval b) ((carry D c).eval b)
    rw [h1, h2]
  have m1 := cm 5 3 10 (by decide) rfl
  have m2 := cm 6 4 13 (by decide) rfl
  have m3 := cm 14 3 15 (by decide) rfl
  have a1 := ca 10 8 11 (by decide) (eval_lift2 b (carry D 10) (carry D 8) add)
  have a2 := ca 11 4 12 (by decide) (eval_lift2 b (carry D 11) (carry D 4) add)
  have a3 := ca 1 7 14 (by decide) (pad D.w 0)
  have a4 := ca 13 15 16 (by decide) (eval_lift2 b (carry D 13) (carry D 15) add)
  have a5 := ca 2 9 17 (by decide) (pad D.x 2)
  have a6 := ca 16 17 18 (by decide) (eval_lift2 b (carry D 16) (carry D 17) add)
  exact ⟨⟨hT, ⟨⟨⟨rfl, g2, m1⟩, zero_add _, a1⟩, g3, a2⟩, rfl, q1⟩,
    ⟨⟨⟨rfl, g3, m2⟩, ⟨⟨g0, zero_add _, a3⟩, g2, m3⟩, a4⟩, ⟨g1, zero_add _, a5⟩, a6⟩, rfl, q2⟩

/-- **And its arena holds**: for any factors, any `e` and any bank there are messages (the honest
prover's) at which it does. -/
theorem holds (f g : BH F) (e : F) (b : Nat → F) :
    ∃ D : Data F, D.f = f ∧ D.g = g ∧ D.e = e ∧ (arena D).Holds b := by
  refine ⟨⟨f, g, sub (mul (f.eval b) (g.eval b)) (b 0), sub (mul (g.eval b) (b 1)) (b 2),
    sub zero (add (mul (f.eval b) e) (b 1)), e⟩, rfl, rfl, rfl, fun p hp => (by cases hp), fun q hq => ?_⟩
  simp only [arena, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (BH.lift2 (BH.lift2 (BH.lift2 f (BH.pub e) mul) (BH.pad zero 1) add) (BH.pub _) add).eval b = zero
    simp only [eval_lift2, eval_pub, eval_pad]
    field_alg
  · show (BH.lift2 (BH.lift2 (BH.lift2 g (BH.pub _) mul) (BH.lift2 (BH.pad _ 0) (BH.pub e) mul) add)
      (BH.pad _ 2) add).eval b = zero
    simp only [eval_lift2, eval_pub, eval_pad]
    field_alg

end Worked

#assert_std_axioms Prod.at Zero.at Worked.checkSound Worked.holds

end Dsig.Verifier.HidArena
