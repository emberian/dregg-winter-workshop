-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileSound
import PanZk.Zkvm.SolanaSquaredContractSound

/-!
# Expressions read from an Agile heap

Region 13 accepts a tree of constructor applications. Its children can have any sort, so the
relation deliberately permits mixed trees. It records the pointers, literal limbs, opcode
mask, loop limit and constructor identity that contribute to each expression.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Ast

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked Flat flat_bits flat_index)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64 exprBounded64)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.VaultFloor (Bits bitsOf)
open PanZk.ZkLean.AgileVerifier (bitsVal)

set_option autoImplicit false

open PanZk.ZkLean.KernelPrelude (k)
open PanZk.ZkLean.AgileVerifierEnv
open PanZk.ZkLean.HolographicRatchet (bitsE_bounded indexE_bounded)
open PanZk.ZkLean.SemVmBookSound (exprHash_inj_on HashEvent)

local infixl:65 " ⬝ " => Expr.app

inductive Shape (mem : Heap) : Word → Expr → Prop where
  | tmLit {p : Word} (tag : (mem p).1 = 0#64) :
      Shape mem p (k iTmLit ⬝ (bitsE (bitsOf (recAt mem (p + 2#64)).nat)))
  | tmReg {p : Word} (tag : (mem p).1 = 1#64) :
      Shape mem p (k iTmReg ⬝ (indexE (mem p).2.toNat))
  | tmRd {p : Word} {a b : Expr} (tag : (mem p).1 = 2#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iTmRd ⬝ a ⬝ b)
  | tmHash {p : Word} {a b : Expr} (tag : (mem p).1 = 3#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iTmHash ⬝ a ⬝ b)
  | tmAdd {p : Word} {a b : Expr} (tag : (mem p).1 = 4#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iTmAdd ⬝ a ⬝ b)
  | tmMul {p : Word} {a b : Expr} (tag : (mem p).1 = 5#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iTmMul ⬝ a ⬝ b)
  | tmOp {p : Word} {a b : Expr} (tag : (mem p).1 = 6#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iTmOp ⬝ (bitsE (bitsOf ((mem p).2 &&& 255#64).toNat)) ⬝ a ⬝ b)
  | tmSig {p : Word} {a b c d : Expr} (tag : (mem p).1 = 7#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b)
      (hc : Shape mem (mem (p + 2#64)).1 c) (hd : Shape mem (mem (p + 2#64)).2 d) :
      Shape mem p (k iTmSig ⬝ a ⬝ b ⬝ c ⬝ d)
  | tmExt {p : Word} (tag : (mem p).1 = 8#64) :
      Shape mem p (k iTmExt ⬝ (indexE (mem p).2.toNat))
  | fmTt {p : Word} (tag : (mem p).1 = 9#64) :
      Shape mem p (k iFmTt)
  | fmEq {p : Word} {a b : Expr} (tag : (mem p).1 = 10#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iFmEq ⬝ a ⬝ b)
  | fmAnd {p : Word} {a b : Expr} (tag : (mem p).1 = 11#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iFmAnd ⬝ a ⬝ b)
  | fmOr {p : Word} {a b : Expr} (tag : (mem p).1 = 12#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iFmOr ⬝ a ⬝ b)
  | codeSet {p : Word} {a : Expr} (tag : (mem p).1 = 13#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) :
      Shape mem p (k iCodeSet ⬝ a)
  | codeAssert {p : Word} {a : Expr} (tag : (mem p).1 = 14#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) :
      Shape mem p (k iCodeAssert ⬝ a)
  | codeSeq {p : Word} {a b : Expr} (tag : (mem p).1 = 15#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iCodeSeq ⬝ a ⬝ b)
  | codeLoop {p : Word} {a : Expr} (tag : (mem p).1 = 16#64) (limit : (mem p).2.toNat ≤ 256)
      (ha : Shape mem (mem (p + 1#64)).1 a) :
      Shape mem p (k iCodeLoop ⬝ (bitsE (bitsOf (mem p).2.toNat)) ⬝ a)
  | tmsNil {p : Word} (tag : (mem p).1 = 17#64) :
      Shape mem p (k iTmsNil)
  | tmsCons {p : Word} {a b : Expr} (tag : (mem p).1 = 18#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iTmsCons ⬝ a ⬝ b)
  | portsNil {p : Word} (tag : (mem p).1 = 19#64) :
      Shape mem p (k iPortsNil)
  | portsCons {p : Word} {a : Expr} (tag : (mem p).1 = 20#64)
      (ha : Shape mem (mem (p + 1#64)).2 a) :
      Shape mem p (k iPortsCons ⬝ (indexE (mem p).2.toNat) ⬝ (bitsE (bitsOf (recAt mem (p + 2#64)).nat)) ⬝ a)
  | lblsNil {p : Word} (tag : (mem p).1 = 21#64) :
      Shape mem p (k iLblsNil)
  | lblsCons {p : Word} {a b : Expr} (tag : (mem p).1 = 22#64)
      (ha : Shape mem (mem (p + 1#64)).1 a) (hb : Shape mem (mem (p + 1#64)).2 b) :
      Shape mem p (k iLblsCons ⬝ (indexE (mem p).2.toNat) ⬝ a ⬝ b)

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {p : Word} {e : Expr} {d : Dg}

theorem Shape.flat (h : Shape mem p e) : Flat e = true := by
  induction h <;> simp only [Flat, List.all_nil, flat_bits, flat_index, *, Bool.and_self]

theorem Shape.bounded (h : Shape mem p e) : exprBounded64 e := by
  induction h <;>
    simp only [exprBounded64, bitsE_bounded, indexE_bounded, *, and_true] <;>
    exact ⟨by decide, fun _ h => by cases h⟩

/-- An actual opening of the digest at a node, with the machine's query evidence. -/
def Checked (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (p : Word) (d : Dg) : Prop :=
  ∃ e, Shape mem p e ∧ Nm H Q d e

/-- Bind a machine opening to a separately authenticated expression on the same query set. -/
theorem Checked.bind (h : Checked H Q mem p d) (name : Nm H Q d e)
    (bound : exprBounded64 e) (nb : ¬ HashEvent H Q) : Shape mem p e := by
  obtain ⟨f, s, hf⟩ := h
  have eq := exprHash_inj_on (Contract.inj_on nb) .empty hf.asked name.asked s.bounded bound
    (Contract.dg_inj (hf.eq.symm.trans name.eq))
  exact eq ▸ s

#assert_std_axioms Shape.flat Shape.bounded Checked.bind

end PanZk.Zkvm.SolanaSquared.Agile.Ast
