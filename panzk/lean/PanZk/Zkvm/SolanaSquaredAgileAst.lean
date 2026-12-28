-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAstShape
import PanZk.Zkvm.SolanaSquaredAgileEvalSpec

/-!
# From the checked Agile expression to the interpreter's heap predicates

The only representation restriction imposed here on the independently named code is the
62-bit register number needed by region 16. Region 13 enforces the loop limit itself.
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
open PanZk.ZkLean.AgileVerifier (Tm Fm Code bitsVal_num)
open PanZk.ZkLean.VaultFloor (num_bitsOf)
open PanZk.ZkLean.HolographicRatchet (bitsE_bounded indexE_bounded)
open PanZk.ZkLean.SemVmBookSound (HashEvent)

def RegTm : Tm → Prop
  | .lit _ | .ext _ => True
  | .reg i => i < 2 ^ 62
  | .rd a b | .hash a b | .add a b | .mul a b | .op _ a b => RegTm a ∧ RegTm b
  | .sig a b c d => RegTm a ∧ RegTm b ∧ RegTm c ∧ RegTm d

def RegFm : Fm → Prop
  | .tt => True
  | .eq a b => RegTm a ∧ RegTm b
  | .and a b | .or a b => RegFm a ∧ RegFm b

def RegCode : Code → Prop
  | .set t => RegTm t
  | .assert f => RegFm f
  | .seq c d => RegCode c ∧ RegCode d
  | .loop _ c => RegCode c

open PanZk.ZkLean.SemVmBookSound (exprHashBlocks lvlListHashBlocks)

/-- The independent statement's unary index contributes four blocks per successor:
two for the application and two for the constant, including the empty universe list. -/
theorem index_blocks (H : Sponge64) (i : Nat) :
    (exprHashBlocks H .empty (indexE i)).length = 4 * i + 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [indexE, k, exprHashBlocks, lvlListHashBlocks, List.length_cons,
      List.length_nil, List.length_append, ih]
    omega

/-- This size is taken on the expanded expression, before any deduplication. -/
theorem regs_tm_of_blocks {H : Sponge64} {t : Tm}
    (h : (exprHashBlocks H .empty (tmE t)).length < 2 ^ 64) : RegTm t := by
  induction t with
  | lit _ | ext _ => trivial
  | reg i =>
    simp only [tmE, exprHashBlocks, List.length_cons, List.length_append, index_blocks] at h
    show i < 2 ^ 62
    omega
  | rd _ _ a b | hash _ _ a b | add _ _ a b | mul _ _ a b | op _ _ _ a b =>
    simp only [tmE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact ⟨a (by omega), b (by omega)⟩
  | sig _ _ _ _ a b c d =>
    simp only [tmE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact ⟨a (by omega), b (by omega), c (by omega), d (by omega)⟩

theorem regs_fm_of_blocks {H : Sponge64} {f : Fm}
    (h : (exprHashBlocks H .empty (fmE f)).length < 2 ^ 64) : RegFm f := by
  induction f with
  | tt => trivial
  | eq a b =>
    simp only [fmE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact ⟨regs_tm_of_blocks (H := H) (t := a) (by omega), regs_tm_of_blocks (H := H) (t := b) (by omega)⟩
  | and _ _ a b | or _ _ a b =>
    simp only [fmE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact ⟨a (by omega), b (by omega)⟩

/-- If the statement's code block list has a word-sized length, all its registers fit the
packed lookup. In particular this can be checked independently of the execution heap. -/
theorem regs_of_blocks {H : Sponge64} {c : Code}
    (h : (exprHashBlocks H .empty (codeE c)).length < 2 ^ 64) : RegCode c := by
  induction c with
  | set t =>
    simp only [codeE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact regs_tm_of_blocks (H := H) (t := t) (by omega)
  | assert f =>
    simp only [codeE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact regs_fm_of_blocks (H := H) (f := f) (by omega)
  | seq _ _ a b =>
    simp only [codeE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact ⟨a (by omega), b (by omega)⟩
  | loop _ _ a =>
    simp only [codeE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact a (by omega)

theorem tm_bounded (t : Tm) : exprBounded64 (tmE t) := by
  induction t <;> simp only [tmE, exprBounded64, k, bitsE_bounded, indexE_bounded, *, and_true] <;>
    exact ⟨by decide, fun _ h => by cases h⟩

theorem fm_bounded (f : Fm) : exprBounded64 (fmE f) := by
  induction f <;> simp only [fmE, exprBounded64, k, tm_bounded, *, and_true] <;>
    exact ⟨by decide, fun _ h => by cases h⟩

theorem code_bounded (c : Code) : exprBounded64 (codeE c) := by
  induction c <;> simp only [codeE, exprBounded64, k, tm_bounded, fm_bounded, bitsE_bounded, *, and_true] <;>
    exact ⟨by decide, fun _ h => by cases h⟩

private theorem value {n : Nat} {b : Bits} (h : bitsE b = bitsE (bitsOf n)) :
    n = bitsVal b := by rw [Contract.bitsE_inj h, bitsVal_num, num_bitsOf]

variable {mem : Heap} {p : Word}

theorem Shape.tm {x : Tm} (h : Shape mem p (tmE x)) (r : RegTm x) : TmAt mem p x := by
  induction x generalizing p with
  | lit a =>
    rw [tmE] at h
    generalize ea : bitsE a = xa at h
    cases h with
    | tmLit tag =>
      exact ⟨tag, value ea⟩
  | reg a =>
    rw [tmE] at h
    generalize ea : indexE a = xa at h
    cases h with
    | tmReg tag =>
      exact ⟨tag, (Contract.indexE_inj ea).symm, r⟩
  | rd a b ia ib =>
    rw [tmE] at h
    generalize ea : tmE a = xa, eb : tmE b = xb at h
    cases h with
    | tmRd tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩
  | hash a b ia ib =>
    rw [tmE] at h
    generalize ea : tmE a = xa, eb : tmE b = xb at h
    cases h with
    | tmHash tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩
  | add a b ia ib =>
    rw [tmE] at h
    generalize ea : tmE a = xa, eb : tmE b = xb at h
    cases h with
    | tmAdd tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩
  | mul a b ia ib =>
    rw [tmE] at h
    generalize ea : tmE a = xa, eb : tmE b = xb at h
    cases h with
    | tmMul tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩
  | op a b c ib ic =>
    rw [tmE] at h
    generalize ea : bitsE a = xa, eb : tmE b = xb, ec : tmE c = xc at h
    cases h with
    | tmOp tag hb hc =>
      obtain ⟨rb, rc⟩ := r
      rw [← eb] at hb; rw [← ec] at hc
      exact ⟨tag, value ea, ib hb rb, ic hc rc⟩
  | sig a b c d ia ib ic id =>
    rw [tmE] at h
    generalize ea : tmE a = xa, eb : tmE b = xb, ec : tmE c = xc, ed : tmE d = xd at h
    cases h with
    | tmSig tag ha hb hc hd =>
      obtain ⟨ra, rb, rc, rd⟩ := r
      rw [← ea] at ha; rw [← eb] at hb; rw [← ec] at hc; rw [← ed] at hd
      exact ⟨tag, ia ha ra, ib hb rb, ic hc rc, id hd rd⟩
  | ext a =>
    rw [tmE] at h
    generalize ea : indexE a = xa at h
    cases h with
    | tmExt tag =>
      exact ⟨tag, (Contract.indexE_inj ea).symm⟩

theorem Shape.fm {x : Fm} (h : Shape mem p (fmE x)) (r : RegFm x) : FmAt mem p x := by
  induction x generalizing p with
  | tt =>
    rw [fmE] at h
    cases h with
    | fmTt tag =>
      exact tag
  | eq a b =>
    rw [fmE] at h
    generalize ea : tmE a = xa, eb : tmE b = xb at h
    cases h with
    | fmEq tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, Shape.tm ha ra, Shape.tm hb rb⟩
  | and a b ia ib =>
    rw [fmE] at h
    generalize ea : fmE a = xa, eb : fmE b = xb at h
    cases h with
    | fmAnd tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩
  | or a b ia ib =>
    rw [fmE] at h
    generalize ea : fmE a = xa, eb : fmE b = xb at h
    cases h with
    | fmOr tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩

theorem Shape.code {x : Code} (h : Shape mem p (codeE x)) (r : RegCode x) : CodeAt mem p x := by
  induction x generalizing p with
  | set a =>
    rw [codeE] at h
    generalize ea : tmE a = xa at h
    cases h with
    | codeSet tag ha =>
      rw [← ea] at ha
      exact ⟨tag, Shape.tm ha r⟩
  | assert a =>
    rw [codeE] at h
    generalize ea : fmE a = xa at h
    cases h with
    | codeAssert tag ha =>
      rw [← ea] at ha
      exact ⟨tag, Shape.fm ha r⟩
  | seq a b ia ib =>
    rw [codeE] at h
    generalize ea : codeE a = xa, eb : codeE b = xb at h
    cases h with
    | codeSeq tag ha hb =>
      obtain ⟨ra, rb⟩ := r
      rw [← ea] at ha; rw [← eb] at hb
      exact ⟨tag, ia ha ra, ib hb rb⟩
  | loop a b ib =>
    rw [codeE] at h
    generalize ea : bitsE a = xa, eb : codeE b = xb at h
    cases h with
    | codeLoop tag limit hb =>
      rw [← eb] at hb
      exact ⟨tag, value ea, by rw [← value ea]; exact limit, ib hb r⟩

theorem Checked.codeAt {H : Sponge64} {Q : Block64 → Prop} {d : Dg} {c : Code}
    (h : Checked H Q mem p d) (name : Nm H Q d (codeE c)) (reg : RegCode c)
    (nb : ¬ HashEvent H Q) : CodeAt mem p c :=
  (h.bind name (code_bounded c) nb).code reg

/-! ## Controls on the interpretation boundary -/

/-- At the maximum loop count, a tree with the right children still gives the interpreter
predicate. This tests the inclusive limit and both successive child-pointer reads. -/
theorem loop_limit_example :
    ∃ m : Heap, CodeAt m 0#64 (.loop (bitsOf 256) (.assert .tt)) := by
  let m : Heap := fun p =>
    if p = 0#64 then (16#64, 256#64)
    else if p = 1#64 then (2#64, 9#64)
    else if p = 2#64 then (14#64, 0#64)
    else if p = 3#64 then (4#64, 0#64)
    else (9#64, 0#64)
  have h : Shape m 0#64 (codeE (.loop (bitsOf 256) (.assert .tt))) :=
    .codeLoop rfl (Nat.le_refl 256) (.codeAssert rfl (.fmTt rfl))
  exact ⟨m, h.code trivial⟩

/-- A shape can faithfully encode a register outside the packed range. This is a control
on the shape relation, without any claim of a feasible execution with that many unary calls. -/
theorem register_limit_example :
    ∃ m : Heap, Shape m 0#64 (tmE (.reg (2 ^ 62))) ∧ ¬ TmAt m 0#64 (.reg (2 ^ 62)) := by
  let m : Heap := fun _ => (1#64, BitVec.ofNat 64 (2 ^ 62))
  refine ⟨m, .tmReg rfl, ?_⟩
  intro h
  exact Nat.lt_irrefl _ h.2.2

#assert_std_axioms index_blocks regs_of_blocks Shape.tm Shape.fm Shape.code Checked.codeAt loop_limit_example register_limit_example

end PanZk.Zkvm.SolanaSquared.Agile.Ast
