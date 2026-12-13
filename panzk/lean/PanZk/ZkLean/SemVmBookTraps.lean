import PanZk.Zkvm.SemBookWP
import PanZk.ZkLean.SemVmBook
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.ZkLean.SemVmBookTraps`: reading a region's trap conditions off its `SemSrc`

The shared tools for statements about the regions of `PanZk.ZkLean.SemVmBook`:

* the sponge relation `SemSponge H` a book run is stated against, and `readHash4`;
* what each trap combinator of the book (`requireMask`, `requireWhen`, `requireEq`,
  `requireEqWhen`, `requireLt`, `requireLtWhen`, `requireHashEq`, `requireHashEqWhen`) says when
  it did not fire;
* the tactics `sop_norm_traps` (one linear pass turning the trap wires left by `sop_bvcgen` into
  hypotheses), `sop_fire` (discharge the guards the context decides) and `sop_prune_lets`.

The declarations keep the namespace `PanZk.ZkLean.SemVmBookSound` they were written in.

## Collisions: which statement is worth proving

`TurboShakeCollision H` below says that *some* two distinct blocks have the same hash. `H` maps
512 bits to 256, so that holds for every `H` by counting; a theorem of the form
`... -> TurboShakeCollision H \/ P` is therefore true whatever `P` is and says nothing about the
checker. It is kept only because existing statements mention it.

`CollisionAmong H Q` is the usable notion: two distinct colliding blocks *both in `Q`*. Stated
with `Q` the explicit, finite set of blocks a run and its public statement hash, it names a
collision one can compute from an accepting run of a false statement.
`collisionAmong_or_injOn` is the case split a proof starts from, and `SpongeInjOn.hashPair_inj`
the form of pair-hash injectivity that split provides.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem xor_eq_zero_iff_eq {x y : BitVec 64} : (x ^^^ y = 0#64) ↔ x = y :=
  BitVec.xor_eq_zero_iff

private theorem or_eq_zero_iff_and {x y : BitVec 64} :
    (x ||| y = 0#64) ↔ (x = 0#64 ∧ y = 0#64) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.2
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## 1. Hardware Sponge Relation, 4-Word Heap Records, `pow2Shift5`, and Trap Extraction Lemmas -/

/-- Read a 256-bit (`4 × u64`) hash record at cells `p` and `p ^^^ 1#64` (matching `SOp.hashRead`
and `SOp.hashAlloc`). -/
def readHash4 (mem : Heap) (p : BitVec 64) : Hash256 :=
  ((mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2)

theorem readHash4_of_alloc {mem : Heap} {p v0 v1 v2 v3 : BitVec 64}
    (h0 : mem p = (v0, v1)) (h1 : mem (p ^^^ 1#64) = (v2, v3)) :
    readHash4 mem p = (v0, v1, v2, v3) := by
  simp [readHash4, h0, h1]

/-- Canonical 12-word `SemVm` sponge port relation (`ins_8 ++ outs_4`) induced by `H : Sponge64`. -/
def SemSponge (H : Sponge64) : SpongeRel
  | [i0, i1, i2, i3, i4, i5, i6, i7, o0, o1, o2, o3] =>
      (o0, o1, o2, o3) = H (i0, i1, i2, i3, i4, i5, i6, i7)
  | _ => False

/-- Some two distinct blocks collide under `H` (`¬ SpongeCollisionFree H`). This holds for every
`H : Sponge64` by counting (512 bits in, 256 out), so it must never be the escape disjunct of a
soundness statement: use `CollisionAmong`. -/
def TurboShakeCollision (H : Sponge64) : Prop :=
  ∃ b₁ b₂ : Block64, b₁ ≠ b₂ ∧ H b₁ = H b₂

/-- `H` is injective on the blocks in `Q`. -/
def SpongeInjOn (H : Sponge64) (Q : Block64 → Prop) : Prop :=
  ∀ b₁ b₂ : Block64, Q b₁ → Q b₂ → H b₁ = H b₂ → b₁ = b₂

/-- Two distinct blocks, both in `Q`, collide under `H`. With `Q` the blocks a run and its
statement hash, this is a collision computed from that run, not one that merely exists. -/
def CollisionAmong (H : Sponge64) (Q : Block64 → Prop) : Prop :=
  ∃ b₁ b₂ : Block64, Q b₁ ∧ Q b₂ ∧ b₁ ≠ b₂ ∧ H b₁ = H b₂

theorem collisionAmong_or_injOn (H : Sponge64) (Q : Block64 → Prop) :
    CollisionAmong H Q ∨ SpongeInjOn H Q := by
  by_cases h : SpongeInjOn H Q
  · exact Or.inr h
  · refine Or.inl ?_
    unfold SpongeInjOn at h
    have ⟨b₁, hb₁⟩ := Classical.not_forall.mp h
    have ⟨b₂, hb₂⟩ := Classical.not_forall.mp hb₁
    have ⟨hq₁, h₁⟩ := Classical.not_imp.mp hb₂
    have ⟨hq₂, h₂⟩ := Classical.not_imp.mp h₁
    have ⟨heq, hne⟩ := Classical.not_imp.mp h₂
    exact ⟨b₁, b₂, hq₁, hq₂, hne, heq⟩

/-- A collision among `Q` is a collision; the converse is what fails. -/
theorem CollisionAmong.toCollision {H : Sponge64} {Q : Block64 → Prop}
    (h : CollisionAmong H Q) : TurboShakeCollision H :=
  let ⟨b₁, b₂, _, _, hne, heq⟩ := h
  ⟨b₁, b₂, hne, heq⟩

/-- Monotonicity: a collision among a smaller set is one among any larger set. -/
theorem CollisionAmong.mono {H : Sponge64} {Q Q' : Block64 → Prop}
    (hQ : ∀ b, Q b → Q' b) (h : CollisionAmong H Q) : CollisionAmong H Q' :=
  let ⟨b₁, b₂, h₁, h₂, hne, heq⟩ := h
  ⟨b₁, b₂, hQ _ h₁, hQ _ h₂, hne, heq⟩

/-- The block `hashPair H a b` hashes. -/
def hashPairBlock (a b : Hash256) : Block64 :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

/-- Pair-hash injectivity from injectivity on a set holding both pair blocks. -/
theorem SpongeInjOn.hashPair_inj {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {a₁ b₁ a₂ b₂ : Hash256} (h₁ : Q (hashPairBlock a₁ b₁)) (h₂ : Q (hashPairBlock a₂ b₂))
    (h : H (hashPairBlock a₁ b₁) = H (hashPairBlock a₂ b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb := hH _ _ h₁ h₂ h
  rcases a₁ with ⟨a0, a1, a2, a3⟩; rcases b₁ with ⟨b0, b1, b2, b3⟩
  rcases a₂ with ⟨c0, c1, c2, c3⟩; rcases b₂ with ⟨d0, d1, d2, d3⟩
  simp only [hashPairBlock, Prod.mk.injEq] at hb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hb
  subst h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨rfl, rfl⟩

theorem spongeCollisionFree_or_collision (H : Sponge64) :
    TurboShakeCollision H ∨ SpongeCollisionFree H := by
  by_cases h : SpongeCollisionFree H
  · exact Or.inr h
  · refine Or.inl ?_
    unfold SpongeCollisionFree at h
    have ⟨b₁, hb₁⟩ := Classical.not_forall.mp h
    have ⟨b₂, hb₂⟩ := Classical.not_forall.mp hb₁
    have ⟨heq, hne⟩ := Classical.not_imp.mp hb₂
    exact ⟨b₁, b₂, hne, heq⟩

theorem semSponge_hash8 {H : Sponge64}
    {i0 i1 i2 i3 i4 i5 i6 i7 o0 o1 o2 o3 : BitVec 64}
    (h : ∃ rep : Reply,
      SemSponge H ([i0, i1, i2, i3, i4, i5, i6, i7] ++ rep) ∧
      o0 = rep.getD 0 0#64 ∧ o1 = rep.getD 1 0#64 ∧
      o2 = rep.getD 2 0#64 ∧ o3 = rep.getD 3 0#64) :
    (o0, o1, o2, o3) = H (i0, i1, i2, i3, i4, i5, i6, i7) := by
  rcases h with ⟨rep, hsp, h0, h1, h2, h3⟩
  rcases rep with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, rest⟩⟩⟩⟩⟩ <;>
    simp [SemSponge] at hsp
  subst h0 h1 h2 h3
  exact hsp

/-- Pure value of `SemVmBook.pow2Shift5 d`. -/
@[simp] theorem shiftOp_sll (s : UInt8) (x : BitVec 64) :
    ShiftOp.eval (.sll s) x = if s.toNat ≥ 64 then 0#64 else x <<< s.toNat := rfl

@[simp] theorem shiftOp_srl (s : UInt8) (x : BitVec 64) :
    ShiftOp.eval (.srl s) x = if s.toNat ≥ 64 then 0#64 else x >>> s.toNat := rfl

def pow2Shift5Val (d : BitVec 64) : BitVec 64 :=
  let s0 := muxVal64 (maskOf (d.getLsbD 0)) 2#64 1#64
  let s1 := muxVal64 (maskOf ((ShiftOp.eval (.srl 1) d).getLsbD 0)) (ShiftOp.eval (.sll 2) s0) s0
  let s2 := muxVal64 (maskOf ((ShiftOp.eval (.srl 2) d).getLsbD 0)) (ShiftOp.eval (.sll 4) s1) s1
  let s3 := muxVal64 (maskOf ((ShiftOp.eval (.srl 3) d).getLsbD 0)) (ShiftOp.eval (.sll 8) s2) s2
  muxVal64 (maskOf ((ShiftOp.eval (.srl 4) d).getLsbD 0)) (ShiftOp.eval (.sll 16) s3) s3

theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem pow2Shift5Val_toNat {d : BitVec 64} (hd : d.toNat < 30) :
    (pow2Shift5Val d).toNat = 2 ^ d.toNat := by
  have hdEq : d = BitVec.ofNat 64 d.toNat := (bv64_ofNat_toNat d).symm
  generalize hn : d.toNat = n at hdEq hd
  subst hdEq
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => decide +kernel
  | _ + 30 => omega

/-- Canonical 64-bit boolean mask (`0#64` or `BitVec.allOnes 64`). -/
def IsFullMask (m : BitVec 64) : Prop :=
  m = maskOf (m.getLsbD 0)

theorem isFullMask_maskOf (b : Bool) : IsFullMask (maskOf b) := by
  unfold IsFullMask; rw [maskOf_getLsbD_zero]

theorem isFullMask_ltu (a b : BitVec 64) : IsFullMask (ltuMask64 a b) :=
  isFullMask_maskOf _

theorem isFullMask_isZero (a : BitVec 64) : IsFullMask (isZeroMask64 a) :=
  isFullMask_maskOf _

theorem isFullMask_neZero (a : BitVec 64) : IsFullMask (neZeroMask64 a) :=
  isFullMask_maskOf _

theorem isFullMask_not {a : BitVec 64} (ha : IsFullMask a) : IsFullMask (~~~a) := by
  unfold IsFullMask at ha ⊢
  conv => lhs; rw [ha]
  rw [maskOf_not_eq, BitVec.getLsbD_not]
  simp

theorem isFullMask_and {a b : BitVec 64} (ha : IsFullMask a) (hb : IsFullMask b) :
    IsFullMask (a &&& b) := by
  unfold IsFullMask at ha hb ⊢
  conv => lhs; rw [ha, hb]
  rw [maskOf_and, BitVec.getLsbD_and]

theorem isFullMask_or {a b : BitVec 64} (ha : IsFullMask a) (hb : IsFullMask b) :
    IsFullMask (a ||| b) := by
  unfold IsFullMask at ha hb ⊢
  conv => lhs; rw [ha, hb]
  rw [maskOf_or_maskOf, BitVec.getLsbD_or]

theorem sp_eq_bit0 (a b : BitVec 64) :
    (isZeroMask64 (a ^^^ b)).getLsbD 0 = decide (a = b) := by
  change (maskOf (decide ((a ^^^ b) = 0#64))).getLsbD 0 = decide (a = b)
  rw [maskOf_getLsbD_zero]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a ^^^ b) ≠ 0#64 := fun hz => h (xor_eq_zero_iff_eq.mp hz)
    simp [h, hne]

theorem sp_ne_bit0 (a b : BitVec 64) :
    (neZeroMask64 (a ^^^ b)).getLsbD 0 = decide (a ≠ b) := by
  change (maskOf (decide ((a ^^^ b) ≠ 0#64))).getLsbD 0 = decide (a ≠ b)
  rw [maskOf_getLsbD_zero]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a ^^^ b) ≠ 0#64 := fun hz => h (xor_eq_zero_iff_eq.mp hz)
    simp [h, hne]

theorem bit0_not_eq {x : BitVec 64} {bx : Bool} (hx : x.getLsbD 0 = bx) :
    (~~~x).getLsbD 0 = !bx := by
  rw [BitVec.getLsbD_not, hx]
  rfl

theorem leMask_bit0 (a b : BitVec 64) :
    (~~~(ltuMask64 b a)).getLsbD 0 = decide (a.toNat ≤ b.toNat) := by
  have hb : (ltuMask64 b a).getLsbD 0 = decide (b.toNat < a.toNat) :=
    maskOf_getLsbD_zero (decide (b.toNat < a.toNat))
  rw [bit0_not_eq hb]
  by_cases h : a.toNat ≤ b.toNat
  · have hnot : ¬ (b.toNat < a.toNat) := by omega
    simp [h, hnot]
  · have hlt : b.toNat < a.toNat := by omega
    simp [h, hlt]

theorem bit0_and_eq {x y : BitVec 64} {bx by_ : Bool}
    (hx : x.getLsbD 0 = bx) (hy : y.getLsbD 0 = by_) :
    (x &&& y).getLsbD 0 = (bx && by_) := by
  rw [BitVec.getLsbD_and, hx, hy]

theorem bit0_or_eq {x y : BitVec 64} {bx by_ : Bool}
    (hx : x.getLsbD 0 = bx) (hy : y.getLsbD 0 = by_) :
    (x ||| y).getLsbD 0 = (bx || by_) := by
  rw [BitVec.getLsbD_or, hx, hy]

theorem trap_requireMask {ok : BitVec 64}
    (htrap : (~~~ok).getLsbD 0 = false) :
    ok.getLsbD 0 = true := by
  simp only [BitVec.getLsbD_not, show decide (0 < 64) = true by decide,
    Bool.true_and, Bool.not_eq_false'] at htrap
  exact htrap

theorem trap_requireLt {a b : BitVec 64}
    (htrap : (~~~(ltuMask64 a b)).getLsbD 0 = false) :
    a.toNat < b.toNat := by
  have h := trap_requireMask htrap
  change (maskOf (decide (a.toNat < b.toNat))).getLsbD 0 = true at h
  rw [maskOf_getLsbD_zero, decide_eq_true_eq] at h
  exact h

theorem trap_requireWhen {cond ok : BitVec 64}
    (htrap : (cond &&& ~~~ok).getLsbD 0 = false) :
    cond.getLsbD 0 = true → ok.getLsbD 0 = true := by
  intro hc
  simp only [BitVec.getLsbD_and, hc, Bool.true_and, BitVec.getLsbD_not,
    show decide (0 < 64) = true by decide, Bool.not_eq_false'] at htrap
  exact htrap

theorem trap_requireLtWhen {cond a b : BitVec 64}
    (htrap : (cond &&& ~~~(ltuMask64 a b)).getLsbD 0 = false) :
    cond.getLsbD 0 = true → a.toNat < b.toNat := by
  intro hc
  have h := trap_requireWhen htrap hc
  change (maskOf (decide (a.toNat < b.toNat))).getLsbD 0 = true at h
  rw [maskOf_getLsbD_zero, decide_eq_true_eq] at h
  exact h

theorem trap_requireEq {a b : BitVec 64}
    (htrap : (neZeroMask64 (a ^^^ b)).getLsbD 0 = false) :
    a = b := by
  change (maskOf (decide ((a ^^^ b) ≠ 0#64))).getLsbD 0 = false at htrap
  rw [maskOf_getLsbD_zero, decide_eq_false_iff_not, Classical.not_not] at htrap
  exact xor_eq_zero_iff_eq.mp htrap

theorem trap_requireEqWhen {cond a b : BitVec 64}
    (hMask : IsFullMask cond)
    (htrap : (neZeroMask64 (cond &&& (a ^^^ b))).getLsbD 0 = false) :
    cond.getLsbD 0 = true → a = b := by
  intro hc
  have hcm : cond = BitVec.allOnes 64 := by
    rw [hMask, hc]; rfl
  change (maskOf (decide ((cond &&& (a ^^^ b)) ≠ 0#64))).getLsbD 0 = false at htrap
  rw [hcm, BitVec.allOnes_and, maskOf_getLsbD_zero,
      decide_eq_false_iff_not, Classical.not_not] at htrap
  exact xor_eq_zero_iff_eq.mp htrap

theorem trap_requireHashEq {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (htrap : (neZeroMask64 (((a0 ^^^ b0) ||| (a1 ^^^ b1)) |||
      ((a2 ^^^ b2) ||| (a3 ^^^ b3)))).getLsbD 0 = false) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  change (maskOf (decide ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) |||
    ((a2 ^^^ b2) ||| (a3 ^^^ b3))) ≠ 0#64))).getLsbD 0 = false at htrap
  rw [maskOf_getLsbD_zero, decide_eq_false_iff_not, Classical.not_not] at htrap
  obtain ⟨h01, h23⟩ := or_eq_zero_iff_and.mp htrap
  obtain ⟨h0, h1⟩ := or_eq_zero_iff_and.mp h01
  obtain ⟨h2, h3⟩ := or_eq_zero_iff_and.mp h23
  exact ⟨xor_eq_zero_iff_eq.mp h0, xor_eq_zero_iff_eq.mp h1,
         xor_eq_zero_iff_eq.mp h2, xor_eq_zero_iff_eq.mp h3⟩

theorem trap_requireHashEqWhen {cond a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (htrap : (cond &&& neZeroMask64 (((a0 ^^^ b0) ||| (a1 ^^^ b1)) |||
      ((a2 ^^^ b2) ||| (a3 ^^^ b3)))).getLsbD 0 = false) :
    cond.getLsbD 0 = true → (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  intro hc
  rw [BitVec.getLsbD_and, hc, Bool.true_and] at htrap
  exact trap_requireHashEq htrap

theorem imp_bit0_true {g : BitVec 64} {b : Bool} {Q : Prop}
    (heq : g.getLsbD 0 = b) (h : g.getLsbD 0 = true → Q) :
    b = true → Q := by
  intro hb; exact h (heq.trans hb)

theorem imp_bit0_false {g : BitVec 64} {b : Bool} {Q : Prop}
    (heq : g.getLsbD 0 = b) (h : g.getLsbD 0 = false → Q) :
    b = false → Q := by
  intro hb; exact h (heq.trans hb)

theorem eq_bit0_true {g : BitVec 64} {b : Bool}
    (heq : g.getLsbD 0 = b) (h : g.getLsbD 0 = true) :
    b = true :=
  heq.symm.trans h

/-! ### `sop_norm_traps`: Single-Pass $O(N)$ `MetaM` Trap & Guard Decoder -/

section TrapNormElab

open Lean Meta Elab Tactic

private abbrev LExpr := Lean.Expr

private def peekLet? (lctx : LocalContext) (e : LExpr) : Option LExpr := do
  guard e.isFVar
  let decl ← lctx.find? e.fvarId!
  decl.value?

private def inlineConst (lctx : LocalContext) (e : LExpr) : LExpr :=
  match peekLet? lctx e with
  | some v => if !v.hasFVar then v else e
  | none => e

private def matchXor? (lctx : LocalContext) (e : LExpr) : Option (LExpr × LExpr) := do
  let v := (peekLet? lctx e).getD e
  guard (v.isAppOfArity ``HXor.hXor 6)
  let args := v.getAppArgs
  some (inlineConst lctx args[4]!, inlineConst lctx args[5]!)

private def matchOr? (lctx : LocalContext) (e : LExpr) : Option (LExpr × LExpr) := do
  let v := (peekLet? lctx e).getD e
  guard (v.isAppOfArity ``HOr.hOr 6)
  let args := v.getAppArgs
  some (args[4]!, args[5]!)

private def matchAnd? (lctx : LocalContext) (e : LExpr) : Option (LExpr × LExpr) := do
  let v := (peekLet? lctx e).getD e
  guard (v.isAppOfArity ``HAnd.hAnd 6)
  let args := v.getAppArgs
  some (args[4]!, args[5]!)

private def matchNot? (lctx : LocalContext) (e : LExpr) : Option LExpr := do
  let v := (peekLet? lctx e).getD e
  guard (v.isAppOfArity ``Complement.complement 3)
  some (v.getAppArgs[2]!)

private def matchLtu? (lctx : LocalContext) (e : LExpr) : Option (LExpr × LExpr) := do
  let v := (peekLet? lctx e).getD e
  guard (v.isAppOfArity ``ltuMask64 2)
  let args := v.getAppArgs
  some (inlineConst lctx args[0]!, inlineConst lctx args[1]!)

private def matchNeZero? (lctx : LocalContext) (e : LExpr) : Option LExpr := do
  let v := (peekLet? lctx e).getD e
  guard (v.isAppOfArity ``neZeroMask64 1)
  some (v.getAppArgs[0]!)

private def matchHashDiff4? (lctx : LocalContext) (oExpr : LExpr) :
    Option (LExpr × LExpr × LExpr × LExpr × LExpr × LExpr × LExpr × LExpr) := do
  let (o01, o23) ← matchOr? lctx oExpr
  let (d0, d1) ← matchOr? lctx o01
  let (d2, d3) ← matchOr? lctx o23
  let (a0, b0) ← matchXor? lctx d0
  let (a1, b1) ← matchXor? lctx d1
  let (a2, b2) ← matchXor? lctx d2
  let (a3, b3) ← matchXor? lctx d3
  some (a0, a1, a2, a3, b0, b1, b2, b3)

/-- Single-pass $O(N)$ `MetaM` post-processor for `sop_bvcgen`:
1. Computes `IsFullMask` proofs and pure `Bool` bit-0 equations (`g.getLsbD 0 = B_g`) across all
   SSA mask wires in one forward scan over `LocalContext` (inlining only closed `!val.hasFVar`
   constants so SSA data wires stay shared);
2. Converts every `htrap{idx}` into its exact algebraic equality, strict inequality, hash-tuple
   equality, or guard-implication hypothesis, and rewrites `cond.getLsbD 0 = true/false` on
   `hcallT/F`, `hallocT/F`, and `hhashT/F` into `B_cond = true/false`! -/
elab "sop_norm_traps" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let lctx ← getLCtx
  let mut maskMap : FVarIdMap LExpr := {}
  let mut bit0Map : FVarIdMap (LExpr × LExpr) := {}

  let lookupMask? (m : FVarIdMap LExpr) (e : LExpr) : Option LExpr :=
    if e.isFVar then m.get? e.fvarId! else none
  let lookupBit0? (m : FVarIdMap (LExpr × LExpr)) (e : LExpr) : Option (LExpr × LExpr) :=
    if e.isFVar then m.get? e.fvarId! else none

  -- Pass 1: build `maskMap` and `bit0Map` in one linear scan over `ldecl`s
  for decl in lctx do
    if let some val := decl.value? then
      let fid := decl.fvarId
      if val.isAppOfArity ``ltuMask64 2 then
        let args := val.getAppArgs
        let a := inlineConst lctx args[0]!
        let b := inlineConst lctx args[1]!
        maskMap := maskMap.insert fid (mkApp2 (mkConst ``isFullMask_ltu) a b)
        let ltProp ← mkAppM ``LT.lt #[
          mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) a,
          mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) b]
        let bExpr ← mkDecide ltProp
        let pf := mkApp (mkConst ``maskOf_getLsbD_zero) bExpr
        bit0Map := bit0Map.insert fid (bExpr, pf)
      else if val.isAppOfArity ``isZeroMask64 1 then
        let inner := val.getAppArgs[0]!
        let innerC := inlineConst lctx inner
        maskMap := maskMap.insert fid (mkApp (mkConst ``isFullMask_isZero) innerC)
        if let some (xa, xb) := matchXor? lctx inner then
          let eqProp ← mkEq xa xb
          let bExpr ← mkDecide eqProp
          let pf := mkApp2 (mkConst ``sp_eq_bit0) xa xb
          bit0Map := bit0Map.insert fid (bExpr, pf)
        else
          let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
          let eqProp ← mkEq innerC z
          let bExpr ← mkDecide eqProp
          let pf := mkApp (mkConst ``maskOf_getLsbD_zero) bExpr
          bit0Map := bit0Map.insert fid (bExpr, pf)
      else if val.isAppOfArity ``neZeroMask64 1 then
        let inner := val.getAppArgs[0]!
        let innerC := inlineConst lctx inner
        maskMap := maskMap.insert fid (mkApp (mkConst ``isFullMask_neZero) innerC)
        if let some (xa, xb) := matchXor? lctx inner then
          let neProp ← mkAppM ``Ne #[xa, xb]
          let bExpr ← mkDecide neProp
          let pf := mkApp2 (mkConst ``sp_ne_bit0) xa xb
          bit0Map := bit0Map.insert fid (bExpr, pf)
        else
          let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
          let neProp ← mkAppM ``Ne #[innerC, z]
          let bExpr ← mkDecide neProp
          let pf := mkApp (mkConst ``maskOf_getLsbD_zero) bExpr
          bit0Map := bit0Map.insert fid (bExpr, pf)
      else if val.isAppOfArity ``maskOf 1 then
        let bArg := val.getAppArgs[0]!
        maskMap := maskMap.insert fid (mkApp (mkConst ``isFullMask_maskOf) bArg)
        bit0Map := bit0Map.insert fid (bArg, mkApp (mkConst ``maskOf_getLsbD_zero) bArg)
      else if val.isAppOfArity ``Complement.complement 3 then
        let x := val.getAppArgs[2]!
        if let some px := lookupMask? maskMap x then
          maskMap := maskMap.insert fid (mkApp2 (mkConst ``isFullMask_not) x px)
        if let some (lb, la) := matchLtu? lctx x then
          let leProp ← mkAppM ``LE.le #[
            mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) la,
            mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) lb]
          let bExpr ← mkDecide leProp
          let pf := mkApp2 (mkConst ``leMask_bit0) la lb
          bit0Map := bit0Map.insert fid (bExpr, pf)
        else if let some (bx, pfx) := lookupBit0? bit0Map x then
          let bExpr := mkApp (mkConst ``Bool.not) bx
          let pf := mkApp3 (mkConst ``bit0_not_eq) x bx pfx
          bit0Map := bit0Map.insert fid (bExpr, pf)
      else if val.isAppOfArity ``HAnd.hAnd 6 then
        let args := val.getAppArgs
        let x := args[4]!
        let y := args[5]!
        if let (some px, some py) := (lookupMask? maskMap x, lookupMask? maskMap y) then
          maskMap := maskMap.insert fid (mkApp4 (mkConst ``isFullMask_and) x y px py)
        if let (some (bx, pfx), some (by_, pfy)) := (lookupBit0? bit0Map x, lookupBit0? bit0Map y) then
          let bExpr := mkApp2 (mkConst ``Bool.and) bx by_
          let pf := mkApp6 (mkConst ``bit0_and_eq) x y bx by_ pfx pfy
          bit0Map := bit0Map.insert fid (bExpr, pf)
      else if val.isAppOfArity ``HOr.hOr 6 then
        let args := val.getAppArgs
        let x := args[4]!
        let y := args[5]!
        if let (some px, some py) := (lookupMask? maskMap x, lookupMask? maskMap y) then
          maskMap := maskMap.insert fid (mkApp4 (mkConst ``isFullMask_or) x y px py)
        if let (some (bx, pfx), some (by_, pfy)) := (lookupBit0? bit0Map x, lookupBit0? bit0Map y) then
          let bExpr := mkApp2 (mkConst ``Bool.or) bx by_
          let pf := mkApp6 (mkConst ``bit0_or_eq) x y bx by_ pfx pfy
          bit0Map := bit0Map.insert fid (bExpr, pf)

  -- Pass 2: normalize every `htrap` and rewrite `cond.getLsbD 0 = true/false` on effect hypotheses
  let mut newFacts : Array (Name × LExpr × LExpr) := #[]
  let mut toClear : Array FVarId := #[]
  let mut counter : Nat := 0

  let rewriteGuardImp (cond : LExpr) (isTrue : Bool) (qTy : LExpr) (rawPf : LExpr) :
      MetaM (LExpr × LExpr) := do
    if let some (bExpr, eqPf) := lookupBit0? bit0Map cond then
      let lhs ← mkEq bExpr (mkConst (if isTrue then ``Bool.true else ``Bool.false))
      let ty ← mkArrow lhs qTy
      let thm := if isTrue then ``imp_bit0_true else ``imp_bit0_false
      let pf := mkApp5 (mkConst thm) cond bExpr qTy eqPf rawPf
      return (ty, pf)
    else
      let b0 ← mkAppM ``BitVec.getLsbD #[cond, mkNatLit 0]
      let lhs ← mkEq b0 (mkConst (if isTrue then ``Bool.true else ``Bool.false))
      let ty ← mkArrow lhs qTy
      return (ty, rawPf)

  for decl in lctx do
    if decl.value?.isNone then
      let uname := decl.userName.toString
      let hFVar := mkFVar decl.fvarId
      let ty := decl.type
      if uname.startsWith "htrap" then
        if ty.isAppOfArity ``Eq 3 then
          let lhs := ty.getAppArgs[1]!
          let rhs := ty.getAppArgs[2]!
          if rhs.isConstOf ``Bool.false && lhs.isAppOfArity ``BitVec.getLsbD 3 then
            let vc := lhs.getAppArgs[1]!
            let mut extracted? : Option (LExpr × LExpr) := none
            -- Case 1: `vc := ~~~ok` (`requireMask` / `requireLt`)
            if let some ok := matchNot? lctx vc then
              if let some (la, lb) := matchLtu? lctx ok then
                let pTy ← mkAppM ``LT.lt #[
                  mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) la,
                  mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) lb]
                extracted? := some (pTy, mkApp3 (mkConst ``trap_requireLt) la lb hFVar)
              else if let some (bOk, eqOk) := lookupBit0? bit0Map ok then
                let pTy ← mkEq bOk (mkConst ``Bool.true)
                let raw := mkApp2 (mkConst ``trap_requireMask) ok hFVar
                extracted? := some (pTy, mkApp4 (mkConst ``eq_bit0_true) ok bOk eqOk raw)
              else
                let b0 ← mkAppM ``BitVec.getLsbD #[ok, mkNatLit 0]
                let pTy ← mkEq b0 (mkConst ``Bool.true)
                extracted? := some (pTy, mkApp2 (mkConst ``trap_requireMask) ok hFVar)
            -- Case 2: `vc := neZeroMask64 inner` (`requireEq` / `requireEqWhen` / `requireHashEq`)
            else if let some inner := matchNeZero? lctx vc then
              if let some (xa, xb) := matchXor? lctx inner then
                let pTy ← mkEq xa xb
                extracted? := some (pTy, mkApp3 (mkConst ``trap_requireEq) xa xb hFVar)
              else if let some (cond, d) := matchAnd? lctx inner then
                if let (some (xa, xb), some hMask) := (matchXor? lctx d, lookupMask? maskMap cond) then
                  let qTy ← mkEq xa xb
                  let raw := mkApp5 (mkConst ``trap_requireEqWhen) cond xa xb hMask hFVar
                  extracted? := some (← rewriteGuardImp cond true qTy raw)
              else if let some (a0, a1, a2, a3, b0, b1, b2, b3) := matchHashDiff4? lctx inner then
                let e0 ← mkEq a0 b0; let e1 ← mkEq a1 b1; let e2 ← mkEq a2 b2; let e3 ← mkEq a3 b3
                let pTy := mkApp2 (mkConst ``And) e0 (mkApp2 (mkConst ``And) e1 (mkApp2 (mkConst ``And) e2 e3))
                let pf := mkAppN (mkConst ``trap_requireHashEq) #[a0, a1, a2, a3, b0, b1, b2, b3, hFVar]
                extracted? := some (pTy, pf)
            -- Case 3: `vc := cond &&& second` (`requireWhen` / `requireLtWhen` / `requireHashEqWhen`)
            else if let some (cond, second) := matchAnd? lctx vc then
              if let some ok := matchNot? lctx second then
                if let some (la, lb) := matchLtu? lctx ok then
                  let qTy ← mkAppM ``LT.lt #[
                    mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) la,
                    mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) lb]
                  let raw := mkApp4 (mkConst ``trap_requireLtWhen) cond la lb hFVar
                  extracted? := some (← rewriteGuardImp cond true qTy raw)
                else if let some (bOk, eqOk) := lookupBit0? bit0Map ok then
                  let qTy ← mkEq bOk (mkConst ``Bool.true)
                  let rawImp := mkApp3 (mkConst ``trap_requireWhen) cond ok hFVar
                  let b0Cond ← mkAppM ``BitVec.getLsbD #[cond, mkNatLit 0]
                  let cEq ← mkEq b0Cond (mkConst ``Bool.true)
                  let composed ← withLocalDeclD `hc cEq fun hc => do
                    let okTrue := mkApp rawImp hc
                    let bTrue := mkApp4 (mkConst ``eq_bit0_true) ok bOk eqOk okTrue
                    mkLambdaFVars #[hc] bTrue
                  extracted? := some (← rewriteGuardImp cond true qTy composed)
                else
                  let b0Ok ← mkAppM ``BitVec.getLsbD #[ok, mkNatLit 0]
                  let qTy ← mkEq b0Ok (mkConst ``Bool.true)
                  let raw := mkApp3 (mkConst ``trap_requireWhen) cond ok hFVar
                  extracted? := some (← rewriteGuardImp cond true qTy raw)
              else if let some oExpr := matchNeZero? lctx second then
                if let some (a0, a1, a2, a3, b0, b1, b2, b3) := matchHashDiff4? lctx oExpr then
                  let e0 ← mkEq a0 b0; let e1 ← mkEq a1 b1; let e2 ← mkEq a2 b2; let e3 ← mkEq a3 b3
                  let qTy := mkApp2 (mkConst ``And) e0 (mkApp2 (mkConst ``And) e1 (mkApp2 (mkConst ``And) e2 e3))
                  let raw := mkAppN (mkConst ``trap_requireHashEqWhen) #[cond, a0, a1, a2, a3, b0, b1, b2, b3, hFVar]
                  extracted? := some (← rewriteGuardImp cond true qTy raw)

            if let some (nTy, nPf) := extracted? then
              counter := counter + 1
              newFacts := newFacts.push (Name.mkSimple s!"hn{counter}", nTy, nPf)
              toClear := toClear.push decl.fvarId
      else if uname.startsWith "hcallT" || uname.startsWith "hallocT" || uname.startsWith "hhashT" ||
              uname.startsWith "hcallF" || uname.startsWith "hallocF" || uname.startsWith "hhashF" then
        if ty.isForall && !ty.bindingBody!.hasLooseBVars then
          let dom := ty.bindingDomain!
          let qTy := ty.bindingBody!
          if dom.isAppOfArity ``Eq 3 then
            let lhs := dom.getAppArgs[1]!
            let rhs := dom.getAppArgs[2]!
            if lhs.isAppOfArity ``BitVec.getLsbD 3 &&
               (rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false) then
              let cond := lhs.getAppArgs[1]!
              let isTrue := rhs.isConstOf ``Bool.true
              if (lookupBit0? bit0Map cond).isSome then
                let (nTy, nPf) ← rewriteGuardImp cond isTrue qTy hFVar
                counter := counter + 1
                newFacts := newFacts.push (Name.mkSimple s!"he{counter}", nTy, nPf)
                toClear := toClear.push decl.fvarId

  for (nm, nTy, nPf) in newFacts do
    let g1 ← goal.assert nm nTy nPf
    let (_, g2) ← g1.intro1P
    goal := g2
  for fid in toClear.reverse do
    goal ← goal.tryClear fid
  replaceMainGoal [goal]

private theorem bool_and_true_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by rw [ha, hb]; rfl

private theorem bool_and_false_left {a b : Bool} (ha : a = false) :
    (a && b) = false := by rw [ha]; rfl

private theorem bool_and_false_right {a b : Bool} (hb : b = false) :
    (a && b) = false := by rw [hb, Bool.and_false]

private theorem bool_or_true_left {a b : Bool} (ha : a = true) :
    (a || b) = true := by rw [ha]; rfl

private theorem bool_or_true_right {a b : Bool} (hb : b = true) :
    (a || b) = true := by rw [hb, Bool.or_true]

private theorem bool_or_false_false {a b : Bool} (ha : a = false) (hb : b = false) :
    (a || b) = false := by rw [ha, hb]; rfl

private theorem bool_not_of_true {a : Bool} (ha : a = true) :
    (!a) = false := by rw [ha]; rfl

private theorem bool_not_of_false {a : Bool} (ha : Bool.false = a ∨ a = false) :
    (!a) = true := by rcases ha with rfl | rfl <;> rfl

private theorem bool_not_false' {a : Bool} (ha : a = false) :
    (!a) = true := by rw [ha]; rfl

private theorem bv64_ne_of_eq_of_ne {x c1 c2 : BitVec 64} (hx : x = c1) (hne : c1 ≠ c2) :
    x ≠ c2 := fun h => hne (hx.symm.trans h)

private theorem bv64_not_ne_of_eq {x c : BitVec 64} (hx : x = c) :
    ¬ (x ≠ c) := fun h => h hx

private theorem not_not_of {P : Prop} (hp : P) : ¬ (¬ P) := fun h => h hp

private theorem decide_true_of {P : Prop} [d : Decidable P] (h : P) :
    @decide P d = true := decide_eq_true h

private theorem decide_false_of {P : Prop} [d : Decidable P] (h : ¬ P) :
    @decide P d = false := decide_eq_false h

private theorem of_decide_true_prop {P : Prop} [d : Decidable P] (h : @decide P d = true) : P :=
  of_decide_eq_true h

private theorem of_decide_false_prop {P : Prop} [d : Decidable P] (h : @decide P d = false) : ¬ P :=
  of_decide_eq_false h

private def extractUInt8Nat? (u : LExpr) : Option Nat :=
  if u.isAppOfArity ``OfNat.ofNat 3 then
    u.getAppArgs[1]!.rawNatLit?
  else
    u.rawNatLit?

private partial def valHasBranch (e : LExpr) : Bool :=
  if e.isAppOf ``muxVal64 || e.isAppOf ``ite || e.isAppOf ``maskOf ||
     e.isAppOf ``isZeroMask64 || e.isAppOf ``neZeroMask64 || e.isAppOf ``ltuMask64 then
    true
  else if e.isApp then
    valHasBranch e.appFn! || valHasBranch e.appArg!
  else
    false

private partial def normSsaWire (lctx : LocalContext) (fuel : Nat) (e : LExpr) : MetaM LExpr := do
  match fuel with
  | 0 => return e
  | fuel' + 1 =>
    if e.isFVar then
      match lctx.find? e.fvarId! with
      | some decl =>
        match decl.value? with
        | some val =>
          if valHasBranch val then return e
          else normSsaWire lctx fuel' val
        | none => return e
      | none => return e
    else if e.isAppOfArity ``ShiftOp.eval 2 then
      let args := e.getAppArgs
      let op ← normSsaWire lctx fuel' args[0]!
      let x  ← normSsaWire lctx fuel' args[1]!
      if op.isAppOfArity ``ShiftOp.srl 1 then
        if let some k := extractUInt8Nat? op.appArg! then
          return (← mkAppM ``HShiftRight.hShiftRight #[x, mkNatLit k])
      if op.isAppOfArity ``ShiftOp.sll 1 then
        if let some k := extractUInt8Nat? op.appArg! then
          return (← mkAppM ``HShiftLeft.hShiftLeft #[x, mkNatLit k])
      return mkApp2 e.getAppFn op x
    else if e.isApp then
      return mkApp (← normSsaWire lctx fuel' e.appFn!) (← normSsaWire lctx fuel' e.appArg!)
    else
      return e

private def fastDefEqNoMux (a b : LExpr) : MetaM Bool := do
  if a == b then return true
  if ← withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false, transparency := .instances }) (isDefEq a b) then
    return true
  let lctx ← getLCtx
  let a' ← normSsaWire lctx 10 a
  let b' ← normSsaWire lctx 10 b
  if a' == b' then return true
  withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false, transparency := .instances }) (isDefEq a' b')

private partial def evalGuardBool
    (eqFacts : Array (LExpr × LExpr × LExpr))
    (posFacts : Array (LExpr × LExpr))
    (negFacts : Array (LExpr × LExpr))
    (e : LExpr) : MetaM (Option (Bool × LExpr)) := do
  if e.isConstOf ``Bool.true then
    return some (true, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  else if e.isConstOf ``Bool.false then
    return some (false, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
  else if e.isAppOfArity ``Bool.not 1 then
    let a := e.getAppArgs[0]!
    match ← evalGuardBool eqFacts posFacts negFacts a with
    | some (true, pa)  => return some (false, mkApp2 (mkConst ``bool_not_of_true) a pa)
    | some (false, pa) => return some (true,  mkApp2 (mkConst ``bool_not_false') a pa)
    | none             => return none
  else if e.isAppOfArity ``Bool.and 2 then
    let args := e.getAppArgs
    let a := args[0]!; let b := args[1]!
    match ← evalGuardBool eqFacts posFacts negFacts a with
    | some (false, pa) =>
      return some (false, mkApp3 (mkConst ``bool_and_false_left) a b pa)
    | some (true, pa) =>
      match ← evalGuardBool eqFacts posFacts negFacts b with
      | some (true, pb)  => return some (true,  mkApp4 (mkConst ``bool_and_true_true) a b pa pb)
      | some (false, pb) => return some (false, mkApp3 (mkConst ``bool_and_false_right) a b pb)
      | none             => return none
    | none =>
      match ← evalGuardBool eqFacts posFacts negFacts b with
      | some (false, pb) => return some (false, mkApp3 (mkConst ``bool_and_false_right) a b pb)
      | _                => return none
  else if e.isAppOfArity ``Bool.or 2 then
    let args := e.getAppArgs
    let a := args[0]!; let b := args[1]!
    match ← evalGuardBool eqFacts posFacts negFacts a with
    | some (true, pa) =>
      return some (true, mkApp3 (mkConst ``bool_or_true_left) a b pa)
    | some (false, pa) =>
      match ← evalGuardBool eqFacts posFacts negFacts b with
      | some (true, pb)  => return some (true,  mkApp3 (mkConst ``bool_or_true_right) a b pb)
      | some (false, pb) => return some (false, mkApp4 (mkConst ``bool_or_false_false) a b pa pb)
      | none             => return none
    | none =>
      match ← evalGuardBool eqFacts posFacts negFacts b with
      | some (true, pb)  => return some (true, mkApp3 (mkConst ``bool_or_true_right) a b pb)
      | _                => return none
  else if e.isAppOfArity ``decide 2 then
    let args := e.getAppArgs
    let p := args[0]!; let inst := args[1]!
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    -- 1. `p` is `x = c` (`@Eq (BitVec 64) x c` with closed constant `c`):
    if p.isAppOfArity ``Eq 3 then
      let pArgs := p.getAppArgs
      let eqTy := pArgs[0]!; let x := pArgs[1]!; let c := pArgs[2]!
      if !c.hasFVar && (← withReducible (isDefEq eqTy bv64)) then
        for (lhs, rhs, hEq) in eqFacts do
          if ← fastDefEqNoMux x lhs then
            if ← withReducible (isDefEq rhs c) then
              return some (true, mkApp3 (mkConst ``decide_true_of) p inst hEq)
            else
              try
                let neTy ← mkAppM ``Ne #[rhs, c]
                let pfNe ← mkDecideProof neTy
                let pfNotP := mkApp5 (mkConst ``bv64_ne_of_eq_of_ne) x rhs c hEq pfNe
                return some (false, mkApp3 (mkConst ``decide_false_of) p inst pfNotP)
              catch _ => pure ()
    -- 2. `p` is `x ≠ c` (`@Ne (BitVec 64) x c` with closed constant `c`):
    if p.isAppOfArity ``Ne 3 then
      let pArgs := p.getAppArgs
      let neTy0 := pArgs[0]!; let x := pArgs[1]!; let c := pArgs[2]!
      if !c.hasFVar && (← withReducible (isDefEq neTy0 bv64)) then
        for (lhs, rhs, hEq) in eqFacts do
          if ← fastDefEqNoMux x lhs then
            if ← withReducible (isDefEq rhs c) then
              let pfNotNe := mkApp3 (mkConst ``bv64_not_ne_of_eq) x c hEq
              return some (false, mkApp3 (mkConst ``decide_false_of) p inst pfNotNe)
            else
              try
                let neConstTy ← mkAppM ``Ne #[rhs, c]
                let pfNe ← mkDecideProof neConstTy
                let pfP := mkApp5 (mkConst ``bv64_ne_of_eq_of_ne) x rhs c hEq pfNe
                return some (true, mkApp3 (mkConst ``decide_true_of) p inst pfP)
              catch _ => pure ()
    -- 3. Direct match against atomic `posFacts` / `negFacts` in `LocalContext`:
    for (qTy, hQ) in posFacts do
      if ← fastDefEqNoMux p qTy then
        return some (true, mkApp3 (mkConst ``decide_true_of) p inst hQ)
    for (nqTy, hNQ) in negFacts do
      if ← fastDefEqNoMux p nqTy then
        return some (false, mkApp3 (mkConst ``decide_false_of) p inst hNQ)
    if p.isAppOfArity ``Not 1 then
      let innerP := p.getAppArgs[0]!
      for (qTy, hQ) in posFacts do
        if ← fastDefEqNoMux innerP qTy then
          let pfNN := mkApp2 (mkConst ``not_not_of) innerP hQ
          return some (false, mkApp3 (mkConst ``decide_false_of) p inst pfNN)
    return none
  else
    return none

/-- Specializes active guard implications `B_cond = true/false → Q` into `Q` and prunes inactive
branch hypotheses from `LocalContext` in $< 5\text{ms}$ via direct short-circuiting `MetaM`
`Bool` evaluation (zero `evalTacticAt`, zero `simp`, zero `omega`!). -/
elab "sop_fire" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let lctx ← getLCtx
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mut eqFacts : Array (LExpr × LExpr × LExpr) := #[]
  let mut posFacts : Array (LExpr × LExpr) := #[]
  let mut negFacts : Array (LExpr × LExpr) := #[]

  for decl in lctx do
    if decl.value?.isNone then
      let ty := decl.type
      let hFVar := mkFVar decl.fvarId
      if ty.isAppOfArity ``Eq 3 then
        let args := ty.getAppArgs
        if args[2]!.isConstOf ``Bool.true && args[1]!.isAppOfArity ``decide 2 then
          let dArgs := args[1]!.getAppArgs
          let p := dArgs[0]!; let inst := dArgs[1]!
          let pfP := mkApp3 (mkConst ``of_decide_true_prop) p inst hFVar
          posFacts := posFacts.push (p, pfP)
          if p.isAppOfArity ``Ne 3 then
            let nArgs := p.getAppArgs
            let eqInner ← mkEq nArgs[1]! nArgs[2]!
            negFacts := negFacts.push (eqInner, pfP)
        else if args[2]!.isConstOf ``Bool.false && args[1]!.isAppOfArity ``decide 2 then
          let dArgs := args[1]!.getAppArgs
          let p := dArgs[0]!; let inst := dArgs[1]!
          let pfNP := mkApp3 (mkConst ``of_decide_false_prop) p inst hFVar
          negFacts := negFacts.push (p, pfNP)
        else if !args[2]!.isConstOf ``Bool.true && !args[2]!.isConstOf ``Bool.false then
          posFacts := posFacts.push (ty, hFVar)
          if !args[2]!.hasFVar && (← isDefEq args[0]! bv64) then
            eqFacts := eqFacts.push (args[1]!, args[2]!, hFVar)
      else if ty.isAppOfArity ``Ne 3 then
        posFacts := posFacts.push (ty, hFVar)
        let args := ty.getAppArgs
        let eqInner ← mkEq args[1]! args[2]!
        negFacts := negFacts.push (eqInner, hFVar)
      else if ty.isAppOfArity ``Not 1 then
        let inner := ty.getAppArgs[0]!
        negFacts := negFacts.push (inner, hFVar)
        if inner.isAppOfArity ``Ne 3 then
          posFacts := posFacts.push (ty, hFVar)
      else if ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 then
        posFacts := posFacts.push (ty, hFVar)

  let mut fired : Array (Name × LExpr × LExpr) := #[]
  let mut dead : Array FVarId := #[]
  let mut idx : Nat := 0
  for decl in lctx do
    if decl.value?.isNone then
      let ty := decl.type
      if ty.isForall && !ty.bindingBody!.hasLooseBVars then
        let dom := ty.bindingDomain!
        let cod := ty.bindingBody!
        if dom.isAppOfArity ``Eq 3 then
          let dArgs := dom.getAppArgs
          let bExpr := dArgs[1]!
          let rhs := dArgs[2]!
          if rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false then
            let want := rhs.isConstOf ``Bool.true
            if let some (got, pfGot) ← evalGuardBool eqFacts posFacts negFacts bExpr then
              if got == want then
                idx := idx + 1
                let pfCod := mkApp (mkFVar decl.fvarId) pfGot
                fired := fired.push (Name.mkSimple s!"hf{idx}", cod, pfCod)
                dead := dead.push decl.fvarId
              else
                dead := dead.push decl.fvarId

  for (nm, cTy, cPf) in fired do
    let g1 ← goal.assert nm cTy cPf
    let (_, g2) ← g1.intro1P
    goal := g2
  for fid in dead.reverse do
    goal ← goal.tryClear fid
  replaceMainGoal [goal]

/-- Unfolds `ldecl`s in the surviving active hypotheses + goal and prunes all local `let` wires. -/
elab "sop_prune_lets" : tactic => withMainContext do
  evalTactic (← `(tactic| dsimp +zetaDelta only [shiftOp_srl, shiftOp_sll] at *))
  let mut goal ← getMainGoal
  let lctx ← getLCtx
  let mut lets : Array FVarId := #[]
  for decl in lctx do
    if decl.isLet then
      lets := lets.push decl.fvarId
  for fid in lets.reverse do
    goal ← goal.tryClear fid
  replaceMainGoal [goal]

end TrapNormElab

end PanZk.ZkLean.SemVmBookSound
