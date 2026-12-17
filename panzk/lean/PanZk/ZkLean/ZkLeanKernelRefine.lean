import PanZk.ZkLean.ZkLeanBookSound

/-!
# `PanZk.ZkLean.ZkLeanKernelRefine`: Substantive `zkLeanSemBook` Region-to-`HasType`/`DefEq` Theorems

Connects executions of the emitted `SemSrc` regions of `PanZk.ZkLean.SemVmBook.zkLeanSemBook`
(`zlCheckEqStructSrc`, `zlCheckCongSubstAppSrc`, `zlCheckBindIotaSrc`, and `zlRootSrc`) directly to
the declarative Lean 4 kernel typing and conversion judgments `PanZk.ZkLean.HasType` and
`PanZk.ZkLean.DefEq`:

1. **`zlCheckEqStructSrc_refines_kernel` (`R_9`):**
   Every non-trapping execution of `zlCheckEqStructSrc` on `sub ∈ {0=Refl, 1=Symm, 2=Trans,
   3=TyConv, 4=CloseEmptyCtx}` produces a return `FactRec` satisfying `FactRecDenotes T G E`
   (`DefEq.refl`, `DefEq.symm`, `DefEq.trans`, `HasType.conv`, and closed `HasType T []`).
2. **`zlCheckModusPonens_refines_hasType` & `zlCheckOpKeep_refines_kernel` (`R_10`):**
   Every non-trapping execution of `zlCheckCongSubstAppSrc` on `sub = 6` (`ModusPonens` fast path,
   `bvarRange = 0`) derives `PanZk.ZkLean.HasType.app` via `Expr.instAt_of_range_le`, and on
   `sub = 7` (`OpKeep`) derives `Expr.instAt = id`, `Expr.liftLoose = id`, and `Expr.abstractAt = id`
   from certified `bvarRange` / `hasFVar` / `fvBound` summaries.
3. **`zlCheckEtaLam_refines_defEq` (`R_11`):**
   Every non-trapping execution of `zlCheckBindIotaSrc` on `sub = 4` (`EtaLam`) derives
   `PanZk.ZkLean.DefEq.etaLam`.
4. **`zlRootSrc_refines_closed_hasType` (`R_0`):**
   Every non-trapping execution of `zlRootSrc` either exhibits a **trace-scoped non-vacuous
   sponge collision** `CollisionAmong H Q` or establishes closed kernel inhabitation
   **`∃ pf, PanZk.ZkLean.HasType ⟨env, []⟩ [] pf goalExpr`**.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem or_zero_split {x y : BitVec 64} (h : (x ||| y) = 0#64) : x = 0#64 ∧ y = 0#64 := by
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
    simpa using hi.1
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
    simpa using hi.2

private theorem diff_active_eq {a b : BitVec 64}
    (h : (maskOf true &&& (a ^^^ b)) = 0#64) : a = b := by
  have hall : maskOf true = BitVec.allOnes 64 := rfl
  rw [hall, BitVec.allOnes_and] at h
  exact BitVec.xor_eq_zero_iff.mp h

private theorem lo32_hi0 (w : BitVec 64) : ((w &&& 0xFFFFFFFF#64) >>> 32) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
      show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem mask32_idem (w : BitVec 64) :
    ((w &&& 0xFFFFFFFF#64) &&& 0xFFFFFFFF#64) = (w &&& 0xFFFFFFFF#64) := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem shr32_hi0 (w : BitVec 64) : ((w >>> 32) >>> 32) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt w.isLt

private theorem shr32_mask32 (w : BitVec 64) : ((w >>> 32) &&& 0xFFFFFFFF#64) = (w >>> 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  exact Nat.mod_eq_of_lt (by omega)

/-- Upper bound (`1 + max fvar id`, or `0` if none) on free variable indices occurring in `e`,
matching bitfield `mword >> 32` maintained by `R_6` and `R_7`. -/
def exprFvBound : Expr → Nat
  | .fvar x => x + 1
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a | .lam f a | .forallE f a => max (exprFvBound f) (exprFvBound a)
  | .letE t v b => max (max (exprFvBound t) (exprFvBound v)) (exprFvBound b)
  | .proj _ _ e => exprFvBound e

theorem abstractAt_of_hasFVar_false : ∀ (e : Expr) (x c : Nat),
    e.hasFVar = false → Expr.abstractAt x c e = e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .fvar _, _, _, h => by simp [Expr.hasFVar] at h
  | .app f a, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false f x c h.1, abstractAt_of_hasFVar_false a x c h.2]
  | .lam t b, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false t x c h.1, abstractAt_of_hasFVar_false b x (c + 1) h.2]
  | .forallE t b, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false t x c h.1, abstractAt_of_hasFVar_false b x (c + 1) h.2]
  | .letE t v b, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false t x c h.1.1,
            abstractAt_of_hasFVar_false v x c h.1.2, abstractAt_of_hasFVar_false b x (c + 1) h.2]
  | .proj s i e, x, c, h => by
      simp only [Expr.hasFVar] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false e x c h]

theorem abstractAt_of_fvBound_le : ∀ (e : Expr) (x c : Nat),
    exprFvBound e ≤ x → Expr.abstractAt x c e = e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .fvar y, x, c, h => by
      simp only [exprFvBound] at h
      have hne : y ≠ x := by omega
      simp [Expr.abstractAt, hne]
  | .app f a, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le f x c h.1, abstractAt_of_fvBound_le a x c h.2]
  | .lam t b, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le t x c h.1, abstractAt_of_fvBound_le b x (c + 1) h.2]
  | .forallE t b, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le t x c h.1, abstractAt_of_fvBound_le b x (c + 1) h.2]
  | .letE t v b, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le t x c h.1.1,
            abstractAt_of_fvBound_le v x c h.1.2, abstractAt_of_fvBound_le b x (c + 1) h.2]
  | .proj s i e, x, c, h => by
      simp only [exprFvBound] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le e x c h]

/-- Declarative Lean 4 kernel meaning of a 4-word `FactRec` `(fw0, fw1, fw2, fw3)` in `zkLeanSemBook`. -/
def FactRecDenotes (T : TCtx) (G : Nat → LCtx) (E : Nat → Expr) (rec : Hash256) : Prop :=
  let (fw0, fw1, fw2, fw3) := rec
  let cls := (fw0 &&& 0xFF#64).toNat
  let n3OrCut := ((fw0 >>> 8) &&& 0xFFFF#64).toNat
  let opTag := ((fw0 >>> 24) &&& 0xFF#64).toNat
  let g := (fw1 &&& 0xFFFFFFFF#64).toNat
  let cField := (fw1 >>> 32).toNat
  let lhs := (fw2 &&& 0xFFFFFFFF#64).toNat
  let rhs := (fw2 >>> 32).toNat
  let kOrX := (fw3 &&& 0xFFFFFFFF#64).toNat
  (cls = 0 → DefEq T (G g) (E lhs) (E rhs)) ∧
  (cls = 1 → HasType T (G g) (E lhs) (E rhs)) ∧
  (cls = 2 → n3OrCut = 0 → G cField = []) ∧
  (cls = 3 → ∃ d : LDecl, (G g).find? kOrX = some d ∧ d.ty = E lhs) ∧
  (cls = 4 →
    (opTag = 0 → Expr.instAt n3OrCut (E cField) (E lhs) = E rhs) ∧
    (opTag = 1 → Expr.liftLoose n3OrCut kOrX (E lhs) = E rhs) ∧
    (opTag = 2 → Expr.abstractAt kOrX n3OrCut (E lhs) = E rhs))

/-- Semantic invariant of `R_12: open_entry` returning an expression record pointer `ePtr`. -/
def ExprEntryDenotes (H : Sponge64) (QExpr : Block64 → Prop) (env : Env)
    (E : Nat → Expr) (mem : Heap) (idx : Nat) (ePtr : BitVec 64) : Prop :=
  let (mword, d1, kids, aux) := readHash4 mem ePtr
  let eh := readHash4 mem (ePtr + 2#64)
  let tag := (mword &&& 0xFF#64).toNat
  let fvBit := ((mword >>> 8) &&& 1#64).toNat
  let rng := ((mword >>> 16) &&& 0xFFFF#64).toNat
  let fvb := (mword >>> 32).toNat
  let ch1 := (kids &&& 0xFFFFFFFF#64).toNat
  let ch2 := (kids >>> 32).toNat
  let ch3 := (aux &&& 0xFFFFFFFF#64).toNat
  exprBounded64 (E idx) ∧
  (E idx).bvarRange = rng ∧
  eh = exprHash H env (E idx) ∧
  (∀ b ∈ exprHashBlocks H env (E idx), QExpr b) ∧
  (tag = 0 → E idx = .bvar d1.toNat) ∧
  (tag = 1 → E idx = .fvar d1.toNat) ∧
  (tag = 4 → E idx = .app (E ch1) (E ch2)) ∧
  (tag = 5 → E idx = .lam (E ch1) (E ch2)) ∧
  (tag = 6 → E idx = .forallE (E ch1) (E ch2)) ∧
  (tag = 7 → E idx = .letE (E ch1) (E ch2) (E ch3)) ∧
  (fvBit = 0 → (E idx).hasFVar = false) ∧
  exprFvBound (E idx) = fvb

/-- **Substantive Kernel Refinement for `R_9: zlCheckEqStructSrc` (`zlCheckEqStructSrc_refines_kernel`):**
Every non-trapping execution of `zlCheckEqStructSrc` on `sub ∈ {0=Refl, 1=Symm, 2=Trans, 3=TyConv,
4=CloseEmptyCtx}` produces a return record satisfying `FactRecDenotes T G E` (`DefEq.refl`,
`DefEq.symm`, `DefEq.trans`, `HasType.conv`, and closed `HasType T []`)! -/
theorem zlCheckEqStructSrc_refines_kernel
    (T : TCtx) (G : Nat → LCtx) (E : Nat → Expr)
    (hEmptyG : G emptyCtxSentinel.toNat = [])
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hPremOk : ∀ c : SRec, c.region = 13#64 → c.status = 0#64 → CallOk c →
      FactRecDenotes T G E (readHash4 mem c.ret))
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub04 : ((mem advPtr).1 &&& 0xFF#64).toNat ≤ 4)
    (hok : (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E
      (readHash4 mem (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  apply evalSrc_of_opsBWP0 zlCheckEqStructSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => FactRecDenotes T G E (readHash4 mem ret)) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  obtain ⟨hRet0, hRet1⟩ := halloc181
  rw [readHash4_of_alloc hRet0 hRet1]
  -- `htrap180 : (neZeroMask64 err).getLsbD 0 = false` implies `err = 0#64`:
  have hErr0 : v189 = 0#64 := by
    have h0 : (maskOf (decide (v189 ≠ 0#64))).getLsbD 0 = false := htrap180
    rw [maskOf_getLsbD_zero] at h0
    exact Classical.not_not.mp (of_decide_eq_false h0)
  -- `hErr0` is the program's error word, an `|||` chain of gated differences: the class check,
  -- then the per-`sub` conditions in program order; `dK` names the ones the branches below use.
  rcases or_zero_split hErr0 with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, d19⟩
  rcases or_zero_split hE with ⟨hE, d18⟩
  rcases or_zero_split hE with ⟨hE, d17⟩
  rcases or_zero_split hE with ⟨hE, d16⟩
  rcases or_zero_split hE with ⟨hE, d15⟩
  rcases or_zero_split hE with ⟨hE, d14⟩
  rcases or_zero_split hE with ⟨hE, d13⟩
  rcases or_zero_split hE with ⟨hE, d12⟩
  rcases or_zero_split hE with ⟨hE, d11⟩
  rcases or_zero_split hE with ⟨hE, d10⟩
  rcases or_zero_split hE with ⟨hE, d9⟩
  rcases or_zero_split hE with ⟨hE, d8⟩
  rcases or_zero_split hE with ⟨hE, d7⟩
  rcases or_zero_split hE with ⟨hE, d6⟩
  rcases or_zero_split hE with ⟨hE, d5⟩
  rcases or_zero_split hE with ⟨hE, d4⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hE, _⟩
  rcases or_zero_split hE with ⟨hClsXor, d1⟩
  have hClsEq := BitVec.xor_eq_zero_iff.mp hClsXor
  match hSubN : ((mem advPtr).1 &&& 0xFF#64).toNat with
  | 0 =>
    have hs : ((mem advPtr).1 &&& 0xFF#64) = 0#64 := BitVec.eq_of_toNat_eq hSubN
    have hCls0 : ((mem advPtr).2 &&& 0xFF#64) = 0#64 := by
      simpa +zetaDelta [hs, muxVal64, isZeroMask64, maskOf_getElem_zero, maskOf_getLsbD_zero] using hClsEq
    have hLR : ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) = ((mem (advPtr ^^^ 1#64)).2 >>> 32) :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d1)
    dsimp only [FactRecDenotes]
    change (((mem advPtr).2 &&& 0xFF#64).toNat = 0 → _) ∧ _
    rw [hCls0]
    change (0 = 0 → DefEq T (G _) (E ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64).toNat)
      (E ((mem (advPtr ^^^ 1#64)).2 >>> 32).toNat)) ∧ _
    rw [hLR]
    exact ⟨fun _ => DefEq.refl, fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | 1 =>
    have hs : ((mem advPtr).1 &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hSubN
    have hCls0 : ((mem advPtr).2 &&& 0xFF#64) = 0#64 := by
      simpa +zetaDelta [hs, muxVal64, isZeroMask64, maskOf_getElem_zero, maskOf_getLsbD_zero] using hClsEq
    have hp1Cls : _ = 0#64 := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d4)
    have hp1G : ((mem (advPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d5)
    have hp1B : ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d6)
    have hp1A : ((mem (advPtr ^^^ 1#64)).2 >>> 32) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d7)
    have hCall1 := he3 (by simp +zetaDelta [hs])
    have hP1 := hPremOk _ rfl rfl hCall1
    dsimp only [FactRecDenotes, readHash4] at hP1 ⊢
    have h1 := hP1.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp1Cls)
    dsimp +zetaDelta only [shiftOp_srl, shiftOp_sll] at hp1G hp1B hp1A h1 ⊢
    rw [← hp1G, ← hp1B, ← hp1A] at h1
    rw [hCls0]
    exact ⟨fun _ => DefEq.symm h1, fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | 2 =>
    have hs : ((mem advPtr).1 &&& 0xFF#64) = 2#64 := BitVec.eq_of_toNat_eq hSubN
    have hCls0 : ((mem advPtr).2 &&& 0xFF#64) = 0#64 := by
      simpa +zetaDelta [hs, muxVal64, isZeroMask64, maskOf_getElem_zero, maskOf_getLsbD_zero] using hClsEq
    have hp1Cls : _ = 0#64 := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d8)
    have hp2Cls : _ = 0#64 := diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d10)
    have hp1G : ((mem (advPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d11)
    have hp2G : ((mem (advPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d12)
    have hp1A : ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d13)
    have hMid : _ = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d14)
    have hp2B : ((mem (advPtr ^^^ 1#64)).2 >>> 32) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d15)
    have hP1 := hPremOk _ rfl rfl (he3 (by simp +zetaDelta [hs]))
    have hP2 := hPremOk _ rfl rfl (he5 (by simp +zetaDelta [hs]))
    dsimp only [FactRecDenotes, readHash4] at hP1 hP2 ⊢
    have h1 := hP1.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp1Cls)
    have h2 := hP2.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp2Cls)
    dsimp +zetaDelta only [shiftOp_srl, shiftOp_sll] at hp1G hp2G hp1A hMid hp2B h1 h2 ⊢
    rw [← hp1G, ← hp1A, hMid] at h1
    rw [← hp2G, ← hp2B] at h2
    rw [hCls0]
    exact ⟨fun _ => DefEq.trans h1 h2, fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | 3 =>
    have hs : ((mem advPtr).1 &&& 0xFF#64) = 3#64 := BitVec.eq_of_toNat_eq hSubN
    have hCls1 : ((mem advPtr).2 &&& 0xFF#64) = 1#64 := by
      simpa +zetaDelta [hs, muxVal64, isZeroMask64, maskOf_getElem_zero, maskOf_getLsbD_zero, maskOf_or_maskOf] using hClsEq
    have hp1Cls : _ = 1#64 := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d9)
    have hp2Cls : _ = 0#64 := diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d10)
    have hp1G : ((mem (advPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d11)
    have hp2G : ((mem (advPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d12)
    have hp1A : ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d13)
    have hMid : _ = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d14)
    have hp2B : ((mem (advPtr ^^^ 1#64)).2 >>> 32) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, maskOf_or_maskOf, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d15)
    have hP1 := hPremOk _ rfl rfl (he3 (by simp +zetaDelta [hs]))
    have hP2 := hPremOk _ rfl rfl (he5 (by simp +zetaDelta [hs]))
    dsimp only [FactRecDenotes, readHash4] at hP1 hP2 ⊢
    have h1 := hP1.2.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp1Cls)
    have h2 := hP2.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp2Cls)
    dsimp +zetaDelta only [shiftOp_srl, shiftOp_sll] at hp1G hp2G hp1A hMid hp2B h1 h2 ⊢
    rw [← hp1G, ← hp1A, hMid] at h1
    rw [← hp2G, ← hp2B] at h2
    rw [hCls1]
    exact ⟨fun h => absurd h (by decide), fun _ => HasType.conv h1 h2, fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | 4 =>
    have hs : ((mem advPtr).1 &&& 0xFF#64) = 4#64 := BitVec.eq_of_toNat_eq hSubN
    have hCls1 : ((mem advPtr).2 &&& 0xFF#64) = 1#64 := by
      simpa +zetaDelta [hs, muxVal64, isZeroMask64, maskOf_getElem_zero, maskOf_getLsbD_zero, maskOf_or_maskOf] using hClsEq
    have hGEmpty : ((mem (advPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = emptyCtxSentinel :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d16)
    have hp1Cls : _ = 1#64 := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d17)
    have hp1A : ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d18)
    have hp1B : ((mem (advPtr ^^^ 1#64)).2 >>> 32) = _ :=
      diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using d19)
    rcases or_zero_split hErr0 with ⟨hA, _⟩
    rcases or_zero_split hA with ⟨hA, _⟩
    rcases or_zero_split hA with ⟨hA, _⟩
    rcases or_zero_split hA with ⟨hA, _⟩
    rcases or_zero_split hA with ⟨hA, _⟩
    rcases or_zero_split hA with ⟨hA, _⟩
    rcases or_zero_split hA with ⟨hA, dp1Gp2C⟩
    rcases or_zero_split hA with ⟨hA, dp2N3⟩
    rcases or_zero_split hA with ⟨_, dp2Cls⟩
    have hp2Cls : _ = 2#64 := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using dp2Cls)
    have hp2N3 : _ = 0#64 := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using dp2N3)
    have hp1Gp2C : _ = _ := diff_active_eq (by simpa +zetaDelta [hs, isZeroMask64, neZeroMask64, maskOf_getElem_zero] using dp1Gp2C)
    have hP1 := hPremOk _ rfl rfl (he3 (by simp +zetaDelta [hs]))
    have hP2 := hPremOk _ rfl rfl (he5 (by simp +zetaDelta [hs]))
    dsimp only [FactRecDenotes, readHash4] at hP1 hP2 ⊢
    have h1 := hP1.2.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp1Cls)
    have h2 := hP2.2.2.1 (by simpa +zetaDelta using congrArg BitVec.toNat hp2Cls)
      (by simpa +zetaDelta using congrArg BitVec.toNat hp2N3)
    dsimp +zetaDelta only [shiftOp_srl, shiftOp_sll] at hp1A hp1B hp1Gp2C h1 h2 ⊢
    rw [← hp1A, ← hp1B, hp1Gp2C, h2] at h1
    rw [hCls1, hGEmpty, hEmptyG]
    exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | _ + 5 => omega

/-- **Substantive `ModusPonens` Kernel Refinement for `R_10: zlCheckCongSubstAppSrc`:**
Every non-trapping execution of `zlCheckCongSubstAppSrc` at `sub = 6` (`ModusPonens` fast path,
`p3Spec = 0#64` and closed consequent `bvarRange = 0`) derives a genuine
`PanZk.ZkLean.HasType.app` judgment via `Expr.instAt_of_range_le`! -/
theorem zlCheckModusPonens_refines_hasType
    (H : Sponge64) (QExpr : Block64 → Prop)
    (T : TCtx) (G : Nat → LCtx) (E : Nat → Expr)
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hOpenOk : ∀ c : SRec, c.region = 12#64 → c.status = 0#64 → CallOk c →
      (c.arg0 >>> 32) = 0#64 →
      ExprEntryDenotes H QExpr T.env E mem (c.arg0 &&& 0xFFFFFFFF#64).toNat c.ret)
    (hPremOk : ∀ c : SRec, c.region = 13#64 → c.status = 0#64 → CallOk c →
      FactRecDenotes T G E (readHash4 mem c.ret))
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub6 : ((mem advPtr).1 &&& 0xFF#64) = 6#64)
    (hP3Zero : (mem ((advPtr + 2#64) ^^^ 1#64)).2 = 0#64)
    (hClosedBody : ∀ ePi eBody : BitVec 64,
      (∃ f1 p1Ptr f2, CallOk ⟨13#64, (mem (advPtr + 2#64)).2,
        (bundlePtr &&& 0xFFFFFFFF#64) ||| (((mem advPtr).2 >>> 32) <<< 32), f1, p1Ptr, f2, 0#64, []⟩ ∧
        ∃ fE1 fE2, CallOk ⟨12#64, (mem (p1Ptr ^^^ 1#64)).1 >>> 32, bundlePtr, fE1, ePi, fE2, 0#64, []⟩) →
      (∃ fB1 fB2, CallOk ⟨12#64, (mem (ePi ^^^ 1#64)).1 >>> 32, bundlePtr, fB1, eBody, fB2, 0#64, []⟩) →
      (((mem eBody).1 >>> 16) &&& 0xFFFF#64) = 0#64)
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E
      (readHash4 mem (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  have hv := zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidStructuralStep, readHash4] at hv
  obtain ⟨_, hRet, fL1, eL, fL2, hcL, _, h6, _⟩ := hv
  obtain ⟨hCls1, hTag4, fP1, p1Ptr, fP2, fQ1, p2Ptr, fQ2, fE1, ePi, fE2, fB1, eBody, fB2,
    hcP1, hcP2, hp1Cls1, hp2Cls1, hp1G, hp2G, hch1, hch2, hcPi, hPiTag6, hPiDom, hcBody, hRhsEq⟩ :=
    h6 ⟨by rw [hSub6]; rfl, hP3Zero⟩
  have hrng0 := hClosedBody ePi eBody ⟨fP1, p1Ptr, fP2, hcP1, fE1, fE2, hcPi⟩ ⟨fB1, fB2, hcBody⟩
  have hRhsBody := hRhsEq hrng0
  have dL := hOpenOk _ rfl rfl hcL (lo32_hi0 _); rw [mask32_idem] at dL
  have dPi := hOpenOk _ rfl rfl hcPi (shr32_hi0 _); rw [shr32_mask32] at dPi
  have dBody := hOpenOk _ rfl rfl hcBody (shr32_hi0 _); rw [shr32_mask32] at dBody
  have dP1 := hPremOk _ rfl rfl hcP1
  have dP2 := hPremOk _ rfl rfl hcP2
  dsimp only [ExprEntryDenotes, FactRecDenotes, readHash4] at dL dPi dBody dP1 dP2
  have eAppEq := dL.2.2.2.2.2.2.1 (by rw [hTag4]; rfl)
  have ePiEq := dPi.2.2.2.2.2.2.2.2.1 (by rw [hPiTag6]; rfl)
  have hTyF := dP1.2.1 (by rw [hp1Cls1]; rfl)
  have hTyA := dP2.2.1 (by rw [hp2Cls1]; rfl)
  rw [← hp1G, ← hch1, ePiEq, hPiDom] at hTyF
  rw [← hp2G, ← hch2] at hTyA
  have hBodyRng0 : (E ((mem (ePi ^^^ 1#64)).1 >>> 32).toNat).bvarRange ≤ 0 := by
    rw [dBody.2.1, hrng0]; decide
  have happ := HasType.app hTyF hTyA
  dsimp only [Expr.inst1] at happ
  rw [Expr.instAt_of_range_le _ 0 _ hBodyRng0] at happ
  dsimp only [readHash4]
  rw [hRet]
  dsimp only [FactRecDenotes]
  rw [hCls1, eAppEq, hRhsBody]
  exact ⟨fun h => absurd h (by decide), fun _ => happ, fun h => absurd h (by decide),
         fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- **Substantive `OpKeep` Kernel Refinement for `R_10: zlCheckCongSubstAppSrc`:**
Every non-trapping execution of `zlCheckCongSubstAppSrc` at `sub = 7` (`OpKeep`) establishes
`Expr.instAt = id`, `Expr.liftLoose = id`, and `Expr.abstractAt = id` on `FactRecDenotes`! -/
theorem zlCheckOpKeep_refines_kernel
    (H : Sponge64) (QExpr : Block64 → Prop)
    (T : TCtx) (G : Nat → LCtx) (E : Nat → Expr)
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hOpenOk : ∀ c : SRec, c.region = 12#64 → c.status = 0#64 → CallOk c →
      (c.arg0 >>> 32) = 0#64 →
      ExprEntryDenotes H QExpr T.env E mem (c.arg0 &&& 0xFFFFFFFF#64).toNat c.ret)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub7 : ((mem advPtr).1 &&& 0xFF#64) = 7#64)
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E
      (readHash4 mem (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  have hv := zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidStructuralStep, readHash4] at hv
  obtain ⟨_, hRet, fL1, eL, fL2, hcL, _, _, h7, _⟩ := hv
  obtain ⟨hCls4, hLR, _, hOp01, hOp2, _⟩ := h7 (by rw [hSub7]; rfl)
  have dL := hOpenOk _ rfl rfl hcL (lo32_hi0 _); rw [mask32_idem] at dL
  dsimp only [ExprEntryDenotes, readHash4] at dL
  dsimp only [readHash4]
  rw [hRet]
  dsimp only [FactRecDenotes]
  rw [hCls4, ← hLR]
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro hop0
    have hLe := hOp01 (Or.inl (BitVec.eq_of_toNat_eq hop0))
    rw [← dL.2.1] at hLe
    exact Expr.instAt_of_range_le _ _ _ hLe
  · intro hop1
    have hLe := hOp01 (Or.inr (BitVec.eq_of_toNat_eq hop1))
    rw [← dL.2.1] at hLe
    exact Expr.liftLoose_of_range_le _ _ _ hLe
  · intro hop2
    rcases hOp2 (BitVec.eq_of_toNat_eq hop2) with hfv0 | hfvbLe
    · exact abstractAt_of_hasFVar_false _ _ _ (dL.2.2.2.2.2.2.2.2.2.2.1 (by rw [hfv0]; rfl))
    · rw [← dL.2.2.2.2.2.2.2.2.2.2.2] at hfvbLe
      exact abstractAt_of_fvBound_le _ _ _ hfvbLe

/-- **Substantive `EtaLam` Kernel Refinement for `R_11: zlCheckBindIotaSrc` (`zlCheckEtaLam_refines_defEq`):**
Every non-trapping execution of `zlCheckBindIotaSrc` at `sub = 4` (`EtaLam`) derives a genuine
`PanZk.ZkLean.DefEq.etaLam` judgment on its allocated output record! -/
theorem zlCheckEtaLam_refines_defEq
    (H : Sponge64) (QExpr : Block64 → Prop)
    (T : TCtx) (G : Nat → LCtx) (E : Nat → Expr)
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hOpenOk : ∀ c : SRec, c.region = 12#64 → c.status = 0#64 → CallOk c →
      (c.arg0 >>> 32) = 0#64 →
      ExprEntryDenotes H QExpr T.env E mem (c.arg0 &&& 0xFFFFFFFF#64).toNat c.ret)
    (hPremOk : ∀ c : SRec, c.region = 13#64 → c.status = 0#64 → CallOk c →
      FactRecDenotes T G E (readHash4 mem c.ret))
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub4 : ((mem advPtr).1 &&& 0xFF#64) = 4#64)
    (hok : (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E
      (readHash4 mem (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  have hv := zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidBindIotaStep, readHash4] at hv
  obtain ⟨_, hRet, _, _, h4, _⟩ := hv
  obtain ⟨hCls0, fL1, eL, fL2, fM1, eLam, fM2, fB1, eLamB, fB2,
    fP1, p1Ptr, fP2, fE1, eEtaPi, fE2, fQ1, p2Ptr, fQ2,
    hcL, hTag5, hcLam, hTag4, hcLamB, hTag0, hBvar0,
    hcP1, hp1Cls1, hp1G, hp1A, hcEtaPi, hTag6, hPiDom,
    hcP2, hp2Cls4, hp2Op1, hp2Cut0, hp2K1, hp2Src, hp2Dst⟩ := h4 (by rw [hSub4]; rfl)
  have dL := hOpenOk _ rfl rfl hcL (lo32_hi0 _); rw [mask32_idem] at dL
  have dLam := hOpenOk _ rfl rfl hcLam (shr32_hi0 _); rw [shr32_mask32] at dLam
  have dLamB := hOpenOk _ rfl rfl hcLamB (shr32_hi0 _); rw [shr32_mask32] at dLamB
  have dPi := hOpenOk _ rfl rfl hcEtaPi (shr32_hi0 _); rw [shr32_mask32] at dPi
  have dP1 := hPremOk _ rfl rfl hcP1
  have dP2 := hPremOk _ rfl rfl hcP2
  dsimp only [ExprEntryDenotes, FactRecDenotes, readHash4] at dL dLam dLamB dPi dP1 dP2
  have eLEq := dL.2.2.2.2.2.2.2.1 (by rw [hTag5]; rfl)
  have eLamEq := dLam.2.2.2.2.2.2.1 (by rw [hTag4]; rfl)
  have eBvarEq := dLamB.2.2.2.2.1 (by rw [hTag0]; rfl)
  rw [hBvar0] at eBvarEq
  have ePiEq := dPi.2.2.2.2.2.2.2.2.1 (by rw [hTag6]; rfl)
  have hTyRhs := dP1.2.1 (by rw [hp1Cls1]; rfl)
  rw [hp1G, hp1A, ePiEq, hPiDom] at hTyRhs
  have hLift := (dP2.2.2.2.2 (by rw [hp2Cls4]; rfl)).2.1 (by rw [hp2Op1]; rfl)
  rw [hp2Cut0, hp2K1, hp2Src, hp2Dst] at hLift
  change Expr.liftLoose 0 1 _ = _ at hLift
  change _ = Expr.bvar 0 at eBvarEq
  dsimp only [readHash4]
  rw [hRet]
  dsimp only [FactRecDenotes]
  rw [hCls0, eLEq, eLamEq, eBvarEq, ← hLift]
  exact ⟨fun _ => DefEq.etaLam hTyRhs, fun h => absurd h (by decide), fun h => absurd h (by decide),
         fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

section RootGoalExtractElab
open Lean Meta Elab Tactic

/-- Index unconditional `hcall*` hypotheses (`hucall1`, `hucall2`, ...) and the trailing 5 `hn*`
hypotheses (`hrn1` .. `hrn5`, from the 5 root goal traps at the end of `zlRootSrc`) directly from
`LocalContext` in $O(|lctx|)$ without running `isDefEq` / `whnf` across `pow2Lt30` `let`-wires. -/
elab "sop_index_root_hyps" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let lctx ← getLCtx
  let mut ucalls : Array FVarId := #[]
  let mut hns : Array FVarId := #[]
  for decl in lctx do
    if !decl.isLet then
      let nm := decl.userName.toString
      if nm.startsWith "hcall" then
        ucalls := ucalls.push decl.fvarId
      else if nm.startsWith "hn" then
        hns := hns.push decl.fvarId
  let mut idx : Nat := 0
  for fid in ucalls do
    idx := idx + 1
    let decl := lctx.get! fid
    let g1 ← goal.assert (Name.mkSimple s!"hucall{idx}") decl.type (mkFVar fid)
    let (_, g2) ← g1.intro1P
    goal := g2
  let tailStart := hns.size - min 5 hns.size
  let mut rIdx : Nat := 0
  for i in [tailStart:hns.size] do
    rIdx := rIdx + 1
    let fid := hns[i]!
    let decl := lctx.get! fid
    let g1 ← goal.assert (Name.mkSimple s!"hrn{rIdx}") decl.type (mkFVar fid)
    let (_, g2) ← g1.intro1P
    goal := g2
  replaceMainGoal [goal]

end RootGoalExtractElab

/-- **Root Closed-Theorem Kernel Refinement for `R_0: zlRootSrc` (`zlRootSrc_refines_closed_hasType`):**
Any non-trapping root execution (`status = 0#64`) of `PanZk.ZkLean.SemVmBook.zlRootSrc` either
exhibits a **trace-scoped non-vacuous sponge collision** `CollisionAmong H Q` (where `Q` is the
union of `QExpr` and `exprHashBlocks H env goalExpr` — zero global `TurboShakeCollision H`!) OR
establishes closed kernel inhabitation **`∃ pf, PanZk.ZkLean.HasType ⟨env, []⟩ [] pf goalExpr`**! -/
theorem zlRootSrc_refines_closed_hasType
    (H : Sponge64) (QExpr : Block64 → Prop)
    (env : Env) (G : Nat → LCtx) (E : Nat → Expr)
    (hEmptyG : G emptyCtxSentinel.toNat = [])
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hOpenOk : ∀ c : SRec, c.region = 12#64 → c.status = 0#64 → CallOk c →
      (c.arg0 >>> 32) = 0#64 →
      ExprEntryDenotes H QExpr env E mem (c.arg0 &&& 0xFFFFFFFF#64).toNat c.ret)
    (hPremOk : ∀ c : SRec, c.region = 13#64 → c.status = 0#64 → CallOk c →
      FactRecDenotes ⟨env, []⟩ G E (readHash4 mem c.ret))
    (hdrPtr modeFlag fuelIn : BitVec 64) (rs : List Reply)
    (goalExpr : Expr) (hGoalBounded : exprBounded64 goalExpr)
    (hGoalHash : readHash4 mem (hdrPtr + 4#64) = exprHash H env goalExpr)
    (hok : (evalSrc zlRootSrc hdrPtr modeFlag fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlRootSrc hdrPtr modeFlag fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    let Q : Block64 → Prop := fun b => QExpr b ∨ b ∈ exprHashBlocks H env goalExpr
    CollisionAmong H Q ∨ ∃ pf : Expr, HasType ⟨env, []⟩ [] pf goalExpr := by
  let Q : Block64 → Prop := fun b => QExpr b ∨ b ∈ exprHashBlocks H env goalExpr
  rcases collisionAmong_or_injOn H Q with hColl | hInj
  · exact Or.inl hColl
  · refine Or.inr ?_
    apply evalSrc_of_opsBWP0 zlRootSrc (by decide +kernel) mem sponge CallOk
      hdrPtr modeFlag fuelIn rs
      (fun _ => ∃ pf : Expr, HasType ⟨env, []⟩ [] pf goalExpr) ?_ hok hlog
    sop_bvcgen
    sop_norm_traps
    sop_index_root_hyps
    -- `hucall2` is `goalFactPtr ← SP.call one premId goalSpecPtr goalArg1`,
    -- `hucall3` is `geData ← SP.call one openEntId goalExprIdx bundlePtr`,
    -- and `hrn1, hrn2, hrn3` are `cls = 1`, `goalCtx = emptyCtxSentinel`, `geHash = gh0..3`:
    have hGoalFact := hPremOk _ rfl rfl hucall2
    have hGoalExpr := hOpenOk _ rfl rfl hucall3 (shr32_hi0 _)
    erw [shr32_mask32] at hGoalExpr
    dsimp only [FactRecDenotes, ExprEntryDenotes] at hGoalFact hGoalExpr
    have hCls1 : ((readHash4 mem _).1 &&& 0xFF#64) = 1#64 := hrn1
    have hCtxE : ((readHash4 mem _).2.1 &&& 0xFFFFFFFF#64) = emptyCtxSentinel := hrn2
    have hTyped := hGoalFact.2.1 (by rw [hCls1]; rfl)
    rw [hCtxE, hEmptyG] at hTyped
    obtain ⟨e0, e1, e2, e3⟩ := hrn3
    have hGeHash : readHash4 mem (_ + 2#64) = readHash4 mem (hdrPtr + 4#64) :=
      hash256_of_words e0 e1 e2 e3
    have hHashMatch : exprHash H env (E _) = exprHash H env goalExpr :=
      hGoalExpr.2.2.1.symm.trans (hGeHash.trans hGoalHash)
    have hExprEq : E _ = goalExpr :=
      exprHash_inj_on hInj env
        (fun b hb => Or.inl (hGoalExpr.2.2.2.1 b hb))
        (fun b hb => Or.inr hb)
        hGoalExpr.1 hGoalBounded hHashMatch
    rw [← hExprEq]
    exact ⟨_, hTyped⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckEqStructSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckModusPonens_refines_hasType
  PanZk.ZkLean.SemVmBookSound.zlCheckOpKeep_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckEtaLam_refines_defEq
  PanZk.ZkLean.SemVmBookSound.zlRootSrc_refines_closed_hasType
