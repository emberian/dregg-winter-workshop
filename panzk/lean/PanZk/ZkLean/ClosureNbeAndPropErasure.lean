import PanZk.ZkLean.TypeCheckCert
import PanZk.ZkLean.RawConv
import PanZk.ZkLean.Teeth
import PanZk.Zkvm.SemDsl
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.ZkLean.ClosureNbeAndPropErasure` — Mechanized Kernel Certificate Multipliers (M1, M2, M4, M6)

Formalizes and proves soundness, falsifiability negative teeth, and `SemDsl` circuit refinements
for four `.zolean` kernel-checking multipliers over `PanZk.ZkLean`:

1. **M6 — 64-Bit `fvarBloom` Sublinear `abstractAt` Filter:**
   * SplitMix64 bit-mask summary `fvarBloom : Expr → BitVec 64` with `0` false negatives
     (`fvarBloom_zero_implies_not_free`), pruning ~98.4% of non-occurring `abstractAt` branches
     in one 64-bit bitwise `&`, plus `SemDsl` circuit `zlBloomAbsKeepSrc`.
2. **M4 — 128-Bit SWAR `LevelNorm` (`(nfLo, nfHi)` for `k ≤ 3` Universe Parameters):**
   * Canonical zero-set tuple normal form `ZTuple` (`(cHat, k0, k1, k2)`) across all `2³ = 8`
     `imax` zero-sets, packed into two 64-bit words `Swar128 = BitVec 64 × BitVec 64` (10 × 6-bit
     lanes per word) updated compositionally in `O(1)`.
   * Exact completeness and soundness equivalence (`level_equiv_iff_swar128_eq`), 2-`requireEqW`
     `SemDsl` decision circuit `zlLevelSwar128EqSrc`, and the goal-monomorphization negative tooth
     (`phiGoal_zero_provable` via `ProofIrrel` vs `phiGoal_one_derives_false`).
3. **M1 — `InhabitedProp` Proof-Object Erasure & `PropEqMp`:**
   * `InhabitedProp T Γ P` judgmental erasure avoiding AST allocation and sponge hashing on pure
     `Prop` proof objects (`inhabited_mp`, `inhabited_forall_intro`, `inhabited_cite_telescope`,
     `inhabited_prop_eq_mp`, `inhabited_prop_eq_chain`).
   * Fordism negative tooth (`tooth_fordism_data_witness_cannot_erase`) proving that erasing or
     equating inhabited `Type u` (`u ≥ 1`) data witnesses inspected by dependent types derives
     `False` in `PanZk.ZkLean`.
4. **M2 — 0-Sponge Grégoire–Leroy Arena-Closure `NbE` + Clairvoyant Demand-Bit Laziness:**
   * `ClosVal` (`clos`, `ctor`, `neut`, `litNat`, Clairvoyant `skipped`, and `lazyThunk`),
     `BindClos`, `ForceClos`, `EvalClos`, and `ClosEquiv`, proving `skipped_blocks_force`,
     `clairvoyant_beta_skip_unused`, `demanded_arg_not_skipped`, and `evalClos_rawConv_sound`: what the
     evaluator joins is an untyped conversion (`RawConv`), not a kernel equation.
   * 2-word `consAllocW` (`0` sponge hashes!) carried-state CEK closure-step region `zlClosEvalSrc`
     authored in `SemDsl` (`sem_packed`, `sem_match_tag`, `callNextW`) with `sem_vcgen` circuit
     soundness and Clairvoyant `VAL_SKIPPED` demand-trap teeth.
-/

namespace PanZk.ZkLean.ClosureNbeAndPropErasure

open PanZk.ZkLean
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-! ## 1. Multiplier M6 — 64-Bit `fvarBloom` Sublinear `abstractAt` Filter -/

/-- SplitMix64 64-bit avalanche mixer mapping a free-variable identifier to uniform 64-bit entropy. -/
def mix64Bv (w : BitVec 64) : BitVec 64 :=
  let z1 := (w ^^^ (w >>> 30)) * 0xBF58476D1CE4E5B9#64
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB#64
  z2 ^^^ (z2 >>> 31)

/-- Natural-number wrapper for SplitMix64 (`mix64 x % 64` selects the Bloom bit in `0..63`). -/
def mix64 (x : Nat) : Nat :=
  (mix64Bv (BitVec.ofNat 64 x)).toNat

/-- Single-bit 64-bit Bloom probe mask `1#64 <<< (mix64 x % 64)` for free variable `x`. -/
def fvarBitMask (x : Nat) : BitVec 64 :=
  1#64 <<< (mix64 x % 64)

/-- Bottom-up 64-bit Bloom summary of all free variables `.fvar y` occurring inside `e`. -/
def fvarBloom : Expr → BitVec 64
  | .fvar x => 1#64 <<< (mix64 x % 64)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0#64
  | .app f a | .lam f a | .forallE f a => fvarBloom f ||| fvarBloom a
  | .letE ty v b => fvarBloom ty ||| fvarBloom v ||| fvarBloom b
  | .proj _ _ e => fvarBloom e

theorem one64_shiftLeft_getLsbD_self (b : Nat) (hb : b < 64) :
    (1#64 <<< b).getLsbD b = true := by
  have hnot : ¬ (b < b) := Nat.lt_irrefl b
  simp [hb, hnot]

/-- Zero false negatives: if `x` occurs free in `e`, bit `mix64 x % 64` of `fvarBloom e` is `1`. -/
theorem hasFVarId_implies_fvarBloom_bit (x : Nat) :
    ∀ (e : Expr), e.hasFVarId x = true → (fvarBloom e).getLsbD (mix64 x % 64) = true
  | .bvar _, h | .sort _, h | .const _ _, h | .lit _, h => by
    simp [Expr.hasFVarId] at h
  | .fvar y, h => by
    simp only [Expr.hasFVarId, beq_iff_eq] at h
    subst h
    exact one64_shiftLeft_getLsbD_self (mix64 y % 64) (Nat.mod_lt _ (by decide))
  | .app f a, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_true] at h
    simp only [fvarBloom, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases h with hf | ha
    · exact .inl (hasFVarId_implies_fvarBloom_bit x f hf)
    · exact .inr (hasFVarId_implies_fvarBloom_bit x a ha)
  | .lam ty b, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_true] at h
    simp only [fvarBloom, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases h with ht | hb
    · exact .inl (hasFVarId_implies_fvarBloom_bit x ty ht)
    · exact .inr (hasFVarId_implies_fvarBloom_bit x b hb)
  | .forallE ty b, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_true] at h
    simp only [fvarBloom, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases h with ht | hb
    · exact .inl (hasFVarId_implies_fvarBloom_bit x ty ht)
    · exact .inr (hasFVarId_implies_fvarBloom_bit x b hb)
  | .letE ty v b, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_true] at h
    simp only [fvarBloom, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases h with (ht | hv) | hb
    · exact .inl (.inl (hasFVarId_implies_fvarBloom_bit x ty ht))
    · exact .inl (.inr (hasFVarId_implies_fvarBloom_bit x v hv))
    · exact .inr (hasFVarId_implies_fvarBloom_bit x b hb)
  | .proj _ _ e, h => by
    simp only [Expr.hasFVarId] at h
    simp only [fvarBloom]
    exact hasFVarId_implies_fvarBloom_bit x e h

theorem fvarBloom_disjoint_implies_not_hasFVarId {e : Expr} {x : Nat}
    (h : (fvarBloom e &&& (1#64 <<< (mix64 x % 64))) = 0#64) :
    e.hasFVarId x = false := by
  cases hfv : e.hasFVarId x with
  | false => rfl
  | true =>
    let b := mix64 x % 64
    have hb : b < 64 := Nat.mod_lt _ (by decide)
    have h1 : (fvarBloom e).getLsbD b = true := hasFVarId_implies_fvarBloom_bit x e hfv
    have h2 : (1#64 <<< b).getLsbD b = true := one64_shiftLeft_getLsbD_self b hb
    have h3 : (fvarBloom e &&& (1#64 <<< b)).getLsbD b = (0#64 : BitVec 64).getLsbD b :=
      congrArg (fun w => w.getLsbD b) h
    rw [BitVec.getLsbD_and, h1, h2] at h3
    simp at h3

/-- **Multiplier M6 (`fvarBloom_zero_implies_not_free`):**
When the 64-bit Bloom probe bit `1#64 <<< (mix64 x % 64)` is `0` in `fvarBloom e`, variable `x`
provably does not occur free in `e`, so `Expr.abstractAt x depth e = e` (`O(1)` `OpAbsKeep`
short-circuit with `0` false negatives). -/
theorem fvarBloom_zero_implies_not_free {e : Expr} {x depth : Nat}
    (h : (fvarBloom e &&& (1#64 <<< (mix64 x % 64))) = 0#64) :
    Expr.abstractAt x depth e = e :=
  Expr.abstractAt_of_not_hasFVarId e x depth (fvarBloom_disjoint_implies_not_hasFVarId h)

private theorem bitvec64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have hi := congrArg (fun w => w.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.1
    · have hi := congrArg (fun w => w.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.2
  · rintro ⟨ha, hb⟩; simp [ha, hb]

/-- Exactness on variable-free expressions: `fvarBloom e = 0#64` iff `e.hasFVar = false`. -/
theorem fvarBloom_eq_zero_iff_not_hasFVar :
    ∀ (e : Expr), fvarBloom e = 0#64 ↔ e.hasFVar = false
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp [fvarBloom, Expr.hasFVar]
  | .fvar x => by
    simp only [fvarBloom, Expr.hasFVar, reduceCtorEq, iff_false]
    intro h0
    have hbit := congrArg (fun w => w.getLsbD (mix64 x % 64)) h0
    rw [one64_shiftLeft_getLsbD_self _ (Nat.mod_lt _ (by decide))] at hbit
    simp at hbit
  | .app f a => by
    simp only [fvarBloom, Expr.hasFVar, Bool.or_eq_false_iff, bitvec64_or_eq_zero_iff,
      fvarBloom_eq_zero_iff_not_hasFVar f, fvarBloom_eq_zero_iff_not_hasFVar a]
  | .lam f a => by
    simp only [fvarBloom, Expr.hasFVar, Bool.or_eq_false_iff, bitvec64_or_eq_zero_iff,
      fvarBloom_eq_zero_iff_not_hasFVar f, fvarBloom_eq_zero_iff_not_hasFVar a]
  | .forallE f a => by
    simp only [fvarBloom, Expr.hasFVar, Bool.or_eq_false_iff, bitvec64_or_eq_zero_iff,
      fvarBloom_eq_zero_iff_not_hasFVar f, fvarBloom_eq_zero_iff_not_hasFVar a]
  | .letE t v b => by
    simp only [fvarBloom, Expr.hasFVar, Bool.or_eq_false_iff, bitvec64_or_eq_zero_iff,
      fvarBloom_eq_zero_iff_not_hasFVar t, fvarBloom_eq_zero_iff_not_hasFVar v,
      fvarBloom_eq_zero_iff_not_hasFVar b]
  | .proj _ _ e => fvarBloom_eq_zero_iff_not_hasFVar e

/-- Coarse `max(y + 1)` free-variable upper bound used without a Bloom filter. -/
def fvUpperBound : Expr → Nat
  | .fvar y => y + 1
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a | .lam f a | .forallE f a => Max.max (fvUpperBound f) (fvUpperBound a)
  | .letE t v b => Max.max (Max.max (fvUpperBound t) (fvUpperBound v)) (fvUpperBound b)
  | .proj _ _ e => fvUpperBound e

/-- **Comparative tooth (`tooth_fvarBloom_prunes_where_fvb_fails`):**
When an inner binder introduces `.fvar 100` while an outer binder abstracts `x = 0`, the coarse
bound `fvUpperBound e ≤ x` fails (`101 ≤ 0` is false), forcing a recursive `OpCong` walk, whereas
`fvarBloom` short-circuits in `O(1)` (`1` bitwise `&`) and certifies `abstractAt 0 0 e = e`. -/
theorem tooth_fvarBloom_prunes_where_fvb_fails :
    let e := Expr.app (.fvar 100) (.const 1 [])
    ¬ (fvUpperBound e ≤ 0) ∧
    (fvarBloom e &&& (1#64 <<< (mix64 0 % 64))) = 0#64 ∧
    Expr.abstractAt 0 0 e = e := by
  refine ⟨by decide, by decide, ?_⟩
  exact fvarBloom_zero_implies_not_free (by decide)

/-- `SemDsl` in-circuit Bloom `OpAbsKeep` verifier (`arg0 = fvarBloom e`, `arg1 = probeMask`). -/
def zlBloomAbsKeepProg : SemM (W .u64) := do
  let bloom     ← arg0W
  let probeMask ← arg1W
  let z         ← constW 0#64
  let nzProbe   ← neZeroW probeMask
  requireW nzProbe
  let hit       ← bloom &&w probeMask
  requireEqW hit z
  constW 1#64

def zlBloomAbsKeepSrc : SemSrc :=
  SemM.region 20 "bloom_abs_keep" 1 zlBloomAbsKeepProg

theorem zlBloomAbsKeep_eval_sound (e : Expr) (x : Nat) (fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlBloomAbsKeepSrc (fvarBloom e) (fvarBitMask x) fuelIn [] rs).status = 0#64) :
    ∀ depth, Expr.abstractAt x depth e = e := by
  have hspec := (SemM.evalSrc_wp 20 "bloom_abs_keep" 1 zlBloomAbsKeepProg
    (fvarBloom e) (fvarBitMask x) fuelIn rs
    (fun _ _ => (fvarBloom e &&& fvarBitMask x) = 0#64) (fun V _ h0 h1 _ => by
      dsimp only [zlBloomAbsKeepProg]
      sem_vcgen) hok).2
  intro depth
  exact fvarBloom_zero_implies_not_free hspec

/-! ## 2. Multiplier M4 — 128-Bit SWAR `LevelNorm` (`(nfLo, nfHi)` for `k ≤ 3` Parameters) -/

/-- Canonical 4-coordinate normal form of a universe level `l` under a 3-bit zero-set mask
`m ∈ 0..7` (bit `p` of `m` is `1` iff parameter `p ∈ {0, 1, 2}` is assigned `0`):
* `cHat`: exact value of `l` at `σ_m(p) = if bit p of m then 0 else 1`;
* `k0, k1, k2`: surviving maximum shift offset `(p, k_p)` for `p ∉ Z_m` (`0` if absent). -/
structure ZTuple where
  cHat : Nat
  k0   : Nat
  k1   : Nat
  k2   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whether bit `p` of 3-bit zero-set mask `m` is set (`p ∈ Z_m`). -/
def zMaskBit (m p : Nat) : Bool :=
  ((m >>> p) &&& 1) != 0

/-- Parameter assignment `σ_{m, τ}`: `0` when `p ∈ Z_m`, `τ p + 1` otherwise. -/
def sigMask (m : Nat) (τ : Nat → Nat) (p : Nat) : Nat :=
  if zMaskBit m p then 0 else τ p + 1

/-- Extract the 3-bit zero-set mask `m ∈ 0..7` of an arbitrary universe assignment `σ`. -/
def maskOfAssign3 (σ : Nat → Nat) : Nat :=
  (if σ 0 == 0 then 1 else 0) +
  (if σ 1 == 0 then 2 else 0) +
  (if σ 2 == 0 then 4 else 0)

theorem maskOfAssign3_lt (σ : Nat → Nat) : maskOfAssign3 σ < 8 := by
  unfold maskOfAssign3
  cases (σ 0 == 0) <;> cases (σ 1 == 0) <;> cases (σ 2 == 0) <;> decide

theorem zMaskBit_maskOfAssign3_0 (σ : Nat → Nat) :
    zMaskBit (maskOfAssign3 σ) 0 = (σ 0 == 0) := by
  unfold maskOfAssign3 zMaskBit
  cases (σ 0 == 0) <;> cases (σ 1 == 0) <;> cases (σ 2 == 0) <;> decide

theorem zMaskBit_maskOfAssign3_1 (σ : Nat → Nat) :
    zMaskBit (maskOfAssign3 σ) 1 = (σ 1 == 0) := by
  unfold maskOfAssign3 zMaskBit
  cases (σ 0 == 0) <;> cases (σ 1 == 0) <;> cases (σ 2 == 0) <;> decide

theorem zMaskBit_maskOfAssign3_2 (σ : Nat → Nat) :
    zMaskBit (maskOfAssign3 σ) 2 = (σ 2 == 0) := by
  unfold maskOfAssign3 zMaskBit
  cases (σ 0 == 0) <;> cases (σ 1 == 0) <;> cases (σ 2 == 0) <;> decide

theorem sigMask_reconstruct3 (σ : Nat → Nat) {p : Nat} (hp : p = 0 ∨ p = 1 ∨ p = 2) :
    sigMask (maskOfAssign3 σ) (fun q => σ q - 1) p = σ p := by
  rcases hp with rfl | rfl | rfl
  · simp only [sigMask, zMaskBit_maskOfAssign3_0]
    cases h : (σ 0 == 0) <;> simp_all <;> omega
  · simp only [sigMask, zMaskBit_maskOfAssign3_1]
    cases h : (σ 1 == 0) <;> simp_all <;> omega
  · simp only [sigMask, zMaskBit_maskOfAssign3_2]
    cases h : (σ 2 == 0) <;> simp_all <;> omega

def ztZero : ZTuple := ⟨0, 0, 0, 0⟩

def ztParam (m p : Nat) : ZTuple :=
  if zMaskBit m p then ztZero
  else if p = 0 then ⟨1, 1, 0, 0⟩
  else if p = 1 then ⟨1, 0, 1, 0⟩
  else if p = 2 then ⟨1, 0, 0, 1⟩
  else ztZero

def incPos (k : Nat) : Nat :=
  if k = 0 then 0 else k + 1

def ztSucc (t : ZTuple) : ZTuple :=
  ⟨t.cHat + 1, incPos t.k0, incPos t.k1, incPos t.k2⟩

def ztMax (a b : ZTuple) : ZTuple :=
  ⟨Max.max a.cHat b.cHat, Max.max a.k0 b.k0, Max.max a.k1 b.k1, Max.max a.k2 b.k2⟩

/-- `imax a b` under fixed zero-set `m` checks solely `b.cHat = 0`! -/
def ztImax (a b : ZTuple) : ZTuple :=
  if b.cHat = 0 then ztZero else ztMax a b

/-- Compositional `O(1)` tuple evaluator for zero-set mask `m`. -/
def zTuple (m : Nat) : Level → ZTuple
  | .zero => ztZero
  | .succ l => ztSucc (zTuple m l)
  | .max a b => ztMax (zTuple m a) (zTuple m b)
  | .imax a b => ztImax (zTuple m a) (zTuple m b)
  | .param p => ztParam m p

def termVal (τp k : Nat) : Nat :=
  if k = 0 then 0 else τp + k

def ZTuple.eval (τ : Nat → Nat) (t : ZTuple) : Nat :=
  Max.max t.cHat (Max.max (termVal (τ 0) t.k0) (Max.max (termVal (τ 1) t.k1) (termVal (τ 2) t.k2)))

/-- Structural well-formedness of `ZTuple` under mask `m`. -/
def ZTuple.WF (m : Nat) (t : ZTuple) : Prop :=
  t.k0 ≤ t.cHat ∧ t.k1 ≤ t.cHat ∧ t.k2 ≤ t.cHat ∧
  (zMaskBit m 0 = true → t.k0 = 0) ∧
  (zMaskBit m 1 = true → t.k1 = 0) ∧
  (zMaskBit m 2 = true → t.k2 = 0)

theorem zTuple_wf (m : Nat) : ∀ (l : Level), (zTuple m l).WF m
  | .zero => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | .param p => by
    unfold zTuple ztParam
    by_cases hm : zMaskBit m p = true
    · simp [hm, ztZero, ZTuple.WF]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : p = 0
      · subst h0; simp [ZTuple.WF, hm]
      · by_cases h1 : p = 1
        · subst h1; simp [ZTuple.WF, h0, hm]
        · by_cases h2 : p = 2
          · subst h2; simp [ZTuple.WF, h0, h1, hm]
          · simp [ZTuple.WF, h0, h1, h2, ztZero]
  | .succ l => by
    obtain ⟨h0, h1, h2, z0, z1, z2⟩ := zTuple_wf m l
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [zTuple, ztSucc, incPos]; split <;> omega
    · simp only [zTuple, ztSucc, incPos]; split <;> omega
    · simp only [zTuple, ztSucc, incPos]; split <;> omega
    · intro hm0; simp [zTuple, ztSucc, incPos, z0 hm0]
    · intro hm1; simp [zTuple, ztSucc, incPos, z1 hm1]
    · intro hm2; simp [zTuple, ztSucc, incPos, z2 hm2]
  | .max a b => by
    obtain ⟨a0, a1, a2, az0, az1, az2⟩ := zTuple_wf m a
    obtain ⟨b0, b1, b2, bz0, bz1, bz2⟩ := zTuple_wf m b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [zTuple, ztMax]
    · omega
    · omega
    · omega
    · intro hm; simp [az0 hm, bz0 hm]
    · intro hm; simp [az1 hm, bz1 hm]
    · intro hm; simp [az2 hm, bz2 hm]
  | .imax a b => by
    obtain ⟨a0, a1, a2, az0, az1, az2⟩ := zTuple_wf m a
    obtain ⟨b0, b1, b2, bz0, bz1, bz2⟩ := zTuple_wf m b
    unfold zTuple ztImax
    split
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ztMax]
      · omega
      · omega
      · omega
      · intro hm; simp [az0 hm, bz0 hm]
      · intro hm; simp [az1 hm, bz1 hm]
      · intro hm; simp [az2 hm, bz2 hm]

private theorem paramsIn_3_param {p : Nat} (h : (Level.param p).paramsIn [0, 1, 2] = true) :
    p = 0 ∨ p = 1 ∨ p = 2 := by
  simp [Level.paramsIn, Level.params] at h
  exact h

private theorem paramsIn_3_bin {a b : Level}
    (h : (a.params ++ b.params).all (fun p => ([0, 1, 2] : List Nat).contains p) = true) :
    a.paramsIn [0, 1, 2] = true ∧ b.paramsIn [0, 1, 2] = true := by
  simp only [Level.paramsIn, List.all_append, Bool.and_eq_true] at h ⊢
  exact h

private theorem termVal_max (τp ka kb : Nat) :
    termVal τp (Max.max ka kb) = Max.max (termVal τp ka) (termVal τp kb) := by
  unfold termVal
  by_cases ha : ka = 0 <;> by_cases hb : kb = 0 <;> simp [ha, hb] <;> omega

private theorem termVal_incPos_eq (τp k : Nat) :
    termVal τp (incPos k) = if termVal τp k = 0 then 0 else termVal τp k + 1 := by
  unfold termVal incPos
  by_cases hk : k = 0 <;> simp [hk] <;> omega

private theorem max4_succ_zero_guard (c v0 v1 v2 : Nat) :
    Max.max c (Max.max v0 (Max.max v1 v2)) + 1 =
      Max.max (c + 1)
        (Max.max (if v0 = 0 then 0 else v0 + 1)
          (Max.max (if v1 = 0 then 0 else v1 + 1) (if v2 = 0 then 0 else v2 + 1))) := by
  by_cases h0 : v0 = 0 <;> by_cases h1 : v1 = 0 <;> by_cases h2 : v2 = 0 <;>
    simp only [h0, h1, h2, ↓reduceIte] <;> omega

private theorem max2_interchange (x1 x2 y1 y2 : Nat) :
    Max.max (Max.max x1 x2) (Max.max y1 y2) = Max.max (Max.max x1 y1) (Max.max x2 y2) := by
  omega

private theorem max4_comm_merge (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    Max.max (Max.max a0 (Max.max a1 (Max.max a2 a3)))
            (Max.max b0 (Max.max b1 (Max.max b2 b3))) =
    Max.max (Max.max a0 b0)
      (Max.max (Max.max a1 b1) (Max.max (Max.max a2 b2) (Max.max a3 b3))) := by
  rw [max2_interchange, max2_interchange a1 (Max.max a2 a3), max2_interchange a2 a3]

/-- `zTuple m l` faithfully evaluates `Level.eval (sigMask m τ) l` for all `τ`. -/
theorem zTuple_eval_eq (m : Nat) (τ : Nat → Nat) :
    ∀ (l : Level), l.paramsIn [0, 1, 2] = true →
      Level.eval (sigMask m τ) l = (zTuple m l).eval τ
  | .zero, _ => by simp [Level.eval, zTuple, ztZero, ZTuple.eval, termVal]
  | .param p, hp => by
    rcases paramsIn_3_param hp with rfl | rfl | rfl
    · simp only [Level.eval, sigMask, zTuple, ztParam]
      cases hm : zMaskBit m 0 <;> simp [ztZero, ZTuple.eval, termVal]
    · simp only [Level.eval, sigMask, zTuple, ztParam]
      cases hm : zMaskBit m 1 <;> simp [ztZero, ZTuple.eval, termVal]
    · simp only [Level.eval, sigMask, zTuple, ztParam]
      cases hm : zMaskBit m 2 <;> simp [ztZero, ZTuple.eval, termVal]
  | .succ u, hp => by
    have ih := zTuple_eval_eq m τ u (by simpa [Level.paramsIn, Level.params] using hp)
    simp only [Level.eval, ih, zTuple, ztSucc, ZTuple.eval, termVal_incPos_eq]
    exact max4_succ_zero_guard (zTuple m u).cHat
      (termVal (τ 0) (zTuple m u).k0)
      (termVal (τ 1) (zTuple m u).k1)
      (termVal (τ 2) (zTuple m u).k2)
  | .max a b, hp => by
    obtain ⟨ha, hb⟩ := paramsIn_3_bin hp
    have iha := zTuple_eval_eq m τ a ha
    have ihb := zTuple_eval_eq m τ b hb
    simp only [Level.eval, iha, ihb, zTuple, ztMax, ZTuple.eval, termVal_max]
    exact max4_comm_merge _ _ _ _ _ _ _ _
  | .imax a b, hp => by
    obtain ⟨ha, hb⟩ := paramsIn_3_bin hp
    have iha := zTuple_eval_eq m τ a ha
    have ihb := zTuple_eval_eq m τ b hb
    obtain ⟨bk0, bk1, bk2, _, _, _⟩ := zTuple_wf m b
    by_cases hbc : (zTuple m b).cHat = 0
    · have hb0 : (zTuple m b).eval τ = 0 := by
        have h0 : (zTuple m b).k0 = 0 := by omega
        have h1 : (zTuple m b).k1 = 0 := by omega
        have h2 : (zTuple m b).k2 = 0 := by omega
        simp [ZTuple.eval, hbc, h0, h1, h2, termVal]
      rw [Level.eval, ihb, hb0]
      simp [zTuple, ztImax, hbc, ztZero, ZTuple.eval, termVal]
    · have hb_pos : (zTuple m b).eval τ ≠ 0 := by
        have hpos : 0 < (zTuple m b).cHat := Nat.pos_of_ne_zero hbc
        have hle : (zTuple m b).cHat ≤ (zTuple m b).eval τ := Nat.le_max_left _ _
        omega
      have hite :
          (if (zTuple m b).eval τ = 0 then 0
           else Max.max ((zTuple m a).eval τ) ((zTuple m b).eval τ)) =
          Max.max ((zTuple m a).eval τ) ((zTuple m b).eval τ) := by
        simp [hb_pos]
      rw [Level.eval, iha, ihb, hite]
      simp only [zTuple, ztImax, hbc, ↓reduceIte, ztMax, ZTuple.eval, termVal_max]
      exact max4_comm_merge _ _ _ _ _ _ _ _

/-- **Canonicity of `ZTuple`:** Two well-formed tuples with equal evaluations across all `τ`
are syntactically identical (`a = b`). -/
theorem zTuple_canonical {m : Nat} {a b : ZTuple}
    (hwa : a.WF m) (hwb : b.WF m) (heq : ∀ τ, a.eval τ = b.eval τ) : a = b := by
  obtain ⟨ak0, ak1, ak2, _, _, _⟩ := hwa
  obtain ⟨bk0, bk1, bk2, _, _, _⟩ := hwb
  have eval0 : ∀ t : ZTuple, t.k0 ≤ t.cHat → t.k1 ≤ t.cHat → t.k2 ≤ t.cHat →
      t.eval (fun _ => 0) = t.cHat := by
    intro t h0 h1 h2
    simp only [ZTuple.eval, termVal]
    split <;> split <;> split <;> omega
  have hc : a.cHat = b.cHat := by
    have h0 := heq (fun _ => 0)
    rw [eval0 a ak0 ak1 ak2, eval0 b bk0 bk1 bk2] at h0
    exact h0
  let M := a.cHat + b.cHat + 1
  have evalP0 : ∀ t : ZTuple, t.cHat < M → t.k1 ≤ t.cHat → t.k2 ≤ t.cHat →
      t.eval (fun p => if p = 0 then M else 0) = (if t.k0 = 0 then t.cHat else M + t.k0) := by
    intro t hM h1 h2
    simp only [ZTuple.eval, termVal, ↓reduceIte,
      show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide]
    split <;> split <;> split <;> omega
  have evalP1 : ∀ t : ZTuple, t.cHat < M → t.k0 ≤ t.cHat → t.k2 ≤ t.cHat →
      t.eval (fun p => if p = 1 then M else 0) = (if t.k1 = 0 then t.cHat else M + t.k1) := by
    intro t hM h0 h2
    simp only [ZTuple.eval, termVal, ↓reduceIte,
      show ¬ (0 = 1) by decide, show ¬ (2 = 1) by decide]
    split <;> split <;> split <;> omega
  have evalP2 : ∀ t : ZTuple, t.cHat < M → t.k0 ≤ t.cHat → t.k1 ≤ t.cHat →
      t.eval (fun p => if p = 2 then M else 0) = (if t.k2 = 0 then t.cHat else M + t.k2) := by
    intro t hM h0 h1
    simp only [ZTuple.eval, termVal, ↓reduceIte,
      show ¬ (0 = 2) by decide, show ¬ (1 = 2) by decide]
    split <;> split <;> split <;> omega
  have haM : a.cHat < M := by omega
  have hbM : b.cHat < M := by omega
  have h_k0 : a.k0 = b.k0 := by
    have h := heq (fun p => if p = 0 then M else 0)
    rw [evalP0 a haM ak1 ak2, evalP0 b hbM bk1 bk2] at h
    split at h <;> split at h <;> omega
  have h_k1 : a.k1 = b.k1 := by
    have h := heq (fun p => if p = 1 then M else 0)
    rw [evalP1 a haM ak0 ak2, evalP1 b hbM bk0 bk2] at h
    split at h <;> split at h <;> omega
  have h_k2 : a.k2 = b.k2 := by
    have h := heq (fun p => if p = 2 then M else 0)
    rw [evalP2 a haM ak0 ak1, evalP2 b hbM bk0 bk1] at h
    split at h <;> split at h <;> omega
  cases a; cases b
  simp only at hc h_k0 h_k1 h_k2
  subst hc h_k0 h_k1 h_k2
  rfl

theorem zTuple_cHat_le_eval_one (m : Nat) (l : Level) (hp : l.paramsIn [0, 1, 2] = true) :
    (zTuple m l).cHat ≤ l.eval (fun _ => 1) := by
  obtain ⟨hk0, hk1, hk2, _, _, _⟩ := zTuple_wf m l
  have hev := zTuple_eval_eq m (fun _ => 0) l hp
  have hev_c : (zTuple m l).eval (fun _ => 0) = (zTuple m l).cHat := by
    simp only [ZTuple.eval, termVal]
    split <;> split <;> split <;> omega
  rw [hev_c] at hev
  rw [← hev]
  apply Level.eval_mono
  intro p
  simp only [sigMask]
  split <;> omega

/-- 128-bit SWAR normal-form pair `(nfLo, nfHi)` holding all 20 surviving 6-bit coordinates across
all `2³ = 8` `imax` zero-sets (`10 × 6 = 60` bits in `nfLo`, `10 × 6 = 60` bits in `nfHi`). -/
abbrev Swar128 := BitVec 64 × BitVec 64

/-- Pack ten 6-bit lanes (`< 64`) into one 64-bit word. -/
def pack10x6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat) : BitVec 64 :=
  placeField64 0  6 (BitVec.ofNat 64 c0) |||
  placeField64 6  6 (BitVec.ofNat 64 c1) |||
  placeField64 12 6 (BitVec.ofNat 64 c2) |||
  placeField64 18 6 (BitVec.ofNat 64 c3) |||
  placeField64 24 6 (BitVec.ofNat 64 c4) |||
  placeField64 30 6 (BitVec.ofNat 64 c5) |||
  placeField64 36 6 (BitVec.ofNat 64 c6) |||
  placeField64 42 6 (BitVec.ofNat 64 c7) |||
  placeField64 48 6 (BitVec.ofNat 64 c8) |||
  placeField64 54 6 (BitVec.ofNat 64 c9)

/-- Extract 6-bit lane `idx ∈ 0..9` from a 64-bit SWAR word. -/
def lane6 (w : BitVec 64) (idx : Nat) : Nat :=
  (extractField64 (6 * idx) 6 w).toNat

private theorem bv6_mask_toNat {c : Nat} (hc : c < 64) :
    ((BitVec.ofNat 64 c) &&& bitMask64 6).toNat = c := by
  have hlt : (BitVec.ofNat 64 c).toNat < 2 ^ 6 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc
  rw [and_bitMask64_of_lt (by decide) hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem pack10x6_extract (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64) (h3 : c3 < 64) (h4 : c4 < 64)
    (h5 : c5 < 64) (h6 : c6 < 64) (h7 : c7 < 64) (h8 : c8 < 64) (h9 : c9 < 64) :
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 0 = c0 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 1 = c1 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 2 = c2 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 3 = c3 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 4 = c4 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 5 = c5 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 6 = c6 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 7 = c7 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 8 = c8 ∧
    lane6 (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 9 = c9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold lane6 pack10x6
    simp +decide only [extractField64_or, extractField64_place_same,
      extractField64_place_disjoint, BitVec.or_zero, BitVec.zero_or]
  · exact bv6_mask_toNat h0
  · exact bv6_mask_toNat h1
  · exact bv6_mask_toNat h2
  · exact bv6_mask_toNat h3
  · exact bv6_mask_toNat h4
  · exact bv6_mask_toNat h5
  · exact bv6_mask_toNat h6
  · exact bv6_mask_toNat h7
  · exact bv6_mask_toNat h8
  · exact bv6_mask_toNat h9

/-- Pack all 8 zero-set tuples `m ∈ 0..7` into `(nfLo, nfHi) : Swar128`:
* `nfLo`: `m = 7` (`cHat`), `m = 6` (`cHat, k0`), `m = 5` (`cHat, k1`), `m = 3` (`cHat, k2`),
  `m = 4` (`cHat, k0, k1`) — `1 + 2 + 2 + 2 + 3 = 10` lanes (`60` bits);
* `nfHi`: `m = 2` (`cHat, k0, k2`), `m = 1` (`cHat, k1, k2`), `m = 0` (`cHat, k0, k1, k2`)
  — `3 + 3 + 4 = 10` lanes (`60` bits). -/
def packZTuples128 (ts : Nat → ZTuple) : Swar128 :=
  let t0 := ts 0; let t1 := ts 1; let t2 := ts 2; let t3 := ts 3
  let t4 := ts 4; let t5 := ts 5; let t6 := ts 6; let t7 := ts 7
  ( pack10x6 t7.cHat t6.cHat t6.k0 t5.cHat t5.k1 t3.cHat t3.k2 t4.cHat t4.k0 t4.k1,
    pack10x6 t2.cHat t2.k0 t2.k2 t1.cHat t1.k1 t1.k2 t0.cHat t0.k0 t0.k1 t0.k2 )

/-- Unpack zero-set `m ∈ 0..7` from `(nfLo, nfHi) : Swar128` in `O(1)`. -/
def unpackZTuple128 (sw : Swar128) (m : Nat) : ZTuple :=
  let (lo, hi) := sw
  match m with
  | 0 => ⟨lane6 hi 6, lane6 hi 7, lane6 hi 8, lane6 hi 9⟩
  | 1 => ⟨lane6 hi 3, 0,          lane6 hi 4, lane6 hi 5⟩
  | 2 => ⟨lane6 hi 0, lane6 hi 1, 0,          lane6 hi 2⟩
  | 3 => ⟨lane6 lo 5, 0,          0,          lane6 lo 6⟩
  | 4 => ⟨lane6 lo 7, lane6 lo 8, lane6 lo 9, 0⟩
  | 5 => ⟨lane6 lo 3, 0,          lane6 lo 4, 0⟩
  | 6 => ⟨lane6 lo 1, lane6 lo 2, 0,          0⟩
  | _ => ⟨lane6 lo 0, 0,          0,          0⟩

/-- Compositional `O(1)` 128-bit SWAR operators directly on `Swar128`. -/
def swar128Zero : Swar128 := (0#64, 0#64)

def swar128Param (p : Nat) : Swar128 :=
  packZTuples128 (fun m => ztParam m p)

def swar128Succ (sw : Swar128) : Swar128 :=
  packZTuples128 (fun m => ztSucc (unpackZTuple128 sw m))

def swar128Max (a b : Swar128) : Swar128 :=
  packZTuples128 (fun m => ztMax (unpackZTuple128 a m) (unpackZTuple128 b m))

def swar128Imax (a b : Swar128) : Swar128 :=
  packZTuples128 (fun m => ztImax (unpackZTuple128 a m) (unpackZTuple128 b m))

/-- Compositional `O(1)` 128-bit SWAR universe-level normalizer. -/
def swar128OfLevel : Level → Swar128
  | .zero => swar128Zero
  | .succ l => swar128Succ (swar128OfLevel l)
  | .max a b => swar128Max (swar128OfLevel a) (swar128OfLevel b)
  | .imax a b => swar128Imax (swar128OfLevel a) (swar128OfLevel b)
  | .param p => swar128Param p

theorem unpack_packZTuples128_of_wf {ts : Nat → ZTuple}
    (hwf : ∀ m < 8, (ts m).WF m ∧ (ts m).cHat < 64) :
    ∀ m < 8, unpackZTuple128 (packZTuples128 ts) m = ts m := by
  have hb : ∀ m < 8, (ts m).cHat < 64 ∧ (ts m).k0 < 64 ∧ (ts m).k1 < 64 ∧ (ts m).k2 < 64 := by
    intro m hm
    obtain ⟨⟨h0, h1, h2, _, _, _⟩, hc⟩ := hwf m hm
    exact ⟨hc, by omega, by omega, by omega⟩
  have hLo := pack10x6_extract
    (ts 7).cHat (ts 6).cHat (ts 6).k0 (ts 5).cHat (ts 5).k1
    (ts 3).cHat (ts 3).k2 (ts 4).cHat (ts 4).k0 (ts 4).k1
    (hb 7 (by decide)).1 (hb 6 (by decide)).1 (hb 6 (by decide)).2.1
    (hb 5 (by decide)).1 (hb 5 (by decide)).2.2.1
    (hb 3 (by decide)).1 (hb 3 (by decide)).2.2.2
    (hb 4 (by decide)).1 (hb 4 (by decide)).2.1 (hb 4 (by decide)).2.2.1
  have hHi := pack10x6_extract
    (ts 2).cHat (ts 2).k0 (ts 2).k2 (ts 1).cHat (ts 1).k1 (ts 1).k2
    (ts 0).cHat (ts 0).k0 (ts 0).k1 (ts 0).k2
    (hb 2 (by decide)).1 (hb 2 (by decide)).2.1 (hb 2 (by decide)).2.2.2
    (hb 1 (by decide)).1 (hb 1 (by decide)).2.2.1 (hb 1 (by decide)).2.2.2
    (hb 0 (by decide)).1 (hb 0 (by decide)).2.1 (hb 0 (by decide)).2.2.1 (hb 0 (by decide)).2.2.2
  intro m hm
  have hwf_m := (hwf m hm).1
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · cases h0 : ts 0; simp_all [unpackZTuple128, packZTuples128]
  · have hk0 : (ts 1).k0 = 0 := hwf_m.2.2.2.1 (by decide)
    cases h1 : ts 1; simp_all [unpackZTuple128, packZTuples128]
  · have hk1 : (ts 2).k1 = 0 := hwf_m.2.2.2.2.1 (by decide)
    cases h2 : ts 2; simp_all [unpackZTuple128, packZTuples128]
  · have hk0 : (ts 3).k0 = 0 := hwf_m.2.2.2.1 (by decide)
    have hk1 : (ts 3).k1 = 0 := hwf_m.2.2.2.2.1 (by decide)
    cases h3 : ts 3; simp_all [unpackZTuple128, packZTuples128]
  · have hk2 : (ts 4).k2 = 0 := hwf_m.2.2.2.2.2 (by decide)
    cases h4 : ts 4; simp_all [unpackZTuple128, packZTuples128]
  · have hk0 : (ts 5).k0 = 0 := hwf_m.2.2.2.1 (by decide)
    have hk2 : (ts 5).k2 = 0 := hwf_m.2.2.2.2.2 (by decide)
    cases h5 : ts 5; simp_all [unpackZTuple128, packZTuples128]
  · have hk1 : (ts 6).k1 = 0 := hwf_m.2.2.2.2.1 (by decide)
    have hk2 : (ts 6).k2 = 0 := hwf_m.2.2.2.2.2 (by decide)
    cases h6 : ts 6; simp_all [unpackZTuple128, packZTuples128]
  · have hk0 : (ts 7).k0 = 0 := hwf_m.2.2.2.1 (by decide)
    have hk1 : (ts 7).k1 = 0 := hwf_m.2.2.2.2.1 (by decide)
    have hk2 : (ts 7).k2 = 0 := hwf_m.2.2.2.2.2 (by decide)
    cases h7 : ts 7; simp_all [unpackZTuple128, packZTuples128]
  · omega

private theorem packZTuples128_zero_eq :
    packZTuples128 (fun _ => ztZero) = swar128Zero := by
  decide

private theorem packZTuples128_congr8 {f g : Nat → ZTuple} (h : ∀ m < 8, f m = g m) :
    packZTuples128 f = packZTuples128 g := by
  unfold packZTuples128
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Compositional `swar128OfLevel l` agrees identically with `packZTuples128 (fun m => zTuple m l)`. -/
theorem swar128OfLevel_eq_pack (l : Level) (hp : l.paramsIn [0, 1, 2] = true)
    (hb : l.eval (fun _ => 1) < 64) :
    swar128OfLevel l = packZTuples128 (fun m => zTuple m l) := by
  induction l with
  | zero => exact packZTuples128_zero_eq.symm
  | param p => rfl
  | succ u ih =>
    have hpu : u.paramsIn [0, 1, 2] = true := by simpa [Level.paramsIn, Level.params] using hp
    have hbu : u.eval (fun _ => 1) < 64 := by simp [Level.eval] at hb; omega
    simp only [swar128OfLevel, ih hpu hbu, swar128Succ, zTuple]
    apply packZTuples128_congr8
    intro m hm
    rw [unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k u,
      Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k u hpu) hbu⟩) m hm]
  | max a b iha ihb =>
    obtain ⟨hpa, hpb⟩ := paramsIn_3_bin hp
    have hba : a.eval (fun _ => 1) < 64 := by simp [Level.eval] at hb; omega
    have hbb : b.eval (fun _ => 1) < 64 := by simp [Level.eval] at hb; omega
    simp only [swar128OfLevel, iha hpa hba, ihb hpb hbb, swar128Max, zTuple]
    apply packZTuples128_congr8
    intro m hm
    rw [unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k a,
          Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k a hpa) hba⟩) m hm,
        unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k b,
          Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k b hpb) hbb⟩) m hm]
  | imax a b iha ihb =>
    obtain ⟨hpa, hpb⟩ := paramsIn_3_bin hp
    by_cases hb0 : b.eval (fun _ => 1) = 0
    · have hbb : b.eval (fun _ => 1) < 64 := by omega
      simp only [swar128OfLevel, ihb hpb hbb, swar128Imax, zTuple]
      apply packZTuples128_congr8
      intro m hm
      rw [unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k b,
        Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k b hpb) hbb⟩) m hm]
      have hbc : (zTuple m b).cHat = 0 := by
        have hle := zTuple_cHat_le_eval_one m b hpb
        omega
      simp [ztImax, hbc]
    · have hba : a.eval (fun _ => 1) < 64 := by simp [Level.eval, hb0] at hb; omega
      have hbb : b.eval (fun _ => 1) < 64 := by simp [Level.eval, hb0] at hb; omega
      simp only [swar128OfLevel, iha hpa hba, ihb hpb hbb, swar128Imax, zTuple]
      apply packZTuples128_congr8
      intro m hm
      rw [unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k a,
            Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k a hpa) hba⟩) m hm,
          unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k b,
            Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k b hpb) hbb⟩) m hm]

/-- **Multiplier M4 — Theorem 5.2 (`level_equiv_iff_swar128_eq`):**
For all universe levels `l₁, l₂` over `k ≤ 3` universe parameters (`paramsIn [0, 1, 2]`) with
offset bound `< 64`, polymorphic semantic equivalence `Level.equiv l₁ l₂ = true` holds **if and
only if** their compositional 128-bit SWAR words `(nfLo, nfHi)` are equal (`2` 64-bit equality
checks, `0` `2^k` table blowup). -/
theorem level_equiv_iff_swar128_eq {l₁ l₂ : Level}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64) :
    Level.equiv l₁ l₂ = true ↔ swar128OfLevel l₁ = swar128OfLevel l₂ := by
  rw [Level.equiv_iff, swar128OfLevel_eq_pack l₁ hp₁ hb₁, swar128OfLevel_eq_pack l₂ hp₂ hb₂]
  constructor
  · intro hev
    apply packZTuples128_congr8
    intro m _
    apply zTuple_canonical (zTuple_wf m l₁) (zTuple_wf m l₂)
    intro τ
    rw [← zTuple_eval_eq m τ l₁ hp₁, ← zTuple_eval_eq m τ l₂ hp₂]
    exact hev (sigMask m τ)
  · intro hpack σ
    let m := maskOfAssign3 σ
    have hm : m < 8 := maskOfAssign3_lt σ
    have ht1 := unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k l₁,
      Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k l₁ hp₁) hb₁⟩) m hm
    have ht2 := unpack_packZTuples128_of_wf (fun k _ => ⟨zTuple_wf k l₂,
      Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one k l₂ hp₂) hb₂⟩) m hm
    have hzt : zTuple m l₁ = zTuple m l₂ := by
      rw [← ht1, hpack, ht2]
    have hcongr1 : l₁.eval σ = l₁.eval (sigMask m (fun q => σ q - 1)) := by
      apply Level.eval_congr
      intro p hp
      have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by
        have hmem := List.all_eq_true.1 hp₁ p hp
        simp at hmem; exact hmem
      exact (sigMask_reconstruct3 σ hp3).symm
    have hcongr2 : l₂.eval σ = l₂.eval (sigMask m (fun q => σ q - 1)) := by
      apply Level.eval_congr
      intro p hp
      have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by
        have hmem := List.all_eq_true.1 hp₂ p hp
        simp at hmem; exact hmem
      exact (sigMask_reconstruct3 σ hp3).symm
    rw [hcongr1, hcongr2, zTuple_eval_eq m _ l₁ hp₁, zTuple_eval_eq m _ l₂ hp₂, hzt]

/-- `SemDsl` 2-`requireEqW` 128-bit SWAR `Level.equiv` verifier (`ncarry = 2`:
`arg0 = nfLo₁`, `arg1 = nfHi₁`, `carry 0 = nfLo₂`, `carry 1 = nfHi₂`). -/
def zlLevelSwar128EqProg : SemM (W .u64) := do
  let lo1 ← arg0W
  let hi1 ← arg1W
  let lo2 ← carryInW 0
  let hi2 ← carryInW 1
  requireEqW lo1 lo2
  requireEqW hi1 hi2
  constW 1#64

def zlLevelSwar128EqSrc : SemSrc :=
  SemM.regionC 21 "level_swar128_eq" 1 2 zlLevelSwar128EqProg

theorem zlLevelSwar128Eq_eval_sound {l₁ l₂ : Level}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64)
    (fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlLevelSwar128EqSrc
      (swar128OfLevel l₁).1 (swar128OfLevel l₁).2 fuelIn
      [(swar128OfLevel l₂).1, (swar128OfLevel l₂).2] rs).status = 0#64) :
    Level.equiv l₁ l₂ = true := by
  have hpair : swar128OfLevel l₁ = swar128OfLevel l₂ := by
    have hwp := (SemM.evalSrcC_wp 21 "level_swar128_eq" 1 2 zlLevelSwar128EqProg
      (swar128OfLevel l₁).1 (swar128OfLevel l₁).2 fuelIn
      [(swar128OfLevel l₂).1, (swar128OfLevel l₂).2] rfl rs
      (fun _ _ => (swar128OfLevel l₁).1 = (swar128OfLevel l₂).1 ∧
                  (swar128OfLevel l₁).2 = (swar128OfLevel l₂).2)
      (fun V _ h0 h1 hc _ => by
        have hc0 : V 2 = (swar128OfLevel l₂).1 := hc 0 (by decide)
        have hc1 : V 3 = (swar128OfLevel l₂).2 := hc 1 (by decide)
        dsimp only [zlLevelSwar128EqProg]
        sem_vcgen
        exact ⟨by simp_all, by simp_all⟩) hok).2
    exact Prod.ext hwp.1 hwp.2
  exact (level_equiv_iff_swar128_eq hp₁ hp₂ hb₁ hb₂).2 hpair

/-! ## 3. Multiplier M1 — `InhabitedProp` Proof-Object Erasure, `PropEqMp`, & Negative Teeth -/

/-- **Judgmental `Prop`-Proof Erasure (`InhabitedProp`):**
Records that `P` is a well-typed proposition (`HasType T Γ P (.sort .zero)`) and is inhabited in
`(T, Γ)`, while keeping the proof witness inside `Prop` (`Nonempty`) so zero proof-term `Expr`
nodes need to be allocated or hashed in `exprCertArr`. -/
def InhabitedProp (T : TCtx) (Γ : LCtx) (P : Expr) : Prop :=
  HasType T Γ P (.sort .zero) ∧ Nonempty { pf : Expr // HasType T Γ pf P }

theorem bvarRange_abstractAt_le (x : Nat) :
    ∀ (e : Expr) (c : Nat), e.bvarRange ≤ c → (Expr.abstractAt x c e).bvarRange ≤ c + 1
  | .bvar i, c, h => by simp [Expr.abstractAt, Expr.bvarRange] at h ⊢; omega
  | .fvar y, c, _ => by
    simp only [Expr.abstractAt]
    split <;> simp [Expr.bvarRange]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.abstractAt, Expr.bvarRange]
  | .app f a, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp only [Expr.abstractAt, Expr.bvarRange, Nat.max_le]
    exact ⟨bvarRange_abstractAt_le x f c h.1, bvarRange_abstractAt_le x a c h.2⟩
  | .lam ty b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    have ht := bvarRange_abstractAt_le x ty c h.1
    have hb := bvarRange_abstractAt_le x b (c + 1) (by omega)
    simp only [Expr.abstractAt, Expr.bvarRange, Nat.max_le]
    exact ⟨ht, by omega⟩
  | .forallE ty b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    have ht := bvarRange_abstractAt_le x ty c h.1
    have hb := bvarRange_abstractAt_le x b (c + 1) (by omega)
    simp only [Expr.abstractAt, Expr.bvarRange, Nat.max_le]
    exact ⟨ht, by omega⟩
  | .letE ty v b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    have ht := bvarRange_abstractAt_le x ty c h.1.1
    have hv := bvarRange_abstractAt_le x v c h.1.2
    have hb := bvarRange_abstractAt_le x b (c + 1) (by omega)
    simp only [Expr.abstractAt, Expr.bvarRange, Nat.max_le]
    exact ⟨⟨ht, hv⟩, by omega⟩
  | .proj _ _ e, c, h => by
    simp only [Expr.bvarRange] at h
    simp only [Expr.abstractAt, Expr.bvarRange]
    exact bvarRange_abstractAt_le x e c h

theorem bvarRange_instAt_le (v : Expr) (hv : v.bvarRange = 0) :
    ∀ (e : Expr) (c : Nat), e.bvarRange ≤ c + 1 → (Expr.instAt c v e).bvarRange ≤ c
  | .bvar i, c, h => by
    simp only [Expr.bvarRange] at h
    simp only [Expr.instAt]
    split
    · simp only [Expr.bvarRange]; omega
    · split
      · rw [Expr.liftLoose_of_range_le v 0 c (by omega)]; omega
      · omega
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    simp [Expr.instAt, Expr.bvarRange]
  | .app f a, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp only [Expr.instAt, Expr.bvarRange, Nat.max_le]
    exact ⟨bvarRange_instAt_le v hv f c h.1, bvarRange_instAt_le v hv a c h.2⟩
  | .lam ty b, c, h | .forallE ty b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    have ht := bvarRange_instAt_le v hv ty c h.1
    have hb := bvarRange_instAt_le v hv b (c + 1) (by omega)
    simp only [Expr.instAt, Expr.bvarRange, Nat.max_le]
    exact ⟨ht, by omega⟩
  | .letE ty w b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    have ht := bvarRange_instAt_le v hv ty c h.1.1
    have hw := bvarRange_instAt_le v hv w c h.1.2
    have hb := bvarRange_instAt_le v hv b (c + 1) (by omega)
    simp only [Expr.instAt, Expr.bvarRange, Nat.max_le]
    exact ⟨⟨ht, hw⟩, by omega⟩
  | .proj _ _ e, c, h => by
    simp only [Expr.bvarRange] at h
    simp only [Expr.instAt, Expr.bvarRange]
    exact bvarRange_instAt_le v hv e c h

theorem inst1_closed {v b : Expr} (hv : v.bvarRange = 0) (hb : b.bvarRange ≤ 1) :
    (Expr.inst1 b v).bvarRange = 0 := Nat.le_zero.1 (bvarRange_instAt_le v hv b 0 hb)

theorem bvarRange_instLevels (ps : List Nat) (us : List Level) :
    ∀ e : Expr, (e.instLevels ps us).bvarRange = e.bvarRange
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp [Expr.instLevels, Expr.bvarRange, bvarRange_instLevels ps us f, bvarRange_instLevels ps us a]
  | .lam t b | .forallE t b => by
    simp [Expr.instLevels, Expr.bvarRange, bvarRange_instLevels ps us t, bvarRange_instLevels ps us b]
  | .letE t v b => by
    simp [Expr.instLevels, Expr.bvarRange, bvarRange_instLevels ps us t, bvarRange_instLevels ps us v,
      bvarRange_instLevels ps us b]
  | .proj _ _ e => by simp [Expr.instLevels, Expr.bvarRange, bvarRange_instLevels ps us e]

theorem bvarRange_mkApps_zero : ∀ (as : List Expr) (f : Expr),
    (Expr.mkApps f as).bvarRange = 0 ↔ f.bvarRange = 0 ∧ ∀ a ∈ as, a.bvarRange = 0
  | [], f => by simp [Expr.mkApps]
  | a :: as, f => by
    simp only [Expr.mkApps, bvarRange_mkApps_zero as (.app f a), Expr.bvarRange, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h, has⟩; exact ⟨by omega, by omega, has⟩
    · rintro ⟨hf, ha, has⟩; exact ⟨by omega, has⟩

theorem instPis_closed : ∀ (as : List Expr) (t r : Expr), instPis as t = some r →
    (∀ a ∈ as, a.bvarRange = 0) → t.bvarRange = 0 → r.bvarRange = 0
  | [], t, r, h, _, ht => by simp only [instPis, Option.some.injEq] at h; exact h ▸ ht
  | a :: as, t, r, h, has, ht => by
    cases t with
    | forallE A b =>
      simp only [Expr.bvarRange] at ht
      have ha := has a List.mem_cons_self
      have hb := inst1_closed (v := a) (b := b) ha (by omega)
      exact instPis_closed as _ r h (fun x hx => has x (List.mem_cons_of_mem _ hx)) (by omega)
    | _ => simp [instPis] at h

theorem projWalk_closed (s : Nat) (e : Expr) (mp : Bool) (fp : List Bool) (he : e.bvarRange = 0) :
    ∀ (i j : Nat) (t F : Expr), projWalk s e mp fp i j t = some F → t.bvarRange = 0 → F.bvarRange = 0
  | 0, j, t, F, h, ht => by
    cases t with
    | forallE A b =>
      simp only [projWalk] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h
        simp only [Expr.bvarRange] at ht
        subst h; omega
    | _ => simp [projWalk] at h
  | i + 1, j, t, F, h, ht => by
    cases t with
    | forallE A b =>
      simp only [projWalk] at h
      split at h
      · contradiction
      · simp only [Expr.bvarRange] at ht
        have hb := inst1_closed (v := (.proj s j e)) (b := b) (by simpa [Expr.bvarRange] using he) (by omega)
        exact projWalk_closed s e mp fp he i (j + 1) _ F h (by omega)
    | _ => simp [projWalk] at h

/-- No term an environment entry holds has a loose bound variable. -/
def constClosed (ci : ConstInfo) : Bool :=
  ci.type.bvarRange == 0 && match ci.kind with
    | .defn v | .thm v => v.bvarRange == 0
    | .recursor ri => ri.rules.all (fun r => r.rhs.bvarRange == 0)
    | .induct _ | .ctor .. => true

/-- Every entry of `env` is closed. `δ` and `ι` bring these terms into a judgement as they stand,
so a judgement over an environment that is not closed may have an open side. -/
def envClosed (env : Env) : Bool := env.consts.all constClosed

/-- Types and `let` values of a local context have no loose bound variable. -/
def LCtxClosed (Γ : LCtx) : Prop :=
  ∀ d ∈ Γ, d.ty.bvarRange = 0 ∧ ∀ x ty v, d = .ldecl x ty v → v.bvarRange = 0

theorem LCtxClosed.nil : LCtxClosed [] := fun _ h => nomatch h

theorem LCtxClosed.cdecl {Γ : LCtx} {x : Nat} {A : Expr} (h : LCtxClosed Γ) (hA : A.bvarRange = 0) :
    LCtxClosed (.cdecl x A :: Γ) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact ⟨hA, fun _ _ _ he => nomatch he⟩
  · exact h d hd

theorem LCtxClosed.ldecl {Γ : LCtx} {x : Nat} {A v : Expr} (h : LCtxClosed Γ) (hA : A.bvarRange = 0)
    (hv : v.bvarRange = 0) : LCtxClosed (.ldecl x A v :: Γ) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact ⟨hA, fun _ _ _ he => by cases he; exact hv⟩
  · exact h d hd

private theorem find_constClosed {env : Env} (hE : envClosed env = true) {c : Nat} {ci : ConstInfo}
    (h : env.find? c = some ci) : constClosed ci = true :=
  List.all_eq_true.1 hE ci (List.mem_of_find?_eq_some h)

private theorem find_type_closed {env : Env} (hE : envClosed env = true) {c : Nat} {ci : ConstInfo}
    (h : env.find? c = some ci) : ci.type.bvarRange = 0 := by
  have := find_constClosed hE h
  simp only [constClosed, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

private theorem defnVal_closed {env : Env} (hE : envClosed env = true) {c : Nat} {lps : List Nat}
    {v : Expr} (h : env.defnVal? c = some (lps, v)) : v.bvarRange = 0 := by
  unfold Env.defnVal? at h
  split at h
  · rename_i hf
    have := find_constClosed hE hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp only [constClosed, Bool.and_eq_true, beq_iff_eq] at this
    exact h.2 ▸ this.2
  · contradiction

private theorem rule_closed {env : Env} (hE : envClosed env = true) {r k : Nat} {lps : List Nat}
    {ri : RecInfo} {rule : RecRule} (h : env.recInfo? r = some (lps, ri))
    (hr : List.find? (fun rr => rr.ctor == k) ri.rules = some rule) : rule.rhs.bvarRange = 0 := by
  unfold Env.recInfo? at h
  split at h
  · rename_i hf
    have := find_constClosed hE hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp only [constClosed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact this.2 rule (h.2 ▸ List.mem_of_find?_eq_some hr)
  · contradiction

theorem projType_closed {env : Env} (hE : envClosed env = true) {s i : Nat} {us : List Level}
    {params : List Expr} {e F : Expr} (h : projType env s us params e i = some F)
    (hp : ∀ a ∈ params, a.bvarRange = 0) (he : e.bvarRange = 0) : F.bvarRange = 0 := by
  unfold projType at h
  split at h
  · split at h
    · rename_i ci hf
      split at h
      · split at h
        · rename_i t ht
          have h0 := instPis_closed _ _ _ ht hp
            (by rw [bvarRange_instLevels]; exact find_type_closed hE hf)
          exact projWalk_closed _ _ _ _ he _ _ _ _ h h0
        · contradiction
      · contradiction
    · contradiction
  · contradiction

mutual
/-- Over a closed environment and context, both sides and the type of a derivable equation have
no loose bound variable. -/
theorem defEq_closed {T : TCtx} (hE : envClosed T.env = true) :
    ∀ {Γ : LCtx} {a b A : Expr}, LCtxClosed Γ → DefEq T Γ a b A →
      a.bvarRange = 0 ∧ b.bvarRange = 0 ∧ A.bvarRange = 0
  | _, _, _, _, hΓ, .refl h => by
    have := hasType_closed hE hΓ h; exact ⟨this.1, this⟩
  | _, _, _, _, hΓ, .symm h => by
    have := defEq_closed hE hΓ h; exact ⟨this.2.1, this.1, this.2.2⟩
  | _, _, _, _, hΓ, .trans h₁ h₂ =>
    ⟨(defEq_closed hE hΓ h₁).1, (defEq_closed hE hΓ h₂).2⟩
  | _, _, _, _, hΓ, .convType h hA =>
    have h1 := defEq_closed hE hΓ h
    ⟨h1.1, h1.2.1, (defEq_closed hE hΓ hA).2.1⟩
  | _, _, _, _, hΓ, .beta (A := A) (b := b) (a := a) (B := B) hf ha => by
    have h1 := hasType_closed hE hΓ hf
    have h2 := hasType_closed hE hΓ ha
    simp only [Expr.bvarRange] at h1
    have hb := inst1_closed (v := a) (b := b) h2.1 (by omega)
    have hB := inst1_closed (v := a) (b := B) h2.1 (by omega)
    refine ⟨?_, by omega, by omega⟩
    simp only [Expr.bvarRange]; omega
  | _, _, _, _, hΓ, .delta hv _ h =>
    ⟨rfl, by rw [bvarRange_instLevels]; exact defnVal_closed hE hv, (hasType_closed hE hΓ h).2⟩
  | _, _, _, _, hΓ, .zetaLet (v := v) (b := b) h => by
    have h1 := hasType_closed hE hΓ h
    have h2 := h1.1
    simp only [Expr.bvarRange] at h2
    have hb := inst1_closed (v := v) (b := b) (by omega) (by omega)
    exact ⟨h1.1, by omega, h1.2⟩
  | _, _, _, _, hΓ, .zetaFVar hx => by
    have h1 := hΓ _ (List.mem_of_find?_eq_some hx)
    exact ⟨rfl, h1.2 _ _ _ rfl, h1.1⟩
  | _, _, _, _, hΓ, .iota (extra := extra) hr hrule _ _ _ h => by
    have h1 := hasType_closed hE hΓ h
    refine ⟨h1.1, ?_, h1.2⟩
    have h2 := (bvarRange_mkApps_zero _ _).1 h1.1
    refine (bvarRange_mkApps_zero _ _).2
      ⟨by rw [bvarRange_instLevels]; exact rule_closed hE hr hrule, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at h2 hx
    rcases hx with (hx | hx) | hx
    · exact h2.2 x (.inl (.inl (List.mem_of_mem_take hx)))
    · exact ((bvarRange_mkApps_zero _ _).1 (h2.2 _ (.inl (.inr rfl)))).2 x (List.mem_of_mem_drop hx)
    · exact h2.2 x (.inr hx)
  | _, _, _, _, hΓ, .projStruct _ hf h => by
    have h1 := hasType_closed hE hΓ h
    have h2 := h1.1
    simp only [Expr.bvarRange] at h2
    exact ⟨h1.1, ((bvarRange_mkApps_zero _ _).1 h2).2 _ (List.mem_of_getElem? hf), h1.2⟩
  | _, _, _, _, hΓ, .natLitSucc _ h | _, _, _, _, hΓ, .natLitZero _ h
  | _, _, _, _, hΓ, .sortEq _ _ h | _, _, _, _, hΓ, .constLevels _ _ h =>
    ⟨rfl, rfl, (hasType_closed hE hΓ h).2⟩
  | _, _, _, _, hΓ, .congApp (a := a) (B := B) hf ha => by
    have h1 := defEq_closed hE hΓ hf
    have h2 := defEq_closed hE hΓ ha
    simp only [Expr.bvarRange] at h1 ⊢
    have hB := inst1_closed (v := a) (b := B) h2.1 (by omega)
    omega
  | _, _, _, _, hΓ, .congLam (x := x) (b := b) (b' := b') (B := B) _ hA hb => by
    have h1 := defEq_closed hE hΓ hA
    have h2 := defEq_closed hE (hΓ.cdecl h1.1) hb
    have e1 := bvarRange_abstractAt_le x b 0 (by omega)
    have e2 := bvarRange_abstractAt_le x b' 0 (by omega)
    have e3 := bvarRange_abstractAt_le x B 0 (by omega)
    simp only [Expr.bvarRange]; omega
  | _, _, _, _, hΓ, .congForall (x := x) (b := b) (b' := b') _ hA hb => by
    have h1 := defEq_closed hE hΓ hA
    have h2 := defEq_closed hE (hΓ.cdecl h1.1) hb
    have e1 := bvarRange_abstractAt_le x b 0 (by omega)
    have e2 := bvarRange_abstractAt_le x b' 0 (by omega)
    simp only [Expr.bvarRange, and_true]; omega
  | _, _, _, _, hΓ, .congProj he hF => by
    have h1 := defEq_closed hE hΓ he
    exact ⟨h1.1, h1.2.1, projType_closed hE hF ((bvarRange_mkApps_zero _ _).1 h1.2.2).2 h1.1⟩
  | _, _, _, _, hΓ, .etaLam (f := f) hf => by
    have h1 := hasType_closed hE hΓ hf
    refine ⟨?_, h1.1, h1.2⟩
    have h2 := h1.2
    simp only [Expr.bvarRange] at h2 ⊢
    rw [Expr.liftLoose_of_range_le f 0 1 (by omega)]
    omega
  | _, _, _, _, hΓ, .proofIrrel _ hp hq =>
    ⟨(hasType_closed hE hΓ hp).1, hasType_closed hE hΓ hq⟩

/-- Over a closed environment and context, a typed term and its type have no loose bound
variable. -/
theorem hasType_closed {T : TCtx} (hE : envClosed T.env = true) :
    ∀ {Γ : LCtx} {e A : Expr}, LCtxClosed Γ → HasType T Γ e A → e.bvarRange = 0 ∧ A.bvarRange = 0
  | _, _, _, hΓ, .fvar hx => ⟨rfl, (hΓ _ (List.mem_of_find?_eq_some hx)).1⟩
  | _, _, _, _, .sort _ | _, _, _, _, .lit _ => ⟨rfl, rfl⟩
  | _, _, _, _, .const hc _ _ => ⟨rfl, by rw [bvarRange_instLevels]; exact find_type_closed hE hc⟩
  | _, _, _, hΓ, .app (a := a) (B := B) hf ha => by
    have h1 := hasType_closed hE hΓ hf
    have h2 := hasType_closed hE hΓ ha
    simp only [Expr.bvarRange] at h1 ⊢
    have hB := inst1_closed (v := a) (b := B) h2.1 (by omega)
    omega
  | _, _, _, hΓ, .lam (x := x) (b := b) (B := B) _ hA hb => by
    have h1 := hasType_closed hE hΓ hA
    have h2 := hasType_closed hE (hΓ.cdecl h1.1) hb
    have e1 := bvarRange_abstractAt_le x b 0 (by omega)
    have e2 := bvarRange_abstractAt_le x B 0 (by omega)
    simp only [Expr.bvarRange]; omega
  | _, _, _, hΓ, .forallE (x := x) (B := B) _ hA hB => by
    have h1 := hasType_closed hE hΓ hA
    have h2 := hasType_closed hE (hΓ.cdecl h1.1) hB
    have e1 := bvarRange_abstractAt_le x B 0 (by omega)
    simp only [Expr.bvarRange, and_true]; omega
  | _, _, _, hΓ, .letE (x := x) (v := v) (b := b) (B := B) _ hA hv hb => by
    have h1 := hasType_closed hE hΓ hA
    have h2 := hasType_closed hE hΓ hv
    have h3 := hasType_closed hE (hΓ.ldecl h1.1 h2.1) hb
    have e1 := bvarRange_abstractAt_le x b 0 (by omega)
    have e2 := bvarRange_abstractAt_le x B 0 (by omega)
    have e3 := inst1_closed (v := v) (b := (Expr.abstractAt x 0 B)) h2.1 (by omega)
    simp only [Expr.bvarRange]; omega
  | _, _, _, hΓ, .proj he hF => by
    have h1 := hasType_closed hE hΓ he
    exact ⟨h1.1, projType_closed hE hF ((bvarRange_mkApps_zero _ _).1 h1.2).2 h1.1⟩
  | _, _, _, hΓ, .conv he hA => ⟨(hasType_closed hE hΓ he).1, (defEq_closed hE hΓ hA).2.1⟩
  | _, _, _, hΓ, .ofDefEq h => (defEq_closed hE hΓ h).2
end

/-- The fixture environment is closed. -/
theorem teethE_closed : envClosed PanZk.ZkLean.Teeth.E = true := by decide +kernel

theorem inst1_of_bvarRange_zero {e : Expr} (h : e.bvarRange = 0) (v : Expr) :
    Expr.inst1 e v = e :=
  Expr.instAt_of_range_le e 0 v (by omega)

/-- **Erased Modus Ponens (`inhabited_mp`):**
Discharges `InhabitedProp T Γ Q` from `InhabitedProp T Γ (.forallE P Q)` and `InhabitedProp T Γ P`
with zero proof-term AST construction in `exprCertArr`. `Q` has no loose bound variable (as every
proposition over a closed environment has none, `hasType_closed`), so the application's type
`Q[p]` is `Q`. -/
theorem inhabited_mp {T : TCtx} {Γ : LCtx} {P Q : Expr}
    (himp : InhabitedProp T Γ (.forallE P Q))
    (hp   : InhabitedProp T Γ P)
    (hQ   : HasType T Γ Q (.sort .zero))
    (hQ0  : Q.bvarRange = 0) :
    InhabitedProp T Γ Q := by
  rcases himp with ⟨_, ⟨⟨f, hf⟩⟩⟩
  rcases hp with ⟨_, ⟨⟨p, hp'⟩⟩⟩
  refine ⟨hQ, ⟨⟨.app f p, ?_⟩⟩⟩
  have happ := HasType.app hf hp'
  rwa [inst1_of_bvarRange_zero hQ0 p] at happ

/-- **Erased Universal / Implication Introduction (`inhabited_forall_intro`):**
Closes a local assumption `(x : A)` (`A : Sort u` for arbitrary `u`, data or `Prop`!) into
`InhabitedProp T Γ (.forallE A (Expr.abstractAt x 0 B))` using impredicativity of `Prop`
(`imax u 0 ≡ 0`). -/
theorem inhabited_forall_intro {T : TCtx} {Γ : LCtx} {x : Nat} {A B : Expr} {u : Level}
    (hfresh : Γ.fresh x = true)
    (hA     : HasType T Γ A (.sort u))
    (hu     : u.paramsIn T.lps = true)
    (hB     : InhabitedProp T (.cdecl x A :: Γ) B) :
    InhabitedProp T Γ (.forallE A (Expr.abstractAt x 0 B)) := by
  rcases hB with ⟨hBsort, ⟨⟨pf, hpf⟩⟩⟩
  have hPiSort : HasType T Γ (.forallE A (Expr.abstractAt x 0 B)) (.sort .zero) :=
    HasType.conv (HasType.forallE hfresh hA hBsort)
      (DefEq.sortEq (Level.imax_zero u) rfl (.sort (by simpa [Level.paramsIn, Level.params] using hu)))
  exact ⟨hPiSort, ⟨⟨.lam A (Expr.abstractAt x 0 pf), HasType.lam hfresh hA hpf⟩⟩⟩

/-- Data/type prefix telescope instantiation (`a₁ : A₁, …, aₖ : Aₖ`) where arguments may be
inspected by dependent types (`Expr.inst1 B a`). -/
inductive InstDataPrefix (T : TCtx) (Γ : LCtx) : Expr → List Expr → Expr → Prop where
  | nil {ty : Expr} : InstDataPrefix T Γ ty [] ty
  | cons {ty A B a : Expr} {as : List Expr} {outTy : Expr} {u : Level} :
      DefEq T Γ ty (.forallE A B) (.sort u) →
      HasType T Γ a A →
      InstDataPrefix T Γ (Expr.inst1 B a) as outTy →
      InstDataPrefix T Γ ty (a :: as) outTy

/-- Pure `Prop`-hypothesis discharge chain (`P₁ → … → Pₘ → Q`): each hypothesis `Pⱼ` is supplied
purely as an `InhabitedProp` handle with **zero** proof-object AST! -/
inductive DischargePropChain (T : TCtx) (Γ : LCtx) : Expr → List Expr → Expr → Prop where
  | nil {ty Q : Expr} {u : Level} :
      DefEq T Γ ty Q (.sort u) →
      HasType T Γ Q (.sort .zero) →
      DischargePropChain T Γ ty [] Q
  | cons {ty P R : Expr} {Ps : List Expr} {Q : Expr} {u : Level} :
      DefEq T Γ ty (.forallE P R) (.sort u) →
      R.bvarRange = 0 →
      InhabitedProp T Γ P →
      DischargePropChain T Γ R Ps Q →
      DischargePropChain T Γ ty (P :: Ps) Q

theorem instDataPrefix_sound {T : TCtx} {Γ : LCtx} {f ty outTy : Expr} {args : List Expr}
    (hf : HasType T Γ f ty) (htel : InstDataPrefix T Γ ty args outTy) :
    HasType T Γ (Expr.mkApps f args) outTy := by
  induction htel generalizing f with
  | nil => exact hf
  | cons hconv ha _ ih =>
    exact ih (HasType.app (HasType.conv hf hconv) ha)

theorem dischargePropChain_sound {T : TCtx} {Γ : LCtx} {ty Q : Expr} {hyps : List Expr}
    (hex : Nonempty { pf : Expr // HasType T Γ pf ty })
    (hchain : DischargePropChain T Γ ty hyps Q) :
    InhabitedProp T Γ Q := by
  induction hchain with
  | nil hconv hQ =>
    rcases hex with ⟨⟨pf, hpf⟩⟩
    exact ⟨hQ, ⟨⟨pf, HasType.conv hpf hconv⟩⟩⟩
  | cons hconv hRclosed hP _ ih =>
    rcases hex with ⟨⟨f, hf⟩⟩
    rcases hP with ⟨_, ⟨⟨p, hp⟩⟩⟩
    have happ := HasType.app (HasType.conv hf hconv) hp
    rw [inst1_of_bvarRange_zero hRclosed p] at happ
    exact ih ⟨⟨.app f p, happ⟩⟩

/-- **Telescopic Citation with Erased `Prop` Premises (`inhabited_cite_telescope`):**
Instantiates a constant `c.{us}` across data/type prefix `dataArgs = [a₁, …, aₖ]` while keeping
all `Prop` hypotheses `propHyps = [P₁, …, Pₘ]` purely as `InhabitedProp` handles with zero
proof-term AST allocation! -/
theorem inhabited_cite_telescope {T : TCtx} {Γ : LCtx} {c : Nat} {us : List Level}
    {ci : ConstInfo} {dataArgs propHyps : List Expr} {tyAfterData Q : Expr}
    (hfind : T.env.find? c = some ci)
    (hlen  : us.length = ci.lparams.length)
    (hpar  : us.all (Level.paramsIn T.lps) = true)
    (hdata : InstDataPrefix T Γ (ci.type.instLevels ci.lparams us) dataArgs tyAfterData)
    (hprop : DischargePropChain T Γ tyAfterData propHyps Q) :
    InhabitedProp T Γ Q := by
  have hc : HasType T Γ (.const c us) (ci.type.instLevels ci.lparams us) :=
    HasType.const hfind hlen hpar
  have hprefix : HasType T Γ (Expr.mkApps (.const c us) dataArgs) tyAfterData :=
    instDataPrefix_sound hc hdata
  exact dischargePropChain_sound ⟨⟨Expr.mkApps (.const c us) dataArgs, hprefix⟩⟩ hprop

/-! ### `inhabited_prop_eq_mp` & `simp`/`rw` Cast-Chain Collapse -/

/-- `Eq.{u} α a b` expression helper. -/
def mkEqApp (eqId : Nat) (u : Level) (α a b : Expr) : Expr :=
  Expr.mkApps (.const eqId [u]) [α, a, b]

/-- `Eq.{1} Prop P Q` propositional equality expression. -/
def mkEqProp (eqId : Nat) (P Q : Expr) : Expr :=
  mkEqApp eqId (.succ .zero) (.sort .zero) P Q

/-- Canonical kernel type of `Eq.rec.{uMotive, uEq}` as synthesized by `PanZk.ZkLean.synthBlock`. -/
def stdEqRecInstType (eqId eqReflId : Nat) (uMotive uEq : Level) : Expr :=
  .forallE (.sort uEq)
    (.forallE (.bvar 0)
      (.forallE
        (.forallE (.bvar 1)
          (.forallE (Expr.mkApps (.const eqId [uEq]) [.bvar 2, .bvar 1, .bvar 0])
            (.sort uMotive)))
        (.forallE
          (.app (.app (.bvar 0) (.bvar 1))
            (Expr.mkApps (.const eqReflId [uEq]) [.bvar 2, .bvar 1]))
          (.forallE (.bvar 3)
            (.forallE (Expr.mkApps (.const eqId [uEq]) [.bvar 4, .bvar 3, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

/-- Type of `Eq.refl.{1}`: `∀ (α : Type) (a : α), Eq.{1} α a a`. -/
def stdEqReflType (eqId : Nat) : Expr :=
  .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
    (Expr.mkApps (.const eqId [.succ .zero]) [.bvar 1, .bvar 0, .bvar 0]))

/-- Environment `env` contains Lean's standard `Eq`, `Eq.refl` and `Eq.rec` typing declarations
(verified against `synthBlock` on `PanZk.ZkLean.Teeth.E` in `teethE_hasStdEq`). -/
def HasStdEq (env : Env) (eqId eqReflId eqRecId : Nat) : Prop :=
  (∃ eEq, env.find? eqId = some eEq ∧
    eEq.lparams.length = 1 ∧
    eEq.type.instLevels eEq.lparams [.succ .zero] =
      .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) ∧
  (∃ eRefl, env.find? eqReflId = some eRefl ∧
    eRefl.lparams.length = 1 ∧
    eRefl.type.instLevels eRefl.lparams [.succ .zero] = stdEqReflType eqId) ∧
  (∃ eRec, env.find? eqRecId = some eRec ∧
    eRec.lparams.length = 2 ∧
    eRec.type.instLevels eRec.lparams [.zero, .succ .zero] =
      stdEqRecInstType eqId eqReflId .zero (.succ .zero))

def checkStdEqB (env : Env) (eqId eqReflId eqRecId : Nat) : Bool :=
  match env.find? eqId, env.find? eqReflId, env.find? eqRecId with
  | some eEq, some eRefl, some eRec =>
    (eEq.lparams.length == 1) &&
    (eEq.type.instLevels eEq.lparams [.succ .zero] ==
      .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) &&
    ((eRefl.lparams.length == 1) &&
      (eRefl.type.instLevels eRefl.lparams [.succ .zero] == stdEqReflType eqId)) &&
    (eRec.lparams.length == 2) &&
    (eRec.type.instLevels eRec.lparams [.zero, .succ .zero] ==
      stdEqRecInstType eqId eqReflId .zero (.succ .zero))
  | _, _, _ => false

theorem hasStdEq_of_checkStdEqB {env : Env} {eqId eqReflId eqRecId : Nat}
    (h : checkStdEqB env eqId eqReflId eqRecId = true) :
    HasStdEq env eqId eqReflId eqRecId := by
  unfold checkStdEqB at h
  split at h
  · rename_i eEq eRefl eRec h1 h2 h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨⟨eEq, h1, h.1.1.1.1, h.1.1.1.2⟩, ⟨eRefl, h2, h.1.1.2.1, h.1.1.2.2⟩, ⟨eRec, h3, h.1.2, h.2⟩⟩
  · contradiction

theorem teethE_hasStdEq : HasStdEq PanZk.ZkLean.Teeth.E 10 11 12 :=
  hasStdEq_of_checkStdEqB (by decide +kernel)

private theorem foldl_freshId_ge :
    ∀ (Γ : LCtx) (acc : Nat),
      acc ≤ Γ.foldl (fun m d => Max.max m (d.id + 1)) acc ∧
      ∀ d ∈ Γ, d.id < Γ.foldl (fun m d => Max.max m (d.id + 1)) acc
  | [], acc => ⟨Nat.le_refl acc, fun _ h => by simp at h⟩
  | d :: Γ, acc => by
    simp only [List.foldl_cons]
    obtain ⟨hle, hmem⟩ := foldl_freshId_ge Γ (Max.max acc (d.id + 1))
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · exact hmem x hx'

theorem fresh_freshId_add (Γ : LCtx) (k : Nat) :
    Γ.fresh (Prover.freshId Γ + k) = true := by
  unfold LCtx.fresh Prover.freshId
  rw [List.all_eq_true]
  intro d hd
  have hlt := (foldl_freshId_ge Γ 0).2 d hd
  simp only [bne_iff_ne]
  omega

theorem hasType_congr_type {T : TCtx} {Γ : LCtx} {e A B : Expr}
    (h : HasType T Γ e A) (heq : A = B) : HasType T Γ e B :=
  heq ▸ h

theorem liftLoose_zero : ∀ (u : Expr) (c : Nat), Expr.liftLoose c 0 u = u
  | .bvar i, c => by simp only [Expr.liftLoose, Nat.add_zero]; split <;> rfl
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by simp [Expr.liftLoose, liftLoose_zero f c, liftLoose_zero a c]
  | .lam t b, c => by simp [Expr.liftLoose, liftLoose_zero t c, liftLoose_zero b (c + 1)]
  | .forallE t b, c => by simp [Expr.liftLoose, liftLoose_zero t c, liftLoose_zero b (c + 1)]
  | .letE t v b, c => by
    simp [Expr.liftLoose, liftLoose_zero t c, liftLoose_zero v c, liftLoose_zero b (c + 1)]
  | .proj _ _ e, c => by simp [Expr.liftLoose, liftLoose_zero e c]

/-- **Motive-Free Propositional Transport (`inhabited_prop_eq_mp`):**
Transports `InhabitedProp T Γ P` across `InhabitedProp T Γ (Eq.{1} Prop P Q)` directly into
`InhabitedProp T Γ Q` using `Eq.rec.{0, 1}` with motive `fun (b : Prop) (_ : Eq.{1} Prop P b) => b`,
collapsing `k`-step `simp`/`rw` cast chains from `18k` motive+application rows to `k + 1` rows! -/
theorem inhabited_prop_eq_mp {T : TCtx} {Γ : LCtx} {eqId eqReflId eqRecId : Nat} {P Q : Expr}
    (hEqEnv : HasStdEq T.env eqId eqReflId eqRecId)
    (hP0    : P.bvarRange = 0)
    (hQ     : HasType T Γ Q (.sort .zero))
    (hQ0    : Q.bvarRange = 0)
    (heq    : InhabitedProp T Γ (mkEqProp eqId P Q))
    (hp     : InhabitedProp T Γ P) :
    InhabitedProp T Γ Q := by
  obtain ⟨⟨eEq, hFindEq, hEqLen, hEqTy⟩, ⟨eRefl, hFindRefl, hReflLen, hReflTy⟩, ⟨eRec, hFindRec, hRecLen, hRecTy⟩⟩ := hEqEnv
  rcases hp with ⟨hP, ⟨⟨pfP, hpfP⟩⟩⟩
  rcases heq with ⟨_, ⟨⟨pfEq, hpfEq⟩⟩⟩
  let base := Prover.freshId Γ
  let xP := base
  let xB := base + 1
  let xH := base + 2
  have hfP : Γ.fresh xP = true := fresh_freshId_add Γ 0
  let Γ₁ : LCtx := .cdecl xP (.sort .zero) :: Γ
  have hfB : Γ₁.fresh xB = true := by
    simp only [Γ₁, LCtx.fresh, List.all_cons, Bool.and_eq_true, bne_iff_ne, LDecl.id]
    exact ⟨by omega, fresh_freshId_add Γ 1⟩
  let Γ₂ : LCtx := .cdecl xB (.sort .zero) :: Γ₁
  have hfH : Γ₂.fresh xH = true := by
    simp only [Γ₂, Γ₁, LCtx.fresh, List.all_cons, Bool.and_eq_true, bne_iff_ne, LDecl.id]
    exact ⟨by omega, by omega, fresh_freshId_add Γ 2⟩
  have hSort0 : ∀ Δ : LCtx, HasType T Δ (.sort .zero) (.sort (.succ .zero)) :=
    fun _ => HasType.sort rfl
  have hEqConst : ∀ Δ : LCtx,
      HasType T Δ (.const eqId [.succ .zero])
        (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    intro Δ
    have hc := HasType.const (T := T) (Γ := Δ) (us := [.succ .zero]) hFindEq
      (by simp [hEqLen]) (by rfl)
    rwa [hEqTy] at hc
  have hFind_xP_2 : Γ₂.find? xP = some (.cdecl xP (.sort .zero)) := by
    have hne : (xB == xP) = false := beq_eq_false_iff_ne.2 (by omega)
    simp [Γ₂, Γ₁, LCtx.find?, LDecl.id, hne]
  have hFind_xB_2 : Γ₂.find? xB = some (.cdecl xB (.sort .zero)) := by
    simp [Γ₂, LCtx.find?, LDecl.id]
  have hDomH_sort : HasType T Γ₂ (mkEqProp eqId (.fvar xP) (.fvar xB)) (.sort .zero) := by
    have h1 := HasType.app (hEqConst Γ₂) (hSort0 Γ₂)
    have h1' : HasType T Γ₂ (.app (.const eqId [.succ .zero]) (.sort .zero))
        (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
      hasType_congr_type h1 rfl
    have h2 := HasType.app h1' (HasType.fvar hFind_xP_2)
    have h2' : HasType T Γ₂ (.app (.app (.const eqId [.succ .zero]) (.sort .zero)) (.fvar xP))
        (.forallE (.sort .zero) (.sort .zero)) :=
      hasType_congr_type h2 rfl
    exact hasType_congr_type (HasType.app h2' (HasType.fvar hFind_xB_2)) rfl
  let Γ₃ : LCtx := .cdecl xH (mkEqProp eqId (.fvar xP) (.fvar xB)) :: Γ₂
  have hFind_xB_3 : Γ₃.find? xB = some (.cdecl xB (.sort .zero)) := by
    have hne : (xH == xB) = false := beq_eq_false_iff_ne.2 (by omega)
    simp [Γ₃, Γ₂, LCtx.find?, LDecl.id, hne]
  have hInnerLam := HasType.lam hfH hDomH_sort (HasType.fvar hFind_xB_3)
  have hMotiveInΓ₁ := HasType.lam hfB (hSort0 Γ₁) hInnerLam
  have hMotiveFn := HasType.lam hfP (hSort0 Γ) hMotiveInΓ₁
  have hNePB : xP ≠ xB := by omega
  have hNeBH : xB ≠ xH := by omega
  let motiveFnExpr : Expr :=
    .lam (.sort .zero)
      (.lam (.sort .zero)
        (.lam (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, .bvar 1, .bvar 0])
          (.bvar 1)))
  let motiveFnTy : Expr :=
    .forallE (.sort .zero)
      (.forallE (.sort .zero)
        (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, .bvar 1, .bvar 0])
          (.sort .zero)))
  have hSubjEq :
      Expr.lam (.sort .zero)
        (Expr.abstractAt xP 0
          (.lam (.sort .zero)
            (Expr.abstractAt xB 0
              (.lam (mkEqProp eqId (.fvar xP) (.fvar xB))
                (Expr.abstractAt xH 0 (.fvar xB)))))) = motiveFnExpr := by
    simp [motiveFnExpr, mkEqProp, mkEqApp, Expr.mkApps, Expr.abstractAt, hNeBH, hNePB]
  have hMotiveFnClean : HasType T Γ motiveFnExpr motiveFnTy := by
    rw [← hSubjEq]
    refine hasType_congr_type hMotiveFn ?_
    simp [motiveFnTy, mkEqProp, mkEqApp, Expr.mkApps, Expr.abstractAt, LDecl.ty, hNePB]
  let motiveP : Expr := .app motiveFnExpr P
  have hLiftP1 : Expr.liftLoose 0 1 P = P := Expr.liftLoose_of_range_le P 0 1 (by omega)
  have hMotivePTy : HasType T Γ motiveP
      (.forallE (.sort .zero)
        (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0])
          (.sort .zero))) := by
    refine hasType_congr_type (HasType.app hMotiveFnClean hP) ?_
    simp [Expr.inst1, Expr.instAt, Expr.mkApps, hLiftP1]
  let step1Rhs : Expr :=
    .lam (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0]) (.bvar 1)
  -- `(fun b _ => b) X H ≡ X : Prop`, each `β`-step at the type read off the previous one.
  have hMotiveBeta : ∀ (X H : Expr), X.bvarRange = 0 → HasType T Γ X (.sort .zero) →
      HasType T Γ H (mkEqProp eqId P X) →
      DefEq T Γ (.app (.app motiveP X) H) X (.sort .zero) := by
    intro X H hX0 hX hH
    have hLiftX0 : Expr.liftLoose 0 0 X = X := Expr.liftLoose_of_range_le X 0 0 (by omega)
    have hLiftX1 : Expr.liftLoose 0 1 X = X := Expr.liftLoose_of_range_le X 0 1 (by omega)
    have hb1 : DefEq T Γ motiveP (.lam (.sort .zero) step1Rhs)
        (.forallE (.sort .zero)
          (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0])
            (.sort .zero))) := by
      have hraw := DefEq.beta hMotiveFnClean hP
      simp [Expr.inst1, Expr.instAt, Expr.mkApps, hLiftP1] at hraw
      exact hraw
    let step2Rhs : Expr :=
      .lam (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, X]) X
    have hb1X : DefEq T Γ (.app motiveP X) (.app (.lam (.sort .zero) step1Rhs) X)
        (.forallE (mkEqProp eqId P X) (.sort .zero)) := by
      have hraw := DefEq.congApp hb1 (.refl hX)
      simpa [mkEqProp, mkEqApp, Expr.inst1, Expr.instAt, Expr.mkApps,
        Expr.instAt_of_range_le P 0 X (by omega), hLiftX0] using hraw
    have hb2 : DefEq T Γ (.app (.lam (.sort .zero) step1Rhs) X) step2Rhs
        (.forallE (mkEqProp eqId P X) (.sort .zero)) := by
      have hraw := DefEq.beta hb1.right hX
      simpa [step1Rhs, step2Rhs, mkEqProp, mkEqApp, Expr.inst1, Expr.instAt, Expr.mkApps,
        Expr.instAt_of_range_le P 0 X (by omega), hLiftX0, hLiftX1] using hraw
    have hb3 : DefEq T Γ (.app step2Rhs H) X (.sort .zero) := by
      have hraw := DefEq.beta hb2.right hH
      rwa [inst1_of_bvarRange_zero hX0 H] at hraw
    exact .trans (.congApp (.trans hb1X hb2) (.refl hH)) hb3
  have hReflP : HasType T Γ (Expr.mkApps (.const eqReflId [.succ .zero]) [.sort .zero, P])
      (mkEqProp eqId P P) := by
    have hc := HasType.const (T := T) (Γ := Γ) (us := [.succ .zero]) hFindRefl
      (by simp [hReflLen]) (by rfl)
    rw [hReflTy] at hc
    have h1 : HasType T Γ (.app (.const eqReflId [.succ .zero]) (.sort .zero))
        (.forallE (.sort .zero)
          (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, .bvar 0, .bvar 0])) :=
      hasType_congr_type (HasType.app hc (hSort0 Γ)) rfl
    refine hasType_congr_type (HasType.app h1 hP) ?_
    simp [mkEqProp, mkEqApp, Expr.inst1, Expr.instAt, Expr.mkApps,
      Expr.liftLoose_of_range_le P 0 0 (by omega)]
  have hRecConst : HasType T Γ (.const eqRecId [.zero, .succ .zero])
      (stdEqRecInstType eqId eqReflId .zero (.succ .zero)) := by
    have hc := HasType.const (T := T) (Γ := Γ) (us := [.zero, .succ .zero]) hFindRec
      (by simp [hRecLen]) (by rfl)
    rwa [hRecTy] at hc
  unfold stdEqRecInstType at hRecConst
  have hA1 := HasType.app hRecConst (hSort0 Γ)
  have hA1' : HasType T Γ (.app (.const eqRecId [.zero, .succ .zero]) (.sort .zero))
      (.forallE (.sort .zero)
        (.forallE
          (.forallE (.sort .zero)
            (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, .bvar 1, .bvar 0]) (.sort .zero)))
          (.forallE
            (.app (.app (.bvar 0) (.bvar 1))
              (Expr.mkApps (.const eqReflId [.succ .zero]) [.sort .zero, .bvar 1]))
            (.forallE (.sort .zero)
              (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, .bvar 3, .bvar 0])
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) :=
    hasType_congr_type hA1 rfl
  have hA2 := HasType.app hA1' hP
  have hA2' : HasType T Γ (.app (.app (.const eqRecId [.zero, .succ .zero]) (.sort .zero)) P)
      (.forallE
        (.forallE (.sort .zero)
          (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0]) (.sort .zero)))
        (.forallE
          (.app (.app (.bvar 0) P) (Expr.mkApps (.const eqReflId [.succ .zero]) [.sort .zero, P]))
          (.forallE (.sort .zero)
            (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))) := by
    refine hasType_congr_type hA2 ?_
    simp [Expr.inst1, Expr.instAt, Expr.mkApps, hLiftP1,
      Expr.liftLoose_of_range_le P 0 3 (by omega)]
  have hA3 := HasType.app hA2' hMotivePTy
  have hMotiveP0 : motiveP.bvarRange = 0 := by
    simp [motiveP, motiveFnExpr, Expr.bvarRange, Expr.mkApps, hP0]
  have hA3' : HasType T Γ
      (.app (.app (.app (.const eqRecId [.zero, .succ .zero]) (.sort .zero)) P) motiveP)
      (.forallE
        (.app (.app motiveP P) (Expr.mkApps (.const eqReflId [.succ .zero]) [.sort .zero, P]))
        (.forallE (.sort .zero)
          (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0])
            (.app (.app motiveP (.bvar 1)) (.bvar 0))))) := by
    refine hasType_congr_type hA3 ?_
    simp [Expr.inst1, Expr.instAt, Expr.mkApps,
      Expr.instAt_of_range_le P 0 motiveP (by omega),
      Expr.instAt_of_range_le P 2 motiveP (by omega),
      Expr.liftLoose_of_range_le motiveP 0 0 (by omega),
      Expr.liftLoose_of_range_le motiveP 0 3 (by omega)]
  have hMinor : HasType T Γ pfP
      (.app (.app motiveP P) (Expr.mkApps (.const eqReflId [.succ .zero]) [.sort .zero, P])) :=
    HasType.conv hpfP (DefEq.symm (hMotiveBeta P _ hP0 hP hReflP))
  have hA4 := HasType.app hA3' hMinor
  have hA4' : HasType T Γ
      (.app (.app (.app (.app (.const eqRecId [.zero, .succ .zero]) (.sort .zero)) P) motiveP) pfP)
      (.forallE (.sort .zero)
        (.forallE (Expr.mkApps (.const eqId [.succ .zero]) [.sort .zero, P, .bvar 0])
          (.app (.app motiveP (.bvar 1)) (.bvar 0)))) := by
    refine hasType_congr_type hA4 ?_
    simp [Expr.inst1, Expr.instAt, Expr.mkApps,
      Expr.instAt_of_range_le P 1 pfP (by omega),
      Expr.instAt_of_range_le motiveP 2 pfP (by omega)]
  have hA5 := HasType.app hA4' hQ
  have hA5' : HasType T Γ
      (.app (.app (.app (.app (.app (.const eqRecId [.zero, .succ .zero]) (.sort .zero)) P) motiveP) pfP) Q)
      (.forallE (mkEqProp eqId P Q) (.app (.app motiveP Q) (.bvar 0))) := by
    refine hasType_congr_type hA5 ?_
    simp [mkEqProp, mkEqApp, Expr.inst1, Expr.instAt, Expr.mkApps,
      Expr.instAt_of_range_le P 0 Q (by omega),
      Expr.instAt_of_range_le motiveP 1 Q (by omega),
      Expr.liftLoose_of_range_le Q 0 0 (by omega),
      Expr.liftLoose_of_range_le Q 0 1 (by omega)]
  have hA6 := HasType.app hA5' hpfEq
  have hA6' : HasType T Γ
      (.app (.app (.app (.app (.app (.app (.const eqRecId [.zero, .succ .zero]) (.sort .zero)) P) motiveP) pfP) Q) pfEq)
      (.app (.app motiveP Q) pfEq) := by
    refine hasType_congr_type hA6 ?_
    simp [Expr.inst1, Expr.instAt,
      Expr.instAt_of_range_le motiveP 0 pfEq (by omega),
      Expr.instAt_of_range_le Q 0 pfEq (by omega),
      liftLoose_zero]
  exact ⟨hQ, ⟨⟨_, HasType.conv hA6' (hMotiveBeta Q pfEq hQ0 hQ hpfEq)⟩⟩⟩

/-- Chain of `k` propositional rewrite equalities `P₀ = P₁ = … = Pₖ`. -/
inductive PropEqChain (T : TCtx) (Γ : LCtx) (eqId : Nat) : Expr → List Expr → Expr → Prop where
  | refl {P : Expr} : PropEqChain T Γ eqId P [] P
  | step {P Q R : Expr} {rest : List Expr} :
      HasType T Γ Q (.sort .zero) →
      Q.bvarRange = 0 →
      InhabitedProp T Γ (mkEqProp eqId P Q) →
      PropEqChain T Γ eqId Q rest R →
      PropEqChain T Γ eqId P (Q :: rest) R

/-- Collapses an arbitrary `k`-step `simp`/`rw` propositional equality chain using `inhabited_prop_eq_mp`. -/
theorem inhabited_prop_eq_chain {T : TCtx} {Γ : LCtx} {eqId eqReflId eqRecId : Nat}
    {P R : Expr} {steps : List Expr}
    (hEqEnv : HasStdEq T.env eqId eqReflId eqRecId)
    (hchain : PropEqChain T Γ eqId P steps R)
    (hP0    : P.bvarRange = 0)
    (hp     : InhabitedProp T Γ P) :
    InhabitedProp T Γ R := by
  induction hchain with
  | refl => exact hp
  | step hQ hQ0 heq _ ih =>
    exact ih hQ0 (inhabited_prop_eq_mp hEqEnv hP0 hQ hQ0 heq hp)

/-! ### Negative Teeth for M1 (Fordism Data-Witness Guard) & M4 (Goal-Level Monomorphization Trap) -/

section TeethM1AndM4

def teethFalse : Expr := .const 20 []
def teethTrue  : Expr := .forallE teethFalse teethFalse
def teethNat   : Expr := .const 1 []
def teethZero  : Expr := .const 2 []
def teethOne   : Expr := .app (.const 3 []) (.const 2 [])

/-- Dependent discriminator `IsZero : Nat → Prop` defined via `Nat.rec.{1}` (`const 4`):
`IsZero 0 ↪ True`, `IsZero (succ n) ↪ False`. -/
def teethIsZeroFn : Expr :=
  Expr.mkApps (.const 4 [.succ .zero])
    [ .lam teethNat (.sort .zero),
      teethTrue,
      .lam teethNat (.lam (.sort .zero) teethFalse) ]

def teethTCtx : TCtx := ⟨PanZk.ZkLean.Teeth.E, []⟩

/-- `e : A` when the certificate the untrusted search proposes checks. -/
theorem hasType_of_search {T : TCtx} {Γ : LCtx} {e A : Expr} (fuel : Nat)
    (h : (Prover.proveL T.env T.lps false fuel Γ e A).bind (checkTy T Γ) = some (e, A)) :
    HasType T Γ e A := by
  obtain ⟨c, _, hc⟩ := Option.bind_eq_some_iff.1 h
  exact checkTy_sound T Γ c e A hc

/-- `a ≡ b : A` when the certificate the untrusted search proposes checks. -/
theorem defEq_of_search {T : TCtx} {Γ : LCtx} {a b A : Expr} (fuel : Nat)
    (h : (Prover.equate T.env T.lps fuel Γ a b).bind (checkConv T Γ) = some (a, b, A)) :
    DefEq T Γ a b A := by
  obtain ⟨c, _, hc⟩ := Option.bind_eq_some_iff.1 h
  exact checkConv_sound T Γ c a b A hc

theorem teeth_zero_and_one_inhabit_nat :
    HasType teethTCtx [] teethZero teethNat ∧
    HasType teethTCtx [] teethOne teethNat ∧
    HasType teethTCtx [] teethNat (.sort (.succ .zero)) :=
  ⟨hasType_of_search 20 (by decide +kernel), hasType_of_search 20 (by decide +kernel),
    hasType_of_search 20 (by decide +kernel)⟩

/-- `IsZero : Nat → Prop`. -/
theorem teeth_isZeroFn_type :
    HasType teethTCtx [] teethIsZeroFn (.forallE teethNat (.sort .zero)) :=
  hasType_of_search 30 (by decide +kernel)

theorem teeth_isZero_zero_inhabited :
    InhabitedProp teethTCtx [] (.app teethIsZeroFn teethZero) := by
  have hSort : HasType teethTCtx [] (.app teethIsZeroFn teethZero) (.sort .zero) :=
    .app teeth_isZeroFn_type teeth_zero_and_one_inhabit_nat.1
  let pfTrue : Expr := .lam teethFalse (.bvar 0)
  have hPf : HasType teethTCtx [] pfTrue (.app teethIsZeroFn teethZero) :=
    hasType_of_search 30 (by decide +kernel)
  exact ⟨hSort, ⟨⟨pfTrue, hPf⟩⟩⟩

theorem teeth_isZero_one_reduces_to_false :
    DefEq teethTCtx [] (.app teethIsZeroFn teethOne) teethFalse (.sort .zero) ∧
    HasType teethTCtx [] teethFalse (.sort .zero) := by
  have h : DefEq teethTCtx [] (.app teethIsZeroFn teethOne) teethFalse (.sort .zero) :=
    .convType (A := .app (.lam teethNat (.sort .zero)) teethOne) (u := .succ .zero)
      (defEq_of_search 30 (by decide +kernel)) (defEq_of_search 30 (by decide +kernel))
  exact ⟨h, h.right⟩

/-- **M1 Negative Tooth — Fordism Data-Level `Type u` (`u ≥ 1`) Witness Non-Erasure:**
`teethZero` and `teethOne` both inhabit `Nat : Type 0` (`Sort 1`, `u = 1 ≥ 1`), so erasing `Type 0`
witnesses to mere inhabitation (or applying `ProofIrrel` at `u = 1`, `0 ≡ 1 : Nat`)
allows transporting `InhabitedProp (IsZero 0)` into **`InhabitedProp False`**! -/
theorem tooth_fordism_data_witness_cannot_erase
    (hDataIrrel : DefEq teethTCtx [] teethZero teethOne teethNat) :
    InhabitedProp teethTCtx [] teethFalse := by
  obtain ⟨_, ⟨⟨pf0, hpf0⟩⟩⟩ := teeth_isZero_zero_inhabited
  obtain ⟨hOneToFalse, hFalseSort⟩ := teeth_isZero_one_reduces_to_false
  have hCong : DefEq teethTCtx [] (.app teethIsZeroFn teethZero) (.app teethIsZeroFn teethOne)
      (.sort .zero) := .congApp (.refl teeth_isZeroFn_type) hDataIrrel
  exact ⟨hFalseSort, ⟨⟨pf0, HasType.conv hpf0 (DefEq.trans hCong hOneToFalse)⟩⟩⟩

/-- Polymorphic goal schema `Φ(v) := ∀ (A : Sort v) (x y : A), Eq.{v} A x y` (`§5.1` Case B). -/
def phiGoal (v : Level) : Expr :=
  .forallE (.sort v)
    (.forallE (.bvar 0)
      (.forallE (.bvar 1)
        (mkEqApp 10 v (.bvar 2) (.bvar 1) (.bvar 0))))

/-- **M4 Goal-Monomorphization Trap (Part 1 — `Φ(0)` IS Provable via `ProofIrrel`!):**
Instantiating universe parameter `v ↦ 0` turns `Φ(v)` into `∀ (A : Prop) (x y : A), Eq.{0} A x y`,
which is a genuine theorem of `PanZk.ZkLean` proved via `DefEq.proofIrrel` + `Eq.refl`. -/
theorem phiGoal_zero_provable :
    InhabitedProp teethTCtx [] (phiGoal .zero) := by
  have hPhiSort : HasType teethTCtx [] (phiGoal .zero) (.sort .zero) :=
    hasType_of_search 30 (by decide +kernel)
  let Γ₁ : LCtx := [.cdecl 0 (.sort .zero)]
  let Γ₂ : LCtx := .cdecl 1 (.fvar 0) :: Γ₁
  let Γ₃ : LCtx := .cdecl 2 (.fvar 0) :: Γ₂
  have hA_3 : HasType teethTCtx Γ₃ (.fvar 0) (.sort .zero) :=
    HasType.fvar (d := .cdecl 0 (.sort .zero)) (by decide)
  have hx_3 : HasType teethTCtx Γ₃ (.fvar 1) (.fvar 0) :=
    HasType.fvar (d := .cdecl 1 (.fvar 0)) (by decide)
  have hy_3 : HasType teethTCtx Γ₃ (.fvar 2) (.fvar 0) :=
    HasType.fvar (d := .cdecl 2 (.fvar 0)) (by decide)
  have hPI : DefEq teethTCtx Γ₃ (.fvar 1) (.fvar 2) (.fvar 0) := DefEq.proofIrrel hA_3 hx_3 hy_3
  let reflTerm : Expr := Expr.mkApps (.const 11 [.zero]) [.fvar 0, .fvar 1]
  have hRefl : HasType teethTCtx Γ₃ reflTerm (mkEqApp 10 .zero (.fvar 0) (.fvar 1) (.fvar 1)) :=
    hasType_of_search 20 (by decide +kernel)
  have hEqX : HasType teethTCtx Γ₃ (Expr.mkApps (.const 10 [.zero]) [.fvar 0, .fvar 1])
      (.forallE (.fvar 0) (.sort .zero)) := hasType_of_search 20 (by decide +kernel)
  have hEqXY : HasType teethTCtx Γ₃ reflTerm (mkEqApp 10 .zero (.fvar 0) (.fvar 1) (.fvar 2)) :=
    HasType.conv hRefl (DefEq.congApp (.refl hEqX) hPI)
  have hA_1 : HasType teethTCtx Γ₁ (.fvar 0) (.sort .zero) :=
    HasType.fvar (d := .cdecl 0 (.sort .zero)) (by decide)
  have hA_2 : HasType teethTCtx Γ₂ (.fvar 0) (.sort .zero) :=
    HasType.fvar (d := .cdecl 0 (.sort .zero)) (by decide)
  have hLam2 := HasType.lam (x := 2) (by decide) hA_2 hEqXY
  have hLam1 := HasType.lam (x := 1) (by decide) hA_1 hLam2
  have hLam0 := HasType.lam (x := 0) (by decide) (HasType.sort rfl) hLam1
  exact ⟨hPhiSort, ⟨⟨_, hasType_congr_type hLam0 (by decide)⟩⟩⟩

/-- **M4 Goal-Monomorphization Trap (Part 2 — `Φ(1)` Derives `False`!):**
At `v = 1` (`Type 0`), `Φ(1)` equates `Nat.zero` and `Nat.succ Nat.zero`, transporting `IsZero 0`
to `False` via `Eq.rec`. Together with `phiGoal_zero_provable`, this proves that universe-polymorphic
theorem goals `thm.{v} : Φ(v)` **cannot** be verified by monomorphizing `v ↦ 0`! -/
theorem phiGoal_one_derives_false
    (hPhi1 : Nonempty { pf : Expr // HasType teethTCtx [] pf (phiGoal (.succ .zero)) }) :
    InhabitedProp teethTCtx [] teethFalse := by
  rcases hPhi1 with ⟨⟨pfPhi, hpfPhi⟩⟩
  obtain ⟨hZero, hOne, hNat⟩ := teeth_zero_and_one_inhabit_nat
  have h1 := HasType.app hpfPhi hNat
  have h1' : HasType teethTCtx [] (.app pfPhi teethNat)
      (.forallE teethNat (.forallE teethNat (mkEqApp 10 (.succ .zero) teethNat (.bvar 1) (.bvar 0)))) :=
    hasType_congr_type h1 (by decide)
  have h2 := HasType.app h1' hZero
  have h2' : HasType teethTCtx [] (.app (.app pfPhi teethNat) teethZero)
      (.forallE teethNat (mkEqApp 10 (.succ .zero) teethNat teethZero (.bvar 0))) :=
    hasType_congr_type h2 (by decide)
  have hEq01 : HasType teethTCtx [] (.app (.app (.app pfPhi teethNat) teethZero) teethOne)
      (mkEqApp 10 (.succ .zero) teethNat teethZero teethOne) :=
    hasType_congr_type (HasType.app h2' hOne) (by decide)
  let eq01Ty := mkEqApp 10 (.succ .zero) teethNat teethZero teethOne
  let motive : Expr := .lam teethNat (.lam (mkEqApp 10 (.succ .zero) teethNat teethZero (.bvar 0))
    (.app teethIsZeroFn (.bvar 1)))
  let transVal : Expr :=
    .lam eq01Ty
      (.lam (.app teethIsZeroFn teethZero)
        (Expr.mkApps (.const 12 [.zero, .succ .zero])
          [teethNat, teethZero, motive, .bvar 0, teethOne, .bvar 1]))
  let transTy : Expr :=
    .forallE eq01Ty (.forallE (.app teethIsZeroFn teethZero) teethFalse)
  let cTrans := (Prover.valueC PanZk.ZkLean.Teeth.E [] 40 transTy transVal).getD default
  have hTransOk : (checkValue PanZk.ZkLean.Teeth.E 999 [] transTy transVal cTrans).isSome = true := by
    decide +kernel
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hTransOk
  have hTransTy : HasType teethTCtx [] transVal transTy :=
    (checkValue_sound PanZk.ZkLean.Teeth.E 999 [] transTy transVal cTrans u hu).2.1
  obtain ⟨_, ⟨⟨pfIz0, hpfIz0⟩⟩⟩ := teeth_isZero_zero_inhabited
  have hStep1 : HasType teethTCtx [] (.app transVal (.app (.app (.app pfPhi teethNat) teethZero) teethOne))
      (.forallE (.app teethIsZeroFn teethZero) teethFalse) :=
    hasType_congr_type (HasType.app hTransTy hEq01) (inst1_of_bvarRange_zero rfl _)
  have hStep2 : HasType teethTCtx []
      (.app (.app transVal (.app (.app (.app pfPhi teethNat) teethZero) teethOne)) pfIz0)
      teethFalse :=
    hasType_congr_type (HasType.app hStep1 hpfIz0) (inst1_of_bvarRange_zero rfl _)
  exact ⟨teeth_isZero_one_reduces_to_false.2, ⟨⟨_, hStep2⟩⟩⟩

end TeethM1AndM4

/-! ## 4. Multiplier M2 — 0-Sponge Arena-Closure `NbE` + Clairvoyant Demand-Bit Laziness -/

/-- Parallel de Bruijn substitution of closure environment `σ : List Expr` under `depth` binders. -/
def psubst (depth : Nat) (σ : List Expr) : Expr → Expr
  | .bvar i =>
    if i < depth then .bvar i
    else match σ[i - depth]? with
      | some u => Expr.liftLoose 0 depth u
      | none => .bvar (i - σ.length)
  | .fvar x => .fvar x
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit l => .lit l
  | .app f a => .app (psubst depth σ f) (psubst depth σ a)
  | .lam ty b => .lam (psubst depth σ ty) (psubst (depth + 1) σ b)
  | .forallE ty b => .forallE (psubst depth σ ty) (psubst (depth + 1) σ b)
  | .letE ty v b => .letE (psubst depth σ ty) (psubst depth σ v) (psubst (depth + 1) σ b)
  | .proj s idx e => .proj s idx (psubst depth σ e)

theorem psubst_nil : ∀ (e : Expr) (depth : Nat), psubst depth [] e = e
  | .bvar i, depth => by simp only [psubst, List.getElem?_nil, List.length_nil, Nat.sub_zero]; split <;> rfl
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, d => by simp [psubst, psubst_nil f d, psubst_nil a d]
  | .lam t b, d => by simp [psubst, psubst_nil t d, psubst_nil b (d + 1)]
  | .forallE t b, d => by simp [psubst, psubst_nil t d, psubst_nil b (d + 1)]
  | .letE t v b, d => by simp [psubst, psubst_nil t d, psubst_nil v d, psubst_nil b (d + 1)]
  | .proj _ _ e, d => by simp [psubst, psubst_nil e d]

theorem psubst_of_range_le (σ : List Expr) :
    ∀ (e : Expr) (depth : Nat), e.bvarRange ≤ depth → psubst depth σ e = e
  | .bvar i, depth, h => by
    simp [Expr.bvarRange] at h
    simp [psubst, show i < depth by omega]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, d, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp [psubst, psubst_of_range_le σ f d h.1, psubst_of_range_le σ a d h.2]
  | .lam t b, d, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp [psubst, psubst_of_range_le σ t d h.1, psubst_of_range_le σ b (d + 1) (by omega)]
  | .forallE t b, d, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp [psubst, psubst_of_range_le σ t d h.1, psubst_of_range_le σ b (d + 1) (by omega)]
  | .letE t v b, d, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp [psubst, psubst_of_range_le σ t d h.1.1, psubst_of_range_le σ v d h.1.2,
      psubst_of_range_le σ b (d + 1) (by omega)]
  | .proj _ _ e, d, h => by
    simp only [Expr.bvarRange] at h
    simp [psubst, psubst_of_range_le σ e d h]

theorem instAt_liftLoose_succ (w : Expr) :
    ∀ (u : Expr) (c d : Nat),
      Expr.instAt (c + d) w (Expr.liftLoose c (d + 1) u) = Expr.liftLoose c d u
  | .bvar j, c, d => by
    by_cases hj : j < c
    · have hcd : j < c + d := by omega
      simp [Expr.liftLoose, hj, Expr.instAt, hcd]
    · have hncd : ¬ (j + (d + 1) < c + d) := by omega
      have hne : j + (d + 1) ≠ c + d := by omega
      have hsub : j + (d + 1) - 1 = j + d := by omega
      simp [Expr.liftLoose, hj, Expr.instAt, hncd, hne, hsub]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, c, d => by
    simp [Expr.liftLoose, Expr.instAt, instAt_liftLoose_succ w f c d, instAt_liftLoose_succ w a c d]
  | .lam t b, c, d => by
    have h1 := instAt_liftLoose_succ w b (c + 1) d
    rw [show c + 1 + d = c + d + 1 by omega] at h1
    simp [Expr.liftLoose, Expr.instAt, instAt_liftLoose_succ w t c d, h1]
  | .forallE t b, c, d => by
    have h1 := instAt_liftLoose_succ w b (c + 1) d
    rw [show c + 1 + d = c + d + 1 by omega] at h1
    simp [Expr.liftLoose, Expr.instAt, instAt_liftLoose_succ w t c d, h1]
  | .letE t v b, c, d => by
    have h1 := instAt_liftLoose_succ w b (c + 1) d
    rw [show c + 1 + d = c + d + 1 by omega] at h1
    simp [Expr.liftLoose, Expr.instAt, instAt_liftLoose_succ w t c d,
      instAt_liftLoose_succ w v c d, h1]
  | .proj _ _ e, c, d => by
    simp [Expr.liftLoose, Expr.instAt, instAt_liftLoose_succ w e c d]

/-- **Unconditional Single-Step Closure Environment Factoring (`instAt_psubst_succ`):**
`Expr.instAt depth w (psubst (depth + 1) σ e) = psubst depth (w :: σ) e` for **all** `w, σ, e`! -/
theorem instAt_psubst_succ (w : Expr) (σ : List Expr) :
    ∀ (e : Expr) (depth : Nat),
      Expr.instAt depth w (psubst (depth + 1) σ e) = psubst depth (w :: σ) e
  | .bvar i, depth => by
    by_cases hlt : i < depth
    · have hlt1 : i < depth + 1 := by omega
      simp [psubst, hlt, hlt1, Expr.instAt]
    · by_cases heq : i = depth
      · subst heq
        have hlt1 : i < i + 1 := by omega
        have hnlt : ¬ (i < i) := Nat.lt_irrefl i
        simp [psubst, hlt1, hnlt, Expr.instAt]
      · have hgt : depth + 1 ≤ i := by omega
        have hnlt1 : ¬ (i < depth + 1) := by omega
        have hidx : i - depth = (i - (depth + 1)) + 1 := by omega
        simp only [psubst, hlt, hnlt1, ↓reduceIte, hidx, List.getElem?_cons_succ]
        cases hget : σ[i - (depth + 1)]? with
        | some u =>
          simpa using instAt_liftLoose_succ w u 0 depth
        | none =>
          have hge_len : σ.length ≤ i - (depth + 1) := List.getElem?_eq_none_iff.1 hget
          have hgt_d : ¬ (i - σ.length < depth) := by omega
          have hne_d : i - σ.length ≠ depth := by omega
          have hsub : i - σ.length - 1 = i - (w :: σ).length := by simp; omega
          simp [Expr.instAt, hgt_d, hne_d, hsub]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, d => by
    simp [psubst, Expr.instAt, instAt_psubst_succ w σ f d, instAt_psubst_succ w σ a d]
  | .lam t b, d => by
    simp [psubst, Expr.instAt, instAt_psubst_succ w σ t d, instAt_psubst_succ w σ b (d + 1)]
  | .forallE t b, d => by
    simp [psubst, Expr.instAt, instAt_psubst_succ w σ t d, instAt_psubst_succ w σ b (d + 1)]
  | .letE t v b, d => by
    simp [psubst, Expr.instAt, instAt_psubst_succ w σ t d, instAt_psubst_succ w σ v d,
      instAt_psubst_succ w σ b (d + 1)]
  | .proj _ _ e, d => by
    simp [psubst, Expr.instAt, instAt_psubst_succ w σ e d]

theorem abstractAt_instAt_cancel (x : Nat) :
    ∀ (e : Expr) (c : Nat),
      e.bvarRange ≤ c + 1 → e.hasFVarId x = false →
        Expr.abstractAt x c (Expr.instAt c (.fvar x) e) = e
  | .bvar i, c, hr, _ => by
    simp only [Expr.bvarRange] at hr
    by_cases hlt : i < c
    · simp [Expr.instAt, hlt, Expr.abstractAt]
    · have heq : i = c := by omega
      subst heq
      have hnlt : ¬ (i < i) := Nat.lt_irrefl i
      simp [Expr.instAt, hnlt, Expr.liftLoose, Expr.abstractAt]
  | .fvar y, c, _, hfv => by
    simp only [Expr.hasFVarId, beq_eq_false_iff_ne] at hfv
    simp [Expr.instAt, Expr.abstractAt, hfv]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, hr, hfv => by
    simp only [Expr.bvarRange, Nat.max_le] at hr
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at hfv
    simp [Expr.instAt, Expr.abstractAt,
      abstractAt_instAt_cancel x f c hr.1 hfv.1,
      abstractAt_instAt_cancel x a c hr.2 hfv.2]
  | .lam t b, c, hr, hfv => by
    simp only [Expr.bvarRange, Nat.max_le] at hr
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at hfv
    simp [Expr.instAt, Expr.abstractAt,
      abstractAt_instAt_cancel x t c hr.1 hfv.1,
      abstractAt_instAt_cancel x b (c + 1) (by omega) hfv.2]
  | .forallE t b, c, hr, hfv => by
    simp only [Expr.bvarRange, Nat.max_le] at hr
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at hfv
    simp [Expr.instAt, Expr.abstractAt,
      abstractAt_instAt_cancel x t c hr.1 hfv.1,
      abstractAt_instAt_cancel x b (c + 1) (by omega) hfv.2]
  | .letE t v b, c, hr, hfv => by
    simp only [Expr.bvarRange, Nat.max_le] at hr
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at hfv
    simp [Expr.instAt, Expr.abstractAt,
      abstractAt_instAt_cancel x t c hr.1.1 hfv.1.1,
      abstractAt_instAt_cancel x v c hr.1.2 hfv.1.2,
      abstractAt_instAt_cancel x b (c + 1) (by omega) hfv.2]
  | .proj _ _ e, c, hr, hfv => by
    simp only [Expr.bvarRange] at hr
    simp only [Expr.hasFVarId] at hfv
    simp [Expr.instAt, Expr.abstractAt, abstractAt_instAt_cancel x e c hr hfv]

/-- **0-Sponge Arena-Closure Runtime Value (`ClosVal`):**
Models Grégoire–Leroy (`ICFP '02`) symbolic weak values augmented with Hackett–Hutton (`POPL '19`)
Clairvoyant demand-bit skipping (`skipped`) and `O(1)` arena expression thunks (`lazyThunk`). -/
inductive ClosVal where
  /-- Heap closure `(λ (x : ty) => body, env)` — `body` is never traversed or hashed on creation! -/
  | clos (ty : Expr) (body : Expr) (env : List ClosVal)
  /-- Constructor head `c.{us}` with accumulated argument spine `args`. -/
  | ctor (c : Nat) (us : List Level) (args : List ClosVal)
  /-- Symbolic neutral head (`fvar`, opaque `const`, `sort`, `forallE`, stuck `proj`/`rec`) + spine. -/
  | neut (head : Expr) (args : List ClosVal)
  /-- Native 64-bit `Nat` literal. -/
  | litNat (n : Nat)
  /-- Clairvoyant skipped binding (`demand = false`): `rawExpr` is **never evaluated** and **never
      hashed**, and cannot be forced (`skipped_blocks_force`). `(rawExpr, env)` is purely ghost
      logical data denoting `psubst 0 env rawExpr` for `RawConv.beta` quotation. -/
  | skipped (rawExpr : Expr) (env : List ClosVal)
  /-- Deferred lazy arena thunk `(expr, env)` (`VAL_THUNK`): forced on demand by `ForceClos`, or
      short-circuited in `O(1)` when two thunks share the same arena `(expr, env)`! -/
  | lazyThunk (expr : Expr) (env : List ClosVal)
  deriving Repr, Inhabited

mutual
/-- Quote a `ClosVal` back to the `PanZk.ZkLean.Expr` it denotes (`R(v)`). -/
def ClosVal.toExpr : ClosVal → Expr
  | .clos ty body env =>
    let σ := closListToExpr env
    .lam (psubst 0 σ ty) (psubst 1 σ body)
  | .ctor c us args =>
    Expr.mkApps (.const c us) (closListToExpr args)
  | .neut head args =>
    Expr.mkApps head (closListToExpr args)
  | .litNat n =>
    .lit (.natVal n)
  | .skipped raw env =>
    psubst 0 (closListToExpr env) raw
  | .lazyThunk expr env =>
    psubst 0 (closListToExpr env) expr

def closListToExpr : List ClosVal → List Expr
  | [] => []
  | v :: vs => v.toExpr :: closListToExpr vs
end

@[simp] theorem closListToExpr_nil : closListToExpr [] = [] := rfl
@[simp] theorem closListToExpr_cons (v : ClosVal) (vs : List ClosVal) :
    closListToExpr (v :: vs) = v.toExpr :: closListToExpr vs := rfl

theorem closListToExpr_append : ∀ (xs ys : List ClosVal),
    closListToExpr (xs ++ ys) = closListToExpr xs ++ closListToExpr ys
  | [], _ => rfl
  | x :: xs, ys => by simp [closListToExpr_append xs ys]

theorem closListToExpr_length : ∀ (xs : List ClosVal),
    (closListToExpr xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [closListToExpr_length xs]

theorem closListToExpr_getElem? : ∀ (xs : List ClosVal) (i : Nat),
    (closListToExpr xs)[i]? = (xs[i]?).map ClosVal.toExpr
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => closListToExpr_getElem? xs i

theorem closListToExpr_take : ∀ (n : Nat) (xs : List ClosVal),
    closListToExpr (xs.take n) = (closListToExpr xs).take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by simp [closListToExpr_take n xs]

theorem closListToExpr_drop : ∀ (n : Nat) (xs : List ClosVal),
    closListToExpr (xs.drop n) = (closListToExpr xs).drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => closListToExpr_drop n xs

mutual
/-- **Clairvoyant Demand-Oracle Binding (`BindClos`):**
* `demand = false` (`skip`): binds `.skipped a ρ` in `0` steps (`a` is never evaluated or hashed!).
* `demand = true` (`strict` / `thunk`): either evaluates `a` eagerly or allocates `.lazyThunk a ρ`. -/
inductive BindClos (T : TCtx) (Γ : LCtx) : Bool → List ClosVal → Expr → ClosVal → Prop where
  | skip {ρ : List ClosVal} {a : Expr} :
      BindClos T Γ false ρ a (.skipped a ρ)
  | strict {ρ : List ClosVal} {a : Expr} {v : ClosVal} :
      EvalClos T Γ ρ a v →
      BindClos T Γ true ρ a v
  | thunk {ρ : List ClosVal} {a : Expr} :
      BindClos T Γ true ρ a (.lazyThunk a ρ)

/-- **Forcing a Bound Environment Entry (`ForceClos`):**
WHNF values return immediately; `lazyThunk` evaluates its payload; **`skipped` has NO rule**
(a skipped binding cannot be demanded!). -/
inductive ForceClos (T : TCtx) (Γ : LCtx) : ClosVal → ClosVal → Prop where
  | valClos {ty body : Expr} {env : List ClosVal} :
      ForceClos T Γ (.clos ty body env) (.clos ty body env)
  | valCtor {c : Nat} {us : List Level} {args : List ClosVal} :
      ForceClos T Γ (.ctor c us args) (.ctor c us args)
  | valNeut {head : Expr} {args : List ClosVal} :
      ForceClos T Γ (.neut head args) (.neut head args)
  | valLit {n : Nat} :
      ForceClos T Γ (.litNat n) (.litNat n)
  | forceThunk {e : Expr} {ρ : List ClosVal} {v : ClosVal} :
      EvalClos T Γ ρ e v →
      ForceClos T Γ (.lazyThunk e ρ) v

/-- **0-Sponge Arena-Closure Symbolic Weak Evaluation (`EvalClos`):**
Evaluates `(e, ρ)` without materializing or sponge-hashing intermediate `Expr` ASTs. -/
inductive EvalClos (T : TCtx) (Γ : LCtx) : List ClosVal → Expr → ClosVal → Prop where
  | bvar {ρ : List ClosVal} {i : Nat} {entry v : ClosVal} :
      ρ[i]? = some entry →
      ForceClos T Γ entry v →
      EvalClos T Γ ρ (.bvar i) v
  | fvarNeut {ρ : List ClosVal} {x : Nat} :
      EvalClos T Γ ρ (.fvar x) (.neut (.fvar x) [])
  | fvarZeta {ρ : List ClosVal} {x : Nat} {ty val : Expr} {v : ClosVal} :
      Γ.find? x = some (.ldecl x ty val) →
      EvalClos T Γ [] val v →
      EvalClos T Γ ρ (.fvar x) v
  | sort {ρ : List ClosVal} {u : Level} :
      EvalClos T Γ ρ (.sort u) (.neut (.sort u) [])
  | constCtor {ρ : List ClosVal} {c : Nat} {us : List Level} :
      EvalClos T Γ ρ (.const c us) (.ctor c us [])
  | constOpaque {ρ : List ClosVal} {c : Nat} {us : List Level} :
      EvalClos T Γ ρ (.const c us) (.neut (.const c us) [])
  | constDelta {ρ : List ClosVal} {c : Nat} {us : List Level} {lps : List Nat} {val : Expr} {v : ClosVal} :
      T.env.defnVal? c = some (lps, val) →
      us.length = lps.length →
      EvalClos T Γ [] (val.instLevels lps us) v →
      EvalClos T Γ ρ (.const c us) v
  | lit {ρ : List ClosVal} {n : Nat} :
      EvalClos T Γ ρ (.lit (.natVal n)) (.litNat n)
  | lam {ρ : List ClosVal} {ty body : Expr} :
      EvalClos T Γ ρ (.lam ty body) (.clos ty body ρ)
  | forallE {ρ : List ClosVal} {ty body : Expr} :
      EvalClos T Γ ρ (.forallE ty body)
        (.neut (.forallE (psubst 0 (closListToExpr ρ) ty) (psubst 1 (closListToExpr ρ) body)) [])
  | letE {ρ : List ClosVal} {demand : Bool} {ty val body : Expr} {boundVal v : ClosVal} :
      BindClos T Γ demand ρ val boundVal →
      EvalClos T Γ (boundVal :: ρ) body v →
      EvalClos T Γ ρ (.letE ty val body) v
  | appBeta {ρ ρ_f : List ClosVal} {demand : Bool} {f a ty body : Expr} {argVal v : ClosVal} :
      EvalClos T Γ ρ f (.clos ty body ρ_f) →
      BindClos T Γ demand ρ a argVal →
      EvalClos T Γ (argVal :: ρ_f) body v →
      EvalClos T Γ ρ (.app f a) v
  | appCtor {ρ : List ClosVal} {demand : Bool} {f a : Expr} {c : Nat} {us : List Level}
      {args : List ClosVal} {argVal : ClosVal} :
      EvalClos T Γ ρ f (.ctor c us args) →
      BindClos T Γ demand ρ a argVal →
      EvalClos T Γ ρ (.app f a) (.ctor c us (args ++ [argVal]))
  | appNeut {ρ : List ClosVal} {demand : Bool} {f a head : Expr}
      {args : List ClosVal} {argVal : ClosVal} :
      EvalClos T Γ ρ f (.neut head args) →
      BindClos T Γ demand ρ a argVal →
      EvalClos T Γ ρ (.app f a) (.neut head (args ++ [argVal]))
  | appIota {ρ : List ClosVal} {f major : Expr}
      {r k : Nat} {us cus : List Level} {lps : List Nat} {ri : RecInfo} {rule : RecRule}
      {pre cargs : List ClosVal} {v : ClosVal} :
      EvalClos T Γ ρ f (.neut (.const r us) pre) →
      EvalClos T Γ ρ major (.ctor k cus cargs) →
      T.env.recInfo? r = some (lps, ri) →
      List.find? (fun rr => rr.ctor == k) ri.rules = some rule →
      us.length = lps.length →
      pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      cargs.length = ri.nparams + rule.nfields →
      EvalClos T Γ []
        (Expr.mkApps (rule.rhs.instLevels lps us)
          (closListToExpr (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++
            cargs.drop ri.nparams))) v →
      EvalClos T Γ ρ (.app f major) v
  | projStruct {ρ : List ClosVal} {s idx k : Nat} {e : Expr} {cus : List Level}
      {cargs : List ClosVal} {info : IndInfo} {fieldVal v : ClosVal} :
      EvalClos T Γ ρ e (.ctor k cus cargs) →
      T.env.structInfo? s = some (info, k) →
      cargs[info.nparams + idx]? = some fieldVal →
      ForceClos T Γ fieldVal v →
      EvalClos T Γ ρ (.proj s idx e) v
  | projNeut {ρ : List ClosVal} {s idx : Nat} {e : Expr} {ve : ClosVal} :
      EvalClos T Γ ρ e ve →
      EvalClos T Γ ρ (.proj s idx e) (.neut (.proj s idx ve.toExpr) [])
end

/-! ### Clairvoyant Demand-Bit Laziness Properties (`ClairvoyantBook` Parity) -/

/-- **A skipped binding blocks demand (`skipped_blocks_force`):**
Matches `Obend.Equiv.ClairvoyantBook.skipped_blocks_demand`. -/
theorem skipped_blocks_force {T : TCtx} {Γ : LCtx} (raw : Expr) (env : List ClosVal) (v : ClosVal) :
    ¬ ForceClos T Γ (.skipped raw env) v := by
  intro h
  cases h

/-- Diverging self-application `Ω = (λ x. x x) (λ x. x x)` for Clairvoyant skip witness. -/
def omegaExpr (ty : Expr) : Expr :=
  .app (.lam ty (.app (.bvar 0) (.bvar 0))) (.lam ty (.app (.bvar 0) (.bvar 0)))

/-- **Unused diverging argument evaluates in O(1) via Clairvoyant `demand = false`:**
`(λ (_ : ty) => n) Ω` evaluates to `.litNat n` without entering `Ω`! -/
theorem clairvoyant_beta_skip_unused (T : TCtx) (Γ : LCtx) (ty : Expr) (n : Nat) :
    EvalClos T Γ [] (.app (.lam ty (.lit (.natVal n))) (omegaExpr ty)) (.litNat n) :=
  EvalClos.appBeta EvalClos.lam BindClos.skip EvalClos.lit

/-- **A demanded argument could not have been skipped (`demanded_arg_not_skipped`):**
Matches `Obend.Equiv.ClairvoyantBook.demanded_binding_not_skipped` on `(λ x. x) a`. -/
theorem demanded_arg_not_skipped {T : TCtx} {Γ : LCtx} {ty a : Expr} {v : ClosVal}
    (h : EvalClos T Γ [] (.app (.lam ty (.bvar 0)) a) v) :
    ∃ argVal, BindClos T Γ true [] a argVal ∧ ForceClos T Γ argVal v := by
  cases h with
  | appBeta hf hbind hbody =>
    cases hf with
    | lam =>
      cases hbody with
      | bvar hget hforce =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        cases hbind with
        | skip => exact False.elim (skipped_blocks_force _ _ _ hforce)
        | strict hev => exact ⟨_, BindClos.strict hev, hforce⟩
        | thunk => exact ⟨_, BindClos.thunk, hforce⟩
  | appCtor hf _ => cases hf
  | appNeut hf _ => cases hf
  | appIota hf _ _ _ _ _ _ _ => cases hf

/-! ### What `EvalClos` and `ClosEquiv` establish: `RawConv`

Evaluation carries no types, so its results are untyped conversions. A kernel equation needs a
typed certificate (`Prover.equate`, or `elabT` over the steps the evaluator took). -/

mutual
theorem bindClos_sound {T : TCtx} {Γ : LCtx} :
    ∀ {demand : Bool} {ρ : List ClosVal} {a : Expr} {v : ClosVal},
      BindClos T Γ demand ρ a v →
      RawConv T Γ (psubst 0 (closListToExpr ρ) a) v.toExpr
  | false, _, _, _, .skip => RawConv.refl
  | true, _, _, _, .strict hev => evalClos_sound hev
  | true, _, _, _, .thunk => RawConv.refl

theorem forceClos_sound {T : TCtx} {Γ : LCtx} :
    ∀ {entry v : ClosVal},
      ForceClos T Γ entry v →
      RawConv T Γ entry.toExpr v.toExpr
  | _, _, .valClos => RawConv.refl
  | _, _, .valCtor => RawConv.refl
  | _, _, .valNeut => RawConv.refl
  | _, _, .valLit => RawConv.refl
  | _, _, .forceThunk hev => evalClos_sound hev

theorem evalClos_sound {T : TCtx} {Γ : LCtx} :
    ∀ {ρ : List ClosVal} {e : Expr} {v : ClosVal},
      EvalClos T Γ ρ e v →
      RawConv T Γ (psubst 0 (closListToExpr ρ) e) v.toExpr
  | ρ, .bvar i, _, @EvalClos.bvar _ _ _ _ entry _ hget hforce => by
    have hmap : (closListToExpr ρ)[i]? = some entry.toExpr := by
      rw [closListToExpr_getElem?, hget]; rfl
    have hps : psubst 0 (closListToExpr ρ) (.bvar i) = entry.toExpr := by
      simp [psubst, hmap, liftLoose_zero]
    rw [hps]
    exact forceClos_sound hforce
  | _, .fvar _, _, .fvarNeut => RawConv.refl
  | _, .fvar _, _, .fvarZeta hfind hev => by
    have h0 := evalClos_sound hev
    rw [closListToExpr_nil, psubst_nil] at h0
    exact RawConv.trans (RawConv.zetaFVar hfind) h0
  | _, .sort _, _, .sort => RawConv.refl
  | _, .const _ _, _, .constCtor => RawConv.refl
  | _, .const _ _, _, .constOpaque => RawConv.refl
  | _, .const _ _, _, .constDelta hdef hlen hev => by
    have h0 := evalClos_sound hev
    rw [closListToExpr_nil, psubst_nil] at h0
    exact RawConv.trans (RawConv.delta hdef hlen) h0
  | _, .lit (.natVal _), _, .lit => RawConv.refl
  | _, .lam _ _, _, .lam => RawConv.refl
  | _, .forallE _ _, _, .forallE => RawConv.refl
  | ρ, .letE _ _ body, _, .letE hbind hbody => by
    have hb := bindClos_sound hbind
    have hbd := evalClos_sound hbody
    simp only [closListToExpr_cons] at hbd
    rw [← instAt_psubst_succ _ _ body 0] at hbd
    exact RawConv.trans RawConv.zetaLet
      (RawConv.trans (RawConv.inst1_right (psubst 1 (closListToExpr ρ) body) hb) hbd)
  | _, .app _ _, _, .appBeta hf hbind hbody => by
    have ihf := evalClos_sound hf
    have ihb := bindClos_sound hbind
    have ihbody := evalClos_sound hbody
    simp only [ClosVal.toExpr] at ihf
    simp only [closListToExpr_cons] at ihbody
    rw [← instAt_psubst_succ _ _ _ 0] at ihbody
    exact RawConv.trans (RawConv.congApp ihf ihb) (RawConv.trans RawConv.beta ihbody)
  | _, .app _ _, _, .appCtor hf hbind => by
    have ihf := evalClos_sound hf
    have ihb := bindClos_sound hbind
    simp only [ClosVal.toExpr, closListToExpr_append, closListToExpr_cons, closListToExpr_nil,
      mkApps_append, Expr.mkApps] at ihf ⊢
    exact RawConv.congApp ihf ihb
  | _, .app _ _, _, .appNeut hf hbind => by
    have ihf := evalClos_sound hf
    have ihb := bindClos_sound hbind
    simp only [ClosVal.toExpr, closListToExpr_append, closListToExpr_cons, closListToExpr_nil,
      mkApps_append, Expr.mkApps] at ihf ⊢
    exact RawConv.congApp ihf ihb
  | ρ, .app f major, _,
    @EvalClos.appIota _ _ _ _ _ r k us cus lps ri rule pre cargs _
      hf hmaj hrec hrule hlen hpren hcargn hrhs => by
    have ihf := evalClos_sound hf
    have ihm := evalClos_sound hmaj
    have ihr := evalClos_sound hrhs
    rw [closListToExpr_nil, psubst_nil] at ihr
    simp only [ClosVal.toExpr] at ihf ihm
    have happ : RawConv T Γ (psubst 0 (closListToExpr ρ) (.app f major))
        (Expr.mkApps (.const r us)
          (closListToExpr pre ++ [Expr.mkApps (.const k cus) (closListToExpr cargs)])) := by
      simp only [psubst, mkApps_append, Expr.mkApps]
      exact RawConv.congApp ihf ihm
    have hiota := RawConv.iota (T := T) (Γ := Γ) (pre := closListToExpr pre) (k := k) (cus := cus)
      (cargs := closListToExpr cargs) (extra := []) hrec hrule hlen
      (by rw [closListToExpr_length]; exact hpren)
      (by rw [closListToExpr_length]; exact hcargn)
    simp only [List.append_nil, closListToExpr_append, closListToExpr_take, closListToExpr_drop] at ihr hiota
    exact RawConv.trans happ (RawConv.trans hiota ihr)
  | ρ, .proj s idx e, _,
    @EvalClos.projStruct _ _ _ _ _ k _ cus cargs info fieldVal _ he hstr hget hforce => by
    have ihe := evalClos_sound he
    have ihf := forceClos_sound hforce
    simp only [ClosVal.toExpr] at ihe
    have hgetExpr : (closListToExpr cargs)[info.nparams + idx]? = some fieldVal.toExpr := by
      rw [closListToExpr_getElem?, hget]; rfl
    exact RawConv.trans (RawConv.congProj ihe)
      (RawConv.trans (RawConv.projStruct hstr hgetExpr) ihf)
  | _, .proj _ _ _, _, .projNeut he =>
    RawConv.congProj (evalClos_sound he)
end

mutual
/-- **Grégoire–Leroy Closure Readback Equivalence (`ClosEquiv`):**
Compares `ClosVal`s structurally (with `O(1)` unforced thunk equality `sameDenotation`, binder
readback under fresh `.neut (.fvar x) []`, and `ProofIrrel`). -/
inductive ClosEquiv (T : TCtx) : LCtx → ClosVal → ClosVal → Prop where
  | sameDenotation {Γ : LCtx} {v₁ v₂ : ClosVal} :
      v₁.toExpr = v₂.toExpr →
      ClosEquiv T Γ v₁ v₂
  | symm {Γ : LCtx} {v₁ v₂ : ClosVal} :
      ClosEquiv T Γ v₁ v₂ →
      ClosEquiv T Γ v₂ v₁
  | trans {Γ : LCtx} {v₁ v₂ v₃ : ClosVal} :
      ClosEquiv T Γ v₁ v₂ →
      ClosEquiv T Γ v₂ v₃ →
      ClosEquiv T Γ v₁ v₃
  | litEq {Γ : LCtx} {n : Nat} :
      ClosEquiv T Γ (.litNat n) (.litNat n)
  | ctorEq {Γ : LCtx} {c : Nat} {us₁ us₂ : List Level} {args₁ args₂ : List ClosVal} :
      Level.equivList us₁ us₂ = true →
      ClosEquivList T Γ args₁ args₂ →
      ClosEquiv T Γ (.ctor c us₁ args₁) (.ctor c us₂ args₂)
  | neutEq {Γ : LCtx} {h₁ h₂ : Expr} {args₁ args₂ : List ClosVal} :
      RawConv T Γ h₁ h₂ →
      ClosEquivList T Γ args₁ args₂ →
      ClosEquiv T Γ (.neut h₁ args₁) (.neut h₂ args₂)
  | forceBoth {Γ : LCtx} {t₁ t₂ v₁ v₂ : ClosVal} :
      ForceClos T Γ t₁ v₁ →
      ForceClos T Γ t₂ v₂ →
      ClosEquiv T Γ v₁ v₂ →
      ClosEquiv T Γ t₁ t₂
  | closLam {Γ : LCtx} {x : Nat} {ty₁ body₁ ty₂ body₂ : Expr} {ρ₁ ρ₂ : List ClosVal}
      {vA₁ vA₂ vb₁ vb₂ : ClosVal} :
      Γ.fresh x = true →
      (psubst 1 (closListToExpr ρ₁) body₁).bvarRange ≤ 1 →
      (psubst 1 (closListToExpr ρ₂) body₂).bvarRange ≤ 1 →
      (psubst 1 (closListToExpr ρ₁) body₁).hasFVarId x = false →
      (psubst 1 (closListToExpr ρ₂) body₂).hasFVarId x = false →
      EvalClos T Γ ρ₁ ty₁ vA₁ →
      EvalClos T Γ ρ₂ ty₂ vA₂ →
      ClosEquiv T Γ vA₁ vA₂ →
      EvalClos T (.cdecl x (psubst 0 (closListToExpr ρ₁) ty₁) :: Γ)
        (.neut (.fvar x) [] :: ρ₁) body₁ vb₁ →
      EvalClos T (.cdecl x (psubst 0 (closListToExpr ρ₁) ty₁) :: Γ)
        (.neut (.fvar x) [] :: ρ₂) body₂ vb₂ →
      ClosEquiv T (.cdecl x (psubst 0 (closListToExpr ρ₁) ty₁) :: Γ) vb₁ vb₂ →
      ClosEquiv T Γ (.clos ty₁ body₁ ρ₁) (.clos ty₂ body₂ ρ₂)
  | proofIrrel {Γ : LCtx} {P : Expr} {v₁ v₂ : ClosVal} :
      HasType T Γ P (.sort .zero) →
      HasType T Γ v₁.toExpr P →
      HasType T Γ v₂.toExpr P →
      ClosEquiv T Γ v₁ v₂

inductive ClosEquivList (T : TCtx) : LCtx → List ClosVal → List ClosVal → Prop where
  | nil {Γ : LCtx} : ClosEquivList T Γ [] []
  | cons {Γ : LCtx} {v₁ v₂ : ClosVal} {vs₁ vs₂ : List ClosVal} :
      ClosEquiv T Γ v₁ v₂ →
      ClosEquivList T Γ vs₁ vs₂ →
      ClosEquivList T Γ (v₁ :: vs₁) (v₂ :: vs₂)
end

mutual
theorem closEquiv_sound {T : TCtx} :
    ∀ {Γ : LCtx} {v₁ v₂ : ClosVal},
      ClosEquiv T Γ v₁ v₂ →
      RawConv T Γ v₁.toExpr v₂.toExpr
  | _, _, _, .sameDenotation h => h ▸ RawConv.refl
  | _, _, _, .symm h => RawConv.symm (closEquiv_sound h)
  | _, _, _, .trans h₁ h₂ => RawConv.trans (closEquiv_sound h₁) (closEquiv_sound h₂)
  | _, _, _, .litEq => RawConv.refl
  | _, _, _, .ctorEq hlvls hargs =>
    RawConv.mkApps (RawConv.constLevels hlvls) (closEquivList_sound hargs)
  | _, _, _, .neutEq hhead hargs =>
    RawConv.mkApps hhead (closEquivList_sound hargs)
  | _, _, _, .forceBoth hf₁ hf₂ heq =>
    RawConv.trans (forceClos_sound hf₁)
      (RawConv.trans (closEquiv_sound heq) (RawConv.symm (forceClos_sound hf₂)))
  | _, _, _, .closLam hfresh hr₁ hr₂ hfv₁ hfv₂ hevA₁ hevA₂ heqA hevb₁ hevb₂ heqb => by
    have hDom : RawConv T _ (psubst 0 _ _) (psubst 0 _ _) :=
      RawConv.trans (evalClos_sound hevA₁)
        (RawConv.trans (closEquiv_sound heqA) (RawConv.symm (evalClos_sound hevA₂)))
    have hb₁ := evalClos_sound hevb₁
    have hb₂ := evalClos_sound hevb₂
    simp only [closListToExpr_cons, ClosVal.toExpr, closListToExpr_nil, Expr.mkApps] at hb₁ hb₂
    rw [← instAt_psubst_succ (.fvar _) _ _ 0] at hb₁ hb₂
    have hBody := RawConv.trans hb₁ (RawConv.trans (closEquiv_sound heqb) (RawConv.symm hb₂))
    have hCong := RawConv.congLam hfresh hDom hBody
    rw [abstractAt_instAt_cancel _ _ 0 hr₁ hfv₁,
        abstractAt_instAt_cancel _ _ 0 hr₂ hfv₂] at hCong
    exact hCong
  | _, _, _, .proofIrrel hP h₁ h₂ => RawConv.proofIrrel hP h₁ h₂

theorem closEquivList_sound {T : TCtx} :
    ∀ {Γ : LCtx} {vs₁ vs₂ : List ClosVal},
      ClosEquivList T Γ vs₁ vs₂ →
      RawConvList T Γ (closListToExpr vs₁) (closListToExpr vs₂)
  | _, [], [], .nil => RawConvList.nil
  | _, _ :: _, _ :: _, .cons h hs =>
    RawConvList.cons (closEquiv_sound h) (closEquivList_sound hs)
end

/-- If `e₁` evaluates over arena closures (with Clairvoyant demand-bit skipping) to `v₁`, `e₂` to
`v₂`, and `ClosEquiv T Γ v₁ v₂` holds, then untyped computation joins `e₁` and `e₂`. This is not an
equation of the kernel: `e₁` and `e₂` need not be typed. -/
theorem evalClos_rawConv_sound (T : TCtx) (Γ : LCtx) {e₁ e₂ : Expr} {v₁ v₂ : ClosVal}
    (hev₁ : EvalClos T Γ [] e₁ v₁)
    (hev₂ : EvalClos T Γ [] e₂ v₂)
    (heq  : ClosEquiv T Γ v₁ v₂) :
    RawConv T Γ e₁ e₂ := by
  have h₁ := evalClos_sound hev₁
  have h₂ := evalClos_sound hev₂
  rw [closListToExpr_nil, psubst_nil] at h₁ h₂
  exact RawConv.trans h₁ (RawConv.trans (closEquiv_sound heq) (RawConv.symm h₂))

/-! ### 0-Sponge `SemDsl` CEK Closure-Step Region (`zlClosEvalSrc`) & `sem_vcgen` Proof -/

/-- Declarative 64-bit CEK closure-step instruction word (`ClosStepCmd`):
* `op`       (`8` bits, `[0..8)`):
  - `0` = `CLOS_DONE`: terminal step returning current `envPtr`;
  - `1` = `CLOS_BETA_SKIP`: Clairvoyant `demand == 0` β-step — prepend `(VAL_SKIPPED, envPtr)`
          via 2-word `consAllocW` (`0` sponges, `0` evaluation!) and advance via `callNextW`;
  - `2` = `CLOS_BETA_THUNK`: Clairvoyant `demand == 1` β-step — prepend `(auxExpr, envPtr)`
          via 2-word `consAllocW` and advance via `callNextW`;
  - `3` = `CLOS_BVAR0`: read head binding `(valTagWord, valPayload)` of `envPtr` via `consReadW`,
          **trap if `valTagWord == VAL_SKIPPED (4)`** (enforcing `skipped_blocks_force` in hardware!),
          and return `valPayload`.
* `demand`   (`8` bits, `[8..16)`): Clairvoyant demand oracle bit (`0` or `1`)
* `reserved` (`16` bits, `[16..32)`): must be `0` (asserted automatically by `ClosStepCmd.unpackW`)
* `auxExpr`  (`32` bits, `[32..64)`): `exprCertArr` / thunk header handle -/
sem_packed ClosStepCmd where
  op       : 8
  demand   : 8
  reserved : 16
  auxExpr  : 32

@[inline] def ptrAsU64 (p : W .consPtr) : W .u64 := ⟨p.id⟩
@[inline] def u64AsPtr (w : W .u64) : W .consPtr := ⟨w.id⟩

/-- 0-sponge `SemDsl` CEK closure-step region:
`arg0 = envPtr` (2-word `consAlloc` environment chain), `arg1 = packedCmd` (`ClosStepCmd`). -/
def zlClosEvalProg : SemM (W .u64) := do
  let envPtr    ← arg0W
  let packedCmd ← arg1W
  let z         ← constW 0#64
  let one       ← constW 1#64
  let selfId    ← constW 22#64
  let skipTag   ← constW 4#64
  let cmd       ← ClosStepCmd.unpackW packedCmd
  sem_match_tag cmd.op with
  | 0#64 => do
      requireEqW cmd.demand z
      return envPtr
  | 1#64 => do
      requireEqW cmd.demand z
      let envNext ← consAllocW skipTag envPtr
      callNextW selfId (ptrAsU64 envNext) z
  | 2#64 => do
      requireEqW cmd.demand one
      let envNext ← consAllocW cmd.auxExpr envPtr
      callNextW selfId (ptrAsU64 envNext) z
  | 3#64 => do
      requireEqW cmd.demand z
      let (valTagWord, valPayload) ← consReadW (u64AsPtr envPtr)
      let isSkipped  ← (valTagWord === skipTag)
      let notSkipped ← ~w isSkipped
      requireW notSkipped
      return valPayload

/-- Compiled 0-sponge `SemSrc` region (`regionId = 22`, `"clos_eval"`, `cost = 1`). -/
def zlClosEvalSrc : SemSrc :=
  SemM.region 22 "clos_eval" 1 zlClosEvalProg

/-- Whether a `SemVm` instruction invokes any cryptographic sponge or 4-word hash record. -/
def isSpongeOrMulOp : SOp → Bool
  | .hash _ _ | .hashAl _ _ | .hashRead _ _ | .hashAlloc _ _ _ _ _ | .mul _ _ => true
  | _ => false

/-- **0-Sponge & 0-Multiplier Guarantee (`zlClosEval_zero_sponges`):**
`zlClosEvalSrc` executes exclusively 2-word `consRead`/`consAlloc` arena operations and adjacent
`callNext` transitions (`0` `TurboShake12` sponge calls, `0` `IntMul64Row`s). -/
theorem zlClosEval_zero_sponges :
    zlClosEvalSrc.ops.any isSpongeOrMulOp = false ∧
    (SemReg.compile zlClosEvalSrc).circuit.mulRows.length = 0 := by
  decide +kernel

/-- Pure functional postcondition of one non-trapping `zlClosEvalSrc` CEK step. -/
def ClosEvalStepSpec (envPtr packedCmd ret : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  ClosStepCmd.padOk packedCmd ∧
  let cmd := ClosStepCmd.unpack packedCmd
  (cmd.op = 0#64 ∧ cmd.demand = 0#64 ∧ ret = envPtr) ∨
  (cmd.op = 1#64 ∧ cmd.demand = 0#64 ∧
    ∃ rSkip, (.alloc [(4#64, envPtr)], rSkip) ∈ log) ∨
  (cmd.op = 2#64 ∧ cmd.demand = 1#64 ∧
    ∃ rThunk, (.alloc [(cmd.auxExpr, envPtr)], rThunk) ∈ log) ∨
  (cmd.op = 3#64 ∧ cmd.demand = 0#64 ∧
    ∃ rHdr, (.read envPtr, rHdr) ∈ log ∧
      ret = rHdr.getD 1 0#64 ∧
      rHdr.getD 0 0#64 ≠ 4#64)

private theorem zlClosEvalProg_wp (envPtr packedCmd : BitVec 64)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (h0 : V 0 = envPtr) (h1 : V 1 = packedCmd)
    (hlog0 : es₁.log = []) :
    SemWP V ⟨2⟩ true 3 es₁ zlClosEvalProg (fun retW _ esF =>
      ClosEvalStepSpec envPtr packedCmd (V retW.id) esF.log) := by
  dsimp only [zlClosEvalProg, ClosStepCmd.unpackW, ptrAsU64, u64AsPtr]
  sem_vcgen
  dsimp only [ClosEvalStepSpec, ClosStepCmd.padOk, ClosStepCmd.unpack]
  refine ⟨by assumption, ?_⟩
  rcases ‹((_ ∨ _) ∨ _) ∨ _› with ((h0_op | h1_op) | h2_op) | h3_op
  · exact Or.inl (by simp_all)
  · have : extractField64 0 8 packedCmd ≠ 0#64 := by rw [h1_op]; decide
    refine Or.inr (Or.inl ?_)
    simp_all
    obtain ⟨_, _, _⟩ := ‹∃ _, _›
    simp_all
  · have : extractField64 0 8 packedCmd ≠ 0#64 := by rw [h2_op]; decide
    have : extractField64 0 8 packedCmd ≠ 1#64 := by rw [h2_op]; decide
    refine Or.inr (Or.inr (Or.inl ?_))
    simp_all
    obtain ⟨_, _, _⟩ := ‹∃ _, _›
    simp_all
  · have : extractField64 0 8 packedCmd ≠ 0#64 := by rw [h3_op]; decide
    have : extractField64 0 8 packedCmd ≠ 1#64 := by rw [h3_op]; decide
    have : extractField64 0 8 packedCmd ≠ 2#64 := by rw [h3_op]; decide
    exact Or.inr (Or.inr (Or.inr (by simp_all)))

/-- **`zlClosEval_eval_sound` — Discharged cleanly via `sem_vcgen`!** -/
theorem zlClosEval_eval_sound (envPtr packedCmd fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlClosEvalSrc envPtr packedCmd fuelIn [] rs).status = 0#64) :
    let out := evalSrc zlClosEvalSrc envPtr packedCmd fuelIn [] rs
    ClosEvalStepSpec envPtr packedCmd out.ret out.log :=
  (SemM.evalSrc_wp 22 "clos_eval" 1 zlClosEvalProg envPtr packedCmd fuelIn rs
    (fun ret log => ClosEvalStepSpec envPtr packedCmd ret log)
    (zlClosEvalProg_wp envPtr packedCmd)
    hok).2

/-- **End-to-End Compiled `WordCircuit` Soundness for `zlClosEvalSrc`:**
Any satisfying assignment `w` of `(SemReg.compile zlClosEvalSrc).circuit` on an enabled lane
(`w wEn = allOnes`) with `status = 0` satisfies `ClosEvalStepSpec`! -/
theorem zlClosEval_compiled_circuit_sound (w : Nat → BitVec 64)
    (hsat : (SemReg.compile zlClosEvalSrc).circuit.Sat w)
    (hen  : w wEn = BitVec.allOnes 64)
    (hok  : w (SemReg.compile zlClosEvalSrc).statusWord = 0#64) :
    ClosEvalStepSpec (w wArg0) (w wArg1)
      (w (SemReg.compile zlClosEvalSrc).ret0Word)
      ((SemReg.compile zlClosEvalSrc).effects.filterMap (portQR w)) :=
  (SemM.compiled_region_wp 22 "clos_eval" 1 (by decide) (by decide) zlClosEvalProg w hsat hen hok
    (ClosEvalStepSpec (w wArg0) (w wArg1))
    (zlClosEvalProg_wp (w wArg0) (w wArg1))).2

/-! ### Negative Falsifiability Teeth on `zlClosEvalSrc` -/

/-- **In-Circuit Clairvoyant Skip-Demand Trap (`tooth_closEval_skipped_demand_traps`):**
Executing `CLOS_BVAR0` (`op = 3`) when the head environment binding has tag `4#64` (`VAL_SKIPPED`)
provably traps (`status ≠ 0#64`), matching `skipped_blocks_force` in hardware! -/
theorem tooth_closEval_skipped_demand_traps
    (envPtr fuelIn : BitVec 64) (rs : List Reply)
    (hHeap : ∀ qr ∈ (evalSrc zlClosEvalSrc envPtr
      (ClosStepCmd.pack { op := 3#64, demand := 0#64, auxExpr := 0#64 })
      fuelIn [] rs).log,
      qr.1 = .read envPtr →
      qr.2.getD 0 0#64 = 4#64) :
    (evalSrc zlClosEvalSrc envPtr
      (ClosStepCmd.pack { op := 3#64, demand := 0#64, auxExpr := 0#64 })
      fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  let cmd := ClosStepCmd.pack { op := 3#64, demand := 0#64, auxExpr := 0#64 }
  have hspec := zlClosEval_eval_sound envPtr cmd fuelIn rs hok
  have hop : (ClosStepCmd.unpack cmd).op = 3#64 := by decide
  rcases hspec.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, rHdr, hmem, _, hvtag⟩
  · rw [hop] at h0; exact absurd h0 (by decide)
  · rw [hop] at h1; exact absurd h1 (by decide)
  · rw [hop] at h2; exact absurd h2 (by decide)
  · exact hvtag (hHeap (.read envPtr, rHdr) hmem rfl)

/-- Non-zero reserved bits in `ClosStepCmd` trap (`status ≠ 0#64`). -/
theorem tooth_closEval_bad_padding_traps (envPtr fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc zlClosEvalSrc envPtr (1#64 <<< 16) fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hpad := (zlClosEval_eval_sound envPtr (1#64 <<< 16) fuelIn rs hok).1
  unfold ClosStepCmd.padOk at hpad
  exact absurd hpad (by decide)

/-- Out-of-range CEK opcode (`op = 4`) traps via `sem_match_tag` exhaustiveness (`status ≠ 0#64`). -/
theorem tooth_closEval_unknown_op_traps (envPtr fuelIn : BitVec 64) (rs : List Reply) :
    let badCmd := ClosStepCmd.pack { op := 4#64, demand := 0#64, auxExpr := 0#64 }
    (evalSrc zlClosEvalSrc envPtr badCmd fuelIn [] rs).status ≠ 0#64 := by
  intro badCmd hok
  have hspec := zlClosEval_eval_sound envPtr badCmd fuelIn rs hok
  have hop : (ClosStepCmd.unpack badCmd).op = 4#64 := by decide
  rcases hspec.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · rw [hop] at h0; exact absurd h0 (by decide)
  · rw [hop] at h1; exact absurd h1 (by decide)
  · rw [hop] at h2; exact absurd h2 (by decide)
  · rw [hop] at h3; exact absurd h3 (by decide)

end PanZk.ZkLean.ClosureNbeAndPropErasure

#assert_std_axioms
  PanZk.ZkLean.ClosureNbeAndPropErasure.hasFVarId_implies_fvarBloom_bit
  PanZk.ZkLean.ClosureNbeAndPropErasure.fvarBloom_zero_implies_not_free
  PanZk.ZkLean.ClosureNbeAndPropErasure.fvarBloom_eq_zero_iff_not_hasFVar
  PanZk.ZkLean.ClosureNbeAndPropErasure.tooth_fvarBloom_prunes_where_fvb_fails
  PanZk.ZkLean.ClosureNbeAndPropErasure.zlBloomAbsKeep_eval_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.zTuple_wf
  PanZk.ZkLean.ClosureNbeAndPropErasure.zTuple_eval_eq
  PanZk.ZkLean.ClosureNbeAndPropErasure.zTuple_canonical
  PanZk.ZkLean.ClosureNbeAndPropErasure.swar128OfLevel_eq_pack
  PanZk.ZkLean.ClosureNbeAndPropErasure.level_equiv_iff_swar128_eq
  PanZk.ZkLean.ClosureNbeAndPropErasure.zlLevelSwar128Eq_eval_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.defEq_closed
  PanZk.ZkLean.ClosureNbeAndPropErasure.hasType_closed
  PanZk.ZkLean.ClosureNbeAndPropErasure.teethE_closed
  PanZk.ZkLean.ClosureNbeAndPropErasure.inhabited_mp
  PanZk.ZkLean.ClosureNbeAndPropErasure.inhabited_forall_intro
  PanZk.ZkLean.ClosureNbeAndPropErasure.inhabited_cite_telescope
  PanZk.ZkLean.ClosureNbeAndPropErasure.teethE_hasStdEq
  PanZk.ZkLean.ClosureNbeAndPropErasure.inhabited_prop_eq_mp
  PanZk.ZkLean.ClosureNbeAndPropErasure.inhabited_prop_eq_chain
  PanZk.ZkLean.ClosureNbeAndPropErasure.tooth_fordism_data_witness_cannot_erase
  PanZk.ZkLean.ClosureNbeAndPropErasure.phiGoal_zero_provable
  PanZk.ZkLean.ClosureNbeAndPropErasure.phiGoal_one_derives_false
  PanZk.ZkLean.ClosureNbeAndPropErasure.instAt_psubst_succ
  PanZk.ZkLean.ClosureNbeAndPropErasure.abstractAt_instAt_cancel
  PanZk.ZkLean.ClosureNbeAndPropErasure.skipped_blocks_force
  PanZk.ZkLean.ClosureNbeAndPropErasure.clairvoyant_beta_skip_unused
  PanZk.ZkLean.ClosureNbeAndPropErasure.demanded_arg_not_skipped
  PanZk.ZkLean.ClosureNbeAndPropErasure.evalClos_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.closEquiv_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.evalClos_rawConv_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.zlClosEval_zero_sponges
  PanZk.ZkLean.ClosureNbeAndPropErasure.zlClosEval_eval_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.zlClosEval_compiled_circuit_sound
  PanZk.ZkLean.ClosureNbeAndPropErasure.tooth_closEval_skipped_demand_traps
  PanZk.ZkLean.ClosureNbeAndPropErasure.tooth_closEval_bad_padding_traps
  PanZk.ZkLean.ClosureNbeAndPropErasure.tooth_closEval_unknown_op_traps
