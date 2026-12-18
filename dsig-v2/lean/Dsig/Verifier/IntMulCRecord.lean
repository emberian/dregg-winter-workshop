import Dsig.Compiler.Trace
import Dsig.Verifier.IntMulCSound
import Dsig.Verifier.WiringCRecord

/-! # The compiled multiplier receiver as a straight-line program

`Dsig.Verifier.IntMulC.receive` reads the statement's words and `UInt64` arguments for its
control flow and never a field value (it calls no `isZero`). So for a fixed statement it is a
straight-line program in the operations, with the transcript's received values and challenges as
inputs and its `assertZero` values as outputs beside its results. This module records it, in the
form of `Dsig.Verifier.WiringCRecord`.

* `Hom φ ψ`: a map of handles and of tokens that commutes with every operation of
  `IntMulC.Ops` (the scratch list, `recv`, `draw` and `assertZero` included) and reads the same
  words. Each definition of `IntMulC` is carried through it (`*_hom`), up to `receive_hom`
  (proved one `let` at a time: `extract_lets`, then the hom lemma of each operation).
* `instTree w`: the recording instance on `WiringCRecord.TreeOf w`, its token `RTok` the scratch
  list of trees, the draws so far and the asserted trees. `recv` pushes the leaves
  `recv tag d i`, `draw` the leaf `draw d`, `gpow` and `basis` the constants `cst 0 o 0` and
  `cst 1 t j`, `frob` a Frobenius power.
* `evalHom`: tree evaluation is a `Hom` to `IntMulCSound.model` at an environment the leaves
  read (`AtEnv`: prover messages, challenges, constants); a token maps to its trees' values, its
  draws and whether every asserted tree is zero (`evalTok`).
* `recordReceive w`: `Trace.linearizeAll` of the asserted trees, then the outputs (the last
  `outCount w` entries).
* `recordReceive_ok`: **for every environment**, the model run of `receive` has every
  `assertZero` hold iff every asserted register replays to zero; `recordReceive_out`: the
  output registers replay to the model run's outputs. Hypothesis: `AtEnv`.
-/

namespace Dsig.Verifier.IntMulCRecord

open Dsig.Verifier.IntMulC

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- A map between two instances that commutes with every operation the receiver uses and reads
    the same words. -/
structure Hom {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop where
  mul : ∀ a b, φ (Ops.mul a b) = Ops.mul (φ a) (φ b)
  add : ∀ a b, φ (Ops.add a b) = Ops.add (φ a) (φ b)
  sub : ∀ a b, φ (Ops.sub a b) = Ops.sub (φ a) (φ b)
  zero : φ (Ops.zero (H := H₁)) = Ops.zero
  one : φ (Ops.one (H := H₁)) = Ops.one
  frob : ∀ h j, φ (Ops.frob h j) = Ops.frob (φ h) j
  gpow : ∀ o, φ (Ops.gpow (H := H₁) o) = Ops.gpow o
  basis : ∀ t j, φ (Ops.basis (H := H₁) t j) = Ops.basis t j
  eqIdx : ∀ t b n i, φ (Ops.eqIdx t b n i) = Ops.eqIdx (H := H₂) (ψ t) b n i
  word : ∀ i, Ops.word H₁ i = Ops.word H₂ i
  push : ∀ t h, ψ (Ops.push t h) = Ops.push (ψ t) (φ h)
  get : ∀ t i, φ (Ops.get t i) = Ops.get (ψ t) i
  len : ∀ t, Ops.len (H := H₂) (ψ t) = Ops.len (H := H₁) t
  recv : ∀ t tag k, ψ (Ops.recv (H := H₁) t tag k) = Ops.recv (H := H₂) (ψ t) tag k
  draw : ∀ t, ψ (Ops.draw (H := H₁) t) = Ops.draw (H := H₂) (ψ t)
  assertZero : ∀ t h, ψ (Ops.assertZero t h) = Ops.assertZero (ψ t) (φ h)

theorem loop_unfold {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc = if i < n then loop n f (i + 1) (f acc i) else acc := by
  conv => lhs; rw [loop]
  by_cases h : i < n <;> simp [h]

/-- `g` carried through a loop whose step `g` commutes with. -/
theorem loop_map {α β : Type} (g : α → β) (n : UInt64) (f : α → UInt64 → α) (f' : β → UInt64 → β)
    (h : ∀ a i, g (f a i) = f' (g a) i) (i : UInt64) (acc : α) (acc' : β) (ha : g acc = acc') :
    g (loop n f i acc) = loop n f' i acc' := by
  subst ha
  induction i, acc using loop.induct n f with
  | case1 i acc hi ih =>
    rw [loop_unfold n f i acc, loop_unfold n f' i (g acc)]
    simp only [hi, ↓reduceIte, ih, h]
  | case2 i acc hi =>
    rw [loop_unfold n f i acc, loop_unfold n f' i (g acc)]
    simp only [hi, ↓reduceIte]

/-- A loop over numbers whose step does not depend on the instance. -/
theorem loop_congr {α : Type} (n : UInt64) (f f' : α → UInt64 → α) (h : ∀ a i, f a i = f' a i)
    (i : UInt64) (acc : α) : loop n f i acc = loop n f' i acc := by
  rw [show f = f' from funext fun a => funext fun i => h a i]

section hom

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

local infixl:65 " ⊞ " => Ops.add
local infixl:65 " ⊟ " => Ops.sub
local infixl:70 " ⊠ " => Ops.mul

/-! ## Handles, the scratch list and the kernels -/

theorem zero_hom : φ (IntMulC.zero (H := H₁)) = IntMulC.zero := hφ.zero
theorem one_hom : φ (IntMulC.one (H := H₁)) = IntMulC.one := hφ.one

theorem top_hom (t : T₁) : φ (top (H := H₁) t) = top (H := H₂) (ψ t) := by
  unfold top; rw [hφ.get, hφ.len]

theorem sum_hom (n : UInt64) (f : UInt64 → H₁) : φ (sum n f) = sum n fun i => φ (f i) := by
  unfold sum
  exact loop_map φ n _ _ (fun a i => hφ.add a (f i)) 0 _ _ (zero_hom hφ)

theorem pushAll_hom (t : T₁) (n : UInt64) (f : T₁ → UInt64 → H₁) (f' : T₂ → UInt64 → H₂)
    (hf : ∀ t i, φ (f t i) = f' (ψ t) i) : ψ (pushAll t n f) = pushAll (ψ t) n f' := by
  unfold pushAll
  exact loop_map ψ n _ _ (fun a i => by rw [hφ.push, hf]) 0 _ _ rfl

theorem eqBit_hom (a b : H₁) : φ (IntMulC.eqBit a b) = IntMulC.eqBit (φ a) (φ b) := by
  unfold IntMulC.eqBit; simp only [hφ.add, hφ.mul, hφ.sub, one_hom hφ]

theorem eqTerm_hom (t : T₁) (xb yb k : UInt64) : φ (eqTerm t xb yb k) = eqTerm (H := H₂) (ψ t) xb yb k := by
  unfold eqTerm; simp only [eqBit_hom hφ, hφ.get]

theorem eqFrom_hom (t : T₁) (xb yb k : UInt64) (acc : H₁) :
    φ (eqFrom t xb yb k acc) = eqFrom (ψ t) xb yb k (φ acc) := by
  conv => lhs; rw [eqFrom]
  conv => rhs; rw [eqFrom]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte, eqFrom_hom t xb yb (k - 1), hφ.mul, eqTerm_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

theorem eqPts_hom (t : T₁) (xb yb n : UInt64) : φ (eqPts t xb yb n) = eqPts (H := H₂) (ψ t) xb yb n := by
  unfold eqPts; rw [eqFrom_hom hφ, one_hom hφ]

theorem colFold_hom (t : T₁) (rb kv cb len : UInt64) :
    ψ (colFold (H := H₁) t rb kv cb len) = colFold (H := H₂) (ψ t) rb kv cb len := by
  unfold colFold; simp only [hφ.push, sum_hom hφ, hφ.mul, hφ.add, hφ.eqIdx, hφ.get, one_hom hφ]

theorem frobSum_hom (t : T₁) (gb kb c0 cb lb : UInt64) :
    ψ (frobSum (H := H₁) t gb kb c0 cb lb) = frobSum (H := H₂) (ψ t) gb kb c0 cb lb := by
  unfold frobSum; simp only [hφ.push, sum_hom hφ, hφ.mul, hφ.frob, hφ.eqIdx, hφ.get]

theorem twistBlock_hom (t : T₁) (cur r2b n : UInt64) :
    ψ (twistBlock (H := H₁) t cur r2b n) = twistBlock (H := H₂) (ψ t) cur r2b n := by
  unfold twistBlock; rw [hφ.push, eqPts_hom hφ]

theorem twistTab_hom (t : T₁) (r1b r2b n J : UInt64) :
    ψ (twistTab (H := H₁) t r1b r2b n J) = twistTab (H := H₂) (ψ t) r1b r2b n J := by
  unfold twistTab
  simp only [hφ.len]
  refine loop_map ψ J _ _ (fun a j => ?_) 0 _ _ rfl
  rw [twistBlock_hom hφ]
  congr 1
  exact pushAll_hom hφ _ _ _ _ (fun t i => by simp only [apply_ite φ, hφ.get, hφ.mul])

theorem twistAt_hom (t : T₁) (tb n j : UInt64) : φ (twistAt (H := H₁) t tb n j) = twistAt (H := H₂) (ψ t) tb n j := by
  unfold twistAt; rw [hφ.get]

theorem wCols_hom (t : T₁) (gb kb c0 lb tb n : UInt64) :
    ψ (wCols (H := H₁) t gb kb c0 lb tb n) = wCols (H := H₂) (ψ t) gb kb c0 lb tb n := by
  unfold wCols
  exact pushAll_hom hφ _ _ _ _ (fun t i => by rw [hφ.mul, hφ.eqIdx, twistAt_hom hφ])

theorem powTab_hom (t : T₁) (h0 : H₁) (cnt : UInt64) :
    ψ (powTab t h0 cnt) = powTab (ψ t) (φ h0) cnt := by
  unfold powTab
  simp only [hφ.len]
  exact pushAll_hom hφ _ _ _ _ (fun t i => by simp only [apply_ite φ, hφ.get, hφ.mul])

theorem runFold_hom (t : T₁) (th eb W : UInt64) (cf : T₁ → UInt64 → H₁) (cf' : T₂ → UInt64 → H₂)
    (hcf : ∀ t i, φ (cf t i) = cf' (ψ t) i) :
    ψ (runFold t th eb W cf) = runFold (ψ t) th eb W cf' := by
  unfold runFold
  exact pushAll_hom hφ _ _ _ _ (fun t u => by simp only [sum_hom hφ, hφ.mul, hφ.eqIdx, hφ.get, hcf])

theorem runA_hom (t : T₁) (th eb rb ka wo la lb W : UInt64) :
    ψ (runA (H := H₁) t th eb rb ka wo la lb W) = runA (H := H₂) (ψ t) th eb rb ka wo la lb W := by
  unfold runA
  simp only [hφ.len]
  rw [← hφ.gpow, ← hφ.frob, ← powTab_hom hφ]
  exact runFold_hom hφ _ _ _ _ _ _ (fun t s => by
    simp only [apply_ite φ, hφ.mul, hφ.eqIdx, hφ.add, hφ.get, one_hom hφ, zero_hom hφ])

theorem runB_hom (t : T₁) (th eb wb lb W : UInt64) :
    ψ (runB (H := H₁) t th eb wb lb W) = runB (H := H₂) (ψ t) th eb wb lb W := by
  unfold runB
  exact runFold_hom hφ _ _ _ _ _ _ (fun t s => by simp only [apply_ite φ, hφ.get, zero_hom hφ])

theorem runC_hom (t : T₁) (th eb rb kc wo leaf lc W : UInt64) :
    ψ (runC (H := H₁) t th eb rb kc wo leaf lc W) = runC (H := H₂) (ψ t) th eb rb kc wo leaf lc W := by
  unfold runC
  simp only [hφ.len]
  rw [← hφ.gpow, ← powTab_hom hφ]
  exact runFold_hom hφ _ _ _ _ _ _ (fun t s => by
    simp only [apply_ite φ, hφ.mul, hφ.eqIdx, hφ.add, hφ.get, one_hom hφ, zero_hom hφ])

theorem basisTab_hom (t : T₁) (th d J : UInt64) :
    ψ (basisTab (H := H₁) t th d J) = basisTab (H := H₂) (ψ t) th d J := by
  unfold basisTab
  refine loop_map ψ J _ _ (fun a j => ?_) 0 _ _ rfl
  exact pushAll_hom hφ _ _ _ _ (fun t u => by simp only [sum_hom hφ, hφ.mul, hφ.eqIdx, hφ.basis])

theorem maskCols_hom (t : T₁) (bt d eA eC rb kv i0 gb kb c0 lb : UInt64) :
    ψ (maskCols (H := H₁) t bt d eA eC rb kv i0 gb kb c0 lb) = maskCols (H := H₂) (ψ t) bt d eA eC rb kv i0 gb kb c0 lb := by
  unfold maskCols
  refine loop_map ψ lb _ _ (fun a i => ?_) 0 _ _ rfl
  exact pushAll_hom hφ _ _ _ _ (fun t u => by simp only [hφ.add, hφ.mul, hφ.eqIdx, hφ.get])

theorem gatherListed_hom (t : T₁) (rw m xb nr count rat stride off W wb : UInt64) :
    ψ (gatherListed (H := H₁) t rw m xb nr count rat stride off W wb) =
      gatherListed (H := H₂) (ψ t) rw m xb nr count rat stride off W wb := by
  unfold gatherListed; simp only [hφ.push, sum_hom hφ, hφ.mul, hφ.get, hφ.eqIdx, hφ.word]

theorem gatherStrided_hom (t : T₁) (rw m s i hi xb nr P tat rowW off W wb : UInt64) :
    ψ (gatherStrided (H := H₁) t rw m s i hi xb nr P tat rowW off W wb) =
      gatherStrided (H := H₂) (ψ t) rw m s i hi xb nr P tat rowW off W wb := by
  unfold gatherStrided
  simp only [hφ.push, sum_hom hφ, hφ.mul, hφ.get, hφ.eqIdx, hφ.word, eqPts_hom hφ]

theorem maskGather_hom (t : T₁) (rm mm wm cnt : UInt64) :
    ψ (maskGather (H := H₁) t rm mm wm cnt) = maskGather (H := H₂) (ψ t) rm mm wm cnt := by
  unfold maskGather; simp only [hφ.push, sum_hom hφ, hφ.mul, hφ.get, hφ.eqIdx]

/-! ## The statement's words -/

theorem rd_hom (i : UInt64) : rd H₁ i = rd H₂ i := hφ.word i

theorem prodFrom_hom (g k : UInt64) : prodFrom H₁ g k = prodFrom H₂ g k := by
  conv => lhs; rw [prodFrom]
  conv => rhs; rw [prodFrom]
  by_cases h : g < gOf H₂
  · have h' : g < gOf H₁ := by simpa only [gOf, rd_hom hφ] using h
    simp only [h, h', ↓reduceDIte, kOf, grp, rd_hom hφ, prodFrom_hom (g + 1)]
    rfl
  · have h' : ¬ g < gOf H₁ := by simpa only [gOf, rd_hom hφ] using h
    simp only [h, h', ↓reduceDIte]
termination_by (gOf H₂ - g).toNat
decreasing_by exact sub_succ_lt h

/-- A tree's depth reads only the words (also as a function, which `maxW` takes). -/
theorem depthOf_fn_hom (second : Bool) : depthOf H₁ second = depthOf H₂ second := by
  funext k
  simp only [depthOf, kbG, kcG, lbG, lcG, grp, kOf, jOf, prodAt, laOf, lbOf, linAt, lcOf, rd_hom hφ,
    prodFrom_hom hφ]

/-- Every reading of the statement's words, unfolded to `rd` and read at `H₂`. -/
macro "words_hom" hφ:term : tactic => `(tactic|
  simp only [nOf, mOf, gOf, dOf, grp, cntOf, kOf, jOf, kindOf, atOf, sOf, iOf, hiOf, pOf, prodAt, laOf,
    lbOf, linAt, lcOf, lbG, lcG, kbG, kcG, lbMax, abWords, rowW, cOffIn, kTot, lbTot, kOff, cOff,
    depthOf_fn_hom $hφ, treesOf, dMax, colOf, runBits, runOff, twistPos, rank, active, rd_hom $hφ,
    prodFrom_hom $hφ] <;>
    try rfl)

theorem planOk_hom : planOk H₁ = planOk H₂ := by
  unfold planOk; words_hom hφ

/-! ## Rounds -/

theorem cubicNext_hom (claim c0 c2 c3 r : H₁) :
    φ (cubicNext claim c0 c2 c3 r) = cubicNext (φ claim) (φ c0) (φ c2) (φ c3) (φ r) := by
  unfold cubicNext; simp only [hφ.add, hφ.sub, hφ.mul, zero_hom hφ]

theorem quadNext_hom (claim c0 c2 r : H₁) :
    φ (quadNext claim c0 c2 r) = quadNext (φ claim) (φ c0) (φ c2) (φ r) := by
  unfold quadNext; simp only [hφ.add, hφ.sub, hφ.mul, zero_hom hφ]

theorem cubicRounds_hom (t : T₁) (claim : H₁) (vars tag : UInt64) :
    ψ (cubicRounds t claim vars tag) = cubicRounds (ψ t) (φ claim) vars tag := by
  unfold cubicRounds
  refine loop_map ψ vars _ _ (fun a i => ?_) 0 _ _ (hφ.push _ _)
  simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, cubicNext_hom hφ, hφ.get, top_hom hφ]

theorem quadRounds_hom (t : T₁) (claim : H₁) (vars tag : UInt64) :
    ψ (quadRounds t claim vars tag) = quadRounds (ψ t) (φ claim) vars tag := by
  unfold quadRounds
  refine loop_map ψ vars _ _ (fun a i => ?_) 0 _ _ (hφ.push _ _)
  simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, quadNext_hom hφ, hφ.get, top_hom hφ]

theorem pointOf_hom (t : T₁) (rb w vars : UInt64) :
    ψ (pointOf (H := H₁) t rb w vars) = pointOf (H := H₂) (ψ t) rb w vars := by
  unfold pointOf; exact pushAll_hom hφ _ _ _ _ (fun t i => hφ.get _ _)

/-! ## The batched tree reduction -/

theorem depthOf_hom (second : Bool) (k : UInt64) : depthOf H₁ second k = depthOf H₂ second k := by
  rw [depthOf_fn_hom hφ]

theorem active_hom (second : Bool) (l k : UInt64) : active (H := H₁) second l k = active (H := H₂) second l k := by
  simp only [active, depthOf_hom hφ]

theorem rank_hom (second : Bool) (l k : UInt64) : rank (H := H₁) second l k = rank (H := H₂) second l k := by
  simp only [rank, active_hom hφ]

theorem layer_hom (t : T₁) (second : Bool) (n nt D l : UInt64) :
    ψ (layer (H := H₁) t second n nt D l) = layer (H := H₂) (ψ t) second n nt D l := by
  unfold layer
  extract_lets s0 yB lpB t1 bH pwB t2 y rB t3 nA cB t4 ysB t5 e s t6 t7 lH npB t8 t9
    s0' yB' lpB' t1' bH' pwB' t2' y' rB' t3' nA' cB' t4' ysB' t5' e' s' t6' t7' lH' npB' t8' t9'
  have h1 : ψ t1 = t1' := hφ.draw t
  have hs0 : s0 = s0' := by simp only [s0, s0', hφ.len]
  have hyB : yB = yB' := by simp only [yB, yB', hs0]
  have hlpB : lpB = lpB' := by simp only [lpB, lpB', hyB]
  have hbH : bH = bH' := by simp only [bH, bH', ← h1, hφ.len]
  have hpwB : pwB = pwB' := by simp only [pwB, pwB', ← h1, hφ.len]
  have h2 : ψ t2 = t2' := by
    simp only [t2, t2']; rw [← h1]
    exact pushAll_hom hφ _ _ _ _ (fun t k => by simp only [apply_ite φ, one_hom hφ, hφ.mul, hφ.get, hbH, hpwB])
  have hy : φ y = y' := by
    simp only [y, y', sum_hom hφ, apply_ite φ, hφ.mul, hφ.get, h2, hpwB, hyB, zero_hom hφ, active_hom hφ]
  have hrB : rB = rB' := by simp only [rB, rB', ← h2, hφ.len]
  have h3 : ψ t3 = t3' := by simp only [t3, t3', cubicRounds_hom hφ, h2, hy]
  have hnA : nA = nA' := by simp only [nA, nA', active_hom hφ]
  have hcB : cB = cB' := by simp only [cB, cB', ← h3, hφ.len]
  have h4 : ψ t4 = t4' := by simp only [t4, t4', hφ.recv, h3, hnA]
  have hysB : ysB = ysB' := by simp only [ysB, ysB', ← h4, hφ.len]
  have h5 : ψ t5 = t5' := by simp only [t5, t5', pointOf_hom hφ, h4, hrB]
  have he : φ e = e' := by simp only [e, e', eqPts_hom hφ, h5, hs0, hysB]
  have hs : φ s = s' := by
    simp only [s, s', sum_hom hφ, apply_ite φ, hφ.mul, hφ.get, h5, hpwB, hcB, rank_hom hφ, active_hom hφ,
      zero_hom hφ]
  have h6 : ψ t6 = t6' := by simp only [t6, t6', hφ.assertZero, h5, hφ.sub, hφ.mul, top_hom hφ, h3, he, hs]
  have h7 : ψ t7 = t7' := by simp only [t7, t7', hφ.draw, h6]
  have hlH : lH = lH' := by simp only [lH, lH', ← h7, hφ.len]
  have hnpB : npB = npB' := by simp only [npB, npB', ← h7, hφ.len]
  have h8 : ψ t8 = t8' := by
    simp only [t8, t8']; rw [← h7]
    exact pushAll_hom hφ _ _ _ _ (fun t j => by simp only [apply_ite φ, hφ.get, hysB, hlH])
  have h9 : ψ t9 = t9' := by
    simp only [t9, t9']; rw [← h8]
    exact pushAll_hom hφ _ _ _ _ (fun t k => by
      simp only [apply_ite φ, hφ.get, hφ.add, hφ.mul, hφ.sub, hcB, hlH, hyB, rank_hom hφ, active_hom hφ])
  refine loop_map ψ nt _ _ (fun a k => ?_) 0 _ _ h9
  exact pushAll_hom hφ _ _ _ _ (fun t q => by
    simp only [apply_ite φ, hφ.get, zero_hom hφ, depthOf_hom hφ, hnpB, hlpB])

theorem layers_hom (second : Bool) (n nt D l : UInt64) (t : T₁) :
    ψ (layers (H := H₁) second n nt D l t) = layers (H := H₂) second n nt D l (ψ t) := by
  conv => lhs; rw [layers]
  conv => rhs; rw [layers]
  by_cases h : l < D
  · simp only [h, ↓reduceDIte]
    rw [layers_hom second n nt D (l + 1), layer_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (D - l).toNat
decreasing_by exact sub_succ_lt h

theorem batch_hom (t : T₁) (second : Bool) (pb yb div : UInt64) :
    ψ (batch (H := H₁) t second pb yb div) = batch (H := H₂) (ψ t) second pb yb div := by
  unfold batch
  extract_lets n nt D t1 t2 t3 n' nt' D' t1' t2' t3'
  have hn : n = n' := by simp only [n, n']; words_hom hφ
  have hnt : nt = nt' := by simp only [nt, nt']; words_hom hφ
  have hD : D = D' := by simp only [D, D']; words_hom hφ
  have h1 : ψ t1 = t1' := by
    simp only [t1, t1', hn]; exact pushAll_hom hφ _ _ _ _ (fun t j => hφ.get _ _)
  have h2 : ψ t2 = t2' := by
    simp only [t2, t2', hnt]; rw [← h1]; exact pushAll_hom hφ _ _ _ _ (fun t k => hφ.get _ _)
  have h3 : ψ t3 = t3' := by
    simp only [t3, t3', hnt, hn, hD]; rw [← h2]; exact pushAll_hom hφ _ _ _ _ (fun t k => zero_hom hφ)
  rw [layers_hom hφ, h3, hn, hnt, hD]

/-! ## The columns phase and the gathers -/

theorem wAll_hom (t : T₁) (sb0 n D0 gb kb r2b : UInt64) :
    ψ (wAll (H := H₁) t sb0 n D0 gb kb r2b) = wAll (H := H₂) (ψ t) sb0 n D0 gb kb r2b := by
  unfold wAll
  words_hom hφ
  simp only [← hφ.len]
  refine loop_map ψ _ _ _ (fun a g => ?_) 0 _ _ ?_
  · exact loop_map ψ _ _ _ (fun a' k => wCols_hom hφ _ _ _ _ _ _ _) 0 _ _ rfl
  · exact loop_map ψ _ _ _ (fun a' g => twistTab_hom hφ _ _ _ _ _) 0 _ _ rfl

theorem twistPublic_hom (t : T₁) (gb kb cb : UInt64) :
    ψ (twistPublic (H := H₁) t gb kb cb) = twistPublic (H := H₂) (ψ t) gb kb cb := by
  unfold twistPublic
  words_hom hφ
  refine loop_map ψ _ _ _ (fun a g => ?_) 0 _ _ (by rw [hφ.push, zero_hom hφ])
  exact loop_map ψ _ _ _ (fun a' k => by simp only [hφ.push, hφ.add, top_hom hφ, frobSum_hom hφ]) 0 _ _ rfl

theorem runWeights_hom (t : T₁) (sb0 sb1 wcB thB epB g r : UInt64) :
    ψ (runWeights (H := H₁) t sb0 sb1 wcB thB epB g r) = runWeights (H := H₂) (ψ t) sb0 sb1 wcB thB epB g r := by
  unfold runWeights
  words_hom hφ
  simp only [apply_ite ψ, runA_hom hφ, runB_hom hφ, runC_hom hφ]
  all_goals rfl

theorem gatherRun_hom (sb0 sb1 r2B wcB thB epB rwB : UInt64) (t : T₁) (g r : UInt64) :
    ψ (gatherRun (H := H₁) sb0 sb1 r2B wcB thB epB rwB t g r) =
      gatherRun (H := H₂) sb0 sb1 r2B wcB thB epB rwB (ψ t) g r := by
  unfold gatherRun
  words_hom hφ
  simp only [← hφ.len, apply_ite ψ, hφ.push, hφ.add, top_hom hφ, gatherListed_hom hφ, gatherStrided_hom hφ,
    runWeights_hom hφ]
  all_goals rfl

theorem omegaAt_hom (t : T₁) (sb0 sb1 r2B wcB thB epB rwB : UInt64) :
    ψ (omegaAt (H := H₁) t sb0 sb1 r2B wcB thB epB rwB) = omegaAt (H := H₂) (ψ t) sb0 sb1 r2B wcB thB epB rwB := by
  unfold omegaAt
  words_hom hφ
  refine loop_map ψ _ _ _ (fun a g => ?_) 0 _ _ (by rw [hφ.push, zero_hom hφ])
  exact loop_map ψ _ _ _ (fun a' r => gatherRun_hom hφ _ _ _ _ _ _ _ _ _ _) 0 _ _ rfl

theorem omegaMask_hom (t : T₁) (sb0 thB epB gB rmB : UInt64) :
    ψ (omegaMask (H := H₁) t sb0 thB epB gB rmB) = omegaMask (H := H₂) (ψ t) sb0 thB epB gB rmB := by
  unfold omegaMask
  words_hom hφ
  simp only [← hφ.len, maskGather_hom hφ, basisTab_hom hφ]
  congr 1
  refine loop_map ψ _ _ _ (fun a g => ?_) 0 _ _ (basisTab_hom hφ _ _ _ _)
  exact loop_map ψ _ _ _ (fun a' k => maskCols_hom hφ _ _ _ _ _ _ _ _ _ _ _ _) 0 _ _ rfl

/-! ## The receiver -/

/-- One `let` of the receiver: unfold it at both instances, push the map inward through the
    operations and the hom lemmas, rewrite with the equations of the `let`s before it. -/
macro "rstep " hφ:term:max x:ident x':ident : tactic => `(tactic| (
  simp only [$x:ident, $x':ident, *, ($hφ).draw, ($hφ).recv, ($hφ).push, ($hφ).assertZero, ($hφ).get,
    ($hφ).add, ($hφ).sub, ($hφ).mul, ← ($hφ).len, top_hom $hφ, one_hom $hφ, zero_hom $hφ, sum_hom $hφ,
    batch_hom $hφ, cubicRounds_hom $hφ, quadRounds_hom $hφ, pointOf_hom $hφ, wAll_hom $hφ,
    twistPublic_hom $hφ, omegaAt_hom $hφ, omegaMask_hom $hφ]
  all_goals words_hom $hφ))

/-- **The receiver is straight-line in the operations.** One equation per `let` of `receive`
    (`extract_lets`), each closed by the hom lemma of its operation and the equations before it. -/
theorem receive_hom (t : T₁) : ψ (receive (H := H₁) t) = receive (H := H₂) (ψ t) := by
  unfold receive
  rw [planOk_hom hφ]
  split
  · rw [hφ.assertZero, one_hom hφ]
  extract_lets n m gN kN lb kb mm r0B t1 y0B t2 t3 d0 sb0 csB t4 vaB t5 gB t6 qB t7 t8 frB t9 r2B t10 fiB t11
    tb0 t12 wcB wSum abSum t13 t14 d1 sb1 ng etaH t15 epB t16 target bitB t17 thB t18 fH fmB t19 grB t20 rwB
    t21 svB t22 t23 t24 mrB t25 rmB t26 mvB t27 t28 t29 t30 t31 t32
    n' m' gN' kN' lb' kb' mm' r0B' t1' y0B' t2' t3' d0' sb0' csB' t4' vaB' t5' gB' t6' qB' t7' t8' frB' t9'
    r2B' t10' fiB' t11' tb0' t12' wcB' wSum' abSum' t13' t14' d1' sb1' ng' etaH' t15' epB' t16' target' bitB'
    t17' thB' t18' fH' fmB' t19' grB' t20' rwB' t21' svB' t22' t23' t24' mrB' t25' rmB' t26' mvB' t27' t28'
    t29' t30' t31' t32'
  have h_n : n = n' := by
    rstep hφ n n'
  have h_m : m = m' := by
    rstep hφ m m'
  have h_gN : gN = gN' := by
    rstep hφ gN gN'
  have h_kN : kN = kN' := by
    rstep hφ kN kN'
  have h_lb : lb = lb' := by
    rstep hφ lb lb'
  have h_kb : kb = kb' := by
    rstep hφ kb kb'
  have h_mm : mm = mm' := by
    rstep hφ mm mm'
  have h_r0B : r0B = r0B' := by
    rstep hφ r0B r0B'
  have h_t1 : ψ t1 = t1' := by
    simp only [t1, t1', *]; exact loop_map ψ _ _ _ (fun a _ => hφ.draw a) 0 _ _ rfl
  have h_y0B : y0B = y0B' := by
    rstep hφ y0B y0B'
  have h_t2 : ψ t2 = t2' := by
    rstep hφ t2 t2'
  have h_t3 : ψ t3 = t3' := by
    rstep hφ t3 t3'
  have h_d0 : d0 = d0' := by
    rstep hφ d0 d0'
  have h_sb0 : sb0 = sb0' := by
    rstep hφ sb0 sb0'
  have h_csB : csB = csB' := by
    rstep hφ csB csB'
  have h_t4 : ψ t4 = t4' := by
    rstep hφ t4 t4'
  have h_vaB : vaB = vaB' := by
    rstep hφ vaB vaB'
  have h_t5 : ψ t5 = t5' := by
    simp only [t5, t5', *]; rw [← h_t4]
    refine loop_map ψ _ _ _ (fun a g => ?_) 0 _ _ rfl
    simp only [hφ.push, hφ.add, hφ.get, top_hom hφ, one_hom hφ, colFold_hom hφ, *]
    all_goals words_hom hφ
  have h_gB : gB = gB' := by
    rstep hφ gB gB'
  have h_t6 : ψ t6 = t6' := by
    simp only [t6, t6', *]; rw [← h_t5]; exact loop_map ψ _ _ _ (fun a _ => hφ.draw a) 0 _ _ rfl
  have h_qB : qB = qB' := by
    rstep hφ qB qB'
  have h_t7 : ψ t7 = t7' := by
    rstep hφ t7 t7'
  have h_t8 : ψ t8 = t8' := by
    rstep hφ t8 t8'
  have h_frB : frB = frB' := by
    rstep hφ frB frB'
  have h_t9 : ψ t9 = t9' := by
    rstep hφ t9 t9'
  have h_r2B : r2B = r2B' := by
    rstep hφ r2B r2B'
  have h_t10 : ψ t10 = t10' := by
    rstep hφ t10 t10'
  have h_fiB : fiB = fiB' := by
    rstep hφ fiB fiB'
  have h_t11 : ψ t11 = t11' := by
    rstep hφ t11 t11'
  have h_tb0 : tb0 = tb0' := by
    rstep hφ tb0 tb0'
  have h_t12 : ψ t12 = t12' := by
    rstep hφ t12 t12'
  have h_wcB : wcB = wcB' := by
    rstep hφ wcB wcB'
  have h_wSum : φ wSum = wSum' := by
    simp only [wSum, wSum', *, sum_hom hφ, apply_ite φ, hφ.get, hφ.add, hφ.mul, one_hom hφ]
  have h_abSum : φ abSum = abSum' := by
    simp only [abSum, abSum', *, sum_hom hφ, apply_ite φ, hφ.get, hφ.add, hφ.mul, one_hom hφ]
  have h_t13 : ψ t13 = t13' := by
    rstep hφ t13 t13'
  have h_t14 : ψ t14 = t14' := by
    rstep hφ t14 t14'
  have h_d1 : d1 = d1' := by
    rstep hφ d1 d1'
  have h_sb1 : sb1 = sb1' := by
    rstep hφ sb1 sb1'
  have h_ng : ng = ng' := by
    rstep hφ ng ng'
  have h_etaH : etaH = etaH' := by
    rstep hφ etaH etaH'
  have h_t15 : ψ t15 = t15' := by
    rstep hφ t15 t15'
  have h_epB : epB = epB' := by
    rstep hφ epB epB'
  have h_t16 : ψ t16 = t16' := by
    simp only [t16, t16', *]; rw [← h_t15]
    exact pushAll_hom hφ _ _ _ _ (fun t q => by simp only [apply_ite φ, one_hom hφ, hφ.mul, hφ.get, *])
  have h_target : φ target = target' := by
    simp only [target, target', *, sum_hom hφ, apply_ite φ, hφ.get, hφ.add, hφ.mul, one_hom hφ]
  have h_bitB : bitB = bitB' := by
    rstep hφ bitB bitB'
  have h_t17 : ψ t17 = t17' := by
    rstep hφ t17 t17'
  have h_thB : thB = thB' := by
    rstep hφ thB thB'
  have h_t18 : ψ t18 = t18' := by
    rstep hφ t18 t18'
  have h_fH : fH = fH' := by
    rstep hφ fH fH'
  have h_fmB : fmB = fmB' := by
    rstep hφ fmB fmB'
  have h_t19 : ψ t19 = t19' := by
    rstep hφ t19 t19'
  have h_grB : grB = grB' := by
    rstep hφ grB grB'
  have h_t20 : ψ t20 = t20' := by
    rstep hφ t20 t20'
  have h_rwB : rwB = rwB' := by
    rstep hφ rwB rwB'
  have h_t21 : ψ t21 = t21' := by
    rstep hφ t21 t21'
  have h_svB : svB = svB' := by
    rstep hφ svB svB'
  have h_t22 : ψ t22 = t22' := by
    rstep hφ t22 t22'
  have h_t23 : ψ t23 = t23' := by
    rstep hφ t23 t23'
  have h_t24 : ψ t24 = t24' := by
    rstep hφ t24 t24'
  have h_mrB : mrB = mrB' := by
    rstep hφ mrB mrB'
  have h_t25 : ψ t25 = t25' := by
    rstep hφ t25 t25'
  have h_rmB : rmB = rmB' := by
    rstep hφ rmB rmB'
  have h_t26 : ψ t26 = t26' := by
    rstep hφ t26 t26'
  have h_mvB : mvB = mvB' := by
    rstep hφ mvB mvB'
  have h_t27 : ψ t27 = t27' := by
    rstep hφ t27 t27'
  have h_t28 : ψ t28 = t28' := by
    rstep hφ t28 t28'
  have h_t29 : ψ t29 = t29' := by
    rstep hφ t29 t29'
  have h_t30 : ψ t30 = t30' := by
    rstep hφ t30 t30'
  have h_t31 : ψ t31 = t31' := by
    rstep hφ t31 t31'
  have h_t32 : ψ t32 = t32' := by
    simp only [t32, t32', *]; rw [← h_t31]
    exact pushAll_hom hφ _ _ _ _ (fun t q => by simp only [apply_ite φ, hφ.get, *])
  simp only [*]; rw [← h_t32]
  exact pushAll_hom hφ _ _ _ _ (fun t q => by simp only [apply_ite φ, hφ.get, *])

end hom

/-! ## The recording instance -/

open Dsig.Compiler.Trace
open Dsig.Verifier.IntMulCSound (Env Model Tok St weight)
open Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dsig.BinField (npow sqIter)

/-- `eqTab` of trees: `x` for a set bit, `1 - x` for a clear one, low bit first. -/
def eqTabT : List Tree → Nat → Tree
  | [], _ => oneT
  | r :: rs, x => mkMul (if x % 2 = 1 then r else mkSub oneT r) (eqTabT rs (x / 2))

/-- The recording instance over the statement's words `w`: handles are operation trees; `recv`
    pushes the leaves `recv tag d i` (value `i` of message `tag` after `d` challenges), `draw` the
    leaf `draw d`; `gpow o` and `basis t j` are the statement's and the field's constants
    (`cst 0 o 0`, `cst 1 t j`); `frob` records a Frobenius power (no row, `TraceRows`); `isZero`,
    which `receive` never calls, is `false`. -/
instance instTree (w : UInt64 → UInt64) : Ops (WiringCRecord.TreeOf w) RTok where
  mul := mkMul
  add := mkAdd
  sub := mkSub
  zero := zeroT
  one := oneT
  isZero _ := false
  frob h j := mkFrob h j.toNat
  gpow o := .leaf (.cst 0 o 0)
  basis t j := .leaf (.cst 1 t j)
  eqIdx t b n i := eqTabT ((List.range n.toNat).map fun k => t.s.getD (b.toNat + k) zeroT) i.toNat
  word := w
  push t h := { t with s := t.s.push h }
  get t i := t.s.getD i.toNat zeroT
  len t := UInt64.ofNat t.s.size
  recv t tag k := { t with
    s := t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray
    ev := t.ev ++ ((List.range k.toNat).map fun i => TEv.recv tag.toNat t.d i).toArray }
  draw t := { t with s := t.s.push (.leaf (.draw t.d)), d := t.d + 1, ev := t.ev.push (.draw t.d) }
  assertZero t h := { t with asserts := t.asserts.push h }

variable {F : Type} [LawfulCommRing F]

/-- The leaves read the model's environment: prover messages, challenges, and the constants
    `gpow` and `basis` stand for. -/
structure AtEnv (I : Interp F) (env : Env F) : Prop where
  recv : ∀ tag d i, I.recv tag d i = (env.P (env.ch.take d) tag).getD i CommRingOps.zero
  draw : ∀ d, I.draw d = env.ch.getD d CommRingOps.zero
  gpow : ∀ o, I.cst 0 o 0 = npow env.g (weight env o)
  basis : ∀ t j, I.cst 1 t j = sqIter (env.basis t.toNat) j.toNat

/-- A token's state at the model: the trees' values, the draws, and whether every asserted tree
    is zero. -/
noncomputable def evalTok (I : Interp F) (t : RTok) : St F :=
  ⟨t.s.toList.map (Tree.eval I), t.d,
    @decide (∀ a ∈ t.asserts.toList, a.eval I = CommRingOps.zero) (Classical.propDecidable _)⟩

theorem eqTabT_eval (I : Interp F) : ∀ (l : List Tree) (x : Nat),
    (eqTabT l x).eval I = eqTab (l.map (Tree.eval I)) x
  | [], _ => rfl
  | r :: rs, x => by
    simp only [eqTabT, List.map_cons, eqTab, mkMul_eval, eqTabT_eval I rs]
    congr 1
    split
    · rfl
    · rw [mkSub_eval]; rfl

theorem getD_eval (I : Interp F) (s : Array Tree) (i : Nat) :
    (s.getD i zeroT).eval I = (s.toList.map (Tree.eval I)).getD i CommRingOps.zero := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases s[i]? <;> rfl

/-- **Tree evaluation is a map of instances** from the recording instance to the model whose
    environment the leaves read. -/
theorem evalHom {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    Hom (H₁ := WiringCRecord.TreeOf env.w) (T₁ := RTok) (H₂ := Model env) (T₂ := Tok env)
      (Tree.eval I) (evalTok I) where
  mul a b := mkMul_eval _ a b
  add a b := mkAdd_eval _ a b
  sub a b := mkSub_eval _ a b
  zero := rfl
  one := rfl
  frob h j := mkFrob_eval _ h j.toNat
  gpow o := hI.gpow o
  basis t j := hI.basis t j
  eqIdx t b n i := by
    show (eqTabT _ _).eval I = eqTab (IntMulCSound.vec _ _ _) _
    rw [eqTabT_eval, List.map_map]
    congr 1
    simp only [IntMulCSound.vec, evalTok]
    exact List.map_congr_left fun k _ => getD_eval I t.s _
  word _ := rfl
  push t h := by
    show (⟨(t.s.push h).toList.map (Tree.eval I), t.d, _⟩ : St F) = ⟨t.s.toList.map (Tree.eval I) ++ [h.eval I], t.d, _⟩
    congr 1
    exact (congrArg (List.map _) Array.toList_push).trans (List.map_append ..)
  get t i := getD_eval I t.s i.toNat
  len t := by simp [evalTok, Ops.len]
  recv t tag k := by
    show (⟨(t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray).toList.map
        (Tree.eval I), t.d, _⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ (List.range k.toNat).map fun i =>
        (env.P (env.ch.take t.d) tag.toNat).getD i CommRingOps.zero, t.d, _⟩
    congr 1
    refine (congrArg (List.map (Tree.eval I)) (Array.toList_append ..)).trans ?_
    rw [List.map_append, List.toList_toArray, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hI.recv _ _ _
  draw t := by
    show (⟨(t.s.push (.leaf (.draw t.d))).toList.map (Tree.eval I), t.d + 1, _⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ [env.ch.getD t.d CommRingOps.zero], t.d + 1, _⟩
    rw [Array.toList_push, List.map_append]
    simp only [List.map_cons, List.map_nil, Tree.eval, Leaf.eval, hI.draw]
    rfl
  assertZero t h := by
    show (⟨t.s.toList.map (Tree.eval I), t.d,
        @decide (∀ a ∈ (t.asserts.push h).toList, a.eval I = CommRingOps.zero) (Classical.propDecidable _)⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I), t.d,
        (@decide (∀ a ∈ t.asserts.toList, a.eval I = CommRingOps.zero) (Classical.propDecidable _)) &&
          @decide (h.eval I = CommRingOps.zero) (Classical.propDecidable _)⟩
    congr 1
    have e : (t.asserts.push h).toList = t.asserts.toList ++ [show Tree from h] := Array.toList_push
    rw [Bool.eq_iff_iff, Bool.and_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _), @decide_eq_true_iff _ (Classical.propDecidable _), e]
    simp only [List.mem_append, or_imp, forall_and]
    exact and_congr_right fun _ => ⟨fun k => k h (List.mem_singleton_self _),
      fun k x hx => (List.mem_singleton.1 hx) ▸ k⟩

/-- The receiver's outputs: the last `14 + m + depth (d lb)` entries (`receive`'s doc), none for a
    statement that fails `planOk`. -/
def outCount (w : UInt64 → UInt64) : Nat :=
  if planOk (WiringCRecord.TreeOf w) then
    (14 + mOf (WiringCRecord.TreeOf w) + depth (dOf (WiringCRecord.TreeOf w) * lbTot (WiringCRecord.TreeOf w))).toNat
  else 0

/-- The recorded receiver for the words `w`: the asserted trees, then the outputs. -/
def recordedRoots (w : UInt64 → UInt64) : List Tree × List Tree :=
  let t := receive (H := WiringCRecord.TreeOf w) (RTok.start #[])
  (t.asserts.toList, t.s.toList.drop (t.s.size - outCount w))

/-- The transcript events the recorded receiver makes, in order (`Trace.TEv`): the list the
    transcript's port relation is stated over. -/
def recordedEvents (w : UInt64 → UInt64) : List TEv :=
  (receive (H := WiringCRecord.TreeOf w) (RTok.start #[])).ev.toList

/-- **The program of the receiver**: `linearizeAll` of the asserted trees and the outputs; the
    asserted trees' registers come first. -/
def recordReceive (w : UInt64 → UInt64) : Array Step × List Nat :=
  linearizeAll ((recordedRoots w).1 ++ (recordedRoots w).2)

theorem recordReceive_def (w : UInt64 → UInt64) :
    recordReceive w = linearizeAll ((recordedRoots w).1 ++ (recordedRoots w).2) := rfl

theorem recordedRoots_fst (w : UInt64 → UInt64) :
    (recordedRoots w).1 = (receive (H := WiringCRecord.TreeOf w) (RTok.start #[])).asserts.toList := rfl

/-- The model's run of the receiver from the empty state. -/
noncomputable def modelRun (env : Env F) : St F := receive (H := Model env) (⟨[], 0, true⟩ : Tok env)

theorem modelRun_eq {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    modelRun env = evalTok I (receive (H := WiringCRecord.TreeOf env.w) (RTok.start #[])) := by
  have e := receive_hom (evalHom hI) (RTok.start #[])
  have e0 : evalTok I (RTok.start #[]) = (⟨[], 0, true⟩ : St F) := by
    simp [evalTok, RTok.start]
  rw [e0] at e
  exact e.symm

/-- **The recorded receiver accepts exactly when the compiled receiver does.** For every
    environment (prover messages, challenges, the statement's constants) and leaves `I` reading
    it (`AtEnv`), the model's run of `IntMulC.receive` has every `assertZero` hold if and only if
    every asserted register of `recordReceive env.w` replays to zero. Hypothesis: `AtEnv I env`,
    which the caller's layout of the transcript values and constants discharges. -/
theorem recordReceive_ok {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    (modelRun env).ok = true ↔
      ∀ k < (recordedRoots env.w).1.length,
        (replay I (recordReceive env.w).1).getD ((recordReceive env.w).2.getD k 0) CommRingOps.zero =
          CommRingOps.zero := by
  rw [modelRun_eq hI, recordReceive_def]
  show @decide _ (Classical.propDecidable _) = true ↔ _
  rw [← recordedRoots_fst]
  constructor
  · intro h k hk
    rw [linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk]
    exact @of_decide_eq_true _ (Classical.propDecidable _) h _ (List.getElem_mem hk)
  · intro h
    refine @decide_eq_true _ (Classical.propDecidable _) fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := h k hk
    rwa [linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk] at this

/-- **The recorded outputs are the compiled receiver's.** Output `k` (the segment's value, the
    mask's, then the two points) replays to the model run's entry `k` of its last `outCount`. -/
theorem recordReceive_out {I : Interp F} {env : Env F} (hI : AtEnv I env) (k : Nat)
    (hk : k < (recordedRoots env.w).2.length) :
    (replay I (recordReceive env.w).1).getD
        ((recordReceive env.w).2.getD ((recordedRoots env.w).1.length + k) 0) CommRingOps.zero =
      ((modelRun env).s.drop ((modelRun env).s.length - outCount env.w)).getD k CommRingOps.zero := by
  rw [recordReceive_def, linearizeAll_eval I _ _ (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [modelRun_eq hI]
  generalize hR : receive (H := WiringCRecord.TreeOf env.w) (RTok.start #[]) = R at hk ⊢
  have e : (recordedRoots env.w).2 = R.s.toList.drop (R.s.size - outCount env.w) := by
    rw [← hR]; rfl
  simp only [e] at hk ⊢
  simp only [evalTok, List.length_map, Array.length_toList, ← List.map_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

#assert_std_axioms receive_hom recordReceive_ok recordReceive_out

end Dsig.Verifier.IntMulCRecord
