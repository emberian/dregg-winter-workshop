import Dsig.Compiler.Trace
import Dsig.Verifier.IntMulCSound

/-! # The compiled multiplier receiver as a straight-line program

`Dsig.Verifier.IntMulC.receive` reads the statement's words and `UInt64` arguments for its
control flow and never a field value (it calls no `isZero`). So for a fixed statement it is a
straight-line program in the operations, with the transcript's received values and challenges as
inputs and its `assertZero` values as outputs beside its results. This module records it, in the
form of `Dsig.Verifier.WiringCRecord`.

* `Hom φ ψ`: a map of handles and of tokens that commutes with every operation of
  `IntMulC.Ops` (the scratch list, `recv`, `draw` and `assertZero` included) and reads the same
  words. Each definition of `IntMulC` is carried through it (`*_hom`).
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

theorem basisTab_hom (t : T₁) (th J : UInt64) :
    ψ (basisTab (H := H₁) t th J) = basisTab (H := H₂) (ψ t) th J := by
  unfold basisTab
  refine loop_map ψ J _ _ (fun a j => ?_) 0 _ _ rfl
  exact pushAll_hom hφ _ _ _ _ (fun t u => by simp only [sum_hom hφ, hφ.mul, hφ.eqIdx, hφ.basis])

theorem maskCols_hom (t : T₁) (bt eA eC rb kv i0 gb kb c0 lb : UInt64) :
    ψ (maskCols (H := H₁) t bt eA eC rb kv i0 gb kb c0 lb) = maskCols (H := H₂) (ψ t) bt eA eC rb kv i0 gb kb c0 lb := by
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

end hom

end Dsig.Verifier.IntMulCRecord
