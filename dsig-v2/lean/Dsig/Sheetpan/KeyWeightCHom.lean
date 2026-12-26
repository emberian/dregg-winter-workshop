import Dsig.Sheetpan.KeyWeightC
import Dsig.Tactics.StdAxioms

/-! # The compiled key weight is straight-line in its operations

`Dsig.Sheetpan.KeyWeightC` is written over an abstract `Ops H`: its control
flow reads key words and `UInt64` arguments, never a field element. So, for a
fixed encoded key, the exports are a straight-line program in the
operations, and any map between two instances that commutes with the
operations carries one instance's result to the other's (`weight_hom`,
`correction_hom`; `draws`, `small` and `refusal` read only words, `draws_hom`,
`small_hom`, `refusal_hom`).

This is the premise of `dsig-sheetpan`'s record and replay
(`key_weight.rs`). The exports run once per key over an instance whose
operations append steps and return the step's register (recording, with zero
and one as fixed registers and repeated steps shared), and each evaluation
replays the steps at the point. For a point `x`, the value replay gives each
register is a map `φ_x` from the recording instance to the model at `x`
(`PanZk.Zkvm.KeyWeightCSound.Model`). That `φ_x` commutes with each
operation is the one-step statement about `key_weight.rs`: a product step
replays to the product of its operands' values, a table read to the table's
entry, a constant to the constant (and a repeated step to the step it
repeats). Given it, `weight_hom` makes the replayed weight the model's weight
at `x`, for every `x`, and `PanZk.Zkvm.KeyWeightCMain.compiled_eq` makes that
`KeyWeight.Key.weight`. The registration check in `key_weight::Code::new`
(replay against a direct run at one drawn point) tests the one-step
statement, not this theorem.

`Term` is the recording read off the Lean definition: the free instance,
whose values are the operation trees, with `Term.eval` a map into any
instance (`eval_hom`). So `(weight (H := Term) nq zw).eval` is the model's
weight at every point (`term_weight`).
-/

namespace Dsig.Sheetpan.KeyWeightC

set_option autoImplicit false

/-- A map between two instances that commutes with every operation and reads
    the same key words. -/
structure Hom {H₁ H₂ : Type} [Ops H₁] [Ops H₂] (φ : H₁ → H₂) : Prop where
  mul : ∀ a b, φ (Ops.mul a b) = Ops.mul (φ a) (φ b)
  add : ∀ a b, φ (Ops.add a b) = Ops.add (φ a) (φ b)
  gf : ∀ w, φ (Ops.gf w) = Ops.gf w
  ext : ∀ o, φ (Ops.ext o) = Ops.ext o
  xFrob : ∀ t, φ (Ops.xFrob t) = Ops.xFrob t
  yPow : ∀ f k, φ (Ops.yPow f k) = Ops.yPow f k
  coord : ∀ i, φ (Ops.coord i) = Ops.coord i
  eq : ∀ b n i, φ (Ops.eq b n i) = Ops.eq b n i
  mono : ∀ b n i, φ (Ops.mono b n i) = Ops.mono b n i
  word : ∀ i, Ops.word H₁ i = Ops.word H₂ i

theorem loop_unfold {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc = if i < n then loop n f (i + 1) (f acc i) else acc := by
  conv => lhs; rw [loop]
  by_cases h : i < n <;> simp [h]

/-- `g` carried through a loop whose step `g` commutes with. -/
theorem loop_map {α β : Type} (g : α → β) (n : UInt64) (f : α → UInt64 → α) (f' : β → UInt64 → β)
    (h : ∀ a i, g (f a i) = f' (g a) i) (i : UInt64) (acc : α) :
    g (loop n f i acc) = loop n f' i (g acc) := by
  induction i, acc using loop.induct n f with
  | case1 i acc hi ih =>
    rw [loop_unfold n f i acc, loop_unfold n f' i (g acc)]
    simp only [hi, ↓reduceIte, ih, h]
  | case2 i acc hi =>
    rw [loop_unfold n f i acc, loop_unfold n f' i (g acc)]
    simp only [hi, ↓reduceIte]

/-! ## The recording read off the definition -/

/-- The free instance: a value is the tree of operations that made it. -/
inductive Term where
  | mul (a b : Term)
  | add (a b : Term)
  | gf (w : UInt64)
  | ext (o : UInt64)
  | xFrob (t : UInt64)
  | yPow (f k : UInt64)
  | coord (i : UInt64)
  | eq (b n i : UInt64)
  | mono (b n i : UInt64)

/-- The free instance over the key words `w`. -/
def TermOf (_ : UInt64 → UInt64) : Type := Term

instance instTerm (w : UInt64 → UInt64) : Ops (TermOf w) :=
  ⟨.mul, .add, .gf, .ext, .xFrob, .yPow, .coord, .eq, .mono, w⟩

section hom

variable {H₁ H₂ : Type} [Ops H₁] [Ops H₂] {φ : H₁ → H₂} (hφ : Hom φ)
include hφ

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

theorem rd_hom (i : UInt64) : rd H₁ i = rd H₂ i := hφ.word i

theorem zero_hom : φ (zero (H := H₁)) = zero := hφ.gf 0
theorem one_hom : φ (one (H := H₁)) = one := hφ.gf 1

theorem sum_hom (n : UInt64) (f : UInt64 → H₁) : φ (sum n f) = sum n fun i => φ (f i) := by
  unfold sum
  rw [loop_map φ n _ (fun acc i => acc ⊞ φ (f i)) (fun a i => hφ.add a (f i)), zero_hom hφ]

theorem sumIf_hom (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → H₁) :
    φ (sumIf n p f) = sumIf n p fun i => φ (f i) := by
  unfold sumIf
  rw [loop_map φ n _ (fun acc i => if p i then acc ⊞ φ (f i) else acc)
    (fun a i => by by_cases h : p i <;> simp [h, hφ.add]), zero_hom hφ]

theorem prod_hom (n : UInt64) (f : UInt64 → H₁) : φ (prod n f) = prod n fun i => φ (f i) := by
  unfold prod
  rw [loop_map φ n _ (fun acc i => acc ⊠ φ (f i)) (fun a i => hφ.mul a (f i)), one_hom hφ]

theorem vat_hom (b n u : UInt64) : φ (vat (H := H₁) b n u) = vat b n u := by
  unfold vat; split <;> simp [hφ.coord, zero_hom hφ]

theorem eqBit_hom (x : H₁) (b : Bool) : φ (eqBit x b) = eqBit (φ x) b := by
  unfold eqBit; cases b <;> simp [hφ.add, one_hom hφ]

theorem eqIdx_hom (b n i : UInt64) : φ (eqIdx (H := H₁) b n i) = eqIdx b n i := hφ.eq b n i

theorem eqPair_hom (rb rl rn hb hl hn : UInt64) : φ (eqPair (H := H₁) rb rl rn hb hl hn) = eqPair rb rl rn hb hl hn := by
  unfold eqPair; simp only [prod_hom hφ, hφ.add, one_hom hφ, vat_hom hφ]

theorem ini_hom (i s : UInt64) : φ (ini (H := H₁) i s) = ini i s := by
  unfold ini; split <;> simp [one_hom hφ, zero_hom hφ]

omit [Ops H₁] [Ops H₂] hφ in
theorem sel8_hom (s : UInt64) (d0 d1 d2 d3 d4 d5 d6 d7 : H₁) :
    φ (sel8 s d0 d1 d2 d3 d4 d5 d6 d7) = sel8 s (φ d0) (φ d1) (φ d2) (φ d3) (φ d4) (φ d5) (φ d6) (φ d7) := by
  unfold sel8; simp only [apply_ite φ]

omit [Ops H₁] [Ops H₂] hφ in
theorem pick_hom (xb yb : Bool) (p00 p01 p10 p11 : H₁) :
    φ (pick xb yb p00 p01 p10 p11) = pick xb yb (φ p00) (φ p01) (φ p10) (φ p11) := by
  unfold pick; cases xb <;> cases yb <;> rfl

theorem shState_hom (t : UInt64) (p00 p01 p10 p11 : H₁) (d lo hi full : Bool) (d0 d1 d2 d3 d4 d5 d6 d7 : H₁) :
    φ (shState t p00 p01 p10 p11 d lo hi full d0 d1 d2 d3 d4 d5 d6 d7) =
      shState t (φ p00) (φ p01) (φ p10) (φ p11) d lo hi full (φ d0) (φ d1) (φ d2) (φ d3) (φ d4) (φ d5) (φ d6) (φ d7) := by
  unfold shState; simp only [sumIf_hom hφ, hφ.mul, sel8_hom, pick_hom]

theorem shRun_hom (rb rl hb hl steps delta lo hi : UInt64) (full : Bool) (u : UInt64)
    (d0 d1 d2 d3 d4 d5 d6 d7 : H₁) :
    φ (shRun rb rl hb hl steps delta lo hi full u d0 d1 d2 d3 d4 d5 d6 d7) =
      shRun rb rl hb hl steps delta lo hi full u (φ d0) (φ d1) (φ d2) (φ d3) (φ d4) (φ d5) (φ d6) (φ d7) := by
  conv => lhs; rw [shRun]
  conv => rhs; rw [shRun]
  by_cases h : u < steps
  · simp only [h, ↓reduceDIte]
    rw [shRun_hom rb rl hb hl steps delta lo hi full (u + 1)]
    simp only [shState_hom hφ, hφ.mul, eqBit_hom hφ, vat_hom hφ]
  · simp only [h, ↓reduceDIte, hφ.add]
termination_by (steps - u).toNat
decreasing_by exact sub_succ_lt h

theorem shifted_hom (rb rl rn hb hl hn baseR baseRho count : UInt64) :
    φ (shifted (H := H₁) rb rl rn hb hl hn baseR baseRho count) = shifted rb rl rn hb hl hn baseR baseRho count := by
  unfold shifted; simp only [apply_ite φ, zero_hom hφ, one_hom hφ, eqPair_hom hφ, shRun_hom hφ, ini_hom hφ]

omit [Ops H₁] [Ops H₂] hφ in
theorem sel4_hom (s : UInt64) (d0 d1 d2 d3 : H₁) : φ (sel4 s d0 d1 d2 d3) = sel4 s (φ d0) (φ d1) (φ d2) (φ d3) := by
  unfold sel4; simp only [apply_ite φ]

theorem rgState_hom (t : UInt64) (e0 e1 : H₁) (lo hi full : Bool) (d0 d1 d2 d3 : H₁) :
    φ (rgState t e0 e1 lo hi full d0 d1 d2 d3) = rgState t (φ e0) (φ e1) lo hi full (φ d0) (φ d1) (φ d2) (φ d3) := by
  unfold rgState; simp only [sumIf_hom hφ, hφ.mul, sel4_hom, apply_ite φ]

theorem rgRun_hom (rb rn lo hi : UInt64) (full : Bool) (u : UInt64) (d0 d1 d2 d3 : H₁) :
    φ (rgRun rb rn lo hi full u d0 d1 d2 d3) = rgRun rb rn lo hi full u (φ d0) (φ d1) (φ d2) (φ d3) := by
  conv => lhs; rw [rgRun]
  conv => rhs; rw [rgRun]
  by_cases h : u < rn
  · simp only [h, ↓reduceDIte]
    rw [rgRun_hom rb rn lo hi full (u + 1)]
    simp only [rgState_hom hφ, eqBit_hom hφ, hφ.coord]
  · simp only [h, ↓reduceDIte]
termination_by (rn - u).toNat
decreasing_by exact sub_succ_lt h

theorem rangeSum_hom (rb rn base count : UInt64) : φ (rangeSum (H := H₁) rb rn base count) = rangeSum rb rn base count := by
  unfold rangeSum; simp only [apply_ite φ, zero_hom hφ, one_hom hφ, rgRun_hom hφ, ini_hom hφ]

theorem tildeRun_hom (f b n : UInt64) : φ (tildeRun (H := H₁) f b n) = tildeRun f b n := by
  unfold tildeRun; simp only [prod_hom hφ, hφ.add, hφ.mul, one_hom hφ, hφ.coord, hφ.xFrob]

theorem shiftBilinear_hom (op jb jn hb hn : UInt64) :
    φ (shiftBilinear (H := H₁) op jb jn hb hn) = shiftBilinear op jb jn hb hn := by
  unfold shiftBilinear; simp only [sumIf_hom hφ, hφ.mul, eqIdx_hom hφ]

/-! The kept kernels are the kernels (`KeptLaws`), so the map carries them too. -/

variable [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂]

theorem keptShifted_hom (rb rl rn hb hl hn baseR baseRho count : UInt64) :
    φ (Kept.shifted (H := H₁) rb rl rn hb hl hn baseR baseRho count) =
      Kept.shifted rb rl rn hb hl hn baseR baseRho count := by
  rw [KeptLaws.shifted_eq, KeptLaws.shifted_eq, shifted_hom hφ]

theorem keptShiftBilinear_hom (op jb jn hb hn : UInt64) :
    φ (Kept.shiftBilinear (H := H₁) op jb jn hb hn) = Kept.shiftBilinear op jb jn hb hn := by
  rw [KeptLaws.shiftBilinear_eq, KeptLaws.shiftBilinear_eq, shiftBilinear_hom hφ]

theorem keptTildeRun_hom (f b n : UInt64) : φ (Kept.tildeRun (H := H₁) f b n) = Kept.tildeRun f b n := by
  rw [KeptLaws.tildeRun_eq, KeptLaws.tildeRun_eq, tildeRun_hom hφ]

theorem child_hom (rb rn hb hn baseR baseRho count : UInt64) :
    φ (child (H := H₁) rb rn hb hn baseR baseRho count) = child rb rn hb hn baseR baseRho count := by
  unfold child
  simp only [apply_ite φ, zero_hom hφ, one_hom hφ, hφ.add, hφ.mul, eqBit_hom hφ, vat_hom hφ, keptShifted_hom hφ]

theorem stride4_hom (rb rn hb hn baseR baseRho count : UInt64) :
    φ (stride4 (H := H₁) rb rn hb hn baseR baseRho count) = stride4 rb rn hb hn baseR baseRho count := by
  unfold stride4
  simp only [apply_ite φ, zero_hom hφ, sumIf_hom hφ, hφ.mul, eqIdx_hom hφ, keptShifted_hom hφ]

theorem laneWeight_hom (o rb rn hb hn start count : UInt64) :
    φ (laneWeight (H := H₁) o rb rn hb hn start count) = laneWeight o rb rn hb hn start count := by
  unfold laneWeight
  simp only [rd_hom hφ, apply_ite φ, keptShifted_hom hφ, child_hom hφ, stride4_hom hφ, hφ.mul, rangeSum_hom hφ,
    eqIdx_hom hφ]

theorem tildeGf_hom (frob b n : UInt64) : φ (tildeGf (H := H₁) frob b n) = tildeGf frob b n := by
  unfold tildeGf; exact keptTildeRun_hom hφ _ _ _

theorem tildeBeta2_hom (frob lb ln kb kn : UInt64) : φ (tildeBeta2 (H := H₁) frob lb ln kb kn) = tildeBeta2 frob lb ln kb kn := by
  unfold tildeBeta2; simp only [hφ.mul, hφ.add, eqIdx_hom hφ, sum_hom hφ, hφ.yPow, keptTildeRun_hom hφ]

theorem tildeBeta_hom (frob b n : UInt64) : φ (tildeBeta (H := H₁) frob b n) = tildeBeta frob b n := by
  unfold tildeBeta; exact tildeBeta2_hom hφ _ _ _ _ _

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem segVars_hom (s : UInt64) : segVars H₁ s = segVars H₂ s := by
  unfold segVars; simp only [rd_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem segOffset_hom (s : UInt64) : segOffset H₁ s = segOffset H₂ s := by
  unfold segOffset; simp only [rd_hom hφ]

theorem wordStart_hom (s : UInt64) : wordStart H₁ s = wordStart H₂ s := by
  unfold wordStart; rw [segOffset_hom hφ]

theorem segSel_hom (s b n : UInt64) : φ (segSel (H := H₁) s b n) = segSel s b n := by
  unfold segSel; simp only [segVars_hom hφ, segOffset_hom hφ, eqIdx_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem constBits_hom (w jb jn : UInt64) : φ (constBits (H := H₁) w jb jn) = constBits w jb jn := by
  unfold constBits; simp only [sumIf_hom hφ, eqIdx_hom hφ]

theorem wordSide_hom (o start count jb jn lb ln hjb hjn hwb hwn hlb hln : UInt64) :
    φ (wordSide (H := H₁) o start count jb jn lb ln hjb hjn hwb hwn hlb hln) =
      wordSide o start count jb jn lb ln hjb hjn hwb hwn hlb hln := by
  unfold wordSide
  simp only [rd_hom hφ, sum_hom hφ, hφ.mul, laneWeight_hom hφ, eqIdx_hom hφ, keptShiftBilinear_hom hφ]

theorem wordWeight_hom (g jb jn ib iN lb ln hb hn : UInt64) (gamma : H₁) :
    φ (wordWeight g jb jn ib iN lb ln hb hn gamma) = wordWeight g jb jn ib iN lb ln hb hn (φ gamma) := by
  unfold wordWeight
  simp only [rd_hom hφ, sumIf_hom hφ, hφ.mul, hφ.add, eqIdx_hom hφ, wordSide_hom hφ]

theorem wordCross_hom (g jb jn ib iN lb ln hb hn : UInt64) (gamma : H₁) :
    φ (wordCross g jb jn ib iN lb ln hb hn gamma) = wordCross g jb jn ib iN lb ln hb hn (φ gamma) := by
  unfold wordCross
  simp only [rd_hom hφ, sumIf_hom hφ, hφ.mul, eqIdx_hom hφ, segSel_hom hφ, keptShiftBilinear_hom hφ, keptShifted_hom hφ]

theorem wordConst_hom (g jb jn ib iN lb ln : UInt64) (gamma : H₁) :
    φ (wordConst g jb jn ib iN lb ln gamma) = wordConst g jb jn ib iN lb ln (φ gamma) := by
  unfold wordConst
  simp only [rd_hom hφ, sumIf_hom hφ, hφ.mul, hφ.add, eqIdx_hom hφ, rangeSum_hom hφ, constBits_hom hφ]

theorem termBasis_hom (e hb hn : UInt64) : φ (termBasis (H := H₁) e hb hn) = termBasis e hb hn := by
  unfold termBasis
  simp only [rd_hom hφ, apply_ite φ, tildeBeta_hom hφ, hφ.mul, eqIdx_hom hφ, tildeGf_hom hφ]

theorem extSide_hom (o start count lb ln hbb hbn hsb hsn hlb hln : UInt64) :
    φ (extSide (H := H₁) o start count lb ln hbb hbn hsb hsn hlb hln) = extSide o start count lb ln hbb hbn hsb hsn hlb hln := by
  unfold extSide
  simp only [rd_hom hφ, sum_hom hφ, hφ.mul, laneWeight_hom hφ, eqIdx_hom hφ, termBasis_hom hφ]

theorem extWeight_hom (g ib iN lb ln tbb tbn tsb tsn tlb tln hb hn : UInt64) (gamma : H₁) :
    φ (extWeight g ib iN lb ln tbb tbn tsb tsn tlb tln hb hn gamma) =
      extWeight g ib iN lb ln tbb tbn tsb tsn tlb tln hb hn (φ gamma) := by
  unfold extWeight
  simp only [rd_hom hφ, sumIf_hom hφ, sum_hom hφ, hφ.mul, hφ.add, eqIdx_hom hφ, extSide_hom hφ, eqPair_hom hφ,
    apply_ite φ, keptShifted_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem extConst_hom (g ib iN lb ln : UInt64) (gamma : H₁) :
    φ (extConst g ib iN lb ln gamma) = extConst g ib iN lb ln (φ gamma) := by
  unfold extConst
  simp only [rd_hom hφ, sumIf_hom hφ, hφ.mul, hφ.add, eqIdx_hom hφ, rangeSum_hom hφ, hφ.ext]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem eqIdx0_hom (b n i : UInt64) : φ (eqIdx0 (H := H₁) b n i) = eqIdx0 b n i := by
  unfold eqIdx0; simp only [apply_ite φ, one_hom hφ, eqIdx_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem slotLimbFac_hom (pb pn hb j : UInt64) :
    φ (slotLimbFac (H := H₁) pb pn hb j) = slotLimbFac pb pn hb j := by
  unfold slotLimbFac; simp only [sum_hom hφ, hφ.mul, eqIdx_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem offAt_hom (ptr recStep col pi : UInt64) :
    offAt H₁ ptr recStep col pi = offAt H₂ ptr recStep col pi := by
  unfold offAt; simp only [rd_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem isSlotSide_hom (base np ptr recStep col : UInt64) :
    isSlotSide H₁ base np ptr recStep col = isSlotSide H₂ base np ptr recStep col := by
  unfold isSlotSide; simp only [offAt_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem fixedSide_hom (pb pn hb hn base np ptr recStep col : UInt64) :
    φ (fixedSide (H := H₁) pb pn hb hn base np ptr recStep col) =
      fixedSide pb pn hb hn base np ptr recStep col := by
  unfold fixedSide
  simp only [isSlotSide_hom hφ, offAt_hom hφ, apply_ite φ, zero_hom hφ, hφ.mul, sum_hom hφ,
    slotLimbFac_hom hφ, eqIdx_hom hφ, eqIdx0_hom hφ]

theorem strided_hom (lb ln hb hn base stride count : UInt64) :
    φ (strided (H := H₁) lb ln hb hn base stride count) = strided lb ln hb hn base stride count := by
  unfold strided; simp only [apply_ite φ, zero_hom hφ, hφ.mul, eqIdx_hom hφ, keptShifted_hom hφ]

theorem stridedSide_hom (pb pn lb ln hb hn base stride ct np ptr recStep col : UInt64) :
    φ (stridedSide (H := H₁) pb pn lb ln hb hn base stride ct np ptr recStep col) =
      stridedSide pb pn lb ln hb hn base stride ct np ptr recStep col := by
  unfold stridedSide
  simp only [isSlotSide_hom hφ, offAt_hom hφ, apply_ite φ, zero_hom hφ, hφ.mul, sum_hom hφ,
    slotLimbFac_hom hφ, eqIdx_hom hφ, eqIdx0_hom hφ, keptShifted_hom hφ, strided_hom hφ]

theorem linkWeight_hom (rb rn lb ln pb pn : UInt64) (betaT : H₁) (hb hn : UInt64) :
    φ (linkWeight rb rn lb ln pb pn betaT hb hn) = linkWeight rb rn lb ln pb pn (φ betaT) hb hn := by
  unfold linkWeight
  simp only [rd_hom hφ, wordStart_hom hφ, sumIf_hom hφ, hφ.mul, hφ.add, eqIdx_hom hφ, apply_ite φ,
    fixedSide_hom hφ, stridedSide_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem dynWeight_hom (rb rn hb hn : UInt64) : φ (dynWeight (H := H₁) rb rn hb hn) = dynWeight rb rn hb hn := by
  unfold dynWeight; simp only [rd_hom hφ, sum_hom hφ, hφ.mul, eqIdx_hom hφ]

theorem fftWeight_hom (r0b r0n bb bn cb cn hb hn : UInt64) (scCw scCoeffs : H₁) :
    φ (fftWeight r0b r0n bb bn cb cn hb hn scCw scCoeffs) = fftWeight r0b r0n bb bn cb cn hb hn (φ scCw) (φ scCoeffs) := by
  unfold fftWeight dFinal batchVars fftTuple finalVars
  simp only [rd_hom hφ, segVars_hom hφ, hφ.add, hφ.mul, segSel_hom hφ, eqPair_hom hφ, tildeBeta2_hom hφ,
    eqIdx_hom hφ, tildeBeta_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem mono_hom (b n w i : UInt64) : φ (mono (H := H₁) b n w i) = mono b n w i := by
  unfold mono; simp only [apply_ite φ, hφ.mono, prod_hom hφ, vat_hom hφ, one_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem mono0_hom (b n w i : UInt64) : φ (mono0 (H := H₁) b n w i) = mono0 b n w i := by
  unfold mono0; simp only [apply_ite φ, one_hom hφ, mono_hom hφ]

omit [Ops H₁] [Ops H₂] [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] hφ in
theorem sel18_hom (c : UInt64)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : H₁) :
    φ (sel18 c d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17) =
      sel18 c (φ d0) (φ d1) (φ d2) (φ d3) (φ d4) (φ d5) (φ d6) (φ d7) (φ d8)
        (φ d9) (φ d10) (φ d11) (φ d12) (φ d13) (φ d14) (φ d15) (φ d16) (φ d17) := by
  unfold sel18; simp only [apply_ite φ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem cbState_hom (t s1 : UInt64) (ab : Bool) (p00 p01 p10 p11 : H₁)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : H₁) :
    φ (cbState t s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17) =
      cbState t s1 ab (φ p00) (φ p01) (φ p10) (φ p11)
        (φ d0) (φ d1) (φ d2) (φ d3) (φ d4) (φ d5) (φ d6) (φ d7) (φ d8)
        (φ d9) (φ d10) (φ d11) (φ d12) (φ d13) (φ d14) (φ d15) (φ d16) (φ d17) := by
  unfold cbState; simp only [apply_ite φ, zero_hom hφ, sumIf_hom hφ, hφ.mul, sel18_hom, pick_hom]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem cbRun_hom (z zw w zOff s1 hb hn steps a u : UInt64)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : H₁) :
    φ (cbRun z zw w zOff s1 hb hn steps a u d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17) =
      cbRun z zw w zOff s1 hb hn steps a u
        (φ d0) (φ d1) (φ d2) (φ d3) (φ d4) (φ d5) (φ d6) (φ d7) (φ d8)
        (φ d9) (φ d10) (φ d11) (φ d12) (φ d13) (φ d14) (φ d15) (φ d16) (φ d17) := by
  conv => lhs; rw [cbRun]
  conv => rhs; rw [cbRun]
  by_cases h : u < steps
  · simp only [h, ↓reduceDIte]
    rw [cbRun_hom z zw w zOff s1 hb hn steps (a / 2) (u + 1)]
    simp only [cbState_hom hφ, hφ.mul, apply_ite φ, vat_hom hφ, one_hom hφ, eqBit_hom hφ, hφ.coord]
  · simp only [h, ↓reduceDIte, sum_hom hφ, hφ.mul, sel18_hom, apply_ite φ, mono0_hom hφ, one_hom hφ]
termination_by (steps - u).toNat
decreasing_by exact sub_succ_lt h

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem cbBlock_hom (z zw w zOff s1 hb hn a b sh : UInt64) :
    φ (cbBlock (H := H₁) z zw w zOff s1 hb hn a b sh) = cbBlock z zw w zOff s1 hb hn a b sh := by
  unfold cbBlock; simp only [hφ.mul, eqIdx0_hom hφ, cbRun_hom hφ, one_hom hφ, zero_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem dyadicRun_hom (z zw w zOff s1 hb hn a b count : UInt64) (acc : H₁) :
    φ (dyadicRun z zw w zOff s1 hb hn a b count acc) = dyadicRun z zw w zOff s1 hb hn a b count (φ acc) := by
  conv => lhs; rw [dyadicRun]
  conv => rhs; rw [dyadicRun]
  by_cases h : 0 < count
  · simp only [h, ↓reduceDIte]
    rw [dyadicRun_hom z zw w zOff s1 hb hn (a + pow2 (validShift b count) * s1) (b + pow2 (validShift b count))
      (count - pow2 (validShift b count))]
    simp only [hφ.add, cbBlock_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by count.toNat
decreasing_by exact dyadic_dec b h

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem monoEqApCore_hom (z zw w hb hn off s1 base s2 count : UInt64) :
    φ (monoEqApCore (H := H₁) z zw w hb hn off s1 base s2 count) =
      monoEqApCore z zw w hb hn off s1 base s2 count := by
  unfold monoEqApCore
  simp only [apply_ite φ, hφ.mul, mono0_hom hφ, eqIdx0_hom hφ, dyadicRun_hom hφ, zero_hom hφ, sum_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem monoEqAp_hom (z zw w hb hn off s1 base s2 count : UInt64) :
    φ (monoEqAp (H := H₁) z zw w hb hn off s1 base s2 count) =
      monoEqAp z zw w hb hn off s1 base s2 count := by
  unfold monoEqAp
  simp only [apply_ite φ, zero_hom hφ, hφ.mul, mono0_hom hφ, eqIdx0_hom hφ, monoEqApCore_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem trLiftWidth_hom : trLiftWidth H₁ = trLiftWidth H₂ := by
  unfold trLiftWidth; simp only [rd_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem sqLiftWidth_hom : sqLiftWidth H₁ = sqLiftWidth H₂ := by
  unfold sqLiftWidth; simp only [rd_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem fresh_hom (p : UInt64) : fresh H₁ p = fresh H₂ p := by
  unfold fresh; simp only [rd_hom hφ]

theorem trTarget_hom (z zw : UInt64) (eta : H₁) : φ (trTarget z zw eta) = trTarget z zw (φ eta) := by
  unfold trTarget
  simp only [trLiftWidth_hom hφ, rd_hom hφ, sum_hom hφ, sumIf_hom hφ, hφ.mul, hφ.add, mono_hom hφ,
    monoEqAp_hom hφ, hφ.gf, apply_ite φ]

theorem trWeight_hom (z zw : UInt64) (eta : H₁) (hb hn : UInt64) :
    φ (trWeight z zw eta hb hn) = trWeight z zw (φ eta) hb hn := by
  unfold trWeight restartSum
  simp only [trLiftWidth_hom hφ, rd_hom hφ, segVars_hom hφ, segOffset_hom hφ, wordStart_hom hφ,
    sum_hom hφ, sumIf_hom hφ, prod_hom hφ, hφ.mul, hφ.add, one_hom hφ, zero_hom hφ, vat_hom hφ, eqIdx_hom hφ,
    mono_hom hφ, monoEqAp_hom hφ, tildeGf_hom hφ, apply_ite φ]

theorem sqWeight_hom (q hb hn : UInt64) : φ (sqWeight (H := H₁) q hb hn) = sqWeight q hb hn := by
  unfold sqWeight
  simp only [sqLiftWidth_hom hφ, rd_hom hφ, segVars_hom hφ, segOffset_hom hφ, wordStart_hom hφ, sum_hom hφ,
    hφ.mul, hφ.add, monoEqAp_hom hφ, tildeGf_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem maxOuter_hom : maxOuter H₁ = maxOuter H₂ := by
  unfold maxOuter wRowVars eRowVars; simp only [rd_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem maxSlot_hom : maxSlot H₁ = maxSlot H₂ := by unfold maxSlot; simp only [rd_hom hφ]
omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem maxLane_hom : maxLane H₁ = maxLane H₂ := by unfold maxLane; simp only [rd_hom hφ]
omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem linkR_hom : linkR H₁ = linkR H₂ := by unfold linkR; simp only [rd_hom hφ]
omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem linkL_hom : linkL H₁ = linkL H₂ := by unfold linkL; simp only [rd_hom hφ]
omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
theorem linkP_hom : linkP H₁ = linkP H₂ := by unfold linkP; simp only [rd_hom hφ]

/-- The number of query coordinates a key draws reads only its words. -/
theorem draws_hom : draws H₁ = draws H₂ := by
  unfold draws dFinal batchVars finalVars
  simp only [rd_hom hφ, maxOuter_hom hφ, maxSlot_hom hφ, maxLane_hom hφ, linkR_hom hφ, linkL_hom hφ, linkP_hom hφ]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
/-- The bounds decision reads only the key's words. -/
theorem small_hom : small H₁ = small H₂ := by
  have e1 : small H₁ = small (TermOf (Ops.word H₁)) := rfl
  have e2 : small H₂ = small (TermOf (Ops.word H₂)) := rfl
  rw [e1, e2, show Ops.word H₁ = Ops.word H₂ from funext hφ.word]

omit [Kept H₁] [Kept H₂] [KeptLaws H₁] [KeptLaws H₂] in
/-- The envelope decision reads only the key's words. -/
theorem refusal_hom (zw : UInt64) : refusal H₁ zw = refusal H₂ zw := by
  have e1 : refusal H₁ zw = refusal (TermOf (Ops.word H₁)) zw := rfl
  have e2 : refusal H₂ zw = refusal (TermOf (Ops.word H₂)) zw := rfl
  rw [e1, e2, show Ops.word H₁ = Ops.word H₂ from funext hφ.word]

theorem offsets_hom : oR0 H₁ = oR0 H₂ ∧ oBatch H₁ = oBatch H₂ ∧ oCoeffs H₁ = oCoeffs H₂ ∧ oRho H₁ = oRho H₂ ∧
    oGw H₁ = oGw H₂ ∧ oGb H₁ = oGb H₂ ∧ oTb H₁ = oTb H₂ ∧ nTb H₁ = nTb H₂ ∧ nTs H₁ = nTs H₂ ∧
    nTl H₁ = nTl H₂ ∧ oB H₁ = oB H₂ ∧ oBt H₁ = oBt H₂ := by
  unfold oBt oB nTl nTs nTb oTb oGb oGw oRho oCoeffs oBatch oR0 dFinal batchVars finalVars
  simp only [rd_hom hφ, maxOuter_hom hφ, maxSlot_hom hφ, maxLane_hom hφ, linkR_hom hφ, linkL_hom hφ,
    linkP_hom hφ, and_self]

/-- **The correction is straight-line in the operations.** -/
theorem correction_hom (nq zw : UInt64) : φ (correction (H := H₁) nq zw) = correction nq zw := by
  obtain ⟨-, -, -, -, h1, h2, -, -, -, -, -, h3⟩ := offsets_hom hφ
  unfold correction
  simp only [rd_hom hφ, h1, h2, h3, maxOuter_hom hφ, sum_hom hφ, hφ.mul, hφ.add, hφ.coord, hφ.mono,
    wordConst_hom hφ, extConst_hom hφ, trTarget_hom hφ]
  unfold wRowVars eRowVars
  simp only [rd_hom hφ]

/-- **The weight is straight-line in the operations.** -/
theorem weight_hom (nq zw : UInt64) : φ (weight (H := H₁) nq zw) = weight nq zw := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := offsets_hom hφ
  unfold weight
  simp only [rd_hom hφ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, maxOuter_hom hφ, linkR_hom hφ,
    linkL_hom hφ, linkP_hom hφ, sum_hom hφ, hφ.mul, hφ.add, hφ.coord, hφ.mono, segSel_hom hφ,
    wordWeight_hom hφ, wordCross_hom hφ, extWeight_hom hφ, eqPair_hom hφ, linkWeight_hom hφ, tildeGf_hom hφ,
    dynWeight_hom hφ, fftWeight_hom hφ, trWeight_hom hφ, sqWeight_hom hφ]
  unfold wRowVars eRowVars dFinal batchVars finalVars
  simp only [rd_hom hφ]

end hom

/-- A tree's value in an instance reading the same words. -/
def Term.eval {H : Type} [Ops H] : Term → H
  | .mul a b => Ops.mul a.eval b.eval
  | .add a b => Ops.add a.eval b.eval
  | .gf w => Ops.gf w
  | .ext o => Ops.ext o
  | .xFrob t => Ops.xFrob t
  | .yPow f k => Ops.yPow f k
  | .coord i => Ops.coord i
  | .eq b n i => Ops.eq b n i
  | .mono b n i => Ops.mono b n i

theorem eval_hom {H : Type} [Ops H] (w : UInt64 → UInt64) (hw : ∀ i, Ops.word H i = w i) :
    Hom (H₁ := TermOf w) (H₂ := H) Term.eval :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun i => (hw i).symm⟩

/-- **The recording of the definition is the weight everywhere.** The weight
    computed over the free instance is one tree of operations, and its value
    in any instance reading the same key words is that instance's weight. -/
theorem term_weight {H : Type} [Ops H] [Kept H] [KeptLaws H] (w : UInt64 → UInt64) (hw : ∀ i, Ops.word H i = w i) (nq zw : UInt64) :
    (weight (H := TermOf w) nq zw).eval = (weight (H := H) nq zw) :=
  weight_hom (eval_hom w hw) nq zw

theorem term_correction {H : Type} [Ops H] [Kept H] [KeptLaws H] (w : UInt64 → UInt64) (hw : ∀ i, Ops.word H i = w i) (nq zw : UInt64) :
    (correction (H := TermOf w) nq zw).eval = (correction (H := H) nq zw) :=
  correction_hom (eval_hom w hw) nq zw

#assert_std_axioms weight_hom correction_hom draws_hom small_hom refusal_hom term_weight term_correction

end Dsig.Sheetpan.KeyWeightC
