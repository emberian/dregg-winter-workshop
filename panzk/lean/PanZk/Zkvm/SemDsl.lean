import Lean
import PanZk.Zkvm.SemVmRegionsEmit
import PanZk.Zkvm.SemVmRefine
import Dsig.Piop.LinearCapabilityChannel
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SemDsl` — Phantom-Typed `SemVm` DSL, `sem_packed` Macro Layouts, Guarded Branches & `sem_vcgen`

Embedded Lean 4 domain-specific language, metaprogramming suite, and weakest-precondition
verification-condition generator over `PanZk.Zkvm.SemVmRegionsEmit` and `PanZk.Zkvm.SemVmRefine`:

1. **Phantom-Typed Wires `W (α : SemTy)` & Guarded Monad `SemM := ReaderT (W .mask) CertSP`:**
   * Phantom types `Mask`, `U64`, `U32`, `ConsPtr`, `HashPtr` over `SP` value IDs.
   * Guard-threaded operators & effects (`a === b`, `a <w b`, `a <=w b`, `a &&w b`, `a ||w b`,
     `a ^w b`, `~w a`, `a +w b`, `a -w b`, `muxW`, `requireW`, `requireEqW`, `requireLtW`,
     `requireLeW`, `hash8W`, `consReadW`, `consAllocW`, `hashReadW`, `hashAllocW`, `callW`,
     `callNextW`, `callRow0W`) automatically intersecting every trap and effect with the active
     `ReaderT` branch guard `g ← read`.
2. **Lean 4 Metaprogramming (`sem_packed`, `sem_when`, `sem_if`, `sem_match_tag`):**
   * `sem_packed Name where f₁ : w₁ ...`: declarative bitfield command elaborator validating
     `∑ wᵢ ≤ 64` and automatically elaborating:
     (a) the pure Lean structure `Name`, validity predicate `Name.WF`, padding predicate
         `Name.padOk`, and `Name.pack` / `Name.unpack`,
     (b) the wire structure `NameW` and guarded in-circuit `SemM` unpacker `Name.unpackW`
         (automatically asserting every explicit `reserved` slice and implicit high padding
         bits `< 64` equal `0#64`!), and
     (c) kernel-checked `[simp]` roundtrip theorems (`unpack_pack_masked`, `unpack_pack`,
         `padOk_pack`, `pack_unpack`, `unpack_wf`) using standard axioms only.
   * `sem_when`, `sem_if`, `sem_match_tag`: structured branching macros that automatically
     narrow the `ReaderT` active guard mask (`withGuard`) and emit an exhaustiveness trap
     (`requireW (c₀ ||w c₁ ||w ...)`).
3. **Compositional Weakest-Precondition Engine & `sem_vcgen` Tactic:**
   * Append-only SSA valuation preservation (`evalSOps_extends`, `evalSOps_status_zero`) and
     self-popping CPS `SemWP` rules for every `SemDsl` primitive and guarded branch.
   * `sem_vcgen` tactic automatically stepping through `SemDsl` regions (including `sem_packed`
     unpackers and `sem_match_tag` multi-branch dispatch) to discharge `evalSrc → Spec` and
     `(SemReg.compile src).circuit.Sat → Spec` in `< 15` lines.
-/

namespace PanZk.Zkvm.SemDsl

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine

set_option autoImplicit false

/-! ## 1. Declarative 64-Bit Bitfield Algebra (Standard-Axiom Kernel Roundtrip Engine) -/

/-- `width` low 1-bits in a 64-bit word (`(1 << width) - 1`). -/
def bitMask64 (width : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ width - 1)

/-- Mask covering bits `[off, off + width)` of a 64-bit word. -/
def sliceMask64 (off width : Nat) : BitVec 64 :=
  (bitMask64 width) <<< off

/-- Extract `width` bits starting at bit `off` from `w : BitVec 64`. -/
def extractField64 (off width : Nat) (w : BitVec 64) : BitVec 64 :=
  if off = 0 then
    if width = 64 then w else w &&& bitMask64 width
  else if off + width = 64 then
    w >>> off
  else
    (w >>> off) &&& bitMask64 width

/-- Mask `v` to `width` bits and shift it to bit offset `off`. -/
def placeField64 (off width : Nat) (v : BitVec 64) : BitVec 64 :=
  if off = 0 then
    if width = 64 then v else v &&& bitMask64 width
  else
    (v &&& bitMask64 width) <<< off

theorem bitMask64_getLsbD (width i : Nat) (_hw : width ≤ 64) (hi : i < 64) :
    (bitMask64 width).getLsbD i = decide (i < width) := by
  unfold bitMask64
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow_sub_one]

theorem bitMask64_64 : bitMask64 64 = BitVec.allOnes 64 := by
  decide

theorem extractField64_getLsbD (off width : Nat) (w : BitVec 64)
    (hw : off + width ≤ 64) (i : Nat) (hi : i < 64) :
    (extractField64 off width w).getLsbD i = (decide (i < width) && w.getLsbD (off + i)) := by
  unfold extractField64
  by_cases h0 : off = 0
  · subst h0
    simp only [↓reduceIte, Nat.zero_add]
    by_cases hw64 : width = 64
    · subst hw64
      simp [hi]
    · simp only [hw64, ↓reduceIte, BitVec.getLsbD_and, bitMask64_getLsbD width i (by omega) hi]
      exact Bool.and_comm _ _
  · simp only [h0, ↓reduceIte]
    by_cases htop : off + width = 64
    · simp only [htop, ↓reduceIte, BitVec.getLsbD_ushiftRight]
      by_cases hlt : i < width
      · simp [hlt]
      · rw [decide_eq_false hlt, Bool.false_and, BitVec.getLsbD_of_ge _ _ (by omega)]
    · simp only [htop, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        bitMask64_getLsbD width i (by omega) hi]
      exact Bool.and_comm _ _

theorem placeField64_getLsbD (off width : Nat) (v : BitVec 64)
    (hw : off + width ≤ 64) (i : Nat) (hi : i < 64) :
    (placeField64 off width v).getLsbD i =
      (decide (off ≤ i) && decide (i < off + width) && v.getLsbD (i - off)) := by
  unfold placeField64
  by_cases h0 : off = 0
  · subst h0
    simp only [↓reduceIte, Nat.zero_le, decide_true, Bool.true_and, Nat.zero_add, Nat.sub_zero]
    by_cases hw64 : width = 64
    · subst hw64; simp [hi]
    · simp only [hw64, ↓reduceIte, BitVec.getLsbD_and, bitMask64_getLsbD width i (by omega) hi]
      exact Bool.and_comm _ _
  · simp only [h0, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hi, decide_true,
      Bool.true_and]
    by_cases hlt : i < off
    · have hnot : ¬ (off ≤ i) := by omega
      simp [hlt, hnot]
    · have hle : off ≤ i := by omega
      have hsub64 : i - off < 64 := by omega
      rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, decide_eq_true hle, Bool.true_and,
        bitMask64_getLsbD width (i - off) (by omega) hsub64]
      by_cases hiw : i < off + width
      · have hsubw : i - off < width := by omega
        simp [hiw, hsubw, Bool.and_comm]
      · have hnsubw : ¬ (i - off < width) := by omega
        simp [hiw, hnsubw]

theorem extractField64_or (off width : Nat) (a b : BitVec 64) (hw : off + width ≤ 64) :
    extractField64 off width (a ||| b) = extractField64 off width a ||| extractField64 off width b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, extractField64_getLsbD off width _ hw i hi]
  cases decide (i < width) <;> simp

theorem extractField64_place_same (off width : Nat) (v : BitVec 64) (hw : off + width ≤ 64) :
    extractField64 off width (placeField64 off width v) = v &&& bitMask64 width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [extractField64_getLsbD off width _ hw i hi, BitVec.getLsbD_and,
    bitMask64_getLsbD width i (by omega) hi]
  by_cases hiw : i < width
  · have hsum : off + i < 64 := by omega
    rw [placeField64_getLsbD off width v hw (off + i) hsum]
    have h1 : off ≤ off + i := by omega
    have h2 : off + i < off + width := by omega
    have h3 : off + i - off = i := by omega
    simp [hiw, h1, h2, h3]
  · simp [hiw]

theorem extractField64_place_disjoint (off₁ w₁ off₂ w₂ : Nat) (v : BitVec 64)
    (h₁ : off₁ + w₁ ≤ 64) (h₂ : off₂ + w₂ ≤ 64)
    (hdisj : off₁ + w₁ ≤ off₂ ∨ off₂ + w₂ ≤ off₁) :
    extractField64 off₁ w₁ (placeField64 off₂ w₂ v) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [extractField64_getLsbD off₁ w₁ _ h₁ i hi, BitVec.getLsbD_zero]
  by_cases hiw : i < w₁
  · have hsum : off₁ + i < 64 := by omega
    rw [placeField64_getLsbD off₂ w₂ v h₂ (off₁ + i) hsum]
    rcases hdisj with hle | hge
    · have hnot : ¬ (off₂ ≤ off₁ + i) := by omega
      simp [hiw, hnot]
    · have hnot : ¬ (off₁ + i < off₂ + w₂) := by omega
      simp [hiw, hnot]
  · simp [hiw]

theorem and_bitMask64_of_lt {x : BitVec 64} {width : Nat}
    (hw : width ≤ 64) (hx : x.toNat < 2 ^ width) :
    x &&& bitMask64 width = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, bitMask64_getLsbD width i hw hi]
  by_cases hiw : i < width
  · simp [hiw]
  · have hpow : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    have hbit : x.getLsbD i = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hpow]
    simp [hiw, hbit]

theorem extractField64_lt (off width : Nat) (w : BitVec 64)
    (hw : off + width ≤ 64) :
    (extractField64 off width w).toNat < 2 ^ width := by
  by_cases hw64 : width = 64
  · subst hw64
    have hoff0 : off = 0 := by omega
    subst hoff0
    simp only [extractField64, ↓reduceIte]
    exact w.isLt
  · have hlt64 : width < 64 := by omega
    have hm : (bitMask64 width).toNat = 2 ^ width - 1 := by
      unfold bitMask64
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have : 2 ^ width < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hlt64
      omega
    have hmask : extractField64 off width w &&& bitMask64 width = extractField64 off width w := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, extractField64_getLsbD off width w hw i hi,
        bitMask64_getLsbD width i (by omega) hi]
      cases decide (i < width) <;> simp
    rw [← hmask, BitVec.toNat_and]
    have hle : (extractField64 off width w).toNat &&& (bitMask64 width).toNat ≤ (bitMask64 width).toNat :=
      Nat.and_le_right
    have hpos : 0 < 2 ^ width := Nat.two_pow_pos width
    omega

theorem sliceMask64_getLsbD (off width : Nat) (hw : off + width ≤ 64) (i : Nat) (hi : i < 64) :
    (sliceMask64 off width).getLsbD i = (decide (off ≤ i) && decide (i < off + width)) := by
  unfold sliceMask64
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < off
  · have hnot : ¬ (off ≤ i) := by omega
    simp [hlt, hnot]
  · have hle : off ≤ i := by omega
    rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, decide_eq_true hle, Bool.true_and,
      bitMask64_getLsbD width (i - off) (by omega) (by omega)]
    by_cases hiw : i < off + width
    · have h1 : i - off < width := by omega
      simp [hiw, h1]
    · have h1 : ¬ (i - off < width) := by omega
      simp [hiw, h1]

theorem placeField64_extractField64 (off width : Nat) (w : BitVec 64) (hw : off + width ≤ 64) :
    placeField64 off width (extractField64 off width w) = w &&& sliceMask64 off width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [placeField64_getLsbD off width _ hw i hi, BitVec.getLsbD_and,
    sliceMask64_getLsbD off width hw i hi]
  by_cases hle : off ≤ i
  · by_cases hiw : i < off + width
    · rw [extractField64_getLsbD off width w hw (i - off) (by omega)]
      have h1 : i - off < width := by omega
      have h2 : off + (i - off) = i := by omega
      simp [hle, hiw, h1, h2]
    · simp [hle, hiw]
  · simp [hle]

theorem and_sliceMask64_of_extract_zero (off width : Nat) (w : BitVec 64)
    (hw : off + width ≤ 64) (hz : extractField64 off width w = 0#64) :
    w &&& sliceMask64 off width = 0#64 := by
  rw [← placeField64_extractField64 off width w hw, hz]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [placeField64_getLsbD off width 0#64 hw i hi]
  simp

theorem bitvec_and_or_left (w m₁ m₂ : BitVec 64) :
    (w &&& m₁) ||| (w &&& m₂) = w &&& (m₁ ||| m₂) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases w.getLsbD i <;> cases m₁.getLsbD i <;> cases m₂.getLsbD i <;> rfl

theorem and_eq_self_of_eq_allOnes (w m : BitVec 64) (hm : m = BitVec.allOnes 64) :
    w &&& m = w := by
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.and_true]

/-! ## 2. Big-Step `evalSOps` Monotonicity & Append-Only SSA Properties -/

/-- Pure word-level big-step evaluator over `List SOp` (`SemVmRefine.estep`). -/
def evalSOps (ops : List SOp) (es : ESt) : ESt :=
  ops.foldl estep es

@[simp] theorem evalSOps_nil (es : ESt) : evalSOps [] es = es := rfl

@[simp] theorem evalSOps_cons (op : SOp) (ops : List SOp) (es : ESt) :
    evalSOps (op :: ops) es = evalSOps ops (estep es op) := rfl

theorem evalSOps_append (ops₁ ops₂ : List SOp) (es : ESt) :
    evalSOps (ops₁ ++ ops₂) es = evalSOps ops₂ (evalSOps ops₁ es) := by
  unfold evalSOps
  exact List.foldl_append

/-- An operation contains no `GF(2^320)` extension-field instruction. -/
def _root_.PanZk.Zkvm.SemVmRegionsEmit.SOp.noField : SOp → Bool
  | .extLin _ _ => false
  | .extMul _ _ => false
  | .extFromWords _ => false
  | .extToWords _ => false
  | _ => true

theorem estepX_of_noField (op : SOp) (h : op.noField = true) (es : ESt) :
    estepX (es, []) op = (estep es op, []) := by
  cases op <;> simp [SOp.noField] at h <;> rfl

theorem foldl_estepX_eq_evalSOps :
    ∀ (ops : List SOp), (∀ op ∈ ops, op.noField = true) → ∀ (es : ESt),
      ops.foldl estepX (es, []) = (evalSOps ops es, [])
  | [], _, _ => rfl
  | op :: ops, h, es => by
    simp only [List.foldl_cons, evalSOps_cons]
    rw [estepX_of_noField op (h op List.mem_cons_self) es]
    exact foldl_estepX_eq_evalSOps ops (fun u hu => h u (List.mem_cons_of_mem _ hu)) (estep es op)

theorem stepX_nslot_of_noField (sb : Nat) (p : RSt × XSt) (op : SOp) (h : op.noField = true) :
    (stepX sb p op).2 = p.2 := by
  cases op <;> simp [SOp.noField] at h <;> rfl

theorem foldl_stepX_x0_of_noField (sb : Nat) :
    ∀ (ops : List SOp), (∀ op ∈ ops, op.noField = true) → ∀ (st : RSt),
      (ops.foldl (stepX sb) (st, x0)).2 = x0
  | [], _, _ => rfl
  | op :: ops, h, st => by
    simp only [List.foldl_cons]
    have h2 : (stepX sb (st, x0) op).2 = x0 := stepX_nslot_of_noField sb (st, x0) op (h op List.mem_cons_self)
    have hpair : stepX sb (st, x0) op = ((stepX sb (st, x0) op).1, x0) := Prod.ext rfl h2
    rw [hpair]
    exact foldl_stepX_x0_of_noField sb ops (fun u hu => h u (List.mem_cons_of_mem _ hu)) _

/-- `es₂` extends `es₁`'s SSA value environment (`es₂.vals = es₁.vals ++ extra`). -/
def _root_.PanZk.Zkvm.SemVmRefine.ESt.Extends (es₁ es₂ : ESt) : Prop :=
  ∃ extra : List (BitVec 64), es₂.vals = es₁.vals ++ extra

theorem _root_.PanZk.Zkvm.SemVmRefine.ESt.Extends.refl (es : ESt) : es.Extends es :=
  ⟨[], by simp⟩

theorem _root_.PanZk.Zkvm.SemVmRefine.ESt.Extends.trans {a b c : ESt}
    (h₁ : a.Extends b) (h₂ : b.Extends c) : a.Extends c := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

theorem estep_vals_len_and_extends (es : ESt) (op : SOp) (h : op.noField = true) :
    (estep es op).vals.length = es.vals.length + op.outs ∧ es.Extends (estep es op) := by
  cases op with
  | const c => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[c], rfl⟩⟩
  | xor a b => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | not a => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | and a b => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | or a b => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | shift a s => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | add a b => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | sub a b => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | mul a b => exact ⟨by simp [estep, ESt.pushAll, SOp.outs], ⟨[_, _], rfl⟩⟩
  | ltu a b => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | isZero a => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | neZero a => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | bit0 a => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | mux m t f => exact ⟨by simp [estep, ESt.push, ESt.pushAll, SOp.outs], ⟨[_], rfl⟩⟩
  | trap c =>
    simp only [estep, trapOp, SOp.outs, Nat.add_zero]
    split <;> exact ⟨rfl, ⟨[], by simp⟩⟩
  | consRead c p =>
    simp only [estep, readOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.pushAll, ESt.ask], ⟨[_, _], rfl⟩⟩
  | consAlloc c f g =>
    simp only [estep, allocOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.push, ESt.pushAll, ESt.ask], ⟨[_], rfl⟩⟩
  | hashRead c p =>
    simp only [estep, hashReadOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.pushAll, ESt.ask], ⟨[_, _, _, _], rfl⟩⟩
  | hashAlloc c v0 v1 v2 v3 =>
    simp only [estep, allocOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.push, ESt.pushAll, ESt.ask], ⟨[_], rfl⟩⟩
  | hash c ins =>
    simp only [estep, hashOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.pushAll, ESt.ask], ⟨[_, _, _, _], rfl⟩⟩
  | call c k a0 a1 cs adj =>
    simp only [estep, callOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.push, ESt.pushAll, ESt.ask], ⟨[_], rfl⟩⟩
  | callRow0 c src a0 a1 cs =>
    simp only [estep, callOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.push, ESt.pushAll, ESt.ask], ⟨[_], rfl⟩⟩
  | hashAl ins nout =>
    exact ⟨by simp [estep, hashAlOp, ESt.pushAll, ESt.ask, SOp.outs], ⟨_, rfl⟩⟩
  | look c src pos a0 a1 cs =>
    simp only [estep, lookOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.pushAll, ESt.ask], ⟨[_, _, _, _], rfl⟩⟩
  | peek c src pos n =>
    simp only [estep, peekOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.pushAll, ESt.ask], ⟨_, rfl⟩⟩
  | tread c key tbl pos n =>
    simp only [estep, treadOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.pushAll, ESt.ask], ⟨_, rfl⟩⟩
  | block c ins =>
    exact ⟨by simp [estep, blockOp, ESt.pushAll, ESt.ask, SOp.outs], ⟨_, rfl⟩⟩
  | twistRd p cell c a =>
    simp only [estep, twistRdOp, SOp.outs]
    split <;> exact ⟨by simp [ESt.push, ESt.pushAll, ESt.ask], ⟨[_], rfl⟩⟩
  | twistWr cell v =>
    exact ⟨by simp [estep, twistWrOp, ESt.ask, SOp.outs], ⟨[], by simp [estep, twistWrOp, ESt.ask]⟩⟩
  | reserve n =>
    exact ⟨by simp [estep, SOp.outs], ⟨[], by simp [estep]⟩⟩
  | extLin _ _ => simp [SOp.noField] at h
  | extMul _ _ => simp [SOp.noField] at h
  | extFromWords _ => simp [SOp.noField] at h
  | extToWords _ => simp [SOp.noField] at h

theorem evalSOps_extends : ∀ (ops : List SOp) (es : ESt),
    (∀ op ∈ ops, op.noField = true) → es.Extends (evalSOps ops es)
  | [], es, _ => ESt.Extends.refl es
  | op :: ops, es, h =>
    ESt.Extends.trans
      (estep_vals_len_and_extends es op (h op List.mem_cons_self)).2
      (evalSOps_extends ops (estep es op) (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem estep_status_zero (es : ESt) (op : SOp) (h : (estep es op).status = 0#64) :
    es.status = 0#64 := by
  by_cases hs : es.status = 0#64
  · exact hs
  · have hruns : ∀ c, es.runs c = false := by
      intro c; simp [ESt.runs, hs]
    cases op <;> simp [estep, trapOp, readOp, allocOp, hashReadOp, hashOp, hashAlOp,
      callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask, hruns] at h <;>
      exact h

theorem evalSOps_status_zero : ∀ (ops : List SOp) (es : ESt),
    (evalSOps ops es).status = 0#64 → es.status = 0#64
  | [], _, h => h
  | op :: ops, es, h =>
    estep_status_zero es op (evalSOps_status_zero ops (estep es op) h)

/-- Ambient SSA valuation `V` agrees with `es` on all indices `< es.vals.length`. -/
def Agree (V : Nat → BitVec 64) (es : ESt) : Prop :=
  ∀ i, i < es.vals.length → V i = es.v i

private theorem getD_append_left {α : Type} (xs ys : List α) (d : α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_self {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp [List.getD_eq_getElem?_getD]

theorem Agree.of_extends {V : Nat → BitVec 64} {es₁ es₂ : ESt}
    (hext : es₁.Extends es₂) (h₂ : Agree V es₂) : Agree V es₁ := by
  obtain ⟨extra, hex⟩ := hext
  intro i hi
  have hi₂ : i < es₂.vals.length := by rw [hex, List.length_append]; omega
  rw [h₂ i hi₂]
  unfold ESt.v
  rw [hex, getD_append_left _ _ _ i hi]

/-! ## 3. Phantom-Typed Wires `W (α : SemTy)`, `CertSP`, & Guarded Monad `SemM` -/

/-- Phantom wire sort of the `SemVm` embedded DSL. -/
inductive SemTy where
  | mask
  | u64
  | u32
  | consPtr
  | hashPtr
  | cap
  deriving DecidableEq, Repr, Inhabited

abbrev Mask    : SemTy := .mask
abbrev U64     : SemTy := .u64
abbrev U32     : SemTy := .u32
abbrev ConsPtr : SemTy := .consPtr
abbrev HashPtr : SemTy := .hashPtr
abbrev Cap     : SemTy := .cap

/-- Phantom-typed wire handle wrapping an `SP` SSA value index. -/
structure W (α : SemTy) where
  id : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Zero-cost upcast of a 32-bit wire to a 64-bit wire. -/
@[inline] def W.toU64 (x : W .u32) : W .u64 := ⟨x.id⟩

/-- Zero-cost phantom cast between `W .u64` and `W .consPtr` / `W .hashPtr`. -/
@[inline] def W.toConsPtr (x : W .u64) : W .consPtr := ⟨x.id⟩
@[inline] def W.toHashPtr (x : W .u64) : W .hashPtr := ⟨x.id⟩
@[inline] def W.fromConsPtr (x : W .consPtr) : W .u64 := ⟨x.id⟩
@[inline] def W.fromHashPtr (x : W .hashPtr) : W .u64 := ⟨x.id⟩

instance : Coe (W .u32) (W .u64) := ⟨W.toU64⟩
instance : Coe (W .consPtr) (W .u64) := ⟨W.fromConsPtr⟩
instance : Coe (W .hashPtr) (W .u64) := ⟨W.fromHashPtr⟩

/-- Certified word-only `SP` action: its emitted `SOp`s contain no field ops, treat `PB.ops` as
strictly write-only, and advance `PB.nvals` in lock-step with `ESt.vals.length`. -/
structure CertSP (α : Type) where
  act : SP α
  wf : ∀ (n nx : Nat) (acc : List SOp),
    let r0 := act.run ⟨n, nx, []⟩
    let r  := act.run ⟨n, nx, acc⟩
    r.1 = r0.1 ∧
    r.2.nvals = r0.2.nvals ∧
    r.2.nexts = nx ∧
    r.2.ops = r0.2.ops ++ acc ∧
    n ≤ r0.2.nvals ∧
    (∀ op ∈ r0.2.ops, op.noField = true) ∧
    (∀ es : ESt, es.vals.length = n → (evalSOps r0.2.ops.reverse es).vals.length = r0.2.nvals)

namespace CertSP

@[inline] def pure {α : Type} (a : α) : CertSP α where
  act := Pure.pure a
  wf n nx acc := ⟨rfl, rfl, rfl, rfl, Nat.le_refl n, fun _ h => by simp [Pure.pure, StateT.pure, StateT.run] at h, fun _ h => h⟩

@[inline] def bind {α β : Type} (m : CertSP α) (k : α → CertSP β) : CertSP β where
  act := m.act >>= fun a => (k a).act
  wf n nx acc := by
    have hm := m.wf n nx acc
    dsimp only at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm
    let r1 := m.act.run ⟨n, nx, []⟩
    have hk := (k r1.1).wf r1.2.nvals nx (r1.2.ops ++ acc)
    dsimp only at hk
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hk
    have hrun_acc : (m.act >>= fun a => (k a).act).run ⟨n, nx, acc⟩ =
        (k r1.1).act.run ⟨r1.2.nvals, nx, r1.2.ops ++ acc⟩ := by
      show (k (m.act.run ⟨n, nx, acc⟩).1).act.run (m.act.run ⟨n, nx, acc⟩).2 = _
      have hst : (m.act.run ⟨n, nx, acc⟩).2 = ⟨r1.2.nvals, nx, r1.2.ops ++ acc⟩ := by
        cases h_pb : (m.act.run ⟨n, nx, acc⟩).2
        simp only [h_pb] at h2 h3 h4
        subst h2 h3 h4; rfl
      rw [h1, hst]
    have hrun_nil : (m.act >>= fun a => (k a).act).run ⟨n, nx, []⟩ =
        (k r1.1).act.run ⟨r1.2.nvals, nx, r1.2.ops⟩ := by
      have hm0 := m.wf n nx []
      dsimp only at hm0
      show (k r1.1).act.run r1.2 = _
      have hst0 : r1.2 = ⟨r1.2.nvals, nx, r1.2.ops⟩ := by
        cases h_pb : r1.2
        have hnx : (m.act.run ⟨n, nx, []⟩).2.nexts = nx := hm0.2.2.1
        rw [h_pb] at hnx
        dsimp only at hnx
        subst hnx; rfl
      rw [hst0]
    have hk0 := (k r1.1).wf r1.2.nvals nx r1.2.ops
    dsimp only at hk0
    obtain ⟨k01, k02, k03, k04, _, _, _⟩ := hk0
    rw [hrun_acc, hrun_nil]
    refine ⟨k1.trans k01.symm, k2.trans k02.symm, k3, ?_, by rw [k02]; exact Nat.le_trans h5 k5, ?_, ?_⟩
    · rw [k4, k04, List.append_assoc]
    · intro op hop
      rw [k04] at hop
      rcases List.mem_append.1 hop with h_in_k | h_in_m
      · exact k6 op h_in_k
      · exact h6 op h_in_m
    · intro es hes
      rw [k04, List.reverse_append, evalSOps_append, k02]
      exact k7 (evalSOps r1.2.ops.reverse es) (h7 es hes)

instance : Monad CertSP where
  pure := CertSP.pure
  bind := CertSP.bind

instance : LawfulMonad CertSP := LawfulMonad.mk'
  (id_map := fun x => by cases x; rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => rfl)

/-- Lift one non-field `SOp` emission into `CertSP`. -/
def emitOp (op : SOp) (h : op.noField = true) : CertSP Nat where
  act := SP.emit op
  wf n nx acc := by
    refine ⟨rfl, rfl, rfl, rfl, Nat.le_add_right n op.outs, ?_, ?_⟩
    · intro u hu
      simp only [SP.emit, StateT.run, Pure.pure, Bind.bind, StateT.bind, StateT.pure, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, List.mem_singleton] at hu
      subst hu; exact h
    · intro es hes
      simp only [SP.emit, StateT.run, Pure.pure, Bind.bind, StateT.bind, StateT.pure, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, List.reverse_cons, List.reverse_nil,
        List.nil_append, evalSOps_cons, evalSOps_nil]
      rw [(estep_vals_len_and_extends es op h).1, hes]

end CertSP

/-- **The Guarded `SemVm` Monad (`SemM`).**
Threads the active branch guard `W .mask` via `ReaderT` over certified `SP` emission. -/
abbrev SemM := ReaderT (W .mask) CertSP

@[inline] def liftCertSP {α : Type} (m : CertSP α) : SemM α := fun _ => m

@[inline] def emitW (α : SemTy) (op : SOp) (h : op.noField = true := by rfl) : SemM (W α) :=
  liftCertSP (W.mk <$> CertSP.emitOp op h)

/-- Lower a `SemM (W α)` computation to `SP Nat` with top-level active guard `allOnes`. -/
def SemM.toSP {α : SemTy} (prog : SemM (W α)) : SP Nat := do
  let topGuard ← SP.const (BitVec.allOnes 64)
  let ret ← (prog ⟨topGuard⟩).act
  return ret.id

/-- Compile a `SemM` region with `ncarry` carried inputs into a `SemSrc`. -/
def SemM.regionC {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α)) : SemSrc :=
  SP.regionC regionId name cost ncarry (SemM.toSP prog)

/-! ### `SemDsl` Core Operators & Automatically Guarded Effects -/

def arg0W (α : SemTy := .u64) : SemM (W α) := pure ⟨0⟩
def arg1W (α : SemTy := .u64) : SemM (W α) := pure ⟨1⟩
def carryInW (i : Nat) (α : SemTy := .u64) : SemM (W α) := pure ⟨2 + i⟩

def constW (c : BitVec 64) : SemM (W .u64) := emitW .u64 (.const c)
def constU32W (c : BitVec 32) : SemM (W .u32) := emitW .u32 (.const (BitVec.setWidth 64 c))
def trueW : SemM (W .mask) := emitW .mask (.const (BitVec.allOnes 64))
def falseW : SemM (W .mask) := emitW .mask (.const 0#64)

def xorW {α : SemTy} (a b : W α) : SemM (W α) := emitW α (.xor a.id b.id)
def andW {α : SemTy} (a b : W α) : SemM (W α) := emitW α (.and a.id b.id)
def orW  {α : SemTy} (a b : W α) : SemM (W α) := emitW α (.or a.id b.id)
def notW {α : SemTy} (a : W α)   : SemM (W α) := emitW α (.not a.id)

def shlW (a : W .u64) (s : UInt8) : SemM (W .u64) := emitW .u64 (.shift a.id (.sll s))
def shrW (a : W .u64) (s : UInt8) : SemM (W .u64) := emitW .u64 (.shift a.id (.srl s))
def rotr64W (a : W .u64) (s : UInt8) : SemM (W .u64) := emitW .u64 (.shift a.id (.rotr64 s))

def addW (a b : W .u64) : SemM (W .u64) := emitW .u64 (.add a.id b.id)
def subW (a b : W .u64) : SemM (W .u64) := emitW .u64 (.sub a.id b.id)
def addKW (a : W .u64) (k : BitVec 64) : SemM (W .u64) := do
  let c ← constW k
  addW a c
def subKW (a : W .u64) (k : BitVec 64) : SemM (W .u64) := do
  let c ← constW k
  subW a c

def isZeroW {α : SemTy} (a : W α) : SemM (W .mask) := emitW .mask (.isZero a.id)
def neZeroW {α : SemTy} (a : W α) : SemM (W .mask) := emitW .mask (.neZero a.id)
def bit0W   {α : SemTy} (a : W α) : SemM (W .mask) := emitW .mask (.bit0 a.id)

def eqW {α : SemTy} (a b : W α) : SemM (W .mask) := do
  let d ← xorW a b
  isZeroW d

def ltW {α : SemTy} (a b : W α) : SemM (W .mask) := emitW .mask (.ltu a.id b.id)

def leW {α : SemTy} (a b : W α) : SemM (W .mask) := do
  let gt ← emitW .mask (.ltu b.id a.id)
  notW gt

def muxW {α : SemTy} (c : W .mask) (t f : W α) : SemM (W α) :=
  emitW α (.mux c.id t.id f.id)

infix:50  " === " => eqW
infix:50  " <w "  => ltW
infix:50  " <=w " => leW
infixl:60 " &&w " => andW
infixl:55 " ||w " => orW
infixl:58 " ^w "  => xorW
prefix:75 "~w "   => notW
infixl:65 " +w "  => addW
infixl:65 " -w "  => subW

/-- Trap when `bad` holds **and** the active `ReaderT` branch guard `g ← read` is active. -/
def trapWhenW (bad : W .mask) : SemM Unit := fun g => do
  let gb ← CertSP.emitOp (.and g.id bad.id) rfl
  let _  ← CertSP.emitOp (.trap gb) rfl
  return ()

/-- Require `ok` under the active `ReaderT` branch guard `g ← read`. -/
def requireW (ok : W .mask) : SemM Unit := do
  let bad ← ~w ok
  trapWhenW bad

/-- Require `a == b` under the active `ReaderT` branch guard. -/
def requireEqW {α : SemTy} (a b : W α) : SemM Unit := do
  let ok ← (a === b)
  requireW ok

/-- Require `a < b` (unsigned) under the active `ReaderT` branch guard. -/
def requireLtW {α : SemTy} (a b : W α) : SemM Unit := do
  let ok ← (a <w b)
  requireW ok

/-- Require `a ≤ b` (unsigned) under the active `ReaderT` branch guard. -/
def requireLeW {α : SemTy} (a b : W α) : SemM Unit := do
  let ok ← (a <=w b)
  requireW ok

/-- Extract `width` bits at offset `off` from 64-bit wire `w` inside `SemM`. -/
def extractFieldW (off width : Nat) (w : W .u64) : SemM (W .u64) := do
  if off = 0 then
    if width = 64 then
      return w
    else
      let m ← constW (bitMask64 width)
      andW w m
  else if off + width = 64 then
    shrW w (UInt8.ofNat off)
  else
    let s ← shrW w (UInt8.ofNat off)
    let m ← constW (bitMask64 width)
    andW s m

/-- Assert that the `[off, off + width)` bit slice of `w` is `0#64` under the active guard. -/
def requireZeroFieldW (off width : Nat) (w : W .u64) : SemM Unit := do
  let slice ← extractFieldW off width w
  let ok ← isZeroW slice
  requireW ok

/-- Guarded 8-word (`64 B`) 1-block sponge compression (`SP.hash64`), enabled by `g ← read`. -/
def hash8W (w0 w1 w2 w3 w4 w5 w6 w7 : W .u64) :
    SemM (W .u64 × W .u64 × W .u64 × W .u64) := fun g => do
  let a ← CertSP.emitOp (.hash g.id [w0.id, w1.id, w2.id, w3.id, w4.id, w5.id, w6.id, w7.id]) rfl
  return (⟨a⟩, ⟨a + 1⟩, ⟨a + 2⟩, ⟨a + 3⟩)

/-- Guarded cons-cell read (`SP.consRead`), enabled by `g ← read`. -/
def consReadW (p : W .consPtr) : SemM (W .u64 × W .u64) := fun g => do
  let a ← CertSP.emitOp (.consRead g.id p.id) rfl
  return (⟨a⟩, ⟨a + 1⟩)

/-- Guarded cons-cell allocation (`SP.consAlloc`), enabled by `g ← read`. -/
def consAllocW (f s : W .u64) : SemM (W .consPtr) := fun g => do
  let p ← CertSP.emitOp (.consAlloc g.id f.id s.id) rfl
  return ⟨p⟩

/-- Guarded 4-word hash record read (`SP.hashRead`), enabled by `g ← read`. -/
def hashReadW (p : W .hashPtr) : SemM (W .u64 × W .u64 × W .u64 × W .u64) := fun g => do
  let a ← CertSP.emitOp (.hashRead g.id p.id) rfl
  return (⟨a⟩, ⟨a + 1⟩, ⟨a + 2⟩, ⟨a + 3⟩)

/-- Guarded 4-word hash record allocation (`SP.hashAlloc`), enabled by `g ← read`. -/
def hashAllocW (v0 v1 v2 v3 : W .u64) : SemM (W .hashPtr) := fun g => do
  let p ← CertSP.emitOp (.hashAlloc g.id v0.id v1.id v2.id v3.id) rfl
  return ⟨p⟩

/-- Guarded region call (`SP.callC`), enabled by `g ← read`. -/
def callW (callee a0 a1 : W .u64) (carry : List (W .u64) := []) : SemM (W .u64) := fun g => do
  let r ← CertSP.emitOp (.call g.id callee.id a0.id a1.id (carry.map W.id) false) rfl
  return ⟨r⟩

/-- Guarded adjacent self-call (`SP.callNext`), enabled by `g ← read`. -/
def callNextW (callee a0 a1 : W .u64) (carry : List (W .u64) := []) : SemM (W .u64) := fun g => do
  let r ← CertSP.emitOp (.call g.id callee.id a0.id a1.id (carry.map W.id) true) rfl
  return ⟨r⟩

/-- Guarded row-0 origin-anchored call (`SP.callRow0`), enabled by `g ← read`. -/
def callRow0W (src : Nat) (a0 a1 : W .u64) (carry : List (W .u64) := []) : SemM (W .u64) := fun g => do
  let r ← CertSP.emitOp (.callRow0 g.id src a0.id a1.id (carry.map W.id)) rfl
  return ⟨r⟩

/-- The read of the memory access at `cell` of port `p` (`SOp.twistRd`), enabled by the guard: the
word read at `addr` (its low `p.logK` bits), `0` when the guard is off. The cell comes from the
region's layout (`SemVmTwistBooks.TwistLayout.cell`); every read is followed by `twistWrW` of the
same cell before the region's next memory access. -/
def twistRdW (p : TwistPort) (cell : Nat) (addr : W .u64) : SemM (W .u64) := fun g => do
  let r ← CertSP.emitOp (.twistRd p cell g.id addr.id) rfl
  return ⟨r⟩

/-- The write of the access at `cell` (`SOp.twistWr`): if its read ran, the word read becomes `v`. -/
def twistWrW (cell : Nat) (v : W .u64) : SemM Unit := fun _ => do
  let _ ← CertSP.emitOp (.twistWr cell v.id) rfl
  return ()

/-- A read of port `p` at `addr`: the access writes back what it read. -/
def twistReadW (p : TwistPort) (cell : Nat) (addr : W .u64) : SemM (W .u64) := do
  let rv ← twistRdW p cell addr
  twistWrW cell rv
  pure rv

/-- A write of `v` to port `p` at `addr`. -/
def twistWriteW (p : TwistPort) (cell : Nat) (addr v : W .u64) : SemM Unit := do
  let _ ← twistRdW p cell addr
  twistWrW cell v

/-- A read-modify-write of port `p` at `addr` in one access: `f` computes the new word from the
old one, and must make no memory access of its own. Returns `(old, new)`. -/
def twistRmwW (p : TwistPort) (cell : Nat) (addr : W .u64) (f : W .u64 → SemM (W .u64)) :
    SemM (W .u64 × W .u64) := do
  let old ← twistRdW p cell addr
  let new ← f old
  twistWrW cell new
  pure (old, new)

/-- Set `n` words of the lane aside (`SOp.reserve`): the region's memory-access cells. -/
def reserveW (n : Nat) : SemM Unit := fun _ => do
  let _ ← CertSP.emitOp (.reserve n) rfl
  return ()

/-- Guarded positional read of public table `tbl` (`SOp.tread`), returning `n` words. -/
def treadW (key : W .u64) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat) :
    SemM (List (W .u64)) := fun g => do
  let a ← CertSP.emitOp (.tread g.id key.id tbl pos n) rfl
  return (List.range n).map fun i => ⟨a + i⟩

/-! ## 4. Structured Guarded Branching Combinators & Syntax (`sem_when`, `sem_if`, `sem_match_tag`) -/

/-- Run `body` under narrowed active branch guard `g &&w cond`. -/
def withGuard {α : Type} (cond : W .mask) (body : SemM α) : SemM α := fun g => do
  let g' ← CertSP.emitOp (.and g.id cond.id) rfl
  body ⟨g'⟩

/-- Execute `body` only when `cond` holds (narrowing the `ReaderT` active guard). -/
def whenW (cond : W .mask) (body : SemM Unit) : SemM Unit :=
  withGuard cond body

/-- Joinable branch result types for `sem_if` and `sem_match_tag` (`Unit`, `W α`, pairs). -/
class SemBranchJoin (R : Type) where
  join : W .mask → R → R → SemM R

instance : SemBranchJoin Unit where
  join _ _ _ := pure ()

instance {α : SemTy} : SemBranchJoin (W α) where
  join c t f := muxW c t f

instance {A B : Type} [SemBranchJoin A] [SemBranchJoin B] : SemBranchJoin (A × B) where
  join c t f := do
    let fst ← SemBranchJoin.join c t.1 f.1
    let snd ← SemBranchJoin.join c t.2 f.2
    return (fst, snd)

@[simp] theorem semBranchJoin_unit (c : W .mask) (t f : Unit) :
    SemBranchJoin.join c t f = Pure.pure () := rfl

@[simp] theorem semBranchJoin_wire {α : SemTy} (c : W .mask) (t f : W α) :
    SemBranchJoin.join c t f = muxW c t f := rfl

@[simp] theorem semBranchJoin_prod {A B : Type} [SemBranchJoin A] [SemBranchJoin B]
    (c : W .mask) (t f : A × B) :
    SemBranchJoin.join c t f = (do
      let fst ← SemBranchJoin.join c t.1 f.1
      let snd ← SemBranchJoin.join c t.2 f.2
      return (fst, snd)) := rfl

/-- Structured guarded conditional: runs `thenBr` under `g &&w cond`, `elseBr` under `g &&w ~cond`,
and joins the branch results via `SemBranchJoin.join` (`muxW` on wires, `()` on `Unit`). -/
def ifW {R : Type} [SemBranchJoin R] (cond : W .mask) (thenBr elseBr : SemM R) : SemM R := do
  let notCond ← ~w cond
  let tVal ← withGuard cond thenBr
  let fVal ← withGuard notCond elseBr
  SemBranchJoin.join cond tVal fVal

/-- Structured syntax: `sem_when cond do ...` -/
macro "sem_when " c:Lean.Parser.Term.termBeforeDo " do " seq:Lean.Parser.Term.doSeq : term => do
  let cTerm : Lean.TSyntax `term := ⟨c.raw⟩
  `(whenW $cTerm (do $seq))

/-- Structured syntax: `sem_if cond then tBr else fBr` -/
macro "sem_if " c:term " then " t:term " else " f:term : term =>
  `(ifW $c $t $f)

syntax semMatchArm := "| " term " => " term

private def elabMatchTagArms (scrut : Lean.TSyntax `term) :
    List (Lean.TSyntax `term × Lean.TSyntax `term) → Lean.MacroM (Lean.TSyntax `term)
  | [] => Lean.Macro.throwError "sem_match_tag requires at least one arm"
  | [(pat, body)] => do
    let scrutId := Lean.mkIdent `__sem_scrut
    `(do
      let $scrutId ← Pure.pure $scrut
      let kLast ← constW $pat
      let cLast ← ($scrutId === kLast)
      requireW cLast
      withGuard cLast $body)
  | (pat, body) :: rest => do
    let scrutId := Lean.mkIdent `__sem_scrut
    let mut condIds : Array (Lean.TSyntax `ident) := #[]
    let mut valIds  : Array (Lean.TSyntax `ident) := #[]
    let allArms := (pat, body) :: rest
    for idx in [:allArms.length] do
      condIds := condIds.push (Lean.mkIdent (Lean.Name.mkSimple s!"__sem_c_{idx}"))
      valIds  := valIds.push  (Lean.mkIdent (Lean.Name.mkSimple s!"__sem_v_{idx}"))
    let mut stmts : Array (Lean.TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $scrutId ← Pure.pure $scrut))
    for idx in [:allArms.length] do
      let (p, _) := allArms[idx]!
      let cid := condIds[idx]!
      let kid := Lean.mkIdent (Lean.Name.mkSimple s!"__sem_k_{idx}")
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $kid ← constW $p))
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $cid ← ($scrutId === $kid)))
    -- Fold exhaustiveness mask `c0 ||w c1 ||w ...`
    let mut anyId := condIds[0]!
    for idx in [1:condIds.size] do
      let nextCond := condIds[idx]!
      let orId := Lean.mkIdent (Lean.Name.mkSimple s!"__sem_any_{idx}")
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $orId ← ($anyId ||w $nextCond)))
      anyId := orId
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| requireW $anyId))
    -- Execute each arm under its narrowed guard `withGuard c_i body_i`
    for idx in [:allArms.length] do
      let (_, b) := allArms[idx]!
      let cid := condIds[idx]!
      let vid := valIds[idx]!
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $vid ← withGuard $cid $b))
    -- Fold `SemBranchJoin.join` from right to left (`join c_0 v_0 (join c_1 v_1 ... v_last)`)
    let mut accId := valIds[valIds.size - 1]!
    for step in [1:valIds.size] do
      let idx := valIds.size - 1 - step
      let cid := condIds[idx]!
      let vid := valIds[idx]!
      let jid := Lean.mkIdent (Lean.Name.mkSimple s!"__sem_join_{idx}")
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $jid ← SemBranchJoin.join $cid $vid $accId))
      accId := jid
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| return $accId))
    `(do $[$stmts]*)

/-- Exhaustive multi-way tag dispatch macro (`sem_match_tag`):
Evaluates `scrut`, compares against each arm constant `kᵢ`, emits an automatic exhaustiveness
trap `requireW (c₀ ||w c₁ ||w ...)`, runs each arm under narrowed active guard `withGuard cᵢ`,
and joins all arm results via `SemBranchJoin.join` (`muxW` on wires, `()` on `Unit`). -/
macro "sem_match_tag " scrut:term " with" arms:(semMatchArm)+ : term => do
  let mut parsed : List (Lean.TSyntax `term × Lean.TSyntax `term) := []
  for arm in arms do
    match arm with
    | `(semMatchArm| | $p:term => $b:term) => parsed := parsed ++ [(p, b)]
    | _ => Lean.Macro.throwUnsupported
  elabMatchTagArms scrut parsed

/-! ## 5. `sem_packed` Command Elaborator (64-Bit Declarative Bitfields + Roundtrip Proofs) -/

section SemPackedMeta

open Lean Elab Command Meta

private structure SliceSpec where
  ident?   : Option (TSyntax `ident)
  nameStr  : String
  off      : Nat
  width    : Nat
  reserved : Bool

syntax semPackedField := ident " : " num

/-- `sem_packed Name where field₁ : width₁ ...`
Elaborates pure packed structure `Name`, `Name.WF`, `Name.padOk`, `Name.pack`, `Name.unpack`,
kernel-checked `[simp]` roundtrip theorems, wire structure `NameW`, and guarded in-circuit
`Name.unpackW` (automatically asserting all `reserved` / `_pad` and trailing `< 64` bits equal `0`). -/
syntax (name := semPackedDecl) (Lean.Parser.Command.docComment)?
  "sem_packed " ident " where" sepByIndentSemicolon(semPackedField) : command

private def mkAndChain (ts : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  if h : ts.size = 0 then
    `(True)
  else
    let mut acc := ts[0]
    for i in [1:ts.size] do
      let nxt := ts[i]!
      acc ← `($acc ∧ $nxt)
    return acc

private def mkOrBvChain (ts : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  if h : ts.size = 0 then
    `(0#64)
  else
    let mut acc := ts[0]
    for i in [1:ts.size] do
      let nxt := ts[i]!
      acc ← `($acc ||| $nxt)
    return acc

@[command_elab semPackedDecl] def elabSemPacked : CommandElab
  | `($[$doc?:docComment]? sem_packed $structId:ident where $[$fIds:ident : $fWidths:num];*) => do
    let _ := doc?
    let structName := structId.getId
    let mut off : Nat := 0
    let mut seen : List String := []
    let mut slices : Array SliceSpec := #[]
    let fIdsArr : Array (TSyntax `ident) := fIds
    let fWidthsArr : Array (TSyntax `num) := fWidths
    for i in [:fIdsArr.size] do
      let fid : TSyntax `ident := fIdsArr[i]!
      let fnum : TSyntax `num := fWidthsArr[i]!
      let fstr := fid.getId.toString
      let w := fnum.getNat
      if w == 0 then
        throwErrorAt fnum s!"sem_packed '{structName}': field '{fstr}' width must be > 0"
      if off + w > 64 then
        throwErrorAt fnum s!"sem_packed '{structName}': total bit width {off + w} exceeds 64 bits"
      let isRes := fstr == "reserved" || fstr.startsWith "_"
      if !isRes then
        if seen.contains fstr then
          throwErrorAt fid s!"sem_packed '{structName}': duplicate field '{fstr}'"
        seen := fstr :: seen
      slices := slices.push { ident? := if isRes then none else some fid, nameStr := fstr, off, width := w, reserved := isRes }
      off := off + w
    if off < 64 then
      slices := slices.push { ident? := none, nameStr := "_trailing_pad", off, width := 64 - off, reserved := true }
    let dataSlices := slices.filter (!·.reserved)
    let padSlices  := slices.filter (·.reserved)
    if dataSlices.isEmpty then
      throwErrorAt structId s!"sem_packed '{structName}': must contain at least one non-reserved field"

    -- 1. Pure Lean structure `Name` and wire structure `NameW`
    let mut pureFields : Array (TSyntax `Lean.Parser.Command.structExplicitBinder) := #[]
    let mut wireFields : Array (TSyntax `Lean.Parser.Command.structExplicitBinder) := #[]
    for ds in dataSlices do
      let fid := ds.ident?.get!.getId
      let fIdent := mkIdent fid
      pureFields := pureFields.push (← `(Lean.Parser.Command.structExplicitBinder| ($fIdent : BitVec 64)))
      wireFields := wireFields.push (← `(Lean.Parser.Command.structExplicitBinder| ($fIdent : PanZk.Zkvm.SemDsl.W .u64)))
    let wireStructId := mkIdent (structName.appendAfter "W")
    elabCommand (← `(command|
      structure $structId where
        $[$pureFields]*
        deriving DecidableEq, Repr, Inhabited))
    elabCommand (← `(command|
      structure $wireStructId where
        $[$wireFields]*))

    -- Qualified names inside `<structId>` namespace
    let wfId         := mkIdent (structName ++ `WF)
    let padOkId      := mkIdent (structName ++ `padOk)
    let packId       := mkIdent (structName ++ `pack)
    let unpackId     := mkIdent (structName ++ `unpack)
    let unpackWId    := mkIdent (structName ++ `unpackW)
    let unpPackMskId := mkIdent (structName ++ `unpack_pack_masked)
    let unpPackId    := mkIdent (structName ++ `unpack_pack)
    let padOkPackId  := mkIdent (structName ++ `padOk_pack)
    let packUnpId    := mkIdent (structName ++ `pack_unpack)
    let unpackWfId   := mkIdent (structName ++ `unpack_wf)

    -- 2. `WF`, `padOk`, `pack`, `unpack`
    let sVar := mkIdent `s
    let wVar := mkIdent `w
    let mut wfClauses : Array (TSyntax `term) := #[]
    let mut packTerms : Array (TSyntax `term) := #[]
    let mut dataIdents : Array (TSyntax `ident) := #[]
    let mut unpackVals : Array (TSyntax `term) := #[]
    let mut maskedVals : Array (TSyntax `term) := #[]
    for ds in dataSlices do
      let fIdent := mkIdent ds.ident?.get!.getId
      let offLit := Syntax.mkNumLit (toString ds.off)
      let widLit := Syntax.mkNumLit (toString ds.width)
      dataIdents := dataIdents.push fIdent
      wfClauses := wfClauses.push (← `(($sVar.$fIdent).toNat < 2 ^ $widLit))
      packTerms := packTerms.push (← `(PanZk.Zkvm.SemDsl.placeField64 $offLit $widLit $sVar.$fIdent))
      unpackVals := unpackVals.push (← `(PanZk.Zkvm.SemDsl.extractField64 $offLit $widLit $wVar))
      maskedVals := maskedVals.push (← `($sVar.$fIdent &&& PanZk.Zkvm.SemDsl.bitMask64 $widLit))

    let mut padClauses : Array (TSyntax `term) := #[]
    for ps in padSlices do
      let offLit := Syntax.mkNumLit (toString ps.off)
      let widLit := Syntax.mkNumLit (toString ps.width)
      padClauses := padClauses.push (← `(PanZk.Zkvm.SemDsl.extractField64 $offLit $widLit $wVar = 0#64))

    let wfBody ← liftMacroM <| mkAndChain wfClauses
    let padBody ← liftMacroM <| mkAndChain padClauses
    let packBody ← liftMacroM <| mkOrBvChain packTerms

    elabCommand (← `(command| def $wfId ($sVar : $structId) : Prop := $wfBody))
    elabCommand (← `(command| def $padOkId ($wVar : BitVec 64) : Prop := $padBody))
    elabCommand (← `(command| def $packId ($sVar : $structId) : BitVec 64 := $packBody))
    elabCommand (← `(command| def $unpackId ($wVar : BitVec 64) : $structId := { $[$dataIdents:ident := $unpackVals:term],* }))

    -- 3. Kernel-checked `[simp]` roundtrip & validity theorems (standard axioms only!)
    elabCommand (← `(command|
      @[simp] theorem $unpPackMskId ($sVar : $structId) :
          $unpackId ($packId $sVar) = { $[$dataIdents:ident := $maskedVals:term],* } := by
        simp +decide only [$unpackId:ident, $packId:ident,
          PanZk.Zkvm.SemDsl.extractField64_or,
          PanZk.Zkvm.SemDsl.extractField64_place_same,
          PanZk.Zkvm.SemDsl.extractField64_place_disjoint,
          BitVec.or_zero, BitVec.zero_or]))

    -- `unpack (pack s) = s` when `s.WF`
    elabCommand (← `(command|
      @[simp] theorem $unpPackId ($sVar : $structId) (h : $wfId $sVar) :
          $unpackId ($packId $sVar) = $sVar := by
        rw [$unpPackMskId:ident]
        unfold $wfId at h
        cases $sVar:ident
        dsimp only at h ⊢
        simp +decide only [PanZk.Zkvm.SemDsl.and_bitMask64_of_lt, h]))

    -- `padOk (pack s)`
    elabCommand (← `(command|
      @[simp] theorem $padOkPackId ($sVar : $structId) :
          $padOkId ($packId $sVar) := by
        unfold $padOkId
        simp +decide only [$packId:ident,
          PanZk.Zkvm.SemDsl.extractField64_or,
          PanZk.Zkvm.SemDsl.extractField64_place_disjoint,
          BitVec.or_zero, BitVec.zero_or, and_self, trivial]))

    -- `WF (unpack w)`
    elabCommand (← `(command|
      @[simp] theorem $unpackWfId ($wVar : BitVec 64) :
          $wfId ($unpackId $wVar) := by
        unfold $wfId $unpackId
        dsimp only
        simp +decide only [PanZk.Zkvm.SemDsl.extractField64_lt, and_self]))

    -- `pack (unpack w) = w` when `padOk w`
    let mut allSliceMasks : Array (TSyntax `term) := #[]
    for sl in slices do
      let offLit := Syntax.mkNumLit (toString sl.off)
      let widLit := Syntax.mkNumLit (toString sl.width)
      allSliceMasks := allSliceMasks.push (← `(($wVar &&& PanZk.Zkvm.SemDsl.sliceMask64 $offLit $widLit)))
    let fullMaskExpr ← liftMacroM <| mkOrBvChain allSliceMasks
    elabCommand (← `(command|
      @[simp] theorem $packUnpId {$wVar : BitVec 64} (hpad : $padOkId $wVar) :
          $packId ($unpackId $wVar) = $wVar := by
        unfold $padOkId at hpad
        have hpad_zero : $fullMaskExpr = $packId ($unpackId $wVar) := by
          simp +decide only [$packId:ident, $unpackId:ident,
            PanZk.Zkvm.SemDsl.placeField64_extractField64,
            PanZk.Zkvm.SemDsl.and_sliceMask64_of_extract_zero, hpad,
            BitVec.or_zero, BitVec.zero_or]
        rw [← hpad_zero]
        simp only [PanZk.Zkvm.SemDsl.bitvec_and_or_left]
        exact PanZk.Zkvm.SemDsl.and_eq_self_of_eq_allOnes $wVar _ (by decide)))

    -- 4. Guarded in-circuit `SemM` unpacker `Name.unpackW` (asserting all reserved padding == 0!)
    let wordArg := mkIdent `word
    let mut doItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    let mut retFieldVals : Array (TSyntax `term) := #[]
    for sl in slices do
      let offLit := Syntax.mkNumLit (toString sl.off)
      let widLit := Syntax.mkNumLit (toString sl.width)
      match sl.ident? with
      | some fid =>
        let fIdent := mkIdent fid.getId
        doItems := doItems.push (← `(Lean.Parser.Term.doSeqItem|
          let $fIdent ← PanZk.Zkvm.SemDsl.extractFieldW $offLit $widLit $wordArg))
        retFieldVals := retFieldVals.push (← `($fIdent))
      | none =>
        doItems := doItems.push (← `(Lean.Parser.Term.doSeqItem|
          PanZk.Zkvm.SemDsl.requireZeroFieldW $offLit $widLit $wordArg))
    doItems := doItems.push (← `(Lean.Parser.Term.doSeqItem|
      return ({ $[$dataIdents:ident := $retFieldVals:term],* } : $wireStructId)))
    elabCommand (← `(command|
      def $unpackWId ($wordArg : PanZk.Zkvm.SemDsl.W .u64) :
          PanZk.Zkvm.SemDsl.SemM $wireStructId := do
        $[$doItems]*))
  | _ => throwUnsupportedSyntax

end SemPackedMeta

/-! ## 6. Compositional Weakest-Precondition Symbolic Evaluator (`SemWP`) & `sem_vcgen` Tactic -/

/-- Run `m : SemM α` under guard wire `g` from value index `n`, returning `(result, nextValIdx, ops)`. -/
def runSem {α : Type} (m : SemM α) (g : W .mask) (n : Nat) : α × Nat × List SOp :=
  let r := (m g).act.run ⟨n, 0, []⟩
  (r.1, r.2.nvals, r.2.ops.reverse)

theorem runSem_pure {α : Type} (a : α) (g : W .mask) (n : Nat) :
    runSem (Pure.pure a) g n = (a, n, []) := rfl

theorem sem_pure_bind {α β : Type} (a : α) (k : α → SemM β) :
    (Pure.pure a >>= k) = k a := rfl

theorem sem_bind_assoc {α β γ : Type} (m : SemM α) (f : α → SemM β) (g : β → SemM γ) :
    ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := rfl

theorem runSem_bind {α β : Type} (m : SemM α) (k : α → SemM β) (g : W .mask) (n : Nat) :
    let r1 := runSem m g n
    let r2 := runSem (k r1.1) g r1.2.1
    runSem (m >>= k) g n = (r2.1, r2.2.1, r1.2.2 ++ r2.2.2) := by
  dsimp only
  let r1 := (m g).act.run ⟨n, 0, []⟩
  have hm := (m g).wf n 0 []
  dsimp only at hm
  have hr1_pb : r1.2 = ⟨r1.2.nvals, 0, r1.2.ops⟩ := by
    cases h : r1.2
    have hnx : r1.2.nexts = 0 := hm.2.2.1
    rw [h] at hnx; dsimp only at hnx; subst hnx; rfl
  have hk := (k r1.1 g).wf r1.2.nvals 0 r1.2.ops
  dsimp only at hk
  obtain ⟨k1, k2, _, k4, _, _, _⟩ := hk
  have hlhs : runSem (m >>= k) g n =
      (((k r1.1 g).act.run ⟨r1.2.nvals, 0, r1.2.ops⟩).1,
       ((k r1.1 g).act.run ⟨r1.2.nvals, 0, r1.2.ops⟩).2.nvals,
       ((k r1.1 g).act.run ⟨r1.2.nvals, 0, r1.2.ops⟩).2.ops.reverse) := by
    unfold runSem
    show (((k r1.1 g).act.run r1.2).1, ((k r1.1 g).act.run r1.2).2.nvals,
      ((k r1.1 g).act.run r1.2).2.ops.reverse) = _
    rw [hr1_pb]
  rw [hlhs, k1, k2, k4, List.reverse_append]
  rfl

/-- **Compositional Weakest-Precondition Judgment (`SemWP`).**
Under ambient total SSA valuation `V`, active guard wire `g` whose bit 0 evaluates to `gVal`,
current value count `n`, and current semantic state `es`: whenever `runSem m g n = (a, n', ops)`
and `es' = evalSOps ops es` reaches `es'.status = 0#64` with `Agree V es'`, `Post a n' es'` holds. -/
structure SemWP (V : Nat → BitVec 64) (g : W .mask) (gVal : Bool) (n : Nat) (es : ESt)
    {α : Type} (m : SemM α) (Post : α → Nat → ESt → Prop) : Prop where
  hold :
    es.vals.length = n →
    g.id < n →
    (V g.id).getLsbD 0 = gVal →
    Agree V (evalSOps (runSem m g n).2.2 es) →
    (evalSOps (runSem m g n).2.2 es).status = 0#64 →
    Post (runSem m g n).1 (runSem m g n).2.1 (evalSOps (runSem m g n).2.2 es)

theorem SemWP.pure {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {a : α} {Post : α → Nat → ESt → Prop}
    (h : es.vals.length = n → Agree V es → es.status = 0#64 → Post a n es) :
    SemWP V g gVal n es (Pure.pure a) Post := ⟨by
  intro hlen _ _ hAg hSt
  exact h hlen hAg hSt⟩

theorem SemWP.weaken {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {m : SemM α} {P Q : α → Nat → ESt → Prop}
    (hm : SemWP V g gVal n es m P)
    (himp : ∀ a n' es', n ≤ n' → P a n' es' → Q a n' es') :
    SemWP V g gVal n es m Q := ⟨by
  intro hlen hg hgVal hAg hSt
  have hle : n ≤ (runSem m g n).2.1 := ((m g).wf n 0 []).2.2.2.2.1
  exact himp _ _ _ hle (hm.hold hlen hg hgVal hAg hSt)⟩

/-- **Compositional Monadic Step Rule (`SemWP.step`).** -/
theorem SemWP.step {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α β : Type} {m : SemM α} {k : α → SemM β}
    {P : α → Nat → ESt → Prop} {Goal : β → Nat → ESt → Prop}
    (hm : SemWP V g gVal n es₀ m P)
    (hk : ∀ a n₁ es₁, n ≤ n₁ → P a n₁ es₁ →
      SemWP V g gVal n₁ es₁ (k a) Goal) :
    SemWP V g gVal n es₀ (m >>= k) Goal := ⟨by
  intro hlen₀ hg₀ hgVal
  have hbind := runSem_bind m k g n
  dsimp only at hbind ⊢
  rw [hbind]
  dsimp only
  rw [evalSOps_append]
  intro hAg₂ hSt₂
  let r1 := runSem m g n
  let es₁ := evalSOps r1.2.2 es₀
  let r2 := runSem (k r1.1) g r1.2.1
  have hm_wf := (m g).wf n 0 []
  dsimp only at hm_wf
  have hle₁ : n ≤ r1.2.1 := hm_wf.2.2.2.2.1
  have hlen₁ : es₁.vals.length = r1.2.1 := hm_wf.2.2.2.2.2.2 es₀ hlen₀
  have hk_wf := (k r1.1 g).wf r1.2.1 0 []
  dsimp only at hk_wf
  have hk_nof : ∀ op ∈ r2.2.2, op.noField = true := fun op hop =>
    hk_wf.2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext₁₂ : es₁.Extends (evalSOps r2.2.2 es₁) := evalSOps_extends r2.2.2 es₁ hk_nof
  have hAg₁ : Agree V es₁ := Agree.of_extends hext₁₂ hAg₂
  have hSt₁ : es₁.status = 0#64 := evalSOps_status_zero r2.2.2 es₁ hSt₂
  have hPa : P r1.1 r1.2.1 es₁ := hm.hold hlen₀ hg₀ hgVal hAg₁ hSt₁
  have hg₁ : g.id < r1.2.1 := Nat.lt_of_lt_of_le hg₀ hle₁
  exact (hk r1.1 r1.2.1 es₁ hle₁ hPa).hold hlen₁ hg₁ hgVal hAg₂ hSt₂⟩

/-! ### Helper Bit-0 Mask Simplifications (`@[simp]`) -/

@[simp] theorem maskOf_getLsbD_zero (b : Bool) : (maskOf b).getLsbD 0 = b := by
  cases b <;> rfl

@[simp] theorem shiftOp_sll_eval (s : UInt8) (x : BitVec 64) :
    (ShiftOp.sll s).eval x = x <<< s.toNat := by
  unfold ShiftOp.eval
  by_cases h : s.toNat ≥ 64
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt : i < s.toNat := by omega
    simp [hi, hlt]
  · simp [h]

@[simp] theorem shiftOp_srl_eval (s : UInt8) (x : BitVec 64) :
    (ShiftOp.srl s).eval x = x >>> s.toNat := by
  unfold ShiftOp.eval
  by_cases h : s.toNat ≥ 64
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]
  · simp [h]

@[simp] theorem shiftOp_rotr64_eval (s : UInt8) (x : BitVec 64) :
    (ShiftOp.rotr64 s).eval x = x.rotateRight (s.toNat % 64) := rfl

/-! ### Atomic `SemWP` Primitive Rules -/

private theorem agree_push_val {V : Nat → BitVec 64} {es : ESt} {x : BitVec 64}
    (hAg : Agree V (es.push x)) :
    V es.vals.length = x := by
  have hlt : es.vals.length < (es.push x).vals.length := by
    simp [ESt.push, ESt.pushAll]
  rw [hAg es.vals.length hlt]
  simp [ESt.push, ESt.pushAll, ESt.v]

private theorem agree_lookup {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) :
    es.v i = V i :=
  ((Agree.of_extends hext hAg) i hi).symm

theorem wp_arg0W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (α : SemTy) (hn : 0 < n) :
    SemWP V g gVal n es (arg0W α) (fun w n' es' =>
      n' = n ∧ es' = es ∧ w.id = 0 ∧ w.id < n' ∧ V w.id = V 0) :=
  SemWP.pure fun _ _ _ => ⟨rfl, rfl, rfl, hn, rfl⟩

theorem wp_arg1W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (α : SemTy) (hn : 1 < n) :
    SemWP V g gVal n es (arg1W α) (fun w n' es' =>
      n' = n ∧ es' = es ∧ w.id = 1 ∧ w.id < n' ∧ V w.id = V 1) :=
  SemWP.pure fun _ _ _ => ⟨rfl, rfl, rfl, hn, rfl⟩

theorem wp_carryInW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (i : Nat) (α : SemTy) (hn : 2 + i < n) :
    SemWP V g gVal n es (carryInW i α) (fun w n' es' =>
      n' = n ∧ es' = es ∧ w.id = 2 + i ∧ w.id < n' ∧ V w.id = V (2 + i)) :=
  SemWP.pure fun _ _ _ => ⟨rfl, rfl, rfl, hn, rfl⟩

theorem wp_constW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} (c : BitVec 64) :
    SemWP V g gVal n es (constW c) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = c) := ⟨by
  intro hlen _ _ hAg _
  have hv := agree_push_val hAg
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_constU32W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} (c : BitVec 32) :
    SemWP V g gVal n es (constU32W c) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = BitVec.setWidth 64 c) := ⟨by
  intro hlen _ _ hAg _
  have hv := agree_push_val hAg
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_trueW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} :
    SemWP V g gVal n es trueW (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf true) := ⟨by
  intro hlen _ _ hAg _
  have hv := agree_push_val hAg
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_falseW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} :
    SemWP V g gVal n es falseW (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf false) := ⟨by
  intro hlen _ _ hAg _
  have hv := agree_push_val hAg
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_xorW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a ^w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id ^^^ V b.id) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (es.v a.id ^^^ es.v b.id)) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hvb := agree_lookup hext hAg (hlen ▸ hb)
  have hv := agree_push_val hAg
  rw [hlen, hva, hvb] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_andW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a &&w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id &&& V b.id) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (es.v a.id &&& es.v b.id)) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hvb := agree_lookup hext hAg (hlen ▸ hb)
  have hv := agree_push_val hAg
  rw [hlen, hva, hvb] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_orW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a ||w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id ||| V b.id) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (es.v a.id ||| es.v b.id)) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hvb := agree_lookup hext hAg (hlen ▸ hb)
  have hv := agree_push_val hAg
  rw [hlen, hva, hvb] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_notW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a : W α} (ha : a.id < n) :
    SemWP V g gVal n es (~w a) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = ~~~(V a.id)) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (~~~es.v a.id)) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_shlW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {s : UInt8} (ha : a.id < n) :
    SemWP V g gVal n es (shlW a s) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id <<< s.toNat) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push ((ShiftOp.sll s).eval (es.v a.id))) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva, shiftOp_sll_eval] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_shrW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {s : UInt8} (ha : a.id < n) :
    SemWP V g gVal n es (shrW a s) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id >>> s.toNat) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push ((ShiftOp.srl s).eval (es.v a.id))) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva, shiftOp_srl_eval] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_rotr64W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {s : UInt8} (ha : a.id < n) :
    SemWP V g gVal n es (rotr64W a s) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = (V a.id).rotateRight (s.toNat % 64)) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push ((ShiftOp.rotr64 s).eval (es.v a.id))) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva, shiftOp_rotr64_eval] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_addW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a +w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id + V b.id) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (es.v a.id + es.v b.id)) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hvb := agree_lookup hext hAg (hlen ▸ hb)
  have hv := agree_push_val hAg
  rw [hlen, hva, hvb] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_subW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a -w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id - V b.id) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (es.v a.id - es.v b.id)) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hvb := agree_lookup hext hAg (hlen ▸ hb)
  have hv := agree_push_val hAg
  rw [hlen, hva, hvb] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_addKW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {k : BitVec 64} (ha : a.id < n) :
    SemWP V g gVal n es (addKW a k) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id + k) := by
  unfold addKW
  apply (wp_constW k).step; intro c n₁ _ hle ⟨hn₁, hc, hlog₁, hvc⟩
  refine (wp_addW (Nat.lt_of_lt_of_le ha hle) hc).weaken fun w n₂ _ _ ⟨hn₂, hw, hlog₂, hvw⟩ => ?_
  exact ⟨Nat.lt_trans hn₁ hn₂, hw, hlog₂.trans hlog₁, by rw [hvw, hvc]⟩

theorem wp_subKW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {k : BitVec 64} (ha : a.id < n) :
    SemWP V g gVal n es (subKW a k) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id - k) := by
  unfold subKW
  apply (wp_constW k).step; intro c n₁ _ hle ⟨hn₁, hc, hlog₁, hvc⟩
  refine (wp_subW (Nat.lt_of_lt_of_le ha hle) hc).weaken fun w n₂ _ _ ⟨hn₂, hw, hlog₂, hvw⟩ => ?_
  exact ⟨Nat.lt_trans hn₁ hn₂, hw, hlog₂.trans hlog₁, by rw [hvw, hvc]⟩

theorem wp_isZeroW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a : W α} (ha : a.id < n) :
    SemWP V g gVal n es (isZeroW a) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf (decide (V a.id = 0#64))) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (maskOf (decide (es.v a.id = 0#64)))) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_neZeroW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a : W α} (ha : a.id < n) :
    SemWP V g gVal n es (neZeroW a) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf (decide (V a.id ≠ 0#64))) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (maskOf (decide (es.v a.id ≠ 0#64)))) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_bit0W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a : W α} (ha : a.id < n) :
    SemWP V g gVal n es (bit0W a) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf ((V a.id).getLsbD 0)) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (maskOf ((es.v a.id).getLsbD 0))) := ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hv := agree_push_val hAg
  rw [hlen, hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_eqW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a === b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf (decide (V a.id = V b.id))) := by
  unfold eqW
  apply (wp_xorW ha hb).step; intro d n₁ _ _ ⟨hn₁, hdid, hlog₁, hvd⟩
  refine (wp_isZeroW hdid).weaken fun w n₂ _ _ ⟨hn₂, hw, hlog₂, hvw⟩ => ?_
  have heq : decide (V a.id ^^^ V b.id = 0#64) = decide (V a.id = V b.id) := by
    by_cases h : V a.id = V b.id
    · simp [h]
    · have hnz : V a.id ^^^ V b.id ≠ 0#64 := fun hz => h (BitVec.xor_eq_zero_iff.1 hz)
      simp [h, hnz]
  rw [hvd, heq] at hvw
  exact ⟨Nat.lt_trans hn₁ hn₂, hw, hlog₂.trans hlog₁, hvw⟩

theorem wp_ltW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a <w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
      V w.id = maskOf (decide ((V a.id).toNat < (V b.id).toNat))) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (maskOf (decide ((es.v a.id).toNat < (es.v b.id).toNat)))) :=
    ⟨[_], rfl⟩
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hvb := agree_lookup hext hAg (hlen ▸ hb)
  have hv := agree_push_val hAg
  rw [hlen, hva, hvb] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

private theorem not_maskOf (b : Bool) : ~~~(maskOf b) = maskOf (!b) := by
  cases b <;> decide

theorem wp_leW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (a <=w b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
      V w.id = maskOf (decide ((V a.id).toNat ≤ (V b.id).toNat))) := by
  unfold leW
  have hgt : SemWP V g gVal n es (emitW .mask (.ltu b.id a.id)) (fun gt n₁ es₁ =>
      n < n₁ ∧ gt.id < n₁ ∧ es₁.log = es.log ∧
      V gt.id = maskOf (decide ((V b.id).toNat < (V a.id).toNat))) :=
    wp_ltW hb ha
  apply hgt.step; intro gt n₁ _ _ ⟨hn₁, hgtid, hlog₁, hvgt⟩
  refine (wp_notW hgtid).weaken fun w n₂ _ _ ⟨hn₂, hw, hlog₂, hvw⟩ => ?_
  have hle : (!decide ((V b.id).toNat < (V a.id).toNat)) = decide ((V a.id).toNat ≤ (V b.id).toNat) := by
    by_cases h : (V b.id).toNat < (V a.id).toNat
    · have hnot : ¬ ((V a.id).toNat ≤ (V b.id).toNat) := by omega
      simp [h, hnot]
    · have hok : (V a.id).toNat ≤ (V b.id).toNat := by omega
      simp [h, hok]
  rw [hvgt, not_maskOf, hle] at hvw
  exact ⟨Nat.lt_trans hn₁ hn₂, hw, hlog₂.trans hlog₁, hvw⟩

theorem wp_muxW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {c : W .mask} {t f : W α}
    (hc : c.id < n) (ht : t.id < n) (hf : f.id < n) :
    SemWP V g gVal n es (muxW c t f) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
      V w.id = (if (V c.id).getLsbD 0 then V t.id else V f.id)) := ⟨by
  intro hlen _ _ hAg _
  have hext : es.Extends (es.push (if (es.v c.id).getLsbD 0 then es.v t.id else es.v f.id)) :=
    ⟨[_], rfl⟩
  have hvc := agree_lookup hext hAg (hlen ▸ hc)
  have hvt := agree_lookup hext hAg (hlen ▸ ht)
  have hvf := agree_lookup hext hAg (hlen ▸ hf)
  have hv := agree_push_val hAg
  rw [hlen, hvc, hvt, hvf] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_trapWhenW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {bad : W .mask} (hbad : bad.id < n) :
    SemWP V g gVal n es (trapWhenW bad) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → (V bad.id).getLsbD 0 = false)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, trapWhenW] at hAg hSt ⊢
  let es₁ := es.push (es.v g.id &&& es.v bad.id)
  have htrap : estep es₁ (.trap n) = trapOp (es₁.runs (es₁.v n)) es₁ := rfl
  change Agree V (estep es₁ (.trap n)) at hAg
  change (estep es₁ (.trap n)).status = 0#64 at hSt
  have hext₂ : es₁.Extends (estep es₁ (.trap n)) :=
    (estep_vals_len_and_extends es₁ (.trap n) rfl).2
  have hAg₁ : Agree V es₁ := Agree.of_extends hext₂ hAg
  have hext₁ : es.Extends es₁ := ⟨[_], rfl⟩
  have hvg := agree_lookup hext₁ hAg₁ (hlen ▸ hg)
  have hvb := agree_lookup hext₁ hAg₁ (hlen ▸ hbad)
  have hvn : es₁.v n = V g.id &&& V bad.id := by
    show (es.vals ++ [es.v g.id &&& es.v bad.id]).getD n 0#64 = _
    rw [← hlen, getD_append_self, hvg, hvb]
  have hSt₁ : es₁.status = 0#64 := estep_status_zero es₁ (.trap n) hSt
  have hNoRun : es₁.runs (es₁.v n) = false := by
    rw [htrap] at hSt
    cases hr : es₁.runs (es₁.v n)
    · rfl
    · rw [hr] at hSt
      simp [trapOp] at hSt
  have hlog : (estep es₁ (.trap n)).log = es.log := by
    rw [htrap, hNoRun]; rfl
  refine ⟨Nat.lt_succ_self n, hlog, fun hgTrue => ?_⟩
  unfold ESt.runs at hNoRun
  simp only [hSt₁, decide_true, Bool.true_and, hvn, BitVec.getLsbD_and, hgVal, hgTrue] at hNoRun
  exact hNoRun⟩

theorem wp_requireW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {ok : W .mask} (hok : ok.id < n) :
    SemWP V g gVal n es (requireW ok) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → (V ok.id).getLsbD 0 = true)) := by
  unfold requireW
  apply (wp_notW hok).step; intro bad n₁ _ _ ⟨hn₁, hbad, hlog₁, hvbad⟩
  refine (wp_trapWhenW hbad).weaken fun _ n₂ _ _ ⟨hn₂, hlog₂, hno⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hlog₂.trans hlog₁, fun hgTrue => ?_⟩
  have hf := hno hgTrue
  rw [hvbad, BitVec.getLsbD_not] at hf
  simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and] at hf
  cases h : (V ok.id).getLsbD 0
  · rw [h] at hf; simp at hf
  · rfl

theorem wp_requireEqW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (requireEqW a b) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → V a.id = V b.id)) := by
  unfold requireEqW
  apply (wp_eqW ha hb).step; intro ok n₁ _ _ ⟨hn₁, hok, hlog₁, hvok⟩
  refine (wp_requireW hok).weaken fun _ n₂ _ _ ⟨hn₂, hlog₂, hreq⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hlog₂.trans hlog₁, fun hgTrue => ?_⟩
  have ht := hreq hgTrue
  rw [hvok, maskOf_getLsbD_zero] at ht
  exact of_decide_eq_true ht

theorem wp_requireLtW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (requireLtW a b) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → (V a.id).toNat < (V b.id).toNat)) := by
  unfold requireLtW
  apply (wp_ltW ha hb).step; intro ok n₁ _ _ ⟨hn₁, hok, hlog₁, hvok⟩
  refine (wp_requireW hok).weaken fun _ n₂ _ _ ⟨hn₂, hlog₂, hreq⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hlog₂.trans hlog₁, fun hgTrue => ?_⟩
  have ht := hreq hgTrue
  rw [hvok, maskOf_getLsbD_zero] at ht
  exact of_decide_eq_true ht

theorem wp_requireLeW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : SemTy} {a b : W α} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (requireLeW a b) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → (V a.id).toNat ≤ (V b.id).toNat)) := by
  unfold requireLeW
  apply (wp_leW ha hb).step; intro ok n₁ _ _ ⟨hn₁, hok, hlog₁, hvok⟩
  refine (wp_requireW hok).weaken fun _ n₂ _ _ ⟨hn₂, hlog₂, hreq⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hlog₂.trans hlog₁, fun hgTrue => ?_⟩
  have ht := hreq hgTrue
  rw [hvok, maskOf_getLsbD_zero] at ht
  exact of_decide_eq_true ht

theorem wp_extractFieldW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {off width : Nat} {w : W .u64} (hw : w.id < n) (hoff : off + width ≤ 64) :
    SemWP V g gVal n es (extractFieldW off width w) (fun out n' es' =>
      n ≤ n' ∧ out.id < n' ∧ es'.log = es.log ∧ V out.id = extractField64 off width (V w.id)) := by
  unfold extractFieldW extractField64
  by_cases h0 : off = 0
  · simp only [h0, ↓reduceIte]
    by_cases hw64 : width = 64
    · simp only [hw64, ↓reduceIte]
      exact SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, hw, rfl, rfl⟩
    · simp only [hw64, ↓reduceIte]
      apply (wp_constW (bitMask64 width)).step; intro m n₁ _ hle ⟨hn₁, hm, hlog₁, hvm⟩
      refine (wp_andW (Nat.lt_of_lt_of_le hw hle) hm).weaken fun out n₂ _ _ ⟨hn₂, hout, hlog₂, hvout⟩ => ?_
      exact ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hout, hlog₂.trans hlog₁, by rw [hvout, hvm]⟩
  · simp only [h0, ↓reduceIte]
    have hu8 : (UInt8.ofNat off).toNat = off := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat off (by omega)
    by_cases htop : off + width = 64
    · simp only [htop, ↓reduceIte]
      refine (wp_shrW hw).weaken fun out n₁ _ _ ⟨hn₁, hout, hlog₁, hvout⟩ => ?_
      rw [hu8] at hvout
      exact ⟨Nat.le_of_lt hn₁, hout, hlog₁, hvout⟩
    · simp only [htop, ↓reduceIte]
      apply (wp_shrW hw).step; intro s n₁ _ _ ⟨hn₁, hs, hlog₁, hvs⟩
      apply (wp_constW (bitMask64 width)).step; intro m n₂ _ hle₂ ⟨hn₂, hm, hlog₂, hvm⟩
      refine (wp_andW (Nat.lt_of_lt_of_le hs hle₂) hm).weaken fun out n₃ _ _ ⟨hn₃, hout, hlog₃, hvout⟩ => ?_
      rw [hu8] at hvs
      exact ⟨Nat.le_of_lt (Nat.lt_trans hn₁ (Nat.lt_trans hn₂ hn₃)), hout,
        hlog₃.trans (hlog₂.trans hlog₁), by rw [hvout, hvs, hvm]⟩

theorem wp_requireZeroFieldW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {off width : Nat} {w : W .u64} (hw : w.id < n) (hoff : off + width ≤ 64) :
    SemWP V g gVal n es (requireZeroFieldW off width w) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → extractField64 off width (V w.id) = 0#64)) := by
  unfold requireZeroFieldW
  apply (wp_extractFieldW hw hoff).step; intro slice n₁ _ hle₁ ⟨_, hslice, hlog₁, hvslice⟩
  apply (wp_isZeroW hslice).step; intro ok n₂ _ _ ⟨hn₂, hok, hlog₂, hvok⟩
  refine (wp_requireW hok).weaken fun _ n₃ _ _ ⟨hn₃, hlog₃, hreq⟩ => ?_
  refine ⟨Nat.lt_of_le_of_lt hle₁ (Nat.lt_trans hn₂ hn₃),
    hlog₃.trans (hlog₂.trans hlog₁), fun hgTrue => ?_⟩
  have ht := hreq hgTrue
  rw [hvok, maskOf_getLsbD_zero] at ht
  rw [← hvslice]
  exact of_decide_eq_true ht

/-- Guarded 8-word sponge WP rule (`hash8W`). -/
theorem wp_hash8W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {w0 w1 w2 w3 w4 w5 w6 w7 : W .u64}
    (h0 : w0.id < n) (h1 : w1.id < n) (h2 : w2.id < n) (h3 : w3.id < n)
    (h4 : w4.id < n) (h5 : w5.id < n) (h6 : w6.id < n) (h7 : w7.id < n) :
    SemWP V g gVal n es (hash8W w0 w1 w2 w3 w4 w5 w6 w7) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        es'.log = es.log ++ [(.hash [V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id] 4, es.reply)] ∧
        V out.1.id = es.reply.getD 0 0#64 ∧
        V out.2.1.id = es.reply.getD 1 0#64 ∧
        V out.2.2.1.id = es.reply.getD 2 0#64 ∧
        V out.2.2.2.id = es.reply.getD 3 0#64) ∧
      (gVal = false → es'.log = es.log)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, hash8W] at hAg hSt ⊢
  let ins := [w0.id, w1.id, w2.id, w3.id, w4.id, w5.id, w6.id, w7.id]
  let es' := estep es (.hash g.id ins)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hash g.id ins) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.hash g.id ins) hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs
    simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 4 := by
    rw [(estep_vals_len_and_extends es (.hash g.id ins) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 4; omega, by show n < n + 4; omega, by show n + 1 < n + 4; omega,
    by show n + 2 < n + 4; omega, by show n + 3 < n + 4; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = (es.ask (.hash (ins.map es.v) 4)).pushAll
        [es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, es.reply.getD 3 0#64] := by
      simp only [es', estep, hashOp, hrT, ↓reduceIte]
    have hins : ins.map es.v = [V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id] := by
      simp only [ins, List.map_cons, List.map_nil,
        agree_lookup hext hAg (hlen ▸ h0), agree_lookup hext hAg (hlen ▸ h1),
        agree_lookup hext hAg (hlen ▸ h2), agree_lookup hext hAg (hlen ▸ h3),
        agree_lookup hext hAg (hlen ▸ h4), agree_lookup hext hAg (hlen ▸ h5),
        agree_lookup hext hAg (hlen ▸ h6), agree_lookup hext hAg (hlen ▸ h7)]
    have hget : ∀ k < 4, V (n + k) = es.reply.getD k 0#64 := by
      intro k hk
      rw [hAg (n + k) (by omega), hes']
      simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      have hsub : n + k - es.vals.length = k := by omega
      rw [hsub]
      rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change es'.log = _
      rw [hes', hins]; rfl
    · show V (n + 0) = es.reply.getD 0 0#64
      exact hget 0 (by decide)
    · exact hget 1 (by decide)
    · exact hget 2 (by decide)
    · exact hget 3 (by decide)
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    change es'.log = es.log
    have hes'F : es' = es.pushAll [0#64, 0#64, 0#64, 0#64] := by
      simp only [es', estep, hashOp, hrF, Bool.false_eq_true, ↓reduceIte]
    rw [hes'F]; rfl⟩

/-- Guarded cons-cell read WP rule (`consReadW`). -/
theorem wp_consReadW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .consPtr} (hp : p.id < n) :
    SemWP V g gVal n es (consReadW p) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true →
        es'.log = es.log ++ [(.read (V p.id), es.reply)] ∧
        V out.1.id = es.reply.getD 0 0#64 ∧
        V out.2.id = es.reply.getD 1 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V out.1.id = 0#64 ∧ V out.2.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, consReadW] at hAg hSt ⊢
  let es' := estep es (.consRead g.id p.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.consRead g.id p.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.consRead g.id p.id) hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hvp := agree_lookup hext hAg (hlen ▸ hp)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 2 := by
    rw [(estep_vals_len_and_extends es (.consRead g.id p.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 2; omega, by show n < n + 2; omega, by show n + 1 < n + 2; omega,
    fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = (es.ask (.read (V p.id))).pushAll [es.reply.getD 0 0#64, es.reply.getD 1 0#64] := by
      simp only [es', estep, readOp, hrT, ↓reduceIte, hvp]
    have hget : ∀ k < 2, V (n + k) = es.reply.getD k 0#64 := by
      intro k hk
      rw [hAg (n + k) (by omega), hes']
      simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      have hsub : n + k - es.vals.length = k := by omega
      rw [hsub]
      rcases k with _ | _ | k <;> first | rfl | omega
    refine ⟨by change es'.log = _; rw [hes']; rfl, hget 0 (by decide), hget 1 (by decide)⟩
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.pushAll [0#64, 0#64] := by
      simp only [es', estep, readOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hget0 : ∀ k < 2, V (n + k) = 0#64 := by
      intro k hk
      rw [hAg (n + k) (by omega), hes'F]
      simp only [ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      have hsub : n + k - es.vals.length = k := by omega
      rw [hsub]
      rcases k with _ | _ | k <;> first | rfl | omega
    refine ⟨by change es'.log = es.log; rw [hes'F]; rfl, hget0 0 (by decide), hget0 1 (by decide)⟩⟩

/-- Guarded cons-cell allocation WP rule (`consAllocW`). -/
theorem wp_consAllocW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {f s : W .u64} (hf : f.id < n) (hs : s.id < n) :
    SemWP V g gVal n es (consAllocW f s) (fun out n' es' =>
      n < n' ∧ out.id < n' ∧
      (gVal = true →
        es'.log = es.log ++ [(.alloc [(V f.id, V s.id)], es.reply)] ∧
        V out.id = es.reply.getD 0 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V out.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, consAllocW] at hAg hSt ⊢
  let es' := estep es (.consAlloc g.id f.id s.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.consAlloc g.id f.id s.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.consAlloc g.id f.id s.id) hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hvf := agree_lookup hext hAg (hlen ▸ hf)
  have hvs := agree_lookup hext hAg (hlen ▸ hs)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es (.consAlloc g.id f.id s.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = (es.ask (.alloc [(V f.id, V s.id)])).push (es.reply.getD 0 0#64) := by
      simp only [es', estep, allocOp, hrT, ↓reduceIte, hvf, hvs]
    have hv : V n = es.reply.getD 0 0#64 := by
      rw [hAg n (by omega), hes']
      simp only [ESt.push, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = _; rw [hes']; rfl, hv⟩
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.push 0#64 := by
      simp only [es', estep, allocOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hv : V n = 0#64 := by
      rw [hAg n (by omega), hes'F]
      simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = es.log; rw [hes'F]; rfl, hv⟩⟩

/-- The read of a memory access (`twistRdW`): a fresh value. When the guard holds, the log gains
the read with its reply, whose word the value is; when it does not, the value is `0`. What the
reply is comes from the region's table: `SemVmTwist.twist_table_evalSrc`. -/
theorem wp_twistRdW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : TwistPort} {cell : Nat} {addr : W .u64} (ha : addr.id < n) :
    SemWP V g gVal n es (twistRdW p cell addr) (fun out n' es' =>
      n < n' ∧ out.id < n' ∧
      (gVal = true →
        es'.log = es.log ++ [(.twistRd p cell (V addr.id), es.reply)] ∧
        V out.id = es.reply.getD 0 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V out.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, twistRdW] at hAg hSt ⊢
  let es' := estep es (.twistRd p cell g.id addr.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.twistRd p cell g.id addr.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.twistRd p cell g.id addr.id) hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hva := agree_lookup hext hAg (hlen ▸ ha)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es (.twistRd p cell g.id addr.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = (es.ask (.twistRd p cell (V addr.id))).push (es.reply.getD 0 0#64) := by
      simp only [es', estep, twistRdOp, hrT, ↓reduceIte, hva]
    have hv : V n = es.reply.getD 0 0#64 := by
      rw [hAg n (by omega), hes']
      simp only [ESt.push, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = _; rw [hes']; rfl, hv⟩
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.push 0#64 := by
      simp only [es', estep, twistRdOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hv : V n = 0#64 := by
      rw [hAg n (by omega), hes'F]
      simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = es.log; rw [hes'F]; rfl, hv⟩⟩

/-- The write of a memory access (`twistWrW`): no value; the log gains the write of `v` at `cell`,
whatever the guard and the status. -/
theorem wp_twistWrW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {cell : Nat} {v : W .u64} (hv : v.id < n) :
    SemWP V g gVal n es (twistWrW cell v) (fun _ n' es' =>
      n' = n ∧ es'.log = es.log ++ [(.twistWr cell (V v.id), es.reply)]) := ⟨by
  intro hlen _ _ hAg _
  dsimp only [runSem, twistWrW] at hAg ⊢
  let es' := estep es (.twistWr cell v.id)
  change Agree V es' at hAg
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.twistWr cell v.id) rfl).2
  have hvv := agree_lookup hext hAg (hlen ▸ hv)
  have hes' : es' = es.ask (.twistWr cell (V v.id)) := by
    simp only [es', estep, twistWrOp, hvv]
  exact ⟨rfl, by change es'.log = _; rw [hes']; rfl⟩⟩

/-- Guarded 4-word hash record read WP rule (`hashReadW`). -/
theorem wp_hashReadW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .hashPtr} (hp : p.id < n) :
    SemWP V g gVal n es (hashReadW p) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        ∃ r0 r1 : Reply,
          es'.log = es.log ++ [(.read (V p.id), r0), (.read (V p.id ^^^ 1#64), r1)] ∧
          V out.1.id = r0.getD 0 0#64 ∧
          V out.2.1.id = r0.getD 1 0#64 ∧
          V out.2.2.1.id = r1.getD 0 0#64 ∧
          V out.2.2.2.id = r1.getD 1 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V out.1.id = 0#64 ∧ V out.2.1.id = 0#64 ∧
        V out.2.2.1.id = 0#64 ∧ V out.2.2.2.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, hashReadW] at hAg hSt ⊢
  let es' := estep es (.hashRead g.id p.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hashRead g.id p.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.hashRead g.id p.id) hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hvp := agree_lookup hext hAg (hlen ▸ hp)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 4 := by
    rw [(estep_vals_len_and_extends es (.hashRead g.id p.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 4; omega, by show n < n + 4; omega, by show n + 1 < n + 4; omega,
    by show n + 2 < n + 4; omega, by show n + 3 < n + 4; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    let e1 := es.ask (.read (V p.id))
    have hes' : es' = (e1.ask (.read (V p.id ^^^ 1#64))).pushAll
        [es.reply.getD 0 0#64, es.reply.getD 1 0#64, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64] := by
      simp only [es', e1, estep, hashReadOp, hrT, ↓reduceIte, hvp]
    have hget : ∀ k < 4, V (n + k) =
        [es.reply.getD 0 0#64, es.reply.getD 1 0#64, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64].getD k 0#64 := by
      intro k hk
      rw [hAg (n + k) (by omega), hes']
      simp only [ESt.pushAll, ESt.ask, ESt.v, e1, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    refine ⟨es.reply, e1.reply, ?_, hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)⟩
    change es'.log = _
    rw [hes']; simp [ESt.pushAll, ESt.ask, e1]
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.pushAll [0#64, 0#64, 0#64, 0#64] := by
      simp only [es', estep, hashReadOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hget0 : ∀ k < 4, V (n + k) = 0#64 := by
      intro k hk
      rw [hAg (n + k) (by omega), hes'F]
      simp only [ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
      rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
    exact ⟨by change es'.log = es.log; rw [hes'F]; rfl,
      hget0 0 (by decide), hget0 1 (by decide), hget0 2 (by decide), hget0 3 (by decide)⟩⟩

/-- Guarded 4-word hash record allocation WP rule (`hashAllocW`). -/
theorem wp_hashAllocW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {v0 v1 v2 v3 : W .u64}
    (h0 : v0.id < n) (h1 : v1.id < n) (h2 : v2.id < n) (h3 : v3.id < n) :
    SemWP V g gVal n es (hashAllocW v0 v1 v2 v3) (fun out n' es' =>
      n < n' ∧ out.id < n' ∧
      (gVal = true →
        es'.log = es.log ++ [(.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)], es.reply)] ∧
        V out.id = es.reply.getD 0 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V out.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, hashAllocW] at hAg hSt ⊢
  let es' := estep es (.hashAlloc g.id v0.id v1.id v2.id v3.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hashAlloc g.id v0.id v1.id v2.id v3.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.hashAlloc g.id v0.id v1.id v2.id v3.id) hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hv0 := agree_lookup hext hAg (hlen ▸ h0)
  have hv1 := agree_lookup hext hAg (hlen ▸ h1)
  have hv2 := agree_lookup hext hAg (hlen ▸ h2)
  have hv3 := agree_lookup hext hAg (hlen ▸ h3)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es (.hashAlloc g.id v0.id v1.id v2.id v3.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = (es.ask (.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)])).push (es.reply.getD 0 0#64) := by
      simp only [es', estep, allocOp, hrT, ↓reduceIte, hv0, hv1, hv2, hv3]
    have hv : V n = es.reply.getD 0 0#64 := by
      rw [hAg n (by omega), hes']
      simp only [ESt.push, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = _; rw [hes']; rfl, hv⟩
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.push 0#64 := by
      simp only [es', estep, allocOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hv : V n = 0#64 := by
      rw [hAg n (by omega), hes'F]
      simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = es.log; rw [hes'F]; rfl, hv⟩⟩

private theorem map_id_eval_eq {V : Nat → BitVec 64} {es es' : ESt} {n : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hlen : es.vals.length = n)
    (ws : List (W .u64)) (hw : ∀ w ∈ ws, w.id < n) :
    (ws.map W.id).map es.v = ws.map (fun w => V w.id) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons]
    rw [agree_lookup hext hAg (hlen ▸ hw w List.mem_cons_self),
        ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))]

private theorem wp_call_core {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (adj : Bool) {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemWP V g gVal n es (fun g => do
      let r ← CertSP.emitOp (.call g.id callee.id a0.id a1.id (carry.map W.id) adj) rfl
      return (⟨r⟩ : W .u64))
    (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ r : Reply,
          es'.log = es.log ++ [(.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)] ∧
          V ret.id = r.getD 0 0#64 ∧
          es'.fuel = r.getD 1 0#64 ∧
          r.getD 2 0#64 = 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V ret.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem] at hAg hSt ⊢
  let op := SOp.call g.id callee.id a0.id a1.id (carry.map W.id) adj
  let es' := estep es op
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hvk := agree_lookup hext hAg (hlen ▸ hk)
  have hv0 := agree_lookup hext hAg (hlen ▸ h0)
  have hv1 := agree_lookup hext hAg (hlen ▸ h1)
  have hvc := map_id_eval_eq hext hAg hlen carry hc
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es op rfl).1, hlen]; rfl
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = ({ es.ask (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id))) with
          fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).push (es.reply.getD 0 0#64) := by
      simp only [es', op, estep, callOp, hrT, ↓reduceIte, hvk, hv0, hv1, hvc]
    have hv : V n = es.reply.getD 0 0#64 := by
      rw [hAg n (by omega), hes']
      simp only [ESt.push, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    have hst' : es.reply.getD 2 0#64 = 0#64 := by
      rw [hes'] at hSt; exact hSt
    have hfuel' : es'.fuel = es.reply.getD 1 0#64 := by
      rw [hes']; rfl
    refine ⟨es.reply, ?_, hv, hfuel', hst'⟩
    change es'.log = _
    rw [hes']; rfl
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.push 0#64 := by
      simp only [es', op, estep, callOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hv : V n = 0#64 := by
      rw [hAg n (by omega), hes'F]
      simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = es.log; rw [hes'F]; rfl, hv⟩⟩

/-- Guarded region call WP rule (`callW`). -/
theorem wp_callW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemWP V g gVal n es (callW callee a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ r : Reply,
          es'.log = es.log ++ [(.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)] ∧
          V ret.id = r.getD 0 0#64 ∧
          es'.fuel = r.getD 1 0#64 ∧
          r.getD 2 0#64 = 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V ret.id = 0#64)) :=
  wp_call_core false hk h0 h1 hc

/-- Guarded adjacent self-call WP rule (`callNextW`). -/
theorem wp_callNextW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemWP V g gVal n es (callNextW callee a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ r : Reply,
          es'.log = es.log ++ [(.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)] ∧
          V ret.id = r.getD 0 0#64 ∧
          es'.fuel = r.getD 1 0#64 ∧
          r.getD 2 0#64 = 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V ret.id = 0#64)) :=
  wp_call_core true hk h0 h1 hc

/-- Guarded row-0 origin-anchored call WP rule (`callRow0W`). -/
theorem wp_callRow0W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {src : Nat} {a0 a1 : W .u64} {carry : List (W .u64)}
    (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n) :
    SemWP V g gVal n es (callRow0W src a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ r : Reply,
          es'.log = es.log ++ [(.call (BitVec.ofNat 64 src) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)] ∧
          V ret.id = r.getD 0 0#64 ∧
          es'.fuel = r.getD 1 0#64 ∧
          r.getD 2 0#64 = 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V ret.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, callRow0W] at hAg hSt ⊢
  let op := SOp.callRow0 g.id src a0.id a1.id (carry.map W.id)
  let es' := estep es op
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hvg := agree_lookup hext hAg (hlen ▸ hg)
  have hv0 := agree_lookup hext hAg (hlen ▸ h0)
  have hv1 := agree_lookup hext hAg (hlen ▸ h1)
  have hvc := map_id_eval_eq hext hAg hlen carry hc
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es op rfl).1, hlen]; rfl
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = ({ es.ask (.call (BitVec.ofNat 64 src) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id))) with
          fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).push (es.reply.getD 0 0#64) := by
      simp only [es', op, estep, callOp, hrT, ↓reduceIte, hv0, hv1, hvc]
    have hv : V n = es.reply.getD 0 0#64 := by
      rw [hAg n (by omega), hes']
      simp only [ESt.push, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    have hst' : es.reply.getD 2 0#64 = 0#64 := by rw [hes'] at hSt; exact hSt
    have hfuel' : es'.fuel = es.reply.getD 1 0#64 := by rw [hes']; rfl
    refine ⟨es.reply, ?_, hv, hfuel', hst'⟩
    change es'.log = _
    rw [hes']; rfl
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.push 0#64 := by
      simp only [es', op, estep, callOp, hrF, Bool.false_eq_true, ↓reduceIte]
    have hv : V n = 0#64 := by
      rw [hAg n (by omega), hes'F]
      simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
    exact ⟨by change es'.log = es.log; rw [hes'F]; rfl, hv⟩⟩

/-! ### Self-Popping CPS Guard Narrowing Rules (`wp_withGuard_bind`, `wp_withGuard_tail`) -/

theorem wp_withGuard_tail {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α : Type} {body : SemM α} {Goal : α → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ → es_g.log = es₀.log →
      SemWP V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body Goal) :
    SemWP V g gVal n es₀ (withGuard cond body) Goal := ⟨by
  intro hlen₀ hg₀ hgVal
  let mAnd : SemM (W .mask) := emitW .mask (.and g.id cond.id)
  let kBody : W .mask → SemM α := fun g' => fun _ => body g'
  have hEq : runSem (withGuard cond body) g n = runSem (mAnd >>= kBody) g n := rfl
  rw [hEq, runSem_bind]
  dsimp only
  rw [evalSOps_append]
  intro hAg₁ hSt₁
  let rAnd := runSem mAnd g n
  let es_g := evalSOps rAnd.2.2 es₀
  let rB := runSem (kBody rAnd.1) g rAnd.2.1
  have hAnd_wp := (wp_andW (V := V) (g := g) (gVal := gVal) (es := es₀) hg₀ hcond)
  have hB_wf := (body rAnd.1).wf rAnd.2.1 0 []
  dsimp only at hB_wf
  have hB_nof : ∀ op ∈ rB.2.2, op.noField = true := fun op hop =>
    hB_wf.2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext : es_g.Extends (evalSOps rB.2.2 es_g) := evalSOps_extends rB.2.2 es_g hB_nof
  have hAg_g : Agree V es_g := Agree.of_extends hext hAg₁
  have hSt_g : es_g.status = 0#64 := evalSOps_status_zero rB.2.2 es_g hSt₁
  obtain ⟨hn₀, hg'_lt, hlog_g, hvg'⟩ := hAnd_wp.hold hlen₀ hg₀ hgVal hAg_g hSt_g
  change V rAnd.1.id = V g.id &&& V cond.id at hvg'
  have hlen_g : es_g.vals.length = rAnd.2.1 :=
    ((mAnd g).wf n 0 []).2.2.2.2.2.2 es₀ hlen₀
  have hg'Bit : (V rAnd.1.id).getLsbD 0 = (gVal && (V cond.id).getLsbD 0) := by
    rw [hvg', BitVec.getLsbD_and, hgVal]
  exact (hbody rAnd.1 rAnd.2.1 es_g hn₀ hg'_lt hlog_g).hold hlen_g hg'_lt hg'Bit hAg₁ hSt₁⟩

theorem wp_withGuard_bind {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α β : Type} {body : SemM α} {k : α → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ → es_g.log = es₀.log →
      SemWP V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body (fun a n₁ es₁ =>
        SemWP V g gVal n₁ es₁ (k a) Goal)) :
    SemWP V g gVal n es₀ (withGuard cond body >>= k) Goal :=
  (wp_withGuard_tail hcond hbody).step fun _ _ _ _ hwp => hwp

theorem wp_whenW_bind {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {β : Type} {body : SemM Unit} {k : Unit → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ → es_g.log = es₀.log →
      SemWP V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body (fun a n₁ es₁ =>
        SemWP V g gVal n₁ es₁ (k a) Goal)) :
    SemWP V g gVal n es₀ (whenW cond body >>= k) Goal :=
  wp_withGuard_bind hcond hbody

theorem wp_whenW_tail {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {body : SemM Unit} {Goal : Unit → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ → es_g.log = es₀.log →
      SemWP V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body Goal) :
    SemWP V g gVal n es₀ (whenW cond body) Goal :=
  wp_withGuard_tail hcond hbody

/-! ### Top-Level Region Bridges (`SemM.evalSrcC_wp`, `SemM.evalSrc_wp`, `SemM.compiled_regionC_wp`) -/

theorem semRegionC_no_slots {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α)) :
    let r := (SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }
    let src0 : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }
    SemM.regionC regionId name cost ncarry prog = src0 ∧
    (∀ op ∈ src0.ops, op.noField = true) ∧
    (SemReg.runX src0).nslot = 0 ∧
    (SemReg.runX src0).bx = [] := by
  dsimp only [SemM.regionC, SP.regionC, SemM.toSP]
  have hwf := (prog ⟨2 + ncarry⟩).wf (3 + ncarry) 0 [.const (BitVec.allOnes 64)]
  dsimp only at hwf
  obtain ⟨h1, h2, h3, h4, _, h6, _⟩ := hwf
  have hrun : ((SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }) =
      (((prog ⟨2 + ncarry⟩).act.run ⟨3 + ncarry, 0, []⟩).1.id,
       { nvals := ((prog ⟨2 + ncarry⟩).act.run ⟨3 + ncarry, 0, []⟩).2.nvals,
         nexts := 0,
         ops := ((prog ⟨2 + ncarry⟩).act.run ⟨3 + ncarry, 0, []⟩).2.ops ++ [.const (BitVec.allOnes 64)] }) := by
    show (match (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with | (a, s) => (a.id, s)) = _
    have hadd : 2 + ncarry + 1 = 3 + ncarry := by omega
    rw [hadd]
    cases hpair : (prog ⟨2 + ncarry⟩).act.run ⟨3 + ncarry, 0, [.const (BitVec.allOnes 64)]⟩ with
    | mk a st =>
      cases st
      simp only [hpair] at h1 h2 h3 h4
      subst h1 h2 h3 h4; rfl
  have hnof : ∀ op ∈ (((SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }).2.ops.reverse),
      op.noField = true := by
    intro op hop
    rw [hrun] at hop
    dsimp only at hop
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hop
    rcases hop with hp | rfl
    · exact h6 op hp
    · rfl
  let r := (SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  let src0 : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }
  have hx : SemReg.runX src0 = x0 := by
    unfold SemReg.runX
    exact foldl_stepX_x0_of_noField 0 src0.ops hnof _
  have hns : (SemReg.runX src0).nslot = 0 := by rw [hx]; rfl
  have hbx : (SemReg.runX src0).bx = [] := by rw [hx]; rfl
  refine ⟨?_, hnof, hns, hbx⟩
  change (if (SemReg.runX src0).nslot = 0 then src0 else _) = src0
  simp [hns]

/-- Typed programs emit only word operations. The source already has its final slot base,
so compiling a probe to count field slots would duplicate the work of book compilation. -/
def SemM.regionCF {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α)) : SemSrc :=
  let r := (SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }

@[csimp] theorem SemM.regionC_eq_regionCF : @SemM.regionC = @SemM.regionCF := by
  funext α regionId name cost ncarry prog
  exact (semRegionC_no_slots regionId name cost ncarry prog).1

/-- Compile a `SemM` region (0 carried inputs) into a `SemSrc`. -/
def SemM.region {α : SemTy} (regionId : Nat) (name : String) (cost : Nat)
    (prog : SemM (W α)) : SemSrc :=
  SemM.regionC regionId name cost 0 prog

theorem semRegion_no_slots {α : SemTy} (regionId : Nat) (name : String) (cost : Nat)
    (prog : SemM (W α)) :
    let r := (SemM.toSP prog).run { nvals := 2, nexts := 0, ops := [] }
    let src0 : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry := 0 }
    SemM.region regionId name cost prog = src0 ∧
    (∀ op ∈ src0.ops, op.noField = true) ∧
    (SemReg.runX src0).nslot = 0 ∧
    (SemReg.runX src0).bx = [] :=
  semRegionC_no_slots regionId name cost 0 prog

/-- **Top-Level `SemM.regionC → evalSrc` Weakest-Precondition Bridge (`SemM.evalSrcC_wp`)**
supporting arbitrary carried inputs `cs` (`cs.length = ncarry`). -/
theorem SemM.evalSrcC_wp {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α))
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (hcs : cs.length = ncarry) (rs : List Reply)
    (Spec : BitVec 64 → List (Query × Reply) → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = a0 →
      V 1 = a1 →
      (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      es₁.log = [] →
      SemWP V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun retW _ esF =>
        Spec (V retW.id) esF.log))
    (hstatus : (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).status = 0#64) :
    let out := evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs
    cost ≤ fuelIn.toNat ∧ Spec out.ret out.log := by
  obtain ⟨hsrc, hnof, _, _⟩ := semRegionC_no_slots regionId name cost ncarry prog
  let src := SemM.regionC regionId name cost ncarry prog
  have hsrc' : src = _ := hsrc
  have hwf := (prog ⟨2 + ncarry⟩).wf (3 + ncarry) 0 [.const (BitVec.allOnes 64)]
  dsimp only at hwf
  obtain ⟨h1, _, _, h4, _, _, _⟩ := hwf
  have hops : src.ops = .const (BitVec.allOnes 64) :: (runSem prog ⟨2 + ncarry⟩ (3 + ncarry)).2.2 ∧
      src.ret = (runSem prog ⟨2 + ncarry⟩ (3 + ncarry)).1.id := by
    rw [hsrc']
    show ((match (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with | (a, s) => (a.id, s)).2.ops.reverse = _) ∧
         ((match (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with | (a, s) => (a.id, s)).1 = _)
    have hadd : 2 + ncarry + 1 = 3 + ncarry := by omega
    rw [hadd]
    cases hpair : (prog ⟨2 + ncarry⟩).act.run ⟨3 + ncarry, 0, [.const (BitVec.allOnes 64)]⟩ with
    | mk a st =>
      dsimp only [runSem]
      simp only [hpair] at h1 h4
      rw [h4, List.reverse_append, List.reverse_singleton, List.singleton_append, h1]
      exact ⟨rfl, rfl⟩
  have hnof_src : ∀ op ∈ src.ops, op.noField = true := by rw [hsrc']; exact hnof
  let es₀ := einit src a0 a1 fuelIn cs rs
  have heval_eq : (src.ops.foldl estepX (es₀, [])).1 = evalSOps src.ops es₀ :=
    congrArg Prod.fst (foldl_estepX_eq_evalSOps src.ops hnof_src es₀)
  have hStF : (evalSOps src.ops es₀).status = 0#64 := by
    unfold evalSrc at hstatus; dsimp only at hstatus; rwa [heval_eq] at hstatus
  have hSt₀ : es₀.status = 0#64 := evalSOps_status_zero src.ops es₀ hStF
  have hfuel : cost ≤ fuelIn.toNat := by
    have hcost : src.cost = cost := by rw [hsrc']
    dsimp only [es₀, einit] at hSt₀; rw [hcost] at hSt₀
    by_cases hlt : fuelIn.toNat < cost
    · simp [hlt] at hSt₀
    · omega
  let es₁ := estep es₀ (.const (BitVec.allOnes 64))
  let rP := runSem prog ⟨2 + ncarry⟩ (3 + ncarry)
  let esF := evalSOps rP.2.2 es₁
  have hesF_eq : evalSOps src.ops es₀ = esF := by rw [hops.1, evalSOps_cons]
  let V : Nat → BitVec 64 := fun i => esF.v i
  have hAgF : Agree V esF := fun _ _ => rfl
  have hStF' : esF.status = 0#64 := hesF_eq ▸ hStF
  have hp_nof : ∀ op ∈ rP.2.2, op.noField = true := fun op hop =>
    ((prog ⟨2 + ncarry⟩).wf (3 + ncarry) 0 []).2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext₁F : es₁.Extends esF := evalSOps_extends rP.2.2 es₁ hp_nof
  have hAg₁ : Agree V es₁ := Agree.of_extends hext₁F hAgF
  have hlen₁ : es₁.vals.length = 3 + ncarry := by
    simp [es₁, es₀, einit, estep, ESt.push, ESt.pushAll, hcs]; omega
  have hV0 : V 0 = a0 := by
    rw [hAg₁ 0 (by omega)]; rfl
  have hV1 : V 1 = a1 := by
    rw [hAg₁ 1 (by omega)]; rfl
  have hVc : ∀ i < ncarry, V (2 + i) = cs.getD i 0#64 := by
    intro i hi
    rw [hAg₁ (2 + i) (by omega)]
    show (([a0, a1] ++ cs) ++ [BitVec.allOnes 64]).getD (2 + i) 0#64 = cs.getD i 0#64
    rw [getD_append_left _ _ _ (2 + i) (by simp [hcs]; omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (show [a0, a1].length ≤ 2 + i by simp)]
    simp
  have hVg : V (2 + ncarry) = BitVec.allOnes 64 := by
    rw [hAg₁ (2 + ncarry) (by omega)]
    show (([a0, a1] ++ cs) ++ [BitVec.allOnes 64]).getD (2 + ncarry) 0#64 = BitVec.allOnes 64
    have hlen0 : ([a0, a1] ++ cs).length = 2 + ncarry := by simp [hcs]; omega
    rw [← hlen0, getD_append_self]
  have hgBit : (V (2 + ncarry)).getLsbD 0 = true := by rw [hVg]; decide
  have hgLt : ({ id := 2 + ncarry } : W .mask).id < 3 + ncarry := by dsimp; omega
  have hSpec :=
    (hwp V es₁ hV0 hV1 hVc rfl).hold hlen₁ hgLt hgBit hAgF hStF'
  refine ⟨hfuel, ?_⟩
  dsimp only [evalSrc]
  change Spec (if (src.ops.foldl estepX (es₀, [])).1.status = 0#64
    then (src.ops.foldl estepX (es₀, [])).1.v src.ret else 0#64)
    (src.ops.foldl estepX (es₀, [])).1.log
  rw [heval_eq, hesF_eq, hStF']
  simp only [↓reduceIte, hops.2]
  exact hSpec

/-- **Top-Level `SemM.region → evalSrc` Weakest-Precondition Bridge (`SemM.evalSrc_wp`).**
Reduces proving `Spec a0 a1 out.ret out.log` for any non-trapping execution (`out.status = 0#64`)
of `SemM.region regionId name cost prog` directly to a `SemWP` goal solvable by `sem_vcgen`! -/
theorem SemM.evalSrc_wp {α : SemTy} (regionId : Nat) (name : String) (cost : Nat)
    (prog : SemM (W α))
    (a0 a1 fuelIn : BitVec 64) (rs : List Reply)
    (Spec : BitVec 64 → List (Query × Reply) → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = a0 →
      V 1 = a1 →
      es₁.log = [] →
      SemWP V ⟨2⟩ true 3 es₁ prog (fun retW _ esF =>
        Spec (V retW.id) esF.log))
    (hstatus : (evalSrc (SemM.region regionId name cost prog) a0 a1 fuelIn [] rs).status = 0#64) :
    let out := evalSrc (SemM.region regionId name cost prog) a0 a1 fuelIn [] rs
    cost ≤ fuelIn.toNat ∧ Spec out.ret out.log :=
  SemM.evalSrcC_wp regionId name cost 0 prog a0 a1 fuelIn [] rfl rs Spec
    (fun V es₁ h0 h1 _ hlog => hwp V es₁ h0 h1 hlog) hstatus

/-- **End-to-End Compiled Circuit Bridge (`SemM.compiled_region_wp`).**
Composes `SemVmRefine.compile_refines` with `SemM.evalSrc_wp`: any witness assignment `w`
satisfying `(SemReg.compile src).circuit.Sat w` on an enabled lane (`w wEn = allOnes`) with
`w statusWord = 0#64` satisfies `cost ≤ (w wFuelIn).toNat` and `Spec (w ret0Word) ...`! -/
theorem SemM.compiled_region_wp {α : SemTy} (regionId : Nat) (name : String) (cost : Nat)
    (h1 : 1 ≤ cost) (h64 : cost < 2 ^ 64)
    (prog : SemM (W α))
    (w : Nat → BitVec 64)
    (hsat : (SemReg.compile (SemM.region regionId name cost prog)).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile (SemM.region regionId name cost prog)).statusWord = 0#64)
    (Spec : BitVec 64 → List (Query × Reply) → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = w wArg0 →
      V 1 = w wArg1 →
      es₁.log = [] →
      SemWP V ⟨2⟩ true 3 es₁ prog (fun retW _ esF =>
        Spec (V retW.id) esF.log)) :
    cost ≤ (w wFuelIn).toNat ∧
    Spec (w (SemReg.compile (SemM.region regionId name cost prog)).ret0Word)
      ((SemReg.compile (SemM.region regionId name cost prog)).effects.filterMap (portQR w)) := by
  let src := SemM.region regionId name cost prog
  obtain ⟨hsrc, _, hns, hbx⟩ := semRegion_no_slots regionId name cost prog
  have hsrc' : src = _ := hsrc
  have hncarry : src.ncarry = 0 := by rw [hsrc']
  have hcost_eq : src.cost = cost := by rw [hsrc']
  have hfield : (SemReg.compile src).FieldSat w :=
    fieldSat_of_empty (SemReg.compile src) w
      (by rw [compile_nslot, hsrc']; exact hns)
      (by rw [compile_bx, hsrc']; exact hbx)
  have href := compile_refines src (hcost_eq ▸ h1) (hcost_eq ▸ h64) w hsat hfield hen
  have hcarry : carryOf src w = [] := by simp [carryOf, hncarry]
  rw [hcarry] at href
  have hst : (evalSrc src (w wArg0) (w wArg1) (w wFuelIn) []
      (((SemReg.compile src).effects.filterMap (portQR w)).map Prod.snd)).status = 0#64 := by
    rw [href]; exact hok
  have ⟨hfuel, hSpec⟩ := SemM.evalSrc_wp regionId name cost prog
    (w wArg0) (w wArg1) (w wFuelIn)
    (((SemReg.compile src).effects.filterMap (portQR w)).map Prod.snd)
    Spec hwp hst
  have hret : (evalSrc src (w wArg0) (w wArg1) (w wFuelIn) []
      (((SemReg.compile src).effects.filterMap (portQR w)).map Prod.snd)).ret =
      w (SemReg.compile src).ret0Word := by
    rw [href]
  have hlog : (evalSrc src (w wArg0) (w wArg1) (w wFuelIn) []
      (((SemReg.compile src).effects.filterMap (portQR w)).map Prod.snd)).log =
      (SemReg.compile src).effects.filterMap (portQR w) := by
    rw [href]
  rw [hret, hlog] at hSpec
  exact ⟨hfuel, hSpec⟩

/-! ### The `sem_vcgen` Automated Weakest-Precondition Tactic -/

section SemVcgenElab
open Lean Meta Elab Tactic

/-- Reduce projections/lets in wire bound goals before calling `omega`. -/
macro "sem_omega" : tactic => `(tactic| ((try dsimp only); first | assumption | omega))

/-- Discharge wire-index bounds across a concrete `carry : List (W .u64)` list. -/
macro "sem_carry_bounds" : tactic =>
  `(tactic| (
    intro __w __hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at __hmem
    first
    | contradiction
    | (repeat (rcases __hmem with rfl | __hmem); try (subst __hmem); sem_omega)
  ))

/-- Outlined cold-arm callee descriptor factored into its own `SemSrc` region (`arXiv:2508.17518`
Principle 4): invoked from a hot caller via guarded `callW` (`outlineCallW` / `sem_outline_arm`),
so untaken cold arms commit `0` `WordAndRow`s and `0` bits via `RaggedSimdWordAndCo`. -/
structure OutlinedArm where
  regionId : Nat
  name     : String
  cost     : Nat
  ncarry   : Nat := 0
  body     : SemM (W .u64)

/-- Lower an `OutlinedArm` into its dedicated `SemSrc` callee region. -/
def OutlinedArm.toSrc (arm : OutlinedArm) : SemSrc :=
  SemM.regionC arm.regionId arm.name arm.cost arm.ncarry arm.body

/-- Invoke an outlined cold-arm region under the active `ReaderT` branch guard (`callW`). -/
def outlineCallW (arm : OutlinedArm) (a0 a1 : W .u64) (carry : List (W .u64) := []) : SemM (W .u64) := do
  let k ← constW (BitVec.ofNat 64 arm.regionId)
  callW k a0 a1 carry

/-- Guarded branch with inline hot path (`cond = true`) and outlined cold callee (`cond = false`). -/
def outlineElseW (cond : W .mask) (hotBr : SemM (W .u64))
    (coldArm : OutlinedArm) (a0 a1 : W .u64) (carry : List (W .u64) := []) : SemM (W .u64) :=
  ifW cond hotBr (outlineCallW coldArm a0 a1 carry)

/-- Guarded branch with outlined cold callee (`cond = true`) and inline hot path (`cond = false`). -/
def outlineThenW (cond : W .mask)
    (coldArm : OutlinedArm) (a0 a1 : W .u64) (carry : List (W .u64) := [])
    (hotBr : SemM (W .u64)) : SemM (W .u64) :=
  ifW cond (outlineCallW coldArm a0 a1 carry) hotBr

/-- Structured syntax for invoking an outlined cold-arm region inside `sem_if` / `sem_match_tag` / `sem_when`:
`sem_outline_arm arm (a0, a1)` or `sem_outline_arm arm (a0, a1) [c0, ...]`. -/
syntax "sem_outline_arm " term:max " (" term ", " term ")" (" [" term,* "]")? : term
macro_rules
  | `(sem_outline_arm $arm ($a0, $a1)) => `(outlineCallW $arm $a0 $a1 [])
  | `(sem_outline_arm $arm ($a0, $a1) [$cs,*]) => `(outlineCallW $arm $a0 $a1 [$cs,*])

private theorem wp_constW_fuel {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} (c : BitVec 64) :
    SemWP V g gVal n es (constW c) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ es'.fuel = es.fuel ∧ V w.id = c) := ⟨by
  intro hlen _ _ hAg _
  have hv := agree_push_val hAg
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, rfl, hv⟩⟩

/-- Compositional WP rule for an outlined cold-arm call (`wp_outlined_call`):
tracks exact `es'.log` extension, return value `V ret.id`, updated `es'.fuel`, and callee
non-trapping status `r.getD 2 0#64 = 0#64` when the active guard holds (`gVal = true`), and
proves zero logged call and `0#64` return when disabled (`gVal = false`). -/
theorem wp_outlined_call {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (arm : OutlinedArm) {a0 a1 : W .u64} {carry : List (W .u64)}
    (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n) :
    SemWP V g gVal n es (outlineCallW arm a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ r : Reply,
          es'.log = es.log ++
            [(.call (BitVec.ofNat 64 arm.regionId) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)] ∧
          V ret.id = r.getD 0 0#64 ∧
          es'.fuel = r.getD 1 0#64 ∧
          r.getD 2 0#64 = 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V ret.id = 0#64)) := by
  unfold outlineCallW
  apply (wp_constW_fuel (BitVec.ofNat 64 arm.regionId)).step
  intro k n₁ es₁ hle ⟨hn₁, hk, hlog₁, hfuel₁, hvk⟩
  refine (wp_callW hk (Nat.lt_of_lt_of_le h0 hle) (Nat.lt_of_lt_of_le h1 hle)
    (fun w hw => Nat.lt_of_lt_of_le (hc w hw) hle)).weaken fun ret n₂ es₂ _ ⟨hn₂, hret, hT, hF⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hret, fun hgT => ?_, fun hgF => ?_⟩
  · obtain ⟨r, hlog₂, hvr, hf₂, hst⟩ := hT hgT
    rw [hvk, hlog₁, hfuel₁] at hlog₂
    exact ⟨r, hlog₂, hvr, hf₂, hst⟩
  · obtain ⟨hlog₂, hvr⟩ := hF hgF
    exact ⟨hlog₂.trans hlog₁, hvr⟩

/-- Multi-region `SemBook` builder supporting cold-arm outlining (`SemBookBuilder`).
Assigns sequential `regionId`s (`0, 1, 2, ...`) so callers can declare hot regions and
factored cold arms together in one declarative Lean definition. -/
structure SemBookBuilder where
  name     : String
  hashKind : SemHashKind := .turboShake12
  rootMode : SemRootMode := .retWord
  srcs     : List SemSrc := []

def SemBookBuilder.empty (name : String)
    (hashKind : SemHashKind := .turboShake12)
    (rootMode : SemRootMode := .retWord) : SemBookBuilder :=
  { name, hashKind, rootMode, srcs := [] }

def SemBookBuilder.nextRegionId (b : SemBookBuilder) : Nat := b.srcs.length

def SemBookBuilder.addRegion {α : SemTy} (b : SemBookBuilder) (name : String)
    (cost : Nat) (prog : SemM (W α)) (ncarry : Nat := 0) : SemBookBuilder × Nat :=
  let rid := b.srcs.length
  ({ b with srcs := b.srcs ++ [SemM.regionC rid name cost ncarry prog] }, rid)

def SemBookBuilder.outlineArm (b : SemBookBuilder) (name : String) (cost : Nat)
    (body : SemM (W .u64)) (ncarry : Nat := 0) : SemBookBuilder × OutlinedArm :=
  let rid := b.srcs.length
  let arm : OutlinedArm := { regionId := rid, name, cost, ncarry, body }
  ({ b with srcs := b.srcs ++ [arm.toSrc] }, arm)

def SemBookBuilder.addOutlinedArm (b : SemBookBuilder) (arm : OutlinedArm) : SemBookBuilder :=
  { b with srcs := b.srcs ++ [arm.toSrc] }

def SemBookBuilder.toSemBook (b : SemBookBuilder) : SemBook :=
  { name := b.name, hashKind := b.hashKind, rootMode := b.rootMode, srcs := b.srcs }

/-- **End-to-End Outlined-Call Composition Theorem (`bookSem_outlined_arm_sound`):**
If `arm.toSrc` is the unique region with ID `arm.regionId` in `book`, and `arm.body` satisfies
`CalleeSpec` on all non-trapping runs whose log obeys `ReplyOk heap sponge`, then any call record
`rec` to `arm.regionId` accepted by `BookSem book heap sponge` with `rec.status = 0#64` satisfies
`CalleeSpec rec.arg0 rec.arg1 rec.carry rec.ret`! -/
theorem bookSem_outlined_arm_sound
    (book : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (arm : OutlinedArm)
    (huniq : ∀ src ∈ book.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 arm.regionId →
      src = arm.toSrc)
    (CalleeSpec : BitVec 64 → BitVec 64 → List (BitVec 64) → BitVec 64 → Prop)
    (harm : ∀ a0 a1 fuelIn cs rs,
      cs.length = arm.ncarry →
      (evalSrc arm.toSrc a0 a1 fuelIn cs rs).status = 0#64 →
      (∀ q ∈ (evalSrc arm.toSrc a0 a1 fuelIn cs rs).log, ReplyOk heap sponge q) →
      CalleeSpec a0 a1 cs (evalSrc arm.toSrc a0 a1 fuelIn cs rs).ret)
    (rec : SRec)
    (hsem : BookSem book heap sponge rec)
    (hrid : rec.region = BitVec.ofNat 64 arm.regionId)
    (hok : rec.status = 0#64) :
    CalleeSpec rec.arg0 rec.arg1 rec.carry rec.ret := by
  cases hsem with
  | mk _ calls hruns _ =>
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, _, hlog⟩ := hruns
    have hsrcEq : src = arm.toSrc := huniq src hsrc (hreg.trans hrid)
    subst hsrcEq
    have hnc : arm.toSrc.ncarry = arm.ncarry := by
      have ⟨h0, _, _, _⟩ := semRegionC_no_slots arm.regionId arm.name arm.cost arm.ncarry arm.body
      show (SemM.regionC arm.regionId arm.name arm.cost arm.ncarry arm.body).ncarry = arm.ncarry
      rw [h0]
    rw [hnc] at hclen
    rw [← hret]
    exact harm rec.arg0 rec.arg1 rec.fuelIn rec.carry rs hclen (hst.trans hok) hlog

/-- **Caller + Outlined Callee WP Composition (`wp_outlined_call_compose`):**
Given a `BookSem`-derived callee contract `hCallee` for `arm`, stepping through
`outlineCallW arm a0 a1 carry` under `SemWP` yields `gVal = true → CalleeSpec (V a0.id) (V a1.id) (carry.map V) (V ret.id)`
directly whenever every logged call in the continuation's trace derives in `BookSem`! -/
theorem wp_outlined_call_compose {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (book : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (arm : OutlinedArm)
    (CalleeSpec : BitVec 64 → BitVec 64 → List (BitVec 64) → BitVec 64 → Prop)
    (hCallee : ∀ rec : SRec, BookSem book heap sponge rec →
      rec.region = BitVec.ofNat 64 arm.regionId → rec.status = 0#64 →
      CalleeSpec rec.arg0 rec.arg1 rec.carry rec.ret)
    {a0 a1 : W .u64} {carry : List (W .u64)}
    (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n) :
    SemWP V g gVal n es (outlineCallW arm a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        (∀ qr ∈ es'.log, ∀ c, callRec qr = some c → BookSem book heap sponge c) →
        CalleeSpec (V a0.id) (V a1.id) (carry.map (fun w => V w.id)) (V ret.id)) ∧
      (gVal = false → es'.log = es.log ∧ V ret.id = 0#64)) := by
  refine (wp_outlined_call arm h0 h1 hc).weaken fun ret n' es' _ ⟨hn', hret, hT, hF⟩ => ?_
  refine ⟨hn', hret, fun hgT hcalls => ?_, hF⟩
  obtain ⟨r, hlog, hvr, _, hst⟩ := hT hgT
  let qr : Query × Reply :=
    (.call (BitVec.ofNat 64 arm.regionId) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)
  have hmem : qr ∈ es'.log := by rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
  let c : SRec := ⟨BitVec.ofNat 64 arm.regionId, V a0.id, V a1.id, es.fuel,
    r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, carry.map (fun w => V w.id)⟩
  have hcr : callRec qr = some c := rfl
  have hsem : BookSem book heap sponge c := hcalls qr hmem c hcr
  have hspec := hCallee c hsem rfl hst
  simpa only [c, ← hvr] using hspec

/-- $O(1)$ syntactic-head WP symbolic-execution step (`sem_vcgen_step`).
Dispatches directly on the head `SemDsl` operation of `SemWP V g gVal n es m Post` with zero
backtracking unification across `CertSP.bind`. -/
elab "sem_vcgen_step" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemWP 8 do
    throwError "sem_vcgen_step: goal is not SemWP"
  let m := ((tgt.getAppArgs)[6]!).consumeMData
  if m.isLet then
    evalTactic (← `(tactic| dsimp only))
  else if m.isAppOfArity ``Bind.bind 6 then
    let headOp := ((m.getAppArgs)[4]!).consumeMData
    if headOp.isLet then
      evalTactic (← `(tactic| dsimp only))
      return
    match headOp.getAppFn.constName? with
    | some n =>
      if n == ``Bind.bind then
        evalTactic (← `(tactic| rw [sem_bind_assoc]))
      else if n == ``Pure.pure then
        evalTactic (← `(tactic| (rw [sem_pure_bind]; try dsimp only)))
      else if n == ``whenW then
        evalTactic (← `(tactic| refine wp_whenW_bind (by sem_omega) (fun _ _ _ _ _ _ => ?_)))
      else if n == ``withGuard then
        evalTactic (← `(tactic| refine wp_withGuard_bind (by sem_omega) (fun _ _ _ _ _ _ => ?_)))
      else if n == ``arg0W then
        evalTactic (← `(tactic| (refine (wp_arg0W _ (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``arg1W then
        evalTactic (← `(tactic| (refine (wp_arg1W _ (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``carryInW then
        evalTactic (← `(tactic| (refine (wp_carryInW _ _ (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``constW then
        evalTactic (← `(tactic| (refine (wp_constW _).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``constU32W then
        evalTactic (← `(tactic| (refine (wp_constU32W _).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``trueW then
        evalTactic (← `(tactic| (refine wp_trueW.step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``falseW then
        evalTactic (← `(tactic| (refine wp_falseW.step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``xorW then
        evalTactic (← `(tactic| (refine (wp_xorW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``andW then
        evalTactic (← `(tactic| (refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``orW then
        evalTactic (← `(tactic| (refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``notW then
        evalTactic (← `(tactic| (refine (wp_notW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shlW then
        evalTactic (← `(tactic| (refine (wp_shlW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shrW then
        evalTactic (← `(tactic| (refine (wp_shrW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``rotr64W then
        evalTactic (← `(tactic| (refine (wp_rotr64W (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addW then
        evalTactic (← `(tactic| (refine (wp_addW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subW then
        evalTactic (← `(tactic| (refine (wp_subW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addKW then
        evalTactic (← `(tactic| (refine (wp_addKW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subKW then
        evalTactic (← `(tactic| (refine (wp_subKW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``isZeroW then
        evalTactic (← `(tactic| (refine (wp_isZeroW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``neZeroW then
        evalTactic (← `(tactic| (refine (wp_neZeroW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``bit0W then
        evalTactic (← `(tactic| (refine (wp_bit0W (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``eqW then
        evalTactic (← `(tactic| (refine (wp_eqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``ltW then
        evalTactic (← `(tactic| (refine (wp_ltW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``leW then
        evalTactic (← `(tactic| (refine (wp_leW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``muxW then
        evalTactic (← `(tactic| (refine (wp_muxW (by sem_omega) (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``trapWhenW then
        evalTactic (← `(tactic| (refine (wp_trapWhenW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireW then
        evalTactic (← `(tactic| (refine (wp_requireW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireEqW then
        evalTactic (← `(tactic| (refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLtW then
        evalTactic (← `(tactic| (refine (wp_requireLtW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLeW then
        evalTactic (← `(tactic| (refine (wp_requireLeW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``extractFieldW then
        evalTactic (← `(tactic| (refine (wp_extractFieldW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``requireZeroFieldW then
        evalTactic (← `(tactic| (refine (wp_requireZeroFieldW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``hash8W then
        evalTactic (← `(tactic| (refine (wp_hash8W (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _, _, _⟩)))
      else if n == ``consReadW then
        evalTactic (← `(tactic| (refine (wp_consReadW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``consAllocW then
        evalTactic (← `(tactic| (refine (wp_consAllocW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``hashReadW then
        evalTactic (← `(tactic| (refine (wp_hashReadW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _, _, _⟩)))
      else if n == ``hashAllocW then
        evalTactic (← `(tactic| (refine (wp_hashAllocW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callW then
        evalTactic (← `(tactic| (refine (wp_callW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callNextW then
        evalTactic (← `(tactic| (refine (wp_callNextW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callRow0W then
        evalTactic (← `(tactic| (refine (wp_callRow0W (by sem_omega) (by sem_omega) (by sem_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``outlineCallW then
        evalTactic (← `(tactic| (refine (wp_outlined_call _ (by sem_omega) (by sem_omega) (by sem_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else
        throwError s!"sem_vcgen_step: unhandled head op '{n}'"
    | none => throwError "sem_vcgen_step: non-constant head op"
  else
    match m.getAppFn.constName? with
    | some n =>
      if n == ``Pure.pure then
        evalTactic (← `(tactic| refine SemWP.pure (fun _ _ _ => ?_)))
      else if n == ``whenW then
        evalTactic (← `(tactic| refine wp_whenW_tail (by sem_omega) (fun _ _ _ _ _ _ => ?_)))
      else if n == ``withGuard then
        evalTactic (← `(tactic| refine wp_withGuard_tail (by sem_omega) (fun _ _ _ _ _ _ => ?_)))
      else if n == ``arg0W then
        evalTactic (← `(tactic| refine (wp_arg0W _ (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``arg1W then
        evalTactic (← `(tactic| refine (wp_arg1W _ (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``carryInW then
        evalTactic (← `(tactic| refine (wp_carryInW _ _ (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``constW then
        evalTactic (← `(tactic| refine (wp_constW _).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``constU32W then
        evalTactic (← `(tactic| refine (wp_constU32W _).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``trueW then
        evalTactic (← `(tactic| refine wp_trueW.weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``falseW then
        evalTactic (← `(tactic| refine wp_falseW.weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``xorW then
        evalTactic (← `(tactic| refine (wp_xorW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``andW then
        evalTactic (← `(tactic| refine (wp_andW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``orW then
        evalTactic (← `(tactic| refine (wp_orW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``notW then
        evalTactic (← `(tactic| refine (wp_notW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``shlW then
        evalTactic (← `(tactic| refine (wp_shlW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``shrW then
        evalTactic (← `(tactic| refine (wp_shrW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``rotr64W then
        evalTactic (← `(tactic| refine (wp_rotr64W (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``addW then
        evalTactic (← `(tactic| refine (wp_addW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``subW then
        evalTactic (← `(tactic| refine (wp_subW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``addKW then
        evalTactic (← `(tactic| refine (wp_addKW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``subKW then
        evalTactic (← `(tactic| refine (wp_subKW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``isZeroW then
        evalTactic (← `(tactic| refine (wp_isZeroW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``neZeroW then
        evalTactic (← `(tactic| refine (wp_neZeroW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``bit0W then
        evalTactic (← `(tactic| refine (wp_bit0W (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``eqW then
        evalTactic (← `(tactic| refine (wp_eqW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``ltW then
        evalTactic (← `(tactic| refine (wp_ltW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``leW then
        evalTactic (← `(tactic| refine (wp_leW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``muxW then
        evalTactic (← `(tactic| refine (wp_muxW (by sem_omega) (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``trapWhenW then
        evalTactic (← `(tactic| refine (wp_trapWhenW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireW then
        evalTactic (← `(tactic| refine (wp_requireW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireEqW then
        evalTactic (← `(tactic| refine (wp_requireEqW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireLtW then
        evalTactic (← `(tactic| refine (wp_requireLtW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireLeW then
        evalTactic (← `(tactic| refine (wp_requireLeW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``extractFieldW then
        evalTactic (← `(tactic| refine (wp_extractFieldW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``requireZeroFieldW then
        evalTactic (← `(tactic| refine (wp_requireZeroFieldW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``hash8W then
        evalTactic (← `(tactic| refine (wp_hash8W (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _, _, _⟩ => ?_)))
      else if n == ``consReadW then
        evalTactic (← `(tactic| refine (wp_consReadW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``consAllocW then
        evalTactic (← `(tactic| refine (wp_consAllocW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``hashReadW then
        evalTactic (← `(tactic| refine (wp_hashReadW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _, _, _⟩ => ?_)))
      else if n == ``hashAllocW then
        evalTactic (← `(tactic| refine (wp_hashAllocW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``callW then
        evalTactic (← `(tactic| refine (wp_callW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``callNextW then
        evalTactic (← `(tactic| refine (wp_callNextW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``callRow0W then
        evalTactic (← `(tactic| refine (wp_callRow0W (by sem_omega) (by sem_omega) (by sem_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``outlineCallW then
        evalTactic (← `(tactic| refine (wp_outlined_call _ (by sem_omega) (by sem_omega) (by sem_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else
        throwError s!"sem_vcgen_step: unhandled tail op '{n}'"
    | none => throwError "sem_vcgen_step: non-constant tail op"

end SemVcgenElab

/-- **`sem_vcgen` Weakest-Precondition Verification-Condition Generator.**
Steps through an entire `SemDsl` region (`SemWP`), automatically discharging wire index bounds
via `omega`, pushing/popping nested `sem_when` / `sem_if` / `sem_match_tag` branch guards, and
simplifying bit-0 mask conditions into clean pure functional verification conditions. -/
macro "sem_vcgen" : tactic => `(tactic| (
  try dsimp only [ifW, whenW, outlineElseW, outlineThenW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]
  repeat sem_vcgen_step
  try simp_all only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    maskOf_getLsbD_zero, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_implies]
))

/-! ## 7. Combat Showcase: `sem_packed` + `sem_match_tag` + `sem_when` + `< 15`-Line `sem_vcgen` Proof -/

/-- Declarative 64-bit vault command word:
- `op`       (`8` bits, `[0..8)`):   `0` = deposit, `1` = withdraw, `2` = audit/freeze check
- `limit`    (`16` bits, `[8..24)`): per-call cap
- `reserved` (`8` bits, `[24..32)`): must be `0` (automatically asserted in `VaultCmd.unpackW`!)
- `delta`    (`32` bits, `[32..64)`): unsigned transfer delta -/
sem_packed VaultCmd where
  op       : 8
  limit    : 16
  reserved : 8
  delta    : 32

/-- Pure functional specification of the multi-branch vault command processor. -/
def VaultDispatchSpec (balance packedCmd ret : BitVec 64) : Prop :=
  VaultCmd.padOk packedCmd ∧
  let cmd := VaultCmd.unpack packedCmd
  (cmd.op = 0#64 ∧ cmd.delta.toNat < cmd.limit.toNat ∧
    (balance = 0#64 → 0 < cmd.delta.toNat) ∧ ret = balance + cmd.delta) ∨
  (cmd.op = 1#64 ∧ cmd.delta.toNat ≤ balance.toNat ∧
    cmd.delta.toNat ≤ cmd.limit.toNat ∧ ret = balance - cmd.delta) ∨
  (cmd.op = 2#64 ∧ cmd.delta = 0#64 ∧ ret = balance)

/-- Multi-branch `SemDsl` region authored with `VaultCmd.unpackW`, `sem_match_tag`, `sem_when`,
`requireLtW`, `requireLeW`, and `requireEqW` (zero raw `Nat` wires, zero manual branch masks!). -/
def vaultDispatchProg : SemM (W .u64) := do
  let balance   ← arg0W
  let packedCmd ← arg1W
  let z         ← constW 0#64
  let cmd       ← VaultCmd.unpackW packedCmd
  sem_match_tag cmd.op with
  | 0#64 => do
      requireLtW cmd.delta cmd.limit
      let isEmpty ← (balance === z)
      sem_when isEmpty do
        requireLtW z cmd.delta
      addW balance cmd.delta
  | 1#64 => do
      requireLeW cmd.delta balance
      requireLeW cmd.delta cmd.limit
      subW balance cmd.delta
  | 2#64 => do
      requireEqW cmd.delta z
      return balance

/-- Compiled `SemSrc` region (`cost = 2`). -/
def vaultDispatchSrc : SemSrc :=
  SemM.region 0 "vault_dispatch" 2 vaultDispatchProg

/-- **`eval_showcase_implies_spec` — Exact `SemSrc → Spec` Soundness Discharged in `< 15` Lines via `sem_vcgen`!** -/
theorem eval_showcase_implies_spec (balance packedCmd fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc vaultDispatchSrc balance packedCmd fuelIn [] rs).status = 0#64) :
    VaultDispatchSpec balance packedCmd
      (evalSrc vaultDispatchSrc balance packedCmd fuelIn [] rs).ret := by
  refine (SemM.evalSrc_wp 0 "vault_dispatch" 2 vaultDispatchProg balance packedCmd fuelIn rs
    (fun ret _ => VaultDispatchSpec balance packedCmd ret) (fun V _ h0 h1 _ => ?_) hok).2
  dsimp only [vaultDispatchProg, VaultCmd.unpackW]
  sem_vcgen
  refine ⟨by simp_all [VaultCmd.padOk], ?_⟩
  rcases ‹(_ ∨ _) ∨ _› with (hOp0 | hOp1) | hOp2
  · exact Or.inl (by simp_all [VaultCmd.unpack])
  · have : extractField64 0 8 packedCmd ≠ 0#64 := by rw [hOp1]; decide
    exact Or.inr (Or.inl (by simp_all [VaultCmd.unpack]))
  · have : extractField64 0 8 packedCmd ≠ 0#64 := by rw [hOp2]; decide
    have : extractField64 0 8 packedCmd ≠ 1#64 := by rw [hOp2]; decide
    exact Or.inr (Or.inr (by simp_all [VaultCmd.unpack]))

/-- **End-to-End Compiled `WordCircuit` Soundness (`compiled_showcase_circuit_sound`):**
Any satisfying assignment `w` of `(SemReg.compile vaultDispatchSrc).circuit` on an enabled lane
(`w wEn = allOnes`) with `status = 0` satisfies `VaultDispatchSpec` on `(w wArg0, w wArg1, w ret0Word)`! -/
theorem compiled_showcase_circuit_sound (w : Nat → BitVec 64)
    (hsat : (SemReg.compile vaultDispatchSrc).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile vaultDispatchSrc).statusWord = 0#64) :
    VaultDispatchSpec (w wArg0) (w wArg1) (w (SemReg.compile vaultDispatchSrc).ret0Word) := by
  obtain ⟨hsrc, _, hns, hbx⟩ := semRegion_no_slots 0 "vault_dispatch" 2 vaultDispatchProg
  have h1 : 1 ≤ vaultDispatchSrc.cost := by
    change 1 ≤ (SemM.region 0 "vault_dispatch" 2 vaultDispatchProg).cost; rw [hsrc]; decide
  have h64 : vaultDispatchSrc.cost < 2 ^ 64 := by
    change (SemM.region 0 "vault_dispatch" 2 vaultDispatchProg).cost < 2 ^ 64; rw [hsrc]; decide
  have hfield : (SemReg.compile vaultDispatchSrc).FieldSat w :=
    fieldSat_of_empty (SemReg.compile vaultDispatchSrc) w
      (by rw [compile_nslot]; show (SemReg.runX (SemM.region 0 "vault_dispatch" 2 vaultDispatchProg)).nslot = 0; rw [hsrc]; exact hns)
      (by rw [compile_bx]; show (SemReg.runX (SemM.region 0 "vault_dispatch" 2 vaultDispatchProg)).bx = []; rw [hsrc]; exact hbx)
  have href := compile_refines vaultDispatchSrc h1 h64 w hsat hfield hen
  have hcarry : carryOf vaultDispatchSrc w = [] := by
    have hnc : vaultDispatchSrc.ncarry = 0 := by
      change (SemM.region 0 "vault_dispatch" 2 vaultDispatchProg).ncarry = 0; rw [hsrc]
    simp [carryOf, hnc]
  rw [hcarry] at href
  have hst : (evalSrc vaultDispatchSrc (w wArg0) (w wArg1) (w wFuelIn) []
      (((SemReg.compile vaultDispatchSrc).effects.filterMap (portQR w)).map Prod.snd)).status = 0#64 :=
    (congrArg Outcome.status href).trans hok
  have hret : (evalSrc vaultDispatchSrc (w wArg0) (w wArg1) (w wFuelIn) []
      (((SemReg.compile vaultDispatchSrc).effects.filterMap (portQR w)).map Prod.snd)).ret =
      w (SemReg.compile vaultDispatchSrc).ret0Word :=
    congrArg Outcome.ret href
  rw [← hret]
  exact eval_showcase_implies_spec (w wArg0) (w wArg1) (w wFuelIn) _ hst

/-! ### Negative Falsifiability Teeth on `vaultDispatchSrc` -/

/-- Negative tooth: non-zero reserved padding byte (`bit 24 = 1`) traps (`status ≠ 0#64`),
proven automatically via `eval_showcase_implies_spec`! -/
theorem tooth_showcase_bad_padding_traps (balance fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc vaultDispatchSrc balance (1#64 <<< 24) fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hpad := (eval_showcase_implies_spec balance (1#64 <<< 24) fuelIn rs hok).1
  unfold VaultCmd.padOk at hpad
  exact absurd hpad (by decide)

/-- Negative tooth: out-of-range command tag (`op = 3`) is rejected by `sem_match_tag`'s
automatic exhaustiveness trap (`status ≠ 0#64`). -/
theorem tooth_showcase_unknown_tag_traps (balance fuelIn : BitVec 64) (rs : List Reply) :
    let badCmd := VaultCmd.pack { op := 3#64, limit := 100#64, delta := 10#64 }
    (evalSrc vaultDispatchSrc balance badCmd fuelIn [] rs).status ≠ 0#64 := by
  intro badCmd hok
  have hspec := eval_showcase_implies_spec balance badCmd fuelIn rs hok
  have hop : (VaultCmd.unpack badCmd).op = 3#64 := by decide
  rcases hspec.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · rw [hop] at h0; exact absurd h0 (by decide)
  · rw [hop] at h1; exact absurd h1 (by decide)
  · rw [hop] at h2; exact absurd h2 (by decide)

/-- Negative tooth: withdraw (`op = 1`) exceeding `balance` (`delta = 50 > balance = 20`) traps. -/
theorem tooth_showcase_overdraw_traps (fuelIn : BitVec 64) (rs : List Reply) :
    let cmd := VaultCmd.pack { op := 1#64, limit := 100#64, delta := 50#64 }
    (evalSrc vaultDispatchSrc 20#64 cmd fuelIn [] rs).status ≠ 0#64 := by
  intro cmd hok
  have hspec := eval_showcase_implies_spec 20#64 cmd fuelIn rs hok
  have hu : VaultCmd.unpack cmd = { op := 1#64, limit := 100#64, delta := 50#64 } := by decide
  rcases hspec.2 with ⟨h0, _⟩ | ⟨_, hle, _⟩ | ⟨h2, _⟩
  · rw [hu] at h0; exact absurd h0 (by decide)
  · rw [hu] at hle; exact absurd hle (by decide)
  · rw [hu] at h2; exact absurd h2 (by decide)

/-! ## 8. Zero-Column Linear Capabilities (`ChannelCo` Ports in `SemDsl`) -/

/-- Zero-column `ChannelCo` port descriptor pointing directly into committed lane words of region
`regionId`: `enWord` holds the enable mask (bit 0) and `tupleWords` holds the capability tuple
words `(cap_id, payload...)` with zero extra committed columns. -/
structure ChannelPortDecl where
  regionId : Nat
  enWord : Nat
  tupleWords : List Nat
  deriving DecidableEq, Repr

/-- Zero-column linear capability channel pairing emitter ports against consumer ports across
compiled `SemVm` regions (`ChannelCo`). -/
structure LinearCapChannel where
  name : String
  emitPorts : List ChannelPortDecl
  recvPorts : List ChannelPortDecl
  deriving DecidableEq, Repr

/-- Standard zero-column capability port reading `(wEn, [wArg0, wArg1])` (`(cap_id, payload)`)
directly from a compiled region's header words (`0` extra committed words). -/
def regionHeaderCapPort (r : CompiledSemRegion) : ChannelPortDecl :=
  ⟨r.src.regionId, wEn, [wArg0, wArg1]⟩

/-- Zero-column capability port reading `(wEn, [wArg0, r.ret0Word])` (`(cap_id, computed_payload)`)
directly from a compiled region's committed lane words. -/
def regionRetCapPort (r : CompiledSemRegion) : ChannelPortDecl :=
  ⟨r.src.regionId, wEn, [wArg0, r.ret0Word]⟩

/-- Guarded linear capability mint guard: requires a non-zero capability ID and non-zero payload
under the active `SemM` guard, returning the payload word. -/
def capMintProg : SemM (W .u64) := do
  let capId ← arg0W .cap
  let val   ← arg1W .u64
  let z     ← constW 0#64
  let nzId  ← neZeroW capId
  requireW nzId
  requireLtW z val
  return val

/-- Guarded linear capability consume guard: requires a non-zero capability ID and non-zero
payload under the active `SemM` guard, returning the consumed payload word. -/
def capConsumeProg : SemM (W .u64) := do
  let capId ← arg0W .cap
  let val   ← arg1W .u64
  let z     ← constW 0#64
  let nzId  ← neZeroW capId
  requireW nzId
  requireLtW z val
  return val

def capMintSrc : SemSrc := SemM.region 0 "cap_mint" 1 capMintProg
def capConsumeSrc : SemSrc := SemM.region 1 "cap_consume" 1 capConsumeProg

/-- Zero-column linear capability channel pairing `capMintSrc` emissions to `capConsumeSrc`
consumptions directly on `(wEn, [wArg0, wArg1])`. -/
def linearCapDemoChannel : LinearCapChannel :=
  { name := "linear_cap_demo"
  , emitPorts := [regionHeaderCapPort (SemReg.compile capMintSrc)]
  , recvPorts := [regionHeaderCapPort (SemReg.compile capConsumeSrc)] }

theorem capMint_implies_spec (capId val fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc capMintSrc capId val fuelIn [] rs).status = 0#64) :
    capId ≠ 0#64 ∧ 0 < val.toNat ∧ (evalSrc capMintSrc capId val fuelIn [] rs).ret = val := by
  refine (SemM.evalSrc_wp 0 "cap_mint" 1 capMintProg capId val fuelIn rs
    (fun ret _ => capId ≠ 0#64 ∧ 0 < val.toNat ∧ ret = val) (fun V _ h0 h1 _ => ?_) hok).2
  dsimp only [capMintProg]
  sem_vcgen
  exact ⟨by simp_all, by simp_all, by simp_all⟩

theorem capConsume_implies_spec (capId val fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc capConsumeSrc capId val fuelIn [] rs).status = 0#64) :
    capId ≠ 0#64 ∧ 0 < val.toNat ∧ (evalSrc capConsumeSrc capId val fuelIn [] rs).ret = val := by
  refine (SemM.evalSrc_wp 1 "cap_consume" 1 capConsumeProg capId val fuelIn rs
    (fun ret _ => capId ≠ 0#64 ∧ 0 < val.toNat ∧ ret = val) (fun V _ h0 h1 _ => ?_) hok).2
  dsimp only [capConsumeProg]
  sem_vcgen
  exact ⟨by simp_all, by simp_all, by simp_all⟩

/-- Extract `(en, (cap_id, payload))` pairs from a region's lane assignments. -/
def extractCapRows (enWord capWord valWord : Nat)
    (lanes : List (Nat → BitVec 64)) : List (Bool × (BitVec 64 × BitVec 64)) :=
  lanes.map fun w => ((w enWord).getLsbD 0, (w capWord, w valWord))

/-- Active `(cap_id, payload)` capabilities across a region's lanes (`en = true`). -/
def activeLaneCaps (enWord capWord valWord : Nat)
    (lanes : List (Nat → BitVec 64)) : List (BitVec 64 × BitVec 64) :=
  Dsig.Piop.LinearCapabilityChannel.activeCaps (extractCapRows enWord capWord valWord lanes)

private theorem activeCaps_map_snd {α β : Type} (f : α → β) :
    ∀ rows : List (Bool × α),
      Dsig.Piop.LinearCapabilityChannel.activeCaps (rows.map fun r => (r.1, f r.2)) =
        (Dsig.Piop.LinearCapabilityChannel.activeCaps rows).map f
  | [] => rfl
  | (false, _) :: rest => activeCaps_map_snd f rest
  | (true, t) :: rest => by
    simp [Dsig.Piop.LinearCapabilityChannel.activeCaps, activeCaps_map_snd f rest]

private theorem perm_of_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs ys : List α}, (xs.map f).Perm (ys.map f) → xs.Perm ys
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => by
    have hlen := h.length_eq
    simp at hlen
  | x :: xs, ys, h => by
    have hmem : f x ∈ ys.map f := h.subset (by simp)
    obtain ⟨y, hy_mem, hfy⟩ := List.mem_map.mp hmem
    have hxy : y = x := hinj y x hfy
    rw [hxy] at hy_mem
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hy_mem
    have hperm_mid : (x :: xs).map f |>.Perm (f x :: (ys₁ ++ ys₂).map f) := by
      have h1 : (ys₁ ++ x :: ys₂).map f = ys₁.map f ++ f x :: ys₂.map f := by simp
      rw [h1] at h
      have hm : (ys₁.map f ++ f x :: ys₂.map f).Perm (f x :: (ys₁ ++ ys₂).map f) := by
        simpa only [List.map_append] using List.perm_middle (a := f x) (l₁ := ys₁.map f) (l₂ := ys₂.map f)
      exact h.trans hm
    have htail : (xs.map f).Perm ((ys₁ ++ ys₂).map f) := List.Perm.cons_inv hperm_mid
    have ih := perm_of_map_inj hinj htail
    exact (List.Perm.cons x ih).trans List.perm_middle.symm

/-- **Zero-Column `ChannelCo` Linear Capability Conservation in `SemDsl`:**
Given an injective tuple compression `enc : BitVec 64 × BitVec 64 → BinExt320` (modeling
`T_p(r) = α · cap_id + α² · val` in `ChannelCo`), if every active minted capability is unique
(`Nodup`) and the `ChannelCo` grand-product polynomial balances between mint and consume lanes,
then every consumed capability was minted, no capability is double-spent, and no minted capability
is silently dropped. -/
theorem linear_cap_channel_conservation
    (enE capE valE enR capR valR : Nat)
    (emitLanes recvLanes : List (Nat → BitVec 64))
    (enc : BitVec 64 × BitVec 64 → Dsig.BinField.BinExt320)
    (hinj : ∀ x y, enc x = enc y → x = y)
    (huniq : (activeLaneCaps enE capE valE emitLanes).Nodup)
    (hpoly :
      Dsig.Piop.LinearCapabilityChannel.capChannelPoly
        ((extractCapRows enE capE valE emitLanes).map fun r => (r.1, enc r.2)) =
      Dsig.Piop.LinearCapabilityChannel.capChannelPoly
        ((extractCapRows enR capR valR recvLanes).map fun r => (r.1, enc r.2))) :
    let minted   := activeLaneCaps enE capE valE emitLanes
    let consumed := activeLaneCaps enR capR valR recvLanes
    minted.Perm consumed ∧ consumed.Nodup ∧ (∀ c ∈ consumed, c ∈ minted) ∧ (∀ c ∈ minted, c ∈ consumed) := by
  have hpermEnc :=
    (Dsig.Piop.LinearCapabilityChannel.ufd_grand_product_multiset_sound _ _).mp hpoly
  rw [activeCaps_map_snd, activeCaps_map_snd] at hpermEnc
  have hperm : (activeLaneCaps enE capE valE emitLanes).Perm
      (activeLaneCaps enR capR valR recvLanes) :=
    perm_of_map_inj hinj hpermEnc
  exact ⟨hperm, hperm.nodup_iff.mp huniq,
    fun c hc => hperm.mem_iff.mpr hc, fun c hc => hperm.mem_iff.mp hc⟩

end PanZk.Zkvm.SemDsl

#assert_std_axioms
  PanZk.Zkvm.SemDsl.extractField64_or
  PanZk.Zkvm.SemDsl.extractField64_place_same
  PanZk.Zkvm.SemDsl.extractField64_place_disjoint
  PanZk.Zkvm.SemDsl.evalSOps_extends
  PanZk.Zkvm.SemDsl.evalSOps_status_zero
  PanZk.Zkvm.SemDsl.SemWP.step
  PanZk.Zkvm.SemDsl.wp_withGuard_bind
  PanZk.Zkvm.SemDsl.SemM.regionC_eq_regionCF
  PanZk.Zkvm.SemDsl.SemM.evalSrcC_wp
  PanZk.Zkvm.SemDsl.SemM.evalSrc_wp
  PanZk.Zkvm.SemDsl.SemM.compiled_region_wp
  PanZk.Zkvm.SemDsl.wp_consReadW
  PanZk.Zkvm.SemDsl.wp_consAllocW
  PanZk.Zkvm.SemDsl.wp_hashReadW
  PanZk.Zkvm.SemDsl.wp_hashAllocW
  PanZk.Zkvm.SemDsl.wp_callW
  PanZk.Zkvm.SemDsl.wp_callNextW
  PanZk.Zkvm.SemDsl.wp_callRow0W
  PanZk.Zkvm.SemDsl.wp_outlined_call
  PanZk.Zkvm.SemDsl.bookSem_outlined_arm_sound
  PanZk.Zkvm.SemDsl.wp_outlined_call_compose
  PanZk.Zkvm.SemDsl.VaultCmd.unpack_pack_masked
  PanZk.Zkvm.SemDsl.VaultCmd.unpack_pack
  PanZk.Zkvm.SemDsl.VaultCmd.padOk_pack
  PanZk.Zkvm.SemDsl.VaultCmd.pack_unpack
  PanZk.Zkvm.SemDsl.VaultCmd.unpack_wf
  PanZk.Zkvm.SemDsl.eval_showcase_implies_spec
  PanZk.Zkvm.SemDsl.compiled_showcase_circuit_sound
  PanZk.Zkvm.SemDsl.tooth_showcase_bad_padding_traps
  PanZk.Zkvm.SemDsl.tooth_showcase_unknown_tag_traps
  PanZk.Zkvm.SemDsl.tooth_showcase_overdraw_traps
  PanZk.Zkvm.SemDsl.capMint_implies_spec
  PanZk.Zkvm.SemDsl.capConsume_implies_spec
  PanZk.Zkvm.SemDsl.linear_cap_channel_conservation
