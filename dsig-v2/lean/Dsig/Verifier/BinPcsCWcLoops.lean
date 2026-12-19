import Dsig.Verifier.BinPcsCWords
import Dsig.Spine.UniformZkByteVerify

/-!
# The word claim's loops of the compiled `BinPcsC` verifier at the model instance

`BinPcsC.verifyBoundWC` reads a claim on the committed words (`UniformZkByteVerify.WordClaim`)
from the statement words after the descriptor and the binding word `b` (`wcWords`: one more than
the number of terms; per term its index and its weight's five limbs; the value's five limbs). At
the model instance over any `Permutation`, at the statement `descriptorWords ms r ++ b :: wcWords wc`
for any binding word `b`:

* `extW_eq`: the Horner form `extW` of five statement words is the element whose limbs they are;
* `etaPowGo_model`: `η^K` as the model's left fold;
* `eqIdxGo_model`: `eq(r', idx)` as `UniformZkByteCodec.eqAtIndex`;
* `wcMle_model`: the claim's `Σ_j w_j eq(r', idx_j)` is `WordClaim.mle`;
* `wcValue_model`: the claim's value read back;
* `wcOk_model`: the code's own check of the claim is `WordClaim.valid` (`wcBad` negated).

Each is about the compiled definition that runs, at `instModel`. -/

namespace Dsig.Verifier.BinPcsCWcLoops

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine.UniformZkByteVerify (WordClaim)
open Dsig.Spine.UniformZkByteCodec (eqAtIndex popcountNat popcountGo)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-! ## The statement's word-claim section -/

/-- The five limbs of an element, `c₀` first, as words (the inverse of `BinPcsVerify.extOf`). -/
def limbsOf (e : E) : List Nat := (List.range 5).map fun i => (limb e i).val

/-- The word claim as statement words after the binding word (`lean_arena::statement_words`): one
more than the number of terms; per term its index and its weight's limbs; the value's limbs. -/
def wcWords (wc : WordClaim) : List Nat :=
  (1 + wc.terms.length) :: ((wc.terms.flatMap fun x => x.1 :: limbsOf x.2) ++ limbsOf wc.value)

theorem limbsOf_length (e : E) : (limbsOf e).length = 5 := by simp [limbsOf]

theorem limbsOf_getD (e : E) (m : Nat) (hm : m < 5) : (limbsOf e).getD m 0 = (limb e m).val := by
  rw [List.getD_eq_getElem?_getD, limbsOf, List.getElem?_map, List.getElem?_range hm]; rfl

/-- Six words a term: the term's word `q` at `6 j + q`, the words after the terms past them. -/
theorem chunk_getD (g : Nat × E → List Nat) (hg : ∀ x, (g x).length = 6) (Y : List Nat) :
    ∀ (L : List (Nat × E)) (j q : Nat), q < 6 →
      ((L.flatMap g) ++ Y).getD (6 * j + q) 0 = if j < L.length then (g (L.getD j (0, zero))).getD q 0
        else Y.getD (6 * (j - L.length) + q) 0
  | [], j, q, _ => by simp
  | x :: L, j, q, hq => by
    rw [List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by rw [hg]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j =>
      rw [List.getElem?_append_right (by rw [hg]; omega), hg, show 6 * (j + 1) + q - 6 = 6 * j + q by omega,
        ← List.getD_eq_getElem?_getD, chunk_getD g hg Y L j q hq]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ, Nat.add_sub_add_right]

theorem term_length (x : Nat × E) : (x.1 :: limbsOf x.2).length = 6 := by simp [limbsOf_length]

section wc

variable (wc : WordClaim)

theorem wcWords_head : (wcWords wc).getD 0 0 = 1 + wc.terms.length := rfl

theorem wcWords_idx (j : Nat) (hj : j < wc.terms.length) :
    (wcWords wc).getD (1 + 6 * j) 0 = (wc.terms.getD j (0, zero)).1 := by
  have h := chunk_getD _ term_length (limbsOf wc.value) wc.terms j 0 (by decide)
  rw [Nat.add_zero] at h
  rw [show 1 + 6 * j = 6 * j + 1 by omega, wcWords, List.getD_cons_succ, h]
  simp only [hj, ↓reduceIte]
  rfl

theorem wcWords_w (j : Nat) (hj : j < wc.terms.length) (m : Nat) (hm : m < 5) :
    (wcWords wc).getD (1 + 6 * j + (1 + m)) 0 = (limb (wc.terms.getD j (0, zero)).2 m).val := by
  rw [show 1 + 6 * j + (1 + m) = (6 * j + (m + 1)) + 1 by omega, wcWords, List.getD_cons_succ,
    chunk_getD _ term_length _ _ j (m + 1) (by omega)]
  simp only [hj, ↓reduceIte]
  rw [List.getD_cons_succ, limbsOf_getD _ _ hm]

theorem wcWords_v (m : Nat) (hm : m < 5) :
    (wcWords wc).getD (1 + 6 * wc.terms.length + m) 0 = (limb wc.value m).val := by
  rw [show 1 + 6 * wc.terms.length + m = (6 * wc.terms.length + m) + 1 by omega, wcWords, List.getD_cons_succ]
  rcases Nat.lt_or_ge m 6 with h | h
  · rw [chunk_getD _ term_length _ _ _ m h]
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    exact limbsOf_getD _ _ hm
  · omega

end wc

/-! ## The element of five words -/

/-- `GF(2^64)` in limb `0` of `E` (the model of `ofG`). -/
abbrev ofLimb0E (c : GF2_64) : E := Dsig.Crypto.RingSwitchSubfield.ofLimb0 c

/-- An element is the Horner form of its five limbs: `c₀ + Y (c₁ + Y (… + Y (c₄ + Y 0)))`. -/
theorem horner_limbs (e : E) :
    add (ofLimb0E (limb e 0)) (mulY (add (ofLimb0E (limb e 1)) (mulY (add (ofLimb0E (limb e 2))
      (mulY (add (ofLimb0E (limb e 3)) (mulY (add (ofLimb0E (limb e 4)) (mulY (zero : E)))))))))) = e := by
  conv => rhs; rw [Dsig.Spine.BinPcsVerifyEval.decompE e]
  simp only [Dsig.Spine.BinPcsVerifyEval.mulY_eq, Dsig.Crypto.RingSwitchSubfield.rsum, Dsig.Spine.BinPcsVerifyEval.Yp,
    npow, ofLimb0E]
  field_alg

theorem foldl_mul_shift (eta : E) : ∀ (L : List Nat) (a : E),
    L.foldl (fun p _ => mul p eta) (mul a eta) = mul (L.foldl (fun p _ => mul p eta) a) eta
  | [], _ => rfl
  | _ :: L, a => by simp only [List.foldl_cons]; exact foldl_mul_shift eta L (mul a eta)

theorem foldl_mul_shift' (eta acc : E) (n : Nat) :
    (List.range n).foldl (fun p _ => mul p eta) (mul acc eta) = (List.range n ++ [n]).foldl (fun p _ => mul p eta) acc := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact foldl_mul_shift eta _ acc

theorem foldl_eq_range {α β : Type} (g : α → β → α) (d : β) (L : List β) (a : α) :
    L.foldl g a = (List.range L.length).foldl (fun a j => g a (L.getD j d)) a := by
  conv => lhs; rw [← Dsig.Verifier.BinPcsCCoins.map_range_getD L d]
  rw [List.foldl_map]

/-! ## The loops, at any statement -/

section loops

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

theorem m_ofG (g : UInt64) : Ops.ofG (H := W) g = ofLimb0E (GF2_64.ofNat g.toNat) := rfl

theorem m_mulY (a : W) : Ops.mulY a = (mulY (show E from a) : E) := rfl

/-- **`extW` is the element whose limbs the five words are.** -/
theorem extW_eq (b : UInt64) (e : E)
    (hw : ∀ m < 5, Ops.word W (b + UInt64.ofNat m) = UInt64.ofNat (limb e m).val) :
    extW (H := W) b 0 5 = e := by
  have hF := rfold_loop (fun i n => extW (H := W) b i n)
    (fun j r => Ops.add (Ops.ofG (H := W) (Ops.word W (b + j))) (Ops.mulY r)) Ops.zero
    (fun i n => by rw [extW]; rfl) 5 0 (by simp)
  show extW (H := W) b 0 (UInt64.ofNat 5) = e
  rw [hF]
  simp only [UInt64.toNat_zero, List.range', List.foldr]
  have h0 := hw 0 (by decide); have h1 := hw 1 (by decide); have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide); have h4 := hw 4 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at h0 h1 h2 h3 h4 ⊢
  rw [h0, h1, h2, h3, h4]
  have hg : ∀ m, Ops.ofG (H := W) (UInt64.ofNat (limb e m).val) = ofLimb0E (limb e m) := fun m => by
    rw [m_ofG, toNat_small (limb e m).isLt, GF2_64.ofNat_val]
  rw [hg, hg, hg, hg, hg]
  exact horner_limbs e

/-- **`etaPowGo` is `acc η^n`**, as the model's left fold. -/
theorem etaPowGo_model (eta : W) : ∀ (n : Nat) (acc : W), n < 2 ^ 64 →
    etaPowGo (H := W) eta (UInt64.ofNat n) acc = (List.range n).foldl (fun p _ => mul p (show E from eta)) (show E from acc)
  | 0, acc, _ => by rw [BinPcsC.etaPowGo]; simp only [not_lt_zero', ↓reduceDIte]; rfl
  | n + 1, acc, h => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) h
    rw [BinPcsC.etaPowGo]
    simp only [hp, ↓reduceDIte]
    rw [hs, etaPowGo_model eta n _ (by omega)]
    simp only [List.range_succ]
    exact foldl_mul_shift' eta acc n

/-- **`eqIdxGo` is `acc ∏_j (r_j if bit j of idx else 1 + r_j)`**, `r_j` at scratch entry
`rb + 2 j`. -/
theorem eqIdxGo_model (t0 : Tok) (rb idx : UInt64) (m : Nat) (hm : m ≤ 64) (hrb : rb.toNat + 2 * m < 2 ^ 64)
    (acc : W) :
    eqIdxGo (H := W) t0 rb idx 0 (UInt64.ofNat m) acc =
      (List.range m).foldl (fun a j => mul a (if idx.toNat.testBit j then t0.s.getD (rb.toNat + 2 * j) zero
        else add one (t0.s.getD (rb.toNat + 2 * j) zero))) (show E from acc) := by
  rw [acc_loop (fun i n a => eqIdxGo (H := W) t0 rb idx i n a)
    (fun i a => Ops.mul a (if (idx >>> i) &&& 1 == 1 then Ops.get (H := W) t0 (rb + 2 * i)
      else Ops.add Ops.one (Ops.get (H := W) t0 (rb + 2 * i))))
    (fun i n a => by rw [eqIdxGo]; rfl) m 0 acc (by simp; omega)]
  rw [UInt64.toNat_zero, ← List.range_eq_range']
  apply BinPcsCTwiddle.foldl_congr'
  intro j hj a
  rw [List.mem_range] at hj
  have hi : (rb + 2 * UInt64.ofNat j).toNat = rb.toNat + 2 * j := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, UInt64.toNat_add, toNat_small (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BinPcsCTwiddle.bit_eq idx j (by omega), m_get, hi]
  rfl

/-- `wcMleGo` as a left fold over the terms. -/
theorem wcMleGo_model (t0 : Tok) (rb m b : UInt64) (n : Nat) (hn : n < 2 ^ 64) (acc : W) :
    wcMleGo (H := W) t0 rb m b 0 (UInt64.ofNat n) acc =
      (List.range n).foldl (fun a j => Ops.add a (Ops.mul (extW (H := W) (b + 2 + 6 * UInt64.ofNat j) 0 5)
        (eqIdxGo (H := W) t0 rb (Ops.word W (b + 1 + 6 * UInt64.ofNat j)) 0 m Ops.one))) acc := by
  rw [acc_loop (fun i n a => wcMleGo (H := W) t0 rb m b i n a)
    (fun j a => Ops.add a (Ops.mul (extW (H := W) (b + 2 + 6 * j) 0 5)
      (eqIdxGo (H := W) t0 rb (Ops.word W (b + 1 + 6 * j)) 0 m Ops.one)))
    (fun i n a => by rw [wcMleGo]; rfl) n 0 acc (by simp; omega)]
  rw [UInt64.toNat_zero, ← List.range_eq_range']

end loops

/-! ## The word claim's reads, at its statement -/

theorem ofNat_bit (m : UInt64) (i : Nat) (hi : i < 64) : ((m >>> UInt64.ofNat i) &&& 1).toNat = m.toNat / 2 ^ i % 2 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, toNat_small (by omega), Nat.mod_eq_of_lt hi, UInt64.toNat_one,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- `popGo` counts the set bits of a word (`UniformZkByteCodec.popcountGo`). -/
theorem popGo_model (m : UInt64) : ∀ (k i : Nat) (acc : UInt64), i + k = 64 → acc.toNat + k < 2 ^ 64 →
    (popGo m (UInt64.ofNat i) (UInt64.ofNat k) acc).toNat = acc.toNat + popcountGo k (m.toNat / 2 ^ i)
  | 0, i, acc, _, _ => by rw [popGo]; simp only [not_lt_zero', ↓reduceDIte]; rfl
  | k + 1, i, acc, hik, ha => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := k) (by omega)
    rw [popGo]
    simp only [hp, ↓reduceDIte]
    have hb := ofNat_bit m i (by omega)
    have hb2 : m.toNat / 2 ^ i % 2 ≤ 1 := by omega
    have ha' : (acc + ((m >>> UInt64.ofNat i) &&& 1)).toNat = acc.toNat + m.toNat / 2 ^ i % 2 := by
      rw [UInt64.toNat_add, hb]; exact Nat.mod_eq_of_lt (by omega)
    rw [hs, BinPcsCSigma.ofNat_add_one, popGo_model m k (i + 1) _ (by omega) (by rw [ha']; omega), ha']
    simp only [popcountGo]
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have : (if m.toNat / 2 ^ i % 2 = 1 then 1 else 0) = m.toNat / 2 ^ i % 2 := by split <;> omega
    omega

theorem popcount_model (m : UInt64) : (popGo m 0 64 0).toNat = popcountNat m.toNat := by
  have h := popGo_model m 64 0 0 (by decide) (by decide)
  simpa [popcountNat] using h

theorem foldl_or_toNat : ∀ (L : List UInt64) (a : UInt64),
    (L.foldl (fun x y => x ||| y) a).toNat = (L.map UInt64.toNat).foldl (fun x y => x ||| y) a.toNat
  | [], _ => rfl
  | y :: L, a => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_or_toNat L, UInt64.toNat_or]

section wcSec

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) (wc : WordClaim) (b : Nat)

local notation "WW" => V (descriptorWords ms r ++ b :: wcWords wc) pf claims

theorem base_add (k : Nat) (a : Nat) :
    wcBase WW + UInt64.ofNat k + UInt64.ofNat a = wcBase WW + UInt64.ofNat (k + a) := by
  rw [UInt64.add_assoc, ofNat_add]

theorem base_term (k j : Nat) : wcBase WW + UInt64.ofNat k + 6 * UInt64.ofNat j = wcBase WW + UInt64.ofNat (k + 6 * j) := by
  rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, ofNat_mul, base_add]

theorem word_at (hr : RowOk r) (k : Nat) (hk : k < 2 ^ 32) :
    Ops.word WW (wcBase WW + UInt64.ofNat k) = UInt64.ofNat ((wcWords wc).getD k 0) :=
  (BinPcsCWords.rd_after (Xw := b :: wcWords wc) ms r pf claims hr k hk).trans (by rw [List.getD_cons_succ])

theorem wcTerms_model (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) : wcTerms WW = UInt64.ofNat wc.terms.length := by
  have h := word_at ms r pf claims wc b hr 0 (by decide)
  rw [show wcBase WW + UInt64.ofNat 0 = wcBase WW from UInt64.add_zero _, wcWords_head] at h
  show rd WW (wcBase WW) - 1 = _
  rw [rd, h, show 1 + wc.terms.length = wc.terms.length + 1 by omega, ← BinPcsCSigma.ofNat_add_one]
  simp

theorem wcIdx_model (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) (j : Nat) (hj : j < wc.terms.length) :
    Ops.word WW (wcBase WW + 1 + 6 * UInt64.ofNat j) = UInt64.ofNat (wc.terms.getD j (0, zero)).1 := by
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, base_term, word_at ms r pf claims wc b hr _ (by omega), wcWords_idx _ _ hj]

theorem wcWeight_model (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) (j : Nat) (hj : j < wc.terms.length) :
    extW (H := WW) (wcBase WW + 2 + 6 * UInt64.ofNat j) 0 5 = (wc.terms.getD j (0, zero)).2 := by
  apply extW_eq
  intro m hm
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, base_term, base_add, word_at ms r pf claims wc b hr _ (by omega),
    show 2 + 6 * j + m = 1 + 6 * j + (1 + m) by omega, wcWords_w _ _ hj _ hm]

theorem wcValue_model (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) :
    extW (H := WW) (wcBase WW + 1 + 6 * wcTerms WW) 0 5 = wc.value := by
  rw [wcTerms_model ms r pf claims wc b hr hn]
  apply extW_eq
  intro m hm
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, base_term, base_add, word_at ms r pf claims wc b hr _ (by omega),
    wcWords_v _ _ hm]

/-- **The compiled `Σ_j w_j eq(r', idx_j)` is `WordClaim.mle`**, `r'` the coordinates at scratch
entries `rb + 2 j`. -/
theorem wcMle_model (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) (hidx : ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (t0 : Tok) (rb wv : Nat) (rp : List E) (hwv : wv ≤ 64) (hrp : rp.length = wv) (hrb : rb + 2 * wv < 2 ^ 64)
    (hget : ∀ j < wv, t0.s.getD (rb + 2 * j) zero = rp.getD j zero) :
    wcMleGo (H := WW) t0 (UInt64.ofNat rb) (UInt64.ofNat wv) (wcBase WW) 0 (wcTerms WW) Ops.zero = wc.mle rp := by
  rw [wcTerms_model ms r pf claims wc b hr hn, wcMleGo_model _ _ _ _ _ _ _ _ (by omega)]
  unfold WordClaim.mle
  rw [foldl_eq_range _ (0, zero) wc.terms]
  apply BinPcsCTwiddle.foldl_congr'
  intro j hj a
  rw [List.mem_range] at hj
  have hgj : wc.terms.getD j (0, zero) = wc.terms[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hx := hidx _ (hgj ▸ List.getElem_mem hj)
  show add (show E from a) (mul (show E from extW (H := WW) (wcBase WW + 2 + 6 * UInt64.ofNat j) 0 5)
      (show E from eqIdxGo (H := WW) t0 (UInt64.ofNat rb) (Ops.word WW (wcBase WW + 1 + 6 * UInt64.ofNat j)) 0
        (UInt64.ofNat wv) Ops.one)) =
    add (show E from a) (mul (wc.terms.getD j (0, zero)).2 (eqAtIndex rp (wc.terms.getD j (0, zero)).1))
  rw [wcWeight_model ms r pf claims wc b hr hn j hj, wcIdx_model ms r pf claims wc b hr hn j hj,
    eqIdxGo_model _ _ _ _ _ _ _ (by omega) (by rw [toNat_small (by omega)]; omega)]
  unfold eqAtIndex
  rw [BinPcsCTwiddle.zipIdx_foldl zero, hrp, ← List.range_eq_range', toNat_small (n := rb) (by omega)]
  congr 2
  apply BinPcsCTwiddle.foldl_congr'
  intro i hi c
  rw [List.mem_range] at hi
  rw [Nat.sub_zero, hget i hi, toNat_small hx]

omit [Permutation] in
theorem getD_mem_terms (j : Nat) (hj : j < wc.terms.length) : wc.terms.getD j (0, zero) ∈ wc.terms := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem wcMask_model (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) (hidx : ∀ x ∈ wc.terms, x.1 < 2 ^ 64) :
    (wcMaskGo WW (wcBase WW) 0 (wcTerms WW) 0).toNat = wc.indexMask := by
  rw [wcTerms_model ms r pf claims wc b hr hn,
    acc_loop (fun i n a => wcMaskGo WW (wcBase WW) i n a) (fun j a => a ||| Ops.word WW (wcBase WW + 1 + 6 * j))
      (fun i n a => by rw [wcMaskGo]; rfl) _ 0 0 (by simp; omega)]
  rw [UInt64.toNat_zero, ← List.range_eq_range']
  have hm : ∀ (L : List Nat) (g : Nat → UInt64) (a : UInt64),
      L.foldl (fun a j => a ||| g j) a = (L.map g).foldl (fun x y => x ||| y) a := fun L g a => by rw [List.foldl_map]
  rw [hm, foldl_or_toNat, List.map_map]
  unfold WordClaim.indexMask
  rw [foldl_eq_range _ (0, zero) wc.terms]
  rw [← List.foldl_map (f := fun j => (wc.terms.getD j (0, zero)).1) (g := fun x y => x ||| y)]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp]
  rw [wcIdx_model ms r pf claims wc b hr hn j hj, toNat_small (hidx _ (getD_mem_terms wc j hj))]

/-- **The code's own check of the word claim is `WordClaim.valid`** (`wcBad` negated): for every
claim of fewer than `2^24` terms whose indices are words, on a row with `RowOk` and fewer than
`2^64` evaluation claims. -/
theorem wcOk_model (hr : RowOk r) (hcl : claims.length < 2 ^ 64) (hn : wc.terms.length < 2 ^ 24)
    (hidx : ∀ x ∈ wc.terms, x.1 < 2 ^ 64) : wcOk WW = wc.valid r claims.length := by
  have hwv := wordVars_model (Xw := b :: wcWords wc) ms r pf claims hr
  have hbv := hr.bv70
  have hb6 := hr.bv6
  unfold wcOk WordClaim.valid
  have c1 : decide (wcTerms WW < 0x1000000) = true := by
    rw [wcTerms_model ms r pf claims wc b hr hn]
    exact decide_eq_true (UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small (n := wc.terms.length) (by omega)]; exact hn))
  have c2 : decide (Ops.claim WW 0 0 < 1024) = decide (claims.length < 1024) := by
    show decide (UInt64.ofNat claims.length < 1024) = _
    exact decide_eq_decide.2 (by rw [UInt64.lt_iff_toNat_lt, toNat_small hcl]; rfl)
  have c3 : allFrom (wcTerms WW) (fun j => decide (64 ≤ BinPcsC.wordVars WW) ||
        (Ops.word WW (wcBase WW + 1 + 6 * j) >>> BinPcsC.wordVars WW) == 0) 0 =
      wc.terms.all (fun x => decide (x.1 < 2 ^ Spine.BinPcsVerify.wordVars r)) := by
    apply Bool.eq_iff_iff.2
    rw [BinPcsCChecks.allFrom_iff, List.all_eq_true, wcTerms_model ms r pf claims wc b hr hn]
    have hwvr : Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
    have key : ∀ j < wc.terms.length, (decide (64 ≤ BinPcsC.wordVars WW) ||
        (Ops.word WW (wcBase WW + 1 + 6 * UInt64.ofNat j) >>> BinPcsC.wordVars WW) == 0) =
        decide ((wc.terms.getD j (0, zero)).1 < 2 ^ Spine.BinPcsVerify.wordVars r) := by
      intro j hj
      have hx := hidx _ (getD_mem_terms wc j hj)
      rw [wcIdx_model ms r pf claims wc b hr hn j hj, hwvr]
      generalize (wc.terms.getD j (0, zero)).1 = x at hx ⊢
      by_cases h64 : r.bitVars - 6 = 64
      · have : decide (64 ≤ BinPcsC.wordVars WW) = true :=
          decide_eq_true (UInt64.le_iff_toNat_le.2 (by rw [hwv]; simp only [UInt64.reduceToNat]; omega))
        rw [this, Bool.true_or, h64]; exact (decide_eq_true hx).symm
      · have : decide (64 ≤ BinPcsC.wordVars WW) = false := decide_eq_false (fun h => by
          have := UInt64.le_iff_toNat_le.1 h; rw [hwv] at this; simp only [UInt64.reduceToNat] at this; omega)
        rw [this, Bool.false_or]
        apply Bool.eq_iff_iff.2
        rw [beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, toNat_small hx, hwv,
          Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
        exact ⟨fun h => by
          rcases Nat.lt_or_ge x (2 ^ (r.bitVars - 6)) with h' | h'
          · exact h'
          · exact absurd h (Nat.pos_iff_ne_zero.1 (Nat.div_pos h' (Nat.two_pow_pos _))),
          fun h => Nat.div_eq_of_lt h⟩
    constructor
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      have := h (UInt64.ofNat j) (Nat.zero_le _) (by rw [toNat_small (by omega), toNat_small (by omega)]; exact hj)
      rw [key j hj] at this
      have hg : wc.terms.getD j (0, zero) = wc.terms[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [hg] at this
      exact this
    · intro h j _ hj
      rw [toNat_small (by omega)] at hj
      have hjj : j = UInt64.ofNat j.toNat := (UInt64.ofNat_toNat).symm
      rw [hjj, key j.toNat hj]
      exact h _ (getD_mem_terms wc _ hj)
  have c4 : decide (popGo (wcMaskGo WW (wcBase WW) 0 (wcTerms WW) 0) 0 64 0 ≤ 22) = decide (popcountNat wc.indexMask ≤ 22) := by
    apply decide_eq_decide.2
    rw [UInt64.le_iff_toNat_le, popcount_model, wcMask_model ms r pf claims wc b hr hn hidx]
    rfl
  simp only [c1, c2, c3, c4, Bool.true_and]

end wcSec

#assert_std_axioms limbsOf_getD chunk_getD wcWords_idx wcWords_w wcWords_v horner_limbs extW_eq etaPowGo_model
  eqIdxGo_model wcMleGo_model popGo_model popcount_model foldl_or_toNat wcTerms_model wcIdx_model wcWeight_model
  wcValue_model wcMle_model wcMask_model wcOk_model

end Dsig.Verifier.BinPcsCWcLoops
