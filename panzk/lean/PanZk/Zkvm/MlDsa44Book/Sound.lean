-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsa44Book.Rows
import PanZk.Zkvm.MlDsaBook.Sig

/-!
# Region 16 (`sig44Src`) and whole-book soundness of `MlDsa44Book`

Proves:
* `sig44_region`: `sig44Src` satisfies `sig44C`, extracting a decoded FIPS 204 ML-DSA-44
  signature `σ : DecSig44` satisfying `mldsa44Decoded pk mPrime σ` for `pk = arrBytes mem b 1312`
  and any formatted message `mPrime` whose padded SHAKE256 input (`tr ++ mPrime`) sits at
  `b + aMu44` in `nMu ∈ {1, 2}` rate blocks.
* `mldsa44Regions_satisfy`: every region in `mldsa44Srcs` (`1..16`) satisfies its contract
  in any host `SemBook` whose hash port satisfies `IsPerm` (reusing the 9 ML-DSA-65 region
  proofs verbatim and combining them with the 7 ML-DSA-44 region proofs).
-/

namespace PanZk.Zkvm.MlDsa44Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW w64 recAt readD_bwp)
open PanZk.Zkvm.MlDsaBook
open Dsig.Emit.MlDsa (q dBits tau Poly tab tab_getD ntt invNtt ntt_eq_imp
  nttUpTo_congr sumRange zModQ rejNttPoly shake256 shakePad readBits byteBit SibState sibStep)

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## Auxiliary bridges for ML-DSA-44 -/

private theorem rejNttPoly_lt_q44 {rho : List UInt8} {r s : Nat} {poly : Array Nat}
    (h : rejNttPoly rho r s = some poly) : ∀ j, j < 256 → poly.getD j 0 < q := by
  unfold rejNttPoly at h
  dsimp only at h
  split at h
  · rename_i hsz
    injection h with hEq; subst hEq
    have hget_lt : ∀ (a : Array Nat) (x j : Nat), j < a.size → (a.push x).getD j 0 = a.getD j 0 := by
      intro a x j hj
      simp [Array.getD, Array.getElem_push, hj, show j < a.size + 1 by omega]
    have hget_eq : ∀ (a : Array Nat) (x : Nat), (a.push x).getD a.size 0 = x := by
      intro a x
      simp [Array.getD]
    have hinv : ∀ (l : List Nat) (acc : Array Nat),
        (∀ j, j < acc.size → acc.getD j 0 < q) →
        ∀ j, j < (l.foldl (fun (acc : Array Nat) i =>
          let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
          if acc.size < 256 ∧ v < q then acc.push v else acc) acc).size →
        (l.foldl (fun (acc : Array Nat) i =>
          let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
          if acc.size < 256 ∧ v < q then acc.push v else acc) acc).getD j 0 < q := by
      intro l; induction l with
      | nil => intro acc hacc j hj; exact hacc j hj
      | cons i tl ih =>
        intro acc hacc
        apply ih
        intro j hj
        dsimp only at hj ⊢
        by_cases hcond : acc.size < 256 ∧
            readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23 < q
        · rw [ite_eq_left hcond] at hj ⊢
          rw [Array.size_push] at hj
          by_cases hlast : j < acc.size
          · rw [hget_lt _ _ _ hlast]; exact hacc j hlast
          · have heq : j = acc.size := by omega
            subst heq
            rw [hget_eq]; exact hcond.2
        · rw [ite_eq_right hcond] at hj ⊢
          exact hacc j hj
    intro j hj
    exact hinv (List.range 336) #[] (fun _ h => by simp at h) j (by rw [hsz]; exact hj)
  · cases h

private theorem readBits_lt_two_pow44 (bs : Array UInt8) (off : Nat) :
    ∀ width, readBits bs off width < 2 ^ width := by
  intro width
  induction width with
  | zero => simp [readBits, sumRange]
  | succ w ih =>
    unfold readBits at ih ⊢
    rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Nat.pow_succ]
    have hbit : (bs.getD ((off + w) / 8) 0).toNat >>> ((off + w) % 8) % 2 ≤ 1 := by omega
    rw [Nat.shiftLeft_eq]
    have hle : ((bs.getD ((off + w) / 8) 0).toNat >>> ((off + w) % 8) % 2) * 2 ^ w ≤ 1 * 2 ^ w :=
      Nat.mul_le_mul_right _ hbit
    omega

private theorem pkT1_44_lt_1024 (pk : List UInt8) (r j : Nat) : pkT1_44 pk r j < 1024 :=
  readBits_lt_two_pow44 pk.toArray _ 10

theorem unpack_pkT1_44 {mem : Heap} {b t : Word} {r : Nat} (hr : r < 4)
    (hu : unpackC mem (b + w64 (2 + 20 * r)) t [0#64, 4#64] 0#64) :
    ∀ j, j < 256 → polyVal mem t j = w64 (pkT1_44 (arrBytes mem b 1312) r j * 8192) := by
  have hall := hu (by decide)
  have h4N : ([0#64, 4#64].getD 1 0#64).toNat = 4 := rfl
  rw [h4N] at hall
  intro j hj
  unfold pkT1_44
  by_cases h128 : j < 128
  · have h1 := (hall (j / 32) (j % 32) (by omega) (Nat.mod_lt _ (by decide))).1
    simp only [List.getD_cons_zero, BitVec.getLsbD_zero, Bool.false_eq_true, ite_false, Nat.zero_add,
      show 32 * (j / 32) + j % 32 = j by omega] at h1
    rw [polyVal_lo mem t h128, h1]
    have hrb := readBits_arrBytes_eq_valN mem b 1312 (2 + 20 * r) (5 * (j / 32)) 5 (10 * (j % 32)) 10
      (by omega) (by omega)
    rw [show 64 * (2 * (2 + 20 * r) + 5 * (j / 32)) + 10 * (j % 32) = 8 * 32 + 10 * (256 * r + j) by omega] at hrb
    rw [hrb]
  · have hj' : j - 128 < 128 := by omega
    have h2 := (hall ((j - 128) / 32) ((j - 128) % 32) (by omega) (Nat.mod_lt _ (by decide))).2
    simp only [List.getD_cons_zero, BitVec.getLsbD_zero, Bool.false_eq_true, ite_false, Nat.zero_add,
      show 32 * ((j - 128) / 32) + (j - 128) % 32 = j - 128 by omega] at h2
    rw [show j = (j - 128) + 128 by omega, polyVal_hi mem t hj', h2]
    have hrb := readBits_arrBytes_eq_valN mem b 1312 (2 + 20 * r) (20 + 5 * ((j - 128) / 32)) 5
      (10 * ((j - 128) % 32)) 10 (by omega) (by omega)
    rw [show 64 * (2 * (2 + 20 * r) + (20 + 5 * ((j - 128) / 32))) + 10 * ((j - 128) % 32) =
      8 * 32 + 10 * (256 * r + ((j - 128) + 128)) by omega] at hrb
    rw [hrb]

private theorem zModQ_sub_q44 (v : Nat) :
    zModQ ((v : Int) - (q : Nat)) = v % q ∧
    ((8249424 ≤ v ∧ v < 8511411) ↔
      (-((gamma1_44 - beta44 : Nat) : Int) < (v : Int) - (q : Nat) ∧
       (v : Int) - (q : Nat) < ((gamma1_44 - beta44 : Nat) : Int))) := by
  constructor
  · unfold zModQ
    have hqPos : (0 : Int) < (q : Nat) := by unfold q; omega
    have hmod : ((v : Int) - (q : Nat)) % (q : Nat) = ((v % q : Nat) : Int) := by
      rw [show (v : Int) - (q : Nat) = (v : Int) + (-1) * (q : Nat) by omega, Int.add_mul_emod_self_right]
      exact Int.natCast_emod v q
    rw [hmod]; rfl
  · unfold q gamma1_44 beta44; omega

private theorem ntt_eq_of_mod_q44 (a b : Poly) (h : ∀ j, j < 256 → a.getD j 0 % q = b.getD j 0 % q)
    (j : Nat) (hj : j < 256) : (ntt a).getD j 0 = (ntt b).getD j 0 := by
  have h1 := nttUpTo_congr a b h 8 (Nat.le_refl 8) j hj
  have ha := Dsig.Emit.MlDsa.nttUpTo_lt a 8 j (by decide)
  have hb := Dsig.Emit.MlDsa.nttUpTo_lt b 8 j (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem hintWeight44_le_1024 (h : Nat → Nat → Bool) : hintWeight44 h ≤ 1024 := by
  have hrow : ∀ r, sumRange 256 (fun j => if h r j then 1 else 0) ≤ 256 := by
    intro r
    have hgen : ∀ n, sumRange n (fun j => if h r j then 1 else 0) ≤ n := by
      intro n; induction n with
      | zero => simp [sumRange]
      | succ n ih => rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ]; split <;> omega
    exact hgen 256
  unfold hintWeight44 kRows44
  have hgen : ∀ n, sumRange n (fun r => sumRange 256 fun j => if h r j then 1 else 0) ≤ 256 * n := by
    intro n; induction n with
    | zero => simp [sumRange]
    | succ n ih => rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ]; have := hrow n; omega
  exact hgen 4

private theorem sibStep_eq_sibStep44 (signs : Nat → Bool) (st : SibState) (b : Nat)
    (_hi : 217 ≤ st.i) :
    sibStep (fun idx => signs (idx - 10)) st b = sibStep44 signs st b := by
  unfold sibStep sibStep44
  split <;> first
    | rfl
    | (congr 1; apply Dsig.Emit.MlDsa.ByteBridge.tab_congr; intro x _
       rw [show st.i + tau - 256 - 10 = st.i + tau44 - 256 by unfold tau tau44; omega])

private theorem foldl_sibStep_eq_sibStep44 (signs : Nat → Bool) (bs : List UInt8) (st : SibState)
    (hi : 217 ≤ st.i) :
    bs.foldl (fun s b => sibStep (fun idx => signs (idx - 10)) s b.toNat) st =
    bs.foldl (fun s b => sibStep44 signs s b.toNat) st := by
  induction bs generalizing st with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldl_cons]
    rw [sibStep_eq_sibStep44 signs st b.toNat hi]
    apply ih
    unfold sibStep44
    split
    · show 217 ≤ st.i + 1; omega
    · exact hi

/-- Bridge `MlDsaBook.ballC` (reused verbatim!) at `from = 217` (`tau44 = 39`, `hot = 0x2000000`)
to `sampleInBall44`. -/
theorem ballC_to_sampleInBall44 {mem : Heap} {o₀ o₁ ret : Word} {ctilde : List UInt8}
    (hstream : ∀ k j, k < 2 → j < 136 →
      (shake256 ctilde (136 * 2)).getD (136 * k + j) 0 =
        wordByte (wd mem (if k = 0 then o₀ else o₁) (j / 8)) (j % 8))
    (hball : ballC mem 217#64 264#64
      (wd mem o₀ 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, 0x2000000#64] ++
        (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17)) ret) :
    MasksDisjoint (valN (recAt mem (mem ret).1).words) (valN (recAt mem (mem ret).2).words) ∧
    sampleInBall44 2 ctilde = some (maskPoly (valN (recAt mem (mem ret).1).words) (valN (recAt mem (mem ret).2).words)) := by
  let cs := wd mem o₀ 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, 0x2000000#64] ++
    (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17)
  have hcs0 : cs.getD 0 0#64 = wd mem o₀ 0 := rfl
  have hpos0 : (cs.drop 1).take 4 = [0#64, 0#64, 0#64, 0#64] := rfl
  have hneg0 : (cs.drop 5).take 4 = [0#64, 0#64, 0#64, 0#64] := rfl
  have hat0 : (cs.drop 9).take 4 = [0#64, 0#64, 0#64, 0x2000000#64] := rfl
  have hbuf0 : (cs.drop 13).take 33 = wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17 := by
    have hlen : (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17).length = 33 := by
      simp [wordsAt_length]
    change (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17).take 33 = _
    rw [← hlen, List.take_length]
  have hatBit : ∀ j, j < 256 → (valN [0#64, 0#64, 0#64, 0x2000000#64]).testBit j = decide (j = 217) := by
    intro j hj
    rw [valN_testBit]
    simp only [List.length_cons, List.length_nil, show j < 64 * 4 by omega, decide_true, Bool.true_and]
    have hdiv : j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 ∨ j / 64 = 3 := by omega
    rcases hdiv with h' | h' | h' | h'
    · simp [h', show j ≠ 217 by omega]
    · simp [h', show j ≠ 217 by omega]
    · simp [h', show j ≠ 217 by omega]
    · simp only [h', List.getD_cons_succ, List.getD_cons_zero]
      have h64 : j % 64 < 64 := Nat.mod_lt _ (by decide)
      have h25 : (0x2000000#64 : Word).getLsbD (j % 64) = decide (j % 64 = 25) := by
        revert h64; generalize j % 64 = r; intro hr; revert r; decide
      rw [h25]
      by_cases heq : j = 217 <;> simp [heq, show j % 64 = 25 ↔ j = 217 by omega]
  let signsFn : Nat → Bool := fun idx => byteBit (shake256 ctilde (136 * 2)) (idx - 10)
  have hsigns : ∀ k, k < 256 - 217 →
      signsFn (217 + tau - 256 + k) = (wd mem o₀ 0).toNat.testBit k := by
    intro k hk
    have hk39 : k < 39 := by omega
    dsimp only [signsFn]
    unfold byteBit
    rw [show 217 + tau - 256 + k - 10 = k by unfold tau; omega]
    have hbyte := hstream 0 (k / 8) (by decide) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, ite_true, show k / 8 / 8 = 0 by omega,
      show k / 8 % 8 = k / 8 by omega] at hbyte
    rw [hbyte, Dsig.Emit.MlDsa.ByteBridge.shiftRight_mod_two, wordByte_testBit,
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
      show 8 * (k / 8) + k % 8 = k by omega, BitVec.testBit_toNat]
    cases (wd mem o₀ 0).getLsbD k <;> decide
  have hzeroVal : valN [0#64, 0#64, 0#64, 0#64] = 0 := rfl
  have hlenS : (shake256 ctilde (136 * 2)).length = 272 := by
    unfold shake256 Dsig.Emit.MlDsa.shake
    rw [List.length_take, shakeSqueeze_length]; decide
  have hdrop : (shake256 ctilde (136 * 2)).drop 8 = bufBytes ((cs.drop 13).take 33) (264#64 : Word).toNat := by
    show (shake256 ctilde (136 * 2)).drop 8 = bufBytes ((cs.drop 13).take 33) 264
    rw [hbuf0]
    apply List.ext_getElem (by simp [hlenS, bufBytes])
    intro k hk1 hk2
    have hk264 : k < 264 := by simpa [bufBytes] using hk2
    simp only [List.getElem_drop, bufBytes, List.getElem_map, List.getElem_range]
    have hget : (shake256 ctilde (136 * 2))[8 + k]'(by omega) = (shake256 ctilde (136 * 2)).getD (8 + k) 0 := by
      simp [List.getD_eq_getElem?_getD, hlenS, show 8 + k < 272 by omega]
    rw [hget]
    apply uint8_eq_of_testBit
    intro b hb
    rw [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
      show (256 : Nat) = 2 ^ 8 by decide, valN_div_mod_testBit, decide_eq_true hb, Bool.true_and,
      valN_testBit, List.length_append, wordsAt_length, wordsAt_length,
      decide_eq_true (by omega), Bool.true_and]
    by_cases h128 : k < 128
    · have hst := hstream 0 (8 + k) (by decide) (by omega)
      have h00 : (if (0 : Nat) = 0 then o₀ else o₁) = o₀ := rfl
      rw [Nat.mul_zero, Nat.zero_add, h00] at hst
      rw [hst, wordByte_testBit, decide_eq_true hb, Bool.true_and,
        getD_append_l (by rw [wordsAt_length]; omega), wordsAt_getD _ _ _ _ _ (by omega)]
      have hcg : ∀ {w₁ w₂ : Word} {i₁ i₂ : Nat}, w₁ = w₂ → i₁ = i₂ → w₁.getLsbD i₁ = w₂.getLsbD i₂ :=
        fun hw hi => hw ▸ hi ▸ rfl
      exact hcg (congrArg (wd mem o₀) (by omega)) (by omega)
    · have hst := hstream 1 (k - 128) (by decide) (by omega)
      have h10 : (if (1 : Nat) = 0 then o₀ else o₁) = o₁ := rfl
      rw [show 136 * 1 + (k - 128) = 8 + k by omega, h10] at hst
      rw [hst, wordByte_testBit, decide_eq_true hb, Bool.true_and,
        getD_append_r (by rw [wordsAt_length]; omega), wordsAt_length,
        wordsAt_getD _ _ _ _ _ (by omega)]
      have hcg : ∀ {w₁ w₂ : Word} {i₁ i₂ : Nat}, w₁ = w₂ → i₁ = i₂ → w₁.getLsbD i₁ = w₂.getLsbD i₂ :=
        fun hw hi => hw ▸ hi ▸ rfl
      exact hcg (congrArg (wd mem o₁) (by omega)) (by omega)
  have hzeroPoly : maskPoly (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4)) = tab fun _ => 0 := by
    rw [hpos0, hneg0, hzeroVal]; unfold maskPoly
    apply Dsig.Emit.MlDsa.ByteBridge.tab_congr; intro j _; simp [Nat.zero_testBit]
  have h217 : (217#64 : Word).toNat = 217 := rfl
  have hres' := hball (by decide) (by decide) (by decide) (by decide)
    (by rw [hpos0, hneg0, hzeroVal]; intro j _ ⟨h, _⟩; simp [Nat.zero_testBit] at h)
    (by rw [hat0, h217]; exact hatBit)
    signsFn
    (by rw [hcs0, h217]; exact hsigns)
  dsimp only at hres'
  rw [← hdrop, hzeroPoly, h217, sibStepOf_49] at hres'
  have hfold := foldl_sibStep_eq_sibStep44 (byteBit (shake256 ctilde (136 * 2)))
    ((shake256 ctilde (136 * 2)).drop 8) ⟨217, tab fun _ => 0⟩ (Nat.le_refl 217)
  refine ⟨hres'.2.1, ?_⟩
  unfold sampleInBall44
  dsimp only
  have htau44 : 256 - tau44 = 217 := rfl
  rw [htau44, ← hfold, ite_eq_left hres'.1, hres'.2.2]

/-! ### Byte-padding lemmas for `sig44Prog` -/

private theorem pk44_pad_bytes (mem : Heap) (b : Word)
    (ht0 : wd mem b 164 = 0x1F#64)
    (htMid : ∀ k, 1 ≤ k → k < 5 → wd mem b (164 + k) = 0#64)
    (ht5 : wd mem b 169 = 0x8000000000000000#64) :
    ∀ i, i < 136 * 10 → (shakePad 136 (arrBytes mem b 1312)).getD i 0 = wordByte (wd mem b (i / 8)) (i % 8) := by
  have hpad : shakePad 136 (arrBytes mem b 1312) =
      arrBytes mem b 1312 ++ [0x1F] ++ List.replicate 46 0 ++ [0x80] := by
    unfold shakePad; rw [arrBytes_length]; rfl
  rw [hpad]
  intro i hi
  by_cases h1312 : i < 1312
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ h1312]
  · by_cases h1312eq : i = 1312
    · subst h1312eq
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_right (by simp [arrBytes_length])]
      simp [arrBytes_length, ht0, wordByte]
    · by_cases h1359 : i < 1359
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [arrBytes_length]; omega),
          List.getElem?_append_right (by simp [arrBytes_length]; omega)]
        simp only [List.length_append, arrBytes_length, List.length_singleton,
          List.getElem?_replicate, show i - (1312 + 1) < 46 by omega, ite_true, Option.getD_some]
        by_cases h164 : i / 8 = 164
        · rw [h164, ht0]
          have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
          rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
        · by_cases h169 : i / 8 = 169
          · rw [h169, ht5]
            have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
            rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
          · have hmid := htMid (i / 8 - 164) (by omega) (by omega)
            rw [show 164 + (i / 8 - 164) = i / 8 by omega] at hmid
            rw [hmid, wordByte_zero]
      · have hi1359 : i = 1359 := by omega
        subst hi1359
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [arrBytes_length])]
        simp [arrBytes_length, ht5, wordByte]

private theorem w1_44_pad_bytes (mem : Heap) (wBase : Word) (mu : List UInt8) (w1 : Nat → Nat → Nat)
    (hmuLen : mu.length = 64)
    (hmu : ∀ i, i < 64 → mu.getD i 0 = wordByte (wd mem wBase (i / 8)) (i % 8))
    (hw1 : ∀ r k, r < 4 → k < 192 →
      let grp := k / 3
      let rem := k % 3
      let a0 := w1 r (4 * grp)
      let a1 := w1 r (4 * grp + 1)
      let a2 := w1 r (4 * grp + 2)
      let a3 := w1 r (4 * grp + 3)
      wordByte (wd mem (wBase + 4#64 + w64 (12 * r)) (k / 8)) (k % 8) =
        if rem == 0 then UInt8.ofNat (a0 % 64 + 64 * (a1 % 4))
        else if rem == 1 then UInt8.ofNat ((a1 % 64) / 4 + 16 * (a2 % 16))
        else UInt8.ofNat ((a2 % 64) / 16 + 4 * (a3 % 64)))
    (ht0 : wd mem wBase 104 = 0x1F#64)
    (htMid : ∀ k, 1 ≤ k → k < 14 → wd mem wBase (104 + k) = 0#64)
    (ht14 : wd mem wBase 118 = 0x8000000000000000#64) :
    ∀ i, i < 136 * 7 →
      (shakePad 136 (mu ++ w1Encode44 w1)).getD i 0 = wordByte (wd mem wBase (i / 8)) (i % 8) := by
  have hw1Len : (w1Encode44 w1).length = 768 := by simp [w1Encode44, kRows44]
  have hpad : shakePad 136 (mu ++ w1Encode44 w1) =
      mu ++ w1Encode44 w1 ++ [0x1F] ++ List.replicate 118 0 ++ [0x80] := by
    unfold shakePad; rw [List.length_append, hmuLen, hw1Len]; rfl
  rw [hpad]
  intro i hi
  by_cases h64 : i < 64
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
      List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
      List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hmu i h64]
  · by_cases h832 : i < 832
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
        List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
        List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
        List.getElem?_append_right (by omega), hmuLen]
      simp only [w1Encode44, kRows44, List.getElem?_map, List.getElem?_range (by omega : i - 64 < 4 * 192),
        Option.map_some, Option.getD_some]
      have hw := hw1 ((i - 64) / 192) ((i - 64) % 192) (by omega) (Nat.mod_lt _ (by decide))
      have hptr : wd mem (wBase + 4#64 + w64 (12 * ((i - 64) / 192))) ((i - 64) % 192 / 8) = wd mem wBase (i / 8) := by
        rw [show (4#64 : Word) = w64 4 from rfl, BitVec.add_assoc, ← w64_add, wd_shift]
        congr 1; omega
      rw [hptr, show (i - 64) % 192 % 8 = i % 8 by omega] at hw
      exact hw.symm
    · by_cases h832eq : i = 832
      · subst h832eq
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hmuLen, hw1Len]),
          List.getElem?_append_left (by simp [hmuLen, hw1Len]),
          List.getElem?_append_right (by simp [hmuLen, hw1Len])]
        simp [hmuLen, hw1Len, ht0, wordByte]
      · by_cases h951 : i < 951
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
            List.getElem?_append_right (by simp [hmuLen, hw1Len]; omega)]
          simp only [List.length_append, hmuLen, hw1Len, List.length_singleton,
            List.getElem?_replicate, show i - (64 + 768 + 1) < 118 by omega, ite_true, Option.getD_some]
          by_cases h104 : i / 8 = 104
          · rw [h104, ht0]
            have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
            rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
          · by_cases h118 : i / 8 = 118
            · rw [h118, ht14]
              have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
              rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
            · have hmid := htMid (i / 8 - 104) (by omega) (by omega)
              rw [show 104 + (i / 8 - 104) = i / 8 by omega] at hmid
              rw [hmid, wordByte_zero]
        · have hi951 : i = 951 := by omega
          subst hi951
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hmuLen, hw1Len])]
          simp [hmuLen, hw1Len, ht14, wordByte]

private theorem ct44_pad_bytes (mem : Heap) (hBase : Word) :
    let st : Nat → Word := fun j =>
      if j < 4 then wd mem hBase j
      else if j = 4 then 0x1F#64
      else if j = 16 then 0x8000000000000000#64
      else 0#64
    ∀ i, i < 200 → (if i < 136 then (shakePad 136 (arrBytes mem hBase 32)).getD i 0 else 0) =
      wordByte (st (i / 8)) (i % 8) := by
  intro st i hi
  have hpad : shakePad 136 (arrBytes mem hBase 32) =
      arrBytes mem hBase 32 ++ [0x1F] ++ List.replicate 102 0 ++ [0x80] := by
    unfold shakePad; rw [arrBytes_length]; rfl
  by_cases h32 : i < 32
  · simp only [show i < 136 by omega, ite_true, st, show i / 8 < 4 by omega]
    rw [hpad, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ h32]
  · by_cases h32eq : i = 32
    · subst h32eq
      simp only [show 32 < 136 by decide, ite_true, st, show ¬ (32 / 8 < 4) by decide,
        show 32 / 8 = 4 by decide, ite_false]
      rw [hpad, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_right (by simp [arrBytes_length])]
      simp [arrBytes_length, wordByte]
    · by_cases h135 : i < 135
      · simp only [show i < 136 by omega, ite_true, st, show ¬ (i / 8 < 4) by omega, ite_false]
        rw [hpad, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [arrBytes_length]; omega),
          List.getElem?_append_right (by simp [arrBytes_length]; omega)]
        simp only [List.length_append, arrBytes_length, List.length_singleton,
          List.getElem?_replicate, show i - (32 + 1) < 102 by omega, ite_true, Option.getD_some]
        by_cases h4 : i / 8 = 4
        · simp only [h4, ite_true]
          have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
          rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
        · by_cases h16 : i / 8 = 16
          · simp only [h16, ite_true]
            have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
            rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
          · simp only [h4, h16, ite_false, wordByte_zero]
      · by_cases h135eq : i = 135
        · subst h135eq
          simp only [show 135 < 136 by decide, ite_true, st, show ¬ (135 / 8 < 4) by decide,
            show 135 / 8 ≠ 4 by decide, show 135 / 8 = 16 by decide, ite_false]
          rw [hpad, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [arrBytes_length])]
          simp [arrBytes_length, wordByte]
        · simp only [show ¬ (i < 136) by omega, st, show ¬ (i / 8 < 4) by omega,
            show i / 8 ≠ 4 by omega, show i / 8 ≠ 16 by omega, ite_false, wordByte_zero]

private theorem mappedWires44 (V : Nat → Word) (ws : List (W .u64)) :
    List.map (fun w => V w.id) ws = vs V ws := rfl

private theorem asW64_44 (n : Nat) : BitVec.ofNat 64 n = w64 n := rfl

private theorem mapRangePoly_getD44 (f : Nat → Poly) {i n : Nat} (hi : i < n) :
    ((Array.range n).map f).getD i #[] = f i := by
  simp [Array.getD, hi]

/-- Decoded ML-DSA-44 signature extracted from arena at `b`. -/
def signatureAt44 (mem : Heap) (b : Word) : DecSig44 where
  ctilde := arrBytes mem (b + w64 aHash44) 32
  z := fun s j => ((polyVal mem (b + w64 aPoly44 + w64 (1152 * s)) j).toNat : Int) - (q : Nat)
  h := fun r j => (polyVal mem (b + w64 aHints44 + w64 (128 * r)) j).getLsbD 0

/-- The computed challenge bytes, checked by the SHAKE and row regions. -/
def computed44 (mem : Heap) (b : Word) : List UInt8 :=
  arrBytes mem (b + w64 (aOut44 + 198)) 32

/-- Region 16 contract (`sig44C`):
when `RootsOk mem roots` holds, `nMu = cs.getD 0 0#64 ∈ {1, 2}`, and for any message `mPrime`
whose padded SHAKE256 input `shakePad 136 (shake256 pk 64 ++ mPrime)` sits at `b + aMu44`
in `nMu` rate blocks, `mldsa44Decoded pk mPrime (signatureAt44 mem b)` holds for
`pk = arrBytes mem b 1312`. -/
def sig44Result (strict : Bool) : RegionContract := fun mem b roots cs _ =>
  RootsOk mem roots →
    let nMu := (cs.getD 0 0#64).toNat
    let pk := arrBytes mem b 1312
    (nMu = 1 ∨ nMu = 2) ∧
    (∀ i, i < 64 → (shake256 pk 64).getD i 0 = wordByte (wd mem (b + w64 aMu44) (i / 8)) (i % 8)) ∧
    ∀ mPrime : List UInt8,
      (64 + mPrime.length) / 136 + 1 = nMu →
      (∀ i, i < 136 * nMu →
        (shakePad 136 (shake256 pk 64 ++ mPrime)).getD i 0 =
          wordByte (wd mem (b + w64 aMu44) (i / 8)) (i % 8)) →
      if strict then mldsa44Decoded pk mPrime (signatureAt44 mem b)
      else (mldsa44Decoded pk mPrime (signatureAt44 mem b) ↔ computed44 mem b = (signatureAt44 mem b).ctilde)

/-- As in the original signature contract, the caller need not know
the return word. All of the evidence is in the authenticated cells. -/
def sig44C : RegionContract := fun mem b roots cs _ => sig44Result true mem b roots cs 0#64

private theorem compare_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (strict : Bool) (xs ys : List (W .u64)) (hx : Below xs n) (hy : Below ys n) :
    SemBWP mem sponge CallOk V g true n es (if strict then sameL xs ys else pure ())
      (fun _ n' _ => n ≤ n' ∧ (strict = true → ∀ i, i < xs.length → i < ys.length →
        (vs V xs).getD i 0#64 = (vs V ys).getD i 0#64)) := by
  cases strict with
  | false => exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simp⟩
  | true =>
    refine (bwp_sameL rfl xs ys hx hy).weaken ?_
    exact fun _ _ _ _ h => ⟨h.1, fun _ => h.2⟩

set_option maxHeartbeats 7200000 in
theorem sig44_region_for (strict : Bool) {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₄ : K 4 = ntts44C) (h₆ : K 6 = chalC) (h₉ : K 9 = expand44C)
    (h₁₂ : K 12 = ballC) (h₁₄ : K 14 = row44C) (h₁₆ : K 16 = sig44Result strict) :
    RegionSatisfiesContract book sponge K (sig44SrcFor strict) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₆]
  unfold sig44ProgFor
  mstep b hb; mstep roots hroots; mstep nMu hnMu
  mstep zero h0; mstep one h1; mstep two h2; mstep yes hyes; mstep pad hpad; mstep stop hstop; mstep ks hks
  mstep is1 his1; mstep is2 his2; mstep muOk hmuOk
  refine (SemBWP.of_semWP (wp_requireW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hreqMu⟩
  -- 1. Key hash tr = SHAKE256(pk, 64)
  refine (bwp_cellsW (by widx) 3 (aKey44 + 82) (Nat.le_refl _)).step ?_
  intro tail _ _ _ ⟨_, btail, ltail, htail⟩
  refine (bwp_sameL rfl tail [pad, zero, zero, zero, zero, stop] btail (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameTail⟩
  mstep o₀ ho₀; mstep c10 hc10
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS0, _⟩
  refine (bwp_cellsW (by widx) 4 (aOut44 + 99) (Nat.le_refl _)).step ?_
  intro tr _ _ _ ⟨_, btr, ltr, htr⟩
  refine (bwp_cellsW (by widx) 4 aMu44 (Nat.le_refl _)).step ?_
  intro trIn _ _ _ ⟨_, btrIn, ltrIn, htrIn⟩
  refine (bwp_sameL rfl trIn tr btrIn (Below.mono' btr (by omega))).step ?_
  intro _ _ _ _ ⟨_, hsameTr⟩
  -- 2. mu = SHAKE256(tr || M', 64) over nMu blocks
  mstep muBuf hmuBuf; mstep o₁ ho₁
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS1, _⟩
  mstep c110 hc110; mstep c121 hc121; mstep muOff hmuOff; mstep muAt hmuAt
  refine (bwp_cellsW (by widx) 4 0 (Nat.le_refl _)).step ?_
  intro mu _ _ _ ⟨_, bmu, lmu, hmu⟩
  refine (bwp_cellsW (by widx) 4 aW1_44 (Nat.le_refl _)).step ?_
  intro mu' _ _ _ ⟨_, bmu', lmu', hmu'⟩
  refine (bwp_sameL rfl mu mu' (Below.mono' bmu (by omega)) bmu').step ?_
  intro _ _ _ _ ⟨_, hsameMu⟩
  -- 3. c_tilde = SHAKE256(mu || w1Encode44(w1), 32)
  refine (bwp_cellsW (by widx) 8 (aW1_44 + 52) (Nat.le_refl _)).step ?_
  intro tail' _ _ _ ⟨_, btail', ltail', htail'⟩
  refine (bwp_sameL rfl (tail'.take 15) (pad :: (List.replicate 13 zero ++ [stop]))
    (fun w hw => btail' w (List.mem_of_mem_take hw))
    (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨_, rfl⟩ | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameTail'⟩
  mstep wPtr hwPtr; mstep o₂ ho₂; mstep c7 hc7
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS2, _⟩
  refine (bwp_cellsW (by widx) 2 (aOut44 + 198) (Nat.le_refl _)).step ?_
  intro hW _ _ _ ⟨_, bhW, lhW, hhW⟩
  refine (bwp_cellsW (by widx) 2 aHash44 (Nat.le_refl _)).step ?_
  intro ct _ _ _ ⟨_, bct, lct, hct⟩
  refine (compare_bwp strict hW ct (Below.mono' bhW (by omega)) bct).step ?_
  intro _ _ _ _ ⟨_, hsameCt⟩
  -- 4. SampleInBall44 & chal
  mstep o₃ ho₃
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((((hw | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le (bct w hw) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS3, _⟩
  refine (bwp_cellsW (by widx) 9 (aOut44 + 209) (Nat.le_refl _)).step ?_
  intro s₀ _ _ _ ⟨_, bs₀, ls₀, hs₀⟩
  refine (bwp_cellsW (by widx) 9 (aOut44 + 220) (Nat.le_refl _)).step ?_
  intro s₁ _ _ _ ⟨_, bs₁, ls₁, hs₁⟩
  mstep from_ hfrom; mstep bytes hbytes; mstep hot hhot; mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((hw | ⟨_, rfl⟩) | rfl | rfl | rfl | rfl) | (hw | hw))
    · exact Nat.lt_of_lt_of_le (bs₀ w (List.mem_of_mem_take hw)) (by omega)
    · widx
    · widx
    · widx
    · widx
    · widx
    · exact Nat.lt_of_lt_of_le (bs₀ w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) (by omega)
    · exact Nat.lt_of_lt_of_le (bs₁ w (List.mem_of_mem_take hw)) (by omega))).step ?_
  intro e _ _ _ ⟨_, be, hcallBall, _⟩
  mstep e' he'
  refine (readD_bwp (by widx)).step ?_
  intro pos _ _ _ ⟨_, bpos, hpos⟩
  refine (readD_bwp (by widx)).step ?_
  intro neg _ _ _ ⟨_, bneg, hneg⟩
  mstep cPtr hcPtr; mstep m128 hm128; mstep kc hkc
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hp := bpos; have hn := bneg
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le hp.a (by omega)
    · exact Nat.lt_of_lt_of_le hp.b (by omega)
    · exact Nat.lt_of_lt_of_le hp.c (by omega)
    · exact Nat.lt_of_lt_of_le hp.d (by omega)
    · exact Nat.lt_of_lt_of_le hn.a (by omega)
    · exact Nat.lt_of_lt_of_le hn.b (by omega)
    · exact Nat.lt_of_lt_of_le hn.c (by omega)
    · exact Nat.lt_of_lt_of_le hn.d (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcallChal, _⟩
  -- 5. ExpandA44, 13 NTTs, 4 rows, hint weight < 81
  refine (bwp_cellsW (by widx) 2 aKey44 (Nat.le_refl _)).step ?_
  intro rho _ _ _ ⟨_, brho, lrho, hrho⟩
  mstep o₄ ho₄; mstep aPtr haPtr; mstep c16 hc16; mstep ke hke
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (brho w hw) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallExp, _⟩
  mstep pPtr hpPtrEq; mstep c13 hc13; mstep kn hkn
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallNtts, _⟩
  mstep kPtr hkPtr; mstep tPtr htPtr; mstep hpPtr hhpPtr; mstep gPtr hgPtr
  mstep w'Ptr hw'Ptr; mstep zhPtr hzhPtr; mstep four hfour; mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro nHints _ _ _ ⟨_, bnHints, hcallRow, _⟩
  mstep most hmost
  refine (SemBWP.of_semWP (wp_requireLtW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hltHints⟩
  refine .pure fun _ _ _ => ?_
  intro hRoots
  have eb : V b.id = a0 := hb.trans e0
  have eroots : V roots.id = a1 := hroots.trans e1
  have enMu : V nMu.id = cs.getD 0 0#64 := hnMu.trans (hvc 0 (by decide))
  have hreqMuT := hreqMu rfl
  have hnMu12 : cs.getD 0 0#64 = 1#64 ∨ cs.getD 0 0#64 = 2#64 := by
    rw [hmuOk, BitVec.getLsbD_or, his1, his2, enMu, h1, h2, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at hreqMuT
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hreqMuT
    exact hreqMuT
  have hnMuNat : (cs.getD 0 0#64).toNat = 1 ∨ (cs.getD 0 0#64).toNat = 2 := by
    rcases hnMu12 with h' | h'
    · left; rw [h']; rfl
    · right; rw [h']; rfl
  let pk : List UInt8 := arrBytes mem a0 1312
  let ctilde : List UInt8 := arrBytes mem (a0 + w64 aHash44) 32
  let z : Nat → Nat → Int := (signatureAt44 mem a0).z
  let h : Nat → Nat → Bool := (signatureAt44 mem a0).h
  -- 1. tr = shake256 pk 64
  have htrRun : SpongeRuns mem 10 (fun _ => 0#64) a0 false true (a0 + w64 aOut44) := by
    have hcs0 := hcallS0 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, eb, hc10] at hcs0
    dsimp only at hcs0
    have hrun := hcs0 (by decide)
    have hlist : vs V (List.replicate 25 zero ++ [zero, yes, o₀]) =
        List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut44] := by
      simp [vs, h0, hyes, ho₀, eb, w64]
    simp only [mappedWires44, hlist] at hrun
    have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut44]).getD 25 0#64 = 0#64 := rfl
    have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut44]).getD 26 0#64 = 0xFFFFFFFFFFFFFFFF#64 := rfl
    have h27 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut44]).getD 27 0#64 = a0 + w64 aOut44 := rfl
    rw [h25, h26, h27] at hrun
    obtain ⟨st, hst0, hstk⟩ := hrun
    refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
    dsimp only
    rw [getD_append_l (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; rfl
  have hpkTail : wd mem a0 164 = 0x1F#64 ∧
      (∀ k, 1 ≤ k → k < 5 → wd mem a0 (164 + k) = 0#64) ∧
      wd mem a0 169 = 0x8000000000000000#64 := by
    have hget : ∀ idx, idx < 6 → wd mem a0 (164 + idx) =
        (vs V [pad, zero, zero, zero, zero, stop]).getD idx 0#64 := fun idx hidx => by
      have hs := hsameTail idx (by rw [ltail]; omega) (by simp; omega)
      rw [htail idx (by omega), eb] at hs
      simpa only [ite_true, aKey44, Nat.zero_add, show 2 * 82 + idx = 164 + idx by omega] using hs
    have hlist : vs V [pad, zero, zero, zero, zero, stop] =
        [0x1F#64, 0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64] := by
      simp [vs, hpad, h0, hstop]
    refine ⟨by rw [hget 0 (by decide), hlist]; rfl, fun k hk1 hk5 => ?_,
      by rw [hget 5 (by decide), hlist]; rfl⟩
    rw [hget k (by omega), hlist]
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have htrEq : shake256 pk 64 = arrBytes mem (a0 + w64 (aOut44 + 99)) 64 := by
    have hres := (spongeRuns_shake256_absorb (by decide) htrRun pk (by simp [pk, arrBytes_length])
      (pk44_pad_bytes mem a0 hpkTail.1 hpkTail.2.1 hpkTail.2.2)).2 64 (by decide)
    rw [BitVec.add_assoc, ← w64_add] at hres
    exact hres
  have htrAtMu : ∀ i, i < 64 → (shake256 pk 64).getD i 0 = wordByte (wd mem (a0 + w64 aMu44) (i / 8)) (i % 8) := by
    intro i hi
    rw [htrEq, arrBytes_getD _ _ _ _ hi]
    have hs := hsameTr (i / 8) (by rw [ltrIn]; omega) (by rw [ltr]; omega)
    rw [htrIn (i / 8) (by omega), htr (i / 8) (by omega), eb] at hs
    simp only [ite_true, wd_shift] at hs ⊢
    rw [hs]
  refine ⟨hnMuNat, htrAtMu, ?_⟩
  intro mPrime hMuBlocks hMuPad
  -- 2. mu = shake256 (shake256 pk 64 ++ mPrime) 64
  have htrLen : (shake256 pk 64).length = 64 := by
    unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, shakeSqueeze_length]; decide
  have hmuRun : SpongeRuns mem (cs.getD 0 0#64).toNat (fun _ => 0#64) (a0 + w64 aMu44) false true (a0 + w64 (aOut44 + 110)) := by
    have hcs1 := hcallS1 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hmuBuf, eb, enMu] at hcs1
    dsimp only at hcs1
    have hne : cs.getD 0 0#64 ≠ 0#64 := by
      rcases hnMu12 with h' | h'
      · rw [h']; decide
      · rw [h']; decide
    have hrun := hcs1 hne
    have hlist : vs V (List.replicate 25 zero ++ [zero, yes, o₁]) =
        List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 110)] := by
      simp [vs, h0, hyes, ho₁, eb, w64]
    simp only [mappedWires44, hlist] at hrun
    have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 110)]).getD 25 0#64 = 0#64 := rfl
    have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 110)]).getD 26 0#64 = 0xFFFFFFFFFFFFFFFF#64 := rfl
    have h27 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 110)]).getD 27 0#64 = a0 + w64 (aOut44 + 110) := rfl
    rw [h25, h26, h27] at hrun
    obtain ⟨st, hst0, hstk⟩ := hrun
    refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
    dsimp only
    rw [getD_append_l (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; rfl
  let muOutAddr := a0 + w64 (aOut44 + 110 + 11 * ((cs.getD 0 0#64).toNat - 1))
  have hmuAtEq : V muAt.id = muOutAddr := by
    rw [hmuAt, eb, hmuOff, his2, enMu, h2, hc110, hc121, maskOf_getLsbD_zero]
    rcases hnMu12 with h1' | h2'
    · simp only [h1', show (1#64 : Word) ≠ 2#64 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
        muOutAddr, show (1#64 : Word).toNat = 1 from rfl]; rfl
    · simp only [h2', decide_true, ↓reduceIte, muOutAddr, show (2#64 : Word).toNat = 2 from rfl]; rfl
  have hmuEq : shake256 (shake256 pk 64 ++ mPrime) 64 = arrBytes mem muOutAddr 64 := by
    have hres := (spongeRuns_shake256_absorb (by rcases hnMuNat with h1' | h2' <;> omega)
      hmuRun (shake256 pk 64 ++ mPrime) (by rw [List.length_append, htrLen]; exact hMuBlocks) hMuPad).2 64 (by decide)
    rw [BitVec.add_assoc, ← w64_add] at hres
    exact hres
  -- 3. SampleInBall44 & challenge polynomial c
  have hs3Stream : ∀ k j, k < 2 → j < 136 →
      (shake256 ctilde (136 * 2)).getD (136 * k + j) 0 =
        wordByte (wd mem (if k = 0 then a0 + w64 (aOut44 + 209) else a0 + w64 (aOut44 + 220)) (j / 8)) (j % 8) := by
    have hcs3 := hcallS3 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, h0, h2] at hcs3
    dsimp only at hcs3
    have hrun := hcs3 (by decide)
    have hlct : (vs V ct).length = 4 := by rw [vs_length, lct]
    have hctWords : ∀ j, j < 4 → (vs V ct).getD j 0#64 = wd mem (a0 + w64 aHash44) j := fun j hj => by
      rw [hct j hj, eb, wd_shift]; rfl
    let stCt : Nat → Word := fun j =>
      if j < 4 then wd mem (a0 + w64 aHash44) j
      else if j = 4 then 0x1F#64
      else if j = 16 then 0x8000000000000000#64
      else 0#64
    have htailList : vs V ([pad] ++ List.replicate 11 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₃]) =
        [0x1F#64] ++ List.replicate 11 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut44 + 209)] := by
      simp [vs, hpad, h0, hstop, ho₃, eb, w64]
    have hcs3List : vs V (ct ++ [pad] ++ List.replicate 11 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₃]) =
        vs V ct ++ ([0x1F#64] ++ List.replicate 11 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut44 + 209)]) := by
      rw [← htailList]; simp only [vs_append, List.append_assoc]
    simp only [mappedWires44, hcs3List] at hrun
    have h25 : (vs V ct ++ ([0x1F#64] ++ List.replicate 11 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut44 + 209)])).getD 25 0#64 = 0#64 := by
      rw [getD_append_r (by omega), hlct]; rfl
    have h26 : (vs V ct ++ ([0x1F#64] ++ List.replicate 11 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut44 + 209)])).getD 26 0#64 = 0#64 := by
      rw [getD_append_r (by omega), hlct]; rfl
    have h27 : (vs V ct ++ ([0x1F#64] ++ List.replicate 11 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut44 + 209)])).getD 27 0#64 = a0 + w64 (aOut44 + 209) := by
      rw [getD_append_r (by omega), hlct]; rfl
    rw [h25, h26, h27] at hrun
    have hrun' : SpongeRuns mem 2 stCt 0#64 false false (a0 + w64 (aOut44 + 209)) := by
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      dsimp only
      by_cases hi4 : i < 4
      · rw [getD_append_l (by omega), hctWords i hi4]; simp [stCt, hi4]
      · rw [getD_append_r (by omega), hlct]
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
               i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hsq := spongeRuns_oneBlock_squeeze (.inl rfl) hrun' ctilde (by simp [ctilde, arrBytes_length])
      (ct44_pad_bytes mem (a0 + w64 aHash44))
    intro k j hk hj
    have h1' := hsq k j hk hj
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa [shake256, w64] using h1'
    · rw [BitVec.add_assoc, ← w64_add] at h1'
      simpa only [shake256, show (1 : Nat) ≠ 0 by decide, ite_false, show aOut44 + 209 + 11 * 1 = aOut44 + 220 from rfl] using h1'
  have hBallRes : MasksDisjoint (valN (recAt mem (mem (V e.id)).1).words) (valN (recAt mem (mem (V e.id)).2).words) ∧
      sampleInBall44 2 ctilde = some (maskPoly (valN (recAt mem (mem (V e.id)).1).words) (valN (recAt mem (mem (V e.id)).2).words)) := by
    have hcb := hcallBall rfl rfl
    have hr12 : (cBall).toNat = 12 := rfl
    rw [hkb, hr12, h₁₂, hfrom, hbytes] at hcb
    dsimp only at hcb
    have hs0_0 : vs V (s₀.take 1) = [wd mem (a0 + w64 (aOut44 + 209)) 0] := by
      apply list_eq_of_getD (by simp [vs_length, ls₀])
      intro i hi; have hi0 : i = 0 := by simp [vs_length, ls₀] at hi; omega
      subst hi0
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
        ← List.getD_eq_getElem?_getD, hs₀ 0 (by decide), eb, wd_shift]; rfl
    have hs0_tail : vs V ((s₀.drop 1).take 16) = wordsAt mem (a0 + w64 (aOut44 + 209)) 1 16 := by
      apply list_eq_of_getD (by simp [vs_length, ls₀, wordsAt_length])
      intro i hi; have hi16 : i < 16 := by simp [vs_length, ls₀] at hi; omega
      rw [vs_take, vs_drop, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi16, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, hs₀ (1 + i) (by omega), eb, wordsAt_getD _ _ _ _ _ hi16, wd_shift]; rfl
    have hs1_head : vs V (s₁.take 17) = wordsAt mem (a0 + w64 (aOut44 + 220)) 0 17 := by
      apply list_eq_of_getD (by simp [vs_length, ls₁, wordsAt_length])
      intro i hi; have hi17 : i < 17 := by simp [vs_length, ls₁] at hi; omega
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi17,
        ← List.getD_eq_getElem?_getD, hs₁ i (by omega), eb, wordsAt_getD _ _ _ _ _ hi17, wd_shift, Nat.zero_add]; rfl
    have hcsB : vs V (s₀.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hot] ++ ((s₀.drop 1).take 16 ++ s₁.take 17)) =
        wd mem (a0 + w64 (aOut44 + 209)) 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, 0x2000000#64] ++
          (wordsAt mem (a0 + w64 (aOut44 + 209)) 1 16 ++ wordsAt mem (a0 + w64 (aOut44 + 220)) 0 17) := by
      simp only [vs_append, hs0_0, hs0_tail, hs1_head]
      simp only [vs, List.map_replicate, List.map_cons, List.map_nil, h0, hhot]
      rfl
    simp only [mappedWires44, hcsB] at hcb
    exact ballC_to_sampleInBall44 hs3Stream hcb
  let cPoly : Poly := maskPoly (valN (recAt mem (mem (V e.id)).1).words) (valN (recAt mem (mem (V e.id)).2).words)
  have hcPolyEq : ∀ j, j < 256 → (polyVal mem (a0 + w64 (aPoly44 + 4608)) j).toNat = cPoly.getD j 0 := by
    have hcc := hcallChal rfl rfl
    have hr6 : (cChal).toNat = 6 := rfl
    rw [hkc, hr6, h₆, hcPtr, eb, hm128] at hcc
    simp only [mappedWires44, vs_append] at hcc
    have hpW : vs V pos.wires = (recAt mem (mem (V e.id)).1).words := by
      have hp1 := hpos rfl; dsimp only [W.toConsPtr] at he'; rw [he'.1] at hp1; rw [← hp1]; rfl
    have hnW : vs V neg.wires = (recAt mem (mem (V e.id)).2).words := by
      have hn1 := hneg rfl; dsimp only [W.toConsPtr] at he'; rw [he'.2] at hn1; rw [← hn1]; rfl
    rw [hpW, hnW] at hcc
    have hcp := chalC_poly (by simp [Dg.words]) (by simp [Dg.words]) hcc
    intro j hj
    rw [show a0 + w64 (aPoly44 + 4608) = a0 + BitVec.ofNat 64 (aPoly44 + 4608) from rfl, hcp j hj]
    simp only [cPoly, maskPoly, tab_getD _ hj, signWord]
    cases (valN (recAt mem (mem (V e.id)).1).words).testBit j <;>
      cases (valN (recAt mem (mem (V e.id)).2).words).testBit j <;> decide
  -- 4. ExpandA44(pk.take 32) = some aHat
  have hExpRes : ∃ aHat, expandA44 (pk.take 32) = some aHat ∧
      ∀ r s j, r < kRows44 → s < lCols44 → j < 256 →
        (polyVal mem (a0 + w64 aMatrix44 + w64 (128 * (4 * r + s))) j).toNat = aHat r s j := by
    have hce := hcallExp rfl rfl
    have hr9 : (cExpand).toNat = 9 := rfl
    rw [hke, hr9, h₉, ho₄, haPtr, eb] at hce
    dsimp only at hce
    have hrhoL : vs V (rho ++ [zero, zero, c16]) =
        [wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3, 0#64, 0#64, 16#64] := by
      rw [vs_append]
      have hrho4 : vs V rho = [wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3] := by
        apply list_eq_of_getD (by simp [vs_length, lrho])
        intro i hi; have hi4 : i < 4 := by simp [vs_length, lrho] at hi; omega
        rw [hrho i hi4, eb]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [hrho4]; simp [vs, h0, hc16]
    simp only [mappedWires44, hrhoL] at hce
    have htake32 : pk.take 32 = arrBytes mem a0 32 := by
      unfold pk arrBytes; apply List.ext_getElem (by simp); intro i _ _; simp
    rw [htake32]
    have hce' := hce (by simp) (by simp) (by simp)
    have hrhoBytes : (List.range 32).map (fun i => wordByte ([wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3, 0#64, 0#64, 16#64].getD (i / 8) 0#64) (i % 8)) =
        arrBytes mem a0 32 := by
      unfold arrBytes; apply List.map_congr_left; intro i hi
      have hi32 : i < 32 := List.mem_range.1 hi
      have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
      rcases this with h' | h' | h' | h' <;> simp [h']
    have h16 : ∀ k, k < 16 → ∃ poly, rejNttPoly (arrBytes mem a0 32) (k / 4) (k % 4) = some poly ∧
        ∀ j, j < 256 → (polyVal mem (a0 + w64 aMatrix44 + w64 (128 * k)) j).toNat = poly.getD j 0 := by
      intro k hk
      have hres := hce' k hk
      simp only [List.getD_cons_zero, List.getD_cons_succ, show (0#64 : Word).toNat = 0 from rfl,
        Nat.mul_zero, Nat.zero_add, hrhoBytes] at hres
      exact hres
    unfold expandA44 kRows44 lCols44
    have hallSome : ((List.range 16).map fun n => rejNttPoly (arrBytes mem a0 32) (n / 4) (n % 4)).all Option.isSome = true := by
      rw [List.all_eq_true]; intro opt hopt
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hopt
      obtain ⟨poly, hpoly, _⟩ := h16 k (List.mem_range.1 hk)
      rw [hpoly]; rfl
    rw [ite_eq_left hallSome]
    refine ⟨_, rfl, ?_⟩
    intro r s j hr hs hj
    obtain ⟨poly, hpoly, hval⟩ := h16 (4 * r + s) (by omega)
    rw [show (4 * r + s) / 4 = r by omega, show (4 * r + s) % 4 = s by omega] at hpoly
    rw [hval j hj]
    have hidx : r * 4 + s < 16 := by omega
    have hget : (((List.range 16).map fun n => rejNttPoly (arrBytes mem a0 32) (n / 4) (n % 4)).map fun p => p.getD #[]).toArray.getD (r * 4 + s) #[] = poly := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_map, List.getElem?_range hidx]
      simp only [Option.map_some, Option.getD_some,
        show (r * 4 + s) / 4 = r by omega, show (r * 4 + s) % 4 = s by omega, hpoly]
    rw [hget]
  obtain ⟨aHat, hExpandA, haHatEq⟩ := hExpRes
  have haHatLt : ∀ r s j, r < 4 → s < 4 → j < 256 → aHat r s j < q := by
    intro r s j hr hs hj
    unfold expandA44 kRows44 lCols44 at hExpandA
    dsimp only at hExpandA
    split at hExpandA
    · rename_i hall
      injection hExpandA with hEq; subst hEq
      have hmem : rejNttPoly (pk.take 32) r s ∈
          (List.range 16).map fun n => rejNttPoly (pk.take 32) (n / 4) (n % 4) := by
        rw [List.mem_map]; exact ⟨r * 4 + s, List.mem_range.2 (by omega), by
          rw [show (r * 4 + s) / 4 = r by omega, show (r * 4 + s) % 4 = s by omega]⟩
      have hsome := List.all_eq_true.1 hall _ hmem
      cases hopt : rejNttPoly (pk.take 32) r s with
      | none => rw [hopt] at hsome; cases hsome
      | some poly =>
        have hget : (((List.range 16).map fun n => rejNttPoly (pk.take 32) (n / 4) (n % 4)).map
            fun p => p.getD #[]).toArray.getD (r * 4 + s) #[] = poly := by
          rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
            List.getElem?_map, List.getElem?_range (show r * 4 + s < 16 by omega)]
          simp only [Option.map_some, Option.getD_some,
            show (r * 4 + s) / 4 = r by omega, show (r * 4 + s) % 4 = s by omega, hopt]
        dsimp only
        rw [show 4 * 4 = 16 from rfl, hget]
        exact rejNttPoly_lt_q44 hopt j hj
    · cases hExpandA
  -- 5. 13 NTTs + z norm
  have hNtts : ∀ k, k < (13#64 : Word).toNat →
      NttDone mem (a0 + w64 aPoly44 + w64 (1152 * k)) ∧
      (9 < (13#64 : Word).toNat - k → ∀ j, j < 256 →
        8249424 ≤ (polyVal mem (a0 + w64 aPoly44 + w64 (1152 * k)) j).toNat ∧
        (polyVal mem (a0 + w64 aPoly44 + w64 (1152 * k)) j).toNat < 8511411) := by
    have hcn := hcallNtts rfl rfl
    have hr4 : (cNtts).toNat = 4 := rfl
    rw [hkn, hr4, h₄, hpPtrEq, eb, hc13] at hcn
    dsimp only at hcn
    exact hcn (by decide) (by simpa [vs, eroots] using hRoots)
  have h13N : (13#64 : Word).toNat = 13 := rfl
  have hzRange : ∀ s j, s < 4 → j < 256 →
      8249424 ≤ (polyVal mem (a0 + w64 aPoly44 + w64 (1152 * s)) j).toNat ∧
      (polyVal mem (a0 + w64 aPoly44 + w64 (1152 * s)) j).toNat < 8511411 := fun s j hs hj =>
    (hNtts s (by rw [h13N]; omega)).2 (by rw [h13N]; omega) j hj
  have hzNorm : zNormOk44 z = true := by
    unfold zNormOk44 lCols44
    rw [List.all_eq_true]; intro s hs; rw [List.mem_range] at hs
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    rw [decide_eq_true_eq]
    exact (zModQ_sub_q44 _).2.mp (hzRange s j hs hj)
  have hzHat : ∀ s j, s < 4 → j < 256 →
      (polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * s)) j).toNat < nttBound 8 ∧
      (polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * s)) j).toNat % q =
        (ntt (tab fun k => zModQ (z s k))).getD j 0 := fun s j hs hj => by
    have hntt := (hNtts s (by rw [h13N]; omega)).1 (fun k hk => by
      have hrg := hzRange s k hs hk; omega) j hj
    have hptr : a0 + w64 aPoly44 + w64 (1152 * s) + 1024#64 = a0 + w64 (aPoly44 + 1024) + w64 (1152 * s) := by
      simp only [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, ← w64_add]
      apply congrArg (fun n => a0 + w64 n); omega
    rw [hptr] at hntt
    refine ⟨hntt.1, hntt.2.trans ?_⟩
    apply ntt_eq_of_mod_q44 _ _ (fun k hk => ?_) j hj
    rw [tab_getD _ hk, tab_getD _ hk]; dsimp only [z, signatureAt44]; rw [(zModQ_sub_q44 _).1, Nat.mod_mod]
  have hcHat : ∀ j, j < 256 →
      (polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * 4)) j).toNat < nttBound 8 ∧
      (polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * 4)) j).toNat % q =
        (ntt cPoly).getD j 0 := fun j hj => by
    have hntt := (hNtts 4 (by decide)).1 (fun k hk => by
      rw [BitVec.add_assoc, ← w64_add]
      change (polyVal mem (a0 + w64 (aPoly44 + 4608)) k).toNat < 16793600
      rw [hcPolyEq k hk]
      simp only [cPoly, maskPoly, tab_getD _ hk, q]
      split <;> first | decide | (split <;> decide)) j hj
    have hptr : a0 + w64 aPoly44 + w64 (1152 * 4) + 1024#64 = a0 + w64 (aPoly44 + 1024) + w64 (1152 * 4) := by
      simp only [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, ← w64_add]
    rw [hptr] at hntt
    refine ⟨hntt.1, hntt.2.trans ?_⟩
    apply ntt_eq_of_mod_q44 _ _ (fun k hk => ?_) j hj
    rw [tab_getD _ hk, BitVec.add_assoc, ← w64_add]
    change (polyVal mem (a0 + w64 (aPoly44 + 4608)) k).toNat % q = _
    rw [hcPolyEq k hk]
  -- 6. Rows 0..3: unpack, hint44, w1Encode44, mult44, hint weight ≤ 80
  have hRowRes := by
    have hcr := hcallRow rfl rfl
    have hr14 : (cRow).toNat = 14 := rfl
    rw [hkr, hr14, h₁₄, hkPtr, eb, hfour] at hcr
    dsimp only at hcr
    have hcr := hcr (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      htPtr, hhpPtr, hgPtr, hw'Ptr, haPtr, hzhPtr, h0, eb, asW64_44, show (w64 4).toNat = 4 from rfl] at hcr
    exact hcr
  obtain ⟨hRows, hnHintsEq⟩ := hRowRes
  have hHintWt : hintWeight44 h ≤ omega44 := by
    have hsumLe := hintWeight44_le_1024 h
    have hsumEq : (sumRange 4 fun r => sumRange 256 fun j =>
        if (polyVal mem (a0 + w64 aHints44 + w64 (128 * r)) j).getLsbD 0 then 1 else 0) = hintWeight44 h := by
      unfold hintWeight44 kRows44
      apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr; intro r _
      apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr; intro j _
      simp only [h, signatureAt44]; rfl
    rw [hsumEq, show w64 0 = 0#64 from rfl, BitVec.zero_add] at hnHintsEq
    have hlt81 := hltHints rfl
    rw [hmost, hnHintsEq, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt81
    have h81 : (81#64 : Word).toNat = 81 := rfl
    rw [h81] at hlt81
    unfold omega44; omega
  have hwApproxEq : ∀ r j, r < 4 → j < 256 →
      (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64) j).toNat =
        (wApprox44 aHat (pkT1_44 pk) cPoly z r).getD j 0 := by
    intro r j hr hj
    obtain ⟨hUnp, hWBounds, _, hMult⟩ := hRows r hr
    have ht1Eq : ∀ k, k < 256 →
        polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r)) k = w64 (pkT1_44 pk r k * 8192) := by
      have hptr : a0 + w64 (aKey44 + 2) + w64 (20 * r) = a0 + w64 (2 + 20 * r) := by
        simp [aKey44, BitVec.add_assoc, ← w64_add]
      rw [hptr] at hUnp
      exact unpack_pkT1_44 hr hUnp
    have htHat : ∀ k, k < 256 →
        (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64) k).toNat < nttBound 8 ∧
        (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64) k).toNat % q =
          (ntt (tab fun m => pkT1_44 pk r m * 2 ^ dBits % q)).getD k 0 := fun k hk => by
      have hntt := (hNtts (5 + r) (by rw [h13N]; omega)).1 (fun m hm => by
        have hp : a0 + w64 aPoly44 + w64 (1152 * (5 + r)) = a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) := by
          simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
        rw [hp, ht1Eq m hm, w64, BitVec.toNat_ofNat]
        have hlt := pkT1_44_lt_1024 pk r m; omega) k hk
      have hp : a0 + w64 aPoly44 + w64 (1152 * (5 + r)) = a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) := by
        simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
      rw [hp] at hntt
      refine ⟨hntt.1, hntt.2.trans ?_⟩
      apply ntt_eq_of_mod_q44 _ _ (fun m hm => ?_) k hk
      rw [tab_getD _ hm, tab_getD _ hm, ht1Eq m hm, w64, BitVec.toNat_ofNat]
      have hlt := pkT1_44_lt_1024 pk r m
      have hlt2 : pkT1_44 pk r m * 8192 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt2, show (2 : Nat) ^ dBits = 8192 from rfl, Nat.mod_mod]
    have hwHat : ∀ k, k < 256 →
        (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64 + 4608#64) k).toNat < nttBound 8 ∧
        (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64 + 4608#64) k).toNat % q =
          (ntt (tab fun m => (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64) m).toNat)).getD k 0 := fun k hk => by
      have hp : a0 + w64 aPoly44 + w64 (1152 * (9 + r)) = a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64 := by
        simp only [show (4608#64 : Word) = w64 4608 from rfl, BitVec.add_assoc, ← w64_add]
        apply congrArg (fun n => a0 + w64 n); omega
      have hntt := (hNtts (9 + r) (by rw [h13N]; omega)).1 (fun m hm => by
        rw [hp]; have := (hWBounds m hm).1; unfold q at this; omega) k hk
      rw [hp] at hntt
      have hp2 : a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64 + 1024#64 =
          a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64 + 4608#64 := by
        simp only [show (4608#64 : Word) = w64 4608 from rfl, show (1024#64 : Word) = w64 1024 from rfl,
          BitVec.add_assoc, ← w64_add]
      rw [hp2] at hntt
      exact hntt
    have hMultIn : Mult44InputsOk mem (a0 + w64 aMatrix44 + w64 (512 * r)) (a0 + w64 (aPoly44 + 1024))
        (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64) := by
      refine ⟨fun s k hs hk => ?_, fun s k hs hk => ?_, fun k hk => (htHat k hk).1, fun k hk => (hwHat k hk).1⟩
      · have hp : a0 + w64 aMatrix44 + w64 (512 * r) + w64 (128 * s) = a0 + w64 aMatrix44 + w64 (128 * (4 * r + s)) := by
          simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
        rw [hp, haHatEq r s k hr hs hk]; exact haHatLt r s k hr hs hk
      · by_cases h4 : s < 4
        · exact (hzHat s k h4 hk).1
        · have hs4 : s = 4 := by omega
          subst hs4; exact (hcHat k hk).1
    let X : Poly := tab <| wHatCoeff44 aHat
      (fun s m => (((Array.range lCols44).map fun s => ntt (tab fun m => zModQ (z s m))).getD s #[]).getD m 0)
      (fun m => (ntt cPoly).getD m 0)
      (fun m => (ntt (tab fun m => pkT1_44 pk r m * 2 ^ dBits % q)).getD m 0) r
    have hEqNtt : ∀ k, k < 256 →
        (ntt (tab fun m => (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64) m).toNat)).getD k 0 % q =
        X.getD k 0 % q := by
      intro k hk
      have hm := hMult hMultIn k hk
      unfold Mult44CoeffOk at hm
      rw [(hwHat k hk).2] at hm
      have hnttLt : (ntt (tab fun m => (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64) m).toNat)).getD k 0 < q :=
        Dsig.Emit.MlDsa.nttUpTo_lt _ 8 k (by decide)
      rw [Nat.mod_eq_of_lt hnttLt, hm, tab_getD _ hk]
      have hxLt : wHatCoeff44 aHat
          (fun s m => (((Array.range lCols44).map fun s => ntt (tab fun m => zModQ (z s m))).getD s #[]).getD m 0)
          (fun m => (ntt cPoly).getD m 0)
          (fun m => (ntt (tab fun m => pkT1_44 pk r m * 2 ^ dBits % q)).getD m 0) r k < q := by
        unfold wHatCoeff44; exact Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt hxLt]
      unfold wHatCoeff44 lCols44
      have hsumMod : sumRange 4 (fun s =>
          (polyVal mem (a0 + w64 aMatrix44 + w64 (512 * r) + w64 (128 * s)) k).toNat *
          (polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * s)) k).toNat) % q =
        sumRange 4 (fun s =>
          aHat r s k * (((Array.range 4).map fun s => ntt (tab fun m => zModQ (z s m))).getD s #[]).getD k 0) % q := by
        have hgen : ∀ n, n ≤ 4 →
            sumRange n (fun s =>
              (polyVal mem (a0 + w64 aMatrix44 + w64 (512 * r) + w64 (128 * s)) k).toNat *
              (polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * s)) k).toNat) % q =
            sumRange n (fun s =>
              aHat r s k * (((Array.range 4).map fun s => ntt (tab fun m => zModQ (z s m))).getD s #[]).getD k 0) % q := by
          intro n hn; induction n with
          | zero => rfl
          | succ n ih =>
            rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ,
              Nat.add_mod, ih (by omega), Nat.mul_mod]
            have hp : a0 + w64 aMatrix44 + w64 (512 * r) + w64 (128 * n) = a0 + w64 aMatrix44 + w64 (128 * (4 * r + n)) := by
              simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun m => a0 + w64 m); omega
            have hn4 : n < 4 := by omega
            rw [hp, haHatEq r n k hr hn4 hk, (hzHat n k hn4 hk).2,
              mapRangePoly_getD44 _ hn4,
              Nat.mod_eq_of_lt (haHatLt r n k hr hn4 hk), ← Nat.add_mod]
        exact hgen 4 (Nat.le_refl 4)
      have hctMod : ((polyVal mem (a0 + w64 (aPoly44 + 1024) + w64 (1152 * 4)) k).toNat *
          (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 1024#64) k).toNat) % q =
        ((ntt cPoly).getD k 0 * (ntt (tab fun m => pkT1_44 pk r m * 2 ^ dBits % q)).getD k 0) % q := by
        rw [Nat.mul_mod, (hcHat k hk).2, (htHat k hk).2]
      rw [Nat.add_mod, hsumMod, hctMod, ← Nat.add_mod]
    have hEqPoly := ntt_eq_imp
      (tab fun m => (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64) m).toNat)
      X
      (fun m hm => by rw [tab_getD _ hm]; exact (hWBounds m hm).1)
      hEqNtt j hj
    rw [tab_getD _ hj] at hEqPoly
    unfold wApprox44
    exact hEqPoly
  -- 7. c_tilde = shake256 (mu ++ w1Encode44 w1) 32
  have hctildeEq : shake256 (shake256 (shake256 pk 64 ++ mPrime) 64 ++
      w1Encode44 fun r j => ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD j 0) ctildeBytes44 = computed44 mem a0 := by
    have hcs2 := hcallS2 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hwPtr, eb, hc7] at hcs2
    dsimp only at hcs2
    have hrun := hcs2 (by decide)
    have hlist : vs V (List.replicate 25 zero ++ [zero, yes, o₂]) =
        List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 132)] := by
      simp [vs, h0, hyes, ho₂, eb, w64]
    simp only [mappedWires44, hlist] at hrun
    have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 132)]).getD 25 0#64 = 0#64 := rfl
    have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 132)]).getD 26 0#64 = 0xFFFFFFFFFFFFFFFF#64 := rfl
    have h27 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut44 + 132)]).getD 27 0#64 = a0 + w64 (aOut44 + 132) := rfl
    rw [h25, h26, h27] at hrun
    have hrun' : SpongeRuns mem 7 (fun _ => 0#64) (a0 + w64 aW1_44) false true (a0 + w64 (aOut44 + 132)) := by
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      dsimp only
      rw [getD_append_l (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; rfl
    have hmuAtW1 : ∀ i, i < 64 → (shake256 (shake256 pk 64 ++ mPrime) 64).getD i 0 =
        wordByte (wd mem (a0 + w64 aW1_44) (i / 8)) (i % 8) := fun i hi => by
      rw [hmuEq, arrBytes_getD _ _ _ _ hi]
      have hs := hsameMu (i / 8) (by rw [lmu]; omega) (by rw [lmu']; omega)
      rw [hmu (i / 8) (by omega), hmu' (i / 8) (by omega), hmuAtEq, eb] at hs
      simp only [ite_true, Nat.mul_zero, Nat.zero_add, wd_shift] at hs ⊢
      rw [hs]
    have hw1AtW1 : ∀ r k, r < 4 → k < 192 →
        let grp := k / 3
        let rem := k % 3
        let a0' := ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD (4 * grp) 0
        let a1' := ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD (4 * grp + 1) 0
        let a2' := ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD (4 * grp + 2) 0
        let a3' := ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD (4 * grp + 3) 0
        wordByte (wd mem (a0 + w64 aW1_44 + 4#64 + w64 (12 * r)) (k / 8)) (k % 8) =
          if rem == 0 then UInt8.ofNat (a0' % 64 + 64 * (a1' % 4))
          else if rem == 1 then UInt8.ofNat ((a1' % 64) / 4 + 16 * (a2' % 16))
          else UInt8.ofNat ((a2' % 64) / 16 + 4 * (a3' % 64)) := fun r k hr hk => by
      have hrw := (hRows r hr).2.2.1 k hk
      have hp : a0 + w64 (aW1_44 + 4) + w64 (12 * r) = a0 + w64 aW1_44 + 4#64 + w64 (12 * r) := by
        simp only [show (4#64 : Word) = w64 4 from rfl, BitVec.add_assoc, ← w64_add]
      rw [hp] at hrw
      have hw1Get : ∀ j, j < 256 →
          ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD j 0 =
            useHint44 ((polyVal mem (a0 + w64 aHints44 + w64 (128 * r)) j).getLsbD 0)
              (polyVal mem (a0 + w64 (aPoly44 + 5760) + w64 (1152 * r) + 4608#64) j).toNat := fun j hj => by
        unfold w1Of44
        rw [mapRangePoly_getD44 _ (show r < kRows44 from hr)]
        change (tab fun j => useHint44 (h r j) ((wApprox44 aHat (pkT1_44 pk) cPoly z r).getD j 0)).getD j 0 = _
        rw [tab_getD _ hj, ← hwApproxEq r j hr hj]
        simp only [h, signatureAt44]
      dsimp only at hrw ⊢
      rw [hw1Get (4 * (k / 3)) (by omega), hw1Get (4 * (k / 3) + 1) (by omega),
          hw1Get (4 * (k / 3) + 2) (by omega), hw1Get (4 * (k / 3) + 3) (by omega)]
      exact hrw
    have hwTail : wd mem (a0 + w64 aW1_44) 104 = 0x1F#64 ∧
        (∀ k, 1 ≤ k → k < 14 → wd mem (a0 + w64 aW1_44) (104 + k) = 0#64) ∧
        wd mem (a0 + w64 aW1_44) 118 = 0x8000000000000000#64 := by
      have hget : ∀ idx, idx < 15 → wd mem (a0 + w64 aW1_44) (104 + idx) =
          (vs V (pad :: (List.replicate 13 zero ++ [stop]))).getD idx 0#64 := fun idx hidx => by
        have hs := hsameTail' idx (by simp [ltail']; omega) (by simp; omega)
        rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx,
          ← List.getD_eq_getElem?_getD, htail' idx (by omega), eb] at hs
        rw [wd_shift]
        simpa only [ite_true, show 2 * (aW1_44 + 52) + idx = 2 * aW1_44 + (104 + idx) by omega] using hs
      have hlist : vs V (pad :: (List.replicate 13 zero ++ [stop])) =
          0x1F#64 :: (List.replicate 13 0#64 ++ [0x8000000000000000#64]) := by
        simp [vs, hpad, h0, hstop]
      refine ⟨by rw [hget 0 (by decide), hlist]; rfl, fun k hk1 hk14 => ?_,
        by rw [hget 14 (by decide), hlist]; rfl⟩
      rw [hget k (by omega), hlist]
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
             k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl <;> rfl
    have hmuLen : (shake256 (shake256 pk 64 ++ mPrime) 64).length = 64 := by
      rw [hmuEq, arrBytes_length]
    have hw1Len : (w1Encode44 fun r j => ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD j 0).length = 768 := by
      simp [w1Encode44, kRows44]
    have hres := (spongeRuns_shake256_absorb (by decide) hrun'
      (shake256 (shake256 pk 64 ++ mPrime) 64 ++ w1Encode44 fun r j => ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD j 0)
      (by rw [List.length_append, hmuLen, hw1Len])
      (w1_44_pad_bytes mem (a0 + w64 aW1_44) (shake256 (shake256 pk 64 ++ mPrime) 64)
        (fun r j => ((w1Of44 aHat (pkT1_44 pk) cPoly z h).getD r #[]).getD j 0)
        hmuLen hmuAtW1 hw1AtW1 hwTail.1 hwTail.2.1 hwTail.2.2)).2
      ctildeBytes44 (by decide)
    rw [BitVec.add_assoc, ← w64_add] at hres
    rw [hres, show aOut44 + 132 + 11 * (7 - 1) = aOut44 + 198 by decide]
    rfl
  have equal : strict = true → computed44 mem a0 = ctilde := by
    intro required
    unfold computed44
    apply List.ext_getElem (by simp [ctilde, arrBytes_length, ctildeBytes44])
    intro i hi1 hi2
    have hi32 : i < 32 := by simpa [arrBytes_length, ctildeBytes44] using hi1
    simp only [ctilde, arrBytes, List.getElem_map, List.getElem_range]
    have hs := hsameCt required (i / 8) (by rw [lhW]; omega) (by rw [lct]; omega)
    rw [hhW (i / 8) (by omega), hct (i / 8) (by omega), eb] at hs
    simp only [ite_true, wd_shift] at hs ⊢
    rw [hs]
  -- 8. Conclude mldsa44Decoded
  have hball : sampleInBall44 2 (signatureAt44 mem a0).ctilde = some cPoly := hBallRes.2
  have hzN : zNormOk44 (signatureAt44 mem a0).z = true := hzNorm
  have hHW : hintWeight44 (signatureAt44 mem a0).h ≤ omega44 := hHintWt
  have hct : shake256 (shake256 (shake256 (arrBytes mem a0 1312) 64 ++ mPrime) 64 ++
      w1Encode44 fun r j => ((w1Of44 aHat (pkT1_44 (arrBytes mem a0 1312)) cPoly
        (signatureAt44 mem a0).z (signatureAt44 mem a0).h).getD r #[]).getD j 0) ctildeBytes44 =
      computed44 mem a0 := hctildeEq
  have valid : mldsa44Decoded (arrBytes mem a0 1312) mPrime (signatureAt44 mem a0) ↔
      computed44 mem a0 = (signatureAt44 mem a0).ctilde := by
    constructor
    · rintro ⟨_, other, hother, verified⟩
      have e : aHat = other := Option.some.inj (hExpandA.symm.trans hother)
      subst other
      unfold verifyDecoded44 at verified
      rw [hball] at verified
      simp only [hzN, hHW, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at verified
      exact hct.symm.trans verified.2
    · intro eq
      refine ⟨arrBytes_length mem a0 1312, aHat, hExpandA, ?_⟩
      unfold verifyDecoded44
      rw [hball]
      simp only [hzN, hHW, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
      exact ⟨arrBytes_length mem (a0 + w64 aHash44) 32, hct.trans eq⟩
  split
  · exact valid.mpr (equal (by assumption))
  · exact valid

theorem sig44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₄ : K 4 = ntts44C) (h₆ : K 6 = chalC) (h₉ : K 9 = expand44C)
    (h₁₂ : K 12 = ballC) (h₁₄ : K 14 = row44C) (h₁₆ : K 16 = sig44C) :
    RegionSatisfiesContract book sponge K sig44Src :=
  sig44_region_for true K h₁ h₄ h₆ h₉ h₁₂ h₁₄ h₁₆

/-- A refusal by challenge mismatch is evidence against the *same*
decoded signature, key and formatted message that the region checked. -/
theorem challenge_mismatch {mem : Heap} {b roots ret : Word} {cs : List Word}
    (ran : sig44Result false mem b roots cs ret) (table : RootsOk mem roots) (mPrime : List UInt8)
    (size : (64 + mPrime.length) / 136 + 1 = (cs.getD 0 0#64).toNat)
    (pad : ∀ i, i < 136 * (cs.getD 0 0#64).toNat →
      (shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++ mPrime)).getD i 0 =
        wordByte (wd mem (b + w64 aMu44) (i / 8)) (i % 8))
    (bad : computed44 mem b ≠ (signatureAt44 mem b).ctilde) :
    ¬ mldsa44Decoded (arrBytes mem b 1312) mPrime (signatureAt44 mem b) := by
  have iff' : mldsa44Decoded (arrBytes mem b 1312) mPrime (signatureAt44 mem b) ↔
      computed44 mem b = (signatureAt44 mem b).ctilde := (ran table).2.2 mPrime size pad
  exact mt iff'.mp bad

/-! ## All 16 ML-DSA-44 regions for any host `SemBook` -/

/-- Contract table for regions `1..16` (`mldsa44Srcs`). -/
def mldsa44RegionContract : Nat → RegionContract
  | 1 => spongeC
  | 2 => zetaC
  | 3 => nttC
  | 4 => ntts44C
  | 5 => range44C
  | 6 => chalC
  | 7 => unpackC
  | 8 => fieldC
  | 9 => expand44C
  | 10 => blockC
  | 11 => rejectC
  | 12 => ballC
  | 13 => hint44C
  | 14 => row44C
  | 15 => mult44C
  | 16 => sig44C
  | _ => fun _ _ _ _ _ => True

/-- Every region in `mldsa44Srcs` (`1..16`) satisfies its contract in any `SemBook` whose
contract table `K` agrees with `mldsa44RegionContract` on `1..16` and whose hash port
satisfies `IsPerm`. -/
theorem mldsa44Regions_satisfy {book : SemBook} {sponge : SpongeRel} (hp : IsPerm sponge)
    (K : BookContracts book) (hK : ∀ r, 1 ≤ r → r ≤ 16 → K r = mldsa44RegionContract r) :
    ∀ src ∈ mldsa44Srcs, RegionSatisfiesContract book sponge K src := by
  have h1 : K 1 = spongeC := hK 1 (by decide) (by decide)
  have h2 : K 2 = zetaC := hK 2 (by decide) (by decide)
  have h3 : K 3 = nttC := hK 3 (by decide) (by decide)
  have h4 : K 4 = ntts44C := hK 4 (by decide) (by decide)
  have h5 : K 5 = range44C := hK 5 (by decide) (by decide)
  have h6 : K 6 = chalC := hK 6 (by decide) (by decide)
  have h7 : K 7 = unpackC := hK 7 (by decide) (by decide)
  have h8 : K 8 = fieldC := hK 8 (by decide) (by decide)
  have h9 : K 9 = expand44C := hK 9 (by decide) (by decide)
  have h10 : K 10 = blockC := hK 10 (by decide) (by decide)
  have h11 : K 11 = rejectC := hK 11 (by decide) (by decide)
  have h12 : K 12 = ballC := hK 12 (by decide) (by decide)
  have h13 : K 13 = hint44C := hK 13 (by decide) (by decide)
  have h14 : K 14 = row44C := hK 14 (by decide) (by decide)
  have h15 : K 15 = mult44C := hK 15 (by decide) (by decide)
  have h16 : K 16 = sig44C := hK 16 (by decide) (by decide)
  have cons {x : SemSrc} {xs : List SemSrc}
      (head : RegionSatisfiesContract book sponge K x)
      (tail : ∀ src ∈ xs, RegionSatisfiesContract book sponge K src) :
      ∀ src ∈ x :: xs, RegionSatisfiesContract book sponge K src := by
    intro src hsrc
    rcases List.mem_cons.mp hsrc with rfl | h
    · exact head
    · exact tail src h
  unfold mldsa44Srcs
  refine cons (sponge_region hp K h1) ?_
  refine cons (zeta_region K h2) ?_
  refine cons (ntt_region K h3) ?_
  refine cons (ntts44_region K h3 h4 h5) ?_
  refine cons (range44_region K h5) ?_
  refine cons (chal_region K h6) ?_
  refine cons (unpack_region K h7 h8) ?_
  refine cons (field_region K h8) ?_
  refine cons (expand44_region K h1 h9 h10) ?_
  refine cons (block_region K h10 h11) ?_
  refine cons (reject_region K h11) ?_
  refine cons (ball_region K h12) ?_
  refine cons (hint44_region K h13) ?_
  refine cons (row44_region K h7 h13 h14 h15) ?_
  refine cons (mult44_region K h15) ?_
  refine cons (sig44_region K h1 h4 h6 h9 h12 h14 h16) ?_
  intro _ h
  exact False.elim (List.not_mem_nil h)

#assert_std_axioms unpack_pkT1_44 ballC_to_sampleInBall44 sig44_region_for challenge_mismatch sig44_region mldsa44Regions_satisfy

end PanZk.Zkvm.MlDsa44Book
