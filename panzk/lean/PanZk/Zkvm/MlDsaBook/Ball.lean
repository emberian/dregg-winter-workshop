-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Unpack

/-!
# Region 12 (`ballSrc`): `SampleInBall` (FIPS 204 Algorithm 29)

Proves the `SemBookWP` region contract `ballC` for `ballProg`, showing that starting from the
two-block SHAKE256 stream of `c_tilde` (`i = 207`, `n = 264`), `ballProg` returns a pair of
disjoint 256-bit masks `(pos, neg)` whose encoded polynomial equals `sampleInBall 2 c_tilde`.
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW w64 recAt readD_bwp allocD_bwp)
open Dsig.Emit.MlDsa (q tau Poly tab tab_getD SibState sibStep byteBit sampleInBall shake256)

set_option autoImplicit false

/-! ## Bitmask helpers for `ballProg` -/

/-- A 64-bit word is a canonical mask (`0` or `0xFFFFFFFFFFFFFFFF`). -/
def IsMask (w : Word) : Prop := w = maskOf (w.getLsbD 0)

theorem isMask_maskOf (b : Bool) : IsMask (maskOf b) := by
  unfold IsMask; rw [maskOf_getLsbD_zero]

theorem isMask_bit (w : Word) (hm : IsMask w) (k : Nat) (hk : k < 64) :
    w.getLsbD k = w.getLsbD 0 := by
  rw [hm]
  cases w.getLsbD 0
  · simp [maskOf]
  · revert hk; revert k; decide

theorem bwp_powW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {b : W .u64} :
    ∀ (m k : Nat) {x : W .u64} {n : Nat} {es : ESt},
      b.id < n → x.id < n → k + m ≤ 6 →
      SemBWP mem sponge CallOk V g gVal n es (powW b k m x) (fun o n' _ =>
        n ≤ n' ∧ o.id < n' ∧ V o.id = V x.id <<< (((V b.id).toNat / 2 ^ k % 2 ^ m) * 2 ^ k))
  | 0, k, x, n, es, _, hx, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hx, by simp [Nat.mod_one]⟩
  | m + 1, k, x, n, es, hb, hx, hkm => by
    unfold powW
    mstep s hs
    mstep bit hbit
    mstep y hy
    mstep x' hx'
    refine (bwp_powW m (k + 1) (by omega) (by omega) (by omega)).weaken ?_
    intro o n' _ _ ⟨hle, bo, ho⟩
    refine ⟨by omega, bo, ?_⟩
    rw [ho]
    have h2k : 2 ^ k < 256 := Nat.lt_of_le_of_lt (show 2 ^ k ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) (by decide)
    have hbitEq : (V bit.id).getLsbD 0 = decide ((V b.id).toNat / 2 ^ k % 2 = 1) := by
      rw [hbit, hs, ofNat8 (by omega), maskOf_getLsbD_zero, ← BitVec.testBit_toNat,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.testBit_zero]
    have hx'Eq : V x'.id = V x.id <<< ((V b.id).toNat / 2 ^ k % 2 * 2 ^ k) := by
      rw [hx', hbitEq, hy, ofNat8 h2k]
      rcases Nat.mod_two_eq_zero_or_one ((V b.id).toNat / 2 ^ k) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hx'Eq]
    have hcomb : ∀ (w : Word) (a c : Nat), (w <<< a) <<< c = w <<< (a + c) := fun w a c => by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true]
      by_cases hc : i < c
      · simp [hc, show i < a + c by omega]
      · simp only [hc, decide_false, Bool.not_false, Bool.true_and,
          show i - c < 64 by omega, decide_true]
        by_cases ha : i - c < a
        · simp [ha, show i < a + c by omega]
        · simp [ha, show ¬ (i < a + c) by omega, show i - c - a = i - (a + c) by omega]
    rw [hcomb]
    congr 1
    have hmod : (V b.id).toNat / 2 ^ k % 2 ^ (m + 1) =
        (V b.id).toNat / 2 ^ k % 2 + 2 * ((V b.id).toNat / 2 ^ (k + 1) % 2 ^ m) := by
      rw [Nat.pow_succ 2 k, ← Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mod_mul]
    rw [hmod, Nat.add_mul, Nat.pow_succ 2 k]
    generalize (V b.id).toNat / 2 ^ k % 2 = u
    generalize (V b.id).toNat / (2 ^ k * 2) % 2 ^ m = v
    generalize 2 ^ k = p
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (v * p) 2, ← Nat.mul_assoc]

theorem bwp_oneHotW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {one zero b : W .u64} {n : Nat} {es : ESt}
    (ho : one.id < n) (hz : zero.id < n) (hb : b.id < n)
    (e1 : V one.id = 1#64) (e0 : V zero.id = 0#64) (hlt : (V b.id).toNat < 256) :
    SemBWP mem sponge CallOk V g gVal n es (oneHotW one zero b) (fun o n' _ =>
      n ≤ n' ∧ Below o n' ∧ o.length = 4 ∧
      ∀ j, j < 256 → (valN (vs V o)).testBit j = decide (j = (V b.id).toNat)) := by
  unfold oneHotW
  refine (bwp_powW 6 0 hb ho (by decide)).step ?_
  intro x _ _ _ ⟨_, bx, hx⟩
  mstep b₆ hb₆
  mstep h₆ hh₆
  mstep b₇ hb₇
  mstep h₇ hh₇
  mstep l hl
  mstep h hh
  mstep w₀ hw₀
  mstep w₁ hw₁
  mstep w₂ hw₂
  mstep w₃ hw₃
  refine .pure fun _ _ _ => ⟨by omega, fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> widx, rfl, fun j hj => ?_⟩
  have hxEq : V x.id = 1#64 <<< ((V b.id).toNat % 64) := by
    rw [hx, e1, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  have hh6B : (V h₆.id).getLsbD 0 = decide ((V b.id).toNat / 64 % 2 = 1) := by
    rw [hh₆, hb₆, maskOf_getLsbD_zero, ← BitVec.testBit_toNat, BitVec.toNat_ushiftRight,
      show (6 : UInt8).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow, Nat.testBit_zero]
  have hh7B : (V h₇.id).getLsbD 0 = decide ((V b.id).toNat / 128 = 1) := by
    rw [hh₇, hb₇, maskOf_getLsbD_zero, ← BitVec.testBit_toNat, BitVec.toNat_ushiftRight,
      show (7 : UInt8).toNat = 7 from rfl, Nat.shiftRight_eq_div_pow, Nat.testBit_zero]
    congr 1
    exact propext ⟨fun _ => by omega, fun _ => by omega⟩
  rw [valN_testBit, vs_length]
  simp only [List.length_cons, List.length_nil, show j < 64 * 4 by omega, decide_true, Bool.true_and]
  have hxBit : ∀ k, k < 64 → (V x.id).getLsbD k = decide (k = (V b.id).toNat % 64) := fun k hk => by
    rw [hxEq, BitVec.getLsbD_shiftLeft]
    by_cases hlt' : k < (V b.id).toNat % 64
    · simp [hk, hlt', show k ≠ (V b.id).toNat % 64 by omega]
    · simp only [hk, hlt', decide_true, decide_false, Bool.not_false, Bool.true_and]
      have h1bit : (1#64 : Word).getLsbD (k - (V b.id).toNat % 64) = decide (k - (V b.id).toNat % 64 = 0) := by
        cases k - (V b.id).toNat % 64 <;> simp
      rw [h1bit]
      congr 1
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
  have hj4 : j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 ∨ j / 64 = 3 := by omega
  have hh67 :
      ((V b.id).toNat / 64 = 0 ∧ (V h₆.id).getLsbD 0 = false ∧ (V h₇.id).getLsbD 0 = false) ∨
      ((V b.id).toNat / 64 = 1 ∧ (V h₆.id).getLsbD 0 = true  ∧ (V h₇.id).getLsbD 0 = false) ∨
      ((V b.id).toNat / 64 = 2 ∧ (V h₆.id).getLsbD 0 = false ∧ (V h₇.id).getLsbD 0 = true)  ∨
      ((V b.id).toNat / 64 = 3 ∧ (V h₆.id).getLsbD 0 = true  ∧ (V h₇.id).getLsbD 0 = true) := by
    rw [hh6B, hh7B]
    have hb4 : (V b.id).toNat / 64 = 0 ∨ (V b.id).toNat / 64 = 1 ∨ (V b.id).toNat / 64 = 2 ∨ (V b.id).toNat / 64 = 3 := by omega
    have h128 : (V b.id).toNat / 128 = (V b.id).toNat / 64 / 2 := by omega
    rw [h128]
    rcases hb4 with h' | h' | h' | h' <;> simp [h']
  rcases hj4 with hj' | hj' | hj' | hj' <;>
    rcases hh67 with ⟨hb', h6', h7'⟩ | ⟨hb', h6', h7'⟩ | ⟨hb', h6', h7'⟩ | ⟨hb', h6', h7'⟩ <;>
  · simp only [hj', vs, List.map, List.getD_cons_zero, List.getD_cons_succ,
      hw₀, hw₁, hw₂, hw₃, hl, hh, h6', h7', Bool.false_eq_true, ↓reduceIte, e0, BitVec.getLsbD_zero]
    first
    | (rw [hxBit _ (Nat.mod_lt _ (by decide))]; congr 1; exact propext ⟨fun _ => by omega, fun _ => by omega⟩)
    | exact Eq.symm (decide_eq_false (by omega))

theorem bwp_hasW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} :
    ∀ (xs ys : List (W .u64)) {acc : W .u64} {n : Nat} {es : ESt},
      Below xs n → Below ys n → acc.id < n → xs.length = ys.length →
      SemBWP mem sponge CallOk V g gVal n es (hasW xs ys acc) (fun o n' _ =>
        n ≤ n' ∧ o.id < n' ∧
        (V o.id ≠ 0#64 ↔ V acc.id ≠ 0#64 ∨
          ∃ j, j < 64 * xs.length ∧ (valN (vs V xs)).testBit j = true ∧ (valN (vs V ys)).testBit j = true))
  | [], [], acc, n, es, _, _, hacc, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, by simp⟩
  | [], _ :: _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | x :: xs, y :: ys, acc, n, es, hbx, hby, hacc, hlen => by
    unfold hasW
    have hx : x.id < n := hbx x List.mem_cons_self
    have hy : y.id < n := hby y List.mem_cons_self
    mstep a ha
    mstep o ho
    refine (bwp_hasW xs ys (fun w hw => Nat.lt_of_lt_of_le (hbx w (List.mem_cons_of_mem _ hw)) (by omega))
      (fun w hw => Nat.lt_of_lt_of_le (hby w (List.mem_cons_of_mem _ hw)) (by omega)) (by omega)
      (by simpa using hlen)).weaken ?_
    intro res n' _ _ ⟨hle, bres, hiff⟩
    refine ⟨by omega, bres, ?_⟩
    rw [hiff]
    have hor : V o.id ≠ 0#64 ↔ V acc.id ≠ 0#64 ∨ (V x.id &&& V y.id) ≠ 0#64 := by
      rw [ho, ha]
      constructor
      · intro hne
        by_cases h1 : V acc.id = 0#64
        · by_cases h2 : (V x.id &&& V y.id) = 0#64
          · exact absurd (by rw [h1, h2]; rfl) hne
          · exact .inr h2
        · exact .inl h1
      · rintro (h1 | h2) heq
        · apply h1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have := congrArg (fun v => v.getLsbD i) heq
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
          simp [this.1]
        · apply h2
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have := congrArg (fun v => v.getLsbD i) heq
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
          simp [this.2]
    have hand : (V x.id &&& V y.id) ≠ 0#64 ↔ ∃ j, j < 64 ∧ (V x.id).getLsbD j = true ∧ (V y.id).getLsbD j = true := by
      constructor
      · intro hne
        apply Classical.byContradiction
        intro hall
        apply hne
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        cases hx' : (V x.id).getLsbD i
        · rfl
        · exact Bool.eq_false_iff.2 fun hy' => hall ⟨i, hi, hx', hy'⟩
      · rintro ⟨j, hj, h1, h2⟩ heq
        have := congrArg (fun v => v.getLsbD j) heq
        simp only [BitVec.getLsbD_and, h1, h2, BitVec.getLsbD_zero] at this
        cases this
    rw [hor, hand]
    have hhead : ∀ (z : W .u64) (zs : List (W .u64)) (k : Nat), k < 64 →
        (valN (vs V (z :: zs))).testBit k = (V z.id).getLsbD k := fun z zs k hk64 => by
      rw [valN_testBit, vs_length, List.length_cons, decide_eq_true (by omega), Bool.true_and,
        show k / 64 = 0 by omega, show k % 64 = k by omega]
      rfl
    have htail : ∀ (z : W .u64) (zs : List (W .u64)) (k : Nat), k < 64 * zs.length →
        (valN (vs V (z :: zs))).testBit (k + 64) = (valN (vs V zs)).testBit k := fun z zs k hk => by
      rw [valN_testBit, valN_testBit, vs_length, vs_length, List.length_cons,
        decide_eq_true (by omega), decide_eq_true hk, Bool.true_and, Bool.true_and,
        show (k + 64) / 64 = k / 64 + 1 by omega, show (k + 64) % 64 = k % 64 by omega]
      rfl
    simp only [List.length_cons] at hlen ⊢
    constructor
    · rintro ((hacc' | ⟨j, hj, h1, h2⟩) | ⟨j, hj, h1, h2⟩)
      · exact .inl hacc'
      · exact .inr ⟨j, by omega, by rw [hhead x xs j hj]; exact h1, by rw [hhead y ys j hj]; exact h2⟩
      · exact .inr ⟨j + 64, by omega,
          by rw [htail x xs j hj]; exact h1,
          by rw [htail y ys j (by omega)]; exact h2⟩
    · rintro (hacc' | ⟨j, hj, h1, h2⟩)
      · exact .inl (.inl hacc')
      · by_cases h64 : j < 64
        · rw [hhead x xs j h64] at h1
          rw [hhead y ys j h64] at h2
          exact .inl (.inr ⟨j, h64, h1, h2⟩)
        · have hjEq : j = (j - 64) + 64 := by omega
          rw [hjEq, htail x xs (j - 64) (by omega)] at h1
          rw [hjEq, htail y ys (j - 64) (by omega)] at h2
          exact .inr ⟨j - 64, by omega, h1, h2⟩

theorem bwp_swapL {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {go old new : W .mask} :
    ∀ (ms is bs : List (W .u64)) {n : Nat} {es : ESt},
      go.id < n → old.id < n → new.id < n →
      IsMask (V old.id) → IsMask (V new.id) →
      Below ms n → Below is n → Below bs n →
      ms.length = is.length → is.length = bs.length →
      SemBWP mem sponge CallOk V g gVal n es (swapL go old new ms is bs) (fun o n' _ =>
        n ≤ n' ∧ Below o n' ∧ o.length = ms.length ∧
        ∀ j, j < 64 * ms.length →
          (valN (vs V o)).testBit j =
            if (V go.id).getLsbD 0 then
              if (valN (vs V bs)).testBit j then (V new.id).getLsbD 0
              else if (valN (vs V is)).testBit j then (V old.id).getLsbD 0
              else (valN (vs V ms)).testBit j
            else (valN (vs V ms)).testBit j)
  | [], [], [], n, es, _, _, _, _, _, _, _, _, _, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, fun _ h => absurd h (by simp)⟩
  | m :: ms, i :: is, b :: bs, n, es, hgo, hold, hnew, hmo, hmn, hbm, hbi, hbb, hl1, hl2 => by
    unfold swapL
    have hm : m.id < n := hbm m List.mem_cons_self
    have hi : i.id < n := hbi i List.mem_cons_self
    have hb : b.id < n := hbb b List.mem_cons_self
    mstep x hx
    mstep y hy
    mstep u hu
    mstep v hv
    mstep w hw
    mstep t ht
    mstep r hr
    refine (bwp_swapL ms is bs (by omega) (by omega) (by omega) hmo hmn
      (fun q hq => Nat.lt_of_lt_of_le (hbm q (List.mem_cons_of_mem _ hq)) (by omega))
      (fun q hq => Nat.lt_of_lt_of_le (hbi q (List.mem_cons_of_mem _ hq)) (by omega))
      (fun q hq => Nat.lt_of_lt_of_le (hbb q (List.mem_cons_of_mem _ hq)) (by omega))
      (by simpa using hl1) (by simpa using hl2)).step ?_
    intro rest n' _ _ ⟨hle, brest, lrest, hrest⟩
    refine .pure fun _ _ _ => ⟨by omega, fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · exact brest q hq, by simp [lrest], fun j hj => ?_⟩
    have hhead : ∀ (z : W .u64) (zs : List (W .u64)), j < 64 →
        (valN (vs V (z :: zs))).testBit j = (V z.id).getLsbD j := fun z zs hlt64 => by
      rw [valN_testBit, vs_length, List.length_cons,
        decide_eq_true (by omega), Bool.true_and,
        show j / 64 = 0 by omega, show j % 64 = j by omega]
      rfl
    by_cases h64 : j < 64
    · rw [hhead r rest h64, hhead b bs h64, hhead i is h64, hhead m ms h64, hr]
      cases hgb : (V go.id).getLsbD 0
      · rfl
      · simp only [ite_true, ht, hw, hv, hu, hy, hx, BitVec.getLsbD_xor, BitVec.getLsbD_and,
          isMask_bit _ hmo j h64, isMask_bit _ hmn j h64]
        cases (V b.id).getLsbD j <;> cases (V i.id).getLsbD j <;>
          cases (V m.id).getLsbD j <;> cases (V old.id).getLsbD 0 <;>
          cases (V new.id).getLsbD 0 <;> rfl
    · simp only [List.length_cons] at hl1 hl2
      have hj' : j - 64 < 64 * ms.length := by simp at hj; omega
      have h1 := hrest (j - 64) hj'
      have hshift : ∀ (z : W .u64) (zs : List (W .u64)), zs.length = ms.length →
          (valN (vs V (z :: zs))).testBit j = (valN (vs V zs)).testBit (j - 64) := fun z zs hzl => by
        rw [valN_testBit, valN_testBit, vs_length, vs_length, List.length_cons, hzl,
          decide_eq_true (by simp at hj; omega), decide_eq_true hj', Bool.true_and, Bool.true_and,
          show j / 64 = (j - 64) / 64 + 1 by omega, show j % 64 = (j - 64) % 64 by omega]
        rfl
      rw [hshift r rest lrest, hshift b bs (by omega), hshift i is (by omega), hshift m ms rfl]
      exact h1
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, hl1, _ => by simp at hl1
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hl1, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hl2 => by simp at hl2

theorem bwp_nextL {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {go : W .mask} :
    ∀ (l : List (W .u64)) {below : W .u64} {n : Nat} {es : ESt},
      go.id < n → below.id < n → Below l n →
      SemBWP mem sponge CallOk V g gVal n es (nextL go below l) (fun o n' _ =>
        n ≤ n' ∧ Below o n' ∧ o.length = l.length ∧
        ∀ j, j < 64 * l.length →
          (valN (vs V o)).testBit j =
            if (V go.id).getLsbD 0 then
              if j = 0 then (V below.id).getLsbD 63 else (valN (vs V l)).testBit (j - 1)
            else (valN (vs V l)).testBit j)
  | [], _, n, es, _, _, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, fun _ h => absurd h (by simp)⟩
  | x :: l, below, n, es, hgo, hbel, hbl => by
    unfold nextL
    have hx : x.id < n := hbl x List.mem_cons_self
    mstep a ha
    mstep b hb
    mstep y hy
    mstep r hr
    refine (bwp_nextL l (by omega) (by omega)
      (fun w hw => Nat.lt_of_lt_of_le (hbl w (List.mem_cons_of_mem _ hw)) (by omega))).step ?_
    intro rest n' _ _ ⟨hle, brest, lrest, hrest⟩
    refine .pure fun _ _ _ => ⟨by omega, fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact brest w hw, by simp [lrest], fun j hj => ?_⟩
    have hhead : ∀ (k : Nat) (z : W .u64) (zs : List (W .u64)), k < 64 →
        (valN (vs V (z :: zs))).testBit k = (V z.id).getLsbD k := fun k z zs hlt64 => by
      rw [valN_testBit, vs_length, List.length_cons,
        decide_eq_true (by omega), Bool.true_and,
        show k / 64 = 0 by omega, show k % 64 = k by omega]
      rfl
    by_cases h64 : j < 64
    · rw [hhead j r rest h64, hhead j x l h64, hr]
      cases hgb : (V go.id).getLsbD 0
      · rfl
      · simp only [ite_true, hy, ha, hb, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [hhead (j - 1) x l (by omega)]
          simp only [show (1 : UInt8).toNat = 1 from rfl, show (63 : UInt8).toNat = 63 from rfl,
            hj0, ite_false, h64, show ¬ (j < 1) by omega,
            decide_true, decide_false, Bool.not_false, Bool.true_and,
            BitVec.getLsbD_of_ge (V below.id) (63 + j) (by omega), Bool.xor_false]
    · have hj' : j - 64 < 64 * l.length := by simp at hj; omega
      have h1 := hrest (j - 64) hj'
      have hshift : ∀ (z : W .u64) (zs : List (W .u64)), zs.length = l.length →
          (valN (vs V (z :: zs))).testBit j = (valN (vs V zs)).testBit (j - 64) := fun z zs hzl => by
        rw [valN_testBit, valN_testBit, vs_length, vs_length, List.length_cons, hzl,
          decide_eq_true (by simp at hj; omega), decide_eq_true hj', Bool.true_and, Bool.true_and,
          show j / 64 = (j - 64) / 64 + 1 by omega, show j % 64 = (j - 64) % 64 by omega]
        rfl
      rw [hshift r rest lrest, hshift x l rfl, h1]
      cases hgb : (V go.id).getLsbD 0
      · rfl
      · simp only [show j ≠ 0 by omega, ite_false, ite_true]
        by_cases hj64 : j = 64
        · subst hj64
          simp only [Nat.sub_self, ite_true]
          exact (hhead 63 x l (by decide)).symm
        · simp only [show j - 64 ≠ 0 by omega, ite_false]
          rw [valN_testBit, valN_testBit, vs_length, vs_length, List.length_cons,
            decide_eq_true (by simp at hj; omega), decide_eq_true (by omega), Bool.true_and, Bool.true_and,
            show (j - 1) / 64 = (j - 64 - 1) / 64 + 1 by omega,
            show (j - 1) % 64 = (j - 64 - 1) % 64 by omega]
          rfl

/-! ## Encoding a `SampleInBall` polynomial as two disjoint 256-bit masks -/

/-- The polynomial encoded by positive mask `pos` and negative mask `neg`. -/
def maskPoly (pos neg : Nat) : Poly :=
  tab fun j => if pos.testBit j then 1 else if neg.testBit j then q - 1 else 0

/-- Two 256-bit masks never have both bits set at the same coefficient. -/
def MasksDisjoint (pos neg : Nat) : Prop :=
  ∀ j, j < 256 → ¬ (pos.testBit j = true ∧ neg.testBit j = true)

/-- The `n` bytes stored little-endian in `buf : List Word`. -/
def bufBytes (buf : List Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun k => UInt8.ofNat (valN buf / 2 ^ (8 * k) % 256)

theorem bufBytes_succ (buf : List Word) (n : Nat) :
    bufBytes buf (n + 1) =
      UInt8.ofNat (valN buf % 256) ::
        (List.range n).map (fun k => UInt8.ofNat (valN buf / 256 / 2 ^ (8 * k) % 256)) := by
  unfold bufBytes
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  match k with
  | 0 => simp
  | k + 1 =>
    simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    congr 1
    rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 + 8 * k = 8 * (k + 1) by omega]

private theorem sibStep_done (signs : Nat → Bool) (st : SibState) (h : st.i = 256) (b : Nat) :
    sibStep signs st b = st := by
  unfold sibStep
  rw [ite_eq_right (by omega)]

/-- Parameterized `sibStep` for arbitrary challenge Hamming weight `tau` (`49` for ML-DSA-65, `60` for ML-DSA-87). -/
def sibStepOf (tau : Nat) (signs : Nat → Bool) (st : SibState) (b : Nat) : SibState :=
  if st.i ≤ 255 ∧ b ≤ st.i then
    { i := st.i + 1
      c := tab fun x =>
        if x = b then (if signs (st.i + tau - 256) then q - 1 else 1)
        else if x = st.i then st.c.getD b 0 else st.c.getD x 0 }
  else st

theorem sibStepOf_49 : sibStepOf 49 = sibStep := rfl

/-- Parameterized `sampleInBall` for arbitrary `tau`. -/
def sampleInBallOf (tau blocks : Nat) (ctilde : List UInt8) : Option Poly :=
  let s := shake256 ctilde (136 * blocks)
  let st := (s.drop 8).foldl (fun st b => sibStepOf tau (byteBit s) st b.toNat) ⟨256 - tau, tab fun _ => 0⟩
  if st.i = 256 then some st.c else none

theorem sampleInBallOf_49 : sampleInBallOf 49 = sampleInBall := rfl

private theorem sibStepOf_done (tau : Nat) (signs : Nat → Bool) (st : SibState) (h : st.i = 256) (b : Nat) :
    sibStepOf tau signs st b = st := by
  unfold sibStepOf; simp [h]

private theorem foldl_sibStepOf_done (tau : Nat) (signs : Nat → Bool) (st : SibState) (h : st.i = 256) :
    ∀ bs : List UInt8, bs.foldl (fun s b => sibStepOf tau signs s b.toNat) st = st
  | [] => rfl
  | b :: bs => by simp only [List.foldl_cons, sibStepOf_done tau signs st h, foldl_sibStepOf_done tau signs st h bs]

/-- Parameterized Region 12 contract (`ballC_of tau`). -/
def ballC_of (tau : Nat) : RegionContract := fun mem iW nW cs ret =>
  256 - tau ≤ iW.toNat → iW.toNat < 256 → 0 < nW.toNat → nW.toNat ≤ 264 →
  MasksDisjoint (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4)) →
  (∀ j, j < 256 → (valN ((cs.drop 9).take 4)).testBit j = decide (j = iW.toNat)) →
  ∀ signsFn : Nat → Bool,
    (∀ k, k < 256 - iW.toNat → signsFn (iW.toNat + tau - 256 + k) = (cs.getD 0 0#64).toNat.testBit k) →
    let st := (bufBytes ((cs.drop 13).take 33) nW.toNat).foldl (fun s b => sibStepOf tau signsFn s b.toNat)
      ⟨iW.toNat, maskPoly (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4))⟩
    st.i = 256 ∧
    let pDg := recAt mem (mem ret).1
    let nDg := recAt mem (mem ret).2
    MasksDisjoint (valN pDg.words) (valN nDg.words) ∧
    maskPoly (valN pDg.words) (valN nDg.words) = st.c

/-- Region 12 contract (`ballC`) for ML-DSA-65 (`tau = 49`). -/
def ballC : RegionContract := ballC_of 49

private theorem maskPoly_swap (pos neg pos' neg' : Nat) (i b : Nat) (sgn : Bool)
    (hi : i < 256) (hb : b ≤ i) (hdisj : MasksDisjoint pos neg)
    (hpos : ∀ j, j < 256 → pos'.testBit j =
      if j = b then !sgn else if j = i then pos.testBit b else pos.testBit j)
    (hneg : ∀ j, j < 256 → neg'.testBit j =
      if j = b then sgn else if j = i then neg.testBit b else neg.testBit j) :
    MasksDisjoint pos' neg' ∧
    maskPoly pos' neg' =
      tab fun x => if x = b then (if sgn then q - 1 else 1)
        else if x = i then (maskPoly pos neg).getD b 0 else (maskPoly pos neg).getD x 0 := by
  constructor
  · intro j hj ⟨hp, hn⟩
    rw [hpos j hj] at hp
    rw [hneg j hj] at hn
    by_cases hjb : j = b
    · simp only [hjb, ite_true] at hp hn
      cases sgn <;> simp at hp hn
    · by_cases hji : j = i
      · have hib : i ≠ b := hji ▸ hjb
        simp only [hib, hji, ite_false, ite_true] at hp hn
        exact hdisj b (by omega) ⟨hp, hn⟩
      · simp only [hjb, hji, ite_false] at hp hn
        exact hdisj j hj ⟨hp, hn⟩
  · unfold maskPoly
    apply Dsig.Emit.MlDsa.ByteBridge.tab_congr
    intro x hx
    rw [hpos x hx, hneg x hx, tab_getD _ (by omega), tab_getD _ hx]
    by_cases hxb : x = b
    · simp only [hxb, ite_true]
      cases sgn <;> rfl
    · by_cases hxi : x = i
      · have hib : i ≠ b := hxi ▸ hxb
        simp only [hib, hxi, ite_false, ite_true]
      · simp only [hxb, hxi, ite_false]

set_option maxHeartbeats 600000 in
theorem ball_region_of (tau : Nat) (htauLe : tau ≤ 64) {book : SemBook} {sponge : SpongeRel}
    (K : BookContracts book) (h₁₂ : K 12 = ballC_of tau) :
    RegionSatisfiesContract book sponge K ballSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₂]
  unfold ballProg
  mstep i hi
  mstep n hn
  mstep signs hsigns
  mstep zero h0
  mstep one h1
  refine (bwp_lowW (k := 8) (by decide) (by widx)).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  mstep go hgo
  have hbLt : (V b.id).toNat < 256 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  refine (bwp_oneHotW (by widx) (by widx) (by widx) h1 h0 hbLt).step ?_
  intro hot _ _ _ ⟨_, bhot, lhot, hhot⟩
  refine (bwp_hasW (carried 1 4) hot (below_carried (by omega)) bhot (by widx) (by simp [carried, lhot])).step ?_
  intro pb _ _ _ ⟨_, bpb, hpb⟩
  refine (bwp_hasW (carried 5 4) hot (below_carried (by omega)) (Below.mono' bhot (by omega)) (by widx) (by simp [carried, lhot])).step ?_
  intro nb _ _ _ ⟨_, bnb, hnb⟩
  mstep pm hpm
  mstep nm hnm
  mstep minus hminus
  mstep plus hplus
  have hmPm : IsMask (V pm.id) := by rw [hpm]; exact isMask_maskOf _
  have hmNm : IsMask (V nm.id) := by rw [hnm]; exact isMask_maskOf _
  have hmMinus : IsMask (V minus.id) := by rw [hminus]; exact isMask_maskOf _
  have hmPlus : IsMask (V plus.id) := by rw [hplus, hminus, maskOf_not_eq]; exact isMask_maskOf _
  refine (bwp_swapL (carried 1 4) (carried 9 4) hot (by widx) (by widx) (by widx) hmPm hmPlus
    (below_carried (by omega)) (below_carried (by omega)) (Below.mono' bhot (by omega))
    rfl (by simp [carried, lhot])).step ?_
  intro pos' _ _ _ ⟨_, bpos', lpos', hpos'⟩
  refine (bwp_swapL (carried 5 4) (carried 9 4) hot (by widx) (by widx) (by widx) hmNm hmMinus
    (below_carried (by omega)) (below_carried (by omega)) (Below.mono' bhot (by omega))
    rfl (by simp [carried, lhot])).step ?_
  intro neg' _ _ _ ⟨_, bneg', lneg', hneg'⟩
  refine (bwp_nextL (carried 9 4) (by widx) (by widx) (below_carried (by omega))).step ?_
  intro at' _ _ _ ⟨_, bat', lat', hat'⟩
  mstep s₁ hs₁
  mstep signs' hsigns'
  mstep i₁ hi₁
  mstep i' hi'
  refine (bwp_shiftL (k := 8) (by decide) (carried 13 33) (below_carried (by omega))).step ?_
  intro buf _ _ _ ⟨_, bbuf, lbuf, hbuf⟩
  mstep n' hn'
  mstep full hfull
  mstep done hdone
  mstep more hmore
  mstep k hk
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  mstep some_ hsome
  mstep uReqSome hreqSome
  refine (bwp_callNextW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | ((hw | hw) | hw) | hw
    · widx
    · exact Nat.lt_of_lt_of_le (bpos' w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bneg' w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bat' w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bbuf w hw) (by omega))).weaken ?_
  intro r _ _ _ ⟨_, br, hcallMore, _⟩
  have bdw : ∀ {m : Nat} (l : List (W .u64)), l.length = 4 → Below l m → (ballProg.dw l).Lt m := fun {m} l hl hbl => by
    have hlt : ∀ idx, idx < 4 → (l.getD idx ⟨0⟩).id < m := fun idx hidx => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hbl _ (List.getElem_mem _)
    exact ⟨hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hlt 3 (by decide)⟩
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (allocD_bwp (bdw pos' lpos' (Below.mono' bpos' (by omega)))).step ?_
  intro x _ _ _ ⟨_, bx, hxAlloc⟩
  refine (allocD_bwp (bdw neg' lneg' (Below.mono' bneg' (by omega)))).step ?_
  intro y _ _ _ ⟨_, by_, hyAlloc⟩
  refine (bwp_consAllocW (by widx) (by widx)).weaken ?_
  intro e _ _ _ ⟨_, be, heAlloc, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, hret⟩
  intro hiGe hiLt hnPos hnLe hdisj hatM signsFn hsignsFn
  have ei : V i.id = a0 := hi.trans e0
  have en : V n.id = a1 := hn.trans e1
  have esigns : V signs.id = cs.getD 0 0#64 := hsigns.trans (hvc 0 (by decide))
  have hcar : ∀ off len, off + len ≤ 46 → vs V (carried off len) = (cs.drop off).take len := fun off len hle => by
    apply list_eq_of_getD (by simp [vs, carried]; omega)
    intro j hj
    have hjL : j < len := by simpa [vs, carried] using hj
    rw [vs_carried hjL, Nat.add_assoc, hvc (off + j) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjL, List.getElem?_drop]
  have hcarPos := hcar 1 4 (by decide)
  have hcarNeg := hcar 5 4 (by decide)
  have hcarAt := hcar 9 4 (by decide)
  have hcarBuf := hcar 13 33 (by decide)
  have hbEq : (V b.id).toNat = valN ((cs.drop 13).take 33) % 256 := by
    rw [hb, show (2 : Nat) ^ 8 = 256 by decide, hvc 13 (by decide),
      valN_low_mod ((cs.drop 13).take 33) (k := 8) (by decide)]
    simp [List.getD_eq_getElem?_getD]
  have hgoB : (V go.id).getLsbD 0 = decide ((V b.id).toNat ≤ a0.toNat) := by
    rw [hgo, ei, maskOf_getLsbD_zero]
  have hpmB : (V pm.id).getLsbD 0 = (valN ((cs.drop 1).take 4)).testBit (V b.id).toNat := by
    rw [hpm, maskOf_getLsbD_zero, Bool.eq_iff_iff, decide_eq_true_eq, hpb, h0, hcarPos]
    simp only [ne_eq, not_true_eq_false, false_or, carried, List.length_map, List.length_range]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      rw [hhot j hj, decide_eq_true_eq] at h2
      subst h2; exact h1
    · intro h1
      exact ⟨(V b.id).toNat, hbLt, h1, by rw [hhot _ hbLt]; simp⟩
  have hnmB : (V nm.id).getLsbD 0 = (valN ((cs.drop 5).take 4)).testBit (V b.id).toNat := by
    rw [hnm, maskOf_getLsbD_zero, Bool.eq_iff_iff, decide_eq_true_eq, hnb, h0, hcarNeg]
    simp only [ne_eq, not_true_eq_false, false_or, carried, List.length_map, List.length_range]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      rw [hhot j hj, decide_eq_true_eq] at h2
      subst h2; exact h1
    · intro h1
      exact ⟨(V b.id).toNat, hbLt, h1, by rw [hhot _ hbLt]; simp⟩
  have hminusB : (V minus.id).getLsbD 0 = (cs.getD 0 0#64).toNat.testBit 0 := by
    rw [hminus, esigns, maskOf_getLsbD_zero, BitVec.testBit_toNat]
  have hplusB : (V plus.id).getLsbD 0 = !(cs.getD 0 0#64).toNat.testBit 0 := by
    rw [hplus, hminus, maskOf_not_eq, maskOf_getLsbD_zero, esigns, BitVec.testBit_toNat]
  have hstep : MasksDisjoint (valN (vs V pos')) (valN (vs V neg')) ∧
      sibStepOf tau signsFn ⟨a0.toNat, maskPoly (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4))⟩
        (V b.id).toNat =
        ⟨(V i'.id).toNat, maskPoly (valN (vs V pos')) (valN (vs V neg'))⟩ := by
    have hi1N : (V i₁.id).toNat = a0.toNat + 1 := by
      rw [hi₁, ei, h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    by_cases hle : (V b.id).toNat ≤ a0.toNat
    · have hgoT : (V go.id).getLsbD 0 = true := by rw [hgoB, decide_eq_true hle]
      have hi'N : (V i'.id).toNat = a0.toNat + 1 := by rw [hi', hgoT]; simp [hi1N]
      have hsw := maskPoly_swap (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4))
        (valN (vs V pos')) (valN (vs V neg')) a0.toNat (V b.id).toNat
        ((cs.getD 0 0#64).toNat.testBit 0) hiLt hle hdisj
        (fun j hj => by
          have hp := hpos' j (by simpa [carried] using hj)
          rw [hgoT, hhot j hj, hcarAt, hatM j hj, hcarPos, hpmB, hplusB] at hp
          simpa using hp)
        (fun j hj => by
          have hn' := hneg' j (by simpa [carried] using hj)
          rw [hgoT, hhot j hj, hcarAt, hatM j hj, hcarNeg, hnmB, hminusB] at hn'
          simpa using hn')
      refine ⟨hsw.1, ?_⟩
      unfold sibStepOf
      dsimp only
      rw [ite_eq_left ⟨by omega, hle⟩]
      have hs0 := hsignsFn 0 (by omega)
      rw [Nat.add_zero] at hs0
      rw [hi'N, hs0, hsw.2]
    · have hgoF : (V go.id).getLsbD 0 = false := by rw [hgoB, decide_eq_false hle]
      have hi'N : (V i'.id).toNat = a0.toNat := by rw [hi', hgoF]; simp [ei]
      have hpeq : ∀ j, j < 256 → (valN (vs V pos')).testBit j = (valN ((cs.drop 1).take 4)).testBit j := fun j hj => by
        have := hpos' j (by simpa [carried] using hj); rw [hgoF, hcarPos] at this; simpa using this
      have hneq : ∀ j, j < 256 → (valN (vs V neg')).testBit j = (valN ((cs.drop 5).take 4)).testBit j := fun j hj => by
        have := hneg' j (by simpa [carried] using hj); rw [hgoF, hcarNeg] at this; simpa using this
      refine ⟨fun j hj ⟨hp', hn'⟩ => hdisj j hj ⟨(hpeq j hj).symm.trans hp', (hneq j hj).symm.trans hn'⟩, ?_⟩
      unfold sibStepOf
      dsimp only
      rw [ite_eq_right (fun h => hle h.2), hi'N]
      congr 1
      apply Dsig.Emit.MlDsa.ByteBridge.tab_congr
      intro j hj
      rw [hpeq j hj, hneq j hj]
  have hnNe : a1 ≠ 0#64 := by intro hz; rw [hz] at hnPos; exact absurd hnPos (by decide)
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, _⟩ := lanes_left hnNe en'
  rw [hl, bufBytes_succ, List.foldl_cons]
  have hbyte0 : (UInt8.ofNat (valN ((cs.drop 13).take 33) % 256)).toNat = (V b.id).toNat := by
    rw [hbEq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rw [hbyte0, hstep.2]
  have hdoneB : (V done.id).getLsbD 0 = decide ((V i'.id).toNat = 256) := by
    rw [hdone, hfull, maskOf_getLsbD_zero]
    by_cases h256 : (V i'.id).toNat = 256
    · simp only [h256, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [h256]; rfl)
    · simp only [h256, decide_false, decide_eq_false_iff_not]
      intro heq; exact h256 (by rw [heq]; rfl)
  by_cases h256 : (V i'.id).toNat = 256
  · have hdT : (V done.id).getLsbD 0 = true := by rw [hdoneB, decide_eq_true h256]
    have hmF : (V more.id).getLsbD 0 = false := by
      rw [hmore, hdone, hfull, maskOf_not_eq, maskOf_getLsbD_zero]
      have : decide (V i'.id = 256#64) = true := by
        rw [← maskOf_getLsbD_zero (decide (V i'.id = 256#64)), ← hfull, ← hdone, hdT]
      simp [this]
    have hxAlloc := hxAlloc (by simp [hdT])
    have hyAlloc := hyAlloc (by simp [hdT])
    have heAlloc := heAlloc (by simp [hdT])
    have hretEq : V ret.id = V e.id := by rw [hret, hmF]; simp only [Bool.false_eq_true, ite_false]
    rw [foldl_sibStepOf_done tau signsFn _ h256, hretEq, heAlloc]
    have hdwWords : ∀ l : List (W .u64), l.length = 4 →
        ((ballProg.dw l).v V).words = vs V l := fun l hl4 => by
      match l, hl4 with
      | [a, b, c, d], _ => rfl
    dsimp only [W.fromHashPtr]
    rw [hxAlloc, hyAlloc, hdwWords pos' (by simpa [carried] using lpos'),
      hdwWords neg' (by simpa [carried] using lneg')]
    exact ⟨h256, hstep.1, rfl⟩
  · have hdF : (V done.id).getLsbD 0 = false := by rw [hdoneB, decide_eq_false h256]
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, hdone, hfull, maskOf_not_eq, maskOf_getLsbD_zero]
      have : decide (V i'.id = 256#64) = false := by
        rw [← maskOf_getLsbD_zero (decide (V i'.id = 256#64)), ← hfull, ← hdone, hdF]
      simp [this]
    have hne0 : V n'.id ≠ 0#64 := by
      have h1 := hreqSome (by simp [hmT])
      rw [hsome, maskOf_getLsbD_zero, decide_eq_true_eq] at h1
      exact h1
    have hcall := hcallMore (by simp [hmT])
    have hrec := hcall rfl
    have hr12 : (cBall).toNat = 12 := rfl
    rw [hk, hr12, h₁₂] at hrec
    dsimp only at hrec
    have hretEq : V ret.id = V r.id := by rw [hret, hmT]; simp only [ite_true]
    rw [hretEq]
    have hlenPos : (vs V pos').length = 4 := by rw [vs_length, lpos']; rfl
    have hlenNeg : (vs V neg').length = 4 := by rw [vs_length, lneg']; rfl
    have hlenAt : (vs V at').length = 4 := by rw [vs_length, lat']; rfl
    have hlenBuf : (vs V buf).length = 33 := by rw [vs_length, lbuf]; rfl
    have hcs' : (signs' :: (pos' ++ neg' ++ at' ++ buf)).map (fun w => V w.id) =
        V signs'.id :: (vs V pos' ++ vs V neg' ++ vs V at' ++ vs V buf) := by
      simp [vs]
    rw [hcs'] at hrec
    have hd1 : ((V signs'.id :: (vs V pos' ++ vs V neg' ++ vs V at' ++ vs V buf)).drop 1).take 4 = vs V pos' := by
      simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc, List.take_left' hlenPos]
    have hd5 : ((V signs'.id :: (vs V pos' ++ vs V neg' ++ vs V at' ++ vs V buf)).drop 5).take 4 = vs V neg' := by
      simp only [List.drop_succ_cons, List.append_assoc]
      rw [← hlenPos, List.drop_left, hlenPos, List.take_left' hlenNeg]
    have hd9 : ((V signs'.id :: (vs V pos' ++ vs V neg' ++ vs V at' ++ vs V buf)).drop 9).take 4 = vs V at' := by
      simp only [List.drop_succ_cons]
      have h8 : (vs V pos' ++ vs V neg').length = 8 := by simp [hlenPos, hlenNeg]
      rw [show vs V pos' ++ vs V neg' ++ vs V at' ++ vs V buf = (vs V pos' ++ vs V neg') ++ (vs V at' ++ vs V buf) by simp [List.append_assoc],
        ← h8, List.drop_left, List.take_left' hlenAt]
    have hd13 : ((V signs'.id :: (vs V pos' ++ vs V neg' ++ vs V at' ++ vs V buf)).drop 13).take 33 = vs V buf := by
      simp only [List.drop_succ_cons]
      have h12 : (vs V pos' ++ vs V neg' ++ vs V at').length = 12 := by simp [hlenPos, hlenNeg, hlenAt]
      rw [← h12, List.drop_left, List.take_of_length_le (by omega)]
    have hi'Range : 256 - tau ≤ (V i'.id).toNat ∧ (V i'.id).toNat < 256 := by
      have hi1N : (V i₁.id).toNat = a0.toNat + 1 := by
        rw [hi₁, ei, h1, BitVec.toNat_add]
        have : (1#64 : Word).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hi'] at h256 ⊢
      cases hgb : (V go.id).getLsbD 0
      · simp only [hgb, Bool.false_eq_true, ↓reduceIte, ei] at h256 ⊢; omega
      · simp only [hgb, ↓reduceIte, hi1N] at h256 ⊢; omega
    have hn'Pos : 0 < (V n'.id).toNat := by
      apply Classical.byContradiction
      intro hle0
      have hz0 : (V n'.id).toNat = 0 := by omega
      exact hne0 (BitVec.eq_of_toNat_eq hz0)
    have hat'Ok : ∀ j, j < 256 → (valN (vs V at')).testBit j = decide (j = (V i'.id).toNat) := by
      intro j hj
      have h1' := hat' j (by simpa [carried] using hj)
      rw [hcarAt, h0, BitVec.getLsbD_zero] at h1'
      rw [h1', hi']
      have hi1N : (V i₁.id).toNat = a0.toNat + 1 := by
        rw [hi₁, ei, h1, BitVec.toNat_add]
        have : (1#64 : Word).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      cases (V go.id).getLsbD 0
      · simp only [Bool.false_eq_true, ↓reduceIte, ei]; exact hatM j hj
      · simp only [↓reduceIte, hi1N]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp only [hj0, ↓reduceIte, hatM (j - 1) (by omega)]
          by_cases heq : j = a0.toNat + 1 <;> simp [heq, show j - 1 = a0.toNat ↔ j = a0.toNat + 1 by omega]
    have hsigns'Ok : ∀ k, k < 256 - (V i'.id).toNat →
        signsFn ((V i'.id).toNat + tau - 256 + k) = (V signs'.id).toNat.testBit k := by
      intro k hk
      have hi1N : (V i₁.id).toNat = a0.toNat + 1 := by
        rw [hi₁, ei, h1, BitVec.toNat_add]
        have : (1#64 : Word).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsigns']
      rw [hi'] at hk ⊢
      cases hgb : (V go.id).getLsbD 0
      · simp only [hgb, Bool.false_eq_true, ↓reduceIte, esigns, ei] at hk ⊢
        exact hsignsFn k hk
      · simp only [hgb, ↓reduceIte, hs₁, esigns, hi1N] at hk ⊢
        rw [BitVec.toNat_ushiftRight, show (1 : UInt8).toNat = 1 from rfl, Nat.testBit_shiftRight,
          Nat.add_comm 1 k, show a0.toNat + 1 + tau - 256 + k = a0.toNat + tau - 256 + (k + 1) by omega]
        exact hsignsFn (k + 1) (by omega)
    have hres := hrec hi'Range.1 hi'Range.2 hn'Pos (by omega)
      (by rw [hd1, hd5]; exact hstep.1)
      (by rw [hd9]; exact hat'Ok)
      signsFn (by simpa [List.getD_cons_zero] using hsigns'Ok)
    simp only [hd1, hd5, hd13] at hres
    have hbufEq : bufBytes (vs V buf) (V n'.id).toNat =
        (List.range (V n'.id).toNat).map (fun k => UInt8.ofNat (valN ((cs.drop 13).take 33) / 256 / 2 ^ (8 * k) % 256)) := by
      unfold bufBytes
      rw [hbuf, hcarBuf]
    rw [hbufEq] at hres
    exact hres

theorem ball_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁₂ : K 12 = ballC) :
    RegionSatisfiesContract book sponge K ballSrc :=
  ball_region_of 49 (by decide) K h₁₂

private theorem ballC_of_elim {tau : Nat} {mem : Heap} {iW nW : Word} {cs : List Word} {ret : Word}
    (hball : ballC_of tau mem iW nW cs ret)
    (hi1 : 256 - tau ≤ iW.toNat) (hi2 : iW.toNat < 256) (hn1 : 0 < nW.toNat) (hn2 : nW.toNat ≤ 264)
    (hd : MasksDisjoint (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4)))
    (hat : ∀ j, j < 256 → (valN ((cs.drop 9).take 4)).testBit j = decide (j = iW.toNat))
    (signsFn : Nat → Bool)
    (hs : ∀ k, k < 256 - iW.toNat → signsFn (iW.toNat + tau - 256 + k) = (cs.getD 0 0#64).toNat.testBit k)
    {bytes : List UInt8} (hb : bytes = bufBytes ((cs.drop 13).take 33) nW.toNat)
    {p0 : Poly} (hp : maskPoly (valN ((cs.drop 1).take 4)) (valN ((cs.drop 5).take 4)) = p0) :
    (bytes.foldl (fun s b => sibStepOf tau signsFn s b.toNat) ⟨iW.toNat, p0⟩).i = 256 ∧
    MasksDisjoint (valN (recAt mem (mem ret).1).words) (valN (recAt mem (mem ret).2).words) ∧
    maskPoly (valN (recAt mem (mem ret).1).words) (valN (recAt mem (mem ret).2).words) =
      (bytes.foldl (fun s b => sibStepOf tau signsFn s b.toNat) ⟨iW.toNat, p0⟩).c := by
  have h := hball hi1 hi2 hn1 hn2 hd hat signsFn hs
  dsimp only at h
  rwa [← hb, hp] at h

/-- Applying `ballC_of tau` to the 2-block SHAKE256 stream of `ctilde` yields `sampleInBallOf tau 2 ctilde = some c`. -/
theorem ballC_of_to_sampleInBall {tau : Nat} (htauPos : 0 < tau) (htauLe : tau ≤ 64)
    {hot : Word} (hhot : ∀ j, j < 64 → hot.getLsbD j = decide (j = (256 - tau) % 64))
    {mem : Heap} {o₀ o₁ ret : Word} {ctilde : List UInt8}
    (hstream : ∀ k j, k < 2 → j < 136 →
      (shake256 ctilde (136 * 2)).getD (136 * k + j) 0 =
        wordByte (wd mem (if k = 0 then o₀ else o₁) (j / 8)) (j % 8))
    (hball : ballC_of tau mem (w64 (256 - tau)) 264#64
      (wd mem o₀ 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, hot] ++
        (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17)) ret) :
    let pDg := recAt mem (mem ret).1
    let nDg := recAt mem (mem ret).2
    MasksDisjoint (valN pDg.words) (valN nDg.words) ∧
    sampleInBallOf tau 2 ctilde = some (maskPoly (valN pDg.words) (valN nDg.words)) := by
  let cs := wd mem o₀ 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, hot] ++
    (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17)
  have hcs0 : cs.getD 0 0#64 = wd mem o₀ 0 := rfl
  have hpos0 : (cs.drop 1).take 4 = [0#64, 0#64, 0#64, 0#64] := rfl
  have hneg0 : (cs.drop 5).take 4 = [0#64, 0#64, 0#64, 0#64] := rfl
  have hat0 : (cs.drop 9).take 4 = [0#64, 0#64, 0#64, hot] := rfl
  have hbuf0 : (cs.drop 13).take 33 = wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17 := by
    have hlen : (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17).length = 33 := by simp [wordsAt_length]
    change (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17).take 33 = _
    rw [List.take_of_length_le (by omega)]
  have hatBit : ∀ j, j < 256 → (valN [0#64, 0#64, 0#64, hot]).testBit j = decide (j = 256 - tau) := by
    intro j hj
    rw [valN_testBit]
    simp only [List.length_cons, List.length_nil, show j < 64 * 4 by omega, decide_true, Bool.true_and]
    have : j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 ∨ j / 64 = 3 := by omega
    rcases this with h' | h' | h' | h'
    · simp [h', show j ≠ 256 - tau by omega]
    · simp [h', show j ≠ 256 - tau by omega]
    · simp [h', show j ≠ 256 - tau by omega]
    · simp only [h', List.getD_cons_succ, List.getD_cons_zero]
      have h64 : j % 64 < 64 := Nat.mod_lt _ (by decide)
      rw [hhot (j % 64) h64]
      by_cases heq : j = 256 - tau <;> simp [heq, show j % 64 = (256 - tau) % 64 ↔ j = 256 - tau by omega]
  have hsigns : ∀ k, k < 256 - (256 - tau) →
      byteBit (shake256 ctilde (136 * 2)) ((256 - tau) + tau - 256 + k) = (wd mem o₀ 0).toNat.testBit k := by
    intro k hk
    unfold byteBit
    rw [show 256 - tau + tau - 256 + k = k by omega]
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
    rw [hpos0, hneg0, hzeroVal]
    unfold maskPoly
    apply Dsig.Emit.MlDsa.ByteBridge.tab_congr
    intro j _; simp [Nat.zero_testBit]
  have hstart : (w64 (256 - tau)).toNat = 256 - tau := by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hres' := ballC_of_elim hball (by omega) (by omega) (by decide) (by decide)
    (by rw [hpos0, hneg0, hzeroVal]; intro j _ ⟨h, _⟩; simp [Nat.zero_testBit] at h)
    (by rw [hat0, hstart]; exact hatBit)
    (byteBit (shake256 ctilde (136 * 2)))
    (by rw [hcs0, hstart]; exact hsigns)
    hdrop hzeroPoly
  rw [hstart] at hres'
  refine ⟨hres'.2.1, ?_⟩
  unfold sampleInBallOf
  rw [ite_eq_left hres'.1, hres'.2.2]

/-- Applying `ballC` to the 2-block SHAKE256 stream of `ctilde` yields `sampleInBall 2 ctilde = some c`. -/
theorem ballC_to_sampleInBall {mem : Heap} {o₀ o₁ ret : Word} {ctilde : List UInt8}
    (hstream : ∀ k j, k < 2 → j < 136 →
      (shake256 ctilde (136 * 2)).getD (136 * k + j) 0 =
        wordByte (wd mem (if k = 0 then o₀ else o₁) (j / 8)) (j % 8))
    (hball : ballC mem 207#64 264#64
      (wd mem o₀ 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, 0x8000#64] ++
        (wordsAt mem o₀ 1 16 ++ wordsAt mem o₁ 0 17)) ret) :
    let pDg := recAt mem (mem ret).1
    let nDg := recAt mem (mem ret).2
    MasksDisjoint (valN pDg.words) (valN nDg.words) ∧
    sampleInBall 2 ctilde = some (maskPoly (valN pDg.words) (valN nDg.words)) :=
  ballC_of_to_sampleInBall (tau := 49) (by decide) (by decide)
    (hot := 0x8000#64) (by intro j hj; revert j; decide) hstream hball

#assert_std_axioms ball_region_of ball_region ballC_of_to_sampleInBall ballC_to_sampleInBall

end PanZk.Zkvm.MlDsaBook
