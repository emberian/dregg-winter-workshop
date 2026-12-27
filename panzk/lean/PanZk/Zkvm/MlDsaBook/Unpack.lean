-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.ShakeBridge
import PanZk.Zkvm.MlDsaBook.Ntt

/-!
# Unpacking and `ExpandA` regions of `MlDsaBook`

Region contracts and `SemBookWP` soundness proofs for:
* Region `6` (`chalSrc`): expanding the 256-bit challenge masks into `c` (`{0, 1, q - 1}`);
* Regions `8` & `7` (`fieldSrc`, `unpackSrc`): unpacking 10-bit `t1` from `pk` scaled by `2^13`;
* Regions `11`, `10`, `9` (`rejectSrc`, `blockSrc`, `expandSrc`): SHAKE128 rejection sampling for
  the 30 polynomials of `A_hat = ExpandA(rho)` (`expand_to_expandA`).
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open Dsig.Emit.MlDsa (q readBits pkT1 rejNttPoly expandA shake128 shakePad kRows lCols)

set_option autoImplicit false

/-! ## Multi-word bit indexing (`valN`, `wordsAt`, `readBits`) -/

/-- `m` consecutive 64-bit words of the array at cell `p` starting at word offset `off`. -/
def wordsAt (mem : Heap) (p : Word) (off m : Nat) : List Word :=
  (List.range m).map fun i => wd mem p (off + i)

theorem wordsAt_length (mem : Heap) (p : Word) (off m : Nat) :
    (wordsAt mem p off m).length = m := by
  simp [wordsAt]

theorem wordsAt_getD (mem : Heap) (p : Word) (off m i : Nat) (hi : i < m) :
    (wordsAt mem p off m).getD i 0#64 = wd mem p (off + i) := by
  simp [wordsAt, List.getD_eq_getElem?_getD, hi]

theorem valN_testBit : ∀ (l : List Word) (b : Nat),
    (valN l).testBit b = (decide (b < 64 * l.length) && (l.getD (b / 64) 0#64).getLsbD (b % 64))
  | [], b => by simp [valN, Nat.zero_testBit]
  | x :: l, b => by
    have hval : valN (x :: l) = 2 ^ 64 * valN l + x.toNat := by
      simp only [valN]; omega
    rw [hval, Nat.testBit_two_pow_mul_add _ x.isLt]
    by_cases h64 : b < 64
    · simp only [h64, ite_true, List.length_cons, show b < 64 * (l.length + 1) by omega,
        decide_true, Bool.true_and, show b / 64 = 0 by omega, List.getD_cons_zero,
        show b % 64 = b by omega, BitVec.testBit_toNat]
    · simp only [h64, ite_false, valN_testBit l (b - 64), List.length_cons]
      have h1 : decide (b - 64 < 64 * l.length) = decide (b < 64 * (l.length + 1)) := by
        by_cases h : b < 64 * (l.length + 1) <;> simp [h, show b - 64 < 64 * l.length ↔ b < 64 * (l.length + 1) by omega]
      rw [h1, show (b - 64) % 64 = b % 64 by omega,
        show b / 64 = (b - 64) / 64 + 1 by omega, List.getD_cons_succ]

theorem valN_div_mod_testBit (l : List Word) (shift width k : Nat) :
    ((valN l / 2 ^ shift) % 2 ^ width).testBit k =
      (decide (k < width) && (valN l).testBit (shift + k)) := by
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem valN_low_mod (l : List Word) {k : Nat} (hk : k ≤ 64) :
    valN l % 2 ^ k = (l.getD 0 0#64).toNat % 2 ^ k := by
  cases l with
  | nil => simp [valN]
  | cons x l =>
    simp only [valN, List.getD_cons_zero]
    have hdvd : 2 ^ k ∣ 18446744073709551616 := by
      rw [show (18446744073709551616 : Nat) = 2 ^ 64 by decide]
      exact Nat.pow_dvd_pow 2 hk
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem list_eq_of_getD {l₁ l₂ : List Word} (hl : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁.getD i 0#64 = l₂.getD i 0#64) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i hi1 hi2
  have := h i hi1
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using this

theorem readBits_eq_of_testBit (bs : Array UInt8) (off width v : Nat) (hv : v < 2 ^ width)
    (h : ∀ k, k < width →
      v.testBit k = (bs.getD ((off + k) / 8) 0).toNat.testBit ((off + k) % 8)) :
    readBits bs off width = v := by
  unfold readBits
  rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_congr width _
    (fun k => (if v.testBit k then 1 else 0) <<< k) (fun k hk => by
      rw [Dsig.Emit.MlDsa.ByteBridge.shiftRight_mod_two, h k hk]),
    Dsig.Emit.MlDsa.ByteBridge.sumRange_testBit, Nat.mod_eq_of_lt hv]

/-- `readBits` on `arrBytes mem base len` agrees with `(valN (wordsAt mem p wOff m) / 2^bitOff) % 2^width`
when `p = base + w64 cOff` and `off = 64 * (2 * cOff + wOff) + bitOff`. -/
theorem readBits_arrBytes_eq_valN (mem : Heap) (base : Word) (len cOff wOff m bitOff width : Nat)
    (hfitM : bitOff + width ≤ 64 * m)
    (hfitL : (64 * (2 * cOff + wOff) + bitOff + width + 7) / 8 ≤ len) :
    readBits (arrBytes mem base len).toArray (64 * (2 * cOff + wOff) + bitOff) width =
      valN (wordsAt mem (base + w64 cOff) wOff m) / 2 ^ bitOff % 2 ^ width := by
  apply readBits_eq_of_testBit _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro k hk
  rw [valN_div_mod_testBit, decide_eq_true hk, Bool.true_and, valN_testBit, wordsAt_length,
    decide_eq_true (by omega), Bool.true_and, wordsAt_getD _ _ _ _ _ (by omega), wd_shift]
  rw [Dsig.Emit.MlDsa.ByteBridge.toArray_getD, arrBytes_getD _ _ _ _ (by omega), wordByte_testBit,
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
  congr 1
  · congr 1; omega
  · omega

theorem vs_take (V : Nat → Word) (l : List (W .u64)) (k : Nat) :
    vs V (l.take k) = (vs V l).take k := List.map_take

theorem vs_drop (V : Nat → Word) (l : List (W .u64)) (k : Nat) :
    vs V (l.drop k) = (vs V l).drop k := List.map_drop

/-! ## Region 6: `chal` (challenge polynomial from two 256-bit masks) -/

/-- `1`, `q - 1`, or `0` from the positive and negative mask bits. -/
def signWord (pBit nBit : Bool) : Word :=
  if pBit then 1#64 else if nBit then 8380416#64 else 0#64

theorem bwp_signW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {one minus zero p n : W .u64} {m : Nat} {es : ESt}
    (ho : one.id < m) (hm : minus.id < m) (hz : zero.id < m) (hp : p.id < m) (hn : n.id < m)
    (e1 : V one.id = 1#64) (em : V minus.id = 8380416#64) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal m es (signW one minus zero p n) (fun o m' _ =>
      m < m' ∧ o.id < m' ∧ V o.id = signWord ((V p.id).getLsbD 0) ((V n.id).getLsbD 0)) := by
  unfold signW
  mstep a ha
  mstep b hb
  mstep c hc
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro o m' _ _ ⟨_, bo, _, hval⟩
  refine ⟨by omega, bo, ?_⟩
  rw [hval, ha, hc, hb, e1, em, e0, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
  rfl

def chalC : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → ∀ k, k < n.toNat →
    (mem (p + w64 k)).1 = signWord ((valN (cs.take 2)).testBit k) ((valN ((cs.drop 4).take 2)).testBit k) ∧
    (mem (p + w64 k)).2 = signWord ((valN ((cs.drop 2).take 2)).testBit k) ((valN ((cs.drop 6).take 2)).testBit k)

theorem chal_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₆ : K 6 = chalC) :
    RegionSatisfiesContract book sponge K chalSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₆]
  unfold chalProg
  mstep p hp
  mstep n hn
  mstep zero h0
  mstep one h1
  mstep minus hminus
  mstep c hc
  refine (bwp_signW (by widx) (by widx) (by widx) (by widx) (by widx) h1 hminus h0).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (bwp_signW (by widx) (by widx) (by widx) (by widx) (by widx) h1 hminus h0).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  mstep uReq1 hreq1
  mstep uReq2 hreq2
  refine (bwp_shiftL (k := 1) (by decide) (carried 0 2) (below_carried (by omega))).step ?_
  intro p₀ _ _ _ ⟨_, bp0, lp0, hp0⟩
  refine (bwp_shiftL (k := 1) (by decide) (carried 2 2) (below_carried (by omega))).step ?_
  intro p₁ _ _ _ ⟨_, bp1, lp1, hp1⟩
  refine (bwp_shiftL (k := 1) (by decide) (carried 4 2) (below_carried (by omega))).step ?_
  intro n₀ _ _ _ ⟨_, bn0, ln0, hn0⟩
  refine (bwp_shiftL (k := 1) (by decide) (carried 6 2) (below_carried (by omega))).step ?_
  intro n₁ _ _ _ ⟨_, bn1, ln1, hn1⟩
  mstep p' hp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | (hw | hw)
    · exact Nat.lt_of_lt_of_le (bp0 w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bp1 w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bn0 w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bn1 w hw) (by omega)) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  have hcar : ∀ i, i + 2 ≤ 8 → vs V (carried i 2) = (cs.drop i).take 2 := fun i hi => by
    apply list_eq_of_getD (by simp [vs, carried]; omega)
    intro j hj
    have hj2 : j < 2 := by simpa [vs, carried] using hj
    rw [vs_carried hj2, Nat.add_assoc, hvc (i + j) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj2, List.getElem?_drop]
  have hbit0 : ∀ (l : List Word), l.length = 2 → (valN l).testBit 0 = (l.getD 0 0#64).getLsbD 0 := fun l hl2 => by
    rw [valN_testBit, hl2]; simp
  intro k hk
  match k with
  | 0 =>
    dsimp only [W.toConsPtr] at hc
    rw [show a0 + w64 0 = a0 by simp [w64], ← ep, ← hc.1, ← hc.2, hreq1, hreq2, ha, hb]
    have e2 : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
    have e4 : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
    have e6 : V 6 = cs.getD 4 0#64 := hvc 4 (by decide)
    have e8 : V 8 = cs.getD 6 0#64 := hvc 6 (by decide)
    rw [hbit0 _ (by simp [hcs]), hbit0 _ (by simp [hcs]), hbit0 _ (by simp [hcs]), hbit0 _ (by simp [hcs])]
    simp [e2, e4, e6, e8, List.getD_eq_getElem?_getD]
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr6 : (cChal).toNat = 6 := rfl
    rw [hr6, h₆] at hrec
    dsimp only at hrec
    have hres := hrec hne0 k (by omega)
    have hp'eq : V p'.id + w64 k = a0 + w64 (k + 1) := by
      rw [hp', ep, show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
    rw [hp'eq] at hres
    have l0 : (vs V p₀).length = 2 := by rw [vs_length, lp0]; rfl
    have l1 : (vs V p₁).length = 2 := by rw [vs_length, lp1]; rfl
    have l2 : (vs V n₀).length = 2 := by rw [vs_length, ln0]; rfl
    have l3 : (vs V n₁).length = 2 := by rw [vs_length, ln1]; rfl
    have hcs' : vs V (p₀ ++ p₁ ++ (n₀ ++ n₁)) = vs V p₀ ++ vs V p₁ ++ (vs V n₀ ++ vs V n₁) := by
      simp [vs_append]
    rw [hcs'] at hres
    have ht0 : (vs V p₀ ++ vs V p₁ ++ (vs V n₀ ++ vs V n₁)).take 2 = vs V p₀ := by
      rw [List.append_assoc, List.take_left' l0]
    have ht1 : ((vs V p₀ ++ vs V p₁ ++ (vs V n₀ ++ vs V n₁)).drop 2).take 2 = vs V p₁ := by
      rw [List.append_assoc, List.drop_left' l0, List.take_left' l1]
    have ht2 : ((vs V p₀ ++ vs V p₁ ++ (vs V n₀ ++ vs V n₁)).drop 4).take 2 = vs V n₀ := by
      rw [List.drop_left' (by simp [l0, l1] : (vs V p₀ ++ vs V p₁).length = 4),
        List.take_left' l2]
    have ht3 : ((vs V p₀ ++ vs V p₁ ++ (vs V n₀ ++ vs V n₁)).drop 6).take 2 = vs V n₁ := by
      rw [show vs V p₀ ++ vs V p₁ ++ (vs V n₀ ++ vs V n₁) = (vs V p₀ ++ vs V p₁ ++ vs V n₀) ++ vs V n₁ by simp [List.append_assoc],
        List.drop_left' (by simp [l0, l1, l2]), List.take_of_length_le (by omega)]
    rw [ht0, ht1, ht2, ht3, hp0, hp1, hn0, hn1, hcar 0 (by decide), hcar 2 (by decide),
      hcar 4 (by decide), hcar 6 (by decide)] at hres
    simp only [List.drop_zero, Nat.pow_one] at hres
    have hdiv2 : ∀ x : Nat, (x / 2).testBit k = x.testBit (k + 1) := fun x => by
      rw [show (2 : Nat) = 2 ^ 1 by rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        Nat.add_comm]
    rw [hdiv2, hdiv2, hdiv2, hdiv2] at hres
    exact hres

/-- `chalC` on `pos.wires ++ neg.wires` (`n = 128`) expands every coefficient `j < 256` of `p`. -/
theorem chalC_poly {mem : Heap} {p : Word} {pos neg : List Word}
    (hpl : pos.length = 4) (hnl : neg.length = 4)
    (h : chalC mem p 128#64 (pos ++ neg) 0#64) :
    ∀ j, j < 256 →
      polyVal mem p j = signWord ((valN pos).testBit j) ((valN neg).testBit j) := by
  have hall := h (by decide)
  have hsplit : ∀ (l : List Word), l.length = 4 → ∀ j, j < 128 →
      (valN (l.take 2)).testBit j = (valN l).testBit j ∧
      (valN ((l.drop 2).take 2)).testBit j = (valN l).testBit (j + 128) := by
    intro l hl4 j hj
    rw [valN_testBit, valN_testBit, valN_testBit, valN_testBit]
    simp only [List.length_take, List.length_drop, hl4, show min 2 4 = 2 by decide,
      show 4 - 2 = 2 by decide, show min 2 2 = 2 by decide, show j < 64 * 2 by omega,
      show j < 64 * 4 by omega, show j + 128 < 64 * 4 by omega, decide_true, Bool.true_and]
    constructor
    · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show j / 64 < 2 by omega)]
    · rw [show (j + 128) / 64 = j / 64 + 2 by omega, show (j + 128) % 64 = j % 64 by omega]
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show j / 64 < 2 by omega),
        List.getElem?_drop, Nat.add_comm 2 (j / 64)]
  have ht0 : (pos ++ neg).take 2 = pos.take 2 := by
    rw [List.take_append_of_le_length (by omega)]
  have ht1 : ((pos ++ neg).drop 2).take 2 = (pos.drop 2).take 2 := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hpl])]
  have ht2 : ((pos ++ neg).drop 4).take 2 = neg.take 2 := by
    rw [List.drop_left' hpl]
  have ht3 : ((pos ++ neg).drop 6).take 2 = (neg.drop 2).take 2 := by
    rw [show (6 : Nat) = pos.length + 2 by omega, ← List.drop_drop, List.drop_left]
  intro j hj
  by_cases h128 : j < 128
  · have h1 := (hall j h128).1
    rw [ht0, ht2, (hsplit pos hpl j h128).1, (hsplit neg hnl j h128).1] at h1
    rw [polyVal_lo mem p h128, h1]
  · have hsub : j - 128 < 128 := by omega
    have h2 := (hall (j - 128) hsub).2
    rw [ht1, ht3, (hsplit pos hpl (j - 128) hsub).2, (hsplit neg hnl (j - 128) hsub).2,
      show j - 128 + 128 = j by omega] at h2
    rw [show j = (j - 128) + 128 by omega, polyVal_hi mem p hsub, show j - 128 + 128 = j by omega, h2]

/-! ## Regions 8 & 7: `field` and `unpack` (10-bit `t1` from `pk`, scaled by `2^13`) -/

theorem bwp_tenW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {x : W .u64} {n : Nat} {es : ESt} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (tenW x) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ V o.id = w64 (((V x.id).toNat % 1024) * 8192)) := by
  unfold tenW
  mstep a ha
  refine (SemBWP.of_semWP (wp_shrW (by widx))).weaken ?_
  intro o n' _ _ ⟨_, bo, _, ho⟩
  refine ⟨by omega, bo, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [ho, ha, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show (54 : UInt8).toNat = 54 from rfl, show (41 : UInt8).toNat = 41 from rfl,
    w64, BitVec.toNat_ofNat]
  have h1 : (V x.id).toNat * 2 ^ 54 % 2 ^ 64 = (V x.id).toNat % 1024 * 2 ^ 54 := by
    rw [show (2 : Nat) ^ 64 = 1024 * 2 ^ 54 by decide, Nat.mul_mod_mul_right]
  rw [h1, show (2 : Nat) ^ 54 = 8192 * 2 ^ 41 by decide, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos 41)]
  exact (Nat.mod_eq_of_lt (by
    have h1024 := Nat.mod_lt (V x.id).toNat (by decide : 0 < 1024)
    omega)).symm

def fieldC : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → ∀ k, k < n.toNat →
    (mem (p + w64 k)).1 = w64 ((valN (cs.take 5) / 2 ^ (10 * k) % 1024) * 8192) ∧
    (mem (p + w64 k)).2 = w64 ((valN ((cs.drop 5).take 5) / 2 ^ (10 * k) % 1024) * 8192)

theorem field_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₈ : K 8 = fieldC) :
    RegionSatisfiesContract book sponge K fieldSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₈]
  unfold fieldProg
  mstep p hp
  mstep n hn
  mstep zero h0
  mstep one h1
  mstep c hc
  refine (bwp_tenW (by widx)).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (bwp_tenW (by widx)).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  mstep uReq1 hreq1
  mstep uReq2 hreq2
  refine (bwp_shiftL (k := 10) (by decide) (carried 0 5) (below_carried (by omega))).step ?_
  intro x _ _ _ ⟨_, bx, lx, hx⟩
  refine (bwp_shiftL (k := 10) (by decide) (carried 5 5) (below_carried (by omega))).step ?_
  intro y _ _ _ ⟨_, by_, ly, hy⟩
  mstep p' hp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (bx w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (by_ w hw) (by omega)) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  have hcar : ∀ i, i + 5 ≤ 10 → vs V (carried i 5) = (cs.drop i).take 5 := fun i hi => by
    apply list_eq_of_getD (by simp [vs, carried]; omega)
    intro j hj
    have hj5 : j < 5 := by simpa [vs, carried] using hj
    rw [vs_carried hj5, Nat.add_assoc, hvc (i + j) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj5, List.getElem?_drop]
  intro k hk
  match k with
  | 0 =>
    dsimp only [W.toConsPtr] at hc
    rw [show a0 + w64 0 = a0 by simp [w64], ← ep, ← hc.1, ← hc.2, hreq1, hreq2, ha, hb,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.div_one]
    have e2 : V 2 = (cs.take 5).getD 0 0#64 := by rw [hvc 0 (by decide)]; simp [List.getD_eq_getElem?_getD]
    have e7 : V 7 = ((cs.drop 5).take 5).getD 0 0#64 := by rw [hvc 5 (by decide)]; simp [List.getD_eq_getElem?_getD]
    rw [e2, e7, ← valN_low_mod (cs.take 5) (k := 10) (by decide),
      ← valN_low_mod ((cs.drop 5).take 5) (k := 10) (by decide)]
    exact ⟨rfl, rfl⟩
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr8 : (cField).toNat = 8 := rfl
    rw [hr8, h₈] at hrec
    dsimp only at hrec
    have hres := hrec hne0 k (by omega)
    have hp'eq : V p'.id + w64 k = a0 + w64 (k + 1) := by
      rw [hp', ep, show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
    rw [hp'eq, vs_append] at hres
    have hlx : (vs V x).length = 5 := by rw [vs_length, lx]; rfl
    have hly : (vs V y).length = 5 := by rw [vs_length, ly]; rfl
    rw [List.take_left' hlx, List.drop_left' hlx, List.take_of_length_le (by omega),
      hx, hy, hcar 0 (by decide), hcar 5 (by decide), List.drop_zero,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 10 + 10 * k = 10 * (k + 1) by omega] at hres
    exact hres

def unpackC : RegionContract := fun mem p o cs _ =>
  cs.getD 1 0#64 ≠ 0#64 → ∀ t k, t < (cs.getD 1 0#64).toNat → k < 32 →
    (mem (o + w64 (32 * t + k))).1 =
      w64 ((valN (wordsAt mem p ((if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + 5 * t) 5) / 2 ^ (10 * k) % 1024) * 8192) ∧
    (mem (o + w64 (32 * t + k))).2 =
      w64 ((valN (wordsAt mem p ((if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + 20 + 5 * t) 5) / 2 ^ (10 * k) % 1024) * 8192)

theorem unpack_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₇ : K 7 = unpackC) (h₈ : K 8 = fieldC) :
    RegionSatisfiesContract book sponge K unpackSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₇]
  unfold unpackProg
  mstep p hp
  mstep o ho
  mstep half hhalf
  mstep n hn
  mstep zero h0
  mstep one h1
  refine (bwp_cellsW (by widx) 3 0 (Nat.le_refl _)).step ?_
  intro lo _ _ _ ⟨_, blo, llo, hlo⟩
  refine (bwp_cellsW (by widx) 3 10 (Nat.le_refl _)).step ?_
  intro hi _ _ _ ⟨_, bhi, lhi, hhi⟩
  refine (bwp_fromW (by widx) lo 5 (Nat.le_refl _) (Below.mono' blo (by omega)) (by omega)).step ?_
  intro a _ _ _ ⟨_, ba, la, ha⟩
  refine (bwp_fromW (by widx) hi 5 (Nat.le_refl _) (Below.mono' bhi (by omega)) (by omega)).step ?_
  intro b _ _ _ ⟨_, bb, lb, hb⟩
  mstep k hk
  mstep m hm
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (ba w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bb w hw) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcallF, _⟩
  mstep up hup
  mstep p₁ hp₁
  mstep p' hp'
  mstep o' ho'
  mstep half' hhalf'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have eo : V o.id = a1 := ho.trans e1
  have eh : V half.id = cs.getD 0 0#64 := hhalf.trans (hvc 0 (by decide))
  have en : V n.id = cs.getD 1 0#64 := hn.trans (hvc 1 (by decide))
  have en' : V n'.id = cs.getD 1 0#64 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro t k ht hk32
  match t with
  | 0 =>
    rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_zero]
    have hcf := hcallF rfl rfl
    have hr8 : (cField).toNat = 8 := rfl
    rw [hk, hr8, h₈, eo, hm] at hcf
    dsimp only at hcf
    have hres := hcf (by decide) k hk32
    change (mem (a1 + w64 k)).1 = _ ∧ (mem (a1 + w64 k)).2 = _ at hres
    rw [show List.map (fun w => V w.id) (a ++ b) = vs V a ++ vs V b from vs_append V a b,
      List.take_left' (by rw [vs_length, la]), List.drop_left' (by rw [vs_length, la]),
      List.take_of_length_le (by rw [vs_length, lb]; exact Nat.le_refl 5)] at hres
    have haEq : vs V a = wordsAt mem a0 (if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) 5 := by
      apply list_eq_of_getD (by simp [vs_length, la, wordsAt_length])
      intro i hi5
      rw [vs_length, la] at hi5
      rw [ha i hi5, hlo _ (by cases (V half.id).getLsbD 0 <;> simp <;> omega), ep, eh,
        wordsAt_getD _ _ _ _ _ hi5]
      simp only [ite_true, Nat.mul_zero, Nat.zero_add]; congr 1; omega
    have hbEq : vs V b = wordsAt mem a0 ((if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + 20) 5 := by
      apply list_eq_of_getD (by simp [vs_length, lb, wordsAt_length])
      intro i hi5
      rw [vs_length, lb] at hi5
      rw [hb i hi5, hhi _ (by cases (V half.id).getLsbD 0 <;> simp <;> omega), ep, eh,
        wordsAt_getD _ _ _ _ _ hi5]
      simp only [ite_true]; congr 1; omega
    rw [haEq, hbEq] at hres
    exact hres
  | t + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr7 : (cUnpack).toNat = 7 := rfl
    rw [hr7, h₇] at hrec
    dsimp only at hrec
    have hp'eq : V p'.id = a0 + w64 (2 + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) := by
      rw [hp', hp₁, hup, ep, eh, h0, h1]
      cases (cs.getD 0 0#64).getLsbD 0 <;> simp [w64, BitVec.add_assoc]
    have hnot : (V half'.id).getLsbD 0 = !(cs.getD 0 0#64).getLsbD 0 := by
      rw [hhalf', eh, BitVec.getLsbD_not]; simp
    have hres := hrec (by simpa [vs] using hne0) t k (by simpa [vs] using (show t < (V n'.id).toNat by omega)) hk32
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero,
      hnot, hp'eq, ho', eo, show (32#64 : Word) = w64 32 from rfl, BitVec.add_assoc, ← w64_add] at hres
    have hwShift : ∀ off, wordsAt mem (a0 + w64 (2 + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0)) off 5 =
        wordsAt mem a0 (2 * (2 + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + off) 5 := fun off => by
      apply list_eq_of_getD (by simp [wordsAt_length])
      intro i hi5
      rw [wordsAt_length] at hi5
      rw [wordsAt_getD _ _ _ _ _ hi5, wordsAt_getD _ _ _ _ _ hi5, wd_shift, Nat.add_assoc]
    rw [hwShift, hwShift] at hres
    rw [show 32 + (32 * t + k) = 32 * (t + 1) + k by omega] at hres
    have hidx1 : 2 * (2 + if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) +
        ((if (!(cs.getD 0 0#64).getLsbD 0) = true then 1 else 0) + 5 * t) =
        (if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) + 5 * (t + 1) := by
      cases (cs.getD 0 0#64).getLsbD 0 <;> simp <;> omega
    have hidx2 : 2 * (2 + if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) +
        ((if (!(cs.getD 0 0#64).getLsbD 0) = true then 1 else 0) + 20 + 5 * t) =
        (if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) + 20 + 5 * (t + 1) := by
      cases (cs.getD 0 0#64).getLsbD 0 <;> simp <;> omega
    rw [hidx1, hidx2] at hres
    exact hres

/-- Decode any complete 320-byte row following the public seed. -/
theorem unpack_pkT1_of {mem : Heap} {b t : Word} {r : Nat} {len : Nat} (hr : 32 + 320 * (r + 1) ≤ len)
    (hu : unpackC mem (b + w64 (2 + 20 * r)) t [0#64, 4#64] 0#64) :
    ∀ j, j < 256 → polyVal mem t j = w64 (pkT1 (arrBytes mem b len) r j * 8192) := by
  have hall := hu (by decide)
  have h4N : ([0#64, 4#64].getD 1 0#64).toNat = 4 := rfl
  rw [h4N] at hall
  intro j hj
  unfold pkT1
  by_cases h128 : j < 128
  · have h1 := (hall (j / 32) (j % 32) (by omega) (Nat.mod_lt _ (by decide))).1
    simp only [List.getD_cons_zero, BitVec.getLsbD_zero, Bool.false_eq_true, ite_false, Nat.zero_add,
      show 32 * (j / 32) + j % 32 = j by omega] at h1
    rw [polyVal_lo mem t h128, h1]
    have hrb := readBits_arrBytes_eq_valN mem b len (2 + 20 * r) (5 * (j / 32)) 5 (10 * (j % 32)) 10
      (by omega) (by omega)
    rw [show 64 * (2 * (2 + 20 * r) + 5 * (j / 32)) + 10 * (j % 32) = 8 * 32 + 10 * (256 * r + j) by omega] at hrb
    rw [hrb]
  · have hj' : j - 128 < 128 := by omega
    have h2 := (hall ((j - 128) / 32) ((j - 128) % 32) (by omega) (Nat.mod_lt _ (by decide))).2
    simp only [List.getD_cons_zero, BitVec.getLsbD_zero, Bool.false_eq_true, ite_false, Nat.zero_add,
      show 32 * ((j - 128) / 32) + (j - 128) % 32 = j - 128 by omega] at h2
    rw [show j = (j - 128) + 128 by omega, polyVal_hi mem t hj', h2]
    have hrb := readBits_arrBytes_eq_valN mem b len (2 + 20 * r) (20 + 5 * ((j - 128) / 32)) 5
      (10 * ((j - 128) % 32)) 10 (by omega) (by omega)
    rw [show 64 * (2 * (2 + 20 * r) + (20 + 5 * ((j - 128) / 32))) + 10 * ((j - 128) % 32) =
      8 * 32 + 10 * (256 * r + ((j - 128) + 128)) by omega] at hrb
    rw [hrb]

/-- Unpacking row `r < 6` of `pk = arrBytes mem b 1952` into `t` produces `pkT1 pk r j * 8192`. -/
theorem unpack_pkT1 {mem : Heap} {b t : Word} {r : Nat} (hr : r < 6)
    (hu : unpackC mem (b + w64 (2 + 20 * r)) t [0#64, 4#64] 0#64) :
    ∀ j, j < 256 → polyVal mem t j = w64 (pkT1 (arrBytes mem b 1952) r j * 8192) := by
  exact unpack_pkT1_of (by omega) hu

/-! ## Regions 11, 10, 9: `reject`, `block`, `expand` (`ExpandA`) -/

/-- Counter after processing `n` 24-bit candidates from `stream` starting at count `c`. -/
def rejRun : Nat → Nat → Nat → Nat
  | 0, c, _ => c
  | n + 1, c, stream =>
    let v := stream % 8388608
    let c' := if v < q ∧ c ≠ 256 then c + 1 else c
    rejRun n c' (stream / 16777216)

/-- Every accepted candidate among the `n` 24-bit chunks of `stream` matches `polyVal mem a`. -/
def RejMatches (mem : Heap) (a : Word) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | n + 1, c, stream =>
    let v := stream % 8388608
    let take := v < q ∧ c ≠ 256
    (take → polyVal mem a c = w64 v) ∧
    RejMatches mem a n (if take then c + 1 else c) (stream / 16777216)

theorem rejRun_le_256 : ∀ n c s, c ≤ 256 → rejRun n c s ≤ 256
  | 0, _, _, hc => hc
  | n + 1, c, s, hc => rejRun_le_256 n _ _ (by split <;> omega)

theorem rejRun_256 : ∀ n s, rejRun n 256 s = 256
  | 0, _ => rfl
  | n + 1, s => by simp [rejRun, rejRun_256 n]

theorem rejMatches_256 (mem : Heap) (a : Word) : ∀ n s, RejMatches mem a n 256 s
  | 0, _ => trivial
  | n + 1, s => ⟨fun h => absurd rfl h.2, by simpa using rejMatches_256 mem a n _⟩

def rejectC : RegionContract := fun mem a n cs ret =>
  n ≠ 0#64 → (cs.getD 0 0#64).toNat ≤ 256 →
    ret = w64 (rejRun n.toNat (cs.getD 0 0#64).toNat (valN ((cs.drop 1).take 21))) ∧
    RejMatches mem a n.toNat (cs.getD 0 0#64).toNat (valN ((cs.drop 1).take 21))

theorem reject_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁₁ : K 11 = rejectC) :
    RegionSatisfiesContract book sponge K rejectSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₁]
  unfold rejectProg
  mstep a ha
  mstep n hn
  mstep c hc
  mstep zero h0
  mstep one h1
  refine (bwp_lowW (k := 23) (by decide) (by widx)).step ?_
  intro v _ _ _ ⟨_, bv, hv⟩
  mstep bound hbound
  mstep ok hok
  mstep full hfull
  mstep isFull hisFull
  mstep wants hwants
  mstep take htake
  refine (bwp_lowW (k := 7) (by decide) (by widx)).step ?_
  intro i _ _ _ ⟨_, bi, hi⟩
  mstep at_ hat
  mstep c7 hc7
  mstep high hhigh
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (bwp_consReadW (by widx)).step ?_
  intro x _ _ _ ⟨_, bx1, bx2, hx, _⟩
  mstep w hw
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreq⟩
  mstep up hup
  mstep c' hc'
  refine (bwp_shiftL (k := 24) (by decide) (carried 1 21) (below_carried (by omega))).step ?_
  intro b _ _ _ ⟨_, bb, lb, hb⟩
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · widx
    · exact Nat.lt_of_lt_of_le (bb u hu) (by omega)) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz hcle
  have ea : V a.id = a0 := ha.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ec : V c.id = cs.getD 0 0#64 := hc.trans (hvc 0 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  have hcar : vs V (carried 1 21) = (cs.drop 1).take 21 := by
    apply list_eq_of_getD (by simp [vs, carried]; omega)
    intro j hj
    have hj21 : j < 21 := by simpa [vs, carried] using hj
    rw [vs_carried hj21, Nat.add_assoc, hvc (1 + j) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj21, Nat.add_comm]
  have hvVal : (V v.id).toNat = valN ((cs.drop 1).take 21) % 8388608 := by
    have hv3 : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
    rw [hv, show (2 : Nat) ^ 23 = 8388608 by decide, hv3,
      valN_low_mod ((cs.drop 1).take 21) (k := 23) (by decide)]
    simp [List.getD_eq_getElem?_getD]
  have hvW : V v.id = w64 (valN ((cs.drop 1).take 21) % 8388608) :=
    BitVec.eq_of_toNat_eq (by
      rw [hvVal, w64, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm)
  have htakeB : (V take.id).getLsbD 0 = decide (valN ((cs.drop 1).take 21) % 8388608 < q ∧ (cs.getD 0 0#64).toNat ≠ 256) := by
    rw [htake, hok, hwants, hisFull, hbound, hfull, ec, BitVec.getLsbD_and, maskOf_not_eq,
      maskOf_getLsbD_zero, maskOf_getLsbD_zero]
    have hq : decide ((V v.id).toNat < qW.toNat) = decide (valN ((cs.drop 1).take 21) % 8388608 < q) := by
      rw [hvVal]; rfl
    have h256 : decide (cs.getD 0 0#64 = 256#64) = decide ((cs.getD 0 0#64).toNat = 256) := by
      by_cases h2 : (cs.getD 0 0#64).toNat = 256
      · rw [decide_eq_true h2, decide_eq_true (BitVec.eq_of_toNat_eq h2)]
      · rw [decide_eq_false h2, decide_eq_false (fun heq => h2 (by rw [heq]; rfl))]
    rw [hq, h256]
    by_cases h1' : valN ((cs.drop 1).take 21) % 8388608 < q <;>
      by_cases h2' : (cs.getD 0 0#64).toNat = 256 <;> simp [h1', h2']
  have hc'Val : (V c'.id).toNat =
      if valN ((cs.drop 1).take 21) % 8388608 < q ∧ (cs.getD 0 0#64).toNat ≠ 256 then
        (cs.getD 0 0#64).toNat + 1
      else (cs.getD 0 0#64).toNat := by
    rw [hc', hup, htakeB, ec, h1, h0]
    by_cases ht : valN ((cs.drop 1).take 21) % 8388608 < q ∧ (cs.getD 0 0#64).toNat ≠ 256
    · rw [decide_eq_true ht, if_pos rfl, if_pos ht, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · rw [decide_eq_false ht, if_neg (by decide), if_neg ht, BitVec.add_zero]
  have hc'W : V c'.id = w64 (if valN ((cs.drop 1).take 21) % 8388608 < q ∧ (cs.getD 0 0#64).toNat ≠ 256 then
      (cs.getD 0 0#64).toNat + 1 else (cs.getD 0 0#64).toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [hc'Val, w64, BitVec.toNat_ofNat]
      have hlt : (if valN ((cs.drop 1).take 21) % 8388608 < q ∧ (cs.getD 0 0#64).toNat ≠ 256 then
          (cs.getD 0 0#64).toNat + 1 else (cs.getD 0 0#64).toNat) < 2 ^ 64 := by
        split <;> omega
      exact (Nat.mod_eq_of_lt hlt).symm)
  have hcur : (valN ((cs.drop 1).take 21) % 8388608 < q ∧ (cs.getD 0 0#64).toNat ≠ 256) →
      polyVal mem a0 (cs.getD 0 0#64).toNat = w64 (valN ((cs.drop 1).take 21) % 8388608) := by
    intro ht
    have hgt : (true && (V take.id).getLsbD 0) = true := by rw [htakeB, decide_eq_true ht]; rfl
    have hx := hx hgt
    have hreq := hreq hgt
    have hiW : V i.id = w64 ((cs.getD 0 0#64).toNat % 128) :=
      BitVec.eq_of_toNat_eq (by
        rw [hi, ec, w64, BitVec.toNat_ofNat, show (2 : Nat) ^ 7 = 128 by decide]
        exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm)
    have hhighB : (V high.id).getLsbD 0 = decide (128 ≤ (cs.getD 0 0#64).toNat) := by
      rw [hhigh, hc7, ec, maskOf_getLsbD_zero, ← BitVec.testBit_toNat, BitVec.toNat_ushiftRight,
        show (7 : UInt8).toNat = 7 from rfl, Nat.shiftRight_eq_div_pow, Nat.testBit_zero]
      have hlt256 : (cs.getD 0 0#64).toNat < 256 := by omega
      have hdiv : (cs.getD 0 0#64).toNat / 2 ^ 7 = if 128 ≤ (cs.getD 0 0#64).toNat then 1 else 0 := by
        split <;> omega
      rw [hdiv]
      by_cases h128 : 128 ≤ (cs.getD 0 0#64).toNat
      · rw [if_pos h128, decide_eq_true h128]; decide
      · rw [if_neg h128, decide_eq_false h128]; decide
    have hpoly : polyVal mem a0 (cs.getD 0 0#64).toNat = V w.id := by
      dsimp only [W.toConsPtr] at hx
      rw [hw, hhighB]
      by_cases h128 : 128 ≤ (cs.getD 0 0#64).toNat
      · simp only [h128, decide_true, ite_true, hx.2, hat, ea, hiW]
        rw [show (cs.getD 0 0#64).toNat = ((cs.getD 0 0#64).toNat - 128) + 128 by omega,
          polyVal_hi mem a0 (by omega), show ((cs.getD 0 0#64).toNat - 128 + 128) % 128 =
            (cs.getD 0 0#64).toNat - 128 by omega]
      · simp only [h128, decide_false, Bool.false_eq_true, ite_false, hx.1, hat, ea, hiW]
        rw [polyVal_lo mem a0 (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hpoly, hreq, hvW]
  rw [hl]
  by_cases h0' : V n'.id = 0#64
  · have hzero : (V n'.id).toNat = 0 := hz_iff.1 h0'
    rw [hzero]
    have hmF : (V more.id).getLsbD 0 = false := by
      rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨(hretDone hmF).trans hc'W, hcur, trivial⟩
  · have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr11 : (cReject).toNat = 11 := rfl
    rw [hr11, h₁₁] at hrec
    dsimp only at hrec
    have hc'Le : (V c'.id).toNat ≤ 256 := by rw [hc'Val]; split <;> omega
    have hres := hrec h0' (by change (V c'.id).toNat ≤ 256; exact hc'Le)
    have hdrop1 : ((vs V (c' :: b)).drop 1).take 21 = vs V b := by
      simp only [vs, List.map_cons, List.drop_succ_cons, List.drop_zero]
      exact List.take_of_length_le (by rw [← vs, vs_length, lb]; exact Nat.le_refl 21)
    rw [hdrop1, show (vs V (c' :: b)).getD 0 0#64 = V c'.id from rfl, ea, hc'Val, hb, hcar] at hres
    exact ⟨hres.1, hcur, hres.2⟩

def blockC : RegionContract := fun mem o n cs _ =>
  n ≠ 0#64 → (cs.getD 1 0#64).toNat ≤ 256 →
    let a := cs.getD 0 0#64
    let c := (cs.getD 1 0#64).toNat
    (List.range n.toNat).foldl
      (fun acc k => rejRun 56 acc (valN (wordsAt mem (o + w64 (11 * k)) 0 21))) c = 256 ∧
    ∀ k, k < n.toNat →
      RejMatches mem a 56
        ((List.range k).foldl
          (fun acc m => rejRun 56 acc (valN (wordsAt mem (o + w64 (11 * m)) 0 21))) c)
        (valN (wordsAt mem (o + w64 (11 * k)) 0 21))

private theorem foldl_range_succ_shift {α : Type} (f : α → Nat → α) (init : α) :
    ∀ n, (List.range (n + 1)).foldl f init =
      (List.range n).foldl (fun acc k => f acc (k + 1)) (f init 0)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_range_succ_shift f init n, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]

private theorem foldl_256 (f : Nat → Nat) : ∀ n,
    (List.range n).foldl (fun acc k => rejRun 56 acc (f k)) 256 = 256
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_256 f n, rejRun_256]

theorem block_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁₀ : K 10 = blockC) (h₁₁ : K 11 = rejectC) :
    RegionSatisfiesContract book sponge K blockSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₀]
  unfold blockProg
  mstep o ho
  mstep n hn
  mstep a ha
  mstep c hc
  mstep zero h0
  mstep one h1
  refine (bwp_cellsW (by widx) 11 0 (Nat.le_refl _)).step ?_
  intro b _ _ _ ⟨_, bb, lb, hb⟩
  mstep k hk
  mstep m hm
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · widx
    · exact Nat.lt_of_lt_of_le (bb w (List.mem_of_mem_take hw)) (by omega))).step ?_
  intro c' _ _ _ ⟨_, bc', hcallR, _⟩
  mstep full hfull
  mstep done hdone
  mstep more hmore
  mstep n' hn'
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  mstep some_ hsome
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreqSome⟩
  mstep o' ho'
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz hcle
  have eo : V o.id = a0 := ho.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ea : V a.id = cs.getD 0 0#64 := ha.trans (hvc 0 (by decide))
  have ec : V c.id = cs.getD 1 0#64 := hc.trans (hvc 1 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, _⟩ := lanes_left nz en'
  have hbEq : vs V (b.take 21) = wordsAt mem a0 0 21 := by
    apply list_eq_of_getD (by simp [vs_length, lb, wordsAt_length])
    intro i hi21
    have hi : i < 21 := by simpa [vs_length, lb] using hi21
    rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
      ← List.getD_eq_getElem?_getD, hb i (by omega), eo, wordsAt_getD _ _ _ _ _ hi]
    simp
  have hcr := hcallR rfl rfl
  have hr11 : (cReject).toNat = 11 := rfl
  rw [hk, hr11, h₁₁, ea, hm] at hcr
  dsimp only at hcr
  have hcr := hcr (by decide) (by change (V c.id).toNat ≤ 256; rw [ec]; exact hcle)
  have hcrC : (List.map (fun w => V w.id) (c :: b.take 21)).getD 0 0#64 = cs.getD 1 0#64 := ec
  have hcrB : ((List.map (fun w => V w.id) (c :: b.take 21)).drop 1).take 21 = wordsAt mem a0 0 21 := by
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero]
    change (vs V (b.take 21)).take 21 = wordsAt mem a0 0 21
    rw [hbEq, List.take_of_length_le (by rw [wordsAt_length]; exact Nat.le_refl 21)]
  rw [hcrC, hcrB] at hcr
  obtain ⟨hc'eq, hmatch0⟩ := hcr
  let c1 := rejRun 56 (cs.getD 1 0#64).toNat (valN (wordsAt mem a0 0 21))
  have hc1Le : c1 ≤ 256 := rejRun_le_256 56 _ _ hcle
  have hc'N : (V c'.id).toNat = c1 := by
    rw [hc'eq, show (56#64 : Word).toNat = 56 from rfl, w64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [show (56#64 : Word).toNat = 56 from rfl] at hmatch0
  dsimp only
  rw [hl, foldl_range_succ_shift]
  have h0w : a0 + w64 (11 * 0) = a0 := by simp [w64]
  simp only [h0w]
  by_cases h256 : c1 = 256
  · rw [show rejRun 56 (cs.getD 1 0#64).toNat (valN (wordsAt mem a0 0 21)) = 256 from h256]
    refine ⟨foldl_256 _ _, fun k hk => ?_⟩
    match k with
    | 0 => simpa [h0w] using hmatch0
    | k + 1 =>
      rw [foldl_range_succ_shift]
      simp only [h0w, show rejRun 56 (cs.getD 1 0#64).toNat (valN (wordsAt mem a0 0 21)) = 256 from h256,
        foldl_256]
      exact rejMatches_256 mem (cs.getD 0 0#64) 56 _
  · have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, hdone, hfull, maskOf_not_eq, maskOf_getLsbD_zero]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq; exact h256 (by rw [← hc'N, heq]; rfl)
    have hne0 : V n'.id ≠ 0#64 := by
      have h1 := hreqSome (by simp [hmT])
      rw [hsome, maskOf_getLsbD_zero, decide_eq_true_eq] at h1
      exact h1
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr10 : (cBlock).toNat = 10 := rfl
    rw [hr10, h₁₀] at hrec
    dsimp only at hrec
    have hres := hrec hne0 (by simp [vs, hc'N]; exact hc1Le)
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      ea, hc'N, ho', eo, show (11#64 : Word) = w64 11 from rfl, BitVec.add_assoc, ← w64_add,
      show ∀ m, 11 + 11 * m = 11 * (m + 1) by intro m; omega] at hres
    refine ⟨hres.1, fun k hk => ?_⟩
    match k with
    | 0 => simpa [h0w] using hmatch0
    | k + 1 =>
      rw [foldl_range_succ_shift]
      simp only [h0w]
      exact hres.2 k (by omega)

private def rejStep (g : Array UInt8) (acc : Array Nat) (i : Nat) : Array Nat :=
  let v := readBits g (24 * i) 23
  if acc.size < 256 ∧ v < q then acc.push v else acc

set_option maxHeartbeats 600000 in
/-- From `blockC` over the 6 SHAKE128 squeeze blocks of `rho ++ [s, r]`, `rejNttPoly rho r s`
succeeds and matches `polyVal mem a`. -/
theorem blockC_to_rejNttPoly {mem : Heap} {o a : Word} {rho : List UInt8} {r s : Nat}
    (hblk : blockC mem o 6#64 [a, 0#64] 0#64)
    (hstream : ∀ k j, k < 6 → j < 168 →
      (shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).getD (168 * k + j) 0 =
        wordByte (wd mem (o + w64 (11 * k)) (j / 8)) (j % 8)) :
    ∃ poly, rejNttPoly rho r s = some poly ∧
      ∀ j, j < 256 → (polyVal mem a j).toNat = poly.getD j 0 := by
  obtain ⟨hEnd, hMatch⟩ := hblk (by decide) (by simp)
  have h6N : (6#64 : Word).toNat = 6 := rfl
  have hEnd0 : (List.range 6).foldl
      (fun acc k => rejRun 56 acc (valN (wordsAt mem (o + w64 (11 * k)) 0 21))) 0 = 256 := hEnd
  have hMatch0 : ∀ k, k < 6 →
      RejMatches mem a 56
        ((List.range k).foldl
          (fun acc m => rejRun 56 acc (valN (wordsAt mem (o + w64 (11 * m)) 0 21))) 0)
        (valN (wordsAt mem (o + w64 (11 * k)) 0 21)) := fun k hk => hMatch k (by rw [h6N]; exact hk)
  have hcore : ∀ (g : Array UInt8),
      (∀ k t, k < 6 → t < 56 →
        readBits g (24 * (56 * k + t)) 23 =
          valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * t) % 8388608) →
      let final := (List.range 336).foldl (rejStep g) #[]
      final.size = 256 ∧ ∀ j, j < 256 → (polyVal mem a j).toNat = final.getD j 0 := by
    intro g hread
    have hinner : ∀ (k : Nat), k < 6 → ∀ (m : Nat) (acc : Array Nat), m ≤ 56 →
        acc.size ≤ 256 →
        (∀ j, j < acc.size → (polyVal mem a j).toNat = acc.getD j 0) →
        RejMatches mem a m acc.size (valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - m))) →
        let acc' := (List.range m).foldl (fun a' u => rejStep g a' (56 * k + (56 - m) + u)) acc
        acc'.size = rejRun m acc.size (valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - m))) ∧
        ∀ j, j < acc'.size → (polyVal mem a j).toNat = acc'.getD j 0 := by
      intro k hk m
      induction m with
      | zero =>
        intro acc _ _ hacc _
        exact ⟨rfl, hacc⟩
      | succ m ih =>
        intro acc hm hsz hacc hrm
        dsimp only
        rw [foldl_range_succ_shift]
        simp only [Nat.add_zero]
        have ht : 56 - (m + 1) < 56 := by omega
        have hv := hread k (56 - (m + 1)) hk ht
        obtain ⟨hcur, hrest⟩ := hrm
        have hnextDiv : valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) / 16777216 =
            valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - m)) := by
          rw [show (16777216 : Nat) = 2 ^ 24 by decide, Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show 24 * (56 - (m + 1)) + 24 = 24 * (56 - m) by omega]
        rw [hnextDiv] at hrest
        have hcond : (acc.size < 256 ∧ readBits g (24 * (56 * k + (56 - (m + 1)))) 23 < q) ↔
            (valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) % 8388608 < q ∧
              acc.size ≠ 256) := by
          rw [hv]; omega
        have hstepEq : rejStep g acc (56 * k + (56 - (m + 1))) =
            if valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) % 8388608 < q ∧
              acc.size ≠ 256 then acc.push (readBits g (24 * (56 * k + (56 - (m + 1)))) 23) else acc := by
          unfold rejStep
          by_cases htake : valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) % 8388608 < q ∧
              acc.size ≠ 256
          · rw [if_pos (hcond.2 htake), if_pos htake]
          · rw [if_neg (fun h => htake (hcond.1 h)), if_neg htake]
        have hstepSize : (rejStep g acc (56 * k + (56 - (m + 1)))).size =
            if valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) % 8388608 < q ∧
              acc.size ≠ 256 then acc.size + 1 else acc.size := by
          rw [hstepEq]
          by_cases htake : valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) % 8388608 < q ∧
              acc.size ≠ 256
          · rw [if_pos htake, if_pos htake, Array.size_push]
          · rw [if_neg htake, if_neg htake]
        have hstepMatch : ∀ j, j < (rejStep g acc (56 * k + (56 - (m + 1)))).size →
            (polyVal mem a j).toNat = (rejStep g acc (56 * k + (56 - (m + 1)))).getD j 0 := by
          intro j hj
          rw [hstepEq] at hj ⊢
          by_cases htake : valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - (m + 1))) % 8388608 < q ∧
              acc.size ≠ 256
          · rw [if_pos htake] at hj ⊢
            let v := readBits g (24 * (56 * k + (56 - (m + 1)))) 23
            change (polyVal mem a j).toNat = (acc.push v).getD j 0
            by_cases hlt : j < acc.size
            · have hget : (acc.push v).getD j 0 = acc.getD j 0 := by
                simp [Array.getD, Array.getElem_push, hlt, show j < acc.size + 1 by omega]
              rw [hget]; exact hacc j hlt
            · have hj' : j < acc.size + 1 := by simpa [Array.size_push] using hj
              have heq : j = acc.size := by omega
              subst heq
              have hget : (acc.push v).getD acc.size 0 = v := by simp [Array.getD]
              rw [hget, show v = _ from hv, hcur htake, w64, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 8388608)) (by decide : 8388608 < 2 ^ 64))
          · rw [if_neg htake] at hj ⊢
            exact hacc j hj
        have hih := ih (rejStep g acc (56 * k + (56 - (m + 1)))) (by omega)
          (by rw [hstepSize]; split <;> omega) hstepMatch (by rw [hstepSize]; exact hrest)
        have hshift : (List.range m).foldl (fun a' u => rejStep g a' (56 * k + (56 - (m + 1)) + (u + 1)))
              (rejStep g acc (56 * k + (56 - (m + 1)))) =
            (List.range m).foldl (fun a' u => rejStep g a' (56 * k + (56 - m) + u))
              (rejStep g acc (56 * k + (56 - (m + 1)))) :=
          congrArg (fun f => (List.range m).foldl f (rejStep g acc (56 * k + (56 - (m + 1)))))
            (funext fun a' => funext fun u => congrArg (rejStep g a') (by omega))
        rw [hshift]
        simp only [rejRun, hnextDiv]
        rw [hstepSize] at hih
        exact hih
    have houter : ∀ k, k ≤ 6 →
        let acc := (List.range (56 * k)).foldl (rejStep g) #[]
        acc.size = (List.range k).foldl
          (fun c m => rejRun 56 c (valN (wordsAt mem (o + w64 (11 * m)) 0 21))) 0 ∧
        ∀ j, j < acc.size → (polyVal mem a j).toNat = acc.getD j 0 := by
      intro k
      induction k with
      | zero => intro _; exact ⟨rfl, fun _ h => absurd h (by simp)⟩
      | succ k ih =>
        intro hk
        obtain ⟨hsz, hacc⟩ := ih (by omega)
        have hrange : List.range (56 * (k + 1)) =
            List.range (56 * k) ++ (List.range 56).map (fun u => 56 * k + u) := by
          rw [show 56 * (k + 1) = 56 * k + 56 by omega, List.range_add]
        have hkRange : List.range (k + 1) = List.range k ++ [k] := List.range_succ
        dsimp only
        rw [hrange, hkRange, List.foldl_append, List.foldl_map, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        have hrm := hMatch0 k (by omega)
        rw [← hsz] at hrm
        have hle : ((List.range (56 * k)).foldl (rejStep g) #[]).size ≤ 256 := by
          rw [hsz]
          have hfold_le : ∀ n, (List.range n).foldl
              (fun c m => rejRun 56 c (valN (wordsAt mem (o + w64 (11 * m)) 0 21))) 0 ≤ 256 := by
            intro n
            induction n with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              exact rejRun_le_256 56 _ _ ihm
          exact hfold_le k
        have hdiv0 : valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * (56 - 56)) =
            valN (wordsAt mem (o + w64 (11 * k)) 0 21) := by
          rw [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        have hin := hinner k (by omega) 56 ((List.range (56 * k)).foldl (rejStep g) #[]) (Nat.le_refl 56)
          hle hacc (by rw [hdiv0]; exact hrm)
        dsimp only at hin
        rw [hdiv0] at hin
        have hfoldEq : (List.range 56).foldl (fun a' u => rejStep g a' (56 * k + (56 - 56) + u))
              ((List.range (56 * k)).foldl (rejStep g) #[]) =
            (List.range 56).foldl (fun a' u => rejStep g a' (56 * k + u))
              ((List.range (56 * k)).foldl (rejStep g) #[]) :=
          congrArg (fun f => (List.range 56).foldl f ((List.range (56 * k)).foldl (rejStep g) #[]))
            (funext fun a' => funext fun u => congrArg (rejStep g a') (by omega))
        rw [hfoldEq] at hin
        let vk := valN (wordsAt mem (o + w64 (11 * k)) 0 21)
        have hRejEq : rejRun 56 ((List.range (56 * k)).foldl (rejStep g) #[]).size vk =
            rejRun 56 ((List.range k).foldl
              (fun c m => rejRun 56 c (valN (wordsAt mem (o + w64 (11 * m)) 0 21))) 0) vk :=
          congrArg (fun c => rejRun 56 c vk) hsz
        exact ⟨hin.1.trans hRejEq, hin.2⟩
    obtain ⟨hsz6, hacc6⟩ := houter 6 (Nat.le_refl 6)
    have hEq336 : (List.range 336).foldl (rejStep g) #[] = (List.range (56 * 6)).foldl (rejStep g) #[] :=
      congrArg (fun n => (List.range n).foldl (rejStep g) #[]) (by decide : 336 = 56 * 6)
    have hsz336 : ((List.range 336).foldl (rejStep g) #[]).size = 256 :=
      (congrArg Array.size hEq336).trans (hsz6.trans hEnd0)
    refine ⟨hsz336, fun j hj => ?_⟩
    have hj6 : j < ((List.range (56 * 6)).foldl (rejStep g) #[]).size :=
      Nat.lt_of_lt_of_eq hj (hsz6.trans hEnd0).symm
    exact (hacc6 j hj6).trans (congrArg (fun arr => arr.getD j 0) hEq336.symm)
  have hread : ∀ k t, k < 6 → t < 56 →
      readBits (shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * (56 * k + t)) 23 =
        valN (wordsAt mem (o + w64 (11 * k)) 0 21) / 2 ^ (24 * t) % 8388608 := by
    intro k t hk ht
    apply readBits_eq_of_testBit _ _ _ _ (Nat.mod_lt _ (by decide))
    intro b hb
    rw [valN_div_mod_testBit, decide_eq_true hb,
      Bool.true_and, valN_testBit, wordsAt_length, decide_eq_true (by omega), Bool.true_and,
      wordsAt_getD _ _ _ _ _ (by omega), Nat.zero_add]
    rw [Dsig.Emit.MlDsa.ByteBridge.toArray_getD]
    have hidx : (24 * (56 * k + t) + b) / 8 = 168 * k + (24 * t + b) / 8 := by omega
    rw [hidx, hstream k ((24 * t + b) / 8) hk (by omega), wordByte_testBit,
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
    congr 1
    · congr 1; omega
    · omega
  obtain ⟨hsz336, hacc336⟩ := hcore _ hread
  refine ⟨_, ?_, hacc336⟩
  unfold rejNttPoly
  dsimp only
  have hfoldDef : (List.range 336).foldl
      (fun (acc : Array Nat) (i : Nat) =>
        let v := readBits (shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
        if acc.size < 256 ∧ v < q then acc.push v else acc) #[] =
      (List.range 336).foldl (rejStep (shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray) #[] := rfl
  rw [hfoldDef, if_pos hsz336]

private theorem pack_s_r_pad : ∀ (s r : Fin 8),
    ((w64 s.val ^^^ (w64 r.val <<< 8)) ^^^ 0x1F0000#64).toNat = s.val + 256 * r.val + 0x1F0000 := by
  decide

def expandC_of (kRows ell : Nat) : RegionContract := fun mem _o a cs _ =>
  0 < (cs.getD 6 0#64).toNat → (cs.getD 5 0#64).toNat < ell →
  ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + (cs.getD 6 0#64).toNat ≤ kRows * ell →
    ∀ k, k < (cs.getD 6 0#64).toNat →
      let rho := (List.range 32).map fun i => wordByte (cs.getD (i / 8) 0#64) (i % 8)
      let idx := ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + k
      ∃ poly, rejNttPoly rho (idx / ell) (idx % ell) = some poly ∧
        ∀ j, j < 256 → (polyVal mem (a + w64 (128 * k)) j).toNat = poly.getD j 0

def expandC : RegionContract := expandC_of 6 5

theorem expand_region_of {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (name : String) (kRows ell : Nat) (hkLt : kRows ≤ 8) (hEllPos : 0 < ell) (hEllLt : ell ≤ 8)
    (h₁ : K 1 = spongeC) (h₉ : K 9 = expandC_of kRows ell) (h₁₀ : K 10 = blockC) :
    RegionSatisfiesContract book sponge K (SemM.regionC 9 name 1 7 (expandProg (w64 ell))) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₉]
  unfold expandProg
  mstep o ho
  mstep a ha
  mstep r hr
  mstep s hs
  mstep n hn
  mstep zero h0
  mstep one h1
  mstep pad hpad
  mstep r8 hr8
  mstep x hx
  mstep w hw
  mstep stop hstop
  mstep six hsix
  mstep ks hks
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hu
    rcases hu with (((((hu | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le (below_carried (i := 0) (m := 4) (n := 6) (by decide) u hu) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS, _⟩
  mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallB, _⟩
  mstep s₁ hs₁
  mstep width hwidth
  mstep wrap hwrap
  mstep s' hs'
  mstep r₁ hr₁
  mstep r' hr'
  mstep o' ho'
  mstep a' ha'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (below_carried (i := 0) (m := 4) (n := 6) (by decide) u hu) (by omega)
    all_goals widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ hnPos hsLt hbound
  have eo : V o.id = a0 := ho.trans e0
  have ea : V a.id = a1 := ha.trans e1
  have er : V r.id = cs.getD 4 0#64 := hr.trans (hvc 4 (by decide))
  have es' : V s.id = cs.getD 5 0#64 := hs.trans (hvc 5 (by decide))
  have en : V n.id = cs.getD 6 0#64 := hn.trans (hvc 6 (by decide))
  have enNe : cs.getD 6 0#64 ≠ 0#64 := by
    intro hz; rw [hz] at hnPos; exact absurd hnPos (by decide)
  have en' : V n'.id = cs.getD 6 0#64 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left enNe en'
  have hrLtK : (cs.getD 4 0#64).toNat < kRows :=
    Classical.byContradiction fun hge => by
      have h1 : kRows * ell ≤ ell * (cs.getD 4 0#64).toNat := by
        rw [Nat.mul_comm kRows ell]; exact Nat.mul_le_mul_left ell (by omega)
      omega
  have hrLt8 : (cs.getD 4 0#64).toNat < 8 := by omega
  have hsLt8 : (cs.getD 5 0#64).toNat < 8 := by omega
  let rho := (List.range 32).map fun i => wordByte (cs.getD (i / 8) 0#64) (i % 8)
  intro k hk
  match k with
  | 0 =>
    dsimp only
    rw [Nat.add_zero, Nat.mul_zero, show a1 + w64 0 = a1 by simp [w64]]
    have hrdiv : (ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat) / ell = (cs.getD 4 0#64).toNat := by
      rw [Nat.mul_add_div hEllPos, Nat.div_eq_of_lt hsLt, Nat.add_zero]
    have hrmod : (ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat) % ell = (cs.getD 5 0#64).toNat := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsLt]
    rw [hrdiv, hrmod]
    have hcsS := hcallS rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, h0, hsix] at hcsS
    dsimp only at hcsS
    have hrun := hcsS (by decide)
    have hcarry : ∀ i, i < 28 →
        (vs V (carried 0 4 ++ [w] ++ List.replicate 15 zero ++ [stop] ++ List.replicate 4 zero ++ [zero, zero, o])).getD i 0#64 =
          if i < 4 then cs.getD i 0#64
          else if i = 4 then V w.id
          else if i = 20 then 0x8000000000000000#64
          else if i = 27 then a0
          else 0#64 := by
      intro i hi
      have hlist : vs V (carried 0 4 ++ [w] ++ List.replicate 15 zero ++ [stop] ++ List.replicate 4 zero ++ [zero, zero, o]) =
          [cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, V w.id] ++
          List.replicate 15 0#64 ++ [0x8000000000000000#64] ++ List.replicate 4 0#64 ++ [0#64, 0#64, a0] := by
        simp only [vs, carried, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
          List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          hvc 0 (by decide), hvc 1 (by decide), hvc 2 (by decide), hvc 3 (by decide), h0, hstop, eo]
      rw [hlist]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
             i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
             i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrun' : SpongeRuns mem 6
        (fun i => if i < 4 then cs.getD i 0#64 else if i = 4 then V w.id else if i = 20 then 0x8000000000000000#64 else 0#64)
        0#64 false false a0 := by
      have h25 := hcarry 25 (by decide)
      have h26 := hcarry 26 (by decide)
      have h27 := hcarry 27 (by decide)
      simp only [show ¬ (25 < 4) by decide, show (25 : Nat) ≠ 4 by decide, show (25 : Nat) ≠ 20 by decide,
        show (25 : Nat) ≠ 27 by decide, show ¬ (26 < 4) by decide, show (26 : Nat) ≠ 4 by decide,
        show (26 : Nat) ≠ 20 by decide, show (26 : Nat) ≠ 27 by decide, show ¬ (27 < 4) by decide,
        show (27 : Nat) ≠ 4 by decide, show (27 : Nat) ≠ 20 by decide, ite_true, ite_false] at h25 h26 h27
      change SpongeRuns mem 6 _ 0#64 (((vs V _).getD 25 0#64).getLsbD 0) (((vs V _).getD 26 0#64).getLsbD 0) ((vs V _).getD 27 0#64) at hrun
      rw [h25, h26, h27] at hrun
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      change (vs V _).getD i 0#64 = _
      rw [hcarry i (by omega)]
      simp only [show i ≠ 27 by omega, ite_false]
    have hrhoLen : rho.length = 32 := by simp [rho]
    have hmsg : (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat]).length = 34 := by
      simp [hrhoLen]
    have hpadEq : ∀ i, i < 200 →
        (if i < 168 then (shakePad 168 (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat])).getD i 0 else 0) =
          wordByte (if i / 8 < 4 then cs.getD (i / 8) 0#64 else if i / 8 = 4 then V w.id else if i / 8 = 20 then 0x8000000000000000#64 else 0#64) (i % 8) := by
      intro i hi
      have hpadDef : shakePad 168 (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat]) =
          rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat, 0x1F] ++
          List.replicate 132 0 ++ [0x80] := by
        unfold shakePad; rw [hmsg]; simp [List.append_assoc]
      rw [hpadDef]
      by_cases h32 : i < 32
      · simp only [show i < 168 by omega, ite_true, show i / 8 < 4 by omega]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]; omega),
          List.getElem?_append_left (by simp [hrhoLen]; omega), List.getElem?_append_left (by simp [hrhoLen]; omega)]
        simp [rho, h32]
      · by_cases h40 : i < 40
        · simp only [show i < 168 by omega, ite_true, show i / 8 = 4 by omega, show ¬ (4 < 4) by decide, ite_false]
          have hwVal : (V w.id).toNat = (cs.getD 5 0#64).toNat + 256 * (cs.getD 4 0#64).toNat + 0x1F0000 := by
            rw [hw, hx, hr8, hpad, er, es', show (8 : UInt8).toNat = 8 from rfl]
            have h1 : cs.getD 4 0#64 = w64 (cs.getD 4 0#64).toNat :=
              BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            have h2 : cs.getD 5 0#64 = w64 (cs.getD 5 0#64).toNat :=
              BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            rw [h1, h2]
            have hpk := pack_s_r_pad ⟨_, hsLt8⟩ ⟨_, hrLt8⟩
            simpa [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (cs.getD 4 0#64).toNat < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show (cs.getD 5 0#64).toNat < 2 ^ 64 by omega)] using hpk
          have hiCases : i = 32 ∨ i = 33 ∨ i = 34 ∨ (35 ≤ i ∧ i < 40) := by omega
          rcases hiCases with rfl | rfl | rfl | ⟨hi35, hi40⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]),
              List.getElem?_append_left (by simp [hrhoLen]), List.getElem?_append_right (by simp [hrhoLen])]
            simp only [hrhoLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, wordByte, hwVal,
              Nat.shiftRight_eq_div_pow]
            apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', show 2 ^ (8 * (32 % 8)) = 1 by decide]; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]),
              List.getElem?_append_left (by simp [hrhoLen]), List.getElem?_append_right (by simp [hrhoLen])]
            simp only [hrhoLen, show 33 - 32 = 1 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, wordByte, hwVal, Nat.shiftRight_eq_div_pow]
            apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', show 2 ^ (8 * (33 % 8)) = 256 by decide]; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]),
              List.getElem?_append_left (by simp [hrhoLen]), List.getElem?_append_right (by simp [hrhoLen])]
            simp only [hrhoLen, show 34 - 32 = 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, wordByte, hwVal, Nat.shiftRight_eq_div_pow]
            apply UInt8.toNat_inj.mp
            simp only [UInt8.toNat_ofNat', show (0x1F : UInt8).toNat = 31 from rfl, show 2 ^ (8 * (34 % 8)) = 65536 by decide]
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]; omega),
              List.getElem?_append_right (by simp [hrhoLen]; omega)]
            simp only [List.length_append, hrhoLen, List.length_cons, List.length_nil]
            rw [List.getElem?_replicate, if_pos (by omega)]
            simp only [Option.getD_some, wordByte, hwVal, Nat.shiftRight_eq_div_pow]
            have hpow : 16777216 ≤ 2 ^ (8 * (i % 8)) :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 24 ≤ 8 * (i % 8))
            have hdiv0 : ((cs.getD 5 0#64).toNat + 256 * (cs.getD 4 0#64).toNat + 0x1F0000) / 2 ^ (8 * (i % 8)) = 0 :=
              Nat.div_eq_of_lt (by omega)
            rw [hdiv0]; rfl
        · by_cases h167 : i < 167
          · simp only [show i < 168 by omega, ite_true, show ¬ (i / 8 < 4) by omega,
              show i / 8 ≠ 4 by omega, ite_false]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]; omega),
              List.getElem?_append_right (by simp [hrhoLen]; omega)]
            simp only [List.length_append, hrhoLen, List.length_cons, List.length_nil]
            rw [List.getElem?_replicate, if_pos (by omega)]
            simp only [Option.getD_some]
            by_cases h20 : i / 8 = 20
            · simp only [h20, ite_true]
              have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
              rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
            · simp only [h20, ite_false, wordByte_zero]
          · by_cases heq167 : i = 167
            · subst heq167
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hrhoLen])]
              simp [hrhoLen, wordByte]
            · simp only [show ¬ (i < 168) by omega, show ¬ (i / 8 < 4) by omega,
                show i / 8 ≠ 4 by omega, show i / 8 ≠ 20 by omega, ite_false, wordByte_zero]
    have hstream := spongeRuns_oneBlock_squeeze (.inr rfl) hrun'
      (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat])
      (by omega) hpadEq
    have hcb := hcallB rfl rfl
    have hr10 : (cBlock).toNat = 10 := rfl
    rw [hkb, hr10, h₁₀, eo, hsix] at hcb
    simp only [vs, List.map_cons, List.map_nil, ea, h0] at hcb
    exact blockC_to_rejNttPoly hcb hstream
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr9 : (cExpand).toNat = 9 := rfl
    rw [hr9, h₉] at hrec
    dsimp only at hrec
    have hs1N : (V s₁.id).toNat = (cs.getD 5 0#64).toNat + 1 := by
      rw [hs₁, es', h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hwidthN : (V width.id).toNat = ell := by
      rw [hwidth, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hwrapB : (V wrap.id).getLsbD 0 = decide ((cs.getD 5 0#64).toNat + 1 = ell) := by
      rw [hwrap, maskOf_getLsbD_zero]
      by_cases hw : (cs.getD 5 0#64).toNat + 1 = ell
      · simp only [hw, decide_true, decide_eq_true_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hs1N, hwidthN, hw])
      · simp only [hw, decide_false, decide_eq_false_iff_not]
        intro heq; exact hw (by rw [← hs1N, heq, hwidthN])
    have hr1N : (V r₁.id).toNat = (cs.getD 4 0#64).toNat + 1 := by
      rw [hr₁, er, h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hs'N : (V s'.id).toNat = if (cs.getD 5 0#64).toNat + 1 = ell then 0 else (cs.getD 5 0#64).toNat + 1 := by
      rw [hs', hwrapB, h0]
      by_cases hw : (cs.getD 5 0#64).toNat + 1 = ell
      · simp only [hw, decide_true, ite_true]; rfl
      · simp only [hw, decide_false, Bool.false_eq_true, ite_false, hs1N]
    have hr'N : (V r'.id).toNat = if (cs.getD 5 0#64).toNat + 1 = ell then (cs.getD 4 0#64).toNat + 1 else (cs.getD 4 0#64).toNat := by
      rw [hr', hwrapB, er]
      by_cases hw : (cs.getD 5 0#64).toNat + 1 = ell
      · simp only [hw, decide_true, ite_true, hr1N]
      · simp only [hw, decide_false, Bool.false_eq_true, ite_false]
    have hellrs : ell * (V r'.id).toNat + (V s'.id).toNat = ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + 1 := by
      rw [hr'N, hs'N]
      split
      · rw [Nat.mul_succ]; omega
      · omega
    have hlist : vs V (carried 0 4 ++ [r', s', n']) =
        [cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, V r'.id, V s'.id, V n'.id] := by
      simp only [vs, carried, List.map_append, List.map_cons, List.map_nil, List.range_succ,
        List.range_zero, List.nil_append, List.cons_append,
        hvc 0 (by decide), hvc 1 (by decide), hvc 2 (by decide), hvc 3 (by decide)]
    rw [hlist] at hrec
    have hres := hrec (by simp; omega) (by simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hs'N]; split <;> omega)
      (by simp only [List.getD_cons_zero, List.getD_cons_succ]; omega) k (by simp; omega)
    have hrhoEq : ((List.range 32).map fun i =>
        wordByte ([cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, V r'.id, V s'.id, V n'.id].getD (i / 8) 0#64) (i % 8)) = rho := by
      apply List.map_congr_left
      intro i hi
      have hi32 : i < 32 := List.mem_range.1 hi
      have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
      rcases this with h' | h' | h' | h' <;> simp [h']
    simp only [List.getD_cons_zero, List.getD_cons_succ, hrhoEq, hellrs, ha', ea,
      show (128#64 : Word) = w64 128 from rfl, BitVec.add_assoc, ← w64_add,
      show 128 + 128 * k = 128 * (k + 1) by omega,
      show ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + 1 + k =
        ell * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + (k + 1) by omega] at hres
    exact hres

theorem expand_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₉ : K 9 = expandC) (h₁₀ : K 10 = blockC) :
    RegionSatisfiesContract book sponge K expandSrc :=
  expand_region_of K "mldsa_expand" 6 5 (by decide) (by decide) (by decide) h₁ h₉ h₁₀

/-- Parameterized `expandA` for arbitrary `(kRows, ell)` (`(6, 5)` for ML-DSA-65, `(8, 7)` for ML-DSA-87). -/
def expandAOf (kRows ell : Nat) (rho : List UInt8) : Option (Nat → Nat → Nat → Nat) :=
  let polys := (List.range (kRows * ell)).map fun n => rejNttPoly rho (n / ell) (n % ell)
  if polys.all Option.isSome then
    let a := (polys.map fun p => p.getD #[]).toArray
    some fun r s j => (a.getD (r * ell + s) #[]).getD j 0
  else none

theorem expandAOf_6_5 : expandAOf 6 5 = expandA := rfl

/-- From `expandC_of kRows ell` on `rho` (`r = 0, s = 0, n = kRows * ell`), `expandAOf kRows ell rho = some aHat`
and all `kRows * ell` polynomials at `a` match `aHat`. -/
theorem expand_to_expandA_of {kRows ell : Nat} (hK : 0 < kRows) (hEll : 0 < ell)
    (hTot : kRows * ell < 2 ^ 64) {mem : Heap} {o a b : Word}
    (hexp : expandC_of kRows ell mem o a [wd mem b 0, wd mem b 1, wd mem b 2, wd mem b 3, 0#64, 0#64, w64 (kRows * ell)] 0#64) :
    ∃ aHat, expandAOf kRows ell (arrBytes mem b 32) = some aHat ∧
      ∀ r s j, r < kRows → s < ell → j < 256 →
        (polyVal mem (a + w64 (128 * (ell * r + s))) j).toNat = aHat r s j := by
  have htotN : (w64 (kRows * ell)).toNat = kRows * ell := by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTot]
  have hall := hexp (by simp [htotN]; exact Nat.mul_pos hK hEll) (by simp [hEll]) (by simp [htotN])
  dsimp only at hall
  have hrho : ((List.range 32).map fun i =>
      wordByte ([wd mem b 0, wd mem b 1, wd mem b 2, wd mem b 3, 0#64, 0#64, w64 (kRows * ell)].getD (i / 8) 0#64) (i % 8)) =
      arrBytes mem b 32 := by
    unfold arrBytes
    apply List.map_congr_left
    intro i hi
    have hi32 : i < 32 := List.mem_range.1 hi
    have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases this with h' | h' | h' | h' <;> simp [h']
  simp only [hrho, List.getD_cons_zero, List.getD_cons_succ, show (0#64 : Word).toNat = 0 by rfl,
    htotN, Nat.mul_zero, Nat.zero_add] at hall
  have hsome : ((List.range (kRows * ell)).map fun n =>
      rejNttPoly (arrBytes mem b 32) (n / ell) (n % ell)).all Option.isSome = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    obtain ⟨poly, hpoly, _⟩ := hall n (List.mem_range.1 hn)
    rw [hpoly]; rfl
  let polys := (List.range (kRows * ell)).map fun n =>
    rejNttPoly (arrBytes mem b 32) (n / ell) (n % ell)
  let arr := (polys.map fun p => p.getD #[]).toArray
  refine ⟨fun r s j => (arr.getD (r * ell + s) #[]).getD j 0, ?_, ?_⟩
  · unfold expandAOf; dsimp only [polys, arr] at hsome ⊢; simp [hsome]
  · intro r s j hr hs hj
    have hidx : ell * r + s < kRows * ell := by
      calc ell * r + s < ell * r + ell := by omega
      _ = ell * (r + 1) := by rw [Nat.mul_succ]
      _ ≤ ell * kRows := Nat.mul_le_mul_left ell (by omega)
      _ = kRows * ell := Nat.mul_comm ell kRows
    obtain ⟨poly, hpoly, hmatch⟩ := hall (ell * r + s) hidx
    rw [hmatch j hj]
    have hget : arr.getD (r * ell + s) #[] = poly := by
      have hcomm : r * ell + s = ell * r + s := by rw [Nat.mul_comm]
      rw [Array.getD_eq_getD_getElem?, show arr = (polys.map fun p => p.getD #[]).toArray from rfl,
        List.getElem?_toArray, List.getElem?_map, show polys = _ from rfl, List.getElem?_map,
        List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, hcomm, hpoly]
    dsimp only
    rw [hget]

/-- From `expandC` on `rho` (`r = 0, s = 0, n = 30`), `expandA rho = some aHat` and all 30
polynomials at `a` match `aHat`. -/
theorem expand_to_expandA {mem : Heap} {o a b : Word}
    (hexp : expandC mem o a [wd mem b 0, wd mem b 1, wd mem b 2, wd mem b 3, 0#64, 0#64, 30#64] 0#64) :
    ∃ aHat, expandA (arrBytes mem b 32) = some aHat ∧
      ∀ r s j, r < kRows → s < lCols → j < 256 →
        (polyVal mem (a + w64 (128 * (5 * r + s))) j).toNat = aHat r s j :=
  expand_to_expandA_of (kRows := 6) (ell := 5) (by decide) (by decide) (by decide) hexp

#assert_std_axioms chal_region chalC_poly field_region unpack_region unpack_pkT1
  reject_region block_region blockC_to_rejNttPoly expand_region_of expand_region expand_to_expandA_of expand_to_expandA

end PanZk.Zkvm.MlDsaBook
