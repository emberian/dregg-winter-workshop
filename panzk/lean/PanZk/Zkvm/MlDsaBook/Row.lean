-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Ball
import Dsig.Emit.MlDsa.SoundHint

/-!
# Hint, row-equation multiplication, and per-row verification regions (`13`, `15`, `14`)

Proves the `SemBookWP` region contracts for:
* Region `13` (`hintSrc`): `useHintW` matches FIPS 204 Algorithm 40 (`Dsig.Emit.MlDsa.useHint`) via
  `useHint_circuit`, packs the 4-bit nibbles of `w1`, and accumulates the hint weight;
* Region `15` (`multSrc`): checks `NTT(w_r) ≡ Σ_{s<5} A_hat[r][s] * NTT(z_s) - NTT(c) * NTT(t1_r * 2^13) (mod q)`;
* Region `14` (`rowSrc`): combines `unpack`, `hint`, `w1` nibble reordering into `w1Encode`, and
  `mult` across all 6 rows of ML-DSA-65.
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open Dsig.Emit.MlDsa (q gamma2 kRows lCols dBits Poly tab tab_getD ntt invNtt ntt_eq_imp
  nttUpTo_congr decompose useHint useHint_circuit sumRange wHatCoeff wApprox w1Encode pkT1)

set_option autoImplicit false

/-! ## Region 13: `useHintW` and `hintProg` -/

private theorem hint_decomposition {w t a l r c rest : Nat}
    (hw : w < q) (ht : t = w + 261887) (ha : a = t / 524288) (hl : l = t % 524288)
    (hr : r = l + a * 512) (hc : c = a + if 523776 ≤ r then 1 else 0)
    (hs : rest = r - if 523776 ≤ r then 523776 else 0) :
    c ≤ 16 ∧ w + (gamma2 - 1) = 2 * gamma2 * c + rest ∧ rest + 512 < 2 ^ 19 := by
  unfold q at hw
  unfold gamma2
  by_cases h : 523776 ≤ r <;> simp only [h, ↓reduceIte] at hc hs <;> omega

/-- The 17 possible high parts include the wrap at the upper endpoint.
The two quotients account for crossing the positive or negative nibble boundary. -/
private theorem hint_nibble_cases : ∀ x : Nat, x < 17 → ∀ hint pos : Bool,
    let delta : Word := if hint then (if pos then 1#64 else 0xFFFFFFFFFFFFFFFF#64) else 0#64
    let up : Nat := if hint && !pos then 0 else (x + (if hint then 1 else 0)) / 16
    let down : Nat := if hint && !pos && x == 0 then 1 else 0
    ((((w64 x + delta).toNat % 16 : Nat) : Int) + 16 * up =
      (x : Int) + (if hint then (if pos then 1 else -1) else 0) + 16 * down) := by
  decide

private theorem hint_nibble (c s : Word) (hint pos : Bool) (hc : c.toNat ≤ 16)
    (hs : s = c + if hint then (if pos then 1#64 else 0xFFFFFFFFFFFFFFFF#64) else 0#64) :
    ∃ c1 c2 : Int, ((s.toNat % 16 : Nat) : Int) + 16 * c1 =
      (c.toNat : Int) + (if hint then (if pos then 1 else -1) else 0) + 16 * c2 := by
  have h := hint_nibble_cases c.toNat (Nat.lt_succ_of_le hc) hint pos
  have hw : w64 c.toNat = c := BitVec.eq_of_toNat_eq (by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt])
  dsimp only at h
  rw [hw] at h
  rw [hs]
  exact ⟨_, _, h⟩

private theorem shift_nibble (x : Word) : x <<< 60 = w64 (x.toNat % 16) <<< 60 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, w64, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x.toNat (by decide : 0 < 16)) (by decide)),
    show (2 : Nat) ^ 64 = 16 * 2 ^ 60 by decide, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem bwp_useHintW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {zero one w h : W .u64} {n : Nat} {es : ESt}
    (hz : zero.id < n) (ho : one.id < n) (hw : w.id < n) (hh : h.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (useHintW zero one w h) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧
      (V w.id).toNat < q ∧
      (V h.id).toNat < 2 ∧
      V o.id = w64 (useHint ((V h.id).getLsbD 0) (V w.id).toNat) <<< 60) := by
  unfold useHintW
  mstep bound hbound
  mstep uLt hlt
  mstep hh' hhh'
  mstep uEq heq
  mstep t ht
  mstep a ha
  mstep a₁ ha₁
  mstep l hl
  mstep a₂ ha₂
  mstep r hr
  mstep whole hwhole
  mstep over hover
  mstep b hb
  mstep c hc
  mstep less hless
  mstep r' hr'
  mstep g_ hg_
  mstep above habove
  mstep minus hminus
  mstep d hd
  mstep hm hhm
  mstep e he
  mstep s hs
  refine (SemBWP.of_semWP (wp_shlW (by widx))).weaken ?_
  intro out n' _ _ ⟨_, bout, _, hout⟩
  have hwLt : (V w.id).toNat < q := by
    rw [hbound] at hlt; exact hlt
  have hhLt : (V h.id).toNat < 2 := by
    rw [hhh', e0] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ushiftRight, show (1 : UInt8).toNat = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one] at this
    have : (0#64 : Word).toNat = 0 := rfl
    omega
  refine ⟨by omega, bout, hwLt, hhLt, ?_⟩
  have htN : (V t.id).toNat = (V w.id).toNat + 261887 := by
    rw [ht, BitVec.toNat_add]
    have : (261887#64 : Word).toNat = 261887 := rfl
    rw [this]; unfold q at hwLt; exact Nat.mod_eq_of_lt (by omega)
  have haN : (V a.id).toNat = (V t.id).toNat / 524288 := by
    rw [ha, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hlN : (V l.id).toNat = (V t.id).toNat % 524288 := by
    rw [hl, ha₁, ha]; exact low_bits (V t.id) 19
  have ha2N : (V a₂.id).toNat = (V a.id).toNat * 512 := by
    rw [ha₂]; exact shl_nat (V a.id) 9 18446744073709551616 (by unfold q at hwLt; omega) (Nat.le_refl _)
  have hrN : (V r.id).toNat = (V l.id).toNat + (V a.id).toNat * 512 := by
    rw [hr, BitVec.toNat_add, hlN, ha2N]
    unfold q at hwLt; exact Nat.mod_eq_of_lt (by omega)
  have hoverB : (V over.id).getLsbD 0 = decide (523776 ≤ (V r.id).toNat) := by
    rw [hover, hwhole, maskOf_getLsbD_zero]; rfl
  have hcN : (V c.id).toNat = (V a.id).toNat + if 523776 ≤ (V r.id).toNat then 1 else 0 := by
    rw [hc, hb, hoverB, e1, e0]
    by_cases h5 : 523776 ≤ (V r.id).toNat
    · simp only [h5, decide_true, ite_true, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this]; unfold q at hwLt; exact Nat.mod_eq_of_lt (by omega)
    · simp [h5]
  have hr'N : (V r'.id).toNat = (V r.id).toNat - if 523776 ≤ (V r.id).toNat then 523776 else 0 := by
    rw [hr', hless, hoverB, hwhole, e0]
    by_cases h5 : 523776 ≤ (V r.id).toNat
    · simp only [h5, decide_true, ite_true]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h5)]
      rfl
    · simp [h5]
  obtain ⟨hcBound, hdec, hr'Lt⟩ := hint_decomposition hwLt htN haN hlN hrN hcN hr'N
  have haboveB : (V above.id).getLsbD 0 = decide (gamma2 ≤ (V r'.id).toNat) := by
    rw [habove, hg_, maskOf_getLsbD_zero]; rfl
  let oNat := (V s.id).toNat % 16
  have huse : useHint ((V h.id).getLsbD 0) (V w.id).toNat = oNat := by
    have hhb : (V hm.id).getLsbD 0 = (V h.id).getLsbD 0 := by
      rw [hhm, maskOf_getLsbD_zero]
    obtain ⟨c1, c2, hrel⟩ := hint_nibble (V c.id) (V s.id) ((V h.id).getLsbD 0)
      (decide (gamma2 ≤ (V r'.id).toNat)) hcBound (by
        rw [hs, he, hhb, hd, haboveB, e1, hminus, e0])
    exact useHint_circuit (V w.id).toNat (V c.id).toNat (V r'.id).toNat
      (decide (gamma2 ≤ (V r'.id).toNat)) ((V h.id).getLsbD 0) oNat c1 c2
      (Nat.le_pred_of_lt hwLt) hdec hr'Lt (by simp) (Nat.mod_lt _ (by decide)) hrel
  rw [hout, huse, show (60 : UInt8).toNat = 60 from rfl]
  exact shift_nibble (V s.id)

/-- One shift-register nibble insertion: `(acc >>> 4) ^^^ (w64 u <<< 60)`. -/
def packStep (acc : Word) (u : Nat) : Word := (acc >>> 4) ^^^ (w64 u <<< 60)

/-- Fold of `packStep` over a list of 4-bit nibbles. -/
def packRun (acc : Word) : List Nat → Word
  | [] => acc
  | u :: us => packRun (packStep acc u) us

theorem packStep_nibble (acc : Word) (u k : Nat) (hu : u < 16) (hk : k < 16) :
    (packStep acc u).toNat / 2 ^ (4 * k) % 16 =
      if k = 15 then u else acc.toNat / 2 ^ (4 * (k + 1)) % 16 := by
  have hdis : (acc >>> 4) &&& (w64 u <<< 60) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h60 : i < 60
    · simp [h60]
    · rw [BitVec.getLsbD_of_ge acc (4 + i) (by omega)]; simp
  have hval : (packStep acc u).toNat = acc.toNat / 16 + u * 2 ^ 60 := by
    unfold packStep
    rw [xor_disjoint _ _ hdis, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, w64, BitVec.toNat_ofNat]
    have hlt := acc.isLt
    omega
  rw [hval]
  by_cases h15 : k = 15
  · subst h15
    have hlt := acc.isLt
    simp only [↓reduceIte]
    omega
  · simp only [h15, ↓reduceIte]
    have h4k : 2 ^ 60 = 16 * (2 ^ (4 * k) * 2 ^ (60 - 4 * k - 4)) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have hpos : 0 < 2 ^ (4 * k) := Nat.two_pow_pos _
    rw [show u * 2 ^ 60 = 2 ^ (4 * k) * (16 * (u * 2 ^ (60 - 4 * k - 4))) by
        rw [h4k]; simp only [Nat.mul_left_comm, Nat.mul_comm],
      Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left,
      Nat.div_div_eq_div_mul, show 16 = 2 ^ 4 by decide, ← Nat.pow_add,
      show 4 + 4 * k = 4 * (k + 1) by omega]

private theorem packRun_nibble_aux :
    ∀ (m : Nat), m ≤ 16 → ∀ (f : Nat → Nat), (∀ i, i < m → f i < 16) →
      ∀ (acc : Word) (k : Nat), 16 - m ≤ k → k < 16 →
      (packRun acc ((List.range m).map f)).toNat / 2 ^ (4 * k) % 16 = f (k - (16 - m))
  | 0, _, _, _, _, _, hlo, hhi => by omega
  | m + 1, hm, f, hf, acc, k, hlo, hhi => by
    have hsplit : (List.range (m + 1)).map f = f 0 :: (List.range m).map (fun i => f (i + 1)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      cases i <;> simp
    rw [hsplit, packRun]
    by_cases htop : 16 - m ≤ k
    · have ih := packRun_nibble_aux m (by omega) (fun i => f (i + 1))
        (fun i hi => hf (i + 1) (by omega)) (packStep acc (f 0)) k htop hhi
      rw [ih, show k - (16 - m) + 1 = k - (16 - (m + 1)) by omega]
    · have hkEq : k = 15 - m := by omega
      subst hkEq
      have hgen : ∀ (us' : List Nat) (w' : Word) (idx : Nat),
          idx + us'.length < 16 → (∀ v ∈ us', v < 16) →
          (packRun w' us').toNat / 2 ^ (4 * idx) % 16 =
            w'.toNat / 2 ^ (4 * (idx + us'.length)) % 16 := by
        intro us'
        induction us' with
        | nil => intro w' idx _ _; simp [packRun]
        | cons v vs ihv =>
          intro w' idx hlt hv
          rw [packRun, ihv (packStep w' v) idx (by simp at hlt ⊢; omega)
            (fun z hz => hv z (List.mem_cons_of_mem _ hz)),
            packStep_nibble w' v (idx + vs.length) (hv v List.mem_cons_self) (by simp at hlt; omega),
            ite_eq_right (by simp at hlt; omega)]
          simp [Nat.add_assoc]
      have hres := hgen ((List.range m).map fun i => f (i + 1)) (packStep acc (f 0)) (15 - m)
        (by simp; omega) (fun v hv => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv; exact hf (i + 1) (by simp at hi; omega))
      simp only [List.length_map, List.length_range, show 15 - m + m = 15 by omega] at hres
      rw [hres, packStep_nibble acc (f 0) 15 (hf 0 (Nat.zero_lt_succ m)) (by decide), ite_eq_left rfl,
        show 15 - m - (16 - (m + 1)) = 0 by omega]

/-- After pushing `m ≤ 16` nibbles `f 0 .. f (m - 1)` from any starting word `acc`, the top `m`
nibbles `16 - m .. 15` equal `f (k - (16 - m))`. -/
theorem packRun_nibble (f : Nat → Nat) (hf : ∀ i, i < 16 → f i < 16) :
    ∀ m, m ≤ 16 → ∀ (acc : Word) (k : Nat), 16 - m ≤ k → k < 16 →
      (packRun acc ((List.range m).map f)).toNat / 2 ^ (4 * k) % 16 = f (k - (16 - m)) :=
  fun m hm acc k hlo hhi =>
    packRun_nibble_aux m hm f (fun i hi => hf i (Nat.lt_of_lt_of_le hi hm)) acc k hlo hhi

/-- Pushing 16 nibbles produces the same word regardless of the initial `acc`. -/
theorem packRun_16_indep (acc₁ acc₂ : Word) (f : Nat → Nat) (hf : ∀ i, i < 16 → f i < 16) :
    packRun acc₁ ((List.range 16).map f) = packRun acc₂ ((List.range 16).map f) := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 64
  · have h1 := packRun_nibble f hf 16 (Nat.le_refl 16) acc₁ (b / 4) (by omega) (by omega)
    have h2 := packRun_nibble f hf 16 (Nat.le_refl 16) acc₂ (b / 4) (by omega) (by omega)
    have heq : (packRun acc₁ ((List.range 16).map f)).toNat / 2 ^ (4 * (b / 4)) % 16 =
        (packRun acc₂ ((List.range 16).map f)).toNat / 2 ^ (4 * (b / 4)) % 16 := h1.trans h2.symm
    have htb := congrArg (fun x : Nat => x.testBit (b % 4)) heq
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      decide_eq_true (Nat.mod_lt b (by decide)), Bool.true_and, Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show 4 * (b / 4) + b % 4 = b by omega] at htb
    exact htb
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packRun acc₁ _).isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packRun acc₂ _).isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))]

theorem useHint_lt_16 (h : Bool) (w : Nat) : useHint h w < 16 := by
  unfold useHint
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decompose
    dsimp only
    have hmod : w % q < q := Nat.mod_lt w (by unfold q; decide)
    by_cases hgt : ((w % q : Nat) : Int) % (2 * gamma2 : Nat) > (gamma2 : Nat)
    · simp only [hgt, ↓reduceIte]
      by_cases heq : ((w % q : Nat) : Int) - (((w % q : Nat) : Int) % (2 * gamma2 : Nat) - (2 * gamma2 : Nat)) = (q - 1 : Nat)
      · simp only [heq, ↓reduceIte]; decide
      · simp only [heq, ↓reduceIte]; unfold q gamma2 at *; omega
    · simp only [hgt, ↓reduceIte]
      by_cases heq : ((w % q : Nat) : Int) - ((w % q : Nat) : Int) % (2 * gamma2 : Nat) = (q - 1 : Nat)
      · simp only [heq, ↓reduceIte]; decide
      · simp only [heq, ↓reduceIte]; unfold q gamma2 at *; omega
  · simp only [↓reduceIte]
    by_cases hd : (decompose w).2 > 0 <;> simp [hd, Nat.mod_lt _ (by decide : 0 < 16)]

/-- Region 13 contract (`hintC`). -/
def hintC : RegionContract := fun mem p n cs ret =>
  n ≠ 0#64 → n.toNat ≤ 128 → (cs.getD 5 0#64).toNat < 16 →
    let hp := cs.getD 0 0#64
    let g := cs.getD 1 0#64
    let lo := cs.getD 2 0#64
    let hi := cs.getD 3 0#64
    let c := cs.getD 4 0#64
    let idx := (cs.getD 5 0#64).toNat
    (∀ k, k < n.toNat →
      (mem (p + w64 k)).1.toNat < q ∧ (mem (p + w64 k)).2.toNat < q ∧
      (mem (hp + w64 k)).1.toNat < 2 ∧ (mem (hp + w64 k)).2.toNat < 2) ∧
    ret = c + w64 (sumRange n.toNat fun k => (mem (hp + w64 k)).1.toNat + (mem (hp + w64 k)).2.toNat) ∧
    (∀ t, 16 * (t + 1) ≤ idx + n.toNat →
      if t = 0 then
        (mem g).1 = packRun lo ((List.range (16 - idx)).map fun k =>
          useHint ((mem (hp + w64 k)).1.getLsbD 0) (mem (p + w64 k)).1.toNat) ∧
        (mem g).2 = packRun hi ((List.range (16 - idx)).map fun k =>
          useHint ((mem (hp + w64 k)).2.getLsbD 0) (mem (p + w64 k)).2.toNat)
      else
        (mem (g + w64 t)).1 = packRun 0#64 ((List.range 16).map fun k =>
          useHint ((mem (hp + w64 (16 * t - idx + k))).1.getLsbD 0) (mem (p + w64 (16 * t - idx + k))).1.toNat) ∧
        (mem (g + w64 t)).2 = packRun 0#64 ((List.range 16).map fun k =>
          useHint ((mem (hp + w64 (16 * t - idx + k))).2.getLsbD 0) (mem (p + w64 (16 * t - idx + k))).2.toNat))

private theorem sumRange_shift_one (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (n + 1), ih,
      Dsig.Emit.MlDsa.ByteBridge.sumRange_succ n, Nat.add_assoc]

set_option maxHeartbeats 600000 in
theorem hint_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁₃ : K 13 = hintC) :
    RegionSatisfiesContract book sponge K hintSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₃]
  unfold hintProg
  mstep p hp
  mstep n hn
  mstep hptr hhptr
  mstep g hg
  mstep lo hlo
  mstep hi hhi
  mstep c hc
  mstep i hi_
  mstep zero h0
  mstep one h1
  mstep w hw
  mstep h hh
  refine (bwp_useHintW (by widx) (by widx) (by widx) (by widx) h0 h1).step ?_
  intro x _ _ _ ⟨_, bx, hw1Lt, hh1Lt, hx⟩
  refine (bwp_useHintW (by widx) (by widx) (by widx) (by widx) h0 h1).step ?_
  intro y _ _ _ ⟨_, by_, hw2Lt, hh2Lt, hy⟩
  mstep l₁ hl₁
  mstep lo' hlo'
  mstep h₁ hh₁
  mstep hi' hhi'
  mstep c₁ hc₁
  mstep c' hc'
  mstep end_ hend
  mstep wrap hwrap
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (bwp_consReadW (by widx)).step ?_
  intro o _ _ _ ⟨_, bo1, bo2, ho, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hr1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hr2⟩
  mstep up hup
  mstep g' hg'
  mstep i₁ hi₁
  mstep i' hnextI
  mstep p' hnextP
  mstep hp' hhp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz hnLe hidxLt
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ehp : V hptr.id = cs.getD 0 0#64 := hhptr.trans (hvc 0 (by decide))
  have eg : V g.id = cs.getD 1 0#64 := hg.trans (hvc 1 (by decide))
  have elo : V lo.id = cs.getD 2 0#64 := hlo.trans (hvc 2 (by decide))
  have ehi : V hi.id = cs.getD 3 0#64 := hhi.trans (hvc 3 (by decide))
  have ec : V c.id = cs.getD 4 0#64 := hc.trans (hvc 4 (by decide))
  have ei : V i.id = cs.getD 5 0#64 := hi_.trans (hvc 5 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  dsimp only [W.toConsPtr] at hw hh
  have hw0 : V w.1.id = (mem a0).1 ∧ V w.2.id = (mem a0).2 := by
    rw [hw.1, hw.2, ep]; exact ⟨rfl, rfl⟩
  have hh0 : V h.1.id = (mem (cs.getD 0 0#64)).1 ∧ V h.2.id = (mem (cs.getD 0 0#64)).2 := by
    rw [hh.1, hh.2, ehp]; exact ⟨rfl, rfl⟩
  rw [hw0.1] at hw1Lt hx
  rw [hh0.1] at hh1Lt hx
  rw [hw0.2] at hw2Lt hy
  rw [hh0.2] at hh2Lt hy
  have hlo'Eq : V lo'.id = packStep (cs.getD 2 0#64) (useHint ((mem (cs.getD 0 0#64)).1.getLsbD 0) (mem a0).1.toNat) := by
    rw [hlo', hl₁, elo, hx]; rfl
  have hhi'Eq : V hi'.id = packStep (cs.getD 3 0#64) (useHint ((mem (cs.getD 0 0#64)).2.getLsbD 0) (mem a0).2.toNat) := by
    rw [hhi', hh₁, ehi, hy]; rfl
  have hc'Eq : V c'.id = cs.getD 4 0#64 + w64 ((mem (cs.getD 0 0#64)).1.toNat + (mem (cs.getD 0 0#64)).2.toNat) := by
    rw [hc', hc₁, ec, hh0.1, hh0.2, w64_add, BitVec.add_assoc]
    have hw1 : (mem (cs.getD 0 0#64)).1 = w64 (mem (cs.getD 0 0#64)).1.toNat :=
      BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mem _).1.isLt])
    have hw2 : (mem (cs.getD 0 0#64)).2 = w64 (mem (cs.getD 0 0#64)).2.toNat :=
      BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mem _).2.isLt])
    rw [← hw1, ← hw2]
  have hwrapB : (V wrap.id).getLsbD 0 = decide ((cs.getD 5 0#64).toNat = 15) := by
    rw [hwrap, ei, hend, maskOf_getLsbD_zero]
    by_cases h15 : (cs.getD 5 0#64).toNat = 15
    · simp only [h15, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [h15]; rfl)
    · simp only [h15, decide_false, decide_eq_false_iff_not]
      intro heq; exact h15 (by rw [heq]; rfl)
  by_cases h0' : V n'.id = 0#64
  · have hzero : (V n'.id).toNat = 0 := hz_iff.1 h0'
    have hn1 : a1.toNat = 1 := by omega
    have hmF : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨fun k hk => ?_, ?_, fun t ht => ?_⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      simpa [w64] using ⟨hw1Lt, hw2Lt, hh1Lt, hh2Lt⟩
    · rw [hretDone hmF, hc'Eq, hn1]
      simp [sumRange, w64]
    · have h15 : (cs.getD 5 0#64).toNat = 15 := by omega
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [ite_true, h15, show 16 - 15 = 1 by decide]
      have hwT : (V wrap.id).getLsbD 0 = true := by rw [hwrapB, decide_eq_true h15]
      have h1' := (ho (by simp [hwT])).1.symm.trans (hr1 (by simp [hwT]))
      have h2' := (ho (by simp [hwT])).2.symm.trans (hr2 (by simp [hwT]))
      dsimp only [W.toConsPtr] at h1' h2'
      rw [eg, hlo'Eq] at h1'
      rw [eg, hhi'Eq] at h2'
      simpa [List.range_one, packRun, w64] using ⟨h1', h2'⟩
  · have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr13 : (cHint).toNat = 13 := rfl
    rw [hr13, h₁₃] at hrec
    dsimp only at hrec
    have hi1N : (V i₁.id).toNat = (cs.getD 5 0#64).toNat + 1 := by
      rw [hi₁, ei, h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hi'N : (V i'.id).toNat = if (cs.getD 5 0#64).toNat = 15 then 0 else (cs.getD 5 0#64).toNat + 1 := by
      rw [hnextI, hwrapB, h0]
      simp only [decide_eq_true_eq]
      split <;> first | rfl | exact hi1N
    have hg'Eq : V g'.id = if (cs.getD 5 0#64).toNat = 15 then cs.getD 1 0#64 + 1#64 else cs.getD 1 0#64 := by
      rw [hg', hup, hwrapB, eg, h1, h0]
      simp only [decide_eq_true_eq]
      split <;> simp only [BitVec.add_zero]
    have hres := hrec h0' (by omega) (by simp only [vs, List.map, List.getD_cons_zero, List.getD_cons_succ, hi'N]; split <;> omega)
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hnextP, ep, hhp', ehp, hg'Eq, hlo'Eq, hhi'Eq, hc'Eq, hi'N] at hres
    obtain ⟨hBounds, hRet, hPacks⟩ := hres
    refine ⟨fun k hk => ?_, ?_, fun t ht => ?_⟩
    · match k with
      | 0 => simpa [w64] using ⟨hw1Lt, hw2Lt, hh1Lt, hh2Lt⟩
      | k + 1 =>
        have hb := hBounds k (by omega)
        simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
          Nat.add_comm 1 k] at hb
        exact hb
    · rw [hRet, hl, sumRange_shift_one, w64_add, BitVec.add_assoc]
      simp only [show w64 0 = 0#64 from rfl, BitVec.add_zero, show (1#64 : Word) = w64 1 from rfl,
        BitVec.add_assoc, ← w64_add, Nat.add_comm 1]
    · by_cases h15 : (cs.getD 5 0#64).toNat = 15
      · simp only [h15, ite_true] at hPacks
        match t with
        | 0 =>
          simp only [ite_true, h15, show 16 - 15 = 1 by decide]
          have hwT : (V wrap.id).getLsbD 0 = true := by rw [hwrapB, decide_eq_true h15]
          have h1' := (ho (by simp [hwT])).1.symm.trans (hr1 (by simp [hwT]))
          have h2' := (ho (by simp [hwT])).2.symm.trans (hr2 (by simp [hwT]))
          dsimp only [W.toConsPtr] at h1' h2'
          rw [eg, hlo'Eq] at h1'
          rw [eg, hhi'Eq] at h2'
          simpa [List.range_one, packRun, w64] using ⟨h1', h2'⟩
        | t + 1 =>
          simp only [Nat.add_one_ne_zero, ite_false]
          have hp := hPacks t (by omega)
          have hgShift : cs.getD 1 0#64 + 1#64 + w64 t = cs.getD 1 0#64 + w64 (t + 1) := by
            rw [BitVec.add_assoc, show (1#64 : Word) = w64 1 from rfl, ← w64_add, Nat.add_comm 1 t]
          cases t with
          | zero =>
            simp only [ite_true, Nat.sub_zero] at hp
            rw [show (0 : Nat) + 1 = 1 by rfl, show 16 * 1 - (cs.getD 5 0#64).toNat = 1 by omega]
            rw [show cs.getD 1 0#64 + w64 1 = cs.getD 1 0#64 + 1#64 by rfl, hp.1, hp.2]
            have hconv : ∀ (acc : Word) (f : Nat → Nat), (∀ i, i < 16 → f i < 16) →
                packRun acc ((List.range 16).map f) = packRun 0#64 ((List.range 16).map f) := fun acc f hf =>
              packRun_16_indep acc 0#64 f hf
            constructor
            · refine (hconv _ _ (fun _ _ => useHint_lt_16 _ _)).trans ?_
              congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add]
            · refine (hconv _ _ (fun _ _ => useHint_lt_16 _ _)).trans ?_
              congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add]
          | succ t' =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_zero] at hp
            rw [← hgShift, hp.1, hp.2]
            constructor
            · congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
                show 1 + (16 * (t' + 1) + k) = 16 * (t' + 2) - (cs.getD 5 0#64).toNat + k by omega]
            · congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
                show 1 + (16 * (t' + 1) + k) = 16 * (t' + 2) - (cs.getD 5 0#64).toNat + k by omega]
      · simp only [h15, ↓reduceIte] at hPacks
        have hp := hPacks t (by omega)
        match t with
        | 0 =>
          simp only [↓reduceIte] at hp ⊢
          have hrange : ∀ (f : Nat → Nat),
              ((List.range (16 - (cs.getD 5 0#64).toNat)).map f) =
                f 0 :: (List.range (16 - ((cs.getD 5 0#64).toNat + 1))).map (fun k => f (k + 1)) := fun f => by
            apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_cons]; omega)
            intro k hk1 hk2
            cases k <;> simp
          rw [hrange, hrange, packRun, packRun, hp.1, hp.2]
          constructor
          · simp only [show w64 0 = 0#64 from rfl, BitVec.add_zero]
            congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
          · simp only [show w64 0 = 0#64 from rfl, BitVec.add_zero]
            congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
        | t + 1 =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hp ⊢
          rw [hp.1, hp.2]
          constructor
          · congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
              show 1 + (16 * (t + 1) - ((cs.getD 5 0#64).toNat + 1) + k) =
                16 * (t + 1) - (cs.getD 5 0#64).toNat + k by omega]
          · congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
              show 1 + (16 * (t + 1) - ((cs.getD 5 0#64).toNat + 1) + k) =
                16 * (t + 1) - (cs.getD 5 0#64).toNat + k by omega]

/-! ## Region 15: `multProg` (row equation `A_hat * z_hat - c_hat * t1_hat ≡ w_hat mod q`) -/

/-- Parameterized `wHatCoeff` for arbitrary column width `ell` (`5` for ML-DSA-65, `7` for ML-DSA-87). -/
def wHatCoeffOf (ell : Nat) (aHat : Nat → Nat → Nat → Nat) (zHat : Nat → Nat → Nat)
    (cHat tHat : Nat → Nat) (r j : Nat) : Nat :=
  (sumRange ell (fun s => aHat r s j * zHat s j) + (q - cHat j * tHat j % q)) % q

theorem wHatCoeffOf_5 : wHatCoeffOf 5 = wHatCoeff := rfl

/-- Bounds required on the transformed operands of `multProg` for a single row. -/
def MultInputsOk_of (ell : Nat) (wOffset : Word) (mem : Heap) (aBase zBase tBase : Word) : Prop :=
  (∀ s j, s < ell → j < 256 → (polyVal mem (aBase + w64 (128 * s)) j).toNat < q) ∧
  (∀ s j, s < ell + 1 → j < 256 → (polyVal mem (zBase + w64 (1152 * s)) j).toNat < nttBound 8) ∧
  (∀ j, j < 256 → (polyVal mem tBase j).toNat < nttBound 8) ∧
  (∀ j, j < 256 → (polyVal mem (tBase + wOffset) j).toNat < nttBound 8)

def MultInputsOk (mem : Heap) (aBase zBase tBase : Word) : Prop :=
  (∀ s j, s < 5 → j < 256 → (polyVal mem (aBase + w64 (128 * s)) j).toNat < q) ∧
  (∀ s j, s < 6 → j < 256 → (polyVal mem (zBase + w64 (1152 * s)) j).toNat < nttBound 8) ∧
  (∀ j, j < 256 → (polyVal mem tBase j).toNat < nttBound 8) ∧
  (∀ j, j < 256 → (polyVal mem (tBase + 6912#64) j).toNat < nttBound 8)

/-- Pointwise row equation checked by `multProg` at coefficient `k < 256`. -/
def MultCoeffOk_of (ell : Nat) (wOffset : Word) (mem : Heap) (aBase zBase tBase : Word) (k : Nat) : Prop :=
  (polyVal mem (tBase + wOffset) k).toNat % q =
    wHatCoeffOf ell
      (fun _ s j => (polyVal mem (aBase + w64 (128 * s)) j).toNat)
      (fun s j => (polyVal mem (zBase + w64 (1152 * s)) j).toNat)
      (fun j => (polyVal mem (zBase + w64 (1152 * ell)) j).toNat)
      (fun j => (polyVal mem tBase j).toNat)
      0 k

def MultCoeffOk (mem : Heap) (aBase zBase tBase : Word) (k : Nat) : Prop :=
  (polyVal mem (tBase + 6912#64) k).toNat % q =
    wHatCoeff
      (fun _ s j => (polyVal mem (aBase + w64 (128 * s)) j).toNat)
      (fun s j => (polyVal mem (zBase + w64 (1152 * s)) j).toNat)
      (fun j => (polyVal mem (zBase + w64 (1152 * 5)) j).toNat)
      (fun j => (polyVal mem tBase j).toNat)
      0 k

def multC_of (ell : Nat) (wOffset : Word) : RegionContract := fun mem a n cs _ =>
  ∀ (aBase zBase tBase : Word) (idx : Nat),
    idx < 128 → n = w64 (128 - idx) →
    a = aBase + w64 idx → cs.getD 0 0#64 = zBase + w64 idx → cs.getD 1 0#64 = tBase + w64 idx →
    (cs.getD 2 0#64).toNat < ell + 1 →
    (cs.getD 4 0#64).toNat < (cs.getD 2 0#64).toNat * 16793600 + 1 →
    (cs.getD 4 0#64).toNat % q = sumRange (cs.getD 2 0#64).toNat (fun s =>
      (polyVal mem (aBase + w64 (128 * s)) (if (cs.getD 3 0#64).getLsbD 0 then idx + 128 else idx)).toNat *
      (polyVal mem (zBase + w64 (1152 * s)) (if (cs.getD 3 0#64).getLsbD 0 then idx + 128 else idx)).toNat) % q →
    MultInputsOk_of ell wOffset mem aBase zBase tBase →
    ∀ k, k < 256 →
      ((idx < k % 128) ∨ (k % 128 = idx ∧ ((cs.getD 3 0#64).getLsbD 0 = false ∨ 128 ≤ k))) →
      MultCoeffOk_of ell wOffset mem aBase zBase tBase k

def multC : RegionContract := multC_of 5 6912#64

private theorem j_xor_1152 : ∀ j, j < 8 →
    ((w64 j <<< 7) ^^^ (w64 j <<< 10)) = w64 (1152 * j) := by decide

private theorem foldN_nttBound8 {x : Nat} (hx : x < nttBound 8) : foldN x < 8601600 := by
  unfold foldN nttBound at *; omega

set_option maxHeartbeats 600000 in
theorem mult_region_of {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (name : String) (ell : Nat) (wOffset : Word) (hEll : ell ≤ 7)
    (h₁₅ : K 15 = multC_of ell wOffset) :
    RegionSatisfiesContract book sponge K (SemM.regionC 15 name 1 5 (multProg (w64 ell) wOffset)) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₅]
  unfold multProg
  mstep a ha
  mstep n hn
  mstep z hz
  mstep t ht
  mstep j hj
  mstep half hhalf
  mstep acc hacc
  mstep zero h0
  mstep one h1
  mstep width hwidth
  mstep last hlast
  mstep j₇ hj₇
  mstep j₁₀ hj₁₀
  mstep k hk
  mstep pa hpa
  mstep pz hpz
  mstep p hp
  mstep qW_ hqW_
  mstep c hc
  mstep d hd
  mstep x hx
  mstep v hv
  refine (bwp_foldW (by widx)).step ?_
  intro x' _ _ _ ⟨_, bx', hx'⟩
  refine (bwp_mulRedW (by widx) h0 (by widx) (by widx)).step ?_
  intro y _ _ _ ⟨_, by_, hy⟩
  mstep three hthree
  mstep e he
  mstep u hu
  mstep sum hsum
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  mstep b hb_
  mstep r hr_
  mstep w hw_
  mstep g hg_
  mstep g' hg'_
  refine (bwp_redW (by widx)).step ?_
  intro r' _ _ _ ⟨_, br', hr'⟩
  mstep q_ hq_
  mstep none_ hnone
  mstep once honce
  mstep ok hok
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreqLast⟩
  mstep j₁ hj₁
  mstep j' hj'
  mstep half' hhalf'
  mstep acc' hacc'
  mstep both hboth
  mstep step hstep
  mstep a' ha'
  mstep z' hz'
  mstep t' ht'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩
  intro aBase zBase tBase idx hidx hnEq haEq hzEq htEq hjLt haccLt haccMod hIn
  have ea : V a.id = aBase + w64 idx := (ha.trans e0).trans haEq
  have en : V n.id = w64 (128 - idx) := (hn.trans e1).trans hnEq
  have ez : V z.id = zBase + w64 idx := (hz.trans (hvc 0 (by decide))).trans hzEq
  have et : V t.id = tBase + w64 idx := (ht.trans (hvc 1 (by decide))).trans htEq
  have ej : V j.id = cs.getD 2 0#64 := hj.trans (hvc 2 (by decide))
  have ehalf : V half.id = cs.getD 3 0#64 := hhalf.trans (hvc 3 (by decide))
  have eacc : V acc.id = cs.getD 4 0#64 := hacc.trans (hvc 4 (by decide))
  generalize hjvDef : (cs.getD 2 0#64).toNat = jv at hjLt haccLt haccMod
  generalize hhbDef : (cs.getD 3 0#64).getLsbD 0 = hb at haccMod
  let pos := if hb then idx + 128 else idx
  have hposEq : (if hb = true then idx + 128 else idx) = pos := rfl
  rw [hposEq] at haccMod
  have hposLt : pos < 256 := by dsimp only [pos]; cases hb <;> simp <;> omega
  have ejW : V j.id = w64 jv := by
    rw [ej]; exact BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, ← hjvDef, Nat.mod_eq_of_lt (cs.getD 2 0#64).isLt])
  have hj7Eq : V j₇.id = w64 (128 * jv) := by
    rw [hj₇, ejW]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (7 : UInt8).toNat = 7 from rfl, Nat.shiftLeft_eq,
      w64, w64, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    omega
  have hkEq : V k.id = w64 (1152 * jv) := by
    rw [hk, hj₇, hj₁₀, ejW, show (7 : UInt8).toNat = 7 from rfl, show (10 : UInt8).toNat = 10 from rfl]
    exact j_xor_1152 jv (by omega)
  have hwidthN : (V width.id).toNat = ell := by
    rw [hwidth, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlastB : (V last.id).getLsbD 0 = decide (jv = ell) := by
    rw [hlast, ej, maskOf_getLsbD_zero]
    by_cases h5 : jv = ell
    · simp only [h5, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [hjvDef, hwidthN, h5])
    · simp only [h5, decide_false, decide_eq_false_iff_not]
      intro heq; exact h5 (by rw [← hjvDef, heq, hwidthN])
  have hpaEq : V pa.id = aBase + w64 (128 * jv) + w64 idx := by
    rw [hpa, ea, hj7Eq, BitVec.add_assoc, BitVec.add_comm (w64 idx), ← BitVec.add_assoc]
  have hpzEq : V pz.id = zBase + w64 (1152 * jv) + w64 idx := by
    rw [hpz, ez, hkEq, BitVec.add_assoc, BitVec.add_comm (w64 idx), ← BitVec.add_assoc]
  have hpolyRead : ∀ base : Word,
      (if hb then (mem (base + w64 idx)).2 else (mem (base + w64 idx)).1) = polyVal mem base pos := fun base => by
    dsimp only [pos]
    cases hb
    · simp [polyVal_lo mem base hidx]
    · simp [polyVal_hi mem base hidx]
  have hxv : V x.id = (if jv = ell then polyVal mem (zBase + w64 (1152 * ell)) pos
      else polyVal mem (aBase + w64 (128 * jv)) pos) ∧
      V v.id = (if jv = ell then polyVal mem tBase pos
      else polyVal mem (zBase + w64 (1152 * jv)) pos) := by
    dsimp only [W.toConsPtr] at hc hd
    rw [hx, hv, ehalf, hhbDef, hc.1, hc.2, hd.1, hd.2, hp, hqW_, hlastB, hpaEq, hpzEq, et]
    by_cases h5 : jv = ell
    · simp only [h5, decide_true, ↓reduceIte, hpolyRead, and_self]
    · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte, hpolyRead, and_self]
  have hxLt : (V x.id).toNat < nttBound 8 := by
    rw [hxv.1]
    by_cases h5 : jv = ell
    · simp only [h5, ↓reduceIte]; exact hIn.2.1 ell pos (by omega) hposLt
    · simp only [h5, ↓reduceIte]
      have := hIn.1 jv pos (by omega) hposLt
      unfold q nttBound at *; omega
  have hvLt : (V v.id).toNat < nttBound 8 := by
    rw [hxv.2]
    by_cases h5 : jv = ell
    · simp only [h5, ↓reduceIte]; exact hIn.2.2.1 pos hposLt
    · simp only [h5, ↓reduceIte]; exact hIn.2.1 jv pos (by omega) hposLt
  have hx'Lt : (V x'.id).toNat < 8601600 := by rw [hx']; exact foldN_nttBound8 hxLt
  have hyOk : (V y.id).toNat < 16793600 ∧ (V y.id).toNat % q = (V x.id).toNat * (V v.id).toNat % q := by
    have hmul := hy (by omega)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : (V x'.id).toNat ≤ 8601600)
        (by omega : (V v.id).toNat ≤ nttBound 8)) (by unfold nttBound; decide))
    refine ⟨hmul.1, ?_⟩
    have hqEq : q = 8380417 := rfl
    rw [hqEq, hmul.2, hx', Nat.mul_mod, foldN_mod, ← Nat.mul_mod]
  have hsumOk : if jv = ell then
      (V sum.id).toNat < 142696452 ∧
      (V sum.id).toNat % q =
        wHatCoeffOf ell
          (fun _ s k' => (polyVal mem (aBase + w64 (128 * s)) k').toNat)
          (fun s k' => (polyVal mem (zBase + w64 (1152 * s)) k').toNat)
          (fun k' => (polyVal mem (zBase + w64 (1152 * ell)) k').toNat)
          (fun k' => (polyVal mem tBase k').toNat) 0 pos
    else
      (V sum.id).toNat < (jv + 1) * 16793600 + 1 ∧
      (V sum.id).toNat % q = sumRange (jv + 1) (fun s =>
        (polyVal mem (aBase + w64 (128 * s)) pos).toNat *
        (polyVal mem (zBase + w64 (1152 * s)) pos).toNat) % q := by
    by_cases h5 : jv = ell
    · simp only [h5, ↓reduceIte]
      have huEq : (V u.id).toNat = 25141251 - (V y.id).toNat := by
        rw [hu, hlastB]; simp only [decide_eq_true h5, ↓reduceIte, he, hthree]
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; have : (25141251#64 : Word).toNat = 25141251 := rfl; omega)]
        rfl
      have hsN : (V sum.id).toNat = (cs.getD 4 0#64).toNat + (25141251 - (V y.id).toNat) := by
        rw [hsum, eacc, BitVec.toNat_add, huEq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, ?_⟩
      rw [hsN, Nat.add_mod, haccMod, h5]
      unfold wHatCoeffOf
      rw [hxv.1, hxv.2] at hyOk
      simp only [h5, ↓reduceIte] at hyOk
      have h3q : (25141251 - (V y.id).toNat) % q = (q - (polyVal mem (zBase + w64 (1152 * ell)) pos).toNat *
          (polyVal mem tBase pos).toNat % q) % q := by
        have hyq := hyOk.2
        generalize (V y.id).toNat = Y at hyOk hyq
        generalize (polyVal mem (zBase + w64 (1152 * ell)) pos).toNat * (polyVal mem tBase pos).toNat = P at hyq
        unfold q at *; omega
      rw [h3q, ← Nat.add_mod]
    · simp only [h5, ↓reduceIte]
      have huEq : (V u.id).toNat = (V y.id).toNat := by
        rw [hu, hlastB]; simp [decide_eq_false h5]
      have hsN : (V sum.id).toNat = (cs.getD 4 0#64).toNat + (V y.id).toNat := by
        rw [hsum, eacc, BitVec.toNat_add, huEq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, ?_⟩
      rw [hsN, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Nat.add_mod, haccMod, hyOk.2, hxv.1, hxv.2]
      simp only [h5, ↓reduceIte]
      rw [← Nat.add_mod]
  -- If `jv = ell`, we just proved `MultCoeffOk_of` for `pos`!
  have hcurCoeff : jv = ell → MultCoeffOk_of ell wOffset mem aBase zBase tBase pos := by
    intro h5
    simp only [h5, ↓reduceIte] at hsumOk
    have hlT : (V last.id).getLsbD 0 = true := by rw [hlastB, decide_eq_true h5]
    have hgtLast : (true && (V last.id).getLsbD 0) = true := by simp [hlT]
    have h1' := hreqLast hgtLast
    rw [hok, hnone, honce, h0, hq_, maskOf_or_maskOf, maskOf_getLsbD_zero, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at h1'
    have hmod0 : (V r'.id).toNat % q = 0 := by
      rcases h1' with h0r | hqr
      · rw [h0r]; decide
      · rw [hqr]; decide
    have hqEq : q = 8380417 := rfl
    rw [hqEq, hr', foldN_mod, foldN_mod, foldN_mod, ← hqEq] at hmod0
    have hr'' := hr_ hgtLast
    dsimp only [W.toConsPtr] at hr''
    have hwEq : V w.id = polyVal mem (tBase + wOffset) pos := by
      rw [hw_, ehalf, hhbDef, hr''.1, hr''.2, hb_, et, BitVec.add_assoc, BitVec.add_comm (w64 idx), ← BitVec.add_assoc]
      exact hpolyRead (tBase + wOffset)
    have hwLt : (V w.id).toNat < nttBound 8 := by
      rw [hwEq]; exact hIn.2.2.2 pos hposLt
    have hgN : (V g.id).toNat = (V sum.id).toNat + 268173344 := by
      rw [hg_, BitVec.toNat_add]
      have : (268173344#64 : Word).toNat = 268173344 := rfl
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hg'N : (V g'.id).toNat = (V sum.id).toNat + 268173344 - (V w.id).toNat := by
      rw [hg'_, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hgN]; unfold nttBound at hwLt; omega), hgN]
    rw [hg'N, hwEq] at hmod0
    rw [hwEq] at hwLt
    unfold MultCoeffOk_of
    rw [← hsumOk.2]
    generalize (polyVal mem (tBase + wOffset) pos).toNat = W at hwLt hmod0
    generalize (V sum.id).toNat = S at hsumOk hmod0
    unfold q nttBound at *; omega
  intro target htargetLt hord
  by_cases hhit : jv = ell ∧ target = pos
  · rcases hhit with ⟨h5, rfl⟩
    exact hcurCoeff h5
  · -- Recurse via `bwp_loopW`
    have hbothB : (V both.id).getLsbD 0 = decide (jv = ell ∧ hb = true) := by
      rw [hboth, BitVec.getLsbD_and, hlastB, ehalf, hhbDef]
      by_cases h5 : jv = ell <;> cases hb <;> simp [h5]
    have hnotEnd : ¬ (jv = ell ∧ hb = true ∧ idx = 127) := by
      rintro ⟨h5, hbt, h127⟩
      rcases hord with hlt | ⟨heq, hor⟩
      · omega
      · rcases hor with hf | hge
        · rw [hbt] at hf; cases hf
        · apply hhit; refine ⟨h5, ?_⟩; dsimp only [pos]; simp only [hbt, ↓reduceIte]; omega
    have hstepEq : V step.id = if jv = ell ∧ hb = true then 1#64 else 0#64 := by
      rw [hstep, hbothB, h1, h0]
      by_cases hb' : jv = ell ∧ hb = true <;> simp [hb']
    let idx' := if jv = ell ∧ hb = true then idx + 1 else idx
    have hidx'Lt : idx' < 128 := by
      dsimp only [idx']
      split
      next h =>
          have hne : idx ≠ 127 := fun heq => hnotEnd ⟨h.1, h.2, heq⟩
          omega
      · exact hidx
    have hn'Eq : V n'.id = w64 (128 - idx') := by
      rw [hn', en, hstepEq]
      dsimp only [idx']
      split
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, w64, BitVec.toNat_ofNat]
        omega
      · exact BitVec.sub_zero _
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz
      have hto := congrArg BitVec.toNat (hn'Eq.symm.trans hz)
      rw [w64, BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl] at hto
      omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr15 : (cMult).toNat = 15 := rfl
    rw [hr15, h₁₅] at hrec
    unfold multC_of at hrec
    have hj1N : (V j₁.id).toNat = jv + 1 := by
      rw [hj₁, ej, h1, BitVec.toNat_add, hjvDef]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hj'N : (V j'.id).toNat = if jv = ell then 0 else jv + 1 := by
      rw [hj', hlastB, h0]
      by_cases h5 : jv = ell <;> simp [h5, hj1N]
    have hhalf'B : (V half'.id).getLsbD 0 = (hb != decide (jv = ell)) := by
      rw [hhalf', ehalf, BitVec.getLsbD_xor, hlastB, hhbDef]
    have hacc'Eq : V acc'.id = if jv = ell then 0#64 else V sum.id := by
      rw [hacc', hlastB, h0]
      by_cases h5 : jv = ell <;> simp [h5]
    have advance (base : Word) : base + w64 idx + V step.id = base + w64 idx' := by
      rw [hstepEq]
      dsimp only [idx']
      split
      · simp only [BitVec.add_assoc, w64_add idx 1, show w64 1 = 1#64 from rfl]
      · exact BitVec.add_zero _
    have ha'Eq : V a'.id = aBase + w64 idx' := by rw [ha', ea, advance]
    have hz'Eq : V z'.id = zBase + w64 idx' := by rw [hz', ez, advance]
    have ht'Eq : V t'.id = tBase + w64 idx' := by rw [ht', et, advance]
    simp only [vs, List.map, List.getD_cons_zero, List.getD_cons_succ] at hrec
    rw [hj'N, hhalf'B, hacc'Eq] at hrec
    refine hrec aBase zBase tBase idx' hidx'Lt hn'Eq ha'Eq hz'Eq ht'Eq
      (by by_cases h5 : jv = ell <;> simp only [h5, ↓reduceIte] <;> omega)
      (by
        by_cases h5 : jv = ell
        · simp only [h5, ↓reduceIte]; decide
        · simp only [h5, ↓reduceIte] at hsumOk ⊢; exact hsumOk.1)
      (by
        by_cases h5 : jv = ell
        · simp only [h5, ↓reduceIte]; rfl
        · simp only [h5, ↓reduceIte, decide_false] at hsumOk ⊢
          have hbSame : (hb != false) = hb := by cases hb <;> rfl
          have hiSame : idx' = idx := by dsimp only [idx']; simp [h5]
          rw [hbSame, hiSame, hposEq]
          exact hsumOk.2)
      hIn target htargetLt ?_
    by_cases h5 : jv = ell
    · cases hbf : hb
      · -- jv = ell, hb = false -> next has idx' = idx, half' = true
        dsimp only [idx']
        simp only [h5, hbf, Bool.false_eq_true, and_false, ↓reduceIte, decide_true, Bool.false_bne]
        rcases hord with hlt | ⟨heq, _⟩
        · exact .inl hlt
        · right; refine ⟨heq, .inr ?_⟩
          apply Classical.byContradiction
          intro hlt128
          apply hhit
          refine ⟨h5, ?_⟩
          dsimp only [pos]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
      · -- jv = ell, hb = true -> next has idx' = idx + 1, half' = false
        dsimp only [idx']
        simp only [h5, hbf, and_self, ↓reduceIte, decide_true, bne_self_eq_false]
        rcases hord with hlt | ⟨heq, hor⟩
        · by_cases heq1 : target % 128 = idx + 1
          · exact .inr ⟨heq1, .inl trivial⟩
          · exact .inl (by omega)
        · rcases hor with hf | hge
          · rw [hbf] at hf; cases hf
          · apply False.elim; apply hhit; refine ⟨h5, ?_⟩; dsimp only [pos]; simp only [hbf, ↓reduceIte]; omega
    · -- jv < ell -> idx' = idx, half' = hb
      dsimp only [idx']
      have hbSame : (hb != false) = hb := by cases hb <;> rfl
      simp only [h5, false_and, ↓reduceIte, decide_false, hbSame]
      exact hord

theorem mult_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁₅ : K 15 = multC) :
    RegionSatisfiesContract book sponge K multSrc :=
  mult_region_of K "mldsa_mult" 5 6912#64 (by decide) h₁₅

/-! ## Region 14: `rowProg` (all rows of ML-DSA-65 / ML-DSA-87) -/

/-- What `rowProg` establishes for row `r < n`. -/
def RowOk_of (ell : Nat) (wOffset : Word) (aStep : Nat) (mem : Heap) (p t h _g w a z : Word) (r : Nat) : Prop :=
  let tr := t + w64 (1152 * r)
  let wr := tr + wOffset
  let hr := h + w64 (128 * r)
  let w1r := w + w64 (8 * r)
  let ar := a + w64 (aStep * r)
  unpackC mem (p + w64 (20 * r)) tr [0#64, 4#64] 0#64 ∧
  (∀ j, j < 256 → (polyVal mem wr j).toNat < q ∧ (polyVal mem hr j).toNat < 2) ∧
  (∀ k, k < 128 →
    wordByte (wd mem w1r (k / 8)) (k % 8) =
      UInt8.ofNat (useHint ((polyVal mem hr (2 * k)).getLsbD 0) (polyVal mem wr (2 * k)).toNat +
        16 * useHint ((polyVal mem hr (2 * k + 1)).getLsbD 0) (polyVal mem wr (2 * k + 1)).toNat)) ∧
  (MultInputsOk_of ell wOffset mem ar z (tr + 1024#64) → ∀ j, j < 256 → MultCoeffOk_of ell wOffset mem ar z (tr + 1024#64) j)

def RowOk (mem : Heap) (p t h _g w a z : Word) (r : Nat) : Prop :=
  let tr := t + w64 (1152 * r)
  let wr := tr + 6912#64
  let hr := h + w64 (128 * r)
  let w1r := w + w64 (8 * r)
  let ar := a + w64 (640 * r)
  unpackC mem (p + w64 (20 * r)) tr [0#64, 4#64] 0#64 ∧
  (∀ j, j < 256 → (polyVal mem wr j).toNat < q ∧ (polyVal mem hr j).toNat < 2) ∧
  (∀ k, k < 128 →
    wordByte (wd mem w1r (k / 8)) (k % 8) =
      UInt8.ofNat (useHint ((polyVal mem hr (2 * k)).getLsbD 0) (polyVal mem wr (2 * k)).toNat +
        16 * useHint ((polyVal mem hr (2 * k + 1)).getLsbD 0) (polyVal mem wr (2 * k + 1)).toNat)) ∧
  (MultInputsOk mem ar z (tr + 1024#64) → ∀ j, j < 256 → MultCoeffOk mem ar z (tr + 1024#64) j)

def rowC_of (kRows ell : Nat) (wOffset : Word) (aStep : Nat) : RegionContract := fun mem p n cs ret =>
  n ≠ 0#64 → n.toNat ≤ kRows →
    (∀ r, r < n.toNat → RowOk_of ell wOffset aStep mem p (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64)
      (cs.getD 3 0#64) (cs.getD 4 0#64) (cs.getD 5 0#64) r) ∧
    ret = cs.getD 6 0#64 + w64 (sumRange n.toNat fun r =>
      sumRange 256 fun j => if (polyVal mem (cs.getD 1 0#64 + w64 (128 * r)) j).getLsbD 0 then 1 else 0)

def rowC : RegionContract := fun mem p n cs ret =>
  n ≠ 0#64 → n.toNat ≤ 6 →
    (∀ r, r < n.toNat → RowOk mem p (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64)
      (cs.getD 3 0#64) (cs.getD 4 0#64) (cs.getD 5 0#64) r) ∧
    ret = cs.getD 6 0#64 + w64 (sumRange n.toNat fun r =>
      sumRange 256 fun j => if (polyVal mem (cs.getD 1 0#64 + w64 (128 * r)) j).getLsbD 0 then 1 else 0)

private theorem sumRange_256_halves (f : Nat → Nat) :
    sumRange 256 f = sumRange 128 (fun k => f k + f (k + 128)) := by
  have hsplit := Dsig.Emit.MlDsa.sumRange_add 128 f 128
  rw [show 128 + 128 = 256 by decide] at hsplit
  rw [hsplit]
  clear hsplit
  have hadd : ∀ m (g₁ g₂ : Nat → Nat), sumRange m g₁ + sumRange m g₂ = sumRange m (fun k => g₁ k + g₂ k) := by
    intro m g₁ g₂
    induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ,
        Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, ← ih]; omega
  rw [hadd]
  apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
  intro k _; rw [Nat.add_comm 128 k]

private theorem bit_lt2_toNat (x : Word) (hx : x.toNat < 2) :
    x.toNat = if x.getLsbD 0 then 1 else 0 := by
  have h01 : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases h01 with h | h <;> rw [← BitVec.testBit_toNat, h] <;> decide

private theorem evens_len_gen : ∀ l : List (W .u64), (rowProg.evens l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [rowProg.evens]
  | _ :: _ :: tl => by simp only [rowProg.evens, List.length_cons, evens_len_gen tl]; omega

private theorem odds_len_gen : ∀ l : List (W .u64), (rowProg.odds l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [rowProg.odds]
  | _ :: _ :: tl => by simp only [rowProg.odds, List.length_cons, odds_len_gen tl]; omega

private theorem evens_length (l : List (W .u64)) (hl : l.length = 16) : (rowProg.evens l).length = 8 := by
  rw [evens_len_gen, hl]

private theorem odds_length (l : List (W .u64)) (hl : l.length = 16) : (rowProg.odds l).length = 8 := by
  rw [odds_len_gen, hl]

private theorem evens_getD_gen (V : Nat → Word) :
    ∀ (l : List (W .u64)) (i : Nat), 2 * i + 1 < l.length →
      (vs V (rowProg.evens l)).getD i 0#64 = (vs V l).getD (2 * i) 0#64
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tl, i + 1, h => by
    have ih := evens_getD_gen V tl i (by simp at h; omega)
    simp only [rowProg.evens, vs, List.map_cons] at ih ⊢
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
    exact ih

private theorem odds_getD_gen (V : Nat → Word) :
    ∀ (l : List (W .u64)) (i : Nat), 2 * i + 1 < l.length →
      (vs V (rowProg.odds l)).getD i 0#64 = (vs V l).getD (2 * i + 1) 0#64
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tl, i + 1, h => by
    have ih := odds_getD_gen V tl i (by simp at h; omega)
    simp only [rowProg.odds, vs, List.map_cons] at ih ⊢
    rw [show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega]
    exact ih

private theorem evens_getD (V : Nat → Word) (l : List (W .u64)) (hl : l.length = 16) (i : Nat) (hi : i < 8) :
    (vs V (rowProg.evens l)).getD i 0#64 = (vs V l).getD (2 * i) 0#64 :=
  evens_getD_gen V l i (by omega)

private theorem odds_getD (V : Nat → Word) (l : List (W .u64)) (hl : l.length = 16) (i : Nat) (hi : i < 8) :
    (vs V (rowProg.odds l)).getD i 0#64 = (vs V l).getD (2 * i + 1) 0#64 :=
  odds_getD_gen V l i (by omega)

private theorem below_evens {n : Nat} : ∀ {l : List (W .u64)}, Below l n → Below (rowProg.evens l) n
  | [], _ => below_nil
  | [_], _ => below_nil
  | _ :: _ :: tl, h => fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact h w List.mem_cons_self
    · exact below_evens (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) w hw'

private theorem below_odds {n : Nat} : ∀ {l : List (W .u64)}, Below l n → Below (rowProg.odds l) n
  | [], _ => below_nil
  | [_], _ => below_nil
  | _ :: _ :: tl, h => fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact h w (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact below_odds (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) w hw'

private theorem wordByte_of_packRun (f : Nat → Nat) (hf : ∀ i, i < 16 → f i < 16)
    (acc : Word) (b : Nat) (hb : b < 8) :
    wordByte (packRun acc ((List.range 16).map f)) b =
      UInt8.ofNat (f (2 * b) + 16 * f (2 * b + 1)) := by
  apply uint8_eq_of_testBit
  intro k hk
  rw [wordByte_testBit, decide_eq_true hk, Bool.true_and, UInt8.toNat_ofNat',
    Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  have h1 := packRun_nibble f hf 16 (Nat.le_refl 16) acc (2 * b) (by omega) (by omega)
  have h2 := packRun_nibble f hf 16 (Nat.le_refl 16) acc (2 * b + 1) (by omega) (by omega)
  simp only [Nat.sub_self, Nat.sub_zero] at h1 h2
  have hlt1 : f (2 * b) < 16 := hf (2 * b) (by omega)
  have hlt2 : f (2 * b + 1) < 16 := hf (2 * b + 1) (by omega)
  rw [show f (2 * b) + 16 * f (2 * b + 1) = 2 ^ 4 * f (2 * b + 1) + f (2 * b) by omega,
    Nat.testBit_two_pow_mul_add _ hlt1]
  by_cases hk4 : k < 4
  · simp only [hk4, ite_true]
    have htb := congrArg (fun x : Nat => x.testBit k) h1
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk4, Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 4 * (2 * b) + k = 8 * b + k by omega,
      BitVec.testBit_toNat] at htb
    exact htb
  · simp only [hk4, ite_false]
    have htb := congrArg (fun x : Nat => x.testBit (k - 4)) h2
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true (by omega : k - 4 < 4),
      Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      show 4 * (2 * b + 1) + (k - 4) = 8 * b + k by omega, BitVec.testBit_toNat] at htb
    exact htb

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem row_region_of {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (name : String) (kRows ell : Nat) (wOffset : Word) (aStep : Nat)
    (h₇ : K 7 = unpackC) (h₁₃ : K 13 = hintC) (h₁₄ : K 14 = rowC_of kRows ell wOffset aStep)
    (h₁₅ : K 15 = multC_of ell wOffset) :
    RegionSatisfiesContract book sponge K (SemM.regionC 14 name 1 7 (rowProg wOffset (w64 aStep))) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₄]
  unfold rowProg
  mstep p hp
  mstep n hn
  mstep t ht
  mstep h hh
  mstep g hg
  mstep w hw
  mstep a ha
  mstep z hz
  mstep c hc
  mstep zero h0
  mstep one h1
  mstep four hfour
  mstep ku hku
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallU, _⟩
  mstep m hm
  mstep kh hkh
  mstep wa hwa
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro c' _ _ _ ⟨_, bc', hcallH, _⟩
  refine (bwp_cellsW (by widx) 8 0 (Nat.le_refl _)).step ?_
  intro x _ _ _ ⟨_, bx, lx, hx⟩
  refine (bwp_cellsW (by widx) 8 0 (Nat.le_refl _)).step ?_
  intro y _ _ _ ⟨_, by_, ly, hy⟩
  refine (bwp_sameL rfl (rowProg.evens x) (y.take 8) (below_evens (Below.mono' bx (by omega)))
    (fun u hu => by_ u (List.mem_of_mem_take hu))).step ?_
  intro _ _ _ _ ⟨_, hsameE⟩
  refine (bwp_sameL rfl (rowProg.odds x) (y.drop 8) (below_odds (Below.mono' bx (by omega)))
    (fun u hu => (Below.mono' by_ (by omega)) u (List.mem_of_mem_drop hu))).step ?_
  intro _ _ _ _ ⟨_, hsameO⟩
  mstep km hkm
  mstep ta hta
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallM, _⟩
  mstep p' hp'
  mstep t' ht'
  mstep h' hh'
  mstep g' hg'
  mstep w' hw'
  mstep a' ha'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz hnLe
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have et : V t.id = cs.getD 0 0#64 := ht.trans (hvc 0 (by decide))
  have eh : V h.id = cs.getD 1 0#64 := hh.trans (hvc 1 (by decide))
  have eg : V g.id = cs.getD 2 0#64 := hg.trans (hvc 2 (by decide))
  have ew : V w.id = cs.getD 3 0#64 := hw.trans (hvc 3 (by decide))
  have ea : V a.id = cs.getD 4 0#64 := ha.trans (hvc 4 (by decide))
  have ez : V z.id = cs.getD 5 0#64 := hz.trans (hvc 5 (by decide))
  have ec : V c.id = cs.getD 6 0#64 := hc.trans (hvc 6 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  -- Row 0 facts
  have hU0 : unpackC mem a0 (cs.getD 0 0#64) [0#64, 4#64] 0#64 := by
    have hcu := hcallU rfl rfl
    have hr7 : (cUnpack).toNat = 7 := rfl
    rw [hku, hr7, h₇, ep, et] at hcu
    dsimp only [List.map] at hcu
    rw [h0, hfour] at hcu
    exact hcu
  have hH0 := by
    have hch := hcallH rfl rfl
    have hr13 : (cHint).toNat = 13 := rfl
    rw [hkh, hr13, h₁₃, hwa, et, hm] at hch
    unfold hintC at hch
    simp only [List.map, List.getD_cons_zero, List.getD_cons_succ] at hch
    rw [eh, eg, h0, ec] at hch
    exact hch (by decide) (by decide) (by decide)
  obtain ⟨hHBounds, hc'Eq, hHPacks⟩ := hH0
  have h128N : (128#64 : Word).toNat = 128 := rfl
  have h0N : (0#64 : Word).toNat = 0 := rfl
  rw [h128N] at hHBounds hc'Eq hHPacks
  rw [h0N] at hHPacks
  have hrow0 : RowOk_of ell wOffset aStep mem a0 (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64)
      (cs.getD 3 0#64) (cs.getD 4 0#64) (cs.getD 5 0#64) 0 := by
    simp only [RowOk_of, Nat.mul_zero, show w64 0 = 0#64 from rfl, BitVec.add_zero]
    refine ⟨hU0, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h128 : j < 128
      · rw [polyVal_lo mem _ h128, polyVal_lo mem _ h128]
        have hb := hHBounds j h128
        exact ⟨hb.1, hb.2.2.1⟩
      · have hsub : j - 128 < 128 := by omega
        rw [show j = (j - 128) + 128 by omega, polyVal_hi mem _ hsub, polyVal_hi mem _ hsub]
        have hb := hHBounds (j - 128) hsub
        exact ⟨hb.2.1, hb.2.2.2⟩
    · intro k hk
      have hsameW : ∀ b, b < 8 →
          wd mem (cs.getD 3 0#64) b = (mem (cs.getD 2 0#64 + w64 b)).1 ∧
          wd mem (cs.getD 3 0#64) (8 + b) = (mem (cs.getD 2 0#64 + w64 b)).2 := fun b hb8 => by
        have he := hsameE b (by rw [evens_length x lx]; exact hb8) (by simp [ly]; omega)
        have ho := hsameO b (by rw [odds_length x lx]; exact hb8) (by simp [ly]; omega)
        rw [evens_getD V x lx b hb8, hx (2 * b) (by omega), eg] at he
        rw [odds_getD V x lx b hb8, hx (2 * b + 1) (by omega), eg] at ho
        have htakeY : (vs V (y.take 8)).getD b 0#64 = (vs V y).getD b 0#64 := by
          simp [vs_take, List.getD_eq_getElem?_getD, hb8]
        have hdropY : (vs V (y.drop 8)).getD b 0#64 = (vs V y).getD (8 + b) 0#64 := by
          simp [vs_drop, List.getD_eq_getElem?_getD]
        rw [htakeY, hy b (by omega), ew] at he
        rw [hdropY, hy (8 + b) (by omega), ew] at ho
        simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add] at he ho
        rw [← he, ← ho]
        simp only [wd, show 2 * b % 2 = 0 by omega, show 2 * b / 2 = b by omega, ↓reduceIte,
          show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
        exact ⟨trivial, rfl⟩
      by_cases hk64 : k < 64
      · have hpack := (hHPacks (k / 8) (by omega))
        rw [(hsameW (k / 8) (by omega)).1]
        have hcell : (mem (cs.getD 2 0#64 + w64 (k / 8))).1 =
            packRun 0#64 ((List.range 16).map fun u =>
              useHint ((polyVal mem (cs.getD 1 0#64) (16 * (k / 8) + u)).getLsbD 0)
                (polyVal mem (cs.getD 0 0#64 + wOffset) (16 * (k / 8) + u)).toNat) := by
          by_cases hk0 : k / 8 = 0
          · rw [hk0] at hpack ⊢
            simp only [↓reduceIte, show w64 0 = 0#64 from rfl, BitVec.add_zero, Nat.mul_zero, Nat.zero_add] at hpack ⊢
            rw [hpack.1]
            refine congrArg (packRun 0#64) ?_
            apply List.map_congr_left; intro u hu
            have hu16 : u < 16 := List.mem_range.1 hu
            rw [polyVal_lo mem _ (by omega), polyVal_lo mem _ (by omega)]
          · simp only [hk0, ↓reduceIte, Nat.sub_zero] at hpack
            rw [hpack.1]
            refine congrArg (packRun 0#64) ?_
            apply List.map_congr_left; intro u hu
            have hu16 : u < 16 := List.mem_range.1 hu
            rw [polyVal_lo mem _ (by omega), polyVal_lo mem _ (by omega)]
        rw [hcell, wordByte_of_packRun _ (fun _ _ => useHint_lt_16 _ _) 0#64 (k % 8) (Nat.mod_lt _ (by decide)),
          show 16 * (k / 8) + 2 * (k % 8) = 2 * k by omega,
          show 16 * (k / 8) + (2 * (k % 8) + 1) = 2 * k + 1 by omega]
      · have hpack := (hHPacks (k / 8 - 8) (by omega))
        rw [show k / 8 = 8 + (k / 8 - 8) by omega, (hsameW (k / 8 - 8) (by omega)).2]
        have hcell : (mem (cs.getD 2 0#64 + w64 (k / 8 - 8))).2 =
            packRun 0#64 ((List.range 16).map fun u =>
              useHint ((polyVal mem (cs.getD 1 0#64) (16 * (k / 8) + u)).getLsbD 0)
                (polyVal mem (cs.getD 0 0#64 + wOffset) (16 * (k / 8) + u)).toNat) := by
          by_cases hk8 : k / 8 - 8 = 0
          · rw [hk8] at hpack ⊢
            simp only [↓reduceIte, show w64 0 = 0#64 from rfl, BitVec.add_zero] at hpack ⊢
            rw [hpack.2]
            refine congrArg (packRun 0#64) ?_
            apply List.map_congr_left; intro u hu
            have hu16 : u < 16 := List.mem_range.1 hu
            rw [show 16 * (k / 8) + u = u + 128 by omega, polyVal_hi mem _ (by omega), polyVal_hi mem _ (by omega)]
          · simp only [hk8, ↓reduceIte, Nat.sub_zero] at hpack
            rw [hpack.2]
            refine congrArg (packRun 0#64) ?_
            apply List.map_congr_left; intro u hu
            have hu16 : u < 16 := List.mem_range.1 hu
            rw [show 16 * (k / 8) + u = (16 * (k / 8 - 8) + u) + 128 by omega,
              polyVal_hi mem _ (by omega), polyVal_hi mem _ (by omega)]
        rw [hcell, wordByte_of_packRun _ (fun _ _ => useHint_lt_16 _ _) 0#64 (k % 8) (Nat.mod_lt _ (by decide)),
          show 16 * (k / 8) + 2 * (k % 8) = 2 * k by omega,
          show 16 * (k / 8) + (2 * (k % 8) + 1) = 2 * k + 1 by omega]
    · intro hIn j hj
      have hcm := hcallM rfl rfl
      have hr15 : (cMult).toNat = 15 := rfl
      rw [hkm, hr15, h₁₅, ea, hm] at hcm
      unfold multC_of at hcm
      simp only [List.map, List.getD_cons_zero, List.getD_cons_succ] at hcm
      rw [ez, hta, et, h0] at hcm
      exact hcm (cs.getD 4 0#64) (cs.getD 5 0#64) (cs.getD 0 0#64 + 1024#64) 0 (by decide) rfl
        (by simp [w64]) (by simp [w64]) (by simp [w64]) (by simp) (by decide) (by simp [sumRange])
        hIn j hj (by
          by_cases h0j : j % 128 = 0
          · exact .inr ⟨h0j, .inl rfl⟩
          · exact .inl (by omega))
  have hc'Sum : V c'.id = cs.getD 6 0#64 + w64 (sumRange 256 fun j =>
      if (polyVal mem (cs.getD 1 0#64) j).getLsbD 0 then 1 else 0) := by
    rw [hc'Eq, sumRange_256_halves]
    refine congrArg (cs.getD 6 0#64 + ·) (congrArg w64 ?_)
    apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
    intro k hk
    have hb := hHBounds k hk
    rw [polyVal_lo mem _ hk, polyVal_hi mem _ hk, bit_lt2_toNat _ hb.2.2.1, bit_lt2_toNat _ hb.2.2.2]
  by_cases h0' : V n'.id = 0#64
  · have hzero : (V n'.id).toNat = 0 := hz_iff.1 h0'
    have hn1 : a1.toNat = 1 := by omega
    have hmF : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨(fun r hr => by rw [show r = 0 by omega]; exact hrow0), ?_⟩
    rw [hretDone hmF, hc'Sum, hn1]
    simp [sumRange, w64]
  · have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr14 : (cRow).toNat = 14 := rfl
    rw [hr14, h₁₄] at hrec
    unfold rowC_of at hrec
    simp only [vs, List.map, List.getD_cons_zero, List.getD_cons_succ] at hrec
    rw [hp', ep, ht', et, hh', eh, hg', eg, hw', ew, ha', ea, ez, hc'Sum] at hrec
    obtain ⟨hRows, hRet⟩ := hrec h0' (by omega)
    refine ⟨fun r hr => ?_, ?_⟩
    · match r with
      | 0 => exact hrow0
      | r + 1 =>
        have hr' := hRows r (by omega)
        have shift (x : Word) (n : Nat) :
            x + w64 n + w64 (n * r) = x + w64 (n * (r + 1)) := by
          rw [BitVec.add_assoc, ← w64_add, Nat.mul_succ, Nat.add_comm n]
        simp only [RowOk_of, show (20#64 : Word) = w64 20 from rfl, show (1152#64 : Word) = w64 1152 from rfl,
          show (128#64 : Word) = w64 128 from rfl, show (8#64 : Word) = w64 8 from rfl, shift] at hr' ⊢
        exact hr'
    · rw [hRet, hl, sumRange_shift_one (V n'.id).toNat]
      have hshift : ∀ r, cs.getD 1 0#64 + 128#64 + w64 (128 * r) =
          cs.getD 1 0#64 + w64 (128 * (r + 1)) := by
        intro r
        rw [BitVec.add_assoc, show (128#64 : Word) = w64 128 from rfl, ← w64_add, Nat.mul_succ, Nat.add_comm 128]
      simp only [Nat.mul_zero, show w64 0 = 0#64 from rfl, BitVec.add_zero, hshift]
      rw [w64_add, BitVec.add_assoc]

theorem row_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₇ : K 7 = unpackC) (h₁₃ : K 13 = hintC) (h₁₄ : K 14 = rowC) (h₁₅ : K 15 = multC) :
    RegionSatisfiesContract book sponge K rowSrc :=
  row_region_of K "mldsa_row" 6 5 6912#64 640 h₇ h₁₃ h₁₄ h₁₅

#assert_std_axioms bwp_useHintW hint_region mult_region_of mult_region row_region_of row_region

end PanZk.Zkvm.MlDsaBook
