-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueSound
import Dsig.Tactics.KernelDecide

/-! Rounding and pure-word multiplication in the matrix dealer's price
calculation. The same root table and the same multiply/divide order as
ScoringDealer are used, with zero `SOp.mul64` wiring slots. -/

namespace PanZk.Zkvm.GeneralVenueBook
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW minM_bwp sub_word restM_bwp)
open Margin (join readWide product wideAdd_bwp wideLt_bwp)

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem shr62_exact (x y : Word) (small : y.toNat < 2^62) :
    ((x >>> (62 : Nat)) ||| (y <<< (2 : Nat))).toNat = join x y / 2^62 := by
  have hx : x.toNat >>> 62 < 2^2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hy : (y <<< (2 : Nat)).toNat = y.toNat <<< 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_or,hy,BitVec.toNat_ushiftRight,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold join
  omega

theorem shr62_bwp {p : Wide} (ha : p.1.id < n) (hb : p.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (shr62 p) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = readWide V p / 2^62) := by
  unfold shr62 lit
  bstep lim hl
  bstep check small
  bstep lo hlo
  bstep hi hhi
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_,hr,_,e⟩
  refine ⟨by omega,hr,?_⟩
  rw [hl] at small
  rw [e,hlo,hhi]
  exact shr62_exact _ _ small

namespace Dealer

theorem table_range (k : Nat) (hk : k ≤ 62) : ScoringDealer.table k < 2^64 := by
  have h : (List.range 63).all (fun j => decide (ScoringDealer.table j < 2^64)) = true := by kernel_decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

theorem bitRead (x : Word) (i : Nat) (hi : i < 64) :
    (x >>> (UInt8.ofNat i).toNat).getLsbD 0 = x.toNat.testBit i := by
  rw [BitVec.getLsbD_ushiftRight, UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.getLsbD]

theorem msb (x : Word) :
    (x >>> (63 : UInt8).toNat).getLsbD 0 = true ↔ 2 * ScoringDealer.one ≤ x.toNat := by
  change (x >>> (UInt8.ofNat 63).toNat).getLsbD 0 = true ↔ _
  rw [bitRead _ _ (by decide), Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  unfold ScoringDealer.one
  omega

/-! ### Pure-word 64x64 -> 128 multiplication (`mulBit`, `mul64Loop`, `mul64Pure`, `mulD`) -/

theorem mod_two_pow_succ_bit (b k : Nat) :
    b % 2^(k + 1) = b % 2^k + (if b.testBit k then 2^k else 0) := by
  have h := Nat.div_add_mod (b % 2^(k + 1)) (2^k)
  rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  rcases Nat.mod_two_eq_zero_or_one (b / 2^k) with hz | ho
  · rw [hz] at h; simp [hz]; omega
  · rw [ho] at h; simp [ho]; omega

theorem shift_split_64 (p : Word) (k : Nat) (hk0 : 0 < k) (hk : k < 64) :
    (p <<< (UInt8.ofNat k).toNat).toNat +
      2^64 * (p >>> (UInt8.ofNat (64 - k)).toNat).toNat = p.toNat * 2^k := by
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (show k < 256 by omega),
      Nat.mod_eq_of_lt (show 64 - k < 256 by omega),
      BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hpow : 2^(64 - k) * 2^k = 2^64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hdm := Nat.div_add_mod p.toNat (2^(64 - k))
  have hmul : 2^64 * (p.toNat / 2^(64 - k)) + (p.toNat % 2^(64 - k)) * 2^k = p.toNat * 2^k := by
    calc 2^64 * (p.toNat / 2^(64 - k)) + (p.toNat % 2^(64 - k)) * 2^k
        = (2^(64 - k) * 2^k) * (p.toNat / 2^(64 - k)) + (p.toNat % 2^(64 - k)) * 2^k := by rw [hpow]
      _ = (2^(64 - k) * (p.toNat / 2^(64 - k)) + p.toNat % 2^(64 - k)) * 2^k := by
          rw [Nat.add_mul, Nat.mul_right_comm]
      _ = p.toNat * 2^k := by rw [hdm]
  have hlt : (p.toNat % 2^(64 - k)) * 2^k < 2^64 := by
    have hrem : p.toNat % 2^(64 - k) < 2^(64 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    calc (p.toNat % 2^(64 - k)) * 2^k < 2^(64 - k) * 2^k := Nat.mul_lt_mul_of_pos_right hrem (Nat.two_pow_pos _)
      _ = 2^64 := hpow
  have hmod : (p.toNat * 2^k) % 2^64 = (p.toNat % 2^(64 - k)) * 2^k := by
    rw [← hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.add_comm]
  exact hmul

theorem wide_acc_step (accLo accHi loPart hiPart : Word) (total : Nat)
    (htot : accLo.toNat + 2^64 * accHi.toNat + (loPart.toNat + 2^64 * hiPart.toNat) = total)
    (hbound : total < 2^64 * 2^64) :
    let lo := accLo + loPart
    let carry : Word := if decide (lo.toNat < accLo.toNat) = true then w64 1 else w64 0
    join lo (accHi + hiPart + carry) = total := by
  intro lo carry
  have hlo_lt := accLo.isLt
  have hlp_lt := loPart.isLt
  have hlo_val : lo.toNat = (accLo.toNat + loPart.toNat) % 2^64 := by
    change (accLo + loPart).toNat = _
    rw [BitVec.toNat_add]
  have hc_eq : lo.toNat + 2^64 * carry.toNat = accLo.toNat + loPart.toNat := by
    unfold carry
    by_cases hwrap : 2^64 ≤ accLo.toNat + loPart.toNat
    · have hlo_sub : lo.toNat = accLo.toNat + loPart.toNat - 2^64 := by
        rw [hlo_val]; omega
      have hlt : lo.toNat < accLo.toNat := by omega
      simp only [hlt, decide_true, ↓reduceIte, show (w64 1).toNat = 1 from rfl]
      omega
    · have hlo_add : lo.toNat = accLo.toNat + loPart.toNat := by
        rw [hlo_val]; exact Nat.mod_eq_of_lt (by omega)
      have hnlt : ¬ (lo.toNat < accLo.toNat) := by omega
      simp only [hnlt, decide_false, Bool.false_eq_true, ↓reduceIte, show (w64 0).toNat = 0 from rfl]
      omega
  have hhi_sum : accHi.toNat + hiPart.toNat + carry.toNat < 2^64 := by
    have h1 : lo.toNat + 2^64 * (accHi.toNat + hiPart.toNat + carry.toNat) = total := by
      have hre : accLo.toNat + 2^64 * accHi.toNat + (loPart.toNat + 2^64 * hiPart.toNat) =
          (accLo.toNat + loPart.toNat) + 2^64 * (accHi.toNat + hiPart.toNat) := by omega
      rw [hre, ← hc_eq] at htot
      omega
    omega
  have hhi1 : (accHi + hiPart).toNat = accHi.toNat + hiPart.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hhi2 : (accHi + hiPart + carry).toNat = accHi.toNat + hiPart.toNat + carry.toNat := by
    rw [BitVec.toNat_add, hhi1, Nat.mod_eq_of_lt hhi_sum]
  unfold join
  rw [show (18446744073709551616 : Nat) = 2^64 by decide, hhi2]
  omega

theorem mulBit_bwp {a b z one : U} {acc : Wide} {k : Nat}
    (hz : V z.id = w64 0) (hone : V one.id = w64 1) (hk : k < 64)
    (hacc : readWide V acc = (V a.id).toNat * ((V b.id).toNat % 2^k))
    (ha : a.id < n) (hb : b.id < n) (hz' : z.id < n) (ho' : one.id < n)
    (hlo : acc.1.id < n) (hhi : acc.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (mulBit a b z one acc k) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      readWide V r = (V a.id).toNat * ((V b.id).toNat % 2^(k + 1))) := by
  have hbound : (V a.id).toNat * ((V b.id).toNat % 2^(k + 1)) < 2^64 * 2^64 := by
    have ha_lt : (V a.id).toNat < 2^64 := (V a.id).isLt
    have hb_lt : (V b.id).toNat % 2^(k + 1) < 2^64 := by
      have h1 : (V b.id).toNat % 2^(k + 1) < 2^(k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2 : 2^(k + 1) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.mul_lt_mul'' ha_lt hb_lt
  cases k with
  | zero =>
    unfold mulBit
    bstep s hs
    bstep bit hbit
    bstep p hp
    simp only [show (0 == 0) = true from rfl, ↓reduceIte, pure_bind]
    bstep lo hlo'
    bstep lt hlt
    bstep carry hcarry
    bstep hi1 hhi1
    bstep hi hhi'
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    have hbit' : (V bit.id).getLsbD 0 = (V b.id).toNat.testBit 0 := by
      rw [hbit, maskOf_getLsbD_zero, hs]; exact bitRead _ 0 (by decide)
    have hp_nat : (V p.id).toNat = if (V b.id).toNat.testBit 0 then (V a.id).toNat else 0 := by
      rw [hp, hbit', hz]; split <;> rfl
    have htot : (V acc.1.id).toNat + 2^64 * (V acc.2.id).toNat + ((V p.id).toNat + 2^64 * (V z.id).toNat) =
        (V a.id).toNat * ((V b.id).toNat % 2^1) := by
      have hacc' : (V acc.1.id).toNat + 2^64 * (V acc.2.id).toNat = (V a.id).toNat * ((V b.id).toNat % 2^0) := by
        simpa [readWide, join] using hacc
      rw [hacc', hp_nat, hz, show (w64 0).toNat = 0 from rfl, mod_two_pow_succ_bit (V b.id).toNat 0,
          Nat.mul_add]
      split <;> simp
    have hres := wide_acc_step (V acc.1.id) (V acc.2.id) (V p.id) (V z.id) _ htot hbound
    dsimp only [readWide]
    rw [hlo', hhi', hhi1, hcarry, hlt, maskOf_getLsbD_zero, hone, hz, hlo']
    rw [hz] at hres
    exact hres
  | succ k' =>
    unfold mulBit
    bstep s hs
    bstep bit hbit
    bstep p hp
    simp only [show (k' + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    bstep loPart hloPart
    bstep hiPart hhiPart
    bstep lo hlo'
    bstep lt hlt
    bstep carry hcarry
    bstep hi1 hhi1
    bstep hi hhi'
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    have hbit' : (V bit.id).getLsbD 0 = (V b.id).toNat.testBit (k' + 1) := by
      rw [hbit, maskOf_getLsbD_zero, hs]; exact bitRead _ (k' + 1) hk
    have hp_nat : (V p.id).toNat = if (V b.id).toNat.testBit (k' + 1) then (V a.id).toNat else 0 := by
      rw [hp, hbit', hz]; split <;> rfl
    have hshift : (V loPart.id).toNat + 2^64 * (V hiPart.id).toNat = (V p.id).toNat * 2^(k' + 1) := by
      rw [hloPart, hhiPart]
      exact shift_split_64 (V p.id) (k' + 1) (by omega) hk
    have htot : (V acc.1.id).toNat + 2^64 * (V acc.2.id).toNat + ((V loPart.id).toNat + 2^64 * (V hiPart.id).toNat) =
        (V a.id).toNat * ((V b.id).toNat % 2^(k' + 2)) := by
      have hacc' : (V acc.1.id).toNat + 2^64 * (V acc.2.id).toNat = (V a.id).toNat * ((V b.id).toNat % 2^(k' + 1)) := by
        simpa [readWide, join] using hacc
      rw [hacc', hshift, hp_nat, mod_two_pow_succ_bit (V b.id).toNat (k' + 1), Nat.mul_add]
      split <;> simp
    have hres := wide_acc_step (V acc.1.id) (V acc.2.id) (V loPart.id) (V hiPart.id) _ htot hbound
    dsimp only [readWide]
    rw [hlo', hhi', hhi1, hcarry, hlt, maskOf_getLsbD_zero, hone, hz, hlo']
    exact hres

theorem mul64Loop_bwp {a b z one : U} (hz : V z.id = w64 0) (hone : V one.id = w64 1)
    (k : Nat) (hk : k ≤ 64)
    (ha : a.id < n) (hb : b.id < n) (hz' : z.id < n) (ho' : one.id < n) :
    SemBWP mem sponge CallOk V g true n es (mul64Loop a b z one k) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      readWide V r = (V a.id).toNat * ((V b.id).toNat % 2^k)) := by
  induction k generalizing n es with
  | zero =>
    rw [mul64Loop]
    refine .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨hz', hz'⟩, ?_⟩
    simp [readWide, join, hz, w64, Nat.mod_one]
  | succ k ih =>
    rw [mul64Loop]
    refine (ih (by omega) ha hb hz' ho').step ?_
    intro acc _ _ _ ⟨hle, ⟨h1, h2⟩, hacc⟩
    refine (mulBit_bwp hz hone (by omega) hacc (by omega) (by omega) (by omega) (by omega) h1 h2).weaken ?_
    intro r _ _ _ ⟨hle2, hids, hr⟩
    exact ⟨by omega, hids, hr⟩

theorem mul64Pure_bwp {a b : U} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g true n es (mul64Pure a b) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      readWide V r = (V a.id).toNat * (V b.id).toNat) := by
  unfold mul64Pure lit
  bstep z hz
  bstep one hone
  refine (mul64Loop_bwp hz hone 64 (by decide) (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨_, hids, hr⟩
  refine ⟨by omega, hids, ?_⟩
  rw [Nat.mod_eq_of_lt (V b.id).isLt] at hr
  exact hr

theorem callMulShr62_bwp {a b : U} (ha : a.id < n) (hb : b.id < n)
    (hMul10 : ∀ x y r fl0 fl1,
      CallOk ⟨10#64, x, y, fl0, r, fl1, 0#64, []⟩ → r.toNat = x.toNat * y.toNat / 2^62) :
    SemBWP mem sponge CallOk V g true n es (next 10 a b []) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = (V a.id).toNat * (V b.id).toNat / 2^62) := by
  unfold next lit
  bstep k10 hk10
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by intro w hw; simp at hw)).weaken ?_
  intro r _ _ _ ⟨_, hr, hcall, _⟩
  refine ⟨by omega, hr, ?_⟩
  have hc := hcall rfl
  rw [hk10] at hc
  exact hMul10 _ _ _ _ _ hc

theorem callMulPair_bwp {a b : U} (ha : a.id < n) (hb : b.id < n)
    (hMul11 : ∀ x y ptr fl0 fl1,
      CallOk ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (mem ptr).1 (mem ptr).2 = x.toNat * y.toNat) :
    SemBWP mem sponge CallOk V g true n es (next 11 a b []) (fun ptr n' _ =>
      n ≤ n' ∧ ptr.id < n' ∧ join (mem (V ptr.id)).1 (mem (V ptr.id)).2 = (V a.id).toNat * (V b.id).toNat) := by
  unfold next lit
  bstep k11 hk11
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by intro w hw; simp at hw)).weaken ?_
  intro ptr _ _ _ ⟨_, hptr, hcall, _⟩
  refine ⟨by omega, hptr, ?_⟩
  have hc := hcall rfl
  rw [hk11] at hc
  exact hMul11 _ _ _ _ _ hc

theorem mulD_bwp {a b : U} (ha : a.id < n) (hb : b.id < n)
    (hMul11 : ∀ x y ptr fl0 fl1,
      CallOk ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (mem ptr).1 (mem ptr).2 = x.toNat * y.toNat) :
    SemBWP mem sponge CallOk V g true n es (mulD a b) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧ readWide V r = (V a.id).toNat * (V b.id).toNat) := by
  unfold mulD
  bfrag callMulPair_bwp ha hb hMul11 with ptr hptr
  refine (bwp_consReadW (by wlt)).weaken ?_
  intro pair _ _ _ ⟨_, h1, h2, hpr, _⟩
  refine ⟨by omega, ⟨h1, h2⟩, ?_⟩
  have hpr := hpr rfl
  unfold readWide
  dsimp only [W.toConsPtr] at hpr
  rw [hpr.1, hpr.2]
  exact hptr

theorem checkDivD_bwp {num : Wide} {den q : U}
    (ha : num.1.id < n) (hb : num.2.id < n) (hd : den.id < n) (hq : q.id < n)
    (hMul11 : ∀ x y ptr fl0 fl1,
      CallOk ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (mem ptr).1 (mem ptr).2 = x.toNat * y.toNat) :
    SemBWP mem sponge CallOk V g true n es (checkDivD num den q) (fun _ n' _ =>
      n ≤ n' ∧ 0 < (V den.id).toNat ∧ readWide V num / (V den.id).toNat = (V q.id).toNat) := by
  unfold checkDivD lit
  refine (mulD_bwp hq hd hMul11).step ?_
  intro p _ _ _ ⟨_, ⟨_, _⟩, hprod⟩
  refine (wideSub_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro r _ _ _ ⟨_, ⟨_, _⟩, sub⟩
  bstep z hz
  bstep _high he
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, hr⟩
  have hr := hr rfl
  refine ⟨by omega, by omega, ?_⟩
  have rem : readWide V r = (V r.1.id).toNat := by simp [readWide, join, he, hz, w64]
  rw [← sub, rem, hprod, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem restD_bwp {a b c d bound : U}
    (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) (hk : bound.id < n)
    (hMul11 : ∀ x y ptr fl0 fl1,
      CallOk ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (mem ptr).1 (mem ptr).2 = x.toNat * y.toNat) :
    SemBWP mem sponge CallOk V g true n es (restD a b c d bound) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧
      (V a.id).toNat * (V b.id).toNat + (V o.id).toNat = (V c.id).toNat * (V d.id).toNat ∧
      (V o.id).toNat < (V bound.id).toNat) := by
  unfold restD
  refine (mulD_bwp ha hb hMul11).step ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, hx⟩
  refine (mulD_bwp (by omega) (by omega) hMul11).step ?_
  intro y _ _ _ ⟨_, ⟨_, _⟩, hy⟩
  bstep r e
  bstep u lt
  bstep carry hcarry
  bstep zero h0
  bstep one h1
  bstep k hk'
  bstep hi hhi
  bstep u₂ same
  refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, lt⟩
  rw [hcarry, maskOf_getLsbD_zero, h0, h1] at hk'
  rw [hhi, hk'] at same
  have hx' : (V x.1.id).toNat + 2^64 * (V x.2.id).toNat = (V a.id).toNat * (V b.id).toNat := by
    simpa [readWide, join] using hx
  have hy' : (V y.1.id).toNat + 2^64 * (V y.2.id).toNat = (V c.id).toNat * (V d.id).toNat := by
    simpa [readWide, join] using hy
  have h1_lt := (V x.1.id).isLt
  have h2_lt := (V y.1.id).isLt
  have h3_lt := (V x.2.id).isLt
  have h4_lt := (V y.2.id).isLt
  rw [← hx', ← hy']
  by_cases hlt : (V y.1.id).toNat < (V x.1.id).toNat
  · have hsub : (V r.id).toNat = 2^64 + (V y.1.id).toNat - (V x.1.id).toNat := by
      rw [e, BitVec.toNat_sub]; omega
    have hhi_eq : (V x.2.id + 1#64) = V y.2.id := by
      simpa only [hlt, decide_true, ↓reduceIte] using same
    have hhi_nat : (V x.2.id).toNat + 1 = (V y.2.id).toNat ∨ (V x.2.id).toNat = 2^64 - 1 ∧ (V y.2.id).toNat = 0 := by
      have := congrArg BitVec.toNat hhi_eq
      rw [BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl] at this
      omega
    rcases hhi_nat with hok | ⟨hxtop, hy0⟩
    · omega
    · -- Impossible since x.2 = 2^64 - 1 and y.2 = 0 would mean y < x, wait: could (a*b) > (c*d)?
      -- Wait: if x.2 = 2^64 - 1, then a*b >= (2^64 - 1) * 2^64. Since a,b < 2^64,
      -- a*b <= (2^64 - 1)^2 = (2^64 - 2)*2^64 + 1 < (2^64 - 1)*2^64!
      have hmax : (V a.id).toNat * (V b.id).toNat ≤ (2^64 - 1) * (2^64 - 1) :=
        Nat.mul_le_mul (Nat.le_pred_of_lt (V a.id).isLt) (Nat.le_pred_of_lt (V b.id).isLt)
      omega
  · have hsub : (V r.id).toNat = (V y.1.id).toNat - (V x.1.id).toNat := by
      rw [e, sub_word (by omega)]
    have hhi_eq : (V x.2.id + 0#64) = V y.2.id := by
      simpa only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] using same
    have hhi_nat : (V x.2.id).toNat = (V y.2.id).toNat := by
      have := congrArg BitVec.toNat hhi_eq
      simpa using this
    omega

#assert_std_axioms shr62_bwp mulBit_bwp mul64Loop_bwp mul64Pure_bwp mulD_bwp checkDivD_bwp restD_bwp

/-! ### Q62 root table and sliced `fracLoop` / `logLoop` contracts -/

/-- The 31 pairs of Q62 root-table constants `(table (2*j+1), table (2*j+2))` committed at `(m 7).1`. -/
def TableAt (m : Heap) : Prop :=
  let ptr := (m (w64 7)).1
  ∀ j < 31, (m (ptr + w64 j)).1 = w64 (ScoringDealer.table (2 * j + 1)) ∧
            (m (ptr + w64 j)).2 = w64 (ScoringDealer.table (2 * j + 2))

theorem checkTable_bwp {ptr : U} (hp : ptr.id < n) (k : Nat) :
    SemBWP mem sponge CallOk V g true n es (checkTable ptr k) (fun _ n' _ =>
      n ≤ n' ∧ ∀ j < k,
        (mem (V ptr.id + w64 j)).1 = w64 (ScoringDealer.table (2 * j + 1)) ∧
        (mem (V ptr.id + w64 j)).2 = w64 (ScoringDealer.table (2 * j + 2))) := by
  induction k generalizing n es with
  | zero =>
    rw [checkTable]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ hj => by omega⟩
  | succ k ih =>
    rw [checkTable]
    refine (ih hp).step ?_
    intro _ _ _ _ ⟨hle, hprev⟩
    bstep p hp'
    bstep pair hpair
    unfold lit
    bstep c1 hc1
    bstep _e1 he1
    bstep c2 hc2
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_, _, he2⟩
    have he2 := he2 rfl
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases hlt : j < k
    · exact hprev j hlt
    · have hjk : j = k := by omega
      subst hjk
      have h1 := hpair.1
      have h2 := hpair.2
      dsimp only [W.toConsPtr] at h1 h2
      rw [hp'] at h1 h2
      rw [← h1, he1, hc1, ← h2, he2, hc2]
      exact ⟨rfl, rfl⟩

/-- Pure model of `m` remaining bit-steps of `fracLoop` starting at table index `k`. -/
def fracSteps (x : Nat) (f : Word) (k : Nat) : Nat → Nat
  | 0 => x
  | m + 1 =>
    let x' := if f.getLsbD 63 then x * ScoringDealer.table (k + 1) / 2^62 else x
    fracSteps x' (f <<< (1 : Nat)) (k + 1) m

theorem fracSteps_shift_prefix (fq : Word) (d : Nat) :
    ∀ k, k + d = 62 →
      fracSteps (ScoringDealer.fracProductPrefix fq.toNat k) (fq <<< (2 + k)) k d =
        ScoringDealer.fracProductPrefix fq.toNat 62 := by
  induction d with
  | zero =>
    intro k hk
    have : k = 62 := by omega
    subst this
    rfl
  | succ d ih =>
    intro k hk
    unfold fracSteps
    have hbit : (fq <<< (2 + k)).getLsbD 63 = fq.toNat.testBit (61 - k) := by
      rw [BitVec.getLsbD_shiftLeft]
      have hlt : 63 < 64 := by decide
      have hle : 2 + k ≤ 63 := by omega
      simp [hlt, hle, BitVec.getLsbD, show 63 - (2 + k) = 61 - k by omega]
    have hsh : (fq <<< (2 + k)) <<< (1 : Nat) = fq <<< (2 + (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [hbit, hsh]
    change fracSteps (ScoringDealer.fracProductPrefix fq.toNat (k + 1)) (fq <<< (2 + (k + 1))) (k + 1) d = _
    exact ih (k + 1) (by omega)

theorem fracSteps_eq_prefix (fq : Word) :
    fracSteps (2^62) (fq <<< (2 : UInt8).toNat) 0 62 = ScoringDealer.fracProductPrefix fq.toNat 62 := by
  simpa [ScoringDealer.fracProductPrefix, ScoringDealer.one] using fracSteps_shift_prefix fq 62 0 rfl

theorem fracPair_bwp {x f t : U} (hx : x.id < n) (hf : f.id < n) (ht : t.id < n)
    (hMul10 : ∀ a b r fl0 fl1,
      CallOk ⟨10#64, a, b, fl0, r, fl1, 0#64, []⟩ → r.toNat = a.toNat * b.toNat / 2^62) :
    SemBWP mem sponge CallOk V g true n es (fracPair x f t) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧
      (V r.id).toNat =
        if (V f.id).getLsbD 63 then (V x.id).toNat * (V t.id).toNat / 2^62 else (V x.id).toNat) := by
  unfold fracPair next lit
  bstep s hs
  bstep large hlarge
  refine bwp_withGuard_bind (by wlt) fun g' _ _ _ _ => ?_
  bstep k10 hk10
  refine (bwp_callW (carry := []) (by wlt) (by wlt) (by wlt) (fun _ h => nomatch h)).weaken ?_
  intro y _ _ _ ⟨_, _, hcall, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, hr, _, er⟩
  refine ⟨by omega, hr, ?_⟩
  have hbit : (V large.id).getLsbD 0 = (V f.id).getLsbD 63 := by
    rw [hlarge, maskOf_getLsbD_zero, hs, BitVec.getLsbD_ushiftRight]
    rfl
  rw [er, hbit]
  cases hb : (V f.id).getLsbD 63
  · rfl
  · have hgt : (true && (V large.id).getLsbD 0) = true := by rw [hbit, hb]; rfl
    have hc := hcall hgt
    rw [hk10] at hc
    exact hMul10 _ _ _ _ _ hc

/-- Pure model of one step of `logLoop`. -/
def logOne (x f : Word) : Word × Word :=
  let y := w64 (x.toNat * x.toNat / 2^62)
  let top := y >>> (63 : Nat)
  let nextX := if y.getLsbD 63 then y >>> (1 : Nat) else y
  (nextX, (f <<< (1 : Nat)) ||| top)

/-- Pure model of `m` remaining bit-steps of `logLoop`. -/
def logSteps (x f : Word) : Nat → Word
  | 0 => f
  | m + 1 =>
    let p := logOne x f
    logSteps p.1 p.2 m

theorem logPair_bwp {x f : U} (hx : x.id < n) (hf : f.id < n)
    (hMul10 : ∀ a b r fl0 fl1,
      CallOk ⟨10#64, a, b, fl0, r, fl1, 0#64, []⟩ → r.toNat = a.toNat * b.toNat / 2^62) :
    SemBWP mem sponge CallOk V g true n es (logPair x f) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      (V r.1.id, V r.2.id) = logOne (V x.id) (V f.id)) := by
  unfold logPair
  bfrag callMulShr62_bwp hx hx hMul10 with y hy
  bstep top htop
  bstep large hlarge
  bstep half hhalf
  bstep nextX hnextX
  bstep sf hsf
  bstep nextF hnextF
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  have hy_eq : V y.id = w64 ((V x.id).toNat * (V x.id).toNat / 2^62) := by
    apply BitVec.eq_of_toNat_eq
    rw [hy, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := (V y.id).isLt; omega
  have hbit : (V large.id).getLsbD 0 = (V y.id).getLsbD 63 := by
    rw [hlarge, maskOf_getLsbD_zero, htop, BitVec.getLsbD_ushiftRight]; rfl
  unfold logOne
  dsimp only
  rw [hnextX, hnextF, hsf, htop, hhalf, hbit, hy_eq]
  rfl

def logTail (acc x : Nat) : Nat → Nat → Nat
  | _, 0 => acc
  | k, d + 1 =>
    let p := ScoringDealer.logStep (acc, x) k
    logTail p.1 p.2 (k + 1) d

theorem logTail_prefix (x0 : Nat) (d : Nat) :
    ∀ k, logTail (ScoringDealer.logPrefix x0 k).1 (ScoringDealer.logPrefix x0 k).2 k d =
      (ScoringDealer.logPrefix x0 (k + d)).1 := by
  induction d with
  | zero => intro k; rfl
  | succ d ih =>
    intro k
    unfold logTail
    have hstep : ScoringDealer.logStep (ScoringDealer.logPrefix x0 k) k =
        ScoringDealer.logPrefix x0 (k + 1) := rfl
    rw [hstep, ih (k + 1), show k + 1 + d = k + (d + 1) by omega]

theorem logSteps_eq_tail (d : Nat) :
    ∀ k (x : Nat) (f : Word), k + d = 62 → x < 2^63 → f.toNat < 2^k →
      (logSteps (w64 x) f d).toNat = logTail (f.toNat * 2^d) x k d := by
  induction d with
  | zero =>
    intro k x f _ _ _
    simp [logSteps, logTail]
  | succ d ih =>
    intro k x f hkd hx hf
    unfold logSteps logTail logOne ScoringDealer.logStep
    dsimp only
    have hx_mod : (w64 x).toNat = x := by
      rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hx_mod]
    let y := x * x / 2^62
    have hy_lt : y < 2^64 := by
      have hsq : x * x < 2^63 * 2^63 := Nat.mul_lt_mul'' hx hx
      have hpow : 2^63 * 2^63 = 2^64 * 2^62 := by decide
      have : x * x < 2^64 * 2^62 := by omega
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^62)).mpr this
    have hy_mod : (w64 y).toNat = y := by
      rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy_lt]
    have hbit : (w64 y).getLsbD 63 = decide (2 * ScoringDealer.one ≤ y) := by
      have h1 : ((w64 y) >>> (63 : UInt8).toNat).getLsbD 0 = (w64 y).getLsbD 63 := by
        rw [BitVec.getLsbD_ushiftRight]; rfl
      rw [← h1]
      have h2 := msb (w64 y)
      rw [hy_mod] at h2
      cases h : ((w64 y) >>> (63 : UInt8).toNat).getLsbD 0
      · symm; exact decide_eq_false (fun hc => by have := h2.mpr hc; rw [h] at this; cases this)
      · symm; exact decide_eq_true (h2.mp h)
    have htop_nat : ((w64 y) >>> (63 : Nat)).toNat = if 2 * ScoringDealer.one ≤ y then 1 else 0 := by
      rw [BitVec.toNat_ushiftRight, hy_mod, Nat.shiftRight_eq_div_pow]
      unfold ScoringDealer.one
      split <;> omega
    have hf_sh : (f <<< (1 : Nat)).toNat = 2 * f.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have h2k : 2^k ≤ 2^61 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hf'_nat : ((f <<< (1 : Nat)) ||| ((w64 y) >>> (63 : Nat))).toNat =
        2 * f.toNat + (if 2 * ScoringDealer.one ≤ y then 1 else 0) := by
      rw [BitVec.toNat_or, hf_sh, htop_nat]
      have htop_lt : (if 2 * ScoringDealer.one ≤ y then 1 else 0) < 2^1 := by split <;> decide
      have := Nat.shiftLeft_add_eq_or_of_lt (a := f.toNat) (b := if 2 * ScoringDealer.one ≤ y then 1 else 0) (i := 1) htop_lt
      rw [Nat.shiftLeft_eq] at this
      rw [show (2 : Nat) * f.toNat = f.toNat * 2^1 by omega, ← this]
    have hf'_lt : ((f <<< (1 : Nat)) ||| ((w64 y) >>> (63 : Nat))).toNat < 2^(k + 1) := by
      rw [hf'_nat, Nat.pow_succ]
      split <;> omega
    have hnext_eq : (if (w64 y).getLsbD 63 = true then (w64 y) >>> (1 : Nat) else w64 y) =
        w64 (if 2 * ScoringDealer.one ≤ y then y / 2 else y) := by
      rw [hbit]
      by_cases hge : 2 * ScoringDealer.one ≤ y
      · simp only [hge, decide_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, hy_mod, Nat.shiftRight_eq_div_pow, w64, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnext_lt : (if 2 * ScoringDealer.one ≤ y then y / 2 else y) < 2^63 := by
      unfold ScoringDealer.one
      split <;> omega
    rw [hnext_eq]
    have hrec := ih (k + 1) (if 2 * ScoringDealer.one ≤ y then y / 2 else y)
      ((f <<< (1 : Nat)) ||| ((w64 y) >>> (63 : Nat))) (by omega) hnext_lt hf'_lt
    rw [hrec, hf'_nat]
    have hd_eq : d = 61 - k := by omega
    have h2mul : 2 * f.toNat * 2^d = f.toNat * 2^(d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2 f.toNat, Nat.mul_assoc, Nat.mul_comm 2 (2^d)]
    have hacc : (2 * f.toNat + (if 2 * ScoringDealer.one ≤ y then 1 else 0)) * 2^d =
        if 2 * ScoringDealer.one ≤ y then f.toNat * 2^(d + 1) + 2^(61 - k) else f.toNat * 2^(d + 1) := by
      rw [← hd_eq]
      by_cases hge : 2 * ScoringDealer.one ≤ y
      · simp only [hge, ↓reduceIte, Nat.add_mul, Nat.one_mul, h2mul]
      · simp only [hge, ↓reduceIte, Nat.add_zero, h2mul]
    rw [hacc]
    by_cases hge : 2 * ScoringDealer.one ≤ y
    · simp only [ScoringDealer.one, y] at hge ⊢
      simp only [hge, ↓reduceIte]
    · simp only [ScoringDealer.one, y] at hge ⊢
      simp only [hge, ↓reduceIte]

theorem logSteps_eq_prefix (x : Word) (hx : x.toNat < 2^63) :
    (logSteps x 0#64 62).toNat = (ScoringDealer.logPrefix x.toNat 62).1 := by
  have hx' : w64 x.toNat = x := by apply BitVec.eq_of_toNat_eq; simp [w64]
  have h1 := logSteps_eq_tail 62 0 x.toNat 0#64 rfl hx (by decide)
  rw [hx'] at h1
  have h2 := logTail_prefix x.toNat 62 0
  have h0 : ScoringDealer.logPrefix x.toNat 0 = (0, x.toNat) := rfl
  rw [h0, Nat.zero_add] at h2
  have hzero : (0#64 : Word).toNat * 2^62 = 0 := by decide
  rw [hzero] at h1
  rw [h1, h2]

#assert_std_axioms checkTable_bwp fracSteps_eq_prefix fracPair_bwp logPair_bwp logSteps_eq_prefix

theorem down_succ (x m i : Nat) :
    (if m.testBit i then (x / 2^(m % 2^i)) / 2^(2^i) else x / 2^(m % 2^i)) =
      x / 2^(m % 2^(i+1)) := by
  have e := Nat.div_add_mod (m % 2^(i+1)) (2^i)
  rw [Nat.pow_succ,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at e
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_succ,← e]
  rcases Nat.mod_two_eq_zero_or_one (m / 2^i) with h | h
  · simp [h]
  · simp [h,Nat.div_div_eq_div_mul,Nat.pow_add,Nat.mul_comm]

theorem downM_bwp {start d : U} (k : Nat) (hk : k ≤ 6) (h1 : start.id < n) (h2 : d.id < n) :
    SemBWP mem sponge CallOk V g true n es (downM start d k) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = (V start.id).toNat / 2^((V d.id).toNat % 2^k)) := by
  induction k generalizing n es with
  | zero =>
    rw [downM]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _,h1,by simp [Nat.mod_one]⟩
  | succ k ih =>
    rw [downM]
    bfrag ih (by omega) h1 h2 with x hx
    bstep shifted hs
    bstep bit hb
    bstep y hy
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro r _ _ _ ⟨_,hr,_,e⟩
    refine ⟨by omega,hr,?_⟩
    rw [hb,maskOf_getLsbD_zero,hs,bitRead _ _ (by omega)] at e
    have small : 2^k < 256 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)) (by decide)
    rw [e,← down_succ]
    split
    · rw [hy,BitVec.toNat_ushiftRight,UInt8.toNat_ofNat',Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,hx]
    · exact hx

theorem callFrac_bwp {P : Prop} {z f one : U} (hz : V z.id = w64 0)
    (hz' : z.id < n) (hf : f.id < n) (hone : one.id < n)
    (hFrac : ∀ f' x' r fl0 fl1,
      CallOk ⟨8#64, 0#64, f', fl0, r, fl1, 0#64, [x']⟩ →
      P → r.toNat = fracSteps x'.toNat f' 0 62) :
    SemBWP mem sponge CallOk V g true n es (next 8 z f [one]) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (P → (V r.id).toNat = fracSteps (V one.id).toNat (V f.id) 0 62)) := by
  unfold next lit
  bstep k8 hk8
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by intro w hw; simp at hw; subst hw; wlt)).weaken ?_
  intro r _ _ _ ⟨_, hr, hcall, _⟩
  refine ⟨by omega, hr, fun hP => ?_⟩
  have hc := hcall rfl
  simp only [List.map_cons, List.map_nil, hk8, hz] at hc
  exact hFrac _ _ _ _ _ hc hP

theorem callLog_bwp {z x : U} (hz : V z.id = w64 0) (hz' : z.id < n) (hx : x.id < n)
    (hLog : ∀ x' f' r fl0 fl1,
      CallOk ⟨9#64, 0#64, x', fl0, r, fl1, 0#64, [f']⟩ →
      r = logSteps x' f' 62) :
    SemBWP mem sponge CallOk V g true n es (next 9 z x [z]) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ V r.id = logSteps (V x.id) 0#64 62) := by
  unfold next lit
  bstep k9 hk9
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by intro w hw; simp at hw; subst hw; wlt)).weaken ?_
  intro r _ _ _ ⟨_, hr, hcall, _⟩
  refine ⟨by omega, hr, ?_⟩
  have hc := hcall rfl
  simp only [List.map_cons, List.map_nil, hk9, hz] at hc
  exact hLog _ _ _ _ _ hc

theorem expM_bwp {P : Prop} {b d chunks fq : U}
    (hb : b.id < n) (hd : d.id < n) (hc : chunks.id < n) (hf : fq.id < n)
    (hFrac : ∀ f x r fl0 fl1,
      CallOk ⟨8#64, 0#64, f, fl0, r, fl1, 0#64, [x]⟩ →
      P → r.toNat = fracSteps x.toNat f 0 62)
    (hMul11 : ∀ x y ptr fl0 fl1,
      CallOk ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (mem ptr).1 (mem ptr).2 = x.toNat * y.toNat) :
    SemBWP mem sponge CallOk V g true n es (exp b d chunks fq) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (P → (V r.id).toNat = ScoringDealer.exp2Neg (V b.id).toNat (V d.id).toNat)) := by
  unfold exp lit
  bstep scale hscale
  bstep unit hunit
  bstep z hz
  bfrag restD_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) hMul11 with r hr
  refine (mulD_bwp (by wlt) (by wlt) hMul11).step ?_
  intro p _ _ _ ⟨_, ⟨_, _⟩, hprod⟩
  bstep less hless
  refine (Gauge.widen_bwp (by wlt)).step ?_
  intro w _ _ _ ⟨_, ⟨_, _⟩, hw⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro num _ _ _ ⟨_, ⟨_, _⟩, hnum⟩
  refine (checkDivD_bwp (by wlt) (by wlt) (by wlt) (by wlt) hMul11).step ?_
  intro _ _ _ _ ⟨_, pos, div⟩
  bstep shFq hshFq
  bfrag callFrac_bwp hz (by wlt) (by wlt) (by wlt) hFrac with frac hfrac_raw
  have hfrac : P → (V frac.id).toNat = ScoringDealer.fracProductPrefix (V fq.id).toNat 62 := by
    intro hP
    rw [hfrac_raw hP, hscale, hshFq]
    exact fracSteps_eq_prefix (V fq.id)
  bfrag downM_bwp 6 (by decide) (by wlt) (by wlt) with x hx
  bstep none_ he
  bstep limit hlim
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro gone _ _ _ ⟨_, _, _, hg⟩
  bstep clamp hcl
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, eo⟩
  refine ⟨by omega, ho, fun hP => ?_⟩
  obtain ⟨eq, bound⟩ := hr
  rw [hunit, show (w64 1).toNat = 1 from rfl, Nat.mul_one] at eq
  have quotient : (V d.id).toNat / (V b.id).toNat = (V chunks.id).toNat := by
    rw [← eq, Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt bound, Nat.zero_add]
  have remEq : (V d.id).toNat % (V b.id).toNat = (V r.id).toNat := by
    rw [← eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bound]
  have pr : readWide V p = (V r.id).toNat * 2^62 := by
    rw [hprod, hscale]; rfl
  rw [hnum, pr, hw, hless, hunit, sub_word (by exact pos)] at div
  rw [show (w64 1).toNat = 1 from rfl, ← Nat.add_sub_assoc pos] at div
  rw [eo, hcl, he, hg, hlim, BitVec.getLsbD_or, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hz, hunit]
  simp only [Bool.or_eq_true, decide_eq_true_eq, ScoringDealer.exp2Neg, quotient, remEq,
    show (w64 62).toNat = 62 from rfl]
  by_cases big : 62 ≤ (V chunks.id).toNat
  · simp only [big, or_true, ↓reduceIte]; rfl
  · rw [ite_eq_right big]
    rw [hfrac hP, Nat.mod_eq_of_lt (show (V chunks.id).toNat < 2^6 by omega)] at hx
    unfold ScoringDealer.fracProduct ScoringDealer.one
    rw [div, ← hx]
    by_cases iszero : w64 0 = V x.id
    · rw [ite_eq_left (Or.inl iszero), ← iszero]
      rfl
    · rw [ite_eq_right (not_or.mpr ⟨iszero, big⟩), Nat.max_eq_right]
      apply Nat.one_le_iff_ne_zero.mpr
      intro zero
      exact iszero (BitVec.eq_of_toNat_eq zero.symm)

#assert_std_axioms downM_bwp expM_bwp

theorem normalized_shift (lo hi : Word) (j : Nat) (hj : j ≤ 9) :
    ((lo >>> (UInt8.ofNat j).toNat) ||| (hi <<< (UInt8.ofNat (64-j)).toNat)).toNat =
      join lo hi / 2^j % 2^64 := by
  rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat',Nat.mod_eq_of_lt (show j < 256 by omega),
    Nat.mod_eq_of_lt (show 64-j < 256 by omega),BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft]
  have power : (2:Nat)^j * 2^(64-j) = 2^64 := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have upper : (hi.toNat <<< (64 - j)) % 2^64 = (hi.toNat % 2^j) <<< (64-j) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,← power,Nat.mul_mod_mul_right]
  have low : lo.toNat >>> j < 2^(64-j) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm,power]
    exact lo.isLt
  rw [upper,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold join
  have vals : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def exponent (s k : Nat) := min k (Nat.log2 s - 62)

theorem exponent_test (s j : Nat) : 2^62 * 2^(j+1) ≤ s ↔ j+1 ≤ Nat.log2 s - 62 := by
  by_cases zero : s = 0
  · rw [zero,← Nat.pow_add]
    simp [Nat.log2_zero]
  · rw [← Nat.pow_add,← Nat.le_log2 zero]
    omega

theorem normBound_val (j : Nat) (hj : j < 9) :
    join (w64 (if j + 1 == 1 then 2^63 else 0)) (w64 (if j + 1 == 1 then 0 else 2^(j + 1 - 2))) =
      2^62 * 2^(j + 1) := by
  have vals : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem normM_bwp {s : Wide} {one z : U} (_hu : V one.id = w64 (2^62)) (hz : V z.id = w64 0)
    (k : Nat) (hk : k ≤ 9) (hs : s.1.id < n) (hs' : s.2.id < n) (h1 : one.id < n) (h2 : z.id < n) :
    SemBWP mem sponge CallOk V g true n es (normM s one z k) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧ (V r.1.id).toNat = exponent (readWide V s) k ∧
      (V r.2.id).toNat = readWide V s / 2^(exponent (readWide V s) k) % 2^64) := by
  induction k generalizing n es with
  | zero =>
    rw [normM]
    refine .pure fun _ _ _ => ⟨Nat.le_refl _,⟨h2,hs⟩,?_,?_⟩
    · simp [hz,exponent,w64]
    · simp only [exponent,Nat.zero_min,Nat.pow_zero,Nat.div_one,readWide,join]
      rw [show (18446744073709551616:Nat) = 2^64 by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (V s.1.id).isLt]
  | succ j ih =>
    rw [normM]
    refine (ih (by omega) hs hs' h1 h2).step ?_
    intro pair _ _ _ ⟨_,⟨_,_⟩,hm,hx⟩
    dsimp only
    unfold lit
    bstep bLo hbLo
    bstep bHi hbHi
    bfrag wideLt_bwp (by wlt) (by wlt) (by wlt) (by wlt) with less hl
    bstep ok ho
    bstep lower hlow
    bstep upper hupp
    bstep v hv
    bstep next hnew
    bstep idx hidx
    bstep exp_ hexp
    refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
    have pr : readWide V (bLo, bHi) = 2^62 * 2^(j+1) := by
      unfold readWide
      rw [hbLo, hbHi]
      exact normBound_val j (by omega)
    have test : (V ok.id).getLsbD 0 = true ↔ j+1 ≤ Nat.log2 (readWide V s) - 62 := by
      rw [ho,BitVec.getLsbD_not]
      rw [pr] at hl
      change (! (V less.id).getLsbD 0) = true ↔ _
      rw [← exponent_test,← Nat.not_lt,← hl]
      cases (V less.id).getLsbD 0 <;> decide
    have value : (V v.id).toNat = readWide V s / 2^(j+1) % 2^64 := by
      rw [hv,hlow,hupp]; exact normalized_shift _ _ _ hk
    have idx_ : (V idx.id).toNat = j+1 := by rw [hidx,w64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    dsimp only
    simp only [hexp,hnew,test]
    split
    · rename_i good
      simp only [exponent,Nat.min_eq_left good,idx_,value,and_self]
    · have same : exponent (readWide V s) (j+1) = exponent (readWide V s) j := by unfold exponent; omega
      rw [same]
      exact ⟨hm,hx⟩

/-- A sum of at most 512 word-sized exponentials fits in 73 bits.
Even a wrong, very small normalization cannot use the truncated high
word: the normalizer takes every applicable power through nine. -/
theorem norm_value {s x : Nat} (bounded : s < 2^73)
    (val : x = s / 2^(exponent s 9) % 2^64) (ok : x < 2^63) :
    exponent s 9 = Nat.log2 s - 62 ∧ x = s / 2^(Nat.log2 s - 62) := by
  have e : exponent s 9 = Nat.log2 s - 62 := by
    unfold exponent
    apply Nat.min_eq_right
    by_cases high : Nat.log2 s - 62 ≤ 9
    · exact high
    have big : 2^72 ≤ s := by
      rw [show 72 = 62 + (9+1) by decide, Nat.pow_add,exponent_test]
      omega
    have top : exponent s 9 = 9 := Nat.min_eq_left (by omega)
    rw [top, Nat.mod_eq_of_lt (by omega)] at val
    omega
  refine ⟨e,?_⟩
  rw [e] at val
  rw [val, Nat.mod_eq_of_lt]
  apply Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _) |>.mpr
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

def charge (b s : Nat) := (b * ScoringDealer.log2Ceil s + (2^62-1)) / 2^62

theorem charge_eq (b s : Nat) :
    charge b s = b * (s.log2-62) +
      (b * ((ScoringDealer.logPrefix (s / 2^(s.log2-62)) 62).1 + ScoringDealer.logSlack) + (2^62-1)) / 2^62 := by
  unfold charge ScoringDealer.log2Ceil ScoringDealer.one
  rw [Nat.add_assoc _ _ ScoringDealer.logSlack,Nat.mul_add,← Nat.mul_assoc b (s.log2-62) (2^62),
    Nat.add_assoc,Nat.add_comm (_ * 2^62),Nat.add_mul_div_right _ _ (by decide : 0 < 2^62),Nat.add_comm]

theorem cost_bwp {b : U} {s : Wide} (hb : b.id < n) (ha : s.1.id < n) (ha' : s.2.id < n)
    (hLog : ∀ x f r fl0 fl1,
      CallOk ⟨9#64, 0#64, x, fl0, r, fl1, 0#64, [f]⟩ →
      r = logSteps x f 62)
    (hMul11 : ∀ x y ptr fl0 fl1,
      CallOk ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (mem ptr).1 (mem ptr).2 = x.toNat * y.toNat) :
    SemBWP mem sponge CallOk V g true n es (cost b s) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (readWide V s < 2^73 → (V r.id).toNat = charge (V b.id).toNat (readWide V s))) := by
  unfold cost lit
  bstep z hz
  bstep unit hu
  refine (normM_bwp hu hz 9 (by decide) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro norm _ _ _ ⟨_,⟨_,_⟩,hn,hx⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,lowX⟩
  bstep lim hl
  bstep check top
  bfrag callLog_bwp hz (by wlt) (by wlt) hLog with logF hlogF
  bstep slack hs
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with q hq
  refine (mulD_bwp (by wlt) (by wlt) hMul11).step ?_
  intro prod _ _ _ ⟨_,⟨_,_⟩,hprod⟩
  bstep up hUp
  refine (Gauge.widen_bwp (by wlt)).step ?_
  intro w _ _ _ ⟨_,⟨_,_⟩,hw⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro rounded _ _ _ ⟨_,⟨_,_⟩,hr⟩
  refine (mulD_bwp (by wlt) (by wlt) hMul11).step ?_
  intro integer _ _ _ ⟨_,⟨_,_⟩,hint⟩
  bstep _fits fits
  bfrag shr62_bwp (by wlt) (by wlt) with frac hf
  refine (Ladder.plus_bwp (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨_,lr,he⟩
  refine ⟨by omega,lr,fun bounded => ?_⟩
  rw [hl] at top
  obtain ⟨e1,e2⟩ := norm_value bounded hx top
  rw [e1] at hn
  have i : (V integer.1.id).toNat = (V b.id).toNat * (Nat.log2 (readWide V s)-62) := by
    have h1 := hint
    unfold readWide at h1
    rw [fits, hz, hn] at h1
    simpa [join, w64] using h1
  have l : (V logF.id).toNat = (ScoringDealer.logPrefix (readWide V s / 2^(Nat.log2 (readWide V s)-62)) 62).1 := by
    rw [hlogF, logSteps_eq_prefix (V norm.2.id) top, e2]
  rw [l,hs] at hq
  rw [he,i,hf,hr,hprod,hw,hUp,hq,charge_eq]
  rfl

#assert_std_axioms normM_bwp cost_bwp

end Dealer
end PanZk.Zkvm.GeneralVenueBook
