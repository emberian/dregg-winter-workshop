-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.ByteSpec

/-! # The byte regions satisfy their contracts -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (handleByte)
open PanZk.Zkvm.MlDsaBook (wd wordByte vs lanes_left bwp_lowW bwp_loopW w64_add shl_nat)

set_option autoImplicit false



theorem toNat_lit {x : Word} {k : Nat} (h : x = BitVec.ofNat 64 k) (hk : k < 18446744073709551616) : x.toNat = k := by
  rw [h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hk

theorem mux_true {b : Bool} {x y : Word} (h : b = true) : (if b then x else y) = x := by
  subst h; rfl

theorem mux_false {b : Bool} {x y : Word} (h : b = false) : (if b then x else y) = y := by
  subst h; rfl

theorem or_bit {a b : Word} (h : (a ||| b).getLsbD 0 = true) : a.getLsbD 0 = true ∨ b.getLsbD 0 = true := by
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at h
  exact h

theorem and_bit {a b : Word} (h : (a &&& b).getLsbD 0 = true) : a.getLsbD 0 = true ∧ b.getLsbD 0 = true := by
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
  exact h

theorem not_mask_bit {b : Bool} (h : (~~~ maskOf b).getLsbD 0 = true) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem mask_bit {p : Prop} [Decidable p] (h : (maskOf (decide p)).getLsbD 0 = true) : p := by
  rw [maskOf_getLsbD_zero] at h
  exact of_decide_eq_true h

theorem bit0_shr (x : Word) (k : Nat) : (x >>> k).getLsbD 0 = decide (x.toNat / 2 ^ k % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bit0_nat (x : Word) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

theorem ite_bit0_shr {α : Type} (x : Word) (k : Nat) (a b : α) :
    (if (x >>> k).getLsbD 0 then a else b) = if x.toNat / 2 ^ k % 2 = 1 then a else b := by
  rw [bit0_shr]
  simp only [decide_eq_true_eq]

theorem ite_bit0_nat {α : Type} (x : Word) (a b : α) :
    (if x.getLsbD 0 then a else b) = if x.toNat % 2 = 1 then a else b := by
  rw [bit0_nat]
  simp only [decide_eq_true_eq]

/-- A word, or the word without its `s` low bits, as a number. -/
theorem mux_shr_toNat (x w : Word) (k s D : Nat) (hD : 2 ^ s = D) :
    (if (x >>> k).getLsbD 0 then w >>> s else w).toNat = if x.toNat / 2 ^ k % 2 = 1 then w.toNat / D else w.toNat := by
  rw [ite_bit0_shr]
  by_cases h : x.toNat / 2 ^ k % 2 = 1
  · rw [ite_eq_left h, ite_eq_left h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hD]
  · rw [ite_eq_right h, ite_eq_right h]

theorem mux_shr_toNat0 (x w : Word) (s D : Nat) (hD : 2 ^ s = D) :
    (if x.getLsbD 0 then w >>> s else w).toNat = if x.toNat % 2 = 1 then w.toNat / D else w.toNat := by
  rw [ite_bit0_nat]
  by_cases h : x.toNat % 2 = 1
  · rw [ite_eq_left h, ite_eq_left h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hD]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The cell a byte offset is in. -/
theorem shr4_w64 (x : Word) : x >>> 4 = w64 (x.toNat / 8 / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  show x.toNat / 16 = (BitVec.ofNat 64 (x.toNat / 8 / 2)).toNat
  rw [BitVec.toNat_ofNat]
  have hx : x.toNat < 18446744073709551616 := x.isLt
  have hm : x.toNat / 8 / 2 % 18446744073709551616 = x.toNat / 8 / 2 := Nat.mod_eq_of_lt (by omega)
  exact (by omega : x.toNat / 16 = x.toNat / 8 / 2).trans hm.symm

/-- Three conditional shifts by 32, 16 and 8 bits, told by the three low bits of `o`, are one shift by
`8 (o mod 8)` bits. -/
theorem select_shift (w o a1 a2 a3 : Nat)
    (h1 : a1 = if o / 4 % 2 = 1 then w / 4294967296 else w)
    (h2 : a2 = if o / 2 % 2 = 1 then a1 / 65536 else a1)
    (h3 : a3 = if o % 2 = 1 then a2 / 256 else a2) :
    a3 % 256 = w / 2 ^ (8 * (o % 8)) % 256 := by
  rcases Nat.mod_two_eq_zero_or_one (o / 4) with c2 | c2 <;>
    rcases Nat.mod_two_eq_zero_or_one (o / 2) with c1 | c1 <;>
    rcases Nat.mod_two_eq_zero_or_one o with c0 | c0
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 1 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 0 by omega)).trans rfl
    rw [e]
    rw [ite_eq_right (show ¬ o / 4 % 2 = 1 by omega)] at h1
    rw [ite_eq_right (show ¬ o / 2 % 2 = 1 by omega)] at h2
    rw [ite_eq_right (show ¬ o % 2 = 1 by omega)] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 256 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 1 by omega)).trans rfl
    rw [e]
    rw [ite_eq_right (show ¬ o / 4 % 2 = 1 by omega)] at h1
    rw [ite_eq_right (show ¬ o / 2 % 2 = 1 by omega)] at h2
    rw [ite_eq_left c0] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 65536 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 2 by omega)).trans rfl
    rw [e]
    rw [ite_eq_right (show ¬ o / 4 % 2 = 1 by omega)] at h1
    rw [ite_eq_left c1] at h2
    rw [ite_eq_right (show ¬ o % 2 = 1 by omega)] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 16777216 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 3 by omega)).trans rfl
    rw [e]
    rw [ite_eq_right (show ¬ o / 4 % 2 = 1 by omega)] at h1
    rw [ite_eq_left c1] at h2
    rw [ite_eq_left c0] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 4294967296 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 4 by omega)).trans rfl
    rw [e]
    rw [ite_eq_left c2] at h1
    rw [ite_eq_right (show ¬ o / 2 % 2 = 1 by omega)] at h2
    rw [ite_eq_right (show ¬ o % 2 = 1 by omega)] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 1099511627776 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 5 by omega)).trans rfl
    rw [e]
    rw [ite_eq_left c2] at h1
    rw [ite_eq_right (show ¬ o / 2 % 2 = 1 by omega)] at h2
    rw [ite_eq_left c0] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 281474976710656 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 6 by omega)).trans rfl
    rw [e]
    rw [ite_eq_left c2] at h1
    rw [ite_eq_left c1] at h2
    rw [ite_eq_right (show ¬ o % 2 = 1 by omega)] at h3
    omega
  · have e : (2 : Nat) ^ (8 * (o % 8)) = 72057594037927936 :=
      (congrArg (fun k : Nat => (2 : Nat) ^ (8 * k)) (show o % 8 = 7 by omega)).trans rfl
    rw [e]
    rw [ite_eq_left c2] at h1
    rw [ite_eq_left c1] at h2
    rw [ite_eq_left c0] at h3
    omega

/-- **What `byteAtM` computes**, on the values of its wires. -/
theorem byteAt_val (mem : Heap) (p x c1 c2 w w1 w2 w3 : Word)
    (hc1 : c1 = (mem (p + (x >>> 4))).1) (hc2 : c2 = (mem (p + (x >>> 4))).2)
    (hw : w = if (x >>> 3).getLsbD 0 then c2 else c1)
    (hw1 : w1 = if (x >>> 2).getLsbD 0 then w >>> 32 else w)
    (hw2 : w2 = if (x >>> 1).getLsbD 0 then w1 >>> 16 else w1)
    (hw3 : w3 = if x.getLsbD 0 then w2 >>> 8 else w2) :
    w3.toNat % 256 = (byteW mem p x).toNat := by
  have hW : w = wd mem p (x.toNat / 8) := by
    rw [hw, ite_bit0_shr, hc1, hc2, shr4_w64]
    unfold wd
    have e3 : x.toNat / 2 ^ 3 = x.toNat / 8 := rfl
    rw [e3]
    by_cases h : x.toNat / 8 % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (show ¬ x.toNat / 8 % 2 = 1 by omega)]
    · rw [ite_eq_right h, ite_eq_left (show x.toNat / 8 % 2 = 1 by omega)]
  have t1 := mux_shr_toNat x w 2 32 4294967296 rfl
  have t2 := mux_shr_toNat x w1 1 16 65536 rfl
  have t3 := mux_shr_toNat0 x w2 8 256 rfl
  rw [← hw1] at t1
  rw [← hw2] at t2
  rw [← hw3] at t3
  have sel : w3.toNat % 256 = w.toNat / 2 ^ (8 * (x.toNat % 8)) % 256 :=
    select_shift w.toNat x.toNat w1.toNat w2.toNat w3.toNat t1 t2 t3
  have hb : (byteW mem p x).toNat = (wd mem p (x.toNat / 8)).toNat / 2 ^ (8 * (x.toNat % 8)) % 256 := by
    unfold byteW wordByte
    rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow] <;> rfl
  rw [sel, hW, hb]

theorem off_succ (x : Word) (j : Nat) : x + w64 (j + 1) = x + 1#64 + w64 j := by
  rw [Nat.add_comm j 1, w64_add, ← BitVec.add_assoc] <;> rfl

theorem handleByte_of {c : Nat}
    (h : (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 45 ∨ c = 46 ∨ c = 95) : handleByte c = true := by
  unfold handleByte
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h]
  · simp [h]
  · simp [h]

theorem alnumByte_of {c : Nat} (h : (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57)) : alnumByte c = true := by
  unfold alnumByte
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]

theorem hexLower_of {c : Nat} (h : (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102)) : hexLower c = true := by
  unfold hexLower
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]

/-! ## The pieces of the programs -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool}
  {n : Nat} {es : ESt}

/-- `byteAtM p off` is byte `off` of the word array at cell `p`. -/
theorem byteAtM_bwp {p off : W .u64} (hp : p.id < n) (ho : off.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (byteAtM p off) (fun o n' _ => n < n' ∧ o.id < n' ∧
      (gVal = true → (V o.id).toNat = (byteW mem (V p.id) (V off.id)).toNat)) := by
  unfold byteAtM
  mstep ci hci
  mstep a ha
  mstep c hc
  mstep s3 hs3
  mstep hi hhi
  mstep w hw
  mstep s2 hs2
  mstep b2 hb2
  mstep w32 hw32
  mstep w1 hw1
  mstep s1 hs1
  mstep b1 hb1
  mstep w16 hw16
  mstep w2 hw2
  mstep b0 hb0
  mstep w8 hw8
  mstep w3 hw3
  refine (bwp_lowW (by decide) (by widx)).weaken ?_
  intro o _ _ _ ⟨_, ho', hlow⟩
  refine ⟨by omega, ho', fun gT => ?_⟩
  obtain ⟨hc1, hc2⟩ := hc gT
  have e4 : V ci.id = V off.id >>> 4 := hci
  have ea : V a.id = V p.id + (V off.id >>> 4) := ha.trans (by rw [e4])
  have hc1' : V c.1.id = (mem (V p.id + (V off.id >>> 4))).1 := by rw [← ea]; exact hc1
  have hc2' : V c.2.id = (mem (V p.id + (V off.id >>> 4))).2 := by rw [← ea]; exact hc2
  have hwv : V w.id = if (V off.id >>> 3).getLsbD 0 then V c.2.id else V c.1.id :=
    hw.trans (by rw [hhi, maskOf_getLsbD_zero, hs3] <;> rfl)
  have hw32' : V w32.id = V w.id >>> 32 := hw32
  have hw1v : V w1.id = if (V off.id >>> 2).getLsbD 0 then V w.id >>> 32 else V w.id :=
    hw1.trans (by rw [hb2, maskOf_getLsbD_zero, hs2, hw32'] <;> rfl)
  have hw16' : V w16.id = V w1.id >>> 16 := hw16
  have hw2v : V w2.id = if (V off.id >>> 1).getLsbD 0 then V w1.id >>> 16 else V w1.id :=
    hw2.trans (by rw [hb1, maskOf_getLsbD_zero, hs1, hw16'] <;> rfl)
  have hw8' : V w8.id = V w2.id >>> 8 := hw8
  have hw3v : V w3.id = if (V off.id).getLsbD 0 then V w2.id >>> 8 else V w2.id :=
    hw3.trans (by rw [hb0, maskOf_getLsbD_zero, hw8'] <;> rfl)
  have hb := byteAt_val mem (V p.id) (V off.id) (V c.1.id) (V c.2.id) (V w.id) (V w1.id) (V w2.id) (V w3.id)
    hc1' hc2' hwv hw1v hw2v hw3v
  rw [hlow]
  exact hb

/-- `hexValM c` requires a lowercase hexadecimal digit and returns its value. -/
theorem hexValM_bwp {c : W .u64} (hc : c.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (hexValM c) (fun o n' _ => n < n' ∧ o.id < n' ∧
      (gVal = true → ((48 ≤ (V c.id).toNat ∧ (V c.id).toNat ≤ 57) ∨ (97 ≤ (V c.id).toNat ∧ (V c.id).toNat ≤ 102)) ∧
        (V o.id).toNat = hexVal (V c.id).toNat)) := by
  unfold hexValM
  mstep c0 hc0
  mstep c9 hc9
  mstep ca hca
  mstep cf hcf
  mstep ge0 hge0
  mstep le9 hle9
  mstep digit hdigit
  mstep geA hgeA
  mstep leF hleF
  mstep letter hletter
  mstep ok hok
  mstep u1 hreq
  mstep vd hvd
  mstep c87 hc87
  mstep vl hvl
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, hmux⟩
  refine ⟨by omega, ho, fun gT => ?_⟩
  have k48 : (V c0.id).toNat = 48 := toNat_lit hc0 (by decide)
  have k57 : (V c9.id).toNat = 57 := toNat_lit hc9 (by decide)
  have k97 : (V ca.id).toNat = 97 := toNat_lit hca (by decide)
  have k102 : (V cf.id).toNat = 102 := toNat_lit hcf (by decide)
  have k87 : (V c87.id).toNat = 87 := toNat_lit hc87 (by decide)
  have r := hreq gT
  rw [hok] at r
  by_cases hdg : (V digit.id).getLsbD 0 = true
  · have hd2 := hdg
    rw [hdigit] at hd2
    obtain ⟨q1, q2⟩ := and_bit hd2
    rw [hge0] at q1
    rw [hle9] at q2
    have p1 := mask_bit q1
    have p2 := mask_bit q2
    rw [k48] at p1
    rw [k57] at p2
    have hle : V c0.id ≤ V c.id := by rw [BitVec.le_def, k48]; exact p1
    refine ⟨.inl ⟨p1, p2⟩, ?_⟩
    rw [hmux, mux_true hdg, hvd, BitVec.toNat_sub_of_le hle, k48]
    unfold hexVal
    rw [ite_eq_left p2]
  · have hdf : (V digit.id).getLsbD 0 = false := by
      cases h : (V digit.id).getLsbD 0
      · rfl
      · exact absurd h hdg
    rcases or_bit r with r | r
    · exact absurd r hdg
    · rw [hletter] at r
      obtain ⟨q1, q2⟩ := and_bit r
      rw [hgeA] at q1
      rw [hleF] at q2
      have p1 := mask_bit q1
      have p2 := mask_bit q2
      rw [k97] at p1
      rw [k102] at p2
      have hle : V c87.id ≤ V c.id := by rw [BitVec.le_def, k87]; omega
      have ng : ¬ (V c.id).toNat ≤ 57 := by omega
      refine ⟨.inr ⟨p1, p2⟩, ?_⟩
      rw [hmux, mux_false hdf, hvl, BitVec.toNat_sub_of_le hle, k87]
      unfold hexVal
      rw [ite_eq_right ng]

/-- `padPiecesM` requires the length to lie in the last of `nb` blocks and returns the padding's pieces. -/
theorem padPiecesM_bwp {constP zero one two four len nb : W .u64} (domOff : Nat)
    (hc : constP.id < n) (hz : zero.id < n) (ho : one.id < n) (ht : two.id < n) (hf : four.id < n)
    (hl : len.id < n) (hb : nb.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) (e2 : V two.id = 2#64) (e4 : V four.id = 4#64) :
    SemBWP mem sponge CallOk V g true n es (padPiecesM constP zero one two four len nb domOff) (fun ps n' _ =>
      n ≤ n' ∧ (∀ p ∈ ps, p.Lt n') ∧ 1 ≤ (V nb.id).toNat ∧ (V nb.id).toNat ≤ 4 ∧
      136 * (V nb.id).toNat - 136 ≤ (V len.id).toNat ∧ (V len.id).toNat < 136 * (V nb.id).toNat ∧
      ps.map (PieceW.val V) = padPiecesV (V constP.id) (V len.id).toNat (V nb.id).toNat domOff) := by
  unfold padPiecesM litW
  mstep u1 r1
  mstep u2 r2
  mstep h7 hh7
  mstep h3 hh3
  mstep hi hhi
  mstep c136 hc136
  mstep lo hlo
  mstep u3 r3
  mstep u4 r4
  mstep tail htail
  mstep single hsingle
  mstep domA hdomA
  mstep domB hdomB
  mstep domO hdomO
  mstep zl hzl
  mstep zlen hzlen
  mstep lastLen hlastLen
  mstep zOff hzOff
  mstep lastOff hlastOff
  have k1 : (V one.id).toNat = 1 := toNat_lit e1 (by decide)
  have k2 : (V two.id).toNat = 2 := toNat_lit e2 (by decide)
  have k4 : (V four.id).toNat = 4 := toNat_lit e4 (by decide)
  have k136 : (V c136.id).toNat = 136 := toNat_lit hc136 (by decide)
  have n1 : 1 ≤ (V nb.id).toNat := by rw [k1] at r1; exact r1
  have n4 : (V nb.id).toNat ≤ 4 := by rw [k4] at r2; exact r2
  have e7 : (V h7.id).toNat = (V nb.id).toNat * 128 := by
    rw [hh7]
    exact shl_nat (V nb.id) 7 18446744073709551616 (by omega) (Nat.le_refl _)
  have e3 : (V h3.id).toNat = (V nb.id).toNat * 8 := by
    rw [hh3]
    exact shl_nat (V nb.id) 3 18446744073709551616 (by omega) (Nat.le_refl _)
  have ehi : (V hi.id).toNat = 136 * (V nb.id).toNat := by
    rw [hhi, BitVec.toNat_add, e7, e3]
    exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
  have hle : V c136.id ≤ V hi.id := by rw [BitVec.le_def, ehi, k136]; omega
  have elo : (V lo.id).toNat = 136 * (V nb.id).toNat - 136 := by
    rw [hlo, BitVec.toNat_sub_of_le hle, ehi, k136]
  have r3' : 136 * (V nb.id).toNat - 136 ≤ (V len.id).toNat := by rw [elo] at r3; exact r3
  have r4' : (V len.id).toNat < 136 * (V nb.id).toNat := by rw [ehi] at r4; exact r4
  have hle2 : V len.id ≤ V hi.id := by rw [BitVec.le_def, ehi]; omega
  have etail : (V tail.id).toNat = 136 * (V nb.id).toNat - (V len.id).toNat := by
    rw [htail, BitVec.toNat_sub_of_le hle2, ehi]
  have zo : V zOff.id = w64 oZero := hzOff
  have lo' : V lastOff.id = w64 (domOff + 2) := hlastOff
  refine .pure fun _ _ _ => ⟨by omega, ?_, n1, n4, r3', r4', ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by widx, by widx, by widx, by widx⟩
    · exact ⟨by widx, by widx, by widx, by widx⟩
    · exact ⟨by widx, by widx, by widx, by widx⟩
  · show [(⟨V constP.id, V domO.id, V one.id, V zero.id⟩ : PieceV), ⟨V constP.id, V zOff.id, V zlen.id, V zero.id⟩,
        ⟨V constP.id, V lastOff.id, V lastLen.id, V zero.id⟩] = _
    unfold padPiecesV
    by_cases hs : V tail.id = V one.id
    · have hbit : (V single.id).getLsbD 0 = true := by
        rw [hsingle, maskOf_getLsbD_zero]
        exact decide_eq_true hs
      have ht1 : 136 * (V nb.id).toNat - (V len.id).toNat = 1 := by
        rw [← etail, hs]
        exact k1
      have a1 : V domO.id = w64 (domOff + 1) := hdomO.trans ((mux_true hbit).trans hdomA)
      have a2 : V zlen.id = 0#64 := hzlen.trans ((mux_true hbit).trans e0)
      have a3 : V lastLen.id = 0#64 := hlastLen.trans ((mux_true hbit).trans e0)
      rw [ite_eq_left ht1, a1, a2, a3, zo, lo', e1, e0]
    · have hbit : (V single.id).getLsbD 0 = false := by
        rw [hsingle, maskOf_getLsbD_zero]
        exact decide_eq_false hs
      have ht1 : ¬ 136 * (V nb.id).toNat - (V len.id).toNat = 1 := by
        intro h
        apply hs
        apply BitVec.eq_of_toNat_eq
        rw [etail, h, k1]
      have hle3 : V two.id ≤ V tail.id := by rw [BitVec.le_def, etail, k2]; omega
      have a1 : V domO.id = w64 domOff := hdomO.trans ((mux_false hbit).trans hdomB)
      have a2 : V zlen.id = w64 (136 * (V nb.id).toNat - (V len.id).toNat - 2) := by
        rw [hzlen, mux_false hbit, hzl]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le hle3, etail, k2]
        show _ = (BitVec.ofNat 64 (136 * (V nb.id).toNat - (V len.id).toNat - 2)).toNat
        rw [BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have a3 : V lastLen.id = 1#64 := hlastLen.trans ((mux_false hbit).trans e1)
      rw [ite_eq_right ht1, a1, a2, a3, zo, lo', e1, e0]

/-- `piecesM dst off ps`: region `29`'s contract for each piece, and the offset after them. -/
theorem piecesM_bwp {book : SemBook} {K : BookContracts book} (h₂₉ : K ridBytes = webBytesC) {dst : W .u64} :
    ∀ (ps : List PieceW) {off : W .u64} {n : Nat} {es : ESt}, dst.id < n → off.id < n → (∀ p ∈ ps, p.Lt n) →
    SemBWP mem sponge (ContractCallOk K mem) V g true n es (piecesM dst off ps) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      PiecesAt mem (V dst.id) (V off.id) (ps.map (PieceW.val V)) ∧
      V o.id = piecesEnd (V off.id) (ps.map (PieceW.val V)))
  | [], off, n, es, _, ho, _ => by
    unfold piecesM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, ho, trivial, rfl⟩
  | p :: ps, off, n, es, hd, ho, hps => by
    obtain ⟨p1, p2, p3, p4⟩ := hps p List.mem_cons_self
    unfold piecesM
    mstep k hk
    refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> widx)).step ?_
    intro r _ _ _ ⟨_, _, hcall, _⟩
    mstep off' hoff'
    refine (piecesM_bwp h₂₉ ps (by widx) (by widx) (fun q hq => by
      obtain ⟨q1, q2, q3, q4⟩ := hps q (List.mem_cons_of_mem _ hq)
      exact ⟨by omega, by omega, by omega, by omega⟩)).weaken ?_
    intro o _ _ _ ⟨_, ho', hrest, hend⟩
    have hsr := hcall rfl rfl
    have hr : (BitVec.ofNat 64 ridBytes).toNat = ridBytes := rfl
    rw [hk, hr, h₂₉] at hsr
    show n ≤ _ ∧ o.id < _ ∧
      (webBytesC mem (V p.len.id) (V p.mode.id) [V dst.id, V off.id, V p.src.id, V p.sOff.id] 0#64 ∧
        PiecesAt mem (V dst.id) (V off.id + V p.len.id) (ps.map (PieceW.val V))) ∧
      V o.id = piecesEnd (V off.id + V p.len.id) (ps.map (PieceW.val V))
    refine ⟨by omega, ho', ⟨hsr, ?_⟩, ?_⟩
    · rw [← hoff']; exact hrest
    · rw [hend, hoff']

end

/-! ## Region `29` -/

set_option maxHeartbeats 1600000 in
theorem webBytes_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₉ : K ridBytes = webBytesC) : RegionSatisfiesContract book sponge K webBytesSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₉]
  unfold webBytesProg
  mstep cnt hcnt
  mstep mode hmode
  mstep dst hdst
  mstep dOff hdOff
  mstep src hsrc
  mstep sOff hsOff
  mstep zero h0
  mstep one h1
  mstep two h2
  mstep more hmore
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (byteAtM_bwp (by widx) (by widx)).step ?_
  intro x _ _ _ ⟨_, _, hx⟩
  refine (byteAtM_bwp (by widx) (by widx)).step ?_
  intro y _ _ _ ⟨_, _, hy⟩
  mstep u1 hxy
  mstep ca hca
  mstep cz hcz
  mstep c0 hc0
  mstep c9 hc9
  mstep geA hgeA
  mstep leZ hleZ
  mstep lower hlower
  mstep ge0 hge0
  mstep le9 hle9
  mstep digit hdigit
  mstep alnum halnum
  mstep cDash hcDash
  mstep cDot hcDot
  mstep cUnder hcUnder
  mstep isDash hisDash
  mstep isDot hisDot
  mstep isUnder hisUnder
  mstep p0 hp0
  mstep punct hpunct
  mstep handleOk hhandleOk
  mstep m1 hm1
  mstep m2 hm2
  mstep notM1 hnotM1
  mstep notM2 hnotM2
  mstep ok1 hok1
  mstep ok2 hok2
  mstep u2 hreq1
  mstep u3 hreq2
  refine .pure fun _ _ _ => ?_
  mstep cnt' hcnt'
  mstep d' hd'
  mstep s' hs'
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩
  intro i hi
  have en : V cnt.id = a0 := hcnt.trans e0
  have emode : V mode.id = a1 := hmode.trans e1
  have edst : V dst.id = cs.getD 0 0#64 := hdst.trans (hvc 0 (by decide))
  have edOff : V dOff.id = cs.getD 1 0#64 := hdOff.trans (hvc 1 (by decide))
  have esrc : V src.id = cs.getD 2 0#64 := hsrc.trans (hvc 2 (by decide))
  have esOff : V sOff.id = cs.getD 3 0#64 := hsOff.trans (hvc 3 (by decide))
  have nz : a0 ≠ 0#64 := fun z => by
    rw [z] at hi
    exact Nat.not_lt_zero _ hi
  have hmT : (V more.id).getLsbD 0 = true := by
    rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq, en]
    exact nz
  have gT : (true && (V more.id).getLsbD 0) = true := by rw [hmT] <;> rfl
  have bx := hx gT
  have by' := hy gT
  have exy : V x.id = V y.id := hxy gT
  have hbyte : byteW mem (V dst.id) (V dOff.id) = byteW mem (V src.id) (V sOff.id) :=
    UInt8.toNat_inj.mp (by rw [← bx, ← by', exy])
  have k97 : (V ca.id).toNat = 97 := toNat_lit hca (by decide)
  have k122 : (V cz.id).toNat = 122 := toNat_lit hcz (by decide)
  have k48 : (V c0.id).toNat = 48 := toNat_lit hc0 (by decide)
  have k57 : (V c9.id).toNat = 57 := toNat_lit hc9 (by decide)
  have hAl : (V alnum.id).getLsbD 0 = true →
      (97 ≤ (V y.id).toNat ∧ (V y.id).toNat ≤ 122) ∨ (48 ≤ (V y.id).toNat ∧ (V y.id).toNat ≤ 57) := by
    intro r
    rw [halnum] at r
    rcases or_bit r with r | r
    · rw [hlower] at r
      obtain ⟨q1, q2⟩ := and_bit r
      rw [hgeA] at q1
      rw [hleZ] at q2
      have p1 := mask_bit q1
      have p2 := mask_bit q2
      rw [k97] at p1
      rw [k122] at p2
      exact .inl ⟨p1, p2⟩
    · rw [hdigit] at r
      obtain ⟨q1, q2⟩ := and_bit r
      rw [hge0] at q1
      rw [hle9] at q2
      have p1 := mask_bit q1
      have p2 := mask_bit q2
      rw [k48] at p1
      rw [k57] at p2
      exact .inr ⟨p1, p2⟩
  have hPu : (V punct.id).getLsbD 0 = true →
      (V y.id).toNat = 45 ∨ (V y.id).toNat = 46 ∨ (V y.id).toNat = 95 := by
    intro r
    rw [hpunct] at r
    rcases or_bit r with r | r
    · rw [hp0] at r
      rcases or_bit r with r | r
      · rw [hisDash] at r
        exact .inl (toNat_lit ((mask_bit r).trans hcDash) (by decide))
      · rw [hisDot] at r
        exact .inr (.inl (toNat_lit ((mask_bit r).trans hcDot) (by decide)))
    · rw [hisUnder] at r
      exact .inr (.inr (toNat_lit ((mask_bit r).trans hcUnder) (by decide)))
  have hM1 : a1 = 1#64 → handleByte (V y.id).toNat = true := by
    intro hm
    have r := hreq1 gT
    rw [hok1] at r
    rcases or_bit r with r | r
    · rw [hnotM1, hm1] at r
      exact absurd (emode.trans (hm.trans h1.symm)) (of_decide_eq_false (not_mask_bit r))
    · rw [hhandleOk] at r
      rcases or_bit r with r | r
      · rcases hAl r with q | q
        · exact handleByte_of (.inl q)
        · exact handleByte_of (.inr (.inl q))
      · rcases hPu r with q | q | q
        · exact handleByte_of (.inr (.inr (.inl q)))
        · exact handleByte_of (.inr (.inr (.inr (.inl q))))
        · exact handleByte_of (.inr (.inr (.inr (.inr q))))
  have hM2 : a1 = 2#64 → alnumByte (V y.id).toNat = true := by
    intro hm
    have r := hreq2 gT
    rw [hok2] at r
    rcases or_bit r with r | r
    · rw [hnotM2, hm2] at r
      exact absurd (emode.trans (hm.trans h2.symm)) (of_decide_eq_false (not_mask_bit r))
    · exact alnumByte_of (hAl r)
  have en' : V cnt'.id = a0 - 1#64 := by rw [hcnt', en, h1]
  obtain ⟨hl, _⟩ := lanes_left nz en'
  match i, hi with
  | 0, _ =>
    rw [off_zero, off_zero, ← edst, ← edOff, ← esrc, ← esOff, ← by']
    exact ⟨hbyte, hM1, hM2⟩
  | j + 1, hj =>
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hsr := hcall rfl
    have hr : (BitVec.ofNat 64 ridBytes).toNat = ridBytes := rfl
    rw [hr, h₂₉] at hsr
    have hj' : byteW mem (V dst.id) (V d'.id + w64 j) = byteW mem (V src.id) (V s'.id + w64 j) ∧
        (V mode.id = 1#64 → handleByte (byteW mem (V src.id) (V s'.id + w64 j)).toNat = true) ∧
        (V mode.id = 2#64 → alnumByte (byteW mem (V src.id) (V s'.id + w64 j)).toNat = true) :=
      hsr j (show j < (V cnt'.id).toNat by omega)
    rw [hd', hs', emode] at hj'
    rw [off_succ, off_succ, ← edst, ← edOff, ← esrc, ← esOff]
    exact hj'

/-! ## Region `30` -/

set_option maxHeartbeats 1600000 in
theorem webHex_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₃₀ : K ridHex = webHexC) : RegionSatisfiesContract book sponge K webHexSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₃₀]
  unfold webHexProg
  mstep cnt hcnt
  mstep ix hix
  mstep buf hbuf
  mstep dig hdig
  mstep zero h0
  mstep one h1
  mstep more hmore
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  mstep i2 hi2
  mstep o1 ho1
  mstep o2 ho2
  refine (byteAtM_bwp (by widx) (by widx)).step ?_
  intro c1 _ _ _ ⟨_, _, hc1⟩
  refine (byteAtM_bwp (by widx) (by widx)).step ?_
  intro c2 _ _ _ ⟨_, _, hc2⟩
  refine (byteAtM_bwp (by widx) (by widx)).step ?_
  intro d _ _ _ ⟨_, _, hd⟩
  refine (hexValM_bwp (by widx)).step ?_
  intro v1 _ _ _ ⟨_, _, hv1⟩
  refine (hexValM_bwp (by widx)).step ?_
  intro v2 _ _ _ ⟨_, _, hv2⟩
  mstep hi4 hhi4
  mstep v hv
  mstep u1 hreq
  refine .pure fun _ _ _ => ?_
  mstep cnt' hcnt'
  mstep ix' hix'
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩
  intro k hk
  have en : V cnt.id = a0 := hcnt.trans e0
  have eix : V ix.id = a1 := hix.trans e1
  have ebuf : V buf.id = cs.getD 0 0#64 := hbuf.trans (hvc 0 (by decide))
  have edig : V dig.id = cs.getD 1 0#64 := hdig.trans (hvc 1 (by decide))
  have nz : a0 ≠ 0#64 := fun z => by
    rw [z] at hk
    exact Nat.not_lt_zero _ hk
  have hmT : (V more.id).getLsbD 0 = true := by
    rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq, en]
    exact nz
  have gT : (true && (V more.id).getLsbD 0) = true := by rw [hmT] <;> rfl
  have ei2 : V i2.id = a1 <<< 1 := hi2.trans (by rw [eix] <;> rfl)
  have eo1 : V o1.id = (a1 <<< 1) + 1#64 := by rw [ho1, ei2]
  have eo2 : V o2.id = (a1 <<< 1) + 2#64 := by rw [ho2, ei2]
  have en' : V cnt'.id = a0 - 1#64 := by rw [hcnt', en, h1]
  obtain ⟨hl, _⟩ := lanes_left nz en'
  match k, hk with
  | 0, _ =>
    obtain ⟨rg1, ev1⟩ := hv1 gT
    obtain ⟨rg2, ev2⟩ := hv2 gT
    have b1 := hexVal_lt rg1
    have b2 := hexVal_lt rg2
    rw [← ev1] at b1
    rw [← ev2] at b2
    have e16 : (V hi4.id).toNat = (V v1.id).toNat * 16 := by
      rw [hhi4]
      exact shl_nat (V v1.id) 4 18446744073709551616 (by omega) (Nat.le_refl _)
    have small : (V v1.id).toNat * 16 + (V v2.id).toNat < 2 ^ 64 := by omega
    have esum : 16 * (V v1.id).toNat + (V v2.id).toNat = (V d.id).toNat := by
      rw [← hreq gT, hv, BitVec.toNat_add, e16, Nat.mod_eq_of_lt small]
      omega
    rw [off_zero, ← ebuf, ← edig, ← eo1, ← eo2, ← eix, ← hc1 gT, ← hc2 gT, ← hd gT]
    exact ⟨hexLower_of rg1, hexLower_of rg2, by rw [← ev1, ← ev2]; exact esum⟩
  | j + 1, hj =>
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hsr := hcall rfl
    have hr : (BitVec.ofNat 64 ridHex).toNat = ridHex := rfl
    rw [hr, h₃₀] at hsr
    have hj' : hexLower (byteW mem (V buf.id) (((V ix'.id + w64 j) <<< 1) + 1#64)).toNat = true ∧
        hexLower (byteW mem (V buf.id) (((V ix'.id + w64 j) <<< 1) + 2#64)).toNat = true ∧
        16 * hexVal (byteW mem (V buf.id) (((V ix'.id + w64 j) <<< 1) + 1#64)).toNat +
          hexVal (byteW mem (V buf.id) (((V ix'.id + w64 j) <<< 1) + 2#64)).toNat =
          (byteW mem (V dig.id) (V ix'.id + w64 j)).toNat :=
      hsr j (show j < (V cnt'.id).toNat by omega)
    rw [hix', eix] at hj'
    rw [off_succ, ← ebuf, ← edig]
    exact hj'

#assert_std_axioms byteAt_val byteAtM_bwp hexValM_bwp padPiecesM_bwp piecesM_bwp webBytes_region webHex_region

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
