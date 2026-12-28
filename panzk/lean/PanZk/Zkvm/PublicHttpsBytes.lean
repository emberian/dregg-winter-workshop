-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.MlDsaBook.Ball

import PanZk.WitnessedCall.ResponseWords

/-! # Byte reads for the public HTTPS regions

The stream reader uses two 64-bit words per cell. The block reader
selects from four words, wrapping at 32 bytes.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW recAt allocD_bwp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (byteOf streamByte)
open PanZk.WitnessedCall.Resp (bit_k)

set_option autoImplicit false
set_option maxRecDepth 4096

section Gadgets
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool}

theorem treeRet_bwp {h : DW} {nextRec nextOut : U} {n : Nat} {es : ESt}
    (hh : h.Lt n) (hr : nextRec.id < n) (ho : nextOut.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (treeRet h nextRec nextOut) (fun ret n' _ =>
      n ≤ n' ∧ ret.id < n' ∧ (gVal = true →
        recAt mem (mem (V ret.id)).1 = h.v V ∧
        mem (mem (V ret.id)).2 = (V nextRec.id, V nextOut.id))) := by
  unfold treeRet
  refine (allocD_bwp hh).step ?_
  intro root _ _ _ ⟨_, hroot, hrec⟩
  refine (bwp_consAllocW (by omega) (by omega)).step ?_
  intro tail _ _ _ ⟨_, htail, hmtail, _⟩
  refine (bwp_consAllocW (by dsimp only [W.fromHashPtr]; omega)
    (by dsimp only [W.fromConsPtr]; omega)).step ?_
  intro r _ _ _ ⟨_, hr', hmr, _⟩
  refine .pure fun _ _ _ => ⟨by omega, by dsimp only [W.fromConsPtr]; omega, fun t => ?_⟩
  have hm1 : mem (V r.fromConsPtr.id) = (V root.id, V tail.id) := hmr t
  have hm2 : mem (V tail.id) = (V nextRec.id, V nextOut.id) := hmtail t
  exact ⟨by rw [hm1]; exact hrec t, by rw [hm1]; exact hm2⟩

/-! ## Pure byte-extraction bitvector arithmetic -/

private theorem mux_byte_extract (w : Word) (pos : Word) :
    let b2 := (pos >>> 2).getLsbD 0
    let w1 := if b2 then w >>> 32 else w
    let b1 := (pos >>> 1).getLsbD 0
    let w2 := if b1 then w1 >>> 16 else w1
    let b0 := pos.getLsbD 0
    let w3 := if b0 then w2 >>> 8 else w2
    w3.toNat % 2 ^ 8 = byteOf w (pos.toNat % 8) := by
  dsimp only
  have shift : ∀ (b : Bool) (x : Word) (k : Nat),
      (if b = true then x >>> k else x) = x >>> (if b = true then k else 0) := by
    intro b x k
    cases b <;> simp
  rw [shift, shift, shift, ← BitVec.shiftRight_add, ← BitVec.shiftRight_add]
  have sum : (if (pos >>> 2).getLsbD 0 = true then 32 else 0) +
      (if (pos >>> 1).getLsbD 0 = true then 16 else 0) +
      (if pos.getLsbD 0 = true then 8 else 0) = 8 * (pos.toNat % 8) := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, bit_k, bit_k, bit_k]
    simp only [decide_eq_true_eq, Nat.pow_zero, Nat.div_one, Nat.reducePow, Nat.add_zero]
    split <;> split <;> split <;> omega
  rw [← Nat.add_assoc, sum, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem readStreamByte_bwp {rbase pos : U} {n : Nat} {es : ESt}
    (hr : rbase.id < n) (hp : pos.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readStreamByte rbase pos) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ (gVal = true →
        (V o.id).toNat = streamByte mem (V rbase.id) (V pos.id).toNat)) := by
  unfold readStreamByte
  mstep cellIdx hci
  mstep addr ha
  refine (bwp_consReadW (p := addr.toConsPtr) (by widx)).step ?_
  intro c _ _ _ ⟨_, _, _, hc, _⟩
  mstep s3 hs3
  mstep hiWord hhi
  mstep w0 hw0
  mstep s2 hs2
  mstep b2 hb2
  mstep w0s hw0s
  mstep w1 hw1
  mstep s1 hs1
  mstep b1 hb1
  mstep w1s hw1s
  mstep w2 hw2
  mstep b0 hb0
  mstep w2s hw2s
  mstep w3 hw3
  refine (bwp_lowW (by decide) (by widx)).weaken ?_
  intro o _ _ _ ⟨_, bo, ho⟩
  refine ⟨by omega, bo, fun t => ?_⟩
  have ⟨hc1, hc2⟩ := hc t
  change V c.1.id = (mem (V addr.id)).1 at hc1
  change V c.2.id = (mem (V addr.id)).2 at hc2
  have haddr : V addr.id = V rbase.id + BitVec.ofNat 64 ((V pos.id).toNat / 16) := by
    rw [ha, hci]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := (V pos.id).isLt; omega)]
    rfl
  rw [haddr] at hc1 hc2
  have hhiB : (V hiWord.id).getLsbD 0 = !decide ((V pos.id).toNat % 16 < 8) := by
    rw [hhi, hs3, maskOf_getLsbD_zero, BitVec.getLsbD_ushiftRight, bit_k]
    change decide ((V pos.id).toNat / 8 % 2 = 1) = _
    by_cases h : (V pos.id).toNat % 16 < 8
    · have h' : (V pos.id).toNat / 8 % 2 = 0 := by omega
      simp [h, h']
    · have h' : (V pos.id).toNat / 8 % 2 = 1 := by omega
      simp [h, h']
  have hw0Val : V w0.id =
      if (V pos.id).toNat % 16 < 8 then (mem (V rbase.id + BitVec.ofNat 64 ((V pos.id).toNat / 16))).1
      else (mem (V rbase.id + BitVec.ofNat 64 ((V pos.id).toNat / 16))).2 := by
    rw [hw0, hhiB, hc1, hc2]
    by_cases hlt : (V pos.id).toNat % 16 < 8 <;> simp [hlt]
  rw [ho, hw3, hw2s, hw2, hw1s, hw1, hw0s, hb0, hb1, hb2, hs1, hs2,
    hw0Val]
  simp only [maskOf_getLsbD_zero]
  exact mux_byte_extract _ (V pos.id)

theorem readBlockByte_bwp {d : DW} {k : U} {n : Nat} {es : ESt}
    (hd : d.Lt n) (hk : k.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readBlockByte d k) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧
        (V o.id).toNat = byteOf ((d.v V).words.getD (((V k.id).toNat / 8) % 4) 0#64) ((V k.id).toNat % 8)) := by
  obtain ⟨da, db, dc, dd⟩ := hd
  unfold readBlockByte
  mstep s4 hs4
  mstep b4 hb4
  mstep s3 hs3
  mstep b3 hb3
  mstep lo hlo
  mstep hi hhi
  mstep w0 hw0
  mstep s2 hs2
  mstep b2 hb2
  mstep w0s hw0s
  mstep w1 hw1
  mstep s1 hs1
  mstep b1 hb1
  mstep w1s hw1s
  mstep w2 hw2
  mstep b0 hb0
  mstep w2s hw2s
  mstep w3 hw3
  refine (bwp_lowW (by decide) (by widx)).weaken ?_
  intro o _ _ _ ⟨_, bo, ho⟩
  refine ⟨by omega, bo, ?_⟩
  have hb4' : (V b4.id).getLsbD 0 = decide ((((V k.id).toNat / 8) % 4) / 2 = 1) := by
    rw [hb4, hs4, maskOf_getLsbD_zero, BitVec.getLsbD_ushiftRight, bit_k]
    change decide ((V k.id).toNat / 16 % 2 = 1) = _
    rw [show (V k.id).toNat / 16 % 2 = ((V k.id).toNat / 8) % 4 / 2 by omega]
  have hb3' : (V b3.id).getLsbD 0 = decide ((((V k.id).toNat / 8) % 4) % 2 = 1) := by
    rw [hb3, hs3, maskOf_getLsbD_zero, BitVec.getLsbD_ushiftRight, bit_k]
    change decide ((V k.id).toNat / 8 % 2 = 1) = _
    rw [show (V k.id).toNat / 8 % 2 = ((V k.id).toNat / 8) % 4 % 2 by omega]
  have hw0Val : V w0.id = (d.v V).words.getD (((V k.id).toNat / 8) % 4) 0#64 := by
    rw [hw0, hb4', hlo, hhi, hb3']
    have hq : ((V k.id).toNat / 8) % 4 = 0 ∨ ((V k.id).toNat / 8) % 4 = 1 ∨
              ((V k.id).toNat / 8) % 4 = 2 ∨ ((V k.id).toNat / 8) % 4 = 3 := by omega
    rcases hq with h | h | h | h <;> simp [h, Dg.words, DW.v]
  rw [ho, hw3, hw2s, hw2, hw1s, hw1, hw0s, hb0, hb1, hb2, hs1, hs2,
    hw0Val]
  simp only [maskOf_getLsbD_zero]
  exact mux_byte_extract _ (V k.id)


end Gadgets

#assert_std_axioms treeRet_bwp readStreamByte_bwp readBlockByte_bwp
end PanZk.Zkvm.SolanaSquared.PublicHttps
