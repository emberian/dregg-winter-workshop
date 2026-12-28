-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsBytes
import PanZk.Zkvm.SolanaSquaredKvLegBwp

/-! # The fixed-string matcher of public HTTPS region 27 -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Head

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes ascii isPrint isTchar)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The string loop accumulates a hit at the specified index, never a hit
at a different occurrence of the same character. The three literals in the
program are ASCII, so their characters and their UTF-8 bytes agree. -/
theorem byteMatchesStr_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {t : Bool} {n : Nat} {es : ESt}
    {idx b : U} {s : String} (hi : idx.id < n) (hb : b.id < n)
    (short : s.toList.length < 2 ^ 64)
    (ha : s.toList.map Char.toNat = ascii s) :
    SemBWP mem sp C V g t n es (byteMatchesStr idx b s) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 =
        decide ((ascii s)[(V idx.id).toNat]? = some (V b.id).toNat)) := by
  let I := fun (k : Nat) (acc : W .mask) (m : Nat) =>
    n ≤ m ∧ acc.id < m ∧ ((V acc.id).getLsbD 0 = true ↔
      (V idx.id).toNat < k ∧ (ascii s)[(V idx.id).toNat]? = some (V b.id).toNat)
  simp only [byteMatchesStr, lit]
  mstep one h1
  refine (SemBWP.of_semWP (wp_isZeroW (by widx))).step ?_
  intro z _ _ _ ⟨_, hz, _, hv⟩
  refine (KvLeg.bwp_forIn_range0 s.toList.length z _ I ⟨by omega, hz, ?_⟩ ?_).step ?_
  · rw [hv, h1, maskOf_getLsbD_zero]
    simp
  · intro i acc m es' lim h
    obtain ⟨hm, hacc, e⟩ := h
    mstep ki hki
    mstep atI hat
    mstep ch hch
    mstep eqB heq
    mstep ok hok
    mstep hit hhit
    refine .pure fun _ _ _ => ⟨by omega, by omega, by omega, ?_⟩
    have hi' : (V idx.id = BitVec.ofNat 64 i) ↔ (V idx.id).toNat = i := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc : (s.toList[i]!).toNat < 2 ^ 64 := by
      have := (s.toList[i]!).val.toBitVec.isLt
      change (s.toList[i]!).val.toBitVec.toNat < 2 ^ 64
      omega
    have he : (V b.id = BitVec.ofNat 64 (s.toList[i]!).toNat) ↔
        (ascii s)[i]? = some (V b.id).toNat := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← ha,
        List.getElem?_map, List.getElem?_eq_getElem lim, getElem!_pos s.toList i lim]
      simp [eq_comm]
    rw [hhit, hok, hat, hki, heq, hch, BitVec.getLsbD_or, BitVec.getLsbD_and,
      maskOf_getLsbD_zero, maskOf_getLsbD_zero, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, hi', he, e]
    by_cases hidx : (V idx.id).toNat = i
    · simp [hidx]
    · simp [hidx, show (V idx.id).toNat < i + 1 ↔ (V idx.id).toNat < i by omega]
  · intro hit _ _ _ ⟨_, hn, hl, e⟩
    refine .pure fun _ _ _ => ⟨hn, hl, Bool.eq_iff_iff.mpr ?_⟩
    rw [e, decide_eq_true_eq, and_iff_right_of_imp]
    intro h
    have hlt : (V idx.id).toNat < (ascii s).length := (List.getElem?_eq_some_iff.mp h).choose
    simpa only [← ha, List.length_map] using hlt

#assert_std_axioms byteMatchesStr_bwp
end PanZk.Zkvm.SolanaSquared.PublicHttps.Head
