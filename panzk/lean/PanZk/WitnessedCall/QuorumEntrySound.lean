-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumContracts

/-! # From a signature contract to the quorum

The entry checks the statement and distinct seat pins and counts verified
signers.
-/

namespace PanZk.WitnessedCall.Quorum

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp w64 recAt readD hashD readD_bwp allocD_bwp hashD_bwp)
open PanZk.Bushel.PqSmartWallet (Bytes)
open PanZk.Bushel.PqQuorumWallet (dgB dgB_inj)

set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 1600000 in
theorem quorumEntry_region {H : Comp} {Q : Asked} {sponge : SpongeRel} {book : SemBook} (hs : IsComp H Q sponge)
    (K : BookContracts book) (hK0 : K 0 = quorumContracts H Q 0)
    (hK1 : K 1 = spongeC) (hK2 : K 2 = zetaC) (hK16 : K 16 = sig87C) :
    RegionSatisfiesContract book sponge K
      (SemM.regionC 0 "pqtlsn_quorum" 1 0 Quorum.entry) := by
  refine regionSatisfiesContract_of_bwp book sponge K 0 "pqtlsn_quorum" 1 0 Quorum.entry ?_
  intro mem a0 a1 cs _ V es₁ e0 e1 _
  unfold Quorum.entry
  mstep n hn
  mstep t ht
  mstep zero h0
  mstep one h1
  mstep four h4
  mstep u1 h1le
  mstep u2 htle
  mstep u3 hnle
  mstep twice htwice
  mstep u4 hmaj
  mstep first hfirst
  mstep u5 hfirst1
  mstep kz hkz
  mstep top htop
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallZeta, _⟩
  refine (bwp_cellsW (by widx) 26 128 (Nat.le_refl _)).step ?_
  intro mW mWn _ _ ⟨_, bmW, lmW, hmW⟩
  -- head constants (via `bwp_mapM_constW`, zero `bind_assoc` expansion over `entry`!)
  refine (bwp_mapM_constW [0x6e736c7471701300#64, 0x656d65746174732f#64, 0x74717032762f746e#64,
    0x746174732f6e736c#64, 0x0102746e656d65#64]).step ?_
  intro headW _ _ _ ⟨_, bheadW, lheadW, hheadW⟩
  refine (bwp_lowW (k := 56) (by decide) (by
    have h4lt : 4 < mW.length := by omega
    exact Below.mono' bmW (by omega) (mW.getD 4 zero) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4lt]; exact List.getElem_mem _))).step ?_
  intro endHead _ _ _ ⟨_, bendHead, hendHead⟩
  refine (bwp_sameL rfl (mW.take 4 ++ [endHead]) headW
    (fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl
      · exact Below.mono' bmW (by omega) w (List.mem_of_mem_take hw)
      · exact bendHead)
    (Below.mono' bheadW (by omega))).step ?_
  intro _ _ _ _ ⟨_, hsameHead⟩
  -- suite, engine, binding, splitId, seatsN, threshold, word 51
  have hwire : ∀ (i : Nat) (d : W .u64), i < 52 → ∀ {m : Nat}, mWn ≤ m → (mW.getD i d).id < m := by
    intro i d hi m hm
    have hh : i < mW.length := by omega
    exact Below.mono' bmW hm _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]; exact List.getElem_mem _)
  refine (SemBWP.of_semWP (wp_extractFieldW (hwire 14 zero (by decide) (by omega)) (by decide))).step ?_
  intro suite _ _ _ ⟨_, _, _, hsuite⟩
  mstep chacha hchacha
  mstep uSuite huSuite
  refine (SemBWP.of_semWP (wp_extractFieldW (hwire 42 zero (by decide) (by omega)) (by decide))).step ?_
  intro engine _ _ _ ⟨_, _, _, hengine⟩
  mstep uEngine huEngine
  refine (SemBWP.of_semWP (wp_extractFieldW (hwire 42 zero (by decide) (by omega)) (by decide))).step ?_
  intro binding _ _ _ ⟨_, _, _, hbinding⟩
  mstep uBinding huBinding
  refine (SemBWP.of_semWP (wp_extractFieldW (hwire 42 zero (by decide) (by omega)) (by decide))).step ?_
  intro splitId _ _ _ ⟨_, _, _, hsplitId⟩
  mstep two htwo
  mstep early hearly
  mstep five hfive
  mstep later hlater
  mstep late hlate
  mstep known hknown
  mstep uKnown huKnown
  refine (SemBWP.of_semWP (wp_extractFieldW (hwire 42 zero (by decide) (by omega)) (by decide))).step ?_
  intro seatsN _ _ _ ⟨_, _, _, hseatsN⟩
  refine (SemBWP.of_semWP (wp_shrW (hwire 42 zero (by decide) (by omega)))).step ?_
  intro threshold _ _ _ ⟨_, _, _, hthreshold⟩
  mstep uSeats huSeats
  mstep uThresh huThresh
  refine (SemBWP.of_semWP (wp_requireEqW (hwire 51 one (by decide) (by omega)) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, huWord51⟩
  replace huWord51 := huWord51 rfl
  -- seats loop (4 slots)
  refine (bwp_seats_step (sig87C := sig87C) (m0 := _) (by widx) (by widx) (by widx) (by widx) h0 h0 h1
    (fun r hr hok hreg => by have h := hr hok; rw [hreg, show cSig.toNat = 16 from rfl, hK16] at h; exact h)
    4 (Nat.le_refl 4) [] zero (Nat.le_refl _) rfl (by widx) (fun _ h => nomatch h) (fun _ h => by simp at h)).step ?_
  intro seatsRes _ _ _ ⟨_, hpinsLen, htotalLt, hpinsLt, hpinsEq, hdiffAll, extra, hnodup, hextra, htotalEq⟩
  mstep uTotal huTotal
  -- Establish quorum bounds first for `bwp_checkPins`
  have en : V n.id = a0 := hn.trans e0
  have et : V t.id = a1 := ht.trans e1
  have ht1 : 1 ≤ a1.toNat := by rw [h1, et] at h1le; exact h1le
  have htn : a1.toNat ≤ a0.toNat := by rw [et, en] at htle; exact htle
  have hn4 : a0.toNat ≤ 4 := by rw [en, h4] at hnle; exact hnle
  -- checkPins (standalone lemma!)
  refine (bwp_checkPins (by widx) (by widx) (by widx) (by widx) h0 h0 h1
    (by rw [en]; omega) (by rw [en]; omega) hpinsLen
    (fun d hd => dw_lt_mono (hpinsLt d hd) (by omega)) hpinsEq
    (Below.mono' bmW (by omega)) lmW
    (fun i hi => by rw [hmW i hi, h0, wd_shift]; rfl)
    (fun r hr hok hreg => by have h := hr hok; rw [hreg] at h; rw [← hK1]; exact h)).step ?_
  intro _ _ _ _ ⟨_, hSeatKeys⟩
  -- Hash the 13 message blocks into the settled root (`bwp_hashLoop13`)
  refine (bwp_hashLoop13 hs h0 ⟨n, t, zero, zero⟩
    (by widx) ⟨by widx, by widx, by widx, by widx⟩).step ?_
  intro accOut _ _ _ ⟨_, baccOut, haccOut⟩
  refine (allocD_bwp baccOut).step ?_
  intro hRet _ _ _ ⟨_, _, hhRet⟩
  refine .pure (fun _ _ _ => ?_)
  -- Now prove every clause of `quorumContracts H Q 0`!
  have hmaj' : a0.toNat < 2 * a1.toNat := by
    rw [en, htwice, et] at hmaj
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hmaj; omega
  have hroot0 : (mem 0#64).1 = 1#64 := by
    dsimp only [W.toConsPtr] at hfirst
    rw [← h0, ← hfirst.1, hfirst1, h1]
  have hRoots : RootsOk mem 0#64 := by
    have hcz := hcallZeta rfl rfl
    have hr2 : (cZeta).toNat = 2 := rfl
    rw [hkz, hr2, h0] at hcz
    simp only [hK2, List.map_cons, List.map_nil, htop] at hcz
    exact rootsOk_of_zetaC hroot0 hcz
  have hPinsDist : ∀ i, i < a0.toNat → ∀ j, j < i →
      arrBytes mem (154#64 + w64 (2 * i)) 32 ≠ arrBytes mem (154#64 + w64 (2 * j)) 32 := by
    intro i hi j hj heq
    have hne := hdiffAll i (by omega) (by omega) (by rw [en]; exact hi) j hj
    apply hne
    have hdg := congrArg dgB heq
    rw [dgB_arrBytes_32, dgB_arrBytes_32] at hdg
    exact hdg
  have hSigners : ∃ signers : List Nat, signers.Nodup ∧ a1.toNat ≤ signers.length ∧
      ∀ i ∈ signers, i < a0.toNat ∧
        ∃ pk σ, pk.length = pkLen87 ∧
          sha3_256 pk = arrBytes mem (154#64 + w64 (2 * i)) 32 ∧
          mldsa87Decoded pk (arrBytes mem 128#64 408) σ := by
    have hlenLe4 : extra.length ≤ 4 := by
      have hsub : extra ⊆ [0, 1, 2, 3] := fun x hx => by
        have h := (hextra x hx).2.1
        have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp
      have := List.Nodup.length_le_of_subset hnodup hsub
      simpa using this
    have htLe : a1.toNat ≤ extra.length := by
      rw [et, htotalEq, h0, BitVec.zero_add, w64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at huTotal
      exact huTotal
    refine ⟨extra, hnodup, htLe, fun i hi => ?_⟩
    have h := hextra i hi
    refine ⟨by rw [← en]; exact h.2.2.1, ?_⟩
    have hsig := h.2.2.2 hRoots
    simp only [BitVec.zero_add, List.getD_cons_zero, List.getD_cons_succ] at hsig
    refine ⟨arrBytes mem (mem (162#64 + w64 i)).2 pkLen87,
      signatureAt87 mem (mem (162#64 + w64 i)).2,
      arrBytes_length _ _ _, ?_, hsig.2⟩
    have hdgEq : dgB (sha3_256 (arrBytes mem (mem (162#64 + w64 i)).2 pkLen87)) =
        dgB (arrBytes mem (154#64 + w64 (2 * i)) 32) := by
      rw [hsig.1, dgB_arrBytes_32]
    exact dgB_inj (sha3_256_length _) (arrBytes_length _ _ _) hdgEq
  -- Head check
  have hHead39 : (arrBytes mem 128#64 408).take 39 =
      [0, 19] ++ asciiBytes "pqtlsn/statement/v2" ++ asciiBytes "pqtlsn/statement" ++ [2, 1] := by
    have hm0 : wd mem 128#64 0 = 0x6e736c7471701300#64 := by
      have hs := hsameHead 0 (by simp [lmW]) (by simp [lheadW])
      rw [vs_append, getD_append_l (by simp [vs, lmW]), show (vs V (mW.take 4)).getD 0 0#64 = (vs V mW).getD 0 0#64 by simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : (0:Nat) < 4)],
        hmW 0 (by decide), h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl, hheadW] at hs
      simpa using hs
    have hm1 : wd mem 128#64 1 = 0x656d65746174732f#64 := by
      have hs := hsameHead 1 (by simp [lmW]) (by simp [lheadW])
      rw [vs_append, getD_append_l (by simp [vs, lmW]), show (vs V (mW.take 4)).getD 1 0#64 = (vs V mW).getD 1 0#64 by simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : (1:Nat) < 4)],
        hmW 1 (by decide), h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl, hheadW] at hs
      simpa using hs
    have hm2 : wd mem 128#64 2 = 0x74717032762f746e#64 := by
      have hs := hsameHead 2 (by simp [lmW]) (by simp [lheadW])
      rw [vs_append, getD_append_l (by simp [vs, lmW]), show (vs V (mW.take 4)).getD 2 0#64 = (vs V mW).getD 2 0#64 by simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : (2:Nat) < 4)],
        hmW 2 (by decide), h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl, hheadW] at hs
      simpa using hs
    have hm3 : wd mem 128#64 3 = 0x746174732f6e736c#64 := by
      have hs := hsameHead 3 (by simp [lmW]) (by simp [lheadW])
      rw [vs_append, getD_append_l (by simp [vs, lmW]), show (vs V (mW.take 4)).getD 3 0#64 = (vs V mW).getD 3 0#64 by simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : (3:Nat) < 4)],
        hmW 3 (by decide), h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl, hheadW] at hs
      simpa using hs
    have hm4 : wd mem 128#64 4 % BitVec.ofNat 64 (2 ^ 56) = 0x0102746e656d65#64 := by
      have hs := hsameHead 4 (by simp [lmW]) (by simp [lheadW])
      rw [vs_append, getD_append_r (by simp [vs, lmW]), show (vs V (mW.take 4)).length = 4 by simp [vs, lmW], hheadW] at hs
      simp only [Nat.sub_self, vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hs
      have hget4 : V (mW.getD 4 zero).id = wd mem 128#64 4 := by
        have h4lt : 4 < mW.length := by omega
        have := hmW 4 (by decide)
        rw [h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl] at this
        simpa [vs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4lt] using this
      rw [← hs]
      apply BitVec.eq_of_toNat_eq
      rw [hendHead, hget4, BitVec.toNat_umod, BitVec.toNat_ofNat]
    have htake : (arrBytes mem 128#64 408).take 39 =
        (List.range 39).map fun i => wordByte ([wd mem 128#64 0, wd mem 128#64 1, wd mem 128#64 2, wd mem 128#64 3, wd mem 128#64 4].getD (i / 8) 0#64) (i % 8) := by
      apply List.ext_getElem (by simp [arrBytes_length])
      intro i hi1 hi2
      have hi39 : i < 39 := by simpa using hi2
      simp only [List.getElem_take, arrBytes, List.getElem_map, List.getElem_range]
      have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 := by omega
      rcases this with h' | h' | h' | h' | h' <;> simp [h']
    rw [htake]
    exact word_eq_bytes_head _ _ _ _ _ hm0 hm1 hm2 hm3 hm4
  -- Statement header fields: suite, engine, binding, splitId, seatsN, threshold
  have hmGetWord : ∀ k, k < 52 → V (mW.getD k zero).id = wd mem 128#64 k := fun k hk => by
    have hk' : k < mW.length := by omega
    have hm := hmW k hk
    rw [h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl] at hm
    simp only [ite_true] at hm
    simpa [vs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using hm
  have hExtToNat : ∀ (off width : Nat) (w : Word), off ≠ 0 → off + width < 64 →
      (extractField64 off width w).toNat = (w.toNat >>> off) % 2 ^ width := fun off width w ho hlt => by
    unfold extractField64 bitMask64
    rw [ite_eq_right ho, ite_eq_right (by omega), BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ width - 1 < 2 ^ 64 from Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact Nat.and_two_pow_sub_one_eq_mod _ width
  have hSuiteField : ((wd mem 128#64 14).toNat >>> 8) % 2 ^ 16 = 0x1303 := by
    have h14 := hmGetWord 14 (by decide)
    have hsEq : V suite.id = 0x1303#64 := huSuite.trans hchacha
    have hto := congrArg BitVec.toNat hsEq
    rw [hsuite, h14, hExtToNat 8 16 _ (by decide) (by decide)] at hto
    exact hto
  have hEngineField : ((wd mem 128#64 42).toNat >>> 24) % 256 = 1 := by
    have h42 := hmGetWord 42 (by decide)
    have heEq : V engine.id = 1#64 := huEngine.trans h1
    have hto := congrArg BitVec.toNat heEq
    rw [hengine, h42, hExtToNat 24 8 _ (by decide) (by decide)] at hto
    exact hto
  have hBindingField : ((wd mem 128#64 42).toNat >>> 32) % 256 ≤ a0.toNat := by
    have h42 := hmGetWord 42 (by decide)
    rw [hbinding, h42, en, hExtToNat 32 8 _ (by decide) (by decide)] at huBinding
    exact huBinding
  have hSplitField : let sp := ((wd mem 128#64 42).toNat >>> 40) % 256; sp ≤ 2 ∨ sp = 5 ∨ sp = 6 := by
    have h42 := hmGetWord 42 (by decide)
    have hspToNat : (V splitId.id).toNat = ((wd mem 128#64 42).toNat >>> 40) % 256 := by
      rw [hsplitId, h42, hExtToNat 40 8 _ (by decide) (by decide)]
    have hspLt : (V splitId.id).toNat < 256 := by rw [hspToNat]; exact Nat.mod_lt _ (by decide)
    rw [hknown, hearly, hlate, hlater, htwo, hfive, h1, maskOf_or_maskOf, maskOf_getLsbD_zero,
      Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at huKnown
    dsimp only
    rw [← hspToNat]
    rcases huKnown with hle2 | hle1
    · exact .inl hle2
    · rw [BitVec.toNat_sub] at hle1
      have h5 : (5#64 : Word).toNat = 5 := rfl
      have h1' : (1#64 : Word).toNat = 1 := rfl
      rw [h5, h1'] at hle1
      by_cases hge5 : 5 ≤ (V splitId.id).toNat
      · have hx : (2 ^ 64 - 5 + (V splitId.id).toNat) % 2 ^ 64 = (V splitId.id).toNat - 5 := by omega
        rw [hx] at hle1; omega
      · have hwrap : (2 ^ 64 - 5 + (V splitId.id).toNat) % 2 ^ 64 = 2 ^ 64 - 5 + (V splitId.id).toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hwrap] at hle1; omega
  have hSeatsField : ((wd mem 128#64 42).toNat >>> 48) % 256 = a0.toNat := by
    have h42 := hmGetWord 42 (by decide)
    have hsEq : V seatsN.id = a0 := huSeats.trans en
    have hto := congrArg BitVec.toNat hsEq
    rw [hseatsN, h42, hExtToNat 48 8 _ (by decide) (by decide)] at hto
    exact hto
  have hThreshField : (wd mem 128#64 42).toNat >>> 56 = a1.toNat := by
    have h42 := hmGetWord 42 (by decide)
    have htEq : V threshold.id = a1 := huThresh.trans et
    have hto := congrArg BitVec.toNat htEq
    rw [hthreshold, h42, BitVec.toNat_ushiftRight] at hto
    exact hto
  -- Word 51 == 0
  have hw51 : wd mem 128#64 51 = 0#64 := by
    have h51lt : 51 < mW.length := by omega
    have hm51 := hmW 51 (by decide)
    rw [h0, ← wd_shift mem 0#64 128, BitVec.zero_add, show w64 128 = 128#64 from rfl] at hm51
    simp only [ite_true] at hm51
    rw [← hm51]
    simpa [vs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h51lt, h0] using huWord51
  rw [en] at hSeatKeys
  -- Settled root
  have hRetRoot : recAt mem (V hRet.id) = (List.range 13).foldl
      (fun acc i => H acc ⟨wd mem 128#64 (4 * i), wd mem 128#64 (4 * i + 1),
        wd mem 128#64 (4 * i + 2), wd mem 128#64 (4 * i + 3)⟩)
      ⟨a0, a1, 0#64, 0#64⟩ := by
    rw [hhRet rfl, haccOut]
    simp only [DW.v, en, et, h0]
  rw [hK0]
  exact ⟨ht1, htn, hn4, hmaj', hRoots, hPinsDist, hSigners, hSeatKeys, hHead39,
    hSuiteField, hEngineField, hBindingField, hSplitField, hSeatsField, hThreshField, hw51, hRetRoot⟩

#assert_std_axioms quorumEntry_region
end PanZk.WitnessedCall.Quorum
