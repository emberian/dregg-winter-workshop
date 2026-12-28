-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumContracts

/-! # The public-key pin and the two message hashes in the signature region -/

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
open Dsig.Emit.MlDsa (q gamma1 gamma2 dBits Poly tab tab_getD ntt nttUpTo_congr ntt_eq_imp
  useHint sumRange zModQ rejNttPoly shake256 shakePad shakeAbsorb shakeSqueeze shake
  readBits keccakF zeroState xorBytes stateByte chunks)

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem run_blank {mem : Heap} {n : Nat} {p dst : Word}
    (run : let cs := List.replicate 25 (0#64) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, dst]
           SpongeRuns mem n (fun i => cs.getD i 0#64) p ((cs.getD 25 0#64).getLsbD 0)
             ((cs.getD 26 0#64).getLsbD 0) (cs.getD 27 0#64)) :
    SpongeRuns mem n (fun _ => 0#64) p false true dst := by
  dsimp only at run
  have last : ∀ i, 25 ≤ i →
      (List.replicate 25 (0#64) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, dst]).getD i 0#64 =
      [0#64, 0xFFFFFFFFFFFFFFFF#64, dst].getD (i - 25) 0#64 := by
    intro i hi
    rw [getD_append_r (by simpa using hi), List.length_replicate]
  rw [last 25 (by decide), last 26 (by decide), last 27 (by decide)] at run
  have no : (0#64).getLsbD 0 = false := by decide
  have yes : (0xFFFFFFFFFFFFFFFF#64).getLsbD 0 = true := by decide
  simp only [show 25 - 25 = 0 from rfl, show 26 - 25 = 1 from rfl, show 27 - 25 = 2 from rfl,
    List.getD_cons_succ, List.getD_cons_zero, no, yes] at run
  obtain ⟨st, hinit, hsteps⟩ := run
  refine ⟨st, fun i hi => (hinit i hi).trans ?_, hsteps⟩
  dsimp only
  rw [getD_append_l (by simpa using hi)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ite_true, Option.getD_some]


private theorem pkPad (mem : Heap) (a0 : Word) : ∀ (dom : UInt8) (base : Word) (domW : Word),
      domW = BitVec.ofNat 64 dom.toNat →
      (∀ i, i < 324 → wd mem base i = wd mem a0 i) →
      (∀ i, i < 16 → wd mem (base + 162#64) i =
        (domW :: List.replicate 14 0#64 ++ [0x8000000000000000#64]).getD i 0#64) →
      ∀ i, i < 136 * 20 → (padWith dom 136 (arrBytes mem a0 pkLen87)).getD i 0 = wordByte (wd mem base (i / 8)) (i % 8) := by
    let pk := arrBytes mem a0 pkLen87
    intro dom base domW hdomW hcpy htl i hi
    have hdomLt : dom.toNat < 256 := UInt8.toNat_lt dom
    have hpkLen : pk.length = 2592 := arrBytes_length _ _ _
    have hpadDef : padWith dom 136 pk = pk ++ [dom] ++ List.replicate 126 0 ++ [0x80] := by
      unfold padWith; rw [hpkLen]; rfl
    rw [hpadDef]
    by_cases h2592 : i < 2592
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpkLen]; omega),
        List.getElem?_append_left (by simp [hpkLen]; omega),
        List.getElem?_append_left (by simp [hpkLen]; omega),
        ← List.getD_eq_getElem?_getD]
      dsimp only [pk]
      rw [arrBytes_getD mem a0 pkLen87 i h2592, hcpy (i / 8) (by omega)]
    · have hwShift : wd mem base (i / 8) = wd mem (base + 162#64) (i / 8 - 324) := by
        rw [show (162#64 : Word) = w64 162 from rfl, wd_shift]
        exact congrArg (wd mem base) (by omega)
      rw [hwShift, htl (i / 8 - 324) (by omega)]
      by_cases heq2592 : i = 2592
      · subst heq2592
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpkLen]),
          List.getElem?_append_left (by simp [hpkLen]), List.getElem?_append_right (by simp [hpkLen])]
        simp only [hpkLen, List.getElem?_cons_zero, Option.getD_some,
          show 2592 / 8 - 324 = 0 by decide, show 2592 % 8 = 0 by decide,
          List.cons_append, List.getD_cons_zero, hdomW, wordByte]
        apply UInt8.toNat_inj.mp; simp [Nat.mod_eq_of_lt hdomLt]
      · by_cases h2719 : i < 2719
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpkLen]; omega),
            List.getElem?_append_right (by simp [hpkLen]; omega)]
          simp only [List.length_append, hpkLen, List.length_cons, List.length_nil]
          rw [List.getElem?_replicate, show (if i - 2593 < 126 then some (0 : UInt8) else none) = some 0 by
            simp [show i - 2593 < 126 by omega], Option.getD_some]
          by_cases h0q : i / 8 - 324 = 0
          · rw [h0q]
            simp only [List.cons_append, List.getD_cons_zero, hdomW]
            have hrem : 1 ≤ i % 8 := by omega
            unfold wordByte
            have hlt : dom.toNat < 2 ^ (8 * (i % 8)) :=
              Nat.lt_of_lt_of_le (show dom.toNat < 2 ^ 8 from hdomLt) (Nat.pow_le_pow_right (by decide) (by omega))
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dom.toNat < 2 ^ 64 by omega),
              Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
          · by_cases h15 : i / 8 - 324 = 15
            · have h15v : (domW :: List.replicate 14 0#64 ++ [0x8000000000000000#64]).getD 15 0#64 = 0x8000000000000000#64 := rfl
              rw [h15, h15v]
              have hlt : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
              rcases hlt with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
            · have hget0 : (domW :: List.replicate 14 0#64 ++ [0x8000000000000000#64]).getD (i / 8 - 324) 0#64 = 0#64 := by
                have hcases : i / 8 - 324 = 1 ∨ i / 8 - 324 = 2 ∨ i / 8 - 324 = 3 ∨ i / 8 - 324 = 4 ∨
                  i / 8 - 324 = 5 ∨ i / 8 - 324 = 6 ∨ i / 8 - 324 = 7 ∨ i / 8 - 324 = 8 ∨
                  i / 8 - 324 = 9 ∨ i / 8 - 324 = 10 ∨ i / 8 - 324 = 11 ∨ i / 8 - 324 = 12 ∨
                  i / 8 - 324 = 13 ∨ i / 8 - 324 = 14 := by omega
                rcases hcases with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; rfl)
              rw [hget0, wordByte_zero]
        · have heq2719 : i = 2719 := by omega
          subst heq2719
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hpkLen])]
          simp [hpkLen]; decide

def signatureHashes (mem : Heap) (b roots : Word) (cs : List Word) : Prop :=
  let pk := arrBytes mem b pkLen87
  let mPrime := arrBytes mem (roots + 128#64) 408
  dgB (sha3_256 pk) = ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩ ∧
    shake256 (shake256 (shake256 pk 64 ++ mPrime) 64 ++ arrBytes mem (b + w64 (highs + 4)) 1024) 64 =
      arrBytes mem (b + w64 (out + 52 * 11)) 64

set_option maxHeartbeats 6000000 in
theorem signature_hashes {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₁₇ : K 17 = copiesC)
    (mem : Heap) (a0 a1 : Word) (cs : List Word) (V : Nat → Word) (es₁ : ESt)
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (ContractCallOk (book := book) K mem) V ⟨6⟩ true 7 es₁ signature
      (fun _ _ _ => signatureHashes mem a0 a1 cs) := by
  unfold signature
  mstep b hb
  mstep roots hroots
  mstep zero h0
  mstep yes hyes
  mstep pad hpad
  mstep sha hsha
  mstep stop hstop
  mstep ks hks
  mstep kc hkc
  mstep reps hreps
  refine (bwp_callW (by widx) (by widx) (by widx) below_nil).step ?_
  intro _ _ _ _ ⟨_, _, hcallCopies, _⟩
  refine (bwp_cellsW (by widx) 8 162 (Nat.le_refl _)).step ?_
  intro tail _ _ _ ⟨_, btail, ltail, htail⟩
  refine (bwp_cellsW (by widx) 8 332 (Nat.le_refl _)).step ?_
  intro tail' _ _ _ ⟨_, btail', ltail', htail'⟩
  refine (bwp_sameL rfl tail (pad :: (List.replicate 14 zero ++ [stop]))
    (Below.mono' btail (by omega))
    (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨_, rfl⟩ | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameTail⟩
  refine (bwp_sameL rfl tail' (sha :: (List.replicate 14 zero ++ [stop]))
    (Below.mono' btail' (by omega))
    (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨_, rfl⟩ | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameTail'⟩
  -- absorb 0 20 0 (SHAKE256(pk))
  simp only [bind_assoc]
  mstep p0 hp0
  mstep c20a hc20a
  mstep o0 ho0
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallPkShake, _⟩
  -- absorb 170 20 20 (SHA3-256(pk))
  mstep p170 hp170
  mstep c20b hc20b
  mstep o20 ho20
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallPkSha3, _⟩
  refine (bwp_cellsW (by widx) 2 (out + 39 * 11) (Nat.le_refl _)).step ?_
  intro pinW _ _ _ ⟨_, bpinW, lpinW, hpinW⟩
  refine (bwp_sameL rfl (carried 0 4) pinW (below_carried (by omega)) bpinW).step ?_
  intro _ _ _ _ ⟨_, hsamePin⟩
  refine (bwp_cellsW (by widx) 4 (out + 19 * 11) (Nat.le_refl _)).step ?_
  intro trW _ _ _ ⟨_, btrW, ltrW, htrW⟩
  refine (bwp_cellsW (by widx) 26 128 (Nat.le_refl _)).step ?_
  intro mW _ _ _ ⟨_, bmW, lmW, hmW⟩
  refine (bwp_cellsW (by widx) 34 msg (Nat.le_refl _)).step ?_
  intro textW _ _ _ ⟨_, btextW, ltextW, htextW⟩
  refine (bwp_sameL rfl textW (trW ++ mW.take 51 ++ [pad] ++ List.replicate 7 zero ++ [stop])
    btextW (fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with (((hw | hw) | rfl) | ⟨_, rfl⟩) | rfl
      · exact Below.mono' btrW (by omega) w hw
      · exact Below.mono' bmW (by omega) w (List.mem_of_mem_take hw)
      all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, hsameText⟩
  -- absorb msg 4 40 (mu)
  mstep pMsg hpMsg
  mstep c4 hc4
  mstep o40 ho40
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallMu, _⟩
  refine (bwp_cellsW (by widx) 4 (out + 43 * 11) (Nat.le_refl _)).step ?_
  intro muW _ _ _ ⟨_, bmuW, lmuW, hmuW⟩
  refine (bwp_cellsW (by widx) 4 highs (Nat.le_refl _)).step ?_
  intro muW' _ _ _ ⟨_, bmuW', lmuW', hmuW'⟩
  refine (bwp_sameL rfl muW muW' (Below.mono' bmuW (by omega)) bmuW').step ?_
  intro _ _ _ _ ⟨_, hsameMu⟩
  refine (bwp_cellsW (by widx) 9 (highs + 68) (Nat.le_refl _)).step ?_
  intro lastW _ _ _ ⟨_, blastW, llastW, hlastW⟩
  refine (bwp_sameL rfl (lastW.take 17) (pad :: (List.replicate 15 zero ++ [stop]))
    (fun w hw => blastW w (List.mem_of_mem_take hw))
    (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨_, rfl⟩ | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameLast⟩
  -- absorb highs 9 44 (ct)
  mstep pHighs hpHighs
  mstep c9 hc9
  mstep o44 ho44
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallCt, _⟩
  refine ⟨fun len guard active agrees status log => ?_⟩
  clear len guard active agrees status log
  have eb : V b.id = a0 := hb.trans e0
  have eroots : V roots.id = a1 := hroots.trans e1
  let pk := arrBytes mem a0 pkLen87
  let mPrime := arrBytes mem (a1 + 128#64) 408
  -- Helper: absorb 20 blocks (2592 bytes + pad + 14 zeros + stop)
  have hcopy : ∀ i, i < 324 → wd mem a0 i = wd mem (a0 + 170#64) i := by
    have hcc := hcallCopies rfl rfl
    have hr17 : (17#64 : Word).toNat = 17 := rfl
    rw [hkc, hr17, h₁₇, eb, hreps] at hcc
    dsimp only at hcc
    exact hcc (by decide)
  have hpkPad := pkPad mem a0
  -- 1. SHA3-256(pk) = pin
  have hSha3Run : SpongeRuns mem 20 (fun _ => 0#64) (a0 + 170#64) false true (a0 + w64 (out + 20 * 11)) := by
    have hc := hcallPkSha3 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hp170, eb, hc20b] at hc
    dsimp only at hc
    have hrun := hc (by decide)
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      h0, hyes, ho20, eb, BitVec.add_zero] at hrun
    exact run_blank hrun
  have hSha3Eq : sha3_256 pk = arrBytes mem (a0 + w64 (out + 39 * 11)) 32 := by
    have h := spongeRuns_absorb_pad (by decide) 0x06 hSha3Run pk (by simp [pk, arrBytes_length, pkLen87])
      (hpkPad 0x06 (a0 + 170#64) 6#64 rfl (fun i hi => (hcopy i hi).symm) (fun i hi => by
        have hs := hsameTail' i (by omega) (by simp; omega)
        rw [htail' i hi, eb] at hs
        simp only [ite_true] at hs
        have haddr : a0 + 170#64 + 162#64 = a0 + w64 332 := by
          rw [show (170#64 : Word) = w64 170 from rfl, show (162#64 : Word) = w64 162 from rfl,
            BitVec.add_assoc, ← w64_add]
        rw [haddr, wd_shift, hs]
        simp only [vs, List.map_cons, List.map_append, List.map_replicate, List.map_nil, hsha, h0, hstop, List.cons_append]))
      32 (by decide)
    rw [show a0 + w64 (out + 20 * 11) + w64 (11 * (20 - 1)) = a0 + w64 (out + 39 * 11) by
      rw [BitVec.add_assoc, ← w64_add]] at h
    exact h
  have hPinEq : dgB (sha3_256 pk) = ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩ := by
    rw [hSha3Eq, dgB_arrBytes_32]
    have h4 : ∀ i, i < 4 → wd mem (a0 + w64 (out + 39 * 11)) i = cs.getD i 0#64 := fun i hi => by
      have hs := hsamePin i (by simp [carried]; omega) (by omega)
      rw [vs_carried hi, hvc i hi, hpinW i hi, eb] at hs
      simp only [ite_true] at hs
      rw [wd_shift]; exact hs.symm
    rw [h4 0 (by decide), h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
  -- 2. tr = shake256 pk 64
  have hShakeRun : SpongeRuns mem 20 (fun _ => 0#64) a0 false true (a0 + w64 out) := by
    have hc := hcallPkShake rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hp0, eb, hc20a] at hc
    dsimp only at hc
    have hrun := hc (by decide)
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      h0, hyes, ho0, eb, BitVec.add_zero] at hrun
    exact run_blank hrun
  have hTrEq : shake256 pk 64 = arrBytes mem (a0 + w64 (out + 19 * 11)) 64 := by
    have h := spongeRuns_absorb_pad (by decide) 0x1F hShakeRun pk (by simp [pk, arrBytes_length, pkLen87])
      (hpkPad 0x1F a0 0x1F#64 rfl (fun _ _ => rfl) (fun i hi => by
        have hs := hsameTail i (by omega) (by simp; omega)
        rw [htail i hi, eb] at hs
        simp only [ite_true] at hs
        rw [show (162#64 : Word) = w64 162 from rfl, wd_shift, hs]
        simp only [vs, List.map_cons, List.map_append, List.map_replicate, List.map_nil, hpad, h0, hstop, List.cons_append]))
      64 (by decide)
    rw [hashWith_shake256, show a0 + w64 out + w64 (11 * (20 - 1)) = a0 + w64 (out + 19 * 11) by
      rw [BitVec.add_assoc, ← w64_add]] at h
    exact h
  -- 3. mu = shake256 (tr ++ mPrime) 64
  have hMuRun : SpongeRuns mem 4 (fun _ => 0#64) (a0 + w64 msg) false true (a0 + w64 (out + 40 * 11)) := by
    have hc := hcallMu rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hpMsg, eb, hc4] at hc
    dsimp only at hc
    have hrun := hc (by decide)
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      h0, hyes, ho40, eb, BitVec.add_zero] at hrun
    exact run_blank hrun
  have hTextWord : ∀ i, i < 68 →
      wd mem (a0 + w64 msg) i =
        if i < 8 then wd mem (a0 + w64 (out + 19 * 11)) i
        else if i < 59 then wd mem (a1 + 128#64) (i - 8)
        else if i = 59 then 0x1F#64
        else if i = 67 then 0x8000000000000000#64
        else 0#64 := by
    intro i hi
    have hs := hsameText i (by omega) (by simp [ltrW, lmW]; omega)
    rw [htextW i hi, eb] at hs
    simp only [ite_true] at hs
    rw [wd_shift, hs]
    have hlen1 : (vs V trW).length = 8 := by simp [vs, ltrW]
    have hlen2 : (vs V (trW ++ mW.take 51)).length = 59 := by simp [vs, ltrW, lmW]
    have hlen3 : (vs V (trW ++ mW.take 51 ++ [pad])).length = 60 := by simp [vs, ltrW, lmW]
    have hlen4 : (vs V (trW ++ mW.take 51 ++ [pad] ++ List.replicate 7 zero)).length = 67 := by simp [vs, ltrW, lmW]
    by_cases h8 : i < 8
    · simp only [h8, ite_true]
      repeat rw [vs_append, getD_append_l (by omega)]
      rw [htrW i h8, eb, wd_shift]; simp only [ite_true]
    · by_cases h59 : i < 59
      · simp only [h8, h59, ite_false, ite_true]
        rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
          vs_append, getD_append_l (by omega), vs_append, getD_append_r (by omega), hlen1]
        have htk : (vs V (mW.take 51)).getD (i - 8) 0#64 = (vs V mW).getD (i - 8) 0#64 := by
          simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i - 8 < 51 by omega)]
        rw [htk, hmW (i - 8) (by omega), eroots, show (128#64 : Word) = w64 128 from rfl, wd_shift]
        simp only [ite_true]
      · by_cases he59 : i = 59
        · subst he59; simp only [show ¬ (59 < 8) by decide, show ¬ (59 < 59) by decide, ite_false, ite_true]
          rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
            vs_append, getD_append_r (by omega), hlen2]; simpa [vs] using hpad
        · by_cases h67 : i < 67
          · simp only [h8, h59, he59, show i ≠ 67 by omega, ite_false]
            rw [vs_append, getD_append_l (by omega), vs_append, getD_append_r (by omega), hlen3]
            simp only [vs, List.map_replicate, h0, List.getD_eq_getElem?_getD, List.getElem?_replicate,
              show i - 60 < 7 by omega, ite_true, Option.getD_some]
          · have he67 : i = 67 := by omega
            subst he67; simp only [show ¬ (67 < 8) by decide, show ¬ (67 < 59) by decide,
              show (67 : Nat) ≠ 59 by decide, ite_false, ite_true]
            rw [vs_append, getD_append_r (by omega), hlen4]; simpa [vs] using hstop
  have hMuEq : shake256 (shake256 pk 64 ++ mPrime) 64 = arrBytes mem (a0 + w64 (out + 43 * 11)) 64 := by
    have htrLen : (shake256 pk 64).length = 64 := by rw [hTrEq]; exact arrBytes_length _ _ _
    have hmLen : mPrime.length = 408 := arrBytes_length _ _ _
    have h := spongeRuns_absorb_pad (by decide) 0x1F hMuRun (shake256 pk 64 ++ mPrime)
      (by simp [htrLen, hmLen]) (fun i hi => by
        have hpadDef : padWith 0x1F 136 (shake256 pk 64 ++ mPrime) =
            (shake256 pk 64 ++ mPrime) ++ [0x1F] ++ List.replicate 70 0 ++ [0x80] := by
          unfold padWith; rw [List.length_append, htrLen, hmLen]; rfl
        rw [hpadDef, hTextWord (i / 8) (by omega)]
        by_cases h64 : i < 64
        · simp only [show i / 8 < 8 by omega, ite_true]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
            List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
            List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
            List.getElem?_append_left (by simp [htrLen]; omega),
            ← List.getD_eq_getElem?_getD, hTrEq, arrBytes_getD _ _ _ _ h64]
        · by_cases h472 : i < 472
          · simp only [show ¬ (i / 8 < 8) by omega, show i / 8 < 59 by omega, ite_false, ite_true]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
              List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
              List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
              List.getElem?_append_right (by simp [htrLen]; omega), htrLen,
              ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ (by omega),
              show (i - 64) / 8 = i / 8 - 8 by omega, show (i - 64) % 8 = i % 8 by omega]
          · by_cases he472 : i = 472
            · subst he472
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [htrLen, hmLen]),
                List.getElem?_append_left (by simp [htrLen, hmLen]),
                List.getElem?_append_right (by simp [htrLen, hmLen])]
              simp [htrLen, hmLen]; decide
            · by_cases h543 : i < 543
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [htrLen, hmLen]; omega),
                  List.getElem?_append_right (by simp [htrLen, hmLen]; omega)]
                simp only [List.length_append, htrLen, hmLen, List.length_cons, List.length_nil]
                rw [List.getElem?_replicate, show (if i - 473 < 70 then some (0 : UInt8) else none) = some 0 by
                  simp [show i - 473 < 70 by omega], Option.getD_some]
                by_cases hq59 : i / 8 = 59
                · simp only [hq59, show ¬ (59 < 8) by decide, show ¬ (59 < 59) by decide, ite_false, ite_true]
                  have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
                  rcases this with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
                · by_cases hq67 : i / 8 = 67
                  · simp only [hq67, show ¬ (67 < 8) by decide, show ¬ (67 < 59) by decide,
                      show (67 : Nat) ≠ 59 by decide, ite_false, ite_true]
                    have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
                    rcases this with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
                  · simp only [show ¬ (i / 8 < 8) by omega, show ¬ (i / 8 < 59) by omega, hq59, hq67,
                      ite_false, wordByte_zero]
              · have he543 : i = 543 := by omega
                subst he543
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [htrLen, hmLen])]
                simp [htrLen, hmLen]; decide)
      64 (by decide)
    rw [hashWith_shake256, show a0 + w64 (out + 40 * 11) + w64 (11 * (4 - 1)) = a0 + w64 (out + 43 * 11) by
      rw [BitVec.add_assoc, ← w64_add]] at h
    exact h
  -- 4. ct = shake256 (mu ++ w1Bytes) 64
  have hCtRun : SpongeRuns mem 9 (fun _ => 0#64) (a0 + w64 highs) false true (a0 + w64 (out + 44 * 11)) := by
    have hc := hcallCt rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hpHighs, eb, hc9] at hc
    dsimp only at hc
    have hrun := hc (by decide)
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      h0, hyes, ho44, eb, BitVec.add_zero] at hrun
    exact run_blank hrun
  have hMuCopy : ∀ i, i < 8 → wd mem (a0 + w64 highs) i = wd mem (a0 + w64 (out + 43 * 11)) i := fun i hi => by
    have hs := hsameMu i (by omega) (by omega)
    rw [hmuW i hi, hmuW' i hi, eb] at hs
    simp only [ite_true] at hs
    rw [wd_shift, wd_shift]; exact hs.symm
  have hCtEq : shake256 (shake256 (shake256 pk 64 ++ mPrime) 64 ++ arrBytes mem (a0 + w64 (highs + 4)) 1024) 64 =
      arrBytes mem (a0 + w64 (out + 52 * 11)) 64 := by
    have hmuL : (shake256 (shake256 pk 64 ++ mPrime) 64).length = 64 := by
      rw [hMuEq]; exact arrBytes_length _ _ _
    have hwL : (arrBytes mem (a0 + w64 (highs + 4)) 1024).length = 1024 := arrBytes_length _ _ _
    have h := spongeRuns_absorb_pad (by decide) 0x1F hCtRun
      (shake256 (shake256 pk 64 ++ mPrime) 64 ++ arrBytes mem (a0 + w64 (highs + 4)) 1024)
      (by simp [hmuL, hwL]) (fun i hi => by
        have hpadDef : padWith 0x1F 136
            (shake256 (shake256 pk 64 ++ mPrime) 64 ++ arrBytes mem (a0 + w64 (highs + 4)) 1024) =
            (shake256 (shake256 pk 64 ++ mPrime) 64 ++ arrBytes mem (a0 + w64 (highs + 4)) 1024) ++
              [0x1F] ++ List.replicate 134 0 ++ [0x80] := by
          unfold padWith; rw [List.length_append, hmuL, hwL]; rfl
        rw [hpadDef]
        by_cases h64 : i < 64
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hmuL, hwL]; omega),
            List.getElem?_append_left (by simp [hmuL, hwL]; omega),
            List.getElem?_append_left (by simp [hmuL, hwL]; omega),
            List.getElem?_append_left (by simp [hmuL]; omega),
            ← List.getD_eq_getElem?_getD, hMuEq, arrBytes_getD _ _ _ _ h64, hMuCopy (i / 8) (by omega)]
        · by_cases h1088 : i < 1088
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hmuL, hwL]; omega),
              List.getElem?_append_left (by simp [hmuL, hwL]; omega),
              List.getElem?_append_left (by simp [hmuL, hwL]; omega),
              List.getElem?_append_right (by simp [hmuL]; omega), hmuL,
              ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ (by omega)]
            have haddr : a0 + w64 (highs + 4) = a0 + w64 highs + w64 4 := by
              rw [BitVec.add_assoc, ← w64_add]
            rw [haddr, wd_shift, show 2 * 4 + (i - 64) / 8 = i / 8 by omega, show (i - 64) % 8 = i % 8 by omega]
          · have hlastWord : wd mem (a0 + w64 highs) (i / 8) =
                (0x1F#64 :: List.replicate 15 0#64 ++ [0x8000000000000000#64]).getD (i / 8 - 136) 0#64 := by
              have hs := hsameLast (i / 8 - 136) (by simp [llastW]; omega) (by simp; omega)
              have htk : (vs V (lastW.take 17)).getD (i / 8 - 136) 0#64 = (vs V lastW).getD (i / 8 - 136) 0#64 := by
                simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i / 8 - 136 < 17 by omega)]
              rw [htk, hlastW (i / 8 - 136) (by omega), eb] at hs
              simp only [ite_true] at hs
              rw [wd_shift, show 2 * highs + i / 8 = 2 * (highs + 68) + (i / 8 - 136) by omega, hs]
              simp only [vs, List.map_cons, List.map_append, List.map_replicate, List.map_nil, hpad, h0, hstop, List.cons_append]
            rw [hlastWord]
            by_cases he1088 : i = 1088
            · subst he1088
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hmuL, hwL]),
                List.getElem?_append_left (by simp [hmuL, hwL]),
                List.getElem?_append_right (by simp [hmuL, hwL])]
              simp [hmuL, hwL]; decide
            · by_cases h1223 : i < 1223
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hmuL, hwL]; omega),
                  List.getElem?_append_right (by simp [hmuL, hwL]; omega)]
                simp only [List.length_append, hmuL, hwL, List.length_cons, List.length_nil]
                rw [List.getElem?_replicate, show (if i - 1089 < 134 then some (0 : UInt8) else none) = some 0 by
                  simp [show i - 1089 < 134 by omega], Option.getD_some]
                by_cases hq0 : i / 8 - 136 = 0
                · rw [hq0]
                  have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
                  rcases this with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
                · by_cases hq16 : i / 8 - 136 = 16
                  · rw [hq16]
                    have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
                    rcases this with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
                  · have hmid : (0x1F#64 :: List.replicate 15 0#64 ++ [0x8000000000000000#64]).getD (i / 8 - 136) 0#64 = 0#64 := by
                      have : i / 8 - 136 = 1 ∨ i / 8 - 136 = 2 ∨ i / 8 - 136 = 3 ∨ i / 8 - 136 = 4 ∨
                        i / 8 - 136 = 5 ∨ i / 8 - 136 = 6 ∨ i / 8 - 136 = 7 ∨ i / 8 - 136 = 8 ∨
                        i / 8 - 136 = 9 ∨ i / 8 - 136 = 10 ∨ i / 8 - 136 = 11 ∨ i / 8 - 136 = 12 ∨
                        i / 8 - 136 = 13 ∨ i / 8 - 136 = 14 ∨ i / 8 - 136 = 15 := by omega
                      rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; rfl)
                    rw [hmid, wordByte_zero]
              · have he1223 : i = 1223 := by omega
                subst he1223
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hmuL, hwL])]
                simp [hmuL, hwL]; decide)
      64 (by decide)
    rw [hashWith_shake256, show a0 + w64 (out + 44 * 11) + w64 (11 * (9 - 1)) = a0 + w64 (out + 52 * 11) by
      rw [BitVec.add_assoc, ← w64_add]] at h
    exact h
  exact ⟨hPinEq, hCtEq⟩

#assert_std_axioms signature_hashes
end PanZk.WitnessedCall.Quorum
