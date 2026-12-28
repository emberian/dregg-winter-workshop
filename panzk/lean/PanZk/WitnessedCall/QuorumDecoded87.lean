-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumContracts

/-! # The signature region checks the decoded ML-DSA-87 predicate -/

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

private theorem rejNttPoly_lt_q' {rho : Bytes} {r s : Nat} {poly : Array Nat}
    (h : rejNttPoly rho r s = some poly) : ∀ j, j < 256 → poly.getD j 0 < q := by
  unfold rejNttPoly at h
  dsimp only at h
  split at h
  · rename_i hsz
    injection h with hEq
    subst hEq
    have hinv : ∀ (l : List Nat) (acc : Array Nat),
        (∀ j, j < acc.size → acc.getD j 0 < q) →
        ∀ j, j < (l.foldl (fun (a : Array Nat) i =>
          let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
          if a.size < 256 ∧ v < q then a.push v else a) acc).size →
        (l.foldl (fun (a : Array Nat) i =>
          let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
          if a.size < 256 ∧ v < q then a.push v else a) acc).getD j 0 < q := by
      intro l
      induction l with
      | nil => intro acc hacc j hj; exact hacc j hj
      | cons i is ih =>
        intro acc hacc j hj
        simp only [List.foldl_cons] at hj ⊢
        apply ih _ ?_ j hj
        intro k hk
        let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
        by_cases hcond : acc.size < 256 ∧ v < q
        · rw [ite_eq_left hcond] at hk ⊢
          by_cases hlt : k < acc.size
          · have : (acc.push v).getD k 0 = acc.getD k 0 := by
              simp [Array.getD, Array.getElem_push, hlt, show k < acc.size + 1 by omega]
            rw [this]; exact hacc k hlt
          · have heq : k = acc.size := by simp at hk; omega
            subst heq
            have : (acc.push v).getD acc.size 0 = v := by simp [Array.getD]
            rw [this]; exact hcond.2
        · rw [ite_eq_right hcond] at hk ⊢
          exact hacc k hk
    intro j hj
    exact hinv (List.range 336) #[] (fun _ h0 => absurd h0 (by simp)) j (by rw [hsz]; exact hj)
  · cases h

private theorem expandAOf87_lt_q {rho : Bytes} {aHat : Nat → Nat → Nat → Nat}
    (h : expandAOf kRows87 lCols87 rho = some aHat) :
    ∀ r s j, r < kRows87 → s < lCols87 → j < 256 → aHat r s j < q := by
  unfold expandAOf at h
  dsimp only at h
  split at h
  · rename_i hall
    injection h with hEq
    subst hEq
    intro r s j hr hs hj
    have hidx : r * lCols87 + s < kRows87 * lCols87 := by
      unfold kRows87 lCols87 at *; omega
    have hmem : rejNttPoly rho ((r * lCols87 + s) / lCols87) ((r * lCols87 + s) % lCols87) ∈
        (List.range (kRows87 * lCols87)).map (fun n => rejNttPoly rho (n / lCols87) (n % lCols87)) :=
      List.mem_map.2 ⟨r * lCols87 + s, List.mem_range.2 hidx, rfl⟩
    have hisSome := (List.all_eq_true.1 hall) _ hmem
    cases hpoly : rejNttPoly rho ((r * lCols87 + s) / lCols87) ((r * lCols87 + s) % lCols87) with
    | none => rw [hpoly] at hisSome; cases hisSome
    | some poly =>
      have hget : (((List.range (kRows87 * lCols87)).map fun n =>
          rejNttPoly rho (n / lCols87) (n % lCols87)).map fun p => p.getD #[]).toArray.getD (r * lCols87 + s) #[] = poly := by
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_map,
          List.getElem?_range hidx]
        simp only [Option.map_some, Option.getD_some, hpoly]
      dsimp only
      rw [hget]
      exact rejNttPoly_lt_q' hpoly j hj
  · cases h

private theorem zModQ_sub_q (v : Nat) (_hlo : 7856250 ≤ v) (_hhi : v < 8904585) :
    zModQ ((v : Int) - (q : Int)) = v % q := by
  unfold zModQ q at *
  omega

private theorem wApprox87_eq_mem {mem : Heap} {b : Word}
    {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {c : Poly} {z : Nat → Nat → Int}
    {r : Nat} (_hr : r < kRows87)
    (hA : ∀ s j, s < lCols87 → j < 256 → (polyVal mem (b + w64 (matrix + 128 * (7 * r + s))) j).toNat = aHat r s j)
    (hZ : ∀ s j, s < lCols87 → j < 256 →
      (polyVal mem (b + w64 (poly + 1152 * s) + 1024#64) j).toNat % q = (ntt (tab fun k => zModQ (z s k))).getD j 0)
    (hC : ∀ j, j < 256 → (polyVal mem (b + w64 (poly + 1152 * 7) + 1024#64) j).toNat % q = (ntt c).getD j 0)
    (hT : ∀ j, j < 256 → (polyVal mem (b + w64 (poly + 1152 * (8 + r)) + 1024#64) j).toNat % q =
      (ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0)
    (hWntt : ∀ j, j < 256 → (polyVal mem (b + w64 (poly + 1152 * (16 + r)) + 1024#64) j).toNat % q =
      (ntt (tab fun k => (polyVal mem (b + w64 (poly + 1152 * (16 + r))) k).toNat)).getD j 0)
    (hWlt : ∀ j, j < 256 → (polyVal mem (b + w64 (poly + 1152 * (16 + r))) j).toNat < q)
    (hMult : ∀ j, j < 256 → MultCoeffOk_of 7 9216#64 mem
      (b + w64 (matrix + 896 * r)) (b + w64 (poly + 1024)) (b + w64 (poly + 1152 * (8 + r)) + 1024#64) j) :
    ∀ j, j < 256 → (wApprox87 aHat t1 c z r).getD j 0 = (polyVal mem (b + w64 (poly + 1152 * (16 + r))) j).toNat := by
  have hhatEq : ∀ j, j < 256 →
      (ntt (tab fun k => (polyVal mem (b + w64 (poly + 1152 * (16 + r))) k).toNat)).getD j 0 % q =
      (tab (wHatCoeffOf lCols87 aHat
        (fun s j => (((Array.range lCols87).map fun s => ntt (tab fun k => zModQ (z s k))).getD s #[]).getD j 0)
        (fun j => (ntt c).getD j 0)
        (fun j => (ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0) r)).getD j 0 % q := by
    intro j hj
    rw [tab_getD _ hj, ← hWntt j hj, Nat.mod_mod]
    have hm := hMult j hj
    unfold MultCoeffOk_of at hm
    have hWoff : b + w64 (poly + 1152 * (8 + r)) + 1024#64 + 9216#64 =
        b + w64 (poly + 1152 * (16 + r)) + 1024#64 := by
      rw [show (9216#64 : Word) = w64 9216 from rfl, show (1024#64 : Word) = w64 1024 from rfl]
      simp only [BitVec.add_assoc, ← w64_add]
      congr 2; omega
    rw [hWoff] at hm
    rw [hm]
    unfold wHatCoeffOf lCols87
    unfold lCols87 at hA hZ
    rw [Nat.mod_mod]
    have hsum : sumRange 7 (fun s =>
        (polyVal mem (b + w64 (matrix + 896 * r) + w64 (128 * s)) j).toNat *
        (polyVal mem (b + w64 (poly + 1024) + w64 (1152 * s)) j).toNat) % q =
        sumRange 7 (fun s => aHat r s j *
          (((Array.range 7).map fun s => ntt (tab fun k => zModQ (z s k))).getD s #[]).getD j 0) % q := by
      have hstep : ∀ m, m ≤ 7 →
          sumRange m (fun s =>
            (polyVal mem (b + w64 (matrix + 896 * r) + w64 (128 * s)) j).toNat *
            (polyVal mem (b + w64 (poly + 1024) + w64 (1152 * s)) j).toNat) % q =
          sumRange m (fun s => aHat r s j *
            (((Array.range 7).map fun s => ntt (tab fun k => zModQ (z s k))).getD s #[]).getD j 0) % q := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm7
          have haAddr : b + w64 (matrix + 896 * r) + w64 (128 * m) =
              b + w64 (matrix + 128 * (7 * r + m)) := by
            rw [BitVec.add_assoc, ← w64_add]; congr 2; omega
          have hzAddr : b + w64 (poly + 1024) + w64 (1152 * m) =
              b + w64 (poly + 1152 * m) + 1024#64 := by
            rw [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, BitVec.add_assoc,
              ← w64_add, ← w64_add]; congr 2; omega
          have hArr : ((Array.range 7).map fun s => ntt (tab fun k => zModQ (z s k))).getD m #[] =
              ntt (tab fun k => zModQ (z m k)) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega)]
            simp [Array.getElem_map, Array.getElem_range]
          have hZmod : (ntt (tab fun k => zModQ (z m k))).getD j 0 % q =
              (ntt (tab fun k => zModQ (z m k))).getD j 0 := by
            rw [← hZ m j (by omega) hj, Nat.mod_mod]
          have hterm : (polyVal mem (b + w64 (matrix + 896 * r) + w64 (128 * m)) j).toNat *
              (polyVal mem (b + w64 (poly + 1024) + w64 (1152 * m)) j).toNat % q =
              aHat r m j *
                (((Array.range 7).map fun s => ntt (tab fun k => zModQ (z s k))).getD m #[]).getD j 0 % q := by
            calc (polyVal mem (b + w64 (matrix + 896 * r) + w64 (128 * m)) j).toNat *
                  (polyVal mem (b + w64 (poly + 1024) + w64 (1152 * m)) j).toNat % q
                = (aHat r m j % q) * ((polyVal mem (b + w64 (poly + 1152 * m) + 1024#64) j).toNat % q) % q := by
                  rw [haAddr, hA m j (by omega) hj, hzAddr, Nat.mul_mod]
              _ = (aHat r m j % q) * ((ntt (tab fun k => zModQ (z m k))).getD j 0 % q) % q := by
                  rw [hZ m j (by omega) hj, hZmod]
              _ = aHat r m j *
                  (((Array.range 7).map fun s => ntt (tab fun k => zModQ (z s k))).getD m #[]).getD j 0 % q := by
                  rw [← Nat.mul_mod, hArr]
          rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ,
            Nat.add_mod, Nat.add_mod, ih (by omega), hterm, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hstep 7 (Nat.le_refl 7)
    have hct : (polyVal mem (b + w64 (poly + 1024) + w64 (1152 * 7)) j).toNat *
        (polyVal mem (b + w64 (poly + 1152 * (8 + r)) + 1024#64) j).toNat % q =
        (ntt c).getD j 0 * (ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0 % q := by
      have hcAddr : b + w64 (poly + 1024) + w64 (1152 * 7) = b + w64 (poly + 1152 * 7) + 1024#64 := by
        rw [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, BitVec.add_assoc,
          ← w64_add, ← w64_add]
      have hCmod : (ntt c).getD j 0 % q = (ntt c).getD j 0 := by rw [← hC j hj, Nat.mod_mod]
      have hTmod : (ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0 % q =
          (ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0 := by rw [← hT j hj, Nat.mod_mod]
      calc (polyVal mem (b + w64 (poly + 1024) + w64 (1152 * 7)) j).toNat *
            (polyVal mem (b + w64 (poly + 1152 * (8 + r)) + 1024#64) j).toNat % q
          = ((polyVal mem (b + w64 (poly + 1152 * 7) + 1024#64) j).toNat % q) *
            ((polyVal mem (b + w64 (poly + 1152 * (8 + r)) + 1024#64) j).toNat % q) % q := by
            rw [hcAddr, Nat.mul_mod]
        _ = ((ntt c).getD j 0 % q) * ((ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0 % q) % q := by
            rw [hC j hj, hT j hj, hCmod, hTmod]
        _ = (ntt c).getD j 0 * (ntt (tab fun k => t1 r k * 2 ^ dBits % q)).getD j 0 % q := by
            rw [← Nat.mul_mod]
    dsimp only
    rw [Nat.add_mod, hsum, hct, ← Nat.add_mod]
  intro j hj
  unfold wApprox87
  dsimp only
  have heq := ntt_eq_imp (tab fun k => (polyVal mem (b + w64 (poly + 1152 * (16 + r))) k).toNat) _
    (fun k hk => by rw [tab_getD _ hk]; exact hWlt k hk) hhatEq j hj
  rw [tab_getD _ hj] at heq
  exact heq.symm

/-- The pin and message hashes are checked separately on this same execution. -/
local macro "passOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

set_option maxHeartbeats 2800000 in
theorem signature_decoded {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₄ : K 4 = nttsC_of 17 7856250 1048335) (h₆ : K 6 = chalC)
    (h₉ : K 9 = expandC_of 8 7) (h₁₂ : K 12 = ballC_of 60)
    (h₁₄ : K 14 = rowC_of 8 7 9216#64 896)
    (mem : Heap) (a0 a1 : Word) (V : Nat → Word) (es₁ : ESt)
    (e0 : V 0 = a0) (e1 : V 1 = a1)
    (hCtEq : shake256 (shake256 (shake256 (arrBytes mem a0 pkLen87) 64 ++
      arrBytes mem (a1 + 128#64) 408) 64 ++ arrBytes mem (a0 + w64 (highs + 4)) 1024) 64 =
      arrBytes mem (a0 + w64 (out + 52 * 11)) 64) :
    SemBWP mem sponge (ContractCallOk (book := book) K mem) V ⟨6⟩ true 7 es₁ signature
      (fun _ _ _ => RootsOk mem a1 → mldsa87Decoded (arrBytes mem a0 pkLen87)
        (arrBytes mem (a1 + 128#64) 408) (signatureAt87 mem a0)) := by
  unfold signature
  mstep b hb
  mstep roots hroots
  mstep zero h0
  mstep yes hyes
  mstep pad hpad
  mstep sha hsha
  mstep stop hstop
  mstep ks hks
  iterate 7 passOp -- key copies and padding
  simp only [bind_assoc]
  iterate 8 passOp -- SHAKE and SHA3 over pk
  iterate 6 passOp -- pin, tr and message
  iterate 4 passOp -- mu
  iterate 5 passOp -- mu copy and padding
  iterate 4 passOp -- challenge digest
  refine (bwp_cellsW (by widx) 4 (out + 52 * 11) (Nat.le_refl _)).step ?_
  intro ctW _ _ _ ⟨_, bctW, lctW, hctW⟩
  mstep o53 ho53
  mstep two htwo
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((((hw | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Below.mono' bctW (by omega) w hw
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallSibSqueeze, _⟩
  refine (bwp_cellsW (by widx) 9 (out + 53 * 11) (Nat.le_refl _)).step ?_
  intro s0W _ _ _ ⟨_, bs0W, ls0W, hs0W⟩
  refine (bwp_cellsW (by widx) 9 (out + 54 * 11) (Nat.le_refl _)).step ?_
  intro s1W _ _ _ ⟨_, bs1W, ls1W, hs1W⟩
  mstep startW hstartW
  mstep bytesW hbytesW
  mstep hotW hhotW
  mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((hw | ⟨_, rfl⟩) | rfl | rfl | rfl | rfl) | (hw | hw))
    · exact Below.mono' bs0W (by omega) w (List.mem_of_mem_take hw)
    · widx
    · widx
    · widx
    · widx
    · widx
    · exact Below.mono' bs0W (by omega) w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    · exact Below.mono' bs1W (by omega) w (List.mem_of_mem_take hw))).step ?_
  intro eW _ _ _ ⟨_, beW, hcallBall, _⟩
  mstep pairW hpairW
  refine (readD_bwp (by widx)).step ?_
  intro posW _ _ _ ⟨_, bposW, hposW⟩
  refine (readD_bwp (by widx)).step ?_
  intro negW _ _ _ ⟨_, bnegW, hnegW⟩
  mstep cPtr hcPtr
  mstep len128 hlen128
  mstep kChal hkChal
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le bposW.a (by omega)
    · exact Nat.lt_of_lt_of_le bposW.b (by omega)
    · exact Nat.lt_of_lt_of_le bposW.c (by omega)
    · exact Nat.lt_of_lt_of_le bposW.d (by omega)
    · exact Nat.lt_of_lt_of_le bnegW.a (by omega)
    · exact Nat.lt_of_lt_of_le bnegW.b (by omega)
    · exact Nat.lt_of_lt_of_le bnegW.c (by omega)
    · exact Nat.lt_of_lt_of_le bnegW.d (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcallChal, _⟩
  refine (bwp_cellsW (by widx) 2 0 (Nat.le_refl _)).step ?_
  intro rhoW _ _ _ ⟨_, brhoW, lrhoW, hrhoW⟩
  mstep streamsPtr hstreamsPtr
  mstep aPtr haPtr
  mstep count56 hcount56
  mstep ke hke
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl | rfl
    · exact Below.mono' brhoW (by omega) w hw
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallExpand, _⟩
  mstep polyPtr hpolyPtr
  mstep polys24 hpolys24
  mstep kn hkn
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallNtts, _⟩
  mstep kPtr hkPtr
  mstep tPtr htPtr
  mstep hpPtr hhpPtr
  mstep gPtr hgPtr
  mstep wPtr hwPtr
  mstep zhPtr hzhPtr
  mstep eight height
  mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro nHints _ _ _ ⟨_, bnHints, hcallRow, _⟩
  mstep most75 hmost75
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le bnHints (by omega)) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hle75⟩
  refine .pure fun _ _ _ => ?_
  intro hRoots
  have eb : V b.id = a0 := hb.trans e0
  have eroots : V roots.id = a1 := hroots.trans e1
  let pk := arrBytes mem a0 pkLen87
  let mPrime := arrBytes mem (a1 + 128#64) 408
  -- 5. SampleInBall (tau = 60) + chal
  let ct := arrBytes mem (a0 + w64 (out + 52 * 11)) 64
  have hSibStream : ∀ k j, k < 2 → j < 136 →
      (shake256 ct (136 * 2)).getD (136 * k + j) 0 =
        wordByte (wd mem (if k = 0 then a0 + w64 (out + 53 * 11) else a0 + w64 (out + 54 * 11)) (j / 8)) (j % 8) := by
    have hc := hcallSibSqueeze rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, h0, htwo] at hc
    dsimp only at hc
    have hrun := hc (by decide)
    have hcarry : ∀ i, i < 28 →
        (vs V (ctW ++ [pad] ++ List.replicate 7 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o53])).getD i 0#64 =
          if i < 8 then wd mem (a0 + w64 (out + 52 * 11)) i
          else if i = 8 then 0x1F#64
          else if i = 16 then 0x8000000000000000#64
          else if i = 27 then a0 + w64 (out + 53 * 11)
          else 0#64 := by
      intro i hi
      have hl1 : (vs V ctW).length = 8 := by simp [vs, lctW]
      have hl2 : (vs V (ctW ++ [pad])).length = 9 := by simp [vs, lctW]
      have hl3 : (vs V (ctW ++ [pad] ++ List.replicate 7 zero)).length = 16 := by simp [vs, lctW]
      have hl4 : (vs V (ctW ++ [pad] ++ List.replicate 7 zero ++ [stop])).length = 17 := by simp [vs, lctW]
      have hl5 : (vs V (ctW ++ [pad] ++ List.replicate 7 zero ++ [stop] ++ List.replicate 8 zero)).length = 25 := by simp [vs, lctW]
      by_cases h8 : i < 8
      · simp only [h8, ite_true]
        repeat rw [vs_append, getD_append_l (by omega)]
        rw [hctW i h8, eb, wd_shift]; simp only [ite_true]
      · by_cases he8 : i = 8
        · subst he8; simp only [show ¬ (8 < 8) by decide, ite_false, ite_true]
          rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
            vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
            vs_append, getD_append_r (by omega), hl1]; simpa [vs] using hpad
        · by_cases h16 : i < 16
          · simp only [h8, he8, show i ≠ 16 by omega, show i ≠ 27 by omega, ite_false]
            rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
              vs_append, getD_append_l (by omega), vs_append, getD_append_r (by omega), hl2]
            simp only [vs, List.map_replicate, h0, List.getD_eq_getElem?_getD, List.getElem?_replicate,
              show i - 9 < 7 by omega, ite_true, Option.getD_some]
          · by_cases he16 : i = 16
            · subst he16; simp only [show ¬ (16 < 8) by decide, show (16 : Nat) ≠ 8 by decide,
                show (16 : Nat) ≠ 27 by decide, ite_false, ite_true]
              rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
                vs_append, getD_append_r (by omega), hl3]; simpa [vs] using hstop
            · by_cases h25 : i < 25
              · simp only [h8, he8, he16, show i ≠ 27 by omega, ite_false]
                rw [vs_append, getD_append_l (by omega), vs_append, getD_append_r (by omega), hl4]
                simp only [vs, List.map_replicate, h0, List.getD_eq_getElem?_getD, List.getElem?_replicate,
                  show i - 17 < 8 by omega, ite_true, Option.getD_some]
              · rw [vs_append, getD_append_r (by omega), hl5]
                have : i = 25 ∨ i = 26 ∨ i = 27 := by omega
                rcases this with rfl | rfl | rfl <;> simp [vs, h0, ho53, eb, w64]
    have hrun' : SpongeRuns mem 2
        (fun i => if i < 8 then wd mem (a0 + w64 (out + 52 * 11)) i
          else if i = 8 then 0x1F#64 else if i = 16 then 0x8000000000000000#64 else 0#64)
        0#64 false false (a0 + w64 (out + 53 * 11)) := by
      let lanes := vs V (ctW ++ [pad] ++ List.replicate 7 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o53])
      have h25 : (lanes.getD 25 0#64).getLsbD 0 = false := by unfold lanes; rw [hcarry 25 (by decide)]; simp
      have h26 : (lanes.getD 26 0#64).getLsbD 0 = false := by unfold lanes; rw [hcarry 26 (by decide)]; simp
      have h27 : lanes.getD 27 0#64 = a0 + w64 (out + 53 * 11) := by unfold lanes; rw [hcarry 27 (by decide)] <;> rfl
      change SpongeRuns mem 2 _ 0#64 ((lanes.getD 25 0#64).getLsbD 0)
        ((lanes.getD 26 0#64).getLsbD 0) (lanes.getD 27 0#64) at hrun
      rw [h25, h26, h27] at hrun
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      change lanes.getD i 0#64 = _
      unfold lanes
      rw [hcarry i (by omega)]; simp [show i ≠ 27 by omega]
    have hsq := spongeRuns_oneBlock_squeeze (.inl rfl) hrun' ct (by simp [ct, arrBytes_length]) (fun i hi => by
      have hpadDef : shakePad 136 ct = ct ++ [0x1F] ++ List.replicate 70 0 ++ [0x80] := by
        unfold shakePad; rw [show ct.length = 64 from arrBytes_length _ _ _]; rfl
      rw [hpadDef]
      by_cases h64 : i < 64
      · simp only [show i < 136 by omega, show i / 8 < 8 by omega, ite_true]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ct, arrBytes_length]; omega),
          List.getElem?_append_left (by simp [ct, arrBytes_length]; omega),
          List.getElem?_append_left (by simp [ct, arrBytes_length]; omega),
          ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ h64]
      · by_cases he64 : i = 64
        · subst he64
          simp only [show (64 : Nat) < 136 by decide, ite_true]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [ct, arrBytes_length]),
            List.getElem?_append_left (by simp [ct, arrBytes_length]),
            List.getElem?_append_right (by simp [ct, arrBytes_length])]
          simp [ct, arrBytes_length]; decide
        · by_cases h135 : i < 135
          · simp only [show i < 136 by omega, ite_true]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ct, arrBytes_length]; omega),
              List.getElem?_append_right (by simp [ct, arrBytes_length]; omega)]
            simp only [List.length_append, show ct.length = 64 from arrBytes_length _ _ _, List.length_cons, List.length_nil]
            rw [List.getElem?_replicate, show (if i - 65 < 70 then some (0 : UInt8) else none) = some 0 by
              simp [show i - 65 < 70 by omega], Option.getD_some]
            by_cases hq8 : i / 8 = 8
            · simp only [hq8, show ¬ (8 < 8) by decide, ite_false, ite_true]
              have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
              rcases this with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
            · by_cases hq16 : i / 8 = 16
              · simp only [hq16, show ¬ (16 < 8) by decide, show (16 : Nat) ≠ 8 by decide, ite_false, ite_true]
                have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
                rcases this with hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)
              · simp only [show ¬ (i / 8 < 8) by omega, hq8, hq16, ite_false, wordByte_zero]
          · by_cases he135 : i = 135
            · subst he135
              simp only [show (135 : Nat) < 136 by decide, ite_true]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by simp [ct, arrBytes_length])]
              simp [ct, arrBytes_length]; decide
            · simp only [show ¬ (i < 136) by omega, show ¬ (i / 8 < 8) by omega,
                show i / 8 ≠ 8 by omega, show i / 8 ≠ 16 by omega, ite_false, wordByte_zero])
    intro k j hk hj
    have h1 := hsq k j hk hj
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · unfold shake256; simpa [w64] using h1
    · rw [show a0 + w64 (out + 53 * 11) + w64 (11 * 1) = a0 + w64 (out + 54 * 11) by
        rw [BitVec.add_assoc, ← w64_add]] at h1
      unfold shake256; simpa using h1
  have hBallRes : MasksDisjoint (valN (recAt mem (mem (V eW.id)).1).words) (valN (recAt mem (mem (V eW.id)).2).words) ∧
      sampleInBallOf 60 2 ct = some (maskPoly (valN (recAt mem (mem (V eW.id)).1).words) (valN (recAt mem (mem (V eW.id)).2).words)) := by
    have hcb := hcallBall rfl rfl
    have hr12 : (cBall).toNat = 12 := rfl
    rw [hkb, hr12, h₁₂, hstartW, hbytesW] at hcb
    dsimp only at hcb
    have hcsBall : vs V (s0W.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hotW] ++
        ((s0W.drop 1).take 16 ++ s1W.take 17)) =
        wd mem (a0 + w64 (out + 53 * 11)) 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, 16#64] ++
        (wordsAt mem (a0 + w64 (out + 53 * 11)) 1 16 ++ wordsAt mem (a0 + w64 (out + 54 * 11)) 0 17) := by
      have h1 : vs V (s0W.take 1) = [wd mem (a0 + w64 (out + 53 * 11)) 0] := by
        apply list_eq_of_getD (by simp [vs, ls0W])
        intro i hi
        have hi0 : i = 0 := by simp [vs, ls0W] at hi; omega
        subst hi0
        rw [show (vs V (s0W.take 1)).getD 0 0#64 = (vs V s0W).getD 0 0#64 by simp [vs, ls0W],
          hs0W 0 (by decide), eb, wd_shift]; rfl
      have h2 : vs V ((s0W.drop 1).take 16) = wordsAt mem (a0 + w64 (out + 53 * 11)) 1 16 := by
        apply list_eq_of_getD (by simp [vs, ls0W, wordsAt_length])
        intro i hi
        have hi16 : i < 16 := by simpa [vs, ls0W] using hi
        rw [wordsAt_getD _ _ _ _ _ hi16]
        have hget : (vs V ((s0W.drop 1).take 16)).getD i 0#64 = (vs V s0W).getD (i + 1) 0#64 := by
          simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi16]
        rw [hget, hs0W (i + 1) (by omega), eb, wd_shift, show 1 + i = i + 1 by omega]
        simp only [ite_true]
      have h3 : vs V (s1W.take 17) = wordsAt mem (a0 + w64 (out + 54 * 11)) 0 17 := by
        apply list_eq_of_getD (by simp [vs, ls1W, wordsAt_length])
        intro i hi
        have hi17 : i < 17 := by simpa [vs, ls1W] using hi
        rw [wordsAt_getD _ _ _ _ _ hi17, Nat.zero_add]
        have hget : (vs V (s1W.take 17)).getD i 0#64 = (vs V s1W).getD i 0#64 := by
          simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi17]
        rw [hget, hs1W i (by omega), eb, wd_shift]
        simp only [ite_true]
      rw [vs_append, vs_append, vs_append, vs_append, h1, h2, h3]
      simp only [vs, List.map_replicate, List.map_cons, List.map_nil, h0, hhotW]
      rfl
    change ballC_of 60 mem 196#64 264#64 (vs V _) (V eW.id) at hcb
    rw [hcsBall] at hcb
    exact ballC_of_to_sampleInBall (tau := 60) (by decide) (by decide)
      (hot := 16#64) (by intro j hj; revert j; decide) hSibStream hcb
  let cPoly := maskPoly (valN (recAt mem (mem (V eW.id)).1).words) (valN (recAt mem (mem (V eW.id)).2).words)
  have hChalEq : ∀ j, j < 256 → (polyVal mem (a0 + w64 (poly + 7 * 1152)) j).toNat = cPoly.getD j 0 := by
    have hcc := hcallChal rfl rfl
    have hr6 : (cChal).toNat = 6 := rfl
    rw [hkChal, hr6, h₆, hcPtr, eb, hlen128] at hcc
    dsimp only at hcc
    dsimp only [W.toConsPtr] at hpairW
    have hposEq : vs V posW.wires = (recAt mem (mem (V eW.id)).1).words := by
      change (DW.v V posW).words = _; rw [hposW, hpairW.1]; rfl
    have hnegEq : vs V negW.wires = (recAt mem (mem (V eW.id)).2).words := by
      change (DW.v V negW).words = _; rw [hnegW, hpairW.2]; rfl
    change chalC mem (a0 + w64 (poly + 7 * 1152)) 128#64 (vs V (posW.wires ++ negW.wires)) 0#64 at hcc
    rw [vs_append, hposEq, hnegEq] at hcc
    intro j hj
    have hcp := chalC_poly (by simp [Dg.words]) (by simp [Dg.words]) hcc j hj
    rw [hcp]
    simp only [cPoly, maskPoly, tab_getD _ hj, signWord]
    cases (valN (recAt mem (mem (V eW.id)).1).words).testBit j <;>
      cases (valN (recAt mem (mem (V eW.id)).2).words).testBit j <;> decide
  -- 6. ExpandA (8 x 7 = 56)
  have hExp : ∃ aHat, expandAOf kRows87 lCols87 (pk.take 32) = some aHat ∧
      ∀ r s j, r < kRows87 → s < lCols87 → j < 256 →
        (polyVal mem (a0 + w64 (matrix + 128 * (7 * r + s))) j).toNat = aHat r s j := by
    have hce := hcallExpand rfl rfl
    have hr9 : (cExpand).toNat = 9 := rfl
    rw [hke, hr9, h₉, hstreamsPtr, haPtr, eb] at hce
    dsimp only at hce
    have hcsExp : vs V (rhoW ++ [zero, zero, count56]) =
        [wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3, 0#64, 0#64, w64 (8 * 7)] := by
      apply list_eq_of_getD (by simp [vs, lrhoW])
      intro i hi
      have hi7 : i < 7 := by simpa [vs, lrhoW] using hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [vs_append, getD_append_l (by simp [vs, lrhoW]), hrhoW 0 (by decide), eb]; rfl
      · rw [vs_append, getD_append_l (by simp [vs, lrhoW]), hrhoW 1 (by decide), eb]; rfl
      · rw [vs_append, getD_append_l (by simp [vs, lrhoW]), hrhoW 2 (by decide), eb]; rfl
      · rw [vs_append, getD_append_l (by simp [vs, lrhoW]), hrhoW 3 (by decide), eb]; rfl
      · rw [vs_append, getD_append_r (by simp [vs, lrhoW]), show (vs V rhoW).length = 4 by simp [vs, lrhoW]]; simp [vs, h0]
      · rw [vs_append, getD_append_r (by simp [vs, lrhoW]), show (vs V rhoW).length = 4 by simp [vs, lrhoW]]; simp [vs, h0]
      · rw [vs_append, getD_append_r (by simp [vs, lrhoW]), show (vs V rhoW).length = 4 by simp [vs, lrhoW]]; simp [vs, hcount56, w64]
    change expandC_of 8 7 mem (a0 + w64 (out + 55 * 11)) (a0 + w64 matrix) (vs V (rhoW ++ [zero, zero, count56])) 0#64 at hce
    rw [hcsExp] at hce
    obtain ⟨aHat, haEq, haMatch⟩ := expand_to_expandA_of (kRows := 8) (ell := 7)
      (mem := mem) (o := a0 + w64 (out + 55 * 11)) (a := a0 + w64 matrix) (b := a0)
      (by decide) (by decide) (by decide) hce
    have htake32 : pk.take 32 = arrBytes mem a0 32 := by
      apply List.ext_getElem (by simp [pk, arrBytes_length, pkLen87])
      intro i hi1 hi2
      simp [pk, arrBytes]
    refine ⟨aHat, by rw [htake32]; exact haEq, fun r s j hr hs hj => ?_⟩
    have hm := haMatch r s j hr hs hj
    rw [BitVec.add_assoc, ← w64_add] at hm
    exact hm
  obtain ⟨aHat, hExpandA, hAMatch⟩ := hExp
  -- 7. NTTs (24 polynomials; first 7 range-checked for |z| < 2^19 - 120)
  have hNtts : ∀ k, k < 24 →
      NttDone mem (a0 + w64 (poly + 1152 * k)) ∧
      (k < 7 → ∀ j, j < 256 →
        7856250 ≤ (polyVal mem (a0 + w64 (poly + 1152 * k)) j).toNat ∧
        (polyVal mem (a0 + w64 (poly + 1152 * k)) j).toNat < 8904585) := by
    have hcn := hcallNtts rfl rfl
    have hr4 : (cNtts).toNat = 4 := rfl
    rw [hkn, hr4, h₄, hpolyPtr, eb, hpolys24] at hcn
    simp only [List.map_cons, List.map_nil, eroots] at hcn
    have hall := hcn (by decide) hRoots
    intro k hk
    have hk' := hall k hk
    rw [BitVec.add_assoc, show BitVec.ofNat 64 poly = w64 poly from rfl, ← w64_add] at hk'
    exact ⟨hk'.1, fun hk7 => hk'.2 (by change 17 < 24 - k; omega)⟩
  -- 8. Row check (8 rows, hint weight ≤ 75)
  have hRowAll := by
    have hcr := hcallRow rfl rfl
    have hr14 : (cRow).toNat = 14 := rfl
    rw [hkr, hr14, h₁₄, hkPtr, eb, height] at hcr
    dsimp only at hcr
    have hcr := hcr (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      htPtr, hhpPtr, hgPtr, hwPtr, haPtr, hzhPtr, h0, eb] at hcr
    exact hcr
  obtain ⟨hRows, hHintsRet⟩ := hRowAll
  have hHintLe : hintWeight87 (signatureAt87 mem a0).h ≤ omega87 := by
    have hle := hle75 rfl
    rw [hmost75] at hle
    have hretEq : V nHints.id = w64 (hintWeight87 (signatureAt87 mem a0).h) := by
      rw [hHintsRet, BitVec.zero_add]
      apply congrArg w64
      apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
      intro r _
      simp only [signatureAt87, show BitVec.ofNat 64 hints = w64 hints from rfl, BitVec.add_assoc, ← w64_add]; rfl
    have hhwLt : hintWeight87 (signatureAt87 mem a0).h < 2 ^ 64 := by
      have hrowLt : ∀ r, sumRange 256 (fun j => if (signatureAt87 mem a0).h r j then 1 else 0) ≤ 256 := fun r => by
        have hle' : ∀ m, sumRange m (fun j => if (signatureAt87 mem a0).h r j then 1 else 0) ≤ m := fun m => by
          induction m with
          | zero => simp [sumRange]
          | succ m ih => rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ]; split <;> omega
        exact hle' 256
      have htot : ∀ m, sumRange m (fun r => sumRange 256 fun j => if (signatureAt87 mem a0).h r j then 1 else 0) ≤ 256 * m := fun m => by
        induction m with
        | zero => simp [sumRange]
        | succ m ih => rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ]; have := hrowLt m; omega
      have := htot 8; unfold hintWeight87 kRows87; omega
    rw [hretEq, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhwLt] at hle
    exact hle
  -- 9. Assemble verifyDecoded87 = true
  have hzNorm : zNormOk87 (signatureAt87 mem a0).z = true := by
    unfold zNormOk87 lCols87
    rw [List.all_eq_true]
    intro s hs
    rw [List.all_eq_true]
    intro j hj
    have hs7 : s < 7 := List.mem_range.1 hs
    have hj256 : j < 256 := List.mem_range.1 hj
    have hrg := (hNtts s (by omega)).2 hs7 j hj256
    apply decide_eq_true
    have hgb : ((gamma1 - beta87 : Nat) : Int) = 524168 := by decide
    have hq : (q : Int) = 8380417 := by decide
    dsimp only [signatureAt87]
    rw [hgb, hq]
    omega
  have hRowW : ∀ r, r < 8 → ∀ j, j < 256 →
      (wApprox87 aHat (pkT1_87 pk) cPoly (signatureAt87 mem a0).z r).getD j 0 =
        (polyVal mem (a0 + w64 (poly + 1152 * (16 + r))) j).toNat := by
    intro r hr
    have hrr := hRows r hr
    unfold RowOk_of at hrr
    dsimp only at hrr
    have htr : a0 + BitVec.ofNat 64 (poly + 8 * 1152) + w64 (1152 * r) = a0 + w64 (poly + 1152 * (8 + r)) := by
      rw [show BitVec.ofNat 64 (poly + 8 * 1152) = w64 (poly + 8 * 1152) from rfl,
        BitVec.add_assoc, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
    have hwr : a0 + w64 (poly + 1152 * (8 + r)) + 9216#64 = a0 + w64 (poly + 1152 * (16 + r)) := by
      rw [show (9216#64 : Word) = w64 9216 from rfl, BitVec.add_assoc, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
    have har : a0 + BitVec.ofNat 64 matrix + w64 (896 * r) = a0 + w64 (matrix + 896 * r) := by
      rw [show BitVec.ofNat 64 matrix = w64 matrix from rfl, BitVec.add_assoc, ← w64_add]
    have hzh' : a0 + BitVec.ofNat 64 (poly + 1024) = a0 + w64 (poly + 1024) := rfl
    rw [htr, hwr, har, hzh'] at hrr
    have hu := hrr.1
    have hptr : a0 + BitVec.ofNat 64 2 + w64 (20 * r) = a0 + w64 (2 + 20 * r) := by
      rw [show BitVec.ofNat 64 2 = w64 2 from rfl, BitVec.add_assoc, ← w64_add]
    rw [hptr] at hu
    have ht := unpack_pkT1_of (len := pkLen87) (by unfold pkLen87; omega) hu
    have htn := (hNtts (8 + r) (by omega)).1 (fun k hk => by
      rw [ht k hk, w64, BitVec.toNat_ofNat]
      have := pkT1_lt_1024 pk r k
      change Dsig.Emit.MlDsa.pkT1 pk r k * 8192 % 2 ^ 64 < 16793600
      omega)
    have hwn := (hNtts (16 + r) (by omega)).1 (fun k hk => by
      have := (hrr.2.1 k hk).1
      unfold q at this
      omega)
    have hzn : ∀ s, s < 8 → ∀ k, k < 256 →
        (polyVal mem (a0 + w64 (poly + 1152 * s)) k).toNat < 16793600 := by
      intro s hs k hk
      by_cases e : s = 7
      · subst s
        rw [hChalEq k hk]
        simp only [cPoly, maskPoly, tab_getD _ hk, q]
        split <;> first | decide | (split <;> decide)
      · exact Nat.lt_trans ((hNtts s (by omega)).2 (by omega) k hk).2 (by decide)
    have hIn : MultInputsOk_of 7 9216#64 mem
        (a0 + w64 (matrix + 896 * r)) (a0 + w64 (poly + 1024)) (a0 + w64 (poly + 1152 * (8 + r)) + 1024#64) := by
      refine ⟨fun s j hs hj => ?_, fun s j hs hj => ?_, fun j hj => (htn j hj).1, fun j hj => ?_⟩
      · have ha' : a0 + w64 (matrix + 896 * r) + w64 (128 * s) = a0 + w64 (matrix + 128 * (7 * r + s)) := by
          rw [BitVec.add_assoc, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
        rw [ha', hAMatch r s j hr hs hj]
        exact expandAOf87_lt_q hExpandA r s j hr hs hj
      · have hz' : a0 + w64 (poly + 1024) + w64 (1152 * s) = a0 + w64 (poly + 1152 * s) + 1024#64 := by
          rw [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, BitVec.add_assoc,
            ← w64_add, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
        rw [hz']
        exact ((hNtts s (by omega)).1 (hzn s hs) j hj).1
      · have hw' : a0 + w64 (poly + 1152 * (8 + r)) + 1024#64 + 9216#64 = a0 + w64 (poly + 1152 * (16 + r)) + 1024#64 := by
          rw [show (9216#64 : Word) = w64 9216 from rfl, show (1024#64 : Word) = w64 1024 from rfl]
          simp only [BitVec.add_assoc, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
        rw [hw']; exact (hwn j hj).1
    refine wApprox87_eq_mem hr (fun s j hs hj => hAMatch r s j hr hs hj) ?_ ?_ ?_
      (fun j hj => (hwn j hj).2) (fun j hj => (hrr.2.1 j hj).1) (hrr.2.2.2 hIn)
    · intro s j hs hj
      have hs7 : s < 7 := hs
      refine ((hNtts s (by omega)).1 (hzn s (by omega)) j hj).2.trans ?_
      apply ntt_eq_of_mod_q _ _ (fun k hk => ?_) j hj
      have hrg := (hNtts s (by omega)).2 hs7 k hk
      rw [tab_getD _ hk, tab_getD _ hk]
      dsimp only [signatureAt87]
      rw [zModQ_sub_q _ hrg.1 hrg.2, Nat.mod_mod]
    · intro j hj
      refine ((hNtts 7 (by decide)).1 (hzn 7 (by decide)) j hj).2.trans ?_
      apply ntt_eq_of_mod_q _ _ (fun k hk => ?_) j hj
      rw [tab_getD _ hk, hChalEq k hk]
    · intro j hj
      refine (htn j hj).2.trans ?_
      apply ntt_eq_of_mod_q _ _ (fun k hk => ?_) j hj
      rw [tab_getD _ hk, tab_getD _ hk, ht k hk, w64, BitVec.toNat_ofNat]
      have h1024 := pkT1_lt_1024 pk r k
      rw [Nat.mod_eq_of_lt (show Dsig.Emit.MlDsa.pkT1 pk r k * 8192 < 2^64 by omega), Nat.mod_mod]; rfl
  have hW1Eq : w1Encode87 (fun r j => ((w1Of87 aHat (pkT1_87 pk) cPoly (signatureAt87 mem a0).z (signatureAt87 mem a0).h).getD r #[]).getD j 0) =
      arrBytes mem (a0 + w64 (highs + 4)) 1024 := by
    apply List.ext_getElem (by simp [w1Encode87, kRows87, arrBytes_length])
    intro n hn1 hn2
    have hn1024 : n < 1024 := by simpa [arrBytes_length] using hn2
    have hr : n / 128 < 8 := by omega
    have hk : n % 128 < 128 := Nat.mod_lt _ (by decide)
    simp only [w1Encode87, kRows87, List.getElem_map, List.getElem_range, arrBytes]
    have hrr := hRows (n / 128) hr
    unfold RowOk_of at hrr
    dsimp only at hrr
    have htr : a0 + BitVec.ofNat 64 (poly + 8 * 1152) + w64 (1152 * (n / 128)) = a0 + w64 (poly + 1152 * (8 + n / 128)) := by
      rw [show BitVec.ofNat 64 (poly + 8 * 1152) = w64 (poly + 8 * 1152) from rfl,
        BitVec.add_assoc, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
    have hwr : a0 + w64 (poly + 1152 * (8 + n / 128)) + 9216#64 = a0 + w64 (poly + 1152 * (16 + n / 128)) := by
      rw [show (9216#64 : Word) = w64 9216 from rfl, BitVec.add_assoc, ← w64_add]; exact congrArg (a0 + w64 ·) (by omega)
    have hhr : a0 + BitVec.ofNat 64 hints + w64 (128 * (n / 128)) = a0 + w64 (hints + 128 * (n / 128)) := by
      rw [show BitVec.ofNat 64 hints = w64 hints from rfl, BitVec.add_assoc, ← w64_add]
    have hw1r : a0 + BitVec.ofNat 64 (highs + 4) = a0 + w64 (highs + 4) := rfl
    rw [htr, hwr, hhr, hw1r] at hrr
    have hbyte := hrr.2.2.1 (n % 128) hk
    rw [wd_shift] at hbyte
    have hidxEq : 2 * (8 * (n / 128)) + n % 128 / 8 = n / 8 := by omega
    have hmodEq : n % 128 % 8 = n % 8 := by omega
    rw [hidxEq, hmodEq] at hbyte
    have hw1Get : ∀ j, j < 256 →
        ((w1Of87 aHat (pkT1_87 pk) cPoly (signatureAt87 mem a0).z (signatureAt87 mem a0).h).getD (n / 128) #[]).getD j 0 =
        useHint ((signatureAt87 mem a0).h (n / 128) j) (polyVal mem (a0 + w64 (poly + 1152 * (16 + n / 128))) j).toNat := by
      intro j hj
      unfold w1Of87
      rw [mapRangePoly_getD _ (show n / 128 < kRows87 from hr)]
      simp only [tab_getD _ hj, hRowW (n / 128) hr j hj]
    rw [hw1Get (2 * (n % 128)) (by omega), hw1Get (2 * (n % 128) + 1) (by omega)]
    exact hbyte.symm
  refine ⟨arrBytes_length _ _ _, aHat, hExpandA, ?_⟩
  unfold verifyDecoded87
  rw [show (signatureAt87 mem a0).ctilde = ct from rfl, show tau87 = 60 from rfl, hBallRes.2]
  dsimp only
  rw [hzNorm, decide_eq_true hHintLe, show ct.length = ctildeBytes87 from arrBytes_length _ _ _,
    hW1Eq]
  simp only [Bool.true_and, beq_self_eq_true, beq_iff_eq]
  exact hCtEq

#assert_std_axioms signature_decoded

end PanZk.WitnessedCall.Quorum
