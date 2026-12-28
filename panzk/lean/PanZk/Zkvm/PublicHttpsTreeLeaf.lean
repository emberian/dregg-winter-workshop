-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeHash
import PanZk.Zkvm.PublicHttpsTreeWalk
import PanZk.Zkvm.PublicHttpsTreeRecord
import PanZk.Zkvm.PublicHttpsTreeChunk

/-! # Domain-separated node and data hashes of the installed tree -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64 DW Dg recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook
open PanZk.WitnessedCall (Bytes toU8 leBytes wordBytes)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.RecordBook (bytesOfWords leBytes_length cellBytes16 ctCells)
open PqTlsn.Spec.Records (node headerLeaf chunkLeaf)
open PqTlsn.Spec.Wire (ascii le)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem encFull (V : Nat → Word) (ws : List U) :
    enc V (full ws) = bytesOfWords (vs V ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [full, List.map_cons, enc, List.flatMap_cons, vs, bytesOfWords, wordBytes,
      show 64 / 8 = 8 by decide] at ih ⊢
    rw [ih]

private theorem fitsFull (V : Nat → Word) (ws : List U) : fits V (full ws) := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [show 64 / 8 = 8 by decide]; exact (V w.id).isLt

private theorem alignedFull {n : Nat} {ws : List U} (h : Below ws n) : aligned (full ws) n := by
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact ⟨h w hw, by dsimp only <;> decide, by dsimp only <;> decide⟩

private theorem belowD {n : Nat} {x : DW} (h : x.Lt n) : Below x.wires n := by
  intro w hw
  simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

private theorem lenD (x : Dg) : (bytes x).length = 32 := by
  change (toU8 (bytesOfWords x.words)).length = _
  rw [toU8, List.length_map, lenWords]; rfl

theorem nodeRule {big : SemBook} {sp : SpongeRel} {K : BookContracts big}
    (hs : K ridSponge = spongeAtC) : NodeRule K sp := by
  intro m V g gv n es x y o hx hy ho
  refine (keccak1_bwp hs ho (label := "pqtlsn/node") (by decide +kernel)
    (alignedFull (List.forall_mem_append.mpr ⟨belowD hx,belowD hy⟩))).weaken ?_
  intro d _ _ _ ⟨le',bd,h⟩
  refine ⟨le',bd,fun on => h on (fitsFull V _) _ 0 ?_ ?_⟩
  · rw [List.length_append, List.length_append, lenD, lenD]; decide +kernel
  · rw [encFull, vs_append]
    simp only [bytesOfWords, List.flatMap_append, toU8, List.map_append, List.replicate_zero,
      List.append_nil, List.append_assoc]
    rfl

private theorem leU8 (n k : Nat) : toU8 (leBytes n k) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [leBytes, le]; exact congrArg (_ :: ·) (ih _)

private theorem headerWidth {w : Word} (h : extractField64 40 24 w = 0#64) : w.toNat < 2^40 := by
  have hz := congrArg BitVec.toNat h
  change (w >>> 40).toNat = 0 at hz
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hz
  omega

private theorem chunkPos {i len : Word} {j : Nat} (ej : i.toNat = j+1)
    (hl : len.toNat ≤ 16624) (hi : i.toNat ≤ (len.toNat + 63) / 64) :
    let b := i-1#64
    let l := len-(b <<< 6)
    b.toNat = j ∧ (b <<< 2) = w64 (4*j) ∧
      (if l.toNat < 64 then l else 64#64).toNat = min 64 (len.toNat - 64*j) := by
  have one : (1#64).toNat = 1 := rfl
  have sixtyFour : (64#64).toNat = 64 := rfl
  have e : (i-1#64).toNat = j := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; omega
  dsimp only
  refine ⟨e, ?_, ?_⟩
  · rw [shl_word,e,Nat.mul_comm]; rfl
  · have d : ((i-1#64) <<< 6).toNat = 64*j := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, Nat.mod_eq_of_lt (by omega)]; omega
    have l : (len-((i-1#64) <<< 6)).toNat = len.toNat - 64*j := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),d]
    split <;> omega

theorem data_region {big : SemBook} {sp : SpongeRel} (K : BookContracts big)
    (hs : K ridSponge = spongeAtC) (hd : K ridDataLeaf = dataC) :
    RegionSatisfiesContract big sp K (SemM.regionC ridDataLeaf "pqtlsn_leaf" 1 3 leafProg) := by
  apply regionSatisfiesContract_of_bwp
  intro m a0 a1 cs _ V es e0 e1 ec
  rw [hd]
  unfold leafProg lit
  mstep p hp
  mstep i hi
  mstep r hr
  mstep len hl
  mstep out ho
  mstep one h1
  mstep nextOut hnext
  mstep chunk hc
  mstep header hh
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep h head
  refine (SemBWP.of_semWP (wp_requireZeroFieldW (by widx) (by decide))).step ?_
  intro _ _ _ _ ⟨_, _, width⟩
  mstep rounded hround
  mstep count hcnt
  mstep cells hcells
  mstep endPtr hend
  mstep tagPtr htag
  mstep tag tagVal
  refine (keccak1_bwp hs (by widx) (label := "pqtlsn/rhdr") (by decide +kernel) ?_).step ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact ⟨by dsimp only; widx,by dsimp only <;> decide,by dsimp only <;> decide⟩
  intro dh _ _ _ ⟨_,bdh,hashH⟩
  refine (treeRet_bwp bdh (by widx) (by widx)).weaken ?_
  intro th _ _ _ ⟨_,_,rh⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep j hj
  mstep offset hof
  mstep left hleft
  mstep fullSize h64
  mstep tail ht
  mstep k hk
  mstep delta hdel
  mstep q hq
  mstep start hstart
  refine (chunk_bwp (by widx) (by widx)).step ?_
  intro words _ _ _ ⟨_,bw,check⟩
  refine (keccak1_bwp hs (by widx) (label := "pqtlsn/chunk") (by decide +kernel) ?_).step ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> exact ⟨by dsimp only; widx,by dsimp only <;> decide,by dsimp only <;> decide⟩
    exact alignedFull bw x hx
  intro dc _ _ _ ⟨_, bdc, hashC⟩
  refine (treeRet_bwp bdc (by widx) (by widx)).weaken ?_
  intro tc _ _ _ ⟨_, _, rc⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_,_,_,hret⟩
  unfold dataC
  dsimp only
  rw [← e0, ← hp, ← e1, ← hi, ← ec 0 (by decide), ← hr, ← ec 1 (by decide), ← hl, hret]
  intro sr sl si
  have cr : (V r.id).toNat < 256^4 := by omega
  cases ei : (V i.id).toNat with
  | zero =>
    have z : V i.id = 0#64 := BitVec.eq_of_toNat_eq ei
    have on : (V header.id).getLsbD 0 = true := by rw [hh,hc,z]; rfl
    have on' : (true && (V header.id).getLsbD 0) = true := by simp [on]
    rw [ite_eq_left on]
    obtain ⟨rootEq, endEq⟩ := rh on'
    have width' := headerWidth (width on')
    have headerEq : V h.1.id = (m (V p.id)).1 := (head on').1
    refine ⟨by rw [afterPtr,endEq], ?_, ?_⟩
    · rw [← headerEq]; exact width'
    change root m (V th.id) = headerLeaf _ _ _
    rw [root, rootEq]
    refine hashH on' ?_ _ 0 ?_ ?_
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> dsimp only
      · exact cr
      · exact width'
      · exact (V tag.1.id).isLt
      · exact (V tag.2.id).isLt
    · simp only [List.length_append, PqTlsn.Spec.Wire.le_length, toU8, List.length_map,
        leBytes_length, streamBytes, List.length_range]; decide +kernel
    · have addr : V tagPtr.id = V p.id + 1 + w64 (ctCells (V len.id).toNat) := by
        rw [htag,hend,hcells,hcnt,hround,h1]
        change V p.id + (((V len.id + 63#64) >>> 6) <<< 2) + 1#64 = _
        rw [cellCount sl, BitVec.add_assoc, BitVec.add_comm _ 1#64, ← BitVec.add_assoc]; rfl
      have val := tagVal on'
      change V tag.1.id = (m (V tagPtr.id)).1 ∧ V tag.2.id = (m (V tagPtr.id)).2 at val
      rw [addr] at val
      rw [cellBytes16, ← val.1, ← val.2, ← headerEq, ← leU8]
      simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, wordBytes,
        toU8, List.map_append, List.append_assoc, List.replicate_zero]
      rfl
  | succ a =>
    have ne : V i.id ≠ 0#64 := by intro h; rw [h] at ei; simp at ei
    have on : (true && (V chunk.id).getLsbD 0) = true := by rw [hc,maskOf_getLsbD_zero,decide_eq_true ne]; rfl
    have off : (V header.id).getLsbD 0 = false := by rw [hh,hc,decide_eq_true ne]; rfl
    rw [ite_eq_right (by rw [off]; decide)]
    obtain ⟨rootEq,endEq⟩ := rc on
    obtain ⟨je,de,ke⟩ := chunkPos ei sl si
    have ja : (V j.id).toNat = a := by rw [hj,h1]; exact je
    have ka : (V k.id).toNat = min 64 ((V len.id).toNat - 64*a) := by
      simp only [hk,ht,maskOf_getLsbD_zero,decide_eq_true_eq,h64,hleft,hof,hj,h1]
      exact ke
    have addr : V start.id = V p.id + w64 (4*a) + 1 := by
      rw [hstart,hq,hdel,hj,h1]; exact congrArg (fun x => V p.id + x + 1) de
    obtain ⟨pad,encoded⟩ := check on (by omega)
    rw [ka,addr] at pad encoded
    refine ⟨by rw [afterPtr,endEq], pad, ?_⟩
    change root m (V tc.id) = chunkLeaf _ _ _
    rw [root, rootEq]
    refine hashC on ?_ _ (71 - min 64 ((V len.id).toNat - 64*a)) ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> dsimp only
        · exact cr
        · change (V j.id).toNat < 256^4; omega
      exact fitsFull V words x hx
    · simp only [List.length_append, PqTlsn.Spec.Wire.le_length, toU8, List.length_map,
        streamBytes, List.length_range, show (ascii "pqtlsn/chunk").length = 12 by decide +kernel]
      omega
    · rw [encU8, encFull, encoded, ← leU8, ← leU8, ← ja]
      simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, toU8,
        List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.append_assoc,
        Bool.false_eq_true, ite_false, show 32 / 8 = 4 by decide]
      <;> rfl

#assert_std_axioms nodeRule data_region
#print axioms data_region
end PanZk.Zkvm.SolanaSquared.PublicHttps.Tree
