-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSegsSound
import PanZk.Zkvm.TransparentMachineDigestSound
import PanZk.Zkvm.TransparentMachineReplaySound

/-! # The verifier's entry

`entry_sound`: a status-`0` run of region `0` on the descriptor's cell `0` of the main block at cell `main` read a head with
the format's word and a number of blocks that is not zero, and made the four calls: of the descriptor's hash, of the child's
duplex, of its segments and of its opening. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SpTri PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentReplay (cellWord maskOf_bit)
open PanZk.Zkvm.TransparentOpeningClimb PanZk.Zkvm.TransparentOpeningLeaf PanZk.Zkvm.TransparentOpeningLeaf0
open PanZk.Zkvm.TransparentOpeningQuery (CalledR)

set_option autoImplicit false

/-- What the entry's lane does, `h` the head's words and `main` the block's cell. -/
structure EntryLane (E : Env) (d main : BitVec 64) (h : Nat → BitVec 64) (ret : BitVec 64) : Prop where
  magic : h 0 ^^^ (h 0 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 magic
  self : h 1 = d
  some_ : h 0 &&& 0xFFFFFFFF#64 ≠ 0#64
  digest : ∃ r, CalledR E (BitVec.ofNat 64 digestId) (main + d) (h 0 &&& 0xFFFFFFFF#64) (List.replicate 25 0#64 ++ [main + h 9]) r
  replay : ∃ r, CalledR E (BitVec.ofNat 64 replayId) (main <<< 1 + h 2) (main <<< 1 + h 3)
    (List.replicate 25 0#64 ++ [main <<< 1 + h 4, main <<< 1 + h 5]) r
  segs : ∃ r, CalledR E (BitVec.ofNat 64 segsId) (main + h 6) (main + h 7) [main, 0#64, main + h 8] r
  opening : ∃ r, CalledR E (BitVec.ofNat 64 openingId) 0#64 0#64 [] r
  ret : ret = h 9

theorem tri_isZeroI (E : Env) (I : List Nat) (x : Nat) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.isZero x) (fun a n _ => Ids (a :: I) n ∧ E.w a = maskOf (decide (E.w x = 0#64))) :=
  tri_op1 E (.isZero x) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx)

/-- The region's program. -/
def entryProg : SP Nat := do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let at_ ← SP.add 1 0
  let h ← readCells one at_ 5
  let mask ← SP.const 0xFFFFFFFF#64
  let blocks ← SP.and (h.getD 0 0) mask
  let high ← SP.xor (h.getD 0 0) blocks
  let mg ← SP.const (BitVec.ofNat 64 magic)
  let none_ ← SP.isZero blocks
  let bad ← neqWords [high, h.getD 1 0] [mg, 0]
  let bad' ← SP.or bad none_
  SP.trapIf bad'
  let main2 ← SP.shl 1 1
  let out ← SP.add 1 (h.getD 9 0)
  let kd ← SP.const (BitVec.ofNat 64 digestId)
  let _ ← SP.callC one kd at_ blocks (List.replicate 25 z ++ [out])
  let c0 ← SP.add main2 (h.getD 2 0); let c1 ← SP.add main2 (h.getD 3 0)
  let a ← SP.add main2 (h.getD 4 0); let q ← SP.add main2 (h.getD 5 0)
  let kr ← SP.const (BitVec.ofNat 64 replayId)
  let _ ← SP.callC one kr c0 c1 (List.replicate 25 z ++ [a, q])
  let s0 ← SP.add 1 (h.getD 6 0); let s1 ← SP.add 1 (h.getD 7 0); let f ← SP.add 1 (h.getD 8 0)
  let ks ← SP.const (BitVec.ofNat 64 segsId)
  let _ ← SP.callC one ks s0 s1 [1, z, f]
  let ko ← SP.const (BitVec.ofNat 64 openingId)
  let _ ← SP.callC one ko z z []
  pure (h.getD 9 0)

theorem entrySrc_eq : entrySrc = SP.regionC 0 "verifier" 1 0 entryProg := rfl

theorem or_clear {a b : BitVec 64} (h : (a ||| b).getLsbD 0 = false) : a.getLsbD 0 = false ∧ b.getLsbD 0 = false := by
  simpa using h

theorem tri_entryProg (E : Env) : Tri E (fun n _ => Ids [0, 1] n) entryProg
    (fun r _ _ => EntryLane E (E.w 0) (E.w 1) (cellWord E.heap (E.w 1 + E.w 0)) (E.w r)) := by
  unfold entryProg
  refine tri_thenK E (tri_constI E _ _) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun z => ?_
  refine tri_thenK E (tri_addI E _ 1 0 (by simp) (by simp)) fun at_ => ?_
  refine tri_thenK E (tri_readCellsI E _ one at_ 5 (by simp) (by simp)) fun h => ?_
  have m : ∀ i, h.getD i 0 ∈ h ++ [at_, z, one, 0, 1] ∨ False := fun i => Or.inl (getD_mem0 h _ (by simp) i)
  refine tri_thenK E (tri_constI E _ _) fun mask => ?_
  refine tri_thenK E (tri_andI E _ _ mask (up (m 0)) (by simp)) fun blocks => ?_
  refine tri_thenK E (tri_xorI E _ _ blocks (up (m 0)) (by simp)) fun high => ?_
  refine tri_thenK E (tri_constI E _ _) fun mg => ?_
  refine tri_thenK E (tri_isZeroI E _ blocks (by simp)) fun none_ => ?_
  refine tri_thenK E (tri_neqI E _ [high, h.getD 1 0] [mg, 0] (fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · exact up (m 1)
    · simp
    · simp)) fun bad => ?_
  refine tri_thenK E (tri_orI E _ bad none_ (by simp) (by simp)) fun bad' => ?_
  refine tri_thenK E (tri_trapI E _ bad' (by simp)) fun _ => ?_
  refine tri_thenK E (tri_shiftI E _ 1 _ (by simp)) fun main2 => ?_
  refine tri_thenK E (tri_addI E _ 1 _ (by simp) (up (m 9))) fun out => ?_
  refine tri_thenK E (tri_constI E _ _) fun kd => ?_
  refine tri_thenK E (tri_callRI E _ one kd at_ blocks (List.replicate 25 z ++ [out]) (by simp) (by simp) (by simp) (by simp)
    (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [(List.mem_replicate.mp hx).2]; simp
      · rw [List.mem_singleton.mp hx]; simp)) fun rd => ?_
  refine tri_thenK E (tri_addI E _ main2 _ (by simp) (up (m 2))) fun c0 => ?_
  refine tri_thenK E (tri_addI E _ main2 _ (by simp) (up (m 3))) fun c1 => ?_
  refine tri_thenK E (tri_addI E _ main2 _ (by simp) (up (m 4))) fun a => ?_
  refine tri_thenK E (tri_addI E _ main2 _ (by simp) (up (m 5))) fun q => ?_
  refine tri_thenK E (tri_constI E _ _) fun kr => ?_
  refine tri_thenK E (tri_callRI E _ one kr c0 c1 (List.replicate 25 z ++ [a, q]) (by simp) (by simp) (by simp) (by simp)
    (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [(List.mem_replicate.mp hx).2]; simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp)) fun rr => ?_
  refine tri_thenK E (tri_addI E _ 1 _ (by simp) (up (m 6))) fun s0 => ?_
  refine tri_thenK E (tri_addI E _ 1 _ (by simp) (up (m 7))) fun s1 => ?_
  refine tri_thenK E (tri_addI E _ 1 _ (by simp) (up (m 8))) fun f => ?_
  refine tri_thenK E (tri_constI E _ _) fun ks => ?_
  refine tri_thenK E (tri_callRI E _ one ks s0 s1 [1, z, f] (by simp) (by simp) (by simp) (by simp) (by simp)) fun rs => ?_
  refine tri_thenK E (tri_constI E _ _) fun ko => ?_
  refine tri_thenK E (tri_callRI E _ one ko z z [] (by simp) (by simp) (by simp) (by simp) (by simp)) fun ro => ?_
  refine tri_ret E _ fun n e _ ho hko hs hks hf hs1 hs0 hr hkr hq ha hc1 hc0 hd hkd hout hmain2 htrap hbad' hbad hnone hmg hhigh hblocks
    hmask hh hat hz hone => ?_
  have on : (E.w one).getLsbD 0 = true := by rw [hone]; rfl
  have hc : ∀ i < 10, E.w (h.getD i 0) = cellWord E.heap (E.w 1 + E.w 0) i := fun i hi => by rw [hh.2 on i (by omega), hat]
  have H0 := hc 0 (by omega); have H1 := hc 1 (by omega); have H2 := hc 2 (by omega); have H3 := hc 3 (by omega)
  have H4 := hc 4 (by omega); have H5 := hc 5 (by omega); have H6 := hc 6 (by omega); have H7 := hc 7 (by omega)
  have H8 := hc 8 (by omega); have H9 := hc 9 (by omega)
  have eb : E.w blocks = cellWord E.heap (E.w 1 + E.w 0) 0 &&& 0xFFFFFFFF#64 := by rw [hblocks, H0, hmask]
  rw [hbad'] at htrap
  obtain ⟨t1, t2⟩ := or_clear htrap
  have hb := hbad t1
  have b1 := hb (high, mg) (by simp)
  have b2 := hb (h.getD 1 0, 0) (by simp)
  dsimp only at b1 b2
  rw [hhigh, hmg, eb, H0] at b1
  rw [H1] at b2
  rw [hnone, maskOf_bit, decide_eq_false_iff_not, eb] at t2
  have z25 : (List.replicate 25 z).map E.w = List.replicate 25 0#64 := by rw [List.map_replicate, hz]
  have cd := hd on; have cr := hr on; have cs := hs on; have co := ho on
  simp only [List.map_append, z25, List.map_cons, List.map_nil] at cd cr cs co
  rw [hkd, hat, eb, hout, H9] at cd
  rw [hkr, hc0, hc1, ha, hq, hmain2, H2, H3, H4, H5] at cr
  rw [hks, hs0, hs1, hf, hz, H6, H7, H8] at cs
  rw [hko, hz] at co
  exact ⟨b1, b2, t2, ⟨_, cd⟩, ⟨_, cr⟩, ⟨_, cs⟩, ⟨_, co⟩, H9⟩

#assert_std_axioms tri_entryProg

end PanZk.Zkvm.TransparentMachine
