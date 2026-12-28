-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys

/-! The advice picked by the program key and the exact position and tail
calls. The zero-account path starts its tail immediately after the count. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

structure Layout (mem : Heap) (sponge : SpongeRel)
    (p msg segs lastWords row later programAt nacc len dataAt : Word)
    (key : Dg) (image : List Word) (inputLen : Word) where
  address : key = keyAtSpec mem msg programAt
  notSystem : key ≠ Dg.zero
  notBridge : key ≠ bridgeIdSpec
  ptr : Word
  lookup : Called mem sponge 34 row later key.words ptr
  present : ptr ≠ 0#64
  selected : image = heapWords mem ptr 9
  firstSeg : heapWords mem segs 2 = [0#64, 1#64, 0#64, nacc]
  endPos : Word
  places : if nacc = 0#64 then endPos = 1#64 else
    Called mem sponge 32 0#64 p [1#64, segs + 2#64] endPos
  lastSeg : heapWords mem (segs + (nacc <<< 1) + 2#64) 2 =
    [endPos, BitVec.ofNat 64 (2^29), (((len + 39#64) >>> 3) + 1#64) ^^^ BitVec.ofNat 64 (2^32), lastWords]
  length : (mem lastWords).1 = len
  tail : ∃ r, Called mem sponge 35 0#64 msg ([lastWords + 1#64, dataAt, len] ++ key.words) r
  input : inputLen = (endPos <<< 3) + (len + 40#64)

namespace Run

def layoutM (p msg segs lastWords row later programAt nacc len dataAt z one : Wire) :
    SemM (DW × Words × Wire) := do
  let zero := zeroD z
  let key ← keyAt msg programAt
  apartM key zero
  apartM key (← bridgeId)
  let where_ ← callW (← k 34) row later key.wires
  requireW (← neZeroW where_)
  let image ← cellsM where_ 9
  -- Its input.
  sameL (← cellsM segs 2) [z, one, z, nacc]
  let some_ ← neZeroW nacc
  let end_ ← withGuard some_ (do callW (← k 32) z p [one, ← atCell segs 2])
  let end_ ← muxW some_ end_ one
  let lastSeg ← atCell (← segs +w (← shlW nacc 1)) 2
  let lastSize ← atCell (← shrW (← atCell len 39) 3) 1
  sameL (← cellsM lastSeg 2) [end_, ← k (2^29), ← lastSize ^w (← k (2^32)), lastWords]
  let (lenWord, _) ← consReadW lastWords.toConsPtr
  requireEqW lenWord len
  let _ ← callW (← k 35) z msg ([← atCell lastWords 1, dataAt, len] ++ key.wires)
  let inputLen ← (← shlW end_ 3) +w (← atCell len 40)
  return (key, image, inputLen)

set_option maxHeartbeats 900000 in
theorem layout_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {j : Nat} {es : ESt}
    (sub : ∀ c, C c → BoundedCall mem sponge c)
    {p msg segs lastWords row later programAt nacc len dataAt z one : Wire}
    (bp : p.id < j) (bm : msg.id < j) (bs : segs.id < j) (bw : lastWords.id < j)
    (br : row.id < j) (bd : later.id < j) (bi : programAt.id < j) (bn : nacc.id < j)
    (bl : len.id < j) (ba : dataAt.id < j) (bz : z.id < j) (bo : one.id < j)
    (vz : V z.id = 0#64) (vo : V one.id = 1#64) :
    SemBWP mem sponge C V g true j es
      (layoutM p msg segs lastWords row later programAt nacc len dataAt z one)
      (fun o j' _ => j ≤ j' ∧ o.1.Lt j' ∧ Below o.2.1 j' ∧ o.2.1.length = 18 ∧ o.2.2.id < j' ∧
        Nonempty (Layout mem sponge (V p.id) (V msg.id) (V segs.id) (V lastWords.id) (V row.id)
          (V later.id) (V programAt.id) (V nacc.id) (V len.id) (V dataAt.id)
          (o.1.v V) (vs V o.2.1) (V o.2.2.id))) := by
  unfold layoutM bridgeId k atCell
  have zero : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  have zlt : (zeroD z).Lt j := ⟨bz,bz,bz,bz⟩
  refine (bwp_keyAt rfl bm bi).step ?_
  intro key _ _ _ ⟨_, bk, vk⟩
  refine (apartM_bwp bk (zlt.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, system⟩
  have system := system rfl
  rw [zero] at system
  rw [sem_bind_assoc]
  simp only [sem_pure_bind]
  refine (bwp_literal "SolanaSquared bridge program v1.").step ?_
  intro lit _ _ _ ⟨_, bLit, _, vLit⟩
  have l : 4 ≤ lit.2.length := by
    have eq := congrArg List.length vLit
    rw [vs, List.length_map] at eq
    rw [eq]; decide
  refine (apartM_bwp (bk.mono (by omega)) (headD_lt' bLit l)).step ?_
  intro _ _ _ _ ⟨_, bridge⟩
  have bridge := bridge rfl
  rw [headD_v' l, vLit] at bridge
  bstep k34 v34
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (wires_lt (bk.mono (by omega)))).step ?_
  intro ptr _ _ _ ⟨_, bptr, query, _⟩
  have lookup := called_of_sub sub 34 4 _ (query rfl) rfl v34 rfl
  bstep nz vnz
  bstep check present
  rw [vnz, maskOf_getLsbD_zero, decide_eq_true_eq] at present
  refine (bwp_cellsM_val rfl 9 (by wlt)).step ?_
  intro image _ _ _ ⟨_, bimg, limg, vimg⟩
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro head _ _ _ ⟨_, bh, lh, vh⟩
  refine (bwp_sameL_eq rfl bh (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega) (by simp [lh])).step ?_
  intro _ _ _ _ ⟨_, first⟩
  rw [vh] at first
  have first : heapWords mem (V segs.id) 2 = [0#64,1#64,0#64,V nacc.id] := by
    simpa only [vs, List.map_cons, List.map_nil, vz, vo] using first
  bstep active vact
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep k32 v32
  bstep seg vseg
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)).weaken ?_
  intro pos _ _ _ ⟨_, _, position, _⟩
  bstep end_ vend
  have places : if V nacc.id = 0#64 then V end_.id = 1#64 else
      Called mem sponge 32 0#64 (V p.id) [1#64,V segs.id + 2#64] (V end_.id) := by
    split
    · rename_i eq
      simp [vend, vact, maskOf_getLsbD_zero, eq, vo]
    · rename_i ne
      have on : (V active.id).getLsbD 0 = true := by simp [vact, maskOf_getLsbD_zero, ne]
      rw [vend, on, ite_eq_left rfl]
      have h := called_of_sub sub 32 2 _ (position (by simp [on])) rfl v32 rfl
      simpa only [List.map_cons, List.map_nil, vo, vz, vseg] using h
  bstep twice vtwice
  bstep offset voff
  bstep last vlast
  bstep paddedLen vpad
  bstep span vspan
  bstep size vsize
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro tailSeg _ _ _ ⟨_, btail, ltail, vtail⟩
  bstep bound vbound
  bstep mask vmask
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro size' _ _ _ ⟨_, _, _, vsize'⟩
  refine (bwp_sameL_eq rfl (below_mono btail (by omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega) (by simp [ltail])).step ?_
  intro _ _ _ _ ⟨_, back⟩
  rw [vtail, vlast, voff, vtwice] at back
  simp only [vs, List.map_cons, List.map_nil, vbound, vsize', vmask, vsize, vspan, vpad] at back
  refine (bwp_consReadW (p := lastWords.toConsPtr) (by wlt)).step ?_
  intro ⟨lenWord, _⟩ _ _ _ ⟨_, bLen, _, got, _⟩
  dsimp only [W.toConsPtr] at bLen got ⊢
  bstep lenCheck lenOk
  rw [(got rfl).1] at lenOk
  bstep k35 v35
  bstep lastPtr vp
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · exact wires_lt (bk.mono (by omega)) _ hw)).step ?_
  intro r _ _ _ ⟨_, _, tailCall, _⟩
  have tail := called_of_sub sub 35 7 _ (tailCall rfl) rfl v35 rfl
  simp only [List.map_append, List.map_cons, List.map_nil, vz, vp] at tail
  bstep bytes vbytes
  bstep extra vex
  bstep lenIn vin
  rw [vbytes, vex] at vin
  exact .pure fun _ _ _ => ⟨by omega, bk.mono (by omega), below_mono bimg (by omega),
    limg, by wlt, ⟨⟨vk, system, bridge, V ptr.id, lookup, present, vimg,
      first, V end_.id, places, back, lenOk, ⟨_, tail⟩, vin⟩⟩⟩

end Run

#assert_std_axioms Run.layout_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
