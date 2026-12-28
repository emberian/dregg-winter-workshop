-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPosition

/-! The posted-message parse in region 25. Keep byte offsets in the
same word arithmetic as the implementation, including the domain prefix. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

def postedIx (mem : Heap) (msg n : Word) : Word :=
  wordAtSpec mem msg ((n <<< 2) + 5#64) >>> 32

def postedLenByte (mem : Heap) (msg n nacc j : Word) : Word :=
  byteAtSpec mem msg (indicesAtSpec n + nacc + j)

structure Posted (mem : Heap) (msg bytes n programAt nacc len dataAt : Word) : Prop where
  bytesLt : bytes.toNat < 2^16
  domain : (mem msg).1 = (literalWords "SSQPLD01").2.getD 0 0#64
  signer : (mem msg).2 &&& 0xffff#64 = 1#64
  count : n = keyCount mem msg
  lower : 1 < n.toNat
  upper : n.toNat < 128
  readonly : (((mem msg).2 >>> 16) &&& 255#64).toNat < n.toNat
  lifetime : let life := keyAtSpec mem msg n
    [life.a, life.b, life.c] = (heapWords mem 4#64 2).drop 1
  single : postedIx mem msg n &&& 255#64 = 1#64
  program : programAt = (postedIx mem msg n >>> 8) &&& 255#64
  accounts : nacc = (postedIx mem msg n >>> 16) &&& 255#64
  indexLt : programAt.toNat < n.toNat
  placesLt : nacc.toNat < 128
  length : let b := postedLenByte mem msg n nacc
    let long := 128 ≤ (b 0#64).toNat
    (long → b 1#64 ≠ 0#64 ∧ (b 1#64).toNat < 128) ∧
      len = (if long then (b 0#64 &&& 127#64) ^^^ (b 1#64 <<< 7) else b 0#64) ∧
      dataAt = (if long then indicesAtSpec n + nacc + 2#64 else indicesAtSpec n + nacc + 1#64)
  exactEnd : dataAt + len = bytes + 8#64

namespace Run

def parseM (msg bytes one : Wire) : SemM (Wire × Wire × Wire × Wire × Wire × Wire × Wire) := do
  requireLtW bytes (← k (2^16))
  let (domain, head) ← consReadW msg.toConsPtr
  requireEqW domain (idx (← literal "SSQPLD01").2 0)
  requireEqW (← andW head (← k 0xffff)) one
  let ro ← andW (← shrW head 16) (← k 255)
  let n ← andW (← shrW head 24) (← k 255)
  requireLtW one n
  requireLtW n (← k 128)
  requireLtW ro n
  let life ← keyAt msg n
  let chainName ← cellsM (← k 4) 2
  sameL [life.a, life.b, life.c] (chainName.drop 1)
  let at_ ← indicesAt n
  let ix ← shrW (← wordAt msg (← atCell (← shlW n 2) 5)) 32
  requireEqW (← andW ix (← k 255)) one
  let programAt ← andW (← shrW ix 8) (← k 255)
  let nacc ← andW (← shrW ix 16) (← k 255)
  requireLtW programAt n
  requireLtW nacc (← k 128)
  let lenAt ← at_ +w nacc
  let len0 ← byteAt msg lenAt
  let len1 ← byteAt msg (← atCell lenAt 1)
  let long ← (← k 128) <=w len0
  impliesM long (← (← neZeroW len1) &&w (← len1 <w (← k 128)))
  let len ← muxW long (← (← andW len0 (← k 127)) ^w (← shlW len1 7)) len0
  let dataAt ← muxW long (← atCell lenAt 2) (← atCell lenAt 1)
  requireEqW (← dataAt +w len) (← atCell bytes 8)
  return (ro, at_, n, programAt, nacc, len, dataAt)

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {j : Nat} {es : ESt}

set_option maxHeartbeats 1300000 in
theorem parse_bwp {msg bytes one : Wire} (hm : msg.id < j) (hb : bytes.id < j)
    (ho : one.id < j) (vo : V one.id = 1#64) :
    SemBWP mem sponge C V g true j es (parseM msg bytes one)
      (fun r k _ => j ≤ k ∧ r.1.id < k ∧ r.2.1.id < k ∧
        V r.1.id = (((mem (V msg.id)).2 >>> 16) &&& 255#64) ∧
        V r.2.1.id = indicesAtSpec (V r.2.2.1.id) ∧ r.2.2.1.id < k ∧ r.2.2.2.1.id < k ∧ r.2.2.2.2.1.id < k ∧
        r.2.2.2.2.2.1.id < k ∧ r.2.2.2.2.2.2.id < k ∧
        Posted mem (V msg.id) (V bytes.id) (V r.2.2.1.id) (V r.2.2.2.1.id) (V r.2.2.2.2.1.id)
          (V r.2.2.2.2.2.1.id) (V r.2.2.2.2.2.2.id)) := by
  unfold parseM indicesAt atCell k
  bstep limit vl
  bstep sizeTest size
  rw [vl] at size
  refine (bwp_consReadW (p := msg.toConsPtr) (by wlt)).step ?_
  intro ⟨domain, head⟩ _ _ _ ⟨_, bd, bh, read, _⟩
  obtain ⟨vd, vh⟩ := read rfl
  dsimp only [W.toConsPtr] at bd bh vd vh ⊢
  refine (bwp_literal "SSQPLD01").step ?_
  intro label _ _ _ ⟨_, bLabel, _, vLabel⟩
  have lit := idx_lt bLabel (by omega) 0
  have lLabel : 0 < label.2.length := by
    have l := congrArg List.length vLabel
    rw [vs, List.length_map] at l
    rw [l]; decide
  bstep domainTest tag
  rw [vd, idx_v (V := V) label.2 lLabel, vLabel] at tag
  bstep mask vm
  bstep flags vf
  bstep signerTest signer
  rw [vf, vm, vo, vh] at signer
  bstep sh16 v16
  bstep mask8 v8
  bstep ro vro
  bstep sh24 v24
  bstep mask8' v8'
  bstep n vn
  bstep lowerTest lower
  bstep bound vbound
  bstep upperTest upper
  bstep roTest readonly
  rw [vo] at lower
  rw [vbound] at upper
  rw [vro, v16, vh, v8] at readonly
  rw [v24, vh, v8'] at vn
  refine (bwp_keyAt rfl (by wlt) (by wlt)).step ?_
  intro life _ _ _ ⟨_, blife, vlife⟩
  bstep four vfour
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro chainName _ _ _ ⟨_, bName, lName, vName⟩
  refine (bwp_sameL_eq rfl (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le blife.a (by omega)
    · exact Nat.lt_of_lt_of_le blife.b (by omega)
    · exact Nat.lt_of_lt_of_le blife.c (by omega)) (drop_lt bName 1) (by simp [lName])).step ?_
  intro _ _ _ _ ⟨_, lifetime⟩
  rw [show vs V (chainName.drop 1) = (vs V chainName).drop 1 by simp [vs], vName, vfour] at lifetime
  have lifeEq := congrArg (fun d : Dg => [d.a,d.b,d.c]) vlife.symm
  have lifeOk := lifeEq.trans lifetime
  rw [sem_bind_assoc]
  bstep span vspan
  bstep at_ vat
  rw [vspan] at vat
  bstep words vwords
  bstep pos vpos
  bfrag bwp_wordAt rfl (by wlt) (by wlt) with word vw
  bstep ix vix
  rw [vw, vpos, vwords] at vix
  bstep maskIx vmix
  bstep count vcount
  bstep singleTest single
  rw [vcount, vmix, vo, vix] at single
  bstep p8 vp8
  bstep pm vpm
  bstep prog vprog
  rw [vp8, vpm, vix] at vprog
  bstep p16 vp16
  bstep am vam
  bstep acc vacc
  rw [vp16, vam, vix] at vacc
  bstep indexTest indexLt
  bstep maxAcc vmax
  bstep accTest placesLt
  rw [vmax] at placesLt
  bstep lenAt vlenAt
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with lo vlo
  bstep nxt vnext
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with hi vhi
  bstep minLong vmin
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro long _ _ _ ⟨_, _, _, vlong⟩
  bstep nonzero vnz
  bstep top vtop
  bstep small vsmall
  bstep both vboth
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, valid⟩
  bstep seven v7
  bstep low vlow
  bstep high vhigh
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro full _ _ _ ⟨_, _, _, vfull⟩
  bstep len vlen
  bstep after2 v2
  bstep after1 v1
  bstep dataAt vdata
  bstep last vlast
  bstep end_ vend
  bstep exactTest exactEnd
  rw [vlast, vend] at exactEnd
  have lowEq : V lo.id = postedLenByte mem (V msg.id) (V n.id) (V acc.id) 0#64 := by
    rw [vlo, vlenAt, vat, postedLenByte, BitVec.add_zero]; rfl
  have highEq : V hi.id = postedLenByte mem (V msg.id) (V n.id) (V acc.id) 1#64 := by
    rw [vhi, vnext, vlenAt, vat]; rfl
  simp only [vlong, vmin, lowEq, vboth, BitVec.getLsbD_and, vnz, vsmall, vtop, highEq,
    maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq] at valid
  simp only [vlong, vmin, vfull, vlow, vhigh, v7, lowEq, highEq, maskOf_getLsbD_zero,
    decide_eq_true_eq] at vlen
  simp only [vlong, vmin, lowEq, v2, v1, vlenAt, vat, maskOf_getLsbD_zero, decide_eq_true_eq] at vdata
  refine .pure fun _ _ _ => ⟨by omega, by wlt, by wlt,
    by rw [vro, v16, vh, v8]; rfl, vat, by wlt, by wlt, by wlt, by wlt, by wlt,
    size, tag, signer, vn, lower, upper, readonly, lifeOk, single, vprog, vacc,
    indexLt, placesLt, ⟨valid, vlen, vdata⟩, exactEnd⟩

end Run

#assert_std_axioms Run.parse_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
