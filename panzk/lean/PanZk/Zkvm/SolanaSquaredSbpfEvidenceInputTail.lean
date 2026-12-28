-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTailSpec
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

private def blend (acc w i t : Word) : Word := acc ^^^ (w &&& maskOf (decide (i = t)))

private theorem blend_key (key : Dg) (i : Word) :
    blend (blend (blend (blend 0#64 key.a i 0#64) key.b i 1#64) key.c i 2#64) key.d i 3#64 =
      keyPart key i := by
  by_cases h0 : i = 0#64
  · subst i; simp [blend, keyPart, maskOf]; exact BitVec.and_allOnes
  by_cases h1 : i = 1#64
  · subst i; simp [blend, keyPart, maskOf]; exact BitVec.and_allOnes
  by_cases h2 : i = 2#64
  · subst i; simp [blend, keyPart, maskOf]; exact BitVec.and_allOnes
  by_cases h3 : i = 3#64
  · subst i; simp [blend, keyPart, maskOf]; exact BitVec.and_allOnes
  simp [blend, keyPart, maskOf, h0, h1, h2, h3]

private theorem blend_prev (key : Dg) (i : Word) :
    blend (blend (blend (blend 0#64 key.a i 1#64) key.b i 2#64) key.c i 3#64) key.d i 4#64 =
      keyPart key (i - 1#64) := by
  rw [← blend_key]
  have shift (n : Word) : (i - 1#64 = n) = (i = n + 1#64) := by
    apply propext
    constructor
    · intro e; rw [← e, BitVec.sub_add_cancel]
    · intro e; rw [e, BitVec.add_sub_cancel]
  simp only [blend, shift]
  rfl

private theorem tail_step {j msg : Word} {cs : List Word} {ret : Word}
    (h : (mem (cs.getD 0 0#64 + j)).1 =
      tailWord mem msg (cs.getD 1 0#64) (cs.getD 2 0#64) (dgAt cs 3) j)
    (next : if ((j + 1#64) <<< 3).toNat < (cs.getD 2 0#64 + 32#64).toNat then
      TailOk mem (j + 1#64) msg cs ret else ret = 0#64) :
    TailOk mem j msg cs ret := by
  refine ⟨by split at next; exact next.1; exact next, ?_⟩
  intro len k hk hk'
  rcases Nat.eq_or_lt_of_le hk with e | lt
  · rw [← BitVec.eq_of_toNat_eq e]
    exact h
  have test : ((j + 1#64) <<< 3).toNat < (cs.getD 2 0#64 + 32#64).toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left test] at next
  exact next.2 len k (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hk'

private def blendW (acc w nth : Wire) (i : Nat) : SemM Wire := do
  acc ^w (← andW w ⟨(← nth === (← k i)).id⟩)

private theorem blend_bwp {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {acc w nth : Wire} {i : Nat} (ha : acc.id < n) (hw : w.id < n) (hn : nth.id < n) :
    SemBWP mem sponge CallOk V g true n es (blendW acc w nth i)
      (fun o m _ => n ≤ m ∧ o.id < m ∧
        V o.id = blend (V acc.id) (V w.id) (V nth.id) (BitVec.ofNat 64 i)) := by
  unfold blendW k
  bstep t ht
  bstep eq heq
  bstep part hpart
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).weaken ?_
  intro a _ _ _ ⟨_, lt, _, val⟩
  refine ⟨by omega, lt, ?_⟩
  rw [val, hpart, heq, ht]
  rfl

private def tailData (j msg at_ len : Wire) : SemM Wire := do
  let from_ ← shlW j 3
  let _left ← len -w from_
  let has ← from_ <w len
  let whole ← (← atCell from_ 8) <=w len
  let mask ← (← byteShl (← k 1) len) -w (← k 1)
  let x ← eightAt msg (← at_ +w from_)
  let data ← andW (← muxW whole x (← andW x mask)) ⟨has.id⟩
  pure data

private def tailDataSpec (mem : Heap) (j msg dataAt len : Word) :=
  let off := j <<< 3
  let x := eightAtSpec mem msg (dataAt + off)
  if off.toNat < len.toNat then
    if (off + 8#64).toNat ≤ len.toNat then x else x &&& (byteShlSpec 1#64 len - 1#64)
    else 0#64

set_option maxHeartbeats 800000 in
private theorem tailData_bwp {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {j msg at_ len : Wire} (hj : j.id < n) (hm : msg.id < n) (ha : at_.id < n) (hl : len.id < n) :
    SemBWP mem sponge CallOk V g true n es (tailData j msg at_ len)
      (fun o m _ => n ≤ m ∧ o.id < m ∧
        V o.id = tailDataSpec mem (V j.id) (V msg.id) (V at_.id) (V len.id)) := by
  unfold tailData atCell k
  bstep off hoff
  bstep left _hleft
  bstep has hhas
  bstep end8 hend
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro whole _ _ _ ⟨_, _, _, hwhole⟩
  bstep one hone
  bfrag bwp_byteShl (by wlt) (by wlt) with pow hpow
  bstep one' hone'
  bstep mask hmask
  bstep start hstart
  bfrag bwp_eightAt rfl (by wlt) (by wlt) with x hx
  bstep cut hcut
  bstep part hpart
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro data _ _ _ ⟨_, bound, _, hdata⟩
  refine ⟨by omega, bound, ?_⟩
  simp only [hdata, hpart, hwhole, maskOf_getLsbD_zero, decide_eq_true_eq, hend, hcut,
    hmask, hpow, hone, hone', hx, hstart, hhas, hoff, tailDataSpec]
  rw [BitVec.and_comm, maskOf_and_val]
  simp only [decide_eq_true_eq]
  <;> rfl

private def tailPair (j len z : Wire) (key : DW) : SemM (Wire × Wire) := do
  let nth ← j -w (← shrW len 3)
  let a ← blendW z key.a nth 0
  let a' ← blendW z key.a nth 1
  let b ← blendW a key.b nth 1
  let b' ← blendW a' key.b nth 2
  let c ← blendW b key.c nth 2
  let c' ← blendW b' key.c nth 3
  let now ← blendW c key.d nth 3
  let before ← blendW c' key.d nth 4
  let up ← byteShl now len
  let over ← byteShr (← shrW before 8) (← notW len)
  return (up, over)

set_option maxHeartbeats 800000 in
private theorem tailPair_bwp {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {j len z : Wire} {key : DW} (hj : j.id < n) (hl : len.id < n) (bz : z.id < n)
    (bk : key.Lt n) (hz : V z.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (tailPair j len z key)
      (fun o m _ => n ≤ m ∧ o.1.id < m ∧ o.2.id < m ∧
        let nth := V j.id - (V len.id >>> 3)
        V o.1.id = byteShlSpec (keyPart (key.v V) nth) (V len.id) ∧
        V o.2.id = byteShrSpec (keyPart (key.v V) (nth - 1#64) >>> 8) (~~~V len.id)) := by
  obtain ⟨_, _, _, _⟩ := bk
  unfold tailPair
  bstep full hfull
  bstep nth hnth
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with a ha
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with a' ha'
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with b hb
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with b' hb'
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with c hc
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with c' hc'
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with d hd
  bfrag blend_bwp (by wlt) (by wlt) (by wlt) with d' hd'
  bfrag bwp_byteShl (by wlt) (by wlt) with up hup
  bstep high hhigh
  bstep inv hinv
  bfrag bwp_byteShr (by wlt) (by wlt) with over hover
  refine .pure fun _ _ _ => ⟨by omega, by wlt, by wlt, ?_⟩
  have now : V d.id = keyPart (key.v V) (V nth.id) := by
    rw [hd, hc, hb, ha, hz, ← blend_key]
    <;> rfl
  have before : V d'.id = keyPart (key.v V) (V nth.id - 1#64) := by
    rw [hd', hc', hb', ha', hz, ← blend_prev]
    <;> rfl
  dsimp only
  rw [hup, hover, hhigh, hinv, now, before, hnth, hfull]
  exact ⟨rfl,rfl⟩

private def tailExpanded : SemM Wire := do
  let j ← arg0W
  let msg ← arg1W
  let out ← carryInW 0
  let at_ ← carryInW 1
  let len ← carryInW 2
  let key := dwAt 5
  let z ← k 0
  let data ← tailData j msg at_ len
  let (up, over) ← tailPair j len z key
  let (word, _) ← consReadW (← out +w j).toConsPtr
  requireEqW word (← data ^w (← up ^w over))
  let j' ← atCell j 1
  sem_if (← (← shlW j' 3) <w (← atCell len 32)) then
    callNextW (← k 35) j' msg ([out, at_, len] ++ key.wires)
  else
    pure z

private theorem tail_eq : tail = tailExpanded := by
  simp only [tail, tailExpanded, tailData, tailPair, blendW, DW.wires, List.zipIdx_cons,
    List.zipIdx_nil, List.forIn_cons, List.forIn_nil, sem_bind_assoc, sem_pure_bind]
  <;> rfl

set_option maxHeartbeats 800000 in
theorem tail_bwp (ih : Provides CallOk 35 7 (TailOk mem)) :
    RegionBWP mem sponge CallOk 7 tail (TailOk mem) := by
  intro V es j msg cs len hj hm hv
  have hout : V 2 = cs.getD 0 0#64 := hv 0 (by decide)
  have hat : V 3 = cs.getD 1 0#64 := hv 1 (by decide)
  have hlen : V 4 = cs.getD 2 0#64 := hv 2 (by decide)
  have hk : (dwAt 5).v V = dgAt cs 3 :=
    Dg.ext (hv 3 (by decide)) (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide))
  rw [tail_eq]
  simp only [tailExpanded, arg0W, arg1W, carryInW, k, atCell, sem_pure_bind]
  bstep z hz
  bfrag tailData_bwp (by wlt) (by wlt) (by wlt) (by wlt) with data hdata
  refine (tailPair_bwp (by wlt) (by wlt) (by wlt) (by dlt) hz).step ?_
  intro pair _ _ _ ⟨_, _, _, hup, hover⟩
  try dsimp only
  bstep ptr hptr
  bstep cell hcell
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro both _ _ _ ⟨_, _, _, hboth⟩
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro result _ _ _ ⟨_, _, _, hres⟩
  bstep ck heq
  bstep next hnext
  bstep fromNext hn
  bstep last hlast
  bstep more hmore
  bstep rid hrid
  have checked : (mem (cs.getD 0 0#64 + j)).1 =
      tailWord mem msg (cs.getD 1 0#64) (cs.getD 2 0#64) (dgAt cs 3) j := by
    dsimp only [W.toConsPtr] at hcell
    rw [hcell.1, hptr, hres, hboth, hup, hover, hdata, hk, hj, hm, hout, hat, hlen] at heq
    exact heq
  refine (bwp_inputNext (stop := fun v => v = 0#64) ih (by wlt) (by wlt) (by wlt) (by wlt)
    ?_ hrid rfl ?_).weaken ?_
  · intro w hw
    simp [DW.wires] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  · intro _ _ _ _
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by wlt, fun _ => hz⟩
  · intro ret _ _ _ h
    have car : [V 2, V 3, V 4, V 5, V 6, V 7, V 8] = cs := by
      have e : ∀ l : List Word, l.length = 7 →
          [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64,
            l.getD 4 0#64, l.getD 5 0#64, l.getD 6 0#64] = l := by
        rintro (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩) h <;>
          first | rfl | simp at h
      rw [hout, hat, hlen, show V 5 = _ from hv 3 (by decide), show V 6 = _ from hv 4 (by decide),
        show V 7 = _ from hv 5 (by decide), show V 8 = _ from hv 6 (by decide)]
      exact e _ len
    apply tail_step checked
    change (if (V more.id).getLsbD 0 then TailOk mem (V next.id) (V 1)
      [V 2,V 3,V 4,V 5,V 6,V 7,V 8] (V ret.id) else V ret.id = 0#64) at h
    rw [car] at h
    simp only [hmore, maskOf_getLsbD_zero, decide_eq_true_eq, hn, hlast, hnext, hj, hm, hlen] at h
    exact h

theorem provides_tail :
    Provides (BookSem sbpfEvidenceBook mem sponge) 35 7 (TailOk mem) :=
  provides_of_bwp (name := "tail") (prog := tail)
    (by change tailSrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => tail_bwp ih

#assert_std_axioms tail_bwp provides_tail

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
