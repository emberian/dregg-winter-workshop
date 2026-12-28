-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextBlock
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextDigest
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction

/-! Soundness of region 30 and its caller in the general sBPF evidence book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs vs_length below_carried vs_carried)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- In the active branch a call carries exactly the new state. The terminal
branch instead allocates two hash records and returns the pair of pointers. -/
private theorem textChoice_bwp (ht : Provides CallOk 30 28 (TextOk mem sponge))
    {more half inbox : W .mask} {rid p left one : Wire} {st : Words}
    (bm : more.id < n) (br : rid.id < n) (bp : p.id < n) (bl : left.id < n)
    (bo : one.id < n) (bh : half.id < n) (bi : inbox.id < n)
    (bs : Below st n) (ls : st.length = 25) (vr : V rid.id = 30#64) :
    SemBWP mem sponge CallOk V g true n es
      (ifW more
        (callNextW rid p left (st ++ [⟨half.id⟩, one, ⟨inbox.id⟩]))
        (do return (← consAllocW (← allocD (headD st)).fromHashPtr
          (← allocD (headD (st.drop 4))).fromHashPtr).fromConsPtr))
      (fun r _ _ =>
        ((V more.id).getLsbD 0 = true → TextOk mem sponge (V p.id) (V left.id)
          (vs V st ++ [V half.id, V one.id, V inbox.id]) (V r.id)) ∧
        ((V more.id).getLsbD 0 = false →
          recAt mem (mem (V r.id)).1 = headDgOf (vs V st) ∧
          recAt mem (mem (V r.id)).2 = headDgOf ((vs V st).drop 4))) := by
  refine (bwp_inputNext (stop := fun r =>
    recAt mem (mem r).1 = headDgOf (vs V st) ∧
    recAt mem (mem r).2 = headDgOf ((vs V st).drop 4))
    ht bm br bp bl ?_ vr (by simp [ls]) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact bs w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> wlt
  · intro g2 m e lt
    have ld : 4 ≤ (st.drop 4).length := by simp [ls]
    refine (allocD_bwp (headD_lt' (below_mono bs (by omega)) (by omega))).step ?_
    intro a _ _ _ ⟨_, ba, va⟩
    refine (allocD_bwp (headD_lt' (below_mono (drop_lt bs 4) (by omega)) ld)).step ?_
    intro b _ _ _ ⟨_, bb, vb⟩
    refine (bwp_consAllocW (by wlt) (by wlt)).step ?_
    intro pair _ _ _ ⟨_, bound, vp, _⟩
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun hm => ?_⟩
    have active : (!(V more.id).getLsbD 0) = true := by rw [hm]; rfl
    dsimp only [W.fromConsPtr]
    rw [vp active]
    dsimp only [W.fromHashPtr]
    rw [va active, vb active, headD_v' (V := V) (l := st) (by omega), headD_v' (V := V) ld]
    simp only [vs, List.map_drop, and_self]
  · intro r _ _ _ h
    constructor
    · intro hm
      rw [ite_eq_left hm] at h
      simpa only [vs, List.map_append, List.map_cons, List.map_nil] using h
    · intro hm
      rw [ite_eq_right (by rw [hm]; decide)] at h
      exact h

private theorem textFinish {p left half inbox ret : Word} {st out : List Word}
    (hout : out.length = 25)
    (x : List Word)
    (hx : x = textMix (textBlock (inbox.getLsbD 0) left.toNat
      (textWords mem p (half.getLsbD 0))) st)
    (vout : out = textPerm (inbox.getLsbD 0) x)
    (logged : (textPort (inbox.getLsbD 0) x).length = 25 ∧
      sponge (textPort (inbox.getLsbD 0) x ++ p12List (textPort (inbox.getLsbD 0) x)))
    (next : 136 ≤ left.toNat →
      TextOk mem sponge (p + 8#64 + (if half.getLsbD 0 then 1#64 else 0#64))
        (left - 136#64) (out ++ [~~~half, textOne left.toNat, inbox]) ret)
    (done : left.toNat < 136 →
      recAt mem (mem ret).1 = headDgOf out ∧ recAt mem (mem ret).2 = headDgOf (out.drop 4)) :
    TextResult sponge (textRun (inbox.getLsbD 0) (textWords mem p (half.getLsbD 0)) left.toNat st)
      (recAt mem (mem ret).1) (recAt mem (mem ret).2) := by
  rw [textRun]
  dsimp only
  rw [← hx, ← vout]
  split
  · rename_i h
    have ⟨a,b⟩ := done h
    refine ⟨a,b,fun s hs => ?_⟩
    obtain rfl := List.mem_singleton.mp hs
    exact logged
  · rename_i h
    have hlen : (left - 136#64).toNat = left.toNat - 136 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_of_not_lt h)]
      rfl
    have hone : textOne (left - 136#64).toNat = textOne left.toNat := by
      unfold textOne
      rw [hlen, show (left.toNat - 136) % 8 = left.toNat % 8 by omega]
    have rest := next (by omega) out (~~~half) inbox hout (by rw [hone])
    have hf : (~~~half).getLsbD 0 = !(half.getLsbD 0) := by
      rw [BitVec.getLsbD_not]; simp
    rw [hf, hlen, textWords_next] at rest
    refine ⟨rest.1, rest.2.1, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact logged
    · exact rest.2.2 s hs

set_option maxHeartbeats 500000 in
private theorem textBody_bwp (hp : MlDsaBook.IsPerm sponge)
    (ht : Provides CallOk 30 28 (TextOk mem sponge))
    (hone : V 28 = textOne (V 1).toNat) :
    SemBWP mem sponge CallOk V ⟨30⟩ true 31 es text
      (fun r _ _ => TextResult sponge
        (textRun ((V 29).getLsbD 0) (textWords mem (V 0) ((V 27).getLsbD 0))
          (V 1).toNat (vs V (MlDsaBook.carried 0 25)))
        (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2)) := by
  unfold text arg0W arg1W carryInW k atCell
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  bstep z vz
  bfrag bwp_padOf (by wlt) with suffix vsuf
  bstep pad vpad
  refine (bwp_cellsM_val rfl 9 (by wlt)).step ?_
  intro cells _ _ _ ⟨_, bc, lc, vc⟩
  refine (MlDsaBook.bwp_fromW (s := ⟨27⟩) (by wlt) cells 17 (Nat.le_refl _) bc (by omega)).step ?_
  intro words _ _ _ ⟨_, bw, lw, vw⟩
  rw [vsuf] at vpad
  refine (textPadded_bwp (V := V) (p := ⟨0⟩) (left := ⟨1⟩) (one := ⟨28⟩)
    (half := ⟨27⟩) (inbox := ⟨29⟩) (pad := pad) (cells := cells) (ws := words)
    (by wlt) (by wlt) (by wlt) hone vpad vc bw lw vw).step ?_
  intro ws _ _ _ ⟨bws, lws, vws⟩
  bstep rate vrate
  bstep last vlast
  bstep bit vbit
  bstep high vhigh
  refine (SemBWP.of_semWP (wp_xorW (idx_lt (below_mono bws (by omega)) (by omega) 16)
    (by omega))).step ?_
  intro top _ _ _ ⟨_, bt, _, vt⟩
  have block : vs V (ws.set 16 top) =
      textBlock ((V 29).getLsbD 0) (V 1).toNat (textWords mem (V 0) ((V 27).getLsbD 0)) := by
    have e : V top.id = (vs V ws).getD 16 0#64 ^^^
        (if (V 1).toNat < 136 then 0x8000000000000000#64 else 0#64) := by
      rw [vt, idx_v (V := V) (i := 16) ws (by omega), vhigh, vbit, vz, vlast, vrate,
        maskOf_getLsbD_zero]
      simp only [decide_eq_true_eq] <;> rfl
    rw [show vs V (ws.set 16 top) = (vs V ws).set 16 (V top.id) from List.map_set .., e, vws]
    rfl
  refine (textMix_bwp (st := MlDsaBook.carried 0 25) (set_lt ws top 16 (below_mono bws (by omega)) bt)
    (below_carried (by omega)) (by simp [lws]) (by simp [MlDsaBook.carried])).step ?_
  intro x _ _ _ ⟨bx, lx, vx⟩
  rw [block] at vx
  refine (textFirstHalf_bwp bx).step ?_
  intro y _ _ _ ⟨by_, ly, vy⟩
  refine (textPort_bwp (inbox := ⟨29⟩) (by wlt) (below_mono bx (by omega)) lx by_ ly vy).step ?_
  intro port _ _ _ ⟨bport, lport, vport⟩
  refine (bwp_permW_logged hp bport lport).step ?_
  intro st _ _ _ ⟨_, bs, ls, vst, logged⟩
  rw [vport, textPort_perm] at vst
  have logLength := (vs_length (V := V) port).trans lport
  rw [vport] at logLength logged
  bstep base vbase
  bstep u vu
  bstep offset voff
  bstep p' vp'
  bstep half' vh'
  bstep more vm
  bstep rid vrid
  bstep rate' vrate'
  bstep left' vl'
  refine (textChoice_bwp (half := half') (inbox := ⟨29⟩) (one := ⟨28⟩)
    (more := more) (rid := rid) (p := p') (left := left') ht
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (below_mono bs (by omega)) ls vrid).weaken ?_
  intro ret _ _ _ ⟨next, done⟩
  have em : (V more.id).getLsbD 0 = !decide ((V 1).toNat < 136) := by
    rw [vm, BitVec.getLsbD_not, vlast, maskOf_getLsbD_zero, vrate]
    rfl
  refine textFinish (p := V 0) (left := V 1) (half := V 27) (inbox := V 29) (ret := V ret.id)
    (st := vs V (MlDsaBook.carried 0 25)) ((vs_length (V := V) st).trans ls) (vs V x)
    vx vst ⟨logLength, logged⟩ ?_ ?_
  · intro h
    have hc := next (by rw [em, decide_eq_false (by omega)]; rfl)
    rw [vp', vbase, voff, vu, vz, vl', vrate', vh', hone] at hc
    exact hc
  · exact fun h => done (by rw [em, decide_eq_true h]; rfl)

private theorem ofTextCarry {p left : Word} {cs : List Word} {prog : SemM Wire}
    (body : ∀ (st : List Word) (half inbox : Word), st.length = 25 →
      cs = st ++ [half, textOne left.toNat, inbox] →
      SemBWP mem sponge CallOk V g true n es prog
        (fun r _ _ => TextResult sponge
          (textRun (inbox.getLsbD 0) (textWords mem p (half.getLsbD 0)) left.toNat st)
          (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2))) :
    SemBWP mem sponge CallOk V g true n es prog (fun r _ _ => TextOk mem sponge p left cs (V r.id)) :=
  ⟨fun len lt bit ag ok log st half inbox ls carry =>
    (body st half inbox ls carry).hold len lt bit ag ok log⟩

/-- The induction hypothesis is used only on the logged continuation of
a full block. Zero bytes, including after an exact multiple, end here. -/
theorem text_bwp (hp : MlDsaBook.IsPerm sponge)
    (ht : Provides CallOk 30 28 (TextOk mem sponge)) :
    RegionBWP mem sponge CallOk 28 text (TextOk mem sponge) := by
  intro V es p left cs _ h0 h1 hvc
  refine ofTextCarry ?_
  intro st half inbox ls carry
  have c : ∀ i < 28, V (2 + i) = (st ++ [half, textOne left.toNat, inbox]).getD i 0#64 := by
    rw [← carry]
    exact hvc
  have ehalf : V 27 = half := by
    rw [show 27 = 2 + 25 from rfl, c 25 (by decide), MlDsaBook.getD_append_r (by omega), ls]
    rfl
  have eone : V 28 = textOne (V 1).toNat := by
    rw [show 28 = 2 + 26 from rfl, c 26 (by decide), MlDsaBook.getD_append_r (by omega), ls, h1]
    rfl
  have einbox : V 29 = inbox := by
    rw [show 29 = 2 + 27 from rfl, c 27 (by decide), MlDsaBook.getD_append_r (by omega), ls]
    rfl
  have est : vs V (MlDsaBook.carried 0 25) = st := by
    refine List.ext_getElem (by simp [vs_length, MlDsaBook.carried, ls]) ?_
    intro i hi hj
    have hi25 : i < 25 := by omega
    have h := vs_carried (V := V) (i := 0) (m := 25) (j := i) hi25
    rw [c i (by omega), MlDsaBook.getD_append_l hj] at h
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using h
  refine (textBody_bwp hp ht eone).weaken ?_
  intro r _ _ _ result
  rw [h0, h1, ehalf, einbox, est] at result
  exact result

theorem text_provides (hp : MlDsaBook.IsPerm sponge) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 30 28 (TextOk mem sponge) :=
  provides_of_bwp (name := "text") (prog := text)
    (by change textSrc ∈ outerSrcs; simp [outerSrcs]) (fun _ ih => text_bwp hp ih)

/-- On the emitted book the caller needs only the given permutation
specification. The call to region 30 and its continuations are justified
by their own successful derivations. -/
theorem bwp_digestOf_book (hp : MlDsaBook.IsPerm sponge)
    {inbox : W .mask} {p len : Wire} (hi : inbox.id < n) (bp : p.id < n) (bl : len.id < n) :
    SemBWP mem sponge (BookSem sbpfEvidenceBook mem sponge) V g true n es (digestOf inbox p len)
      (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ o.2.Lt n' ∧
        DigestOk mem sponge (V inbox.id) (V p.id) (V len.id) (o.1.v V) (o.2.v V)) :=
  bwp_digestOf (inbox := inbox) (p := p) (len := len) hp (text_provides hp) rfl hi bp bl

#assert_std_axioms text_bwp text_provides bwp_digestOf_book

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
