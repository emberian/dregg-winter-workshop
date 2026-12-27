-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDescriptor

/-! Zero epoch, accumulator and fresh-bound payloads. Writes past the last zero limb do not enter the transcript. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


open Dreggference.Evm.P3OrdinaryRun (rd_split rd_congr)
variable {F G : Mem} {k i n : Nat} {s : FsTranscript} {cd : Bytes}

def setArgs (t : Nat) (len : EvmStmt) := [setVar 32 (pushNat t),setVar 33 len,.callFn 6]

theorem simple_op (e : Env) (hr : 6 < e.rank) {t : Nat} (ht : t < 256) (p : Bytes)
    (len : p.length = n) (small : 55+n < 2^256)
    (state : PreparedState cd k s F) (part : Part F p G) :
    From e G (PreparedState cd k (s.absorb (UInt8.ofNat t) p))
      (seqList (setArgs t (pushNat n))) := by
  refine hoare_weaken (fun _ h => h) (imply fun _ h => state.after h) (fun _ h => h)
    (absorb_op e hr t ht p _ part.1 state.2 (by rw [len]; exact small) part.2 ?_)
  rw [prun_pushNat,len,Nat.mod_eq_of_lt (by omega)]

def zerosOp (t n : Nat) := mstore (pushNat payload) (pushNat 0) :: setArgs t (pushNat n)

theorem zeros_run (e : Env) (hr : 6 < e.rank) (s : FsTranscript) (k t n : Nat)
    (ht : t < 256) (hn : n ≤ 32) :
    Exec e (PreparedState e.ctx.calldata k s)
      (PreparedState e.ctx.calldata k (s.absorb (UInt8.ofNat t) (leBytes n 0)))
      (seqList (zerosOp t n)) := by
  apply C80.start
  intro f p
  let G := store f payload 0
  have len : (leBytes n 0).length = n := by simp [leBytes]
  refine hoare_seq (exactStep (G := G) rfl) (simple_op e hr ht _ len (by omega) p ?_)
  refine ⟨(SamePayload.refl _).write _ (by unfold payload; omega),?_⟩
  rw [len,write_take _ _ _ _ hn, show word 0 = List.replicate 32 0 by decide]
  apply List.ext_getElem
  · simp [leBytes, Nat.min_eq_left hn]
  · intro i hi hj
    rw [List.getElem_take,List.getElem_replicate]
    simp [leBytes]

def Zeros (cd : Bytes) (k : Nat) (s : FsTranscript) (F : Mem) :=
  PreparedState cd k s F ∧ reg F 22 = pkfVr cd k * 49 ∧ reg F 23 ≤ reg F 22 + 31 ∧
  ∀ j, j < reg F 23 → F (payload+j) = 0

def zeroLoop := whileDo (eLt (getVar 23) (getVar 22)) (seqList [
  mstore (eAdd (pushNat payload) (getVar 23)) (pushNat 0),
  setVar 23 (eAdd (getVar 23) (pushNat 32))])

theorem zero_step (e : Env) (hv : pkfVr cd k ≤ 20) (h : Zeros cd k s F)
    (lt : reg F 23 < reg F 22) :
    From e F (Zeros cd k s) (seqList [
      mstore (eAdd (pushNat payload) (getVar 23)) (pushNat 0),
      setVar 23 (eAdd (getVar 23) (pushNat 32))]) := by
  obtain ⟨p,h22,_,z⟩ := h
  let a := payload+reg F 23
  let G := store F a 0
  let H := put G 23 (reg F 23+32)
  have frame : SamePayload F G := (SamePayload.refl _).write _ (by unfold a payload; omega)
  have ready : PreparedState cd k s G :=
    ⟨(base_frame frame.keep).sections p.1,frame.state p.2⟩
  have r23 : reg H 23 = reg F 23+32 := same _ _ (by omega)
  have r22 : reg H 22 = pkfVr cd k * 49 :=
    (other _ _ (by decide)).trans ((frame.low _ (by decide)).trans h22)
  refine hoare_seq (exactStep (G := G) ?_) ?_
  · have eq : a = wadd payload (reg F 23) := (wadd_small (by unfold payload memFsScratch; omega)).symm
    unfold G store
    rw [eq]; rfl
  refine doneWith (assign e G (by decide) (reg F 23+32) ?_) ?_
  · have eq : reg F 23+32 = wadd (reg G 23) 32 := by
      rw [frame.low _ (by decide),wadd_small (by omega)]
    rw [eq]; rfl
  · change Zeros cd k s H
    refine ⟨ready.put _ (by decide),r22,by omega,?_⟩
    intro j hj
    unfold H put
    rw [upd_apart _ _ _ (.inr (by rw [word_length]; unfold payload memFsScratch; omega))]
    by_cases lo : j < reg F 23
    · unfold G store
      rw [upd_apart _ _ _ (.inl (by unfold a; omega)),z _ lo]
    · unfold G store upd
      rw [ite_eq_left (by rw [word_length]; unfold a; omega),show word 0 = List.replicate 32 0 by decide]
      simp only [List.getD,List.getElem?_replicate]
      split <;> rfl

def zeroR := [
  setVar 22 (eMul (getVar 6) (pushNat 49)),setVar 23 (pushNat 0),zeroLoop] ++ setArgs 6 (getVar 22)

theorem zeros_start (p : PreparedState cd k s F) (hv : pkfVr cd k ≤ 20) :
    Zeros cd k s (put (put F 22 (pkfVr cd k * 49)) 23 0) := by
  have a := p.put (i := 22) (pkfVr cd k * 49) (by decide)
  refine ⟨a.put _ (by decide),(other _ _ (by decide)).trans (same _ _ (by omega)),?_,?_⟩ <;>
    rw [same _ _ (by decide)] <;> first | omega | (intro _ h; omega)

theorem zero_r_run (e : Env) (hr : 6 < e.rank) (s : FsTranscript) (k : Nat)
    (hv : pkfVr e.ctx.calldata k ≤ 20) :
    Exec e (PreparedState e.ctx.calldata k s) (PreparedState e.ctx.calldata k
      (s.absorb 6 (List.replicate (pkfVr e.ctx.calldata k * 49) 0))) (seqList zeroR) := by
  let n := pkfVr e.ctx.calldata k * 49
  let zs : Bytes := List.replicate n 0
  have len : zs.length = n := List.length_replicate
  have hn : n ≤ 980 := by unfold n; omega
  apply C80.start
  intro f p
  let g := put f 22 n
  have init := zeros_start p hv
  unfold zeroR
  simp only [List.cons_append,List.nil_append]
  refine hoare_cons (assign e f (by decide) n ?_) ?_
  · have eq : n = wmul (reg f 6) 49 := by
      rw [p.1.1.1.2.2.2.2.1,wmul_small (by omega)]
    rw [eq]; rfl
  refine hoare_cons (assign e g (by decide) 0 rfl) ?_
  let Q := fun f => PreparedState e.ctx.calldata k s f ∧ reg f 22 = n ∧ rd f payload n = zs
  refine hoare_seq (enter init (Q := Q)
    (loop (fun f => wlt (reg f 23) (reg f 22)) (fun _ _ => rfl) ?_ ?_)) ?_
  · exact C80.start (fun _ h => zero_step e hv h.1 ((ite01_ne_zero _).mp h.2))
  · intro m h stop
    obtain ⟨state,x,_,z⟩ := h
    rw [wlt_eq,ite01_eq_zero] at stop
    refine ⟨state,x,?_⟩
    apply List.ext_getElem
    · rw [rd_length,len]
    · intro j hj _
      rw [rd_length] at hj
      simp only [rd,zs,List.getElem_map,List.getElem_range,List.getElem_replicate]
      exact z _ (by unfold n at hj; omega)
  · apply C80.start
    intro m ⟨state,x,data⟩
    refine hoare_weaken (fun _ h => h) (imply fun _ h => state.after h) (fun _ h => h)
      (absorb_op e hr 6 (by decide) zs _ (SamePayload.refl m) state.2 (by omega)
        (by rw [len];exact data) ?_)
    rw [len,← x,← other m (i := 32) 6 (by decide : 22 ≠ 32)]
    rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.zeros_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.zero_r_run
