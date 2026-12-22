-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordRun

/-! The compiled receipt reaches the TT masks with every fresh coordinate and every reference cosine row available. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def freshVec (cd : Bytes) (k : Nat) := tab 256 (freshLimb cd k)

structure Mapped (cd : Bytes) (k : Nat) (F : Mem) : Prop where
  ready : ReadyTerminal cd k F
  crt : CoordTables F
  us : Coordinates false (freshVec cd k) F
  cos : CosTable (replay cd k) F

def ttTail := skipN 2 crtTail
theorem crt_decomp : crtTail = seqList [.callFn 13,.callFn 14,ttTail] := rfl

variable {F G H : Mem} {cd : Bytes} {k : Nat}

theorem ReadyTerminal.move (hh : HeaderOk cd k) (p : ReadyTerminal cd k F)
    (keep : ∀ i, i ≤ 21 ∨ 178 ≤ i ∧ i < 538 → reg G i = reg F i) :
    ReadyTerminal cd k G := by
  obtain ⟨w,g,st,s⟩ := p
  have sz : st.2.2.size ≤ 20 := by rw [s.size];exact hh.1.2.2.1.2.2.2.2.2.1
  refine ⟨w,g,st,s.move ⟨fun i h => keep _ (.inl (by omega)),?_⟩ (fun i h => keep i (.inl h))⟩
  intro i l u _
  unfold pointAddr rBase at u
  unfold lam at l
  exact keep i (by omega)

theorem Ring.front (r : Ring cd k 256 F) (t : PreparedTables F G) :
    Front (freshVec cd k) G := by
  intro i hi
  rw [t.kept _ (.inr (by unfold ringSlot powBase;omega)),freshVec,tab_get _ _ _ hi,
    reg,show 32*(ringSlot+i) = ringAddr i by unfold ringSlot ringAddr ringBase;omega]
  exact (r _ hi).1

theorem map_finish (hh : HeaderOk cd k) (p : ReadyTerminal cd k F)
    (t : PreparedTables F G) (u : Transformed G false (freshVec cd k) H) : Mapped cd k H := by
  refine ⟨p.move hh ?_,u.1.tables ⟨t.pow,t.tw,t.scale⟩,u.2,?_⟩
  · intro i h
    exact (u.1 _ (by simp only [coordBase,Bool.false_eq_true,ite_false];omega)).trans
      (t.kept _ (by unfold powBase;omega))
  · intro j hj
    rw [show memCosSin+32*j = 32*(cosBase+j) by unfold memCosSin cosBase;omega]
    exact (u.1 (cosBase+j) (.inr (.inr (.inr (by unfold powBase cosBase;omega))))).trans
      (t.cos j hj)

theorem crt_run (e : Env) (hrank : 14 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (Precompute e.ctx.calldata k) (Mapped e.ctx.calldata k)
      (seqList [.callFn 13,.callFn 14]) := by
  apply C80.start
  rintro F ⟨s,r⟩
  refine hoare_cons (init_call e (by omega) F) ?_
  apply C80.start
  intro G t
  exact hoare_weaken (fun _ h => h) (imply fun _ u => map_finish hh s t u) (fun _ h => h)
    (ring_call e hrank (r.front t) ⟨t.pow,t.tw,t.scale⟩)

theorem after_crt {ctx : CallContext} {w : World}
    (tail : ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
      Triple (top ctx w) (Holds (top ctx w) (Mapped ctx.calldata k))
        (RoundsOut ctx.calldata k (replay ctx.calldata k) w) (Accepts False) ttTail) :
    TransformRefines ctx w := by
  intro k hh hr
  rw [crt_decomp]
  exact chain (xs := [.callFn 13,.callFn 14]) (y := ttTail) (ys := [])
    (crt_run (top ctx w) (by decide : 14 < 18) hh) (tail k hh hr)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.crt_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.after_crt
