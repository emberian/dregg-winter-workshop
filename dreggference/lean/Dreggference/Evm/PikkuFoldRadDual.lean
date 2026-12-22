-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadLive
import Dreggference.Evm.PikkuFoldRadIdentity

/-! From the signed-weight memory layout to the direct dual functional in Reference.expected. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


variable {F G H : Mem} {u w : Vec} {t seed : Nat}

def dualOps : List EvmStmt := (radRows ++ radReduceOps) ++ [EvmStmt.callFn 15,EvmStmt.callFn 16]

theorem dual_finish (e : Env) (hr : 16 < e.rank) (a : Coordinates false u F)
    (s : CoordTables F) (g : RadFrame F G) (r : Back (radVector w t seed) G) :
    From e G (fun H => DualKeep F H ∧ AtK H 46 (dualTerm u w seed t))
      (seqList [.callFn 15,.callFn 16]) := by
  refine hoare_cons (dual_call e (by omega) r (rad_small _ _ _) (g.dual.tables s)) ?_
  apply C80.start
  rintro H ⟨k,v⟩
  have keep := g.dual.trans k.dual
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z) (dot_call e hr (keep.front a) v)
  intro J z
  exact ⟨keep.trans z.1.dual,(dual_term u w seed t).symm ▸ z.2⟩

theorem dual_exec (e : Env) (hr : 16 < e.rank) (ht : t < 6) (hw : Small w)
    (p : RadInputs w t seed F) (s : CoordTables F) (a : Coordinates false u F) :
    From e F (fun G => DualKeep F G ∧ AtK G 46 (dualTerm u w seed t)) (seqList dualOps) := by
  exact chain (xs := radRows ++ radReduceOps) (y := .callFn 15) (ys := [.callFn 16])
    (rad_run e (by omega) ht hw p)
    (C80.start (fun _ z => dual_finish e hr a s z.1 z.2))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dual_exec
