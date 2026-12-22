-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTermWords

/-! Read the reducer result before the subtract routine reuses its scratch word. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {F : Mem} {l : Nat}

theorem raw_result (e : Env) (hr : 2 < e.rank) (minus : Bool) (u v : Nat)
    (hu : u < 2^256) (hv : v < 2^256) {arg : EvmStmt}
    (p : prun e.ctx.calldata arg (F,[]) = some (F,[u])) (q : reg F 43 = v) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = normalize (calc4 minus u v))
      (call4 minus arg (getVar 43)) := by
  let A := put F 40 u
  let B := put A 41 v
  have fa : AddFrame F A := (AddFrame.refl _).tmp _ (by decide)
  have fb : AddFrame F B := fa.tmp _ (by decide)
  have arg2 : reg A 43 = v := (other _ _ (by decide : 43 ≠ 40)).trans q
  have b40 : reg B 40 = u := (other _ _ (by decide)).trans (same _ _ hu)
  have b41 : reg B 41 = v := same _ _ hv
  unfold call4
  refine hoare_cons (assign e F (by decide) _ p) ?_
  refine hoare_cons (assign e A (by decide) v (by rw [← arg2];rfl)) ?_
  refine invoke e (fn := addFn minus) (by split <;> omega) (by cases minus <;> rfl) fun dep => ?_
  exact hoare_weaken (fun _ h => h) (imply (fun _ h =>
    ⟨fb.trans h.1,h.2⟩)) (fun _ h => h)
    (raw4 ⟨e.ctx,e.w,dep,if minus then 2 else 1⟩ minus _ _ b40 b41)

theorem sub_result (e : Env) (hr : 2 < e.rank) {a b : Vec} (ha : Small a) (hb : Small b)
    {arg : EvmStmt} (hl : l+4 ≤ 8)
    (p : prun e.ctx.calldata arg (F,[]) = some (F,[half a l]))
    (q : reg F 43 = half b l) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = half (Reference.sub a b) l)
      (call4 true arg (getVar 43)) := by
  have z : normalize (calc4 true (half a l) (half b l)) = half (Reference.sub a b) l :=
    by simp only [calc4,ite_true];exact minus_eq ha hb _ hl
  have h := raw_result e hr true (half a l) (half b l) (pack_lt ha l) (pack_lt hb l) p q
  exact hoare_weaken (fun _ x => x) (imply fun _ x => ⟨x.1,x.2.trans z⟩) (fun _ x => x) h

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.sub_result
