-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldFinalRows
import Dreggference.Evm.PikkuFoldFinalCode

/-! Multiply the stored gamma pair by the weighted pi value and the computed dual, in the emitted order. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def ProductOut (F : Mem) (t : Nat) (v : Vec) (G : Mem) :=
  FinalKeep F G ∧ reg G 19 = reg F 19 ∧ reg G 20 = reg F 20 ∧ reg G 22 = t ∧ AtK G 46 v

variable {base F G : Mem} {ps : Array Vec} {u w g v a b : Vec} {seed t : Nat}

theorem gamma_arg (e : Env) {p x : Nat} (hp : p = 486 ∨ p = 487) (ht : t < 6)
    (q : reg F 22 = t) (l : reg F (p+2*t) = x) : CallArg e F (gammaArg p) x := by
  intro H k
  rw [← l,← k.low _ (.inr (by omega))]
  exact loadAt (plusPush (constPush _ (by omega)) (timesPow
    (regPush ((k.low 22 (by decide)).trans q) (by decide)) 6 (by decide) (by omega))
    (by omega)) (by omega) []

theorem returned_arg (e : Env) {i x : Nat} (hi : i = 46 ∨ i = 47) (l : reg F i = x) :
    CallArg e F (getVar i) x := by
  intro G k
  rw [← l,← k.low _ (.inr (by omega))]
  exact getAt _ (by omega) []

theorem product_run (e : Env) (hr : 5 < e.rank) (ht : t < 6) (q : reg F 22 = t)
    (hv : Small v) (ha : Small a) (hb : Small b)
    (gamma : AtK F (486+2*t) v) (pi : AtK F 474 a) (dual : AtK F 46 b) :
    From e F (ProductOut F t (Reference.mul (Reference.mul v a) b)) (seqList productOps) := by
  let A := put F 476 (half b 0)
  let B := put A 477 (half b 4)
  have hi : reg A 47 = half b 4 := (other _ _ (by decide : 47 ≠ 476)).trans dual.hi
  have k (i : Nat) (l : i ≠ 476) (r : i ≠ 477) : reg B i = reg F i :=
    (other _ _ r).trans (other _ _ l)
  have q' := (k 22 (by decide) (by decide)).trans q
  have l := (k (486+2*t) (by omega) (by omega)).trans gamma.lo
  have r : reg B (487+2*t) = half v 4 := by
    rw [show 487+2*t = 486+2*t+1 by omega]
    exact (k _ (by omega) (by omega)).trans gamma.hi
  have left := (k 474 (by decide) (by decide)).trans pi.lo
  have right := (k 475 (by decide) (by decide)).trans pi.hi
  have dst : AtK B 476 b := AtK.ofHalves
    ((other _ _ (by decide : 476 ≠ 477)).trans (same _ _ (pack_lt hb 0))) (same _ _ (pack_lt hb 4))
  unfold productOps
  refine hoare_cons (putWord e (by decide : 476 < 2300) (regPush dual.lo (by decide))) ?_
  refine hoare_cons (putWord e (by decide : 477 < 2300) (regPush hi (by decide))) ?_
  refine hoare_cons (mul_args e hr hv ha (gamma_arg e (by decide) ht q' l)
    (gamma_arg e (by decide) ht q' r) (term_arg e (by decide) left)
    (term_arg e (by decide) right)) ?_
  apply C80.start
  rintro G ⟨m,y⟩
  have p : AtK G 46 (Reference.mul v a) := y
  have d := dst.move (m.term (by decide)) (m.term (by decide))
  refine hoare_weaken (fun _ s => s) (imply ?_) (fun _ s => s)
    (mul_args e hr (mul_small v a) hb (returned_arg e (by decide) p.lo) (returned_arg e (by decide) p.hi)
      (term_arg e (by decide) d.lo) (term_arg e (by decide) d.hi))
  rintro H ⟨n,z⟩
  have f := m.trans n
  refine ⟨?_,(f.term (by decide)).trans (k 19 (by decide) (by decide)),
    (f.term (by decide)).trans (k 20 (by decide) (by decide)),(f.term (by decide)).trans q',z⟩
  intro i h
  exact (f.term h.term).trans (k i (by unfold FinalKey at h;omega) (by unfold FinalKey at h;omega))

theorem PiKeep.final (h : PiKeep F G) : FinalKeep F G :=
  fun i l => h i l.term (by unfold FinalKey at l;omega) (by unfold FinalKey at l;omega)
    (by unfold FinalKey at l;omega)
theorem DualKeep.final (h : DualKeep F G) : FinalKeep F G := fun i l => h i l.dual

theorem dual_small (u w : Vec) (seed t : Nat) : Small (dualTerm u w seed t) := by
  rw [dual_term]
  exact sum_small _ _

theorem eval_term (e : Env) (hr : 16 < e.rank) (ht : t < 6) (q : reg F 22 = t)
    (p : TraceRows ps u w g seed F) :
    From e F (ProductOut F t (traceTerm ps u w g seed t)) (seqList evalOps) := by
  refine chain (xs := piOps) (y := pkfClear 0x73c0 6) (ys := dualOps.tail ++ productOps)
    (pi_run e (by omega) ht q p.pi p.lambdaRows) ?_
  apply C80.start
  rintro G ⟨_,keep,acc⟩
  have r := (keep 22 (by decide) (by decide) (by decide) (by decide)).trans q
  have pg := p.move keep.final
  have inputs : RadInputs w t seed G := ⟨r,pg.bits,pg.muRows t ht⟩
  refine chain (xs := dualOps) (y := setVar 476 (getVar 46)) (ys := productOps.tail)
    (dual_exec e hr ht p.sw inputs pg.crt pg.us) ?_
  apply C80.start
  rintro H ⟨h,d⟩
  have ph := pg.move h.final
  have aq : AtK H 474 (weightedPi ps w seed t) :=
    acc.move (h _ (by unfold DualLive;omega)) (h _ (by unfold DualLive;omega))
  have ix := (h 22 (.inl (by decide))).trans r
  have k := product_run e (by omega) ht ix (gamma_small p.sg t)
    (a := weightedPi ps w seed t) (sum_small _ _) (dual_small u w seed t)
    (ph.gamma _ ht) aq d
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z) k
  intro J z
  have lo (i : Nat) (l : i < 22) : reg H i = reg F i :=
    (h i (.inl (by omega))).trans (keep i (.inl (by omega)) (by omega) (by omega) (by omega))
  exact ⟨(keep.final.trans h.final).trans z.1,z.2.1.trans (lo 19 (by decide)),
    z.2.2.1.trans (lo 20 (by decide)),z.2.2.2⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.product_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eval_term
