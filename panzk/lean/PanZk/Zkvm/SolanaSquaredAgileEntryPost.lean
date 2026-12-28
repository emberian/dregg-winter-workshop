-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryImpl

/-!
# How region 19 selects the new commitment and gains

The fields of Init, Replace, Improve and Defer are arbitrary here. `isImp` is the selector of the two
moves that pay a finder. Each selector that
could take a field from one of them is proved off for Fund, Deposit and Step.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked bit_mask)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

structure Settled (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (ret : Word)
    (tx at_ me inst impl root steward : Dg) (bounty in0 in1 gain0 gain1 : Word) : Prop where
  small : bounty.toNat < lim ∧ in0.toNat < lim ∧ in1.toNat < lim
  held : OpensHeld H Q (recAt mem (mem ret).1) impl root steward bounty in0 in1
  published : Published mem ret (recAt mem (mem ret).1) gain0 gain1 tx at_.a at_.b me inst

structure Selected (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (ret : Word)
    (tx at_ me inst impl root steward s newRoot newSteward : Dg)
    (stepG0 stepG1 stepIn0 stepIn1 : Word) : Prop where
  post : ∃ i r st b u v g0 g1, Settled H Q mem ret tx at_ me inst i r st b u v g0 g1
  fund : s.d = 1#64 →
    Settled H Q mem ret tx at_ me inst impl root steward (s.a + at_.c) s.b s.c at_.c 0#64
  deposit : s.d = 2#64 →
    Settled H Q mem ret tx at_ me inst impl root steward s.a (s.b + at_.c) (s.c + at_.d) at_.c at_.d
  step : s.d = 3#64 →
    Settled H Q mem ret tx at_ me inst impl newRoot newSteward s.a stepIn0 stepIn1 stepG0 stepG1

section
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- When only the false arm is used, the true arm need not be interpreted. -/
private theorem muxRight {c : W .mask} {x y : W .u64} (hc : c.id < n) (hy : y.id < n) :
    SemBWP mem sponge CallOk V g true n es (muxW c x y) (fun o n' _ => n < n' ∧ o.id < n' ∧
      ((V c.id).getLsbD 0 = false → V o.id = V y.id)) := ⟨by
  intro len _ _ ag _ _
  have ext : es.Extends (es.push (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id)) := ⟨[_], rfl⟩
  change Agree V (es.push (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id)) at ag
  have old := Agree.of_extends ext ag
  have h : V es.vals.length = (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id) := by
    have e := ag es.vals.length
    rw [e (by simp [ESt.push, ESt.pushAll])]
    simp [ESt.push, ESt.pushAll, ESt.v]
  rw [len, ← old c.id (len ▸ hc), ← old y.id (len ▸ hy)] at h
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, fun off => by rw [off] at h; exact h⟩⟩

private theorem muxRightD {c : W .mask} {x y : DW} (hc : c.id < n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g true n es (muxD c x y) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      ((V c.id).getLsbD 0 = false → o.v V = y.v V)) := by
  unfold muxD
  lts
  bfrag muxRight (by wlt) (by wlt) with a ha
  bfrag muxRight (by wlt) (by wlt) with b hb
  bfrag muxRight (by wlt) (by wlt) with d hd
  bfrag muxRight (by wlt) (by wlt) with e he
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun off => Dg.ext (ha off) (hb off) (hd off) (he off)⟩

/-- The same for the true arm: the false one need not be interpreted. -/
theorem muxLeft {c : W .mask} {x y : W .u64} (hc : c.id < n) (hx : x.id < n) :
    SemBWP mem sponge CallOk V g true n es (muxW c x y) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      ((V c.id).getLsbD 0 = true → V o.id = V x.id)) := ⟨by
  intro len _ _ ag _ _
  have ext : es.Extends (es.push (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id)) := ⟨[_], rfl⟩
  change Agree V (es.push (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id)) at ag
  have old := Agree.of_extends ext ag
  have h : V es.vals.length = (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id) := by
    have e := ag es.vals.length
    rw [e (by simp [ESt.push, ESt.pushAll])]
    simp [ESt.push, ESt.pushAll, ESt.v]
  rw [len, ← old c.id (len ▸ hc), ← old x.id (len ▸ hx)] at h
  exact ⟨Nat.le_succ n, Nat.lt_succ_self n, fun on => by rw [on] at h; exact h⟩⟩

theorem muxLeftD {c : W .mask} {x y : DW} (hc : c.id < n) (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g true n es (muxD c x y) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      ((V c.id).getLsbD 0 = true → o.v V = x.v V)) := by
  unfold muxD
  lts
  bfrag muxLeft (by wlt) (by wlt) with a ha
  bfrag muxLeft (by wlt) (by wlt) with b hb
  bfrag muxLeft (by wlt) (by wlt) with d hd
  bfrag muxLeft (by wlt) (by wlt) with e he
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun on => Dg.ext (ha on) (hb on) (hd on) (he on)⟩

/-- A proof-only name for the suffix beginning at the first post-state selector. -/
def finishM (zero : W .u64) (isInit isFund isDep isStep isRep isImp : W .mask)
    (initBy initRoot initStew repBy impBy : DW) (impPrize : W .u64)
    (impl curRoot s steward newRoot newSteward tx at_ me inst : DW)
    (bountyAdd dep0 dep1 stepG0 stepG1 stepIn0 stepIn1 : W .u64)
    (confirm : DW → W .u64 → SemM Unit) : SemM (W .u64) := do
  let by' ←
    muxD isInit initBy (←
    muxD isRep repBy (←
    muxD isImp impBy impl))
  let keepRoot ← isFund ||w isDep
  let root' ←
    muxD isInit initRoot (←
    muxD keepRoot curRoot newRoot)
  let stew' ←
    muxD isInit initStew (←
    muxD isStep newSteward steward)
  let bounty' ←
    muxW isInit zero (←
    muxW isFund (← s.a +w bountyAdd) (←
    muxW isImp (← s.a -w impPrize) s.a))
  let in0' ←
    muxW isInit zero (←
    muxW isDep (← s.b +w dep0) (←
    muxW isStep stepIn0 s.b))
  let in1' ←
    muxW isInit zero (←
    muxW isDep (← s.c +w dep1) (←
    muxW isStep stepIn1 s.c))
  amountM bounty'
  amountM in0'
  amountM in1'

  let gain0 ←
    muxW isFund bountyAdd (←
    muxW isDep dep0 (←
    muxW isStep stepG0 (←
    muxW isImp (← zero -w impPrize) zero)))
  let gain1 ←
    muxW isDep dep1 (←
    muxW isStep stepG1 zero)

  let held' ← heldComM zero by' root' stew' bounty' in0' in1'
  confirm held' gain0
  publishM zero gain0 gain1 held' tx at_ me inst

set_option maxHeartbeats 6500000 in
theorem finish_bwp (hs : IsComp (comp H) (asked Q) sponge)
    {zero : W .u64} {isInit isFund isDep isStep isRep isImp : W .mask}
    {initBy initRoot initStew repBy impBy : DW} {impPrize : W .u64}
    {impl curRoot s steward newRoot newSteward tx at_ me inst : DW}
    {bountyAdd dep0 dep1 stepG0 stepG1 stepIn0 stepIn1 : W .u64}
    {confirm : DW → W .u64 → SemM Unit}
    (z : V zero.id = 0#64) (hz : zero.id < n)
    (h0 : isInit.id < n) (h1 : isFund.id < n) (h2 : isDep.id < n)
    (h3 : isStep.id < n) (h4 : isRep.id < n) (h5 : isImp.id < n)
    (hib : initBy.Lt n) (hir : initRoot.Lt n) (hiw : initStew.Lt n) (hrb : repBy.Lt n) (hpb : impBy.Lt n) (hpp : impPrize.id < n)
    (hi : impl.Lt n) (hr : curRoot.Lt n) (hs0 : s.Lt n) (hw : steward.Lt n)
    (hr' : newRoot.Lt n) (hw' : newSteward.Lt n) (ht : tx.Lt n) (ha : at_.Lt n) (hk : me.Lt n) (hl : inst.Lt n)
    (hb : bountyAdd.id < n) (hd0 : dep0.id < n) (hd1 : dep1.id < n)
    (hg0 : stepG0.id < n) (hg1 : stepG1.id < n) (hu0 : stepIn0.id < n) (hu1 : stepIn1.id < n)
    (k0 : V isInit.id = maskOf (decide (V s.d.id = 0#64)))
    (k1 : V isFund.id = maskOf (decide (V s.d.id = 1#64)))
    (k2 : V isDep.id = maskOf (decide (V s.d.id = 2#64)))
    (k3 : V isStep.id = maskOf (decide (V s.d.id = 3#64)))
    (k4 : V isRep.id = maskOf (decide (V s.d.id = 4#64)))
    (k5 : V isImp.id = maskOf (decide (V s.d.id = 5#64) || decide (V s.d.id = 6#64)))
    (ab : V s.d.id = 1#64 → V bountyAdd.id = V at_.c.id)
    (ad0 : V s.d.id = 2#64 → V dep0.id = V at_.c.id)
    (ad1 : V s.d.id = 2#64 → V dep1.id = V at_.d.id)
    {C : Dg → Word → Prop} (agreed : ∀ {m : Nat} {es' : ESt} {held : DW} {gain : W .u64}, n ≤ m → held.Lt m → gain.id < m →
      SemBWP mem sponge CallOk V g true m es' (confirm held gain) (fun _ k _ => m ≤ k ∧ C (held.v V) (V gain.id))) :
    SemBWP mem sponge CallOk V g true n es
      (finishM zero isInit isFund isDep isStep isRep isImp initBy initRoot initStew repBy impBy impPrize
        impl curRoot s steward newRoot newSteward tx at_ me inst bountyAdd dep0 dep1 stepG0 stepG1 stepIn0 stepIn1 confirm)
      (fun o _ _ => Selected H Q mem (V o.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (impl.v V) (curRoot.v V)
        (steward.v V) (s.v V) (newRoot.v V) (newSteward.v V) (V stepG0.id) (V stepG1.id) (V stepIn0.id) (V stepIn1.id) ∧
        ((V s.d.id = 5#64 ∨ V s.d.id = 6#64) → Settled H Q mem (V o.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (impBy.v V) (newRoot.v V)
          (steward.v V) (V s.a.id - V impPrize.id) (V s.b.id) (V s.c.id) (0#64 - V impPrize.id) 0#64) ∧
        (V s.d.id = 4#64 → Settled H Q mem (V o.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (repBy.v V) (newRoot.v V)
          (steward.v V) (V s.a.id) (V s.b.id) (V s.c.id) 0#64 0#64) ∧
        (V s.d.id = 0#64 → Settled H Q mem (V o.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (initBy.v V) (initRoot.v V)
          (initStew.v V) 0#64 0#64 0#64 0#64 0#64) ∧
        C (recAt mem (mem (V o.id)).1) (spineWord mem (mem (V o.id)).2 1)) := by
  have ⟨_, _, _, _⟩ := hs0
  unfold finishM
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with b1 e1
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with b2 e2
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with b3 e3
  bstep keep ek
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r er
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r' er'
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with w ew
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with w' ew'
  bstep sumB addB
  bstep subB es0
  bstep impB ib
  bstep fundB fb
  bstep b eb
  bstep sum0 add0
  bstep st0 sx
  bstep depIn0 dx
  bstep u eu
  bstep sum1 add1
  bstep st1 sy
  bstep depIn1 dy
  bstep v ev
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lb⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lu⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lv⟩
  bstep negPrize es1
  bstep prize ep
  bstep g00 eg00
  bstep g01 eg01
  bstep g0 eg0
  bstep g10 eg10
  bstep g1 eg1
  bfrag heldComM_bwp hs z (by wlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) with held eh
  refine SemBWP.step (agreed (by omega) (by dlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, conf⟩
  refine (publishM_bwp z (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro ret _ _ _ pub
  have out : Settled H Q mem (V ret.id) (tx.v V) (at_.v V) (me.v V) (inst.v V)
      (b3.v V) (r'.v V) (w'.v V) (V b.id) (V u.id) (V v.id) (V g0.id) (V g1.id) :=
    ⟨⟨lb rfl, lu rfl, lv rfl⟩, by rw [pub.1]; exact eh, ⟨rfl, pub.2⟩⟩
  have moved : ((V s.d.id = 5#64 ∨ V s.d.id = 6#64) → Settled H Q mem (V ret.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (impBy.v V) (newRoot.v V)
          (steward.v V) (V s.a.id - V impPrize.id) (V s.b.id) (V s.c.id) (0#64 - V impPrize.id) 0#64) ∧
        (V s.d.id = 4#64 → Settled H Q mem (V ret.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (repBy.v V) (newRoot.v V)
          (steward.v V) (V s.a.id) (V s.b.id) (V s.c.id) 0#64 0#64) ∧
        (V s.d.id = 0#64 → Settled H Q mem (V ret.id) (tx.v V) (at_.v V) (me.v V) (inst.v V) (initBy.v V) (initRoot.v V)
          (initStew.v V) 0#64 0#64 0#64 0#64 0#64) := by
    rw [e3, e2, e1, er', ew', er, ek, ew, eb, fb, addB, ib, es0, eu, dx, add0, sx, ev, dy, add1, sy, eg0, eg01, eg00, ep, es1, eg1, eg10] at out
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · have initOff : (V isInit.id).getLsbD 0 = false := by rw [k0]; rcases k with k | k <;> rw [k] <;> decide
      have repOff : (V isRep.id).getLsbD 0 = false := by rw [k4]; rcases k with k | k <;> rw [k] <;> decide
      have impOn : (V isImp.id).getLsbD 0 = true := by rw [k5]; rcases k with k | k <;> rw [k] <;> decide
      rcases k with k | k <;>
        (simp only [k1, k2, k3, initOff, repOff, impOn, k, BitVec.getLsbD_or, bit_mask, z] at out; exact out)
    · have impOff : (V isImp.id).getLsbD 0 = false := by rw [k5, k]; decide
      simp only [k0, k1, k2, k3, k4, impOff, k, BitVec.getLsbD_or, bit_mask, z] at out
      exact out
    · have impOff : (V isImp.id).getLsbD 0 = false := by rw [k5, k]; decide
      simp only [k0, k1, k2, k3, k4, impOff, k, BitVec.getLsbD_or, bit_mask, z] at out
      exact out
  have conf : C (recAt mem (mem (V ret.id)).1) (spineWord mem (mem (V ret.id)).2 1) := by
    rw [pub.1, pub.2 1 _ rfl]; exact conf
  refine ⟨⟨⟨_, _, _, _, _, _, _, _, out⟩, ?_, ?_, ?_⟩, moved.1, moved.2.1, moved.2.2, conf⟩
  all_goals
    intro k
    change V s.d.id = _ at k
    have impOff : (V isImp.id).getLsbD 0 = false := by rw [k5, k]; decide
    rw [e3, e2, e1, er', ew', er, ek, ew,
      eb, fb, addB, ib, eu, dx, add0, sx, ev, dy, add1, sy, eg0, eg01, eg00, ep, eg1, eg10] at out
    simp only [k0, k1, k2, k3, k4, impOff, k, BitVec.getLsbD_or, bit_mask, z] at out
  · rw [ab k] at out
    exact out
  · rw [ad0 k, ad1 k] at out
    exact out
  · exact out

end

#assert_std_axioms muxLeft muxLeftD finish_bwp

end PanZk.Zkvm.SolanaSquared.Agile
