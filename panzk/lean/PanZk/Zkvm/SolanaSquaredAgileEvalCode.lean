-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalAux

/-! # The eight cases of region 15

An accepted assertion has an accepted formula, a sequence reuses the exact
register pointer returned by its first child, and a loop calls mode zero.
Only the selected branch of an `or` has to run.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

open Contract (withG_bwp arg1W_bwp requireLeW_bwp)

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {V : Nat → Word} {g : W .mask} {b : Bool} {n : Nat} {es : ESt}

structure CodeStep (mem : Heap) (sponge : SpongeRel) (p tb rp out : Word) : Prop where
  tt : (mem p).1 = 9#64 → out = 1#64
  eq : (mem p).1 = 10#64 → out ≠ 0#64 →
    ∃ a b, ChildEval mem sponge 14#64 (mem (p + 1#64)).1 tb rp a ∧
      ChildEval mem sponge 14#64 (mem (p + 1#64)).2 tb rp b ∧ recAt mem a = recAt mem b
  both : (mem p).1 = 11#64 → out ≠ 0#64 →
    ∃ a b, ChildEval mem sponge 15#64 (mem (p + 1#64)).1 tb rp a ∧
      ChildEval mem sponge 15#64 (mem (p + 1#64)).2 tb rp b ∧ a ≠ 0#64 ∧ b ≠ 0#64
  either : (mem p).1 = 12#64 →
    ChildEval mem sponge 15#64 (mem (p + 1#64)).1 tb rp out ∨
    ChildEval mem sponge 15#64 (mem (p + 1#64)).2 tb rp out
  set : (mem p).1 = 13#64 → ∃ vp, ChildEval mem sponge 14#64 (mem (p + 1#64)).1 tb rp vp ∧
    mem out = (vp, rp) ∧ vp ≠ 0#64 ∧ out ≠ 0#64
  check : (mem p).1 = 14#64 → ChildEval mem sponge 15#64 (mem (p + 1#64)).1 tb rp 1#64 ∧ out = rp
  seq : (mem p).1 = 15#64 → ∃ mid, ChildEval mem sponge 15#64 (mem (p + 1#64)).1 tb rp mid ∧
    ChildEval mem sponge 15#64 (mem (p + 1#64)).2 tb mid out
  loop : (mem p).1 = 16#64 → ∃ sp ret, EvalCall mem sponge 16#64 ((mem p).2 <<< 2) sp ret ∧
    (recAt mem sp).a = tb ∧ (recAt mem sp).b = rp ∧ (recAt mem sp).d = (mem (p + 1#64)).1 ∧
    (mem ret).1 = out

private theorem termPair_bwp {k p tb rp hp z : W .u64}
    (hk : k.id < n) (hp' : p.id < n) (ht : tb.id < n) (hr : rp.id < n)
    (hh : hp.id < n) (hz : z.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g b n es (do
      let sp ← hashAllocW tb rp hp z
      let r ← callW k p sp.fromHashPtr
      let (vp, nhp) ← consReadW r.toConsPtr
      pure (vp, nhp)) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
        (b = true → ChildEval mem sponge (V k.id) (V p.id) (V tb.id) (V rp.id) (V o.1.id))) := by
  bfrag allocD_bwp (x := ⟨tb, rp, hp, z⟩) ⟨ht, hr, hh, hz⟩ with sp st
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
  intro r _ _ _ ⟨_, _, call, _⟩
  bstep o read
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t => ?_⟩
  exact (EvalCall.of_run (call t) rfl).child (st t) (read t).1.symm

local macro "agTerm" o:ident h:ident : tactic => `(tactic| (
  refine (termPair_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro $o _ _ _ ⟨_, ⟨_, _⟩, $h⟩
  try dsimp only))

set_option maxHeartbeats 6000000 in
private theorem code_bwp :
    SemBWP mem sponge (BookSem agileBook mem sponge) V ⟨2⟩ true 3 es evalCodeProg
      (fun o _ _ => CodeStep mem sponge (V 0) (recAt mem (V 1)).a (recAt mem (V 1)).b (mem (V o.id)).1) := by
  unfold evalCodeProg
  bstep p hp
  bfrag arg1W_bwp (by wlt) with state hstate
  bstep zero hz
  bstep one ho
  bstep self selfId
  bstep tm tmId
  bstep aux auxId
  refine (bwp_hashReadW (by wlt)).step ?_
  intro ⟨tb, rp, hint, pad⟩ _ _ _ ⟨_, _, _, _, _, read, _⟩
  dsimp only at *
  bstep header hhead
  bstep minTag hmin
  bstep maxTag hmax
  bfrag requireLeW_bwp (by wlt) (by wlt) with _lo low
  bfrag requireLeW_bwp (by wlt) (by wlt) with _hi high
  bstep p1 hp1
  bfrag evalTag_bwp 9 (by wlt) with is9 t9
  bfrag evalTag_bwp 10 (by wlt) with is10 t10
  bfrag evalTag_bwp 11 (by wlt) with is11 t11
  bfrag evalTag_bwp 12 (by wlt) with is12 t12
  bfrag evalTag_bwp 13 (by wlt) with is13 t13
  bfrag evalTag_bwp 14 (by wlt) with is14 t14
  bfrag evalTag_bwp 15 (by wlt) with is15 t15
  bfrag evalTag_bwp 16 (by wlt) with is16 t16
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => V o.1.id ≠ 0#64 → ∃ a d, ChildEval mem sponge 14#64 (mem (V p1.id)).1 (V tb.id) (V rp.id) a ∧
      ChildEval mem sponge 14#64 (mem (V p1.id)).2 (V tb.id) (V rp.id) d ∧ recAt mem a = recAt mem d) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    agTerm a ha
    agTerm d hd
    bfrag readD_bwp (by wlt) with va ea
    bfrag readD_bwp (by wlt) with vd ed
    bfrag eqD_bwp (by dlt) (by dlt) with cmp ec
    bstep v ev
    refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t nz => ?_⟩
    have left := ha t
    have right := hd t
    rw [tmId, (children t).1] at left
    rw [tmId, (children t).2] at right
    refine ⟨_, _, left, right, ?_⟩
    change V v.id ≠ 0#64 at nz
    rw [ev, ec, ea t, ed t, hz] at nz
    exact Classical.byContradiction fun no => nz (by simp [no])
  intro eqR _ _ _ ⟨_, ⟨_, _⟩, eqOn⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => V o.1.id ≠ 0#64 → ∃ a d, ChildEval mem sponge 15#64 (mem (V p1.id)).1 (V tb.id) (V rp.id) a ∧
      ChildEval mem sponge 15#64 (mem (V p1.id)).2 (V tb.id) (V rp.id) d ∧ a ≠ 0#64 ∧ d ≠ 0#64) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    agChild a ha
    agChild d hd
    bstep l el
    bstep r er
    bstep ok eok
    bstep v ev
    refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t nz => ?_⟩
    have left := ha t
    have right := hd t
    rw [selfId, (children t).1] at left
    rw [selfId, (children t).2] at right
    refine ⟨_, _, left, right, ?_⟩
    change V v.id ≠ 0#64 at nz
    rw [ev, eok, el, er, maskOf_and, maskOf_getLsbD_zero, hz] at nz
    exact ⟨fun z => nz (by simp [z]), fun z => nz (by simp [z])⟩
  intro andR _ _ _ ⟨_, ⟨_, _⟩, andOn⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => ChildEval mem sponge 15#64 (mem (V p1.id)).1 (V tb.id) (V rp.id) (V o.1.id) ∨
      ChildEval mem sponge 15#64 (mem (V p1.id)).2 (V tb.id) (V rp.id) (V o.1.id)) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    bstep pick ep
    bstep hp' ehp
    bstep left el
    bstep right er
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (childEval_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
    intro a _ _ _ ⟨_, ⟨_, _⟩, ha⟩
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (childEval_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
    intro d _ _ _ ⟨_, ⟨_, _⟩, hd⟩
    bstep v ev
    bstep hint' eh
    refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t => ?_⟩
    dsimp only
    rw [ev]
    split
    · next yes =>
      have e := ha (by simp [t, yes])
      rw [selfId, (children t).1] at e
      exact .inl e
    · next no =>
      have on : (V right.id).getLsbD 0 = true := by
        rw [er, el, maskOf_not_eq, maskOf_getLsbD_zero]
        rw [el, maskOf_getLsbD_zero] at no
        rw [Bool.eq_false_iff.mpr no]; rfl
      have e := hd (by simp [t, on])
      rw [selfId, (children t).2] at e
      exact .inr e
  intro orR _ _ _ ⟨_, ⟨_, _⟩, orOn⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => ∃ vp, ChildEval mem sponge 14#64 (mem (V p1.id)).1 (V tb.id) (V rp.id) vp ∧
      mem (V o.1.id) = (vp, V rp.id) ∧ vp ≠ 0#64 ∧ V o.1.id ≠ 0#64) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    agTerm a ha
    bstep nr en
    bstep liveV lv
    bstep _v checkV
    bstep liveR lr
    bstep _r checkR
    refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t => ?_⟩
    have e := ha t
    rw [tmId, (children t).1] at e
    have v := checkV t
    have r := checkR t
    rw [lv, maskOf_getLsbD_zero, decide_eq_true_eq] at v
    rw [lr, maskOf_getLsbD_zero, decide_eq_true_eq] at r
    exact ⟨_, e, en t, v, r⟩
  intro setR _ _ _ ⟨_, ⟨_, _⟩, setOn⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => ChildEval mem sponge 15#64 (mem (V p1.id)).1 (V tb.id) (V rp.id) 1#64 ∧
      V o.1.id = V rp.id) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    agChild a ha
    bstep _unit checked
    refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t => ?_⟩
    have e := ha t
    rw [selfId, (children t).1, checked t, ho] at e
    exact ⟨e, rfl⟩
  intro assR _ _ _ ⟨_, ⟨_, _⟩, assOn⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => ∃ mid, ChildEval mem sponge 15#64 (mem (V p1.id)).1 (V tb.id) (V rp.id) mid ∧
      ChildEval mem sponge 15#64 (mem (V p1.id)).2 (V tb.id) mid (V o.1.id)) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    agChild a ha
    refine (childEval_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
    intro d _ _ _ ⟨_, ld, hd⟩
    refine ⟨by omega, ld, fun t => ?_⟩
    have e := ha t
    have f := hd t
    rw [selfId, (children t).1] at e
    rw [selfId, (children t).2] at f
    exact ⟨_, e, f⟩
  intro seqR _ _ _ ⟨_, ⟨_, _⟩, seqOn⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.id < m ∧ o.2.id < m)
    (fun o => ∃ sp ret, EvalCall mem sponge 16#64 (V header.2.id <<< 2) sp ret ∧
      (recAt mem sp).a = V tb.id ∧ (recAt mem sp).b = V rp.id ∧ (recAt mem sp).d = (mem (V p1.id)).1 ∧
      (mem ret).1 = V o.1.id) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    bstep mode em
    bfrag allocD_bwp (x := ⟨tb, rp, hint, args.1⟩) (by dlt) with st est
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)).step ?_
    intro ret _ _ _ ⟨_, _, run, _⟩
    refine (bwp_consReadW (by wlt)).weaken ?_
    intro o _ _ _ ⟨_, l, m, fields, _⟩
    exact ⟨by omega, ⟨l, m⟩, fun t => ⟨V st.id, V ret.id, ⟨_, run t, rfl, auxId, em, rfl, rfl⟩,
      congrArg Dg.a (est t), congrArg Dg.b (est t), (congrArg Dg.d (est t)).trans (children t).1,
      (fields t).1.symm⟩⟩
  intro loopR _ _ _ ⟨_, ⟨_, _⟩, loopOn⟩
  bstep x15 hx15
  bstep x14 hx14
  bstep x13 hx13
  bstep x12 hx12
  bstep x11 hx11
  bstep x10 hx10
  bstep x9 hx9
  bstep y15 hy15
  bstep y14 hy14
  bstep y13 hy13
  bstep y12 hy12
  bstep y11 hy11
  bstep y10 hy10
  bstep y9 hy9
  bstep ret result
  refine .pure fun _ _ _ => ?_
  have tag : V header.1.id = (mem (V 0)).1 := by
    rw [hhead.1]; exact congrArg (fun p => (mem p).1) hp.2
  have count : V header.2.id = (mem (V 0)).2 := by
    rw [hhead.2]; exact congrArg (fun p => (mem p).2) hp.2
  have next : V p1.id = V 0 + 1#64 := hp1.trans (congrArg (· + 1#64) hp.2)
  have a : V tb.id = (recAt mem (V 1)).a := by rw [← hstate]; exact (read rfl).1
  have d : V rp.id = (recAt mem (V 1)).b := by rw [← hstate]; exact (read rfl).2.1
  change CodeStep _ _ _ _ _ (mem (V ret.id)).1
  rw [result]
  dsimp only
  rw [hx9, hx10, hx11, hx12, hx13, hx14, hx15]
  simp only [t9, t10, t11, t12, t13, t14, t15, t16, tag, count, next, a, d, maskOf_getLsbD_zero,
    ho] at eqOn andOn orOn setOn assOn seqOn loopOn ⊢
  constructor
  · intro h; simp [h]
  · intro h; simpa [h] using eqOn trivial (by simp [h])
  · intro h; simpa [h] using andOn trivial (by simp [h])
  · intro h; simpa [h] using orOn trivial (by simp [h])
  · intro h; simpa [h] using setOn trivial (by simp [h])
  · intro h; simpa [h] using assOn trivial (by simp [h])
  · intro h; simpa [h] using seqOn trivial (by simp [h])
  · intro h; simpa [h] using loopOn trivial (by simp [h])

theorem evalCode_step {p tb rp out : Word} (call : ChildEval mem sponge 15#64 p tb rp out) :
    CodeStep mem sponge p tb rp out := by
  obtain ⟨sp, ret, ⟨r, sem, ok, id, x, y, o⟩, ht, hr, ho⟩ := call
  have e := eval_unpack sem ok evalCodeId "ssq_agile_code" 0 evalCodeProg id rfl
    (fun p sp _ ret => CodeStep mem sponge p (recAt mem sp).a (recAt mem sp).b (mem ret).1)
    (by intro x y _ _ v e h0 h1 _; rw [← h0, ← h1]; exact code_bwp)
  rwa [x, y, o, ht, hr, ho] at e

#assert_std_axioms evalCode_step

end PanZk.Zkvm.SolanaSquared.Agile
