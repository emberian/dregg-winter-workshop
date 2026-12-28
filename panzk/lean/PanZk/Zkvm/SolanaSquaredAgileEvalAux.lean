-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalSpec
import PanZk.Zkvm.SolanaSquaredAgileEntryIds

/-!
# Calls of the Agile evaluator and its auxiliary loop

Unroll one actual call at a time. Mode 0 threads register pointers through the
loop body, mode 1 looks up a register, mode 2 absorbs a message and mode 3
checks a two-cell output against each term on the same tape.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

open Contract (withG_bwp arg1W_bwp isZeroW_bwp requireLeW_bwp)
variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {V : Nat → Word} {g : W .mask} {b : Bool} {n : Nat} {es : ESt}


/-- Recover the program's postcondition from a successful call. The child
hypotheses supplied to the program are the actual subderivations. -/
theorem eval_unpack {r : SRec} (h : BookSem agileBook mem sponge r) (ok : r.status = 0#64)
    (id : Nat) (name : String) (nc : Nat) (prog : SemM (W .u64))
    (hid : r.region = BitVec.ofNat 64 id)
    (src : agileBook.srcs[id]? = some (SemM.regionC id name 1 nc prog))
    (P : Word → Word → List Word → Word → Prop)
    (wp : ∀ (x y : Word) (cs : List Word), cs.length = nc → ∀ (V : Nat → Word) (es : ESt),
      V 0 = x → V 1 = y → (∀ i < nc, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge (BookSem agileBook mem sponge) V ⟨2 + nc⟩ true (3 + nc) es prog
        (fun o _ _ => P x y cs (V o.id))) : P r.arg0 r.arg1 r.carry r.ret := by
  cases h with
  | mk r calls hr sub =>
    obtain ⟨s, hs, e, hl, rs, ret, _, st, log, valid⟩ := hr
    have se := agile_lookup id _ src s hs (e.trans hid)
    subst s
    rw [← ret]
    refine Closing.meets_of_bwp id name 1 nc prog wp _ _ _ _ rs hl (st.trans ok)
      fun qr hqr => ⟨valid qr hqr, fun c hc => sub c ?_⟩
    rw [← log]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

/-- Retain the actual arguments and return pointer of the enabled call.
Its status comes from the call rule, independently of the returned word. -/
theorem EvalCall.of_run {r : SRec} (run : BookSem agileBook mem sponge r) (ok : r.status = 0#64) :
    EvalCall mem sponge r.region r.arg0 r.arg1 r.ret :=
  ⟨r, run, ok, rfl, rfl, rfl, rfl⟩

/-- Project the state allocation and the returned pair in this same heap.
Only the hint and padding disappear from the child input. -/
theorem EvalCall.child {id p sp ret tb rp hint pad out : Word}
    (call : EvalCall mem sponge id p sp ret) (start : recAt mem sp = ⟨tb, rp, hint, pad⟩)
    (result : (mem ret).1 = out) : ChildEval mem sponge id p tb rp out :=
  ⟨sp, ret, call, congrArg Dg.a start, congrArg Dg.b start, result⟩

/-- Call a child with the same tape and explicit register and hint pointers. -/
theorem childEval_bwp {k p tb rp hp z : W .u64}
    (hk : k.id < n) (hp' : p.id < n) (ht : tb.id < n) (hr : rp.id < n)
    (hh : hp.id < n) (hz : z.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g b n es (do
      let sp ← hashAllocW tb rp hp z
      let r ← callW k p sp.fromHashPtr
      consReadW r.toConsPtr) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
        (b = true → ChildEval mem sponge (V k.id) (V p.id) (V tb.id) (V rp.id) (V o.1.id))) := by
  bfrag allocD_bwp (x := ⟨tb, rp, hp, z⟩) ⟨ht, hr, hh, hz⟩ with sp st
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
  intro r _ _ _ ⟨_, _, call, _⟩
  refine (bwp_consReadW (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, h1, h2, read, _⟩
  exact ⟨by omega, ⟨h1, h2⟩, fun t =>
    (EvalCall.of_run (call t) rfl).child (st t) (read t).1.symm⟩

theorem evalTag_bwp {tag : W .u64} (k : Nat) (ht : tag.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g b n es
      (do eqW tag (← constW (BitVec.ofNat 64 k)))
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (V tag.id = BitVec.ofNat 64 k))) := by
  bstep c hc
  refine (SemBWP.of_semWP (wp_eqW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, lo, _, e⟩
  exact ⟨by omega, lo, by rw [e, hc]⟩

macro "agChild" o:ident h:ident : tactic => `(tactic| (
  refine (childEval_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro $o _ _ _ ⟨_, ⟨_, _⟩, $h⟩
  try dsimp only))

macro "agCarry" : tactic => `(tactic| (
  simp only [DW.wires, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply And.intro | wlt | exact fun _ h => absurd h List.not_mem_nil))

/-- One visit to the loop body has exactly one continuation whose input
registers are the body's returned registers. -/
def LoopStep (mem : Heap) (sponge : SpongeRel) (cnt : Word) (s : Dg) (out : Word) : Prop :=
  if cnt = 0#64 then (mem out).1 = s.b else
    ∃ rp sp, ChildEval mem sponge 15#64 s.d s.a s.b rp ∧
      (recAt mem sp).a = s.a ∧ (recAt mem sp).b = rp ∧ (recAt mem sp).d = s.d ∧
      EvalCall mem sponge 16#64 ((cnt - 1#64) <<< 2) sp out

def LookupStep (mem : Heap) (sponge : SpongeRel) (cnt rp out : Word) : Prop :=
  if rp = 0#64 then out = 0#64 else if cnt = 0#64 then out = (mem rp).1 else
    EvalCall mem sponge 16#64 (((cnt - 1#64) <<< 2) ||| 1#64) (mem rp).2 out

def AbsorbStep (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (cnt p : Word) (a : Dg) (out : Word) : Prop :=
  if cnt = 0#64 then recAt mem out = a else
    Q a (recAt mem p) ∧ ∃ r, BookSem agileBook mem sponge r ∧ r.status = 0#64 ∧ r.region = 16#64 ∧
      r.arg0 = (((cnt - 1#64) <<< 2) ||| 2#64) ∧ r.arg1 = p + 2#64 ∧
      dgAt r.carry 0 = H a (recAt mem p) ∧ r.ret = out

theorem eval_pack (x m : Word) (bound : x.toNat < 2 ^ 62) (hm : m.toNat < 4) :
    ((x <<< 2) ||| m) &&& 3#64 = m ∧ (((x <<< 2) ||| m) >>> 2) = x := by
  have low (v : Word) : (v &&& 3#64).toNat = v.toNat % 4 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have e : (x <<< 2).toNat = x.toNat * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have z : (x <<< 2) &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [low, e, show (0#64).toNat = 0 from rfl]; omega
  have mm : 3#64 &&& m = m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.and_comm, low, Nat.mod_eq_of_lt hm]
  have d : (x <<< 2) &&& m = 0#64 := by
    rw [← mm, ← BitVec.and_assoc, z, BitVec.zero_and]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ d]
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [low, BitVec.toNat_add, e]; omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, e]; omega

/-- Advancing the mode-3 counter discards the top two bits. -/
theorem pack_three (x : Word) :
    ((x <<< 2) ||| 3#64) &&& 3#64 = 3#64 ∧
    (((x <<< 2) ||| 3#64) >>> 2).toNat = x.toNat % 2 ^ 62 := by
  let y := BitVec.ofNat 64 (x.toNat % 2 ^ 62)
  have low : y.toNat = x.toNat % 2 ^ 62 := by
    unfold y; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eq : x <<< 2 = y <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, low]
    omega
  obtain ⟨a, b⟩ := eval_pack y 3#64 (by rw [low]; omega) (by decide)
  rw [eq, b, low]
  exact ⟨a, rfl⟩

/-- A finite spine, before identifying any typed syntax. Each cons includes
the enabled term call on the original tape with empty registers. -/
inductive TmsWalk (mem : Heap) (sponge : SpongeRel) (tb : Word) :
    Word → Word → Word → Word → Prop where
  | nil {p base cnt : Word} (tag : (mem p).1 = 17#64) : TmsWalk mem sponge tb p base cnt cnt
  | cons {p base cnt out vp : Word} (tag : (mem p).1 = 18#64)
      (head : ChildEval mem sponge 14#64 (mem (p + 1#64)).1 tb 0#64 vp)
      (value : recAt mem vp = recAt mem base)
      (tail : TmsWalk mem sponge tb (mem (p + 1#64)).2 (base + 2#64)
        ((((cnt + 1#64) <<< 2) ||| 3#64) >>> 2) out) :
      TmsWalk mem sponge tb p base cnt out

private def WalkResult (mem : Heap) (sponge : SpongeRel) (r : SRec) : Prop :=
  r.status = 0#64 → r.region = 16#64 → r.arg0 &&& 3#64 = 3#64 →
    TmsWalk mem sponge (dgAt r.carry 0).a r.arg1 (dgAt r.carry 0).b (r.arg0 >>> 2) r.ret

structure AuxStep (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (packed p : Word) (a : Dg) (out : Word) : Prop where
  loop : packed &&& 3#64 = 0#64 → LoopStep mem sponge (packed >>> 2) (recAt mem p) out
  lookup : packed &&& 3#64 = 1#64 → LookupStep mem sponge (packed >>> 2) p out
  absorb : packed &&& 3#64 = 2#64 → AbsorbStep H Q mem sponge (packed >>> 2) p a out
  terms : packed &&& 3#64 = 3#64 → TmsWalk mem sponge a.a p a.b (packed >>> 2) out

set_option maxHeartbeats 4000000 in
private theorem aux_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (fun r => BookSem agileBook mem sponge r ∧ WalkResult mem sponge r) V ⟨6⟩ true 7 es auxLoopProg
      (fun o _ _ => AuxStep H Q mem sponge (V 0) (V 1) ((dwAt 2).v V) (V o.id)) := by
  unfold auxLoopProg
  bstep packed hpack
  bfrag arg1W_bwp (by wlt) with p hp
  bstep zero hz
  bstep one ho
  bstep two ht
  bstep three h3
  bstep self hself
  bstep code hcode
  bstep tm htm
  bstep mode hm
  bstep cnt hc
  bfrag isZeroW_bwp (by wlt) with is0 h0
  bstep is1 h1
  bstep is2 h2
  bstep is3 hthree
  bstep more hmore
  refine SemBWP.step (withG_bwp (fun o m => o.id < m)
    (fun o => LoopStep mem sponge (V cnt.id) (recAt mem (V p.id)) (V o.id)) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    refine (bwp_hashReadW (by wlt)).step ?_
    intro ⟨tb, rp, hint, body⟩ _ _ _ ⟨_, _, _, _, _, read, _⟩
    dsimp only at *
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bfrag allocD_bwp (x := ⟨tb, rp, hint, zero⟩) (by dlt) with sp0 start
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
    intro result _ _ _ ⟨_, _, firstCall, _⟩
    bstep pair firstRead
    bfrag allocD_bwp (x := ⟨tb, pair.1, pair.2, body⟩) (by dlt) with sp hsp
    bstep dec hd
    bstep next hn
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)).weaken ?_
    intro rec0 _ _ _ ⟨_, _, call, _⟩
    bstep last hl
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bstep c he
    refine .pure fun _ _ _ => ?_
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro o _ _ _ ⟨_, lo, _, out⟩
    refine ⟨by omega, lo, fun t => ?_⟩
    have ⟨a, d, _, f⟩ := read t
    dsimp only [W.toHashPtr] at a d f
    rw [out, hmore, maskOf_getLsbD_zero]
    unfold LoopStep
    by_cases z : V cnt.id = 0#64
    · have on : (b' && (V last.id).getLsbD 0) = true := by
        simp [t, hl, hmore, maskOf_not_eq, z]
      simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (congrArg Prod.fst (he on)).trans d
    · have on : (b' && (V more.id).getLsbD 0) = true := by
        simp [t, hmore, z]
      simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have sub : ChildEval mem sponge 15#64 (V body.id) (V tb.id) (V rp.id) (V pair.1.id) :=
        by
          have h := (EvalCall.of_run (firstCall on).1 rfl).child (start on) (firstRead on).1.symm
          dsimp only at h
          rwa [hcode] at h
      rw [a, d, f] at sub
      refine ⟨_, V sp.id, sub, (congrArg Dg.a (hsp on)).trans a, congrArg Dg.b (hsp on),
        (congrArg Dg.d (hsp on)).trans f, _, (call on).1, rfl, hself, ?_, rfl, rfl⟩
      dsimp only
      rw [hn, hd, ho]; rfl
  intro r0 _ _ _ ⟨_, _, hr0⟩
  refine SemBWP.step (withG_bwp (fun o m => o.id < m)
    (fun o => LookupStep mem sponge (V cnt.id) (V p.id) (V o.id)) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep nonempty ne
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (bwp_consReadW (by wlt)).weaken ?_
    intro ⟨hd, tl⟩ _ _ _ ⟨_, _, _, read, _⟩
    dsimp only at *
    bstep step hstep
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bstep dec hd'
    bstep shift sh
    bstep next hn
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)).weaken ?_
    intro rec1 _ _ _ ⟨_, _, call, _⟩
    bstep last hl
    bstep stop stopv
    bstep fin hfin
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro o _ _ _ ⟨_, lo, _, out⟩
    refine ⟨by omega, lo, fun t => ?_⟩
    unfold LookupStep
    rw [out, hfin, stopv, hstep, hl, ne, hmore, maskOf_not_eq, maskOf_and, maskOf_and, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
    by_cases empty : V p.id = 0#64
    · simp [empty, hz]
    have on : (b' && (V nonempty.id).getLsbD 0) = true := by simp [t, ne, empty]
    have cells := read on
    by_cases done : V cnt.id = 0#64
    · simpa [empty, done, W.toConsPtr] using cells.1
    have go : (b' && (V step.id).getLsbD 0) = true := by
      simp [hstep, t, ne, hmore, empty, done]
    simp only [empty, done, ne_eq, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    refine ⟨_, (call go).1, rfl, hself, ?_, cells.2, rfl⟩
    dsimp only
    rw [hn, sh, hd', ho]; rfl
  intro r1 _ _ _ ⟨_, _, hr1⟩
  refine SemBWP.step (withG_bwp (fun o m => o.id < m)
    (fun o => AbsorbStep H Q mem sponge (V cnt.id) (V p.id) ((dwAt 2).v V) (V o.id)) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bfrag readD_bwp (by wlt) with w hw
    refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
    intro acc _ _ _ ⟨_, ⟨_, _, _, _⟩, ha⟩
    bstep dec hd
    bstep shift sh
    bstep next hn
    bstep q hq
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)).weaken ?_
    intro rec2 _ _ _ ⟨_, _, call, _⟩
    bstep last hl
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bfrag allocD_bwp (by dlt) with e he
    refine .pure fun _ _ _ => ?_
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro o _ _ _ ⟨_, lo, _, out⟩
    refine ⟨by omega, lo, fun t => ?_⟩
    rw [out, hmore, maskOf_getLsbD_zero]
    unfold AbsorbStep
    by_cases z : V cnt.id = 0#64
    · have on : (b' && (V last.id).getLsbD 0) = true := by
        simp [t, hl, hmore, maskOf_not_eq, z]
      simpa [z, W.fromHashPtr] using he on
    · have on : (b' && (V more.id).getLsbD 0) = true := by simp [t, hmore, z]
      simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have e := ha on
      rw [hw on] at e
      refine ⟨e.2, _, (call on).1, rfl, hself, ?_, hq, e.1, rfl⟩
      dsimp only
      rw [hn, sh, hd, ho, ht]; rfl
  intro r2 _ _ _ ⟨_, _, hr2⟩
  refine SemBWP.step (withG_bwp (fun o m => o.id < m)
    (fun o => TmsWalk mem sponge ((dwAt 2).v V).a (V p.id) ((dwAt 2).v V).b
      (V cnt.id) (V o.id)) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep pair hpair
    bstep c18 e18
    bstep isCons con
    bstep c17 e17
    bstep isNil nil
    bstep valid ev
    bstep _unit ok
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bstep pp ep
    bstep args ea
    bfrag allocD_bwp (x := ⟨(dwAt 2).a, zero, zero, zero⟩) (by dlt) with sp hsp
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
    intro ret _ _ _ ⟨_, _, term, _⟩
    bstep val ev'
    bfrag readD_bwp (by wlt) with got eg
    bfrag readD_bwp (by wlt) with want ew
    refine (sameD_bwp (by dlt) (by dlt)).step ?_
    intro _ _ _ _ ⟨_, same⟩
    bstep inc ei
    bstep sh es'
    bstep next en
    bstep dest ed
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)).weaken ?_
    intro rec3 _ _ _ ⟨_, _, moreTerms, _⟩
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro o _ _ _ ⟨_, lo, _, out⟩
    refine ⟨by omega, lo, fun t => ?_⟩
    have tag : V pair.1.id = (mem (V p.id)).1 := (hpair t).1
    have cases' := ok t
    rw [ev, con, nil, e18, e17, tag, maskOf_or_maskOf, maskOf_getLsbD_zero,
      Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at cases'
    rw [out, con, tag, e18, maskOf_getLsbD_zero]
    rcases cases' with c | d
    · have on : (b' && (V isCons.id).getLsbD 0) = true := by simp [t, con, tag, e18, c]
      have child := (EvalCall.of_run (term on).1 rfl).child (hsp on) (ev' on).1.symm
      have a : V args.1.id = (mem (V p.id + 1#64)).1 := by rw [← ep]; exact (ea on).1
      have b : V args.2.id = (mem (V p.id + 1#64)).2 := by rw [← ep]; exact (ea on).2
      dsimp only [DW.v] at child
      rw [htm, a, hz] at child
      have rest := (moreTerms on).2 rfl hself
      simp only [List.map_cons, List.map_nil, dgAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at rest
      rw [en, es', ei, ho, h3, b, ed] at rest
      simp only [c, decide_true, ↓reduceIte]
      exact .cons c child ((eg on).symm.trans ((same on).trans (ew on))) (rest (pack_three _).1)
    · simp only [d, show (17#64 = 18#64) = False by decide,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact .nil d
  intro r3 _ _ _ ⟨_, _, hr3⟩
  bstep x ex
  bstep y ey
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, eo⟩
  have pack : V packed.id = V 0 := hpack.2
  have count : V cnt.id = V packed.id >>> 2 := hc
  rw [← pack, ← hp, eo, ey, ex]
  rw [count] at hr0 hr1 hr2 hr3
  rw [hm, h3] at h0 h1 h2 hthree
  rw [ho] at h1
  rw [ht] at h2
  constructor
  · intro m
    simpa [h0, h1, h2, m] using hr0 rfl (by rw [h0, m, maskOf_getLsbD_zero]; decide)
  · intro m
    simpa [h0, h1, h2, m] using hr1 rfl (by rw [h1, m, maskOf_getLsbD_zero]; decide)
  · intro m
    simpa [h0, h1, h2, m] using hr2 rfl (by rw [h2, m, maskOf_getLsbD_zero]; decide)
  · intro m
    simpa [h0, h1, h2, m] using hr3 rfl (by rw [hthree, m, maskOf_getLsbD_zero]; decide)

private theorem aux_step (hs : IsComp H Q sponge) {r : SRec} (h : BookSem agileBook mem sponge r)
    (ok : r.status = 0#64) (hid : r.region = 16#64) :
    AuxStep H Q mem sponge r.arg0 r.arg1 (dgAt r.carry 0) r.ret := by
  induction h with
  | mk r calls hr sub ih =>
  obtain ⟨src, hsrc, e, hl, rs, ret, _, st, log, valid⟩ := hr
  have se := agile_lookup auxLoopId _ rfl src hsrc (e.trans hid)
  subst src
  rw [← ret]
  refine Closing.meets_of_bwp auxLoopId "ssq_agile_loop" 1 4 auxLoopProg
    (mem := mem) (sponge := sponge) (K := fun r => BookSem agileBook mem sponge r ∧ WalkResult mem sponge r)
    (P := fun x y cs => AuxStep H Q mem sponge x y (dgAt cs 0)) ?_ _ _ _ _ rs hl (st.trans ok) ?_
  · intro x y cs _ v e h0 h1 hv
    have ha : (dwAt 2).v v = dgAt cs 0 := Dg.ext (hv 0 (by decide)) (hv 1 (by decide))
      (hv 2 (by decide)) (hv 3 (by decide))
    rw [← h0, ← h1, ← ha]
    exact aux_bwp hs
  · intro qr hqr
    refine ⟨valid qr hqr, fun c hc => ?_⟩
    have hmem : c ∈ calls := by
      rw [← log]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩
    exact ⟨sub c hmem, fun ok' id' => (ih c hmem ok' id').terms⟩

theorem auxLoop_terms (hs : IsComp H Q sponge) {r : SRec} (h : BookSem agileBook mem sponge r)
    (ok : r.status = 0#64) (hid : r.region = 16#64) (mode : r.arg0 &&& 3#64 = 3#64) :
    TmsWalk mem sponge (dgAt r.carry 0).a r.arg1 (dgAt r.carry 0).b (r.arg0 >>> 2) r.ret :=
  (aux_step hs h ok hid).terms mode

theorem eval_dec_count {x : Word} {k : Nat} (h : (x >>> 2).toNat = k + 1) :
    ((x >>> 2) - 1#64).toNat = k ∧ ((x >>> 2) - 1#64).toNat < 2 ^ 62 := by
  have := x.isLt
  rw [BitVec.toNat_sub, h]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [BitVec.toNat_ofNat]
  omega

/-- The sequence of digests absorbed by mode 2, in heap order. -/
def msgWords (mem : Heap) (base : Word) : Nat → List Dg
  | 0 => []
  | k + 1 => recAt mem base :: msgWords mem (base + 2#64) k

theorem auxLoop_absorb (hs : IsComp H Q sponge) {r : SRec} (h : BookSem agileBook mem sponge r)
    (ok : r.status = 0#64) (hid : r.region = 16#64) (mode : r.arg0 &&& 3#64 = 2#64) :
    recAt mem r.ret = chainFrom H (dgAt r.carry 0) (msgWords mem r.arg1 (r.arg0 >>> 2).toNat) ∧
      ChainIn H Q (dgAt r.carry 0) (msgWords mem r.arg1 (r.arg0 >>> 2).toNat) := by
  generalize cnt : (r.arg0 >>> 2).toNat = k
  induction k generalizing r with
  | zero =>
    have e := (aux_step hs h ok hid).absorb mode
    rw [AbsorbStep, ite_eq_left (BitVec.eq_of_toNat_eq cnt)] at e
    exact ⟨e, trivial⟩
  | succ k ih =>
    have e := (aux_step hs h ok hid).absorb mode
    have nz : r.arg0 >>> 2 ≠ 0#64 := fun z => by rw [z] at cnt; simp at cnt
    rw [AbsorbStep, ite_eq_right nz] at e
    obtain ⟨q, s, sub, ok', hid', packed, p, a, ret⟩ := e
    obtain ⟨lt, bound⟩ := eval_dec_count cnt
    obtain ⟨lo, hi⟩ := eval_pack _ 2#64 bound (by decide)
    have got := ih sub ok' hid' (by rw [packed, lo]) (by rw [packed, hi, lt])
    rw [p, a, ret] at got
    exact ⟨got.1, q, got.2⟩

theorem aux_lookup (hs : IsComp H Q sponge)
    {x p out : Word} (call : EvalCall mem sponge 16#64 x p out) (mode : x &&& 3#64 = 1#64) :
    regValue mem out = evalRegs mem p (x >>> 2).toNat := by
  generalize cnt : (x >>> 2).toNat = k
  induction k generalizing x p with
  | zero =>
    obtain ⟨r, sem, ok, id, ex, ep, er⟩ := call
    have e := (aux_step hs sem ok id).lookup (by rw [ex, mode])
    rw [ex, ep, er, LookupStep] at e
    by_cases z : p = 0#64
    · rw [ite_eq_left z] at e
      simp [z, evalRegs_zero, e, regValue, zerosC]
    rw [ite_eq_right z, ite_eq_left (BitVec.eq_of_toNat_eq cnt)] at e
    rw [e, evalRegs, ite_eq_right z]
  | succ k ih =>
    obtain ⟨r, sem, ok, id, ex, ep, er⟩ := call
    have e := (aux_step hs sem ok id).lookup (by rw [ex, mode])
    rw [ex, ep, er, LookupStep] at e
    by_cases z : p = 0#64
    · rw [ite_eq_left z] at e
      simp [z, evalRegs_zero, e, regValue, zerosC]
    have nz : x >>> 2 ≠ 0#64 := fun z => by rw [z] at cnt; simp at cnt
    rw [ite_eq_right z, ite_eq_right nz] at e
    obtain ⟨lt, bound⟩ := eval_dec_count cnt
    obtain ⟨lo, hi⟩ := eval_pack _ 1#64 bound (by decide)
    rw [evalRegs, ite_eq_right z]
    exact ih e lo (by rw [hi, lt])

theorem aux_loop_step (hs : IsComp H Q sponge) {x sp out : Word}
    (call : EvalCall mem sponge 16#64 x sp out) (mode : x &&& 3#64 = 0#64) :
    LoopStep mem sponge (x >>> 2) (recAt mem sp) out := by
  obtain ⟨r, sem, ok, id, ex, ep, er⟩ := call
  have e := (aux_step hs sem ok id).loop (by rw [ex, mode])
  rwa [ex, ep, er] at e

#assert_std_axioms eval_unpack EvalCall.of_run EvalCall.child childEval_bwp eval_pack pack_three auxLoop_terms auxLoop_absorb aux_lookup aux_loop_step

end PanZk.Zkvm.SolanaSquared.Agile
