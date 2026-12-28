-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalAux
import PanZk.Zkvm.SolanaSquaredAgileAlu
import PanZk.Zkvm.SolanaSquaredAgileAluMul
import PanZk.Zkvm.SolanaSquaredAgileSignature

/-! # What a call of region 14 computed

The tape table has eight entries. The register list, operands and signature
hints are the ones read through the heap of the accepted call.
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

/- The read fragment of `evalTmProg` uses eight headers where the compiled
wallet's `rdM` uses six. Both tests compare the entire 256-bit index. -/
private def evalRd (e : PEnv) (t i : DW) : SemM DW := do
  let eight ← constW 8#64
  let okT ← belowM t eight
  let ts ← muxW okT t.a e.zero
  let ta ← e.tb +w ts
  let (base, len) ← consReadW ta.toConsPtr
  let okI ← belowM i len
  let is ← muxW okI i.a e.zero
  let off ← shlW is 1
  let addr ← base +w off
  let v ← readD addr
  let ok ← okT &&w okI
  muxD ok v e.z

private theorem evalRd_bwp {CallOk : SRec → Prop} {e : PEnv} (he : e.Ok V n) {t i : DW} (ht : t.Lt n) (hi : i.Lt n) :
    SemBWP mem sponge CallOk V g b n es (evalRd e t i) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (b = true → (o.v V).nat = evalTape mem (V e.tb.id) (t.v V).nat (i.v V).nat)) := by
  have := he.tb
  have := he.zero
  have := ht.a
  have := hi.a
  unfold evalRd
  bstep eight h0
  bfrag belowM_bwp (ht.mono (by omega)) (by wlt) with okT h1
  bstep ts h2
  bstep ta h3
  bstep c h4
  bfrag belowM_bwp (hi.mono (by omega)) (by wlt) with okI h5
  bstep ix h6
  bstep off h7
  bstep addr h8
  bfrag readD_bwp (by wlt) with v h9
  bstep ok h10
  refine (muxD_bwp (by wlt) (by dlt) (he.z.1.mono (by omega))).weaken ?_
  intro o _ _ _ ⟨_, lo, h11⟩
  refine ⟨by omega, lo, fun tt => ?_⟩
  have h1 : (V okT.id).getLsbD 0 = decide ((t.v V).nat < 8) := by rw [h1, h0]; rfl
  have h4 : V c.1.id = (mem (V ta.id)).1 ∧ V c.2.id = (mem (V ta.id)).2 := h4 tt
  have h7 : V off.id = V ix.id <<< 1 := h7
  by_cases a : (t.v V).nat < 8
  · have e2 : V ts.id = BitVec.ofNat 64 (t.v V).nat := by
      rw [h2, h1, decide_eq_true a, ofNat_nat]; exact ite_eq_left rfl
    rw [h3, e2] at h4
    rw [h4.2] at h5
    by_cases b : (i.v V).nat < (mem (V e.tb.id + BitVec.ofNat 64 (t.v V).nat)).2.toNat
    · have e6 : V ix.id = BitVec.ofNat 64 (i.v V).nat := by
        rw [h6, h5, decide_eq_true b, ofNat_nat]; exact ite_eq_left rfl
      have k : (V ok.id).getLsbD 0 = true := by
        simp only [h10, BitVec.getLsbD_and, h1, h5, a, b, decide_true, Bool.and_self]
      dsimp only [evalTape]
      rw [ite_eq_left a, ite_eq_left b, h11, ite_eq_left k, h9 tt, h8, h4.1, h7, e6]
    · have k : (V ok.id).getLsbD 0 = false := by
        simp only [h10, BitVec.getLsbD_and, h5, b, decide_false, Bool.and_false]
      dsimp only [evalTape]
      rw [ite_eq_left a, ite_eq_right b, h11, k, he.z.2]
      exact nat_zero
  · have k : (V ok.id).getLsbD 0 = false := by
      simp only [h10, BitVec.getLsbD_and, h1, a, decide_false, Bool.false_and]
    dsimp only [evalTape]
    rw [ite_eq_right a, h11, k, he.z.2]
    exact nat_zero


/-- The value behind a returned value pointer. -/
def TermChild (mem : Heap) (sponge : SpongeRel) (p tb rp : Word) (v : Dg) : Prop :=
  ∃ vp, ChildEval mem sponge 14#64 p tb rp vp ∧ recAt mem vp = v

/-- Read the four returned limbs at exactly the child's value pointer. -/
theorem ChildEval.term {p tb rp vp : Word} {v : Dg}
    (call : ChildEval mem sponge 14#64 p tb rp vp) (value : recAt mem vp = v) :
    TermChild mem sponge p tb rp v :=
  ⟨vp, call, value⟩

private theorem termChild_bwp {k p tb rp hp z : W .u64}
    (id : V k.id = 14#64) (hk : k.id < n) (hp' : p.id < n) (ht : tb.id < n)
    (hr : rp.id < n) (hh : hp.id < n) (hz : z.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g b n es (do
      let sp ← hashAllocW tb rp hp z
      let r ← callW k p sp.fromHashPtr
      let (vp, nhp) ← consReadW r.toConsPtr
      let v ← readD vp
      pure (v, nhp)) (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.id < n') ∧
        (b = true → TermChild mem sponge (V p.id) (V tb.id) (V rp.id) (o.1.v V))) := by
  bfrag allocD_bwp (x := ⟨tb, rp, hp, z⟩) ⟨ht, hr, hh, hz⟩ with sp st
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
  intro r _ _ _ ⟨_, _, call, _⟩
  bstep o read
  bfrag readD_bwp (by wlt) with v val
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t => ?_⟩
  have child := (EvalCall.of_run (call t) rfl).child (st t) (read t).1.symm
  dsimp only at child
  rw [id] at child
  exact child.term (val t).symm

local macro "agValue" id:ident " with " v:ident hp:ident lt:ident h:ident : tactic => `(tactic| (
  refine (termChild_bwp $id (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨$v, $hp⟩ _ _ _ ⟨_, ⟨$lt, _⟩, $h⟩
  dsimp only at *))

structure BinResult (H : Comp) (Q : Asked) (mem : Heap) (tb tag aux : Word) (a d : Dg) (v : Nat) : Prop where
  rd : tag = 2#64 → v = evalTape mem tb a.nat d.nat
  hash : tag = 3#64 → v = bookH H Q a.nat d.nat
  add : tag = 4#64 → v = a.nat + d.nat
  mul : tag = 5#64 → v = a.nat * d.nat
  op : tag = 6#64 → v = alu64 (aux &&& 255#64).toNat a.nat d.nat

def BinTag (t : Word) : Prop := t = 2#64 ∨ t = 3#64 ∨ t = 4#64 ∨ t = 5#64 ∨ t = 6#64

structure TmStep (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) (p tb rp : Word) (v : Nat) : Prop where
  lit : (mem p).1 = 0#64 → v = (recAt mem (p + 2#64)).nat
  reg : (mem p).1 = 1#64 → ∃ vp, EvalCall mem sponge 16#64 (((mem p).2 <<< 2) ||| 1#64) rp vp ∧ v = regValue mem vp
  bin : BinTag (mem p).1 → ∃ a d, TermChild mem sponge (mem (p + 1#64)).1 tb rp a ∧
    TermChild mem sponge (mem (p + 1#64)).2 tb rp d ∧ BinResult H Q mem tb (mem p).1 (mem p).2 a d v
  sig : (mem p).1 = 7#64 → ∃ k m r s, TermChild mem sponge (mem (p + 1#64)).1 tb rp k ∧
    TermChild mem sponge (mem (p + 1#64)).2 tb rp m ∧ TermChild mem sponge (mem (p + 2#64)).1 tb rp r ∧
    TermChild mem sponge (mem (p + 2#64)).2 tb rp s ∧ v = (bookInterp H Q).sg k.nat m.nat r.nat s.nat
  ext : (mem p).1 = 8#64 → v = 0


set_option maxHeartbeats 6000000 in
private theorem tm_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V ⟨2⟩ true 3 es evalTmProg
      (fun o _ _ => TmStep H Q mem sponge (V 0) (recAt mem (V 1)).a (recAt mem (V 1)).b
        (recAt mem (mem (V o.id)).1).nat) := by
  unfold evalTmProg
  bstep p hp
  bfrag arg1W_bwp (by wlt) with state hstate
  bstep zero hz
  bstep one ho
  bstep self selfId
  bstep aux auxId
  refine (bwp_hashReadW (by wlt)).step ?_
  intro ⟨tb, rp, hint, pad⟩ _ _ _ ⟨_, _, _, _, _, read, _⟩
  dsimp only at *
  bstep header hhead
  bstep maxTag hmax
  bfrag requireLeW_bwp (by wlt) (by wlt) with _hi high
  bstep p1 hp1
  bstep p2 hp2
  bfrag evalTag_bwp 0 (by wlt) with is0 t0
  bfrag evalTag_bwp 1 (by wlt) with is1 t1
  bfrag evalTag_bwp 2 (by wlt) with is2 t2
  bfrag evalTag_bwp 3 (by wlt) with is3 t3
  bfrag evalTag_bwp 4 (by wlt) with is4 t4
  bfrag evalTag_bwp 5 (by wlt) with is5 t5
  bfrag evalTag_bwp 6 (by wlt) with is6 t6
  bfrag evalTag_bwp 7 (by wlt) with is7 t7
  bfrag aluOr_bwp (by wlt) (by agCarry) with isBin tbin
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by wlt)).weaken ?_
  intro lit _ _ _ ⟨_, litLt, hlit⟩
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => ∃ vp, EvalCall mem sponge 16#64 (((V header.2.id) <<< 2) ||| 1#64) (V rp.id) vp ∧
      (o.v V).nat = regValue mem vp) (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep sh esh
    bstep mode em
    refine (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)).step ?_
    intro vp _ _ _ ⟨_, _, call, _⟩
    bstep ok eok
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (readD_bwp (by wlt)).weaken ?_
    intro w _ _ _ ⟨_, lw, ew⟩
    refine (muxD_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, lo, e⟩
    refine ⟨by omega, lo, fun t => ⟨V vp.id, ⟨_, call t, rfl, auxId, ?_, rfl, rfl⟩, ?_⟩⟩
    · dsimp only; rw [em, esh, ho]; rfl
    · rw [e]
      by_cases z : V vp.id = 0#64
      · simp only [regValue, z, ↓reduceIte, eok, ne_eq, not_true_eq_false, decide_false,
          maskOf_getLsbD_zero, Bool.false_eq_true, DW.v, hz]; rfl
      · have on : (V ok.id).getLsbD 0 = true := by simp [eok, z]
        rw [ite_eq_left on, ew (by simp [t, on]), regValue, ite_eq_right z]
  intro reg _ _ _ ⟨_, regLt, hreg⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.Lt m ∧ o.2.id < m)
    (fun o => ∃ a d, TermChild mem sponge (mem (V p1.id)).1 (V tb.id) (V rp.id) a ∧
      TermChild mem sponge (mem (V p1.id)).2 (V tb.id) (V rp.id) d ∧
      BinResult H Q mem (V tb.id) (V header.1.id) (V header.2.id) a d (o.1.v V).nat)
    (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep args children
    agValue selfId with a hint1 la ha
    agValue selfId with d hint2 ld hd
    have la0 := la.a
    have ld0 := ld.a
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (evalRd_bwp (e := ⟨tb, hint, zero, one⟩)
      ⟨by wlt, by wlt, by wlt, by wlt, hz, ho⟩ (la.mono (by omega)) (ld.mono (by omega))).weaken ?_
    intro rd _ _ _ ⟨_, lrd, erd⟩
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
    intro hash _ _ _ ⟨_, lhash, ehash⟩
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (add256M_bwp (e := ⟨tb, hint, zero, one⟩)
      ⟨by wlt, by wlt, by wlt, by wlt, hz, ho⟩ (by dlt) (by dlt)).weaken ?_
    intro add _ _ _ ⟨_, ladd, eadd⟩
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    refine (mul256_call_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
    intro mul _ _ _ ⟨_, lmul, emul⟩
    refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
    bstep mask emask
    bstep op eop
    refine (alu64M_bwp (by wlt) hz (by wlt) ho (by wlt) (by wlt) (by wlt)).weaken ?_
    intro alu _ _ _ ⟨_, lval, ealu⟩
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m5 e5
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m4 e4
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m3 e3
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m2 e2
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t => ?_⟩
    have left := ha t
    have right := hd t
    rw [(children t).1] at left
    rw [(children t).2] at right
    refine ⟨_, _, left, right, ?_⟩
    dsimp only
    rw [e2, e3, e4, e5]
    simp only [t, t2, t3, t4, t5, t6, maskOf_getLsbD_zero, Bool.true_and,
      decide_eq_true_eq] at erd ehash eadd emul ealu ⊢
    constructor
    · intro h; simpa [h] using erd h
    · intro h
      obtain ⟨val, q⟩ := ehash h
      simpa [h, bookH_cell q] using congrArg Dg.nat val
    · intro h; simpa [h] using eadd h
    · intro h; simpa [h] using emul h
    · intro h
      simpa [h, eop, emask, alu64, ofNat_nat, DW.v] using ealu h
  intro bin _ _ _ ⟨_, ⟨binLt, _⟩, hbin⟩
  refine SemBWP.step (withG_bwp (fun o m => o.1.Lt m ∧ o.2.id < m)
    (fun o => ∃ k m r s, TermChild mem sponge (mem (V p1.id)).1 (V tb.id) (V rp.id) k ∧
      TermChild mem sponge (mem (V p1.id)).2 (V tb.id) (V rp.id) m ∧
      TermChild mem sponge (mem (V p2.id)).1 (V tb.id) (V rp.id) r ∧
      TermChild mem sponge (mem (V p2.id)).2 (V tb.id) (V rp.id) s ∧
      (o.1.v V).nat = (bookInterp H Q).sg k.nat m.nat r.nat s.nat)
    (by wlt) ?_) ?_
  · intro g' b' n' es' _ _
    bstep km children
    bstep rs rest
    agValue selfId with k hint1 lk hk
    agValue selfId with m hint2 lm hm
    agValue selfId with r hint3 lr hr
    agValue selfId with s hint4 ls hs'
    have lr0 := lr.a
    bstep pointers ptr
    bstep h5 e5
    bstep salt esalt
    refine (signedAgileM_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) hz).step ?_
    intro _ _ _ _ ⟨_, signed⟩
    bstep h6 e6
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t => ?_⟩
    have a := hk t
    have d := hm t
    have e := hr t
    have f := hs' t
    rw [(children t).1] at a
    rw [(children t).2] at d
    rw [(rest t).1] at e
    rw [(rest t).2] at f
    refine ⟨_, _, _, _, a, d, e, f, ?_⟩
    simp only [DW.v, ho, hz, nat_word]
    symm
    apply sg_val
    rw [cellOf_nat, cellOf_nat, ← nat_low]
    exact signed t
  intro sig _ _ _ ⟨_, ⟨sigLt, _⟩, hsig⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m7 em7
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mb emb
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m1 em1
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m0 em0
  bstep hsig' ehs
  bstep hout ehout
  bfrag allocD_bwp (by dlt) with vp vpVal
  bstep ret result
  refine .pure fun _ _ _ => ?_
  have tag : V header.1.id = (mem (V 0)).1 := by
    rw [hhead.1]; exact congrArg (fun p => (mem p).1) hp.2
  have count : V header.2.id = (mem (V 0)).2 := by
    rw [hhead.2]; exact congrArg (fun p => (mem p).2) hp.2
  have next : V p1.id = V 0 + 1#64 := hp1.trans (congrArg (· + 1#64) hp.2)
  have nex2 : V p2.id = V 0 + 2#64 := hp2.trans (congrArg (· + 2#64) hp.2)
  have a : V tb.id = (recAt mem (V 1)).a := by rw [← hstate]; exact (read rfl).1
  have d : V rp.id = (recAt mem (V 1)).b := by rw [← hstate]; exact (read rfl).2.1
  change TmStep _ _ _ _ _ _ _ (recAt mem (mem (V ret.id)).1).nat
  rw [result]
  dsimp only [W.fromHashPtr]
  rw [vpVal, em0, em1, emb, em7]
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := Dg.ext hz hz hz hz
  simp only [z, tbin, List.foldl_cons, List.foldl_nil, t0, t1, t2, t3, t4, t5, t6, t7, tag, count, next, nex2,
    a, d, maskOf_or_maskOf, maskOf_getLsbD_zero, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
    or_assoc] at hlit hreg hbin hsig ⊢
  constructor
  · intro h; simpa [h] using congrArg Dg.nat (hlit h)
  · intro h; simpa [h] using hreg trivial h
  · intro h
    have hb := hbin trivial h
    rcases h with h | h | h | h | h <;> simpa [h] using hb
  · intro h; simpa [h] using hsig trivial h
  · intro h; simp [h, nat_zero]

theorem evalTm_step (hs : IsComp H Q sponge) {p tb rp : Word} {v : Dg}
    (call : TermChild mem sponge p tb rp v) : TmStep H Q mem sponge p tb rp v.nat := by
  obtain ⟨vp, ⟨sp, ret, ⟨r, sem, ok, id, x, y, o⟩, ht, hr, ho⟩, ev⟩ := call
  have e := eval_unpack sem ok evalTmId "ssq_agile_tm" 0 evalTmProg id rfl
    (fun p sp _ ret => TmStep H Q mem sponge p (recAt mem sp).a (recAt mem sp).b
      (recAt mem (mem ret).1).nat)
    (by intro x y _ _ v e h0 h1 _; rw [← h0, ← h1]; exact tm_bwp hs)
  rwa [x, y, o, ht, hr, ho, ev] at e

#assert_std_axioms ChildEval.term evalTm_step

end PanZk.Zkvm.SolanaSquared.Agile
