-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonFinal
import PanZk.Zkvm.PublicHttpsJsonContract
import PanZk.Zkvm.PublicHttpsJsonDfa

/-! # A completed capture in region 28

After the first capture is closed, every later byte, including a second
field with the same name, leaves the output digest alone. This follows
through all the actual adjacent calls, including delimiter reprocessing.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg DW dwAt dgAt recAt muxD)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 14000000

variable {mem : Heap} {sp : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}

private theorem pushed {x : Word} (a : Agree V (es.push x)) :
    V es.vals.length = x := by
  rw [a es.vals.length (by simp [ESt.push, ESt.pushAll])]
  simp [ESt.push, ESt.pushAll, ESt.v]

/-- Inactive conjuncts make the other wire irrelevant. -/
private theorem offAnd {x y : W .mask}
    (off : (x.id < n ∧ (V x.id).getLsbD 0 = false) ∨ (y.id < n ∧ (V y.id).getLsbD 0 = false)) :
    SemBWP mem sp CallOk V g gv n es (x &&w y)
      (fun o n' _ => o.id < n' ∧ (V o.id).getLsbD 0 = false) := by
  refine ⟨?_⟩
  intro len _ _ ag _ _
  change Agree V (es.push (es.v x.id &&& es.v y.id)) at ag
  have look : ∀ i < n, es.v i = V i :=
    fun i hi => ((Agree.of_extends ⟨[_], rfl⟩ ag) i (len ▸ hi)).symm
  refine ⟨Nat.lt_succ_self n, ?_⟩
  change (V n).getLsbD 0 = false
  have val := pushed ag
  rw [len] at val
  rw [val, BitVec.getLsbD_and]
  rcases off with ⟨h, e⟩ | ⟨h, e⟩
  · rw [look _ h, e, Bool.false_and]
  · rw [look _ h, e, Bool.and_false]

private theorem offOr {x y : W .mask} (bx : x.id < n) (by' : y.id < n)
    (hx : (V x.id).getLsbD 0 = false) (hy : (V y.id).getLsbD 0 = false) :
    SemBWP mem sp CallOk V g gv n es (x ||w y)
      (fun o n' _ => o.id < n' ∧ (V o.id).getLsbD 0 = false) := by
  refine (SemBWP.of_semWP (wp_orW bx by')).weaken ?_
  intro o _ _ _ ⟨_, bo, _, vo⟩
  exact ⟨bo, by rw [vo, BitVec.getLsbD_or, hx, hy]; rfl⟩

private theorem offMux {c : W .mask} {x y : U} (bc : c.id < n) (by' : y.id < n)
    (hc : (V c.id).getLsbD 0 = false) :
    SemBWP mem sp CallOk V g gv n es (muxW c x y)
      (fun o n' _ => o.id < n' ∧ V o.id = V y.id) := by
  refine ⟨?_⟩
  intro len _ _ ag _ _
  change Agree V (es.push (if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id)) at ag
  have look : ∀ i < n, es.v i = V i :=
    fun i hi => ((Agree.of_extends ⟨[_], rfl⟩ ag) i (len ▸ hi)).symm
  refine ⟨Nat.lt_succ_self n, ?_⟩
  have val := pushed ag
  rw [len, look _ bc, hc, ite_eq_right (by decide), look _ by'] at val
  exact val

private theorem offDigest {c : W .mask} {x y : DW} (bc : c.id < n) (by' : y.Lt n)
    (hc : (V c.id).getLsbD 0 = false) :
    SemBWP mem sp CallOk V g gv n es (muxD c x y)
      (fun o n' _ => o.Lt n' ∧ o.v V = y.v V) := by
  unfold muxD
  obtain ⟨ha, hb, hd, he⟩ := by'
  refine (offMux bc ha hc).step ?_
  intro a _ _ _ ⟨_, va⟩
  refine (offMux (by omega) (by omega) hc).step ?_
  intro b _ _ _ ⟨_, vb⟩
  refine (offMux (by omega) (by omega) hc).step ?_
  intro d _ _ _ ⟨_, vd⟩
  refine (offMux (by omega) (by omega) hc).step ?_
  intro e _ _ _ ⟨_, ve⟩
  refine SemBWP.pure fun _ _ _ => ⟨by constructor <;> dsimp <;> omega, ?_⟩
  simp only [DW.v, va, vb, vd, ve]

local macro "closedSkip" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

local macro "offLeft" h:ident w:ident e:ident : tactic => `(tactic| (
  refine (offAnd (.inl ⟨by jsonIdx, $h⟩)).step ?_
  intro $w _ _ _ ⟨_, $e⟩))

local macro "offRight" h:ident w:ident e:ident : tactic => `(tactic| (
  refine (offAnd (.inr ⟨by jsonIdx, $h⟩)).step ?_
  intro $w _ _ _ ⟨_, $e⟩))

local macro "offBoth" h:ident k:ident w:ident e:ident : tactic => `(tactic| (
  refine (offOr (by jsonIdx) (by jsonIdx) $h $k).step ?_
  intro $w _ _ _ ⟨_, $e⟩))

variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked} {r : SRec}

/-- A successful continuation starting at a closed capture checks
precisely the accumulated digest at that point. -/
theorem closed_via {valid : SRec → Prop} (ind : ScannerInduction cell mem sp valid) (hs : IsComp H Q sp)
    (hd : valid r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    r.carry.getD 10 0#64 = 2#64 →
      recAt mem (BitVec.ofNat 64 cell) = dgAt r.carry 17 := by
  refine ind hd hr ok (fun x => x.carry.getD 10 0#64 = 2#64 →
    recAt mem (BitVec.ofNat 64 cell) = dgAt x.carry 17) ?_
  intro x run reg status V es v0 v1 vc
  by_cases done : x.carry.getD 10 0#64 = 2#64
  case neg => exact after_checks fun e => (done e).elim
  by_cases eof : x.arg0 = x.arg1
  · refine after_checks fun _ => ?_
    have q := EndCheck.digest (end_via ind hs run reg status eof)
    rw [ite_eq_right (fun h => absurd (done.symm.trans h.2.1) (by decide))] at q
    exact q
  jsonInputs
  jsonLit zero vz 0
  jsonLit one v1' 1
  jsonLit two v2 2
  jsonLit three v3 3
  jsonLit four v4 4
  jsonLit five v5 5
  jsonLit six v6 6
  jsonLit seven v7 7
  mstep eq he
  mstep ne hn
  refine (checkEof_bwp hs (by omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by constructor <;> dsimp [dwAt] <;> omega)
    (by dsimp; omega) vz v1' v2 v4 v5).step ?_
  intro ⟨sk, st4, st5, found⟩ n₀ _ _ ⟨_, _, _, _, bf, _, _, _, vf, _⟩
  dsimp only at bf vf ⊢
  have wires : 25 ≤ n₀ := by omega
  have inputs (i : Nat) (small : i < 25) : i < n₀ := Nat.lt_of_lt_of_le small wires
  have startD : (dwAt 19).Lt n₀ := by constructor <;> dsimp [dwAt] <;> omega
  have live : (V ne.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    simp [hn, he, v0, v1, eof]
  have twoNow := (vc 10 (by decide)).trans done
  have inactive : (V found.id).getLsbD 0 = false := by
    rw [vf, maskOf_getLsbD_zero]
    exact decide_eq_false (by rw [twoNow]; decide)
  iterate 3 closedSkip -- byte, increment and class
  iterate 6 closedSkip -- state masks
  iterate 13 closedSkip -- segment and frame
  try dsimp only
  iterate 8 closedSkip -- whitespace and active
  iterate 4 closedSkip -- state zero and both depth tests
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (inputs 12 (by decide)) (by jsonIdx))
    (by jsonIdx))).step ?_
  intro empty _ _ _ ⟨_, _, _, ve⟩
  have nonempty : (V empty.id).getLsbD 0 = false := by
    rw [ve, maskOf_getLsbD_zero, vz]
    exact decide_eq_false (by rw [twoNow]; decide)
  offRight nonempty eligible noEligible
  offRight noEligible start noStart
  offBoth noStart inactive cap noCap
  iterate 13 closedSkip -- rest of state zero
  iterate 24 closedSkip -- key or end, element or end
  iterate 51 closedSkip -- string
  try dsimp only
  iterate 6 closedSkip -- scalar
  iterate 14 closedSkip -- after value
  iterate 2 closedSkip -- colon
  try dsimp only
  offRight noCap onZero noZero
  iterate 8 closedSkip -- remaining emitting states
  offLeft inactive other noOther
  offLeft inactive ws noWs
  offBoth noZero noOther nonWS noNonWS
  offBoth noNonWS noWs emit noEmit
  iterate 6 closedSkip -- byte and buffer computations
  offLeft noEmit fill noFill
  offLeft noFill push noPush
  closedSkip -- disabled hash
  refine (offDigest (by jsonIdx) (startD.mono (by jsonIdx)) noPush).step ?_
  intro acc n₁ _ _ ⟨ba, va⟩
  iterate 5 closedSkip -- scratch word and counters
  iterate 2 closedSkip -- close and depth
  offLeft inactive container noContainer
  closedSkip
  offLeft noContainer fc noFc
  offLeft inactive str noStr
  closedSkip
  offLeft noStr fs noFs
  offLeft inactive scalar noScalar
  closedSkip
  offLeft noScalar fn' noFn
  offBoth noFc noFs pair noPair
  offBoth noPair noFn finish noFinish
  iterate 3 closedSkip -- length check, remainder and nonzero
  offLeft noFinish partial' noPartial
  closedSkip
  offLeft noPartial flush noFlush
  closedSkip -- disabled flush
  refine (offDigest (by jsonIdx) (ba.mono (by jsonIdx)) noFlush).step ?_
  intro out n₂ _ _ ⟨bo, vo⟩
  iterate 3 closedSkip
  refine (offMux (by jsonIdx) (Nat.lt_of_lt_of_le (inputs 12 (by decide)) (by jsonIdx)) noStart).step ?_
  intro same _ _ _ ⟨_, unchanged⟩
  refine (offMux (by jsonIdx) (by jsonIdx) noFinish).step ?_
  intro found' _ _ _ ⟨_, foundV⟩
  repeat jsonBeforeSelf
  jsonLit selfW selfV ridJsonExtract
  refine bwp_withGuard_bind (by jsonIdx) fun _ n' es' _ _ => ?_
  refine (adjacent_bwp (by rw [live]; rfl)).weaken ?_
  intro _ _ _ _ ⟨child, ih, cr, cs, _, cc, look⟩
  refine SemBWP.pure fun _ _ _ _ => ?_
  rw [look selfW.id (by jsonIdx), selfV] at cr
  have nextDone : child.carry.getD 10 0#64 = 2#64 := by
    rw [cc]
    change es'.v found'.id = _
    rw [look found'.id (by jsonIdx), foundV, unchanged]
    exact twoNow
  refine (ih cr cs nextDone).trans ?_
  rw [cc]
  change out.v es'.v = _
  have le : n₂ ≤ n' := by omega
  have eqD : out.v es'.v = out.v V := by
    have b := bo.mono le
    simp only [DW.v, look _ b.a, look _ b.b, look _ b.c, look _ b.d]
  rw [eqD, vo, va]
  exact Dg.ext (vc 17 (by decide)) (vc 18 (by decide)) (vc 19 (by decide)) (vc 20 (by decide))

theorem closed_digest (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    r.carry.getD 10 0#64 = 2#64 →
      recAt mem (BitVec.ofNat 64 cell) = dgAt r.carry 17 :=
  closed_via (book_induction hb) hs hd hr ok

#assert_std_axioms closed_via closed_digest
#print axioms closed_digest

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
