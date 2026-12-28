-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonStep

/-! # The final scanner lane

Along every accepting derivation the response base, pinned path,
length word, and quota at EOF are the original caller's. In particular
the final partial-word test cannot change to a different quota.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked}
  {mem : Heap} {sp : SpongeRel} {r : SRec}

/-- Project an adjacent call before identifying the values of the
dynamically computed wires. `es.v` gives the actual queried arguments. -/
theorem adjacent_bwp {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {gv : Bool} {n : Nat} {es : ESt} {callee a0 a1 : U} {cs : List U}
    (live : gv = true) :
    SemBWP mem sp CallOk V g gv n es (callNextW callee a0 a1 cs)
      (fun _ _ _ => ∃ child, CallOk child ∧ child.region = es.v callee.id ∧
        child.status = 0#64 ∧ child.arg1 = es.v a1.id ∧ child.carry = (cs.map W.id).map es.v ∧
        ∀ i < n, es.v i = V i) := by
  refine ⟨?_⟩
  intro hlen hg hgv ag st log
  let op := SOp.call g.id callee.id a0.id a1.id (cs.map W.id) true
  let after := estep es op
  change Agree V after at ag
  change after.status = 0#64 at st
  have look : ∀ i < n, es.v i = V i := fun i hi =>
    ((Agree.of_extends (estep_vals_len_and_extends es op rfl).2 ag) i (hlen ▸ hi)).symm
  have good := estep_status_zero es op st
  have active : es.runs (es.v g.id) = true := by
    simp only [ESt.runs, good, decide_true, Bool.true_and, look _ hg, hgv, live]
  let q := Query.call (es.v callee.id) (es.v a0.id) (es.v a1.id) es.fuel ((cs.map W.id).map es.v)
  have result : after = ({ es.ask q with
      fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).push (es.reply.getD 0 0#64) := by
    simp only [after, op, estep, callOp, active, ite_true, q]
  have memQ : (q, es.reply) ∈ after.log := by
    rw [result]
    exact List.mem_append_right _ List.mem_cons_self
  have c := (log (q, es.reply) memQ).2 _ rfl
  rw [result] at st
  exact ⟨_, c, rfl, st, rfl, rfl, look⟩

/-- The data common to all adjacent lanes, in the order of their wires. -/
def header (x : SRec) : Word × Word × Word × Word × Word × Word :=
  (x.arg1, x.carry.getD 0 0#64, x.carry.getD 5 0#64, x.carry.getD 6 0#64,
    x.carry.getD 15 0#64, x.carry.getD 16 0#64)

open Lean Meta Elab Tactic in
elab "jsonBeforeSelf" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do throwError "expected scanner WP"
  let term := tgt.getAppArgs[9]!.consumeMData.headBeta
  unless term.isAppOfArity ``Bind.bind 6 do
    evalTactic (← `(tactic| dsimp only))
    return
  let op := term.getAppArgs[4]!.consumeMData
  if op.getAppFn.isConstOf ``lit && (op.find? (·.isConstOf ``ridJsonExtract)).isSome then
    throwError "self"
  evalTactic (← `(tactic| (
    refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
    intro _ _ _ _ _)))

/-- Induction follows actual adjacent calls. An accepting outer call
reaches an accepting EOF call, with the same immutable input words. -/
theorem final_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    ∃ f, BookSem big mem sp f ∧ f.region = 28#64 ∧ f.status = 0#64 ∧
      f.arg0 = f.arg1 ∧ header f = header r ∧
      endAt H Q (recAt mem (BitVec.ofNat 64 cell)) f.carry := by
  refine induct_run hb hd hr ok (fun x => ∃ f, BookSem big mem sp f ∧
    f.region = 28#64 ∧ f.status = 0#64 ∧ f.arg0 = f.arg1 ∧ header f = header x ∧
    endAt H Q (recAt mem (BitVec.ofNat 64 cell)) f.carry) ?_
  intro x run reg status V es v0 v1 vc
  by_cases eof : x.arg0 = x.arg1
  · exact ⟨fun _ _ _ _ _ _ => ⟨x, run, reg, status, eof, rfl, eof_of_run hb hs run reg status eof⟩⟩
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
  have live : (V ne.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    simp [hn, he, v0, v1, eof]
  repeat jsonBeforeSelf
  jsonLit selfW hself ridJsonExtract
  refine bwp_withGuard_bind (by omega) fun _ n' es' _ _ => ?_
  refine (adjacent_bwp (by rw [live]; rfl)).weaken ?_
  intro _ _ _ _ ⟨child, ih, cr, cs, ca, cc, look⟩
  refine SemBWP.pure fun _ _ _ => ?_
  rw [cr, look selfW.id (by omega), hself] at ih
  obtain ⟨f, run', reg', ok', end', hdr, check⟩ := ih rfl cs
  refine ⟨f, run', reg', ok', end', hdr.trans ?_, check⟩
  unfold header
  rw [ca, cc]
  change (es'.v 1, es'.v (2+0), es'.v (2+5), es'.v (2+6), es'.v (2+15), es'.v (2+16)) = _
  have many : 25 ≤ n' := by omega
  have input (i : Nat) (small : i < 25) := look i (Nat.lt_of_lt_of_le small many)
  rw [input 1 (by decide), input (2+0) (by decide), input (2+5) (by decide), input (2+6) (by decide),
    input (2+15) (by decide), input (2+16) (by decide), v1, vc 0 (by decide), vc 5 (by decide),
    vc 6 (by decide), vc 15 (by decide), vc 16 (by decide)]

#assert_std_axioms adjacent_bwp final_of_run
#print axioms final_of_run

/-- What is checked at EOF with the entry's original path, value length,
and quota. The header here is the literal input to both existing calls. -/
theorem final_initial (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {base p segments count room len : Word} {acc : Book.Dg}
    (args : r.carry = initialCarry base p segments count room len acc) :
    ∃ f, BookSem big mem sp f ∧ f.region = 28#64 ∧ f.status = 0#64 ∧
      f.arg0 = r.arg1 ∧ f.arg1 = r.arg1 ∧ f.carry.getD 0 0#64 = base ∧
      f.carry.getD 5 0#64 = p ∧ f.carry.getD 6 0#64 = segments ∧
      f.carry.getD 15 0#64 = room ∧ f.carry.getD 16 0#64 = len ∧
      EndCheck H Q (recAt mem (BitVec.ofNat 64 cell))
        (f.carry.getD 1 0#64) (f.carry.getD 3 0#64) (f.carry.getD 10 0#64)
        (f.carry.getD 12 0#64) (f.carry.getD 13 0#64) (f.carry.getD 14 0#64)
        room len (Book.dgAt f.carry 17) (f.carry.getD 21 0#64) := by
  obtain ⟨f, run, reg, status, pos, hdr, finished⟩ := final_of_run hb hs hd hr ok
  unfold header at hdr
  rw [args] at hdr
  simp only [Prod.mk.injEq] at hdr
  obtain ⟨a, b, q, k, quota, length⟩ := hdr
  change f.carry.getD 15 0#64 = room at quota
  change f.carry.getD 16 0#64 = len at length
  refine ⟨f, run, reg, status, pos.trans a, a, b, q, k, quota, length, ?_⟩
  rw [← quota, ← length]
  exact finished

#assert_std_axioms final_initial
#print axioms final_initial

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
