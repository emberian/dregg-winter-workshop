-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryMoves
import PanZk.Zkvm.SolanaSquaredAgileEvalState

/-!
# The initial view and the state translated by Improve

The accepted entry gives the child calls, their common tape, and the AST
openings used by the certificate requests. Naming the expressions still
requires the independent syntax and the absence of a hash event on those
queries. The general result uses the actual eight tapes. The last section
connects it to the verifier's state semantics for tape-zero programs.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B Nm)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (HashEvent)
open PanZk.ZkLean.AgileVerifierEnv (tmE fmE tmsE)
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Sponge64} {Q : Block64 → Prop}
  {rec : SRec} {a b pre post key : Dg} {im new : Impl} {ts : Tms}

/-- There are exactly three terms, even if the key itself is zero. -/
structure InitialView (I : Interp) (tp : Nat → Nat → Nat) (im : Impl) (post key : Dg) : Prop where
  commitment : post.nat = im.com.eval I tp zerosC
  invariant : im.inv.check I tp zerosC = true
  length : tmsLength im.view = 3
  ports : ∀ i, evalTable I tp im.view i = if i = 2 then key.nat else 0

/-- Tape zero of the new table is precisely the translation, including its
zero extension. Only the old table is used to evaluate the translation. -/
structure Translated (I : Interp) (fromTp toTp : Nat → Nat → Nat) (len : Word)
    (im new : Impl) (ts : Tms) (pre post : Dg) : Prop where
  before : pre.nat = im.com.eval I fromTp zerosC
  invariant : im.inv.check I fromTp zerosC = true
  length : len.toNat = tmsLength ts
  small : tmsLength ts < 2 ^ 61
  state : toTp 0 = evalTable I fromTp ts
  values : ∀ i, toTp 0 i < 2 ^ 256
  after : post.nat = new.com.eval I toTp zerosC

/-- Even before binding a term list to independent syntax, a mode-3 call
cannot report a count outside its packed field. -/
theorem TmsWalk.count_lt {tb p base cnt out : Word} (walk : TmsWalk mem sponge tb p base cnt out)
    (small : cnt.toNat < 2 ^ 62) : out.toNat < 2 ^ 62 := by
  induction walk with
  | nil => exact small
  | cons _ _ _ _ ih =>
    apply ih
    rw [(pack_three _).2]
    exact Nat.mod_lt _ (by decide)

theorem ImproveCalls.length_lt {F : Comp} {R : Asked} (hs : IsComp F R sponge)
    (c : ImproveCalls mem sponge a b pre post) : (mem a.d).2.toNat < 2 ^ 62 :=
  (c.translated.walk hs).count_lt (by decide)

private theorem uncons {tb p base cnt out : Word} (walk : TmsWalk mem sponge tb p base cnt out)
    (different : out ≠ cnt) :
    TermChild mem sponge (mem (p + 1#64)).1 tb 0#64 (recAt mem base) ∧
    TmsWalk mem sponge tb (mem (p + 1#64)).2 (base + 2#64)
      ((((cnt + 1#64) <<< 2) ||| 3#64) >>> 2) out := by
  cases walk with
  | nil => exact False.elim (different rfl)
  | cons _ call eq tail => exact ⟨call.term eq, tail⟩

/-- The three actual term calls are present even without a typed opening.
Ending after the third needs the independent AST and the cost argument. -/
theorem InitCalls.firstThree {F : Comp} {R : Asked} (hs : IsComp F R sponge)
    (c : InitCalls mem sponge a b post key) :
    let p := (recAt mem (a.b + 4#64)).b
    let q := (mem (p + 1#64)).2
    let r := (mem (q + 1#64)).2
    TermChild mem sponge (mem (p + 1#64)).1 b.c 0#64 Dg.zero ∧
    TermChild mem sponge (mem (q + 1#64)).1 b.c 0#64 Dg.zero ∧
    TermChild mem sponge (mem (r + 1#64)).1 b.c 0#64 key := by
  obtain ⟨x, tail⟩ := uncons (c.view.walk hs) (by decide)
  obtain ⟨y, rest⟩ := uncons tail (by decide)
  obtain ⟨z, _⟩ := uncons rest (by decide)
  rw [c.first] at x
  rw [c.second] at y
  rw [BitVec.add_assoc, show (2#64 + 2#64) = 4#64 by decide, c.key] at z
  exact ⟨x, y, z⟩

theorem InitCalls.ports (c : InitCalls mem sponge a b post key) (i : Nat) :
    outputTable mem a.d 3 i = if i = 2 then key.nat else 0 := by
  match i with
  | 0 =>
    simp only [outputTable, show (BitVec.ofNat 64 0 <<< 1) = 0#64 by decide, BitVec.add_zero,
      c.first, show Dg.zero.nat = 0 by decide, Nat.zero_lt_succ, ite_true]
    rfl
  | 1 =>
    rw [outputTable, ite_eq_left (by decide), show (BitVec.ofNat 64 1 <<< 1) = 2#64 by decide,
      c.second, show Dg.zero.nat = 0 by decide, ite_eq_right (by decide)]
  | 2 =>
    rw [outputTable, ite_eq_left (by decide), show (BitVec.ofNat 64 2 <<< 1) = 4#64 by decide,
      c.key, ite_eq_left rfl]
  | i + 3 =>
    rw [outputTable, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For a recursive activation, the counter includes the preceding items.
The remaining terms can be identified independently of that counter. -/
theorem evalTms_suffix {name : Dg} (hs : IsComp (comp H) (asked Q) sponge)
    (run : BookSem agileBook mem sponge rec) (region : rec.region = 16#64)
    (ok : rec.status = 0#64) (mode : rec.arg0 &&& 3#64 = 3#64)
    (checked : Ast.Checked H Q mem rec.arg1 name) (syntaxName : Nm H Q name (tmsE ts))
    (reg : Ast.RegTms ts) (nb : ¬ HashEvent H Q) :
    rec.ret.toNat = ((rec.arg0 >>> 2).toNat + tmsLength ts) % 2 ^ 62 ∧
    evalTable (bookInterp (comp H) (asked Q)) (evalTape mem (dgAt rec.carry 0).a) ts =
      outputTable mem (dgAt rec.carry 0).b (tmsLength ts) := by
  refine (auxLoop_terms hs run ok region mode).eval hs (checked.tmsAt syntaxName reg nb) ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := rec.arg0.isLt
  omega

/-- At a list head, the cost and digest are the two outputs of the very
same AST run. No length or numerical value is supplied by the opener. -/
theorem evalTms_open {p tb base out fuel ret left start finish : Word}
    (hs : IsComp (comp H) (asked Q) sponge) (dict : Ast.Dict H Q mem)
    (ast : BookSem agileBook mem sponge ⟨13#64, p, 0#64, fuel, ret, left, 0#64, []⟩)
    (run : BookSem agileBook mem sponge
      ⟨16#64, 3#64, p, start, out, finish, 0#64, [tb, base, 0#64, 0#64]⟩)
    (name : Nm H Q (recAt mem (mem ret).1) (tmsE ts)) (reg : Ast.RegTms ts)
    (nb : ¬ HashEvent H Q) :
    out.toNat = tmsLength ts ∧ tmsLength ts ≤ (mem ret).2.toNat ∧ (mem ret).2.toNat < 2 ^ 61 ∧
    evalTable (bookInterp (comp H) (asked Q)) (evalTape mem tb) ts = outputTable mem base out.toNat ∧
    ∀ i, evalTable (bookInterp (comp H) (asked Q)) (evalTape mem tb) ts i < 2 ^ 256 := by
  have shape := (Ast.of_call hs ast rfl rfl dict).tmsAt name reg nb
  have steps := StepsRead.of_run ast
  obtain ⟨len, _, table, bound⟩ := evalTms_exact hs shape steps (TmsCall.of_run run)
  exact ⟨len, tms_length_le shape steps, (once_of steps).low, table, bound⟩

/-- A wrong in-range item rules out a successful call even if no one
provides the AST step counter. -/
#tooth wrong_array_item :
    ∀ {p tb base out fuel left : Word} {name : Dg} {i : Nat},
      IsComp (comp H) (asked Q) sponge → Ast.Checked H Q mem p name → Nm H Q name (tmsE ts) →
      Ast.RegTms ts → ¬ HashEvent H Q → i < tmsLength ts →
      evalTable (bookInterp (comp H) (asked Q)) (evalTape mem tb) ts i ≠
        (recAt mem (base + (BitVec.ofNat 64 i <<< 1))).nat →
      ¬ BookSem agileBook mem sponge
        ⟨16#64, 3#64, p, fuel, out, left, 0#64, [tb, base, 0#64, 0#64]⟩ := by
  intro p tb base out fuel left name i hs checked nm reg nb hi ne run
  have table := (evalTms_eval hs (TmsCall.of_run run) (checked.tmsAt nm reg nb)).2.2.1
  exact ne ((congrFun table i).trans (ite_eq_left hi))

theorem InitCalls.eval {F : Comp} {R : Asked} (hs : IsComp F R sponge)
    (c : InitCalls mem sponge a b post key)
    (com : TmAt mem (recAt mem (a.b + 4#64)).a im.com)
    (inv : FmAt mem (recAt mem (a.b + 4#64)).c im.inv)
    (view : TmsAt mem (recAt mem (a.b + 4#64)).b im.view)
    {s : Word} (read : StepsRead mem sponge (recAt mem (a.b + 4#64)).b s) :
    InitialView (bookInterp F R) (evalTape mem b.c) im post key := by
  have commit := evalTm_eval hs com c.com
  have check := evalFm_check hs inv c.inv (by decide)
  rw [evalRegs_zero] at commit check
  obtain ⟨len, _, table, _⟩ := evalTms_exact hs view read c.view
  exact ⟨commit, check, len.symm, fun i => (congrFun table i).trans (c.ports i)⟩

theorem ImproveCalls.eval {F : Comp} {R : Asked} (hs : IsComp F R sponge)
    (c : ImproveCalls mem sponge a b pre post)
    (com : TmAt mem (recAt mem (a.a + 4#64)).a im.com)
    (inv : FmAt mem (recAt mem (a.a + 4#64)).c im.inv)
    (to_ : TmsAt mem (recAt mem a.c).a ts)
    (newCom : TmAt mem (recAt mem (a.b + 4#64)).a new.com) :
    Translated (bookInterp F R) (evalTape mem b.c) (evalTape mem a.d) (mem a.d).2 im new ts pre post := by
  have before := evalTm_eval hs com c.com
  have check := evalFm_check hs inv c.inv (by decide)
  have after := evalTm_eval hs newCom c.result
  rw [evalRegs_zero] at before check after
  obtain ⟨_, read⟩ := c.count
  obtain ⟨len, small, table, bound⟩ := evalTms_exact hs to_ read c.translated
  have state := (evalTape_state mem a.d).trans table.symm
  exact ⟨before, check, len, small, state, by rw [state]; exact bound, after⟩

/-- Extract both calls on the same view pointer before choosing any typed
syntax. The AST digest comes from the implementation opened at Init. -/
theorem init_interpreter (hs : IsComp (comp H) (asked Q) sponge)
    (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
    (kind : (B mem 1).d = 0#64) :
    InitCalls mem sponge (B mem 18) (B mem 19) (B mem 15) (B mem 21) ∧
    ∃ digest, AstRead mem sponge (recAt mem ((B mem 18).b + 4#64)).b digest := by
  have took := (Dag.entry_calls hs run entry ok).1
  obtain ⟨_, _, _, opened, _⟩ := took.begun kind
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, viewRead, _⟩ := opened
  exact ⟨took.initialCalls kind, _, viewRead⟩

/-- The new table length already fits 62 bits before the translation is
named. The AST cost yields a stronger bound after naming. -/
theorem improve_interpreter (hs : IsComp (comp H) (asked Q) sponge)
    (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
    (kind : (B mem 1).d = 5#64) :
    ImproveCalls mem sponge (B mem 18) (B mem 19) (B mem 0) (B mem 15) ∧
    (mem (B mem 18).d).2.toNat < 2 ^ 62 := by
  have c := (Dag.entry_calls hs run entry ok).1.improvementCalls kind
  exact ⟨c, c.length_lt hs⟩

/-- The names in the implication are the fields of the actual admission
request. The implementation's own AST call supplies the size bound. -/
theorem agile_init_view (hs : IsComp (comp H) (asked Q) sponge)
    (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
    (kind : (B mem 1).d = 0#64) :
    ∃ ports exit perm args,
      Dag.Admission H Q mem sponge (B mem 5) (B mem 6) (B mem 7) (B mem 18) (B mem 19) ports exit perm args ∧
      InitCalls mem sponge (B mem 18) (B mem 19) (B mem 15) (B mem 21) ∧
      ∀ v : Impl, Nm H Q args.com (tmE v.com) → Nm H Q args.inv (fmE v.inv) →
        Nm H Q args.view (tmsE v.view) → Ast.RegTm v.com → Ast.RegFm v.inv → Ast.RegTms v.view →
        ¬ HashEvent H Q →
        InitialView (bookInterp (comp H) (asked Q)) (evalTape mem (B mem 19).c) v (B mem 15) (B mem 21) := by
  obtain ⟨_, _, _, _, _, _, start, _⟩ := (Dag.entry_calls hs run entry ok).2
  obtain ⟨args, admission⟩ := start kind
  have got := init_interpreter hs run entry ok kind
  refine ⟨_, _, _, args, admission, got.1, ?_⟩
  intro v nc ni nv rc ri rv nb
  obtain ⟨_, _, _, _, com, view, inv, _⟩ := admission.1
  obtain ⟨_, _, _, _, viewRun, _⟩ := got.2
  have read := StepsRead.of_run viewRun
  exact got.1.eval hs ((com.bind nc (Ast.tm_bounded _) nb).tm rc)
    ((inv.bind ni (Ast.fm_bounded _) nb).fm ri) (view.tmsAt nv rv nb) read

/-- Both implementation openings and the translation name come from this
execution. No new invariant is checked by the Improve branch. -/
theorem agile_improve_translation (hs : IsComp (comp H) (asked Q) sponge)
    (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
    (kind : (B mem 1).d = 5#64) :
    ∃ cur nxt toHash,
      Dag.Opened H Q mem (B mem 18).a cur ∧ Dag.Opened H Q mem (B mem 18).b nxt ∧
      Ast.Checked H Q mem (recAt mem (B mem 18).c).a toHash ∧
      ImproveCalls mem sponge (B mem 18) (B mem 19) (B mem 0) (B mem 15) ∧
      ∀ (v w : Impl) (xs : Tms), Nm H Q cur.com (tmE v.com) → Nm H Q cur.inv (fmE v.inv) →
        Nm H Q toHash (tmsE xs) → Nm H Q nxt.com (tmE w.com) →
        Ast.RegTm v.com → Ast.RegFm v.inv → Ast.RegTms xs → Ast.RegTm w.com → ¬ HashEvent H Q →
        Translated (bookInterp (comp H) (asked Q)) (evalTape mem (B mem 19).c) (evalTape mem (B mem 18).d)
          (mem (B mem 18).d).2 v w xs (B mem 0) (B mem 15) := by
  obtain ⟨_, _, _, cur, _, opened, _, _, improve, _⟩ := (Dag.entry_calls hs run entry ok).2
  obtain ⟨nxt, toHash, _, _, _, _, _, _, admission, toCheck, _⟩ := improve kind
  have old := opened (by rw [kind]; decide)
  have c := (improve_interpreter hs run entry ok kind).1
  refine ⟨cur, nxt, toHash, old, admission.1, toCheck, c, ?_⟩
  intro v w xs nc ni nt nn rc ri rt rn nb
  obtain ⟨_, _, _, _, com, _, inv, _⟩ := old
  obtain ⟨_, _, _, _, newCom, _⟩ := admission.1
  exact c.eval hs ((com.bind nc (Ast.tm_bounded _) nb).tm rc)
    ((inv.bind ni (Ast.fm_bounded _) nb).fm ri) (toCheck.tmsAt nt rt nb)
    ((newCom.bind nn (Ast.tm_bounded _) nb).tm rn)

section State
variable {I : Interp} {tp tp' : Nat → Nat → Nat} {len : Word}

theorem InitialView.state (h : InitialView I tp im post key) (locality : StateImpl im) :
    post.nat = root I.H I.alu I.sg I.ex im.com (tp 0) ∧
    holds I.H I.alu I.sg I.ex im.inv (tp 0) ∧ tmsLength im.view = 3 ∧
    ∀ i, look I.H I.alu I.sg I.ex im.view (tp 0) i = if i = 2 then key.nat else 0 := by
  refine ⟨h.commitment.trans (locality.com.commit I tp), locality.inv.invariant I tp h.invariant, h.length, ?_⟩
  rw [← locality.view.view I tp]
  exact h.ports

/-- Admission, equivalence and the history are separate inputs. All root,
invariant and state-translation premises come from the interpreted calls. -/
theorem Translated.run {id : PanZk.ZkLean.AgileVerifier.Identity} {start : Cell} {es : List Event} {tr : Translation}
    (h : Translated I tp tp' len im new tr.to pre post)
    (oldCom : StateTm im.com) (oldInv : StateFm im.inv) (trans : StateTms tr.to) (newCom : StateTm new.com)
    (prior : Run I id start es ⟨im, pre.nat⟩) (admit : Admits id new) (equiv : Equivalent id im new tr)
    (oldZero : im.rounds = 0) (newZero : new.rounds = 0) :
    Run I id start (es ++ [.improve new tr (tp 0)]) ⟨new, post.nat⟩ := by
  have written := h.after.trans (newCom.commit I tp')
  rw [h.state, trans.view I tp] at written
  rw [written]
  exact .improve prior admit equiv oldZero newZero (h.before.trans (oldCom.commit I tp))
    (oldInv.invariant I tp h.invariant)

/-- Use the existing wallet proofs for this concrete change of layout. -/
theorem Translated.chainToTree_run {start : Cell} {es : List Event}
    (h : Translated I tp tp' len directImpl treeImpl chainToTree.to pre post)
    (prior : Run I wallet start es ⟨directImpl, pre.nat⟩) :
    Run I wallet start (es ++ [.improve treeImpl chainToTree (tp 0)]) ⟨treeImpl, post.nat⟩ :=
  h.run direct_state.com direct_state.inv chainToTree_state tree_state.com
    prior tree_admits chain_tree_equivalent rfl rfl

/-- The two implementations put the same ports in different slots. -/
theorem InitialView.direct_layout (h : InitialView I tp directImpl post key) :
    tp 0 0 = 0 ∧ tp 0 1 = 0 ∧ tp 0 2 = key.nat :=
  ⟨h.ports 0, h.ports 1, h.ports 2⟩

theorem InitialView.tree_layout (h : InitialView I tp treeImpl post key) :
    tp 0 1 = 0 ∧ tp 0 2 = 0 ∧ tp 0 0 = key.nat :=
  ⟨h.ports 0, h.ports 1, h.ports 2⟩

theorem Translated.chainToTree_layout
    (h : Translated I tp tp' len directImpl treeImpl chainToTree.to pre post) :
    len.toNat = 3 ∧ tp' 0 0 = tp 0 2 ∧ tp' 0 1 = tp 0 0 ∧ tp' 0 2 = tp 0 1 ∧
    ∀ i, 3 ≤ i → tp' 0 i = 0 := by
  refine ⟨h.length, congrFun h.state 0, congrFun h.state 1, congrFun h.state 2, ?_⟩
  intro i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm, h.state]
  rfl

/-- With a distinct key, leaving the state unchanged cannot implement
the chain-to-tree translation. -/
#tooth refused_copy :
    ∀ {I : Interp} {tp tp' : Nat → Nat → Nat} {len : Word} {pre post : Dg},
      tp 0 0 ≠ tp 0 2 → tp' 0 = tp 0 →
      ¬ Translated I tp tp' len directImpl treeImpl chainToTree.to pre post := by
  intro I tp tp' len pre post different copy h
  exact different ((congrFun copy 0).symm.trans h.chainToTree_layout.2.1)

end State

/-- Bind all three Init expressions to the chain wallet. Its syntax
itself discharges the register and tape restrictions. -/
theorem InitCalls.direct {args : Dag.ImplArgs} {s : Word}
    (hs : IsComp (comp H) (asked Q) sponge) (c : InitCalls mem sponge a b post key)
    (opened : Dag.Opened H Q mem a.b args)
    (steps : StepsRead mem sponge (recAt mem (a.b + 4#64)).b s)
    (nc : Nm H Q args.com (tmE directImpl.com)) (ni : Nm H Q args.inv (fmE directImpl.inv))
    (nv : Nm H Q args.view (tmsE directImpl.view)) (nb : ¬ HashEvent H Q) :
    let I := bookInterp (comp H) (asked Q)
    let state := evalTape mem b.c 0
    post.nat = root I.H I.alu I.sg I.ex directImpl.com state ∧
    holds I.H I.alu I.sg I.ex directImpl.inv state ∧
    state 0 = 0 ∧ state 1 = 0 ∧ state 2 = key.nat := by
  obtain ⟨_, _, _, _, com, view, inv, _⟩ := opened
  have rc : Ast.RegTm directImpl.com := by simp [directImpl, chainCom, Ast.RegTm]
  have rv : Ast.RegTms directImpl.view := by simp [directImpl, chainView, Ast.RegTms, Ast.RegTm]
  have initial := c.eval (im := directImpl) hs ((com.bind nc (Ast.tm_bounded _) nb).tm rc)
    ((inv.bind ni (Ast.fm_bounded _) nb).fm trivial) (view.tmsAt nv rv nb) steps
  have shown := initial.state direct_state
  exact ⟨shown.1, shown.2.1, initial.direct_layout⟩

/-- For a direct wallet, only the three expression names and hash-event
condition remain after the entry has run. -/
theorem agile_init_direct (hs : IsComp (comp H) (asked Q) sponge)
    (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
    (kind : (B mem 1).d = 0#64) :
    ∃ args, Dag.Opened H Q mem (B mem 18).b args ∧
      (Nm H Q args.com (tmE directImpl.com) → Nm H Q args.inv (fmE directImpl.inv) →
       Nm H Q args.view (tmsE directImpl.view) → ¬ HashEvent H Q →
       let I := bookInterp (comp H) (asked Q)
       let state := evalTape mem (B mem 19).c 0
       (B mem 15).nat = root I.H I.alu I.sg I.ex directImpl.com state ∧
       holds I.H I.alu I.sg I.ex directImpl.inv state ∧
       state 0 = 0 ∧ state 1 = 0 ∧ state 2 = (B mem 21).nat) := by
  obtain ⟨_, _, _, _, _, _, start, _⟩ := (Dag.entry_calls hs run entry ok).2
  obtain ⟨args, admission⟩ := start kind
  have got := init_interpreter hs run entry ok kind
  obtain ⟨_, _, _, _, ast, _⟩ := got.2
  exact ⟨args, admission.1, got.1.direct hs admission.1 (StepsRead.of_run ast)⟩

/-- The existing wallet equivalence and admission proofs apply once the
old and new commitment, old invariant and translation expressions have
their actual names. The prior history still fixes the account in force. -/
theorem ImproveCalls.wallet_run {cur nxt : Dag.ImplArgs} {toHash : Dg}
    {start : Cell} {es : List Event} (hs : IsComp (comp H) (asked Q) sponge)
    (c : ImproveCalls mem sponge a b pre post)
    (old : Dag.Opened H Q mem a.a cur) (future : Dag.Opened H Q mem a.b nxt)
    (toCheck : Ast.Checked H Q mem (recAt mem a.c).a toHash)
    (nc : Nm H Q cur.com (tmE directImpl.com)) (ni : Nm H Q cur.inv (fmE directImpl.inv))
    (nt : Nm H Q toHash (tmsE chainToTree.to)) (nn : Nm H Q nxt.com (tmE treeImpl.com))
    (nb : ¬ HashEvent H Q)
    (prior : Run (bookInterp (comp H) (asked Q)) wallet start es ⟨directImpl, pre.nat⟩) :
    let src := evalTape mem b.c 0
    let dst := evalTape mem a.d 0
    Run (bookInterp (comp H) (asked Q)) wallet start (es ++ [.improve treeImpl chainToTree src]) ⟨treeImpl, post.nat⟩ ∧
    (mem a.d).2.toNat = 3 ∧ dst 0 = src 2 ∧ dst 1 = src 0 ∧ dst 2 = src 1 ∧ ∀ i, 3 ≤ i → dst i = 0 := by
  obtain ⟨_, _, _, _, com, _, inv, _⟩ := old
  obtain ⟨_, _, _, _, newCom, _⟩ := future
  have rc : Ast.RegTm directImpl.com := by simp [directImpl, chainCom, Ast.RegTm]
  have rn : Ast.RegTm treeImpl.com := by simp [treeImpl, treeCom, Ast.RegTm]
  have rt : Ast.RegTms chainToTree.to := by simp [chainToTree, Ast.RegTms, Ast.RegTm]
  have h := c.eval (im := directImpl) (new := treeImpl) hs ((com.bind nc (Ast.tm_bounded _) nb).tm rc)
    ((inv.bind ni (Ast.fm_bounded _) nb).fm trivial) (toCheck.tmsAt nt rt nb)
    ((newCom.bind nn (Ast.tm_bounded _) nb).tm rn)
  exact ⟨h.run (tr := chainToTree) direct_state.com direct_state.inv chainToTree_state tree_state.com
    prior tree_admits chain_tree_equivalent rfl rfl, h.chainToTree_layout⟩


#assert_std_axioms init_interpreter improve_interpreter agile_init_direct
  evalTms_suffix evalTms_open wrong_array_item InitCalls.direct ImproveCalls.wallet_run
  TmsWalk.count_lt ImproveCalls.length_lt InitCalls.firstThree
  InitCalls.ports InitCalls.eval ImproveCalls.eval agile_init_view agile_improve_translation
  InitialView.state Translated.run Translated.chainToTree_run InitialView.direct_layout
  InitialView.tree_layout Translated.chainToTree_layout refused_copy

end PanZk.Zkvm.SolanaSquared.Agile
