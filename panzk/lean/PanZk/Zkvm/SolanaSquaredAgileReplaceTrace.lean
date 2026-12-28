-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileReplace
import PanZk.Zkvm.SolanaSquaredAgileDeferredFields
import PanZk.Zkvm.SolanaSquaredAgileAstStep
import PanZk.Zkvm.SolanaSquaredAgileEvalState

/-!
# Tree to fold from the checked Replace trace

The old commitment opens under the written tree program. The verifier in
force can differ. The balances are an external opening, independent of
the migration tapes. Charge both tree hashes to the reading of the chain
and keep the earlier history under that same reading.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B nm Nm blk chainBlocks chain_asked)
open PanZk.Zkvm.SolanaSquared.AgileWrap (Outer Inner Room hashBlock queried)
open PanZk.Zkvm.SolanaSquared.BoundStateTrace (state record)
open PanZk.Zkvm.SolanaSquared.Fold (dgS preAt settledAt instAt outsAt)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (compression childStatement)
open PanZk.Zkvm.TransparentMachine (IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.ZkLean.SemVmBook (Block64)
open PanZk.ZkLean.SemVmBookSound (HashEvent exprHashBlocks)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.AgileVerifierEnv (codeE)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m : Heap} {t parent : Trace} {st : Nat → Word} {args : Dg} {d : Registration}
  {im : Impl} {start : Cell'} {es : List Event} {past : List Block64} {x y : Dg}

def treeRootOf (x y key : Dg) : Dg := comp hashBlock (comp hashBlock x y) key

def treeShown (x y key : Dg) : Nat → Nat := push key.nat (push x.nat (push y.nat zeros))

def replacementQueries (t : Trace) (past : List Block64) (x y bkey : Dg) (b : Block64) : Prop :=
  queried (state entryId t) b ∨ b ∈ past ∨ b = blk x y ∨ b = blk (comp hashBlock x y) bkey

noncomputable def replacementInterp (t : Trace) (past : List Block64) (x y : Dg) : Interp :=
  bookInterp (comp hashBlock) (asked (replacementQueries t past x y (B (heapOf t.arena) 2)))

/-- Two additional compression blocks suffice. A tree wallet stores its
key first and reads that same word at port two. -/
theorem shown_tree (t : Trace) (past : List Block64) (x y : Dg) :
    let I := replacementInterp t past x y
    let key := B (heapOf t.arena) 2
    let s := treeShown x y key
    (treeRootOf x y key).nat = PanZk.ZkLean.AgileVerifier.root I.H I.alu I.sg I.ex treeImpl.com s ∧
    look I.H I.alu I.sg I.ex treeImpl.view s 2 = key.nat := by
  intro I key s
  refine ⟨?_, rfl⟩
  let q := asked (replacementQueries t past x y key)
  have first : q x y := .inr (.inr (.inl rfl))
  have last : q (comp hashBlock x y) key := .inr (.inr (.inr rfl))
  change _ = bookH (comp hashBlock) q (bookH (comp hashBlock) q x.nat y.nat) key.nat
  rw [bookH_cell first, bookH_cell last]
  rfl

/-- The candidate after opening uses block 15, without assuming the
conclusion that it equals the old root. -/
def afterReplace (m : Heap) (next : Dg) : Dg :=
  chain (comp hashBlock) (heldBlocks (comp hashBlock next next) (B m 15) (B m 2)
    (B m 1).a (B m 1).b (B m 1).c)

def replacementFields (v : Impl) : List Block64 :=
  exprHashBlocks hashBlock .empty (codeE v.code) ++ chainBlocks hashBlock Dg.zero (verifierFields hashBlock v)

/-- Each of these exceptions gives the actual competing blocks or
openings. In particular a different opened digest under the same post
commitment cannot be treated as the requested fold verifier. -/
def ReplaceFault (t : Trace) (past : List Block64) (x y post : Dg) : Prop :=
  let m := heapOf t.arena
  let q := replacementQueries t past x y (B m 2)
  HashEvent hashBlock (migrationScope hashBlock q stay treeImpl foldImpl) ∨
  HashEvent hashBlock (fun b => q b ∨ b ∈ replacementFields treeImpl ∨ b ∈ replacementFields foldImpl) ∨
  ∃ other, other ≠ verifierName hashBlock foldImpl ∧ post = afterReplace m other ∧
    post = afterReplace m (verifierName hashBlock foldImpl)

private theorem program_open {Q R : Block64 → Prop} {sp : SpongeRel} {p vptr rounds : Word}
    {v : Impl} (hs : IsComp (comp hashBlock) (asked Q) sp)
    (dict : Ast.Dict hashBlock Q m) (incl : ∀ b, Q b → R b)
    (fields : ∀ b ∈ replacementFields v, R b)
    (opened : ImplOpened hashBlock Q m sp p (verifierName hashBlock v) vptr rounds)
    (reg : Ast.RegCode v.code) (nb : ¬ HashEvent hashBlock R) :
    CodeAt m (recAt m p).a v.code ∧ (recAt m p).c = w64 v.rounds := by
  obtain ⟨rfl, rfl, code, vk, bound, com, view, inv, labels, read, _, _, _, _, _, _, dig, queries⟩ := opened
  have typed : ChainIn (comp hashBlock) (asked R) Dg.zero (verifierFields hashBlock v) :=
    chain_asked fun b h => fields b (List.mem_append_right _ h)
  have eq := chain_eq (Contract.unbroken nb) (weaken_chain incl queries) typed dig.symm
  have name : Nm hashBlock R code (codeE v.code) :=
    ⟨(List.cons.inj eq).1, fun b h => fields b (List.mem_append_left _ h)⟩
  obtain ⟨e, shape, n⟩ := Ast.checked_read hs dict read
  have checked : Ast.Checked hashBlock R m (recAt m p).a code :=
    ⟨e, shape, n.eq, fun b h => incl _ (n.asked b h)⟩
  exact ⟨checked.codeAt name reg nb, congrArg Dg.a (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1⟩

def foldHistory (t : Trace) (past : List Block64) (x y : Dg) (start : Cell') (es : List Event) : Prop :=
  let m := heapOf t.arena
  Run' (replacementInterp t past x y) wallet start
    (es ++ [.upgrade foldImpl stay (B m 15).nat (migrationMessages m (B m 19).c) zeros])
    ⟨foldImpl, foldImpl, (B m 15).nat⟩

/-- Opening the root uses the balances and the signed steward. There is
no use of tape zero as an opening of the prior account. -/
theorem extend_tree
    (opening : B (heapOf t.arena) 0 = treeRootOf x y (B (heapOf t.arena) 2))
    (prior : Run' (replacementInterp t past x y) wallet start es
      ⟨im, treeImpl, (B (heapOf t.arena) 0).nat⟩)
    {ctx : Dg}
    (ev : MigrationEval (replacementInterp t past x y) (heapOf t.arena) (B (heapOf t.arena) 19).c
      stay (B (heapOf t.arena) 0) (B (heapOf t.arena) 15) ctx)
    (sig : Signed (replacementInterp t past x y).sg (B (heapOf t.arena) 2).nat ctx.nat) :
    foldHistory t past x y start es := by
  have shown := shown_tree t past x y
  refine Run'.move (shown := treeShown x y (B (heapOf t.arena) 2)) (ctx := ctx.nat)
    prior fold_admits (stay_carries _ _ rfl rfl rfl) (ev.took stay_reads)
    ((congrArg Dg.nat opening).trans shown.1) (wallet_consents sig)

/-- All the private inputs in this statement are read in the one trace
whose before, after and transaction fields the parent publishes. -/
def Replaced (t : Trace) (st : Nat → Word) (d : Registration) (past : List Block64)
    (x y : Dg) (im : Impl) (start : Cell') (es : List Event) : Prop :=
  let m := heapOf t.arena
  let T := state entryId t
  let q := replacementQueries t past x y (B m 2)
  let I := replacementInterp t past x y
  let ctx := chain (comp hashBlock) [B m 11, B m 8, B m 10, ⟨(B m 9).a, (B m 9).b, 0#64, 0#64⟩,
    dgS st preAt, dgS st settledAt]
  dgS st preAt = heldName hashBlock m im treeImpl (B m 1).a ∧
  dgS st settledAt = heldName hashBlock m foldImpl foldImpl (B m 1).a ∧
  (List.range 17).map (fun j => st (outsAt + j)) =
    outs 0#64 0#64 (B m 8) (B m 9).a (B m 9).b (B m 10) (B m 11) ∧
  CodeAt m (recAt m (B m 18).a).a treeImpl.code ∧ (recAt m (B m 18).a).c = 0#64 ∧
  CodeAt m (recAt m (B m 18).b).a foldImpl.code ∧ (recAt m (B m 18).b).c = 2#64 ∧
  Certificates hashBlock q m T.spongeRel d (B m 5) (B m 6) ∧
  MigrationCall m T.spongeRel (B m 18).c (B m 19).c (B m 19).d (B m 0) (B m 15) ctx ∧
  MigrationAt m (B m 18).c stay ∧ MigrationEval I m (B m 19).c stay (B m 0) (B m 15) ctx ∧
  B m 0 = B m 15 ∧ Signed I.sg (B m 2).nat ctx.nat ∧
  PanZk.ZkLean.AgileVerifier.Consents I wallet treeImpl (treeShown x y (B m 2)) ctx.nat ∧ foldHistory t past x y start es

theorem replaced_of_move {inner : Nat → Word}
    (e : AgileWrap.Evidence st args t)
    (real : BoundStateTrace.Realized agileBook entryId inner (heapOf t.arena) (record t))
    (pin : B (heapOf t.arena) 7 = d.name)
    (tag : (B (heapOf t.arena) 1).d = 4#64)
    (force : B (heapOf t.arena) 22 = verifierName hashBlock im)
    (written : B (heapOf t.arena) 23 = verifierName hashBlock treeImpl)
    (after : dgS st settledAt = afterReplace (heapOf t.arena) (verifierName hashBlock foldImpl))
    (mig : finalGoal (heapOf t.arena) (B (heapOf t.arena) 19).b =
      nm hashBlock (migratesE stay treeImpl foldImpl))
    (opening : B (heapOf t.arena) 0 = treeRootOf x y (B (heapOf t.arena) 2))
    (prior : Run' (replacementInterp t past x y) wallet start es
      ⟨im, treeImpl, (B (heapOf t.arena) 0).nat⟩) :
    ReplaceFault t past x y (dgS st settledAt) ∨ Replaced t st d past x y im start es := by
  let m := heapOf t.arena
  let q := replacementQueries t past x y (B m 2)
  let scope := fun b => q b ∨ b ∈ replacementFields treeImpl ∨ b ∈ replacementFields foldImpl
  have hs : IsComp (comp hashBlock) (asked q) (state entryId t).spongeRel := by
    intro a b r hr
    obtain ⟨same, query⟩ := AgileWrap.trace_comp e.checked a b r hr
    exact ⟨same, Or.inl query⟩
  obtain ⟨old, ⟨next, ptr, rounds, future, holder, settled⟩, certs⟩ :=
    agile_replace hs (BoundStateTrace.hashes_ok e.checked) e.run real.region real.ok d pin tag
  by_cases ne : next ≠ verifierName hashBlock foldImpl
  · exact .inl (.inr (.inr ⟨next, ne, e.after.symm.trans settled.held.1, after⟩))
  rw [Classical.byContradiction ne] at future
  by_cases bad : HashEvent hashBlock scope
  · exact .inl (.inr (.inl bad))
  have rc : Ast.RegCode stay.code := by simp [stay, Ast.RegCode, Ast.RegFm, Ast.RegTm]
  rcases replace_interpreter hs e.run real.region real.ok tag mig rc trivial with fault | ⟨call, atPtr, ev⟩
  · exact .inl (.inl fault)
  have took := (entry_calls hs e.run real.region real.ok).1
  obtain ⟨_, _, _, _, _, _, _, _, opened, _⟩ := took.moved
  have prev := (opened (by rw [tag]; decide)).1
  rw [written] at prev
  obtain ⟨_, _, dictRun⟩ := took.dictionary
  have dict : Ast.Dict hashBlock q m := dictRun.apply (P := fun _ => Ast.Dict hashBlock q m)
    fun _ _ => (Ast.dictM_bwp hs).weaken fun _ _ _ _ h => h.2.2
  have tree := program_open hs dict (R := scope) (fun _ h => .inl h)
    (fun _ h => .inr (.inl h)) prev (checked_registers (v := treeImpl) (by decide)) bad
  have fold := program_open hs dict (R := scope) (fun _ h => .inl h)
    (fun _ h => .inr (.inr h)) future (checked_registers (v := foldImpl) (by decide)) bad
  have pre := e.before.symm.trans old.1
  unfold implOf at pre
  rw [force, written] at pre
  have post := after
  unfold afterReplace at post
  rw [← ev.stay_root] at post
  have sg : Signed (replacementInterp t past x y).sg (B m 2).nat (replaceContext hashBlock m (record t)).nat :=
    signed_of_sigOk (nonce := (recAt m (B m 20).d).a) holder
  have extended := extend_tree opening prior ev sg
  unfold replaceContext at ev sg call
  rw [e.before, e.after] at ev sg call
  refine .inr ⟨pre, post, ?_, tree.1, tree.2, fold.1, fold.2, certs, call,
    atPtr, ev, ev.stay_root, sg, wallet_consents sg, extended⟩
  · apply List.ext_getElem (by rw [List.length_map, List.length_range, outs_length]; rfl)
    intro j hj hk
    simp only [List.length_map, List.length_range] at hj
    rw [List.getElem_map, List.getElem_range]
    exact (e.outputs j hj).symm.trans (settled.published.2 j _ (List.getElem?_eq_getElem hk))

/-- The receiver supplies the verifier names, the two balances, an
independent opening of the migration target and history to this root.
The producer supplies the checked invocation, the actual signed context,
the opened code and the zero-round verdict. The two wallet rule proofs
come from the existing closed Lean proofs. -/
theorem checked_tree_to_fold {outer : Outer} {S : Streams} (ds : Room → Inner)
    (d : Registration) (cfg er info : Dg)
    (proof : IsProof outer.child S) (check : BoundStateTrace.replay outer S parent = true)
    (pin : dgS (childStatement outer.child S) instAt =
      AgileWrap.terms compression (ds .step).name (ds .upgrade).name
        (chain (comp hashBlock) (expectedTerms d (identityName hashBlock wallet) cfg er info)))
    (child : AgileWrap.checkStatement agileBook entryId
      (AgileWrap.statement (heapOf parent.arena)) t = true)
    (tag : (B (heapOf t.arena) 1).d = 4#64)
    (force : B (heapOf t.arena) 22 = verifierName hashBlock im)
    (written : B (heapOf t.arena) 23 = verifierName hashBlock treeImpl)
    (after : dgS (childStatement outer.child S) settledAt =
      afterReplace (heapOf t.arena) (verifierName hashBlock foldImpl))
    (mig : finalGoal (heapOf t.arena) (B (heapOf t.arena) 19).b =
      nm hashBlock (migratesE stay treeImpl foldImpl))
    (opening : B (heapOf t.arena) 0 = treeRootOf x y (B (heapOf t.arena) 2))
    (prior : Run' (replacementInterp t past x y) wallet start es
      ⟨im, treeImpl, (B (heapOf t.arena) 0).nat⟩) :
    let m := heapOf t.arena
    let p := heapOf parent.arena
    let st := childStatement outer.child S
    let want := expectedTerms d (identityName hashBlock wallet) cfg er info
    let input := chain (comp hashBlock) want
    AgileWrap.TermsCollision p (ds .step).name (ds .upgrade).name input ∨
    AgileWrap.NameCollision p (ds (AgileWrap.roomOf p)).D ∨
    (termBlocks m ≠ want ∧ chain (comp hashBlock) (termBlocks m) = input ∧
      ChainIn (comp hashBlock) (asked (queried (state entryId t))) Dg.zero (termBlocks m)) ∨
    ReplaceFault t past x y (dgS st settledAt) ∨
    (termBlocks m = want ∧ Replaced t st d past x y im start es) := by
  rcases AgileWrap.checked_move ds _ proof check pin child with
    bad | ⟨_, bad | ⟨_, _, _, real, e⟩⟩
  · exact .inl bad
  · exact .inr (.inl bad)
  rcases checked_certificates (id := identityName hashBlock wallet) (cfg := cfg) (er := er) (info := info)
      e real d rfl (.inr (.inl tag)) with clash | ⟨same, _⟩
  · exact .inr (.inr (.inl clash))
  have shape := same
  simp only [termBlocks, expectedTerms, List.cons.injEq, and_true] at shape
  refine .inr (.inr (.inr ?_))
  exact (replaced_of_move e real (d := d) shape.2.2.2.2 tag force written after mig opening prior).imp
    id (fun h => ⟨same, h⟩)

#assert_std_axioms shown_tree extend_tree replaced_of_move checked_tree_to_fold

end PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver
