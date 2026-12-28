-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDefer
import PanZk.Zkvm.BoundSetSound
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTransition
import PanZk.Zkvm.SolanaSquaredAgileDagReceipts
import PanZk.ZkLean.ShardedReceiver
import PanZk.ZkLean.ZkLeanTraceSound

/-!
# Opening the kernel shards of an Agile receipt

The verifier statements in the Agile arena do not supply kernel traces.
Replay those traces against the actual selected statements, including the
returned root, and link imports only to earlier shards.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

open PanZk.Zkvm.SemVmRegionsEmit hiding Port
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm B)
open PanZk.Zkvm.SolanaSquared.Fold (dgS settledAt entryWord)
open PanZk.Zkvm.SolanaSquared.AgileWrap (hashBlock)
open PanZk.ZkLean (Expr Env LowTyped)
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.HolographicEnv

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Materialize the permutation once per block when evaluating the
receiver. The proof and the public statement use Agile's original hash. -/
def block : Sponge64 := fun x =>
  words (BoundSet.compress ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
    ⟨x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩)

theorem block_eq : block = hashBlock := by
  unfold block
  rw [BoundSet.compress_eq]
  rfl

def entry (t : Trace) := recOfVals (entryRecord.map t.entry)

/-- Kernel theorem shards have a 15-word statement, with no state ABI.
Read the result through the local return pointer as well as the header. -/
def checkTrace (st : Nat → Word) (t : Trace) : Bool :=
  (List.range 15).all (fun i => t.entry (entryWord 0 i) == st i) &&
  (Contract.dg (readHash4 (heapOf t.arena) (entry t).ret) == dgS st settledAt) &&
  (t.entry entryWEn == BitVec.allOnes 64) && decide (t.RootCopy entryRecord) &&
  ((tableLanes t.tabs).all fun l => decide (l.1 ∈ zkLeanSemBook.srcs) &&
    decide ((SemReg.compile l.1).circuit.Sat l.2) && checkProducts192 (SemReg.compile l.1) l.2) &&
  BoundStateTrace.links zkLeanSemBook t && Pool5FlowClear.TraceHashes.check t

private theorem flat : (zkLeanSemBook.srcs.all fun s => s.ops.all rowless) = true := by
  decide +kernel

private theorem sponge : realSponge 12 0x1f = hashBlock := by
  funext x
  rfl

theorem trace_run {st : Nat → Word} {t : Trace} (ok : checkTrace st t = true) :
    BookSem zkLeanSemBook (heapOf t.arena) (SemSponge hashBlock) (entry t) := by
  simp only [checkTrace, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, en⟩, copy⟩, rows⟩, links⟩, hashes⟩ := ok
  have field := fun s hs => over192_of_rowless (src := s) (List.all_eq_true.mp flat s hs)
  have run := (checked_links_sound192 zkLeanSemBook field zkLeanSemBook_costs t
    (fun l hl => ⟨(rows l hl).1.1, (rows l hl).1.2, (rows l hl).2⟩)
    (BoundStateTrace.links_ok links)).2 en copy
  rw [← sponge]
  exact bookSem_realSponge (by decide +kernel) (bookSem_mono_sponge (BoundStateTrace.hashes_ok hashes) run)

#assert_std_axioms block_eq trace_run

open PanZk.Zkvm.SolanaSquared.RvCfgWrap (childStatement)
open PanZk.Zkvm.TransparentRun (Streams)

variable {mem : Heap} {d : Registration} {base : Word} {S : Streams} {t : Trace}

/-- A checked kernel row table uses the same mode and result as the
registered child proof actually read in region 18. -/
theorem replay_result {value : Hash256}
    (receipt : Linked mem base d (Contract.dg value) S)
    (checked : checkTrace (statement mem base) t = true) :
    (entry t).region = 0#64 ∧ (entry t).arg0 = 2#64 ∧
    (entry t).arg1 = 0#64 ∧ (entry t).status = 0#64 ∧
    readHash4 (heapOf t.arena) (entry t).ret = value := by
  simp only [checkTrace, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at checked
  obtain ⟨⟨⟨⟨⟨⟨atWord, out⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checked
  have fixedAt (i : Nat) (w : Word) (h : (i,w) ∈ fixed) (lt : i < 15) :
      t.entry (entryWord 0 i) = w :=
    (atWord i lt).trans (receipt.header (i,w) h)
  have same : dgS (childStatement d.child S) settledAt = dgS (statement mem base) settledAt :=
    Dg.ext (receipt.selected _ (by decide)) (receipt.selected _ (by decide))
      (receipt.selected _ (by decide)) (receipt.selected _ (by decide))
  refine ⟨fixedAt 0 _ (by decide) (by decide), fixedAt 1 _ (by decide) (by decide),
    fixedAt 2 _ (by decide) (by decide), fixedAt 10 _ (by decide) (by decide), ?_⟩
  exact congrArg words (out.trans (same.symm.trans receipt.result))

/-- The presenter supplies an expression opening and a trace, never a
port list. Compute every list from its ordinal in the Agile caller. -/
structure Page where
  goal : Expr
  rows : Trace

def decodePage (H : Sponge64) (mem : Heap) (arr : Word) (x : Page × Nat) : Shards.Shard :=
  ⟨heapOf x.1.rows.arena, entry x.1.rows, slots H mem arr x.2, x.1.goal⟩

abbrev materialize := decodePage hashBlock

def childBase (mem : Heap) (arr : Word) (j : Nat) : Word :=
  (recAt mem (shardPtr arr (w64 j))).a

def checkPage (mem : Heap) (arr : Word) (x : Page × Nat) : Bool :=
  decide (exprBounded64 x.1.goal) && PanZk.ZkLean.KernelData.shut x.1.goal &&
  decide (goalAt mem arr (w64 x.2) = Contract.nm block x.1.goal) &&
  checkTrace (statement mem (childBase mem arr x.2)) x.1.rows

/-- All three heads can share this environment comparison. -/
def contextOK (er info : Dg) (env : Env) (entries : List EnvEntry) : Bool :=
  entriesOk env entries && decide (PanZk.ZkLean.KernelData.AllShut env.consts) &&
  decide (tableDepth entries.length = info.c.toNat) &&
  decide (holographicEnvRoot block .empty entries = (⟨words er, info.a, info.b⟩ : Digest48))

/-- Recompute the links from each physical shard. A matching earlier
slot in the current shard does not suffice for an import. -/
def checkPages (mem : Heap) (head : Word) (pages : List Page) : Bool :=
  let arr := (recAt mem head).a
  decide (pages.length = sizeOfHead mem head) &&
  pages.zipIdx.all (checkPage mem arr) &&
  Shards.linked [] ((pages.zipIdx.map (decodePage block mem arr)).map Shards.Shard.ports)

def check (mem : Heap) (head : Word) (er info : Dg) (env : Env) (entries : List EnvEntry)
    (pages : List Page) : Bool :=
  contextOK er info env entries && checkPages mem head pages

variable {head : Word} {er info goal : Dg} {Q : Block64 → Prop} {sp : SpongeRel}

def Misnamed (mem : Heap) (head : Word) (d : Registration) : Prop :=
  ∃ j < sizeOfHead mem head, NameCollision mem (childBase mem (recAt mem head).a j) d

def Opened (entries : List EnvEntry) (s : Shards.Shard) : Prop :=
  BookSem zkLeanSemBook s.mem (SemSponge hashBlock) s.record ∧
  s.record.region = 0#64 ∧ s.record.arg0 = 2#64 ∧ s.record.arg1 = 0#64 ∧
  s.record.status = 0#64 ∧ exprBounded64 s.goal ∧ PanZk.ZkLean.KernelData.shut s.goal = true ∧
  readHash4 s.mem s.record.ret = Shards.root hashBlock (holographicEnvRoot hashBlock .empty entries)
    (tableDepth entries.length) s.ports (holographicGoalHash hashBlock .empty s.goal)

theorem pages_open {env : Env} {entries : List EnvEntry} {pages : List Page}
    (receipt : Certified hashBlock Q mem sp d head er info goal)
    (ok : check mem head er info env entries pages = true)
    (unique : ¬Misnamed mem head d) :
    ∀ s ∈ pages.zipIdx.map (materialize mem (recAt mem head).a), Opened entries s := by
  simp only [check, contextOK, checkPages, block_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨_, depth⟩, roots⟩, ⟨size, checked⟩, _⟩ := ok
  obtain ⟨_, _, _, cnt, _, each⟩ := receipt
  intro s hs
  obtain ⟨⟨p, j⟩, h, rfl⟩ := List.mem_map.mp hs
  have hj : j < sizeOfHead mem head := by
    rw [← size]
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)
    exact lt
  have page := checked (p,j) h
  simp only [checkPage, block_eq, Bool.and_eq_true, decide_eq_true_eq] at page
  obtain ⟨⟨⟨bound, shut⟩, name⟩, table⟩ := page
  obtain ⟨_, _, _, alt⟩ := each j hj
  obtain ⟨S, child⟩ := alt.resolve_left (fun h => unique ⟨j, hj, h⟩)
  unfold expected at child
  rw [name] at child
  obtain ⟨reg, mode, arg, status, value⟩ := replay_result child table
  refine ⟨trace_run table, reg, mode, arg, status, bound, shut, ?_⟩
  rw [roots, depth]
  exact value

/-- Only the finite queries made by the replayed kernel rows or by
recomputing these very statements enter the exception. -/
def Conclusion (env : Env) (entries : List EnvEntry) (ss : List Shards.Shard) (target : Expr) : Prop :=
  ∃ bs : List Block64,
    (∀ x ∈ bs, ∃ s ∈ ss, TraceQueriedSponge zkLeanSemBook s.mem hashBlock x s.record) ∧
    (HashEvent hashBlock (fun x => x ∈ bs ∨ x ∈ ss.flatMap (Shards.queries hashBlock .empty entries)) ∨
      ∃ pf, LowTyped ⟨env, []⟩ [] pf target)

/-- An accepted invocation and its openings give a derivation of the
last goal at this precise environment. Do not assume any import proved,
any kernel execution or a separately supplied list of matching links. -/
theorem accepted {env : Env} {entries : List EnvEntry} {prior : List Page} {last : Page}
    (receipt : Certified hashBlock Q mem sp d head er info goal)
    (ok : check mem head er info env entries (prior ++ [last]) = true) :
    goal = Contract.nm hashBlock last.goal ∧
      (Misnamed mem head d ∨ Conclusion env entries
        ((prior ++ [last]).zipIdx.map (materialize mem (recAt mem head).a)) last.goal) := by
  have data := ok
  simp only [check, contextOK, checkPages, block_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at data
  obtain ⟨⟨⟨⟨valid, shut⟩, _⟩, _⟩, ⟨size, pages⟩, link⟩ := data
  have len : sizeOfHead mem head - 1 = prior.length := by simp [← size]
  have hp : (last, prior.length) ∈ (prior ++ [last]).zipIdx := by
    simp [List.zipIdx_append]
  have name := pages (last, prior.length) hp
  simp only [checkPage, block_eq, Bool.and_eq_true, decide_eq_true_eq] at name
  constructor
  · rw [← receipt.2.2.1, len]
    exact name.1.2
  by_cases bad : Misnamed mem head d
  · exact .inl bad
  have opened := pages_open receipt ok bad
  simp only [List.zipIdx_append, List.zipIdx_singleton, Nat.zero_add, List.map_append,
    List.map_cons, List.map_nil] at opened link ⊢
  exact .inr (sharded_receiver_sound (H := hashBlock) env .empty entries shut valid
    (prior.zipIdx.map (materialize mem (recAt mem head).a))
    (materialize mem (recAt mem head).a (last, prior.length))
    (fun s hs => (opened s hs).1) (fun s hs => (opened s hs).2) (by simpa using link))

#assert_std_axioms replay_result pages_open accepted

open PanZk.ZkLean.AgileVerifierShards (LowProved)

/-- The caller chooses the last goal. It is not a field of the evidence. -/
structure Bundle where
  prior : List Page
  last : Trace

def Bundle.pages (b : Bundle) (target : Expr) := b.prior ++ [⟨target,b.last⟩]

def Bundle.fault (b : Bundle) (target : Expr) (mem : Heap) (head : Word)
    (d : Registration) (entries : List EnvEntry) : Prop :=
  let ss := (b.pages target).zipIdx.map (materialize mem (recAt mem head).a)
  Misnamed mem head d ∨
    ∃ bs : List Block64,
      (∀ x ∈ bs, ∃ s ∈ ss, TraceQueriedSponge zkLeanSemBook s.mem hashBlock x s.record) ∧
      HashEvent hashBlock (fun x => x ∈ bs ∨ x ∈ ss.flatMap (Shards.queries hashBlock .empty entries))

theorem Bundle.discharge {b : Bundle} {target : Expr} {entries : List EnvEntry} {env : Env}
    (receipt : Certified hashBlock Q mem sp d head er info goal)
    (ok : check mem head er info env entries (b.pages target) = true) :
    goal = Contract.nm hashBlock target ∧ (b.fault target mem head d entries ∨ LowProved env target) := by
  obtain ⟨pin, bad | ⟨bs, asked, event | proof⟩⟩ := accepted (prior := b.prior)
    (last := ⟨target,b.last⟩) receipt ok
  · exact ⟨pin, .inl (.inl bad)⟩
  · exact ⟨pin, .inl (.inr ⟨bs, asked, event⟩)⟩
  · exact ⟨pin, .inr proof⟩

open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.AgileVerifierEnv (env)

/-- The three coordinates of one deferred upgrade, in the order of
the heads in block 19. All three use the same kernel environment. -/
structure Deferral where
  admission : Bundle
  improvement : Bundle
  migration : Bundle

def Deferral.checkAll (b : Deferral) (mem : Heap) (er info : Dg) (entries : List EnvEntry)
    (id : PanZk.ZkLean.AgileVerifier.Identity) (w new : Impl) (tr : Translation) (mg : Mig) : Bool :=
  let h := B mem 19
  contextOK er info env entries &&
  checkPages mem h.a (b.admission.pages (admitsE id new)) &&
  checkPages mem h.b
    (b.improvement.pages (paretoE id w new tr (Contract.bitsAt 256 (B mem 12)))) &&
  checkPages mem h.c (b.migration.pages (migratesE mg w new))

/-- The three goal digests are read at the packed lengths in
the caller's own heap. The finder is read from the payout address. -/
def targets (mem : Heap) (id : PanZk.ZkLean.AgileVerifier.Identity) (w new : Impl)
    (tr : Translation) (mg : Mig) : Prop :=
  let h := B mem 19
  finalGoal mem h.a = Contract.nm hashBlock (admitsE id new) ∧
  finalGoal mem h.b = Contract.nm hashBlock (paretoE id w new tr (Contract.bitsAt 256 (B mem 12))) ∧
  finalGoal mem h.c = Contract.nm hashBlock (migratesE mg w new)

/-- Given a chain to the specified old verifier, the certificates checked
at this invocation justify installing the receiver's new verifier for
that identity. The state root remains in the old representation. Matching
that earlier chain to a ledger account is a separate obligation. -/
theorem deferred {b : Deferral} {entries : List EnvEntry}
    (certs : Certificates hashBlock Q mem sp d er info)
    (tag : (B mem 1).d = 6#64)
    {I : Interp} {id : PanZk.ZkLean.AgileVerifier.Identity} {w new im : Impl} {tr : Translation} {mg : Mig}
    (checked : b.checkAll mem er info entries id w new tr mg = true)
    (one : w.rounds = 0) (one' : new.rounds = 0)
    {start : Cell'} {es : List Event} {r : Nat} (run : Run' I id start es ⟨im,w,r⟩) :
    let h := B mem 19
    targets mem id w new tr mg ∧
    (b.admission.fault (admitsE id new) mem h.a d entries ∨
    b.improvement.fault (paretoE id w new tr (Contract.bitsAt 256 (B mem 12))) mem h.b d entries ∨
    b.migration.fault (migratesE mg w new) mem h.c d entries ∨
    Run' I id start es ⟨new,w,r⟩) := by
  simp only [Deferral.checkAll, Bool.and_eq_true] at checked
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,_,improve,migrate⟩ := certs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p⟩ := improve (.inr tag)
  obtain ⟨_,_,_,_,_,_,_,_,_,m⟩ := migrate tag
  obtain ⟨⟨⟨context, ca⟩, cp⟩, cm⟩ := checked
  have ha := Bundle.discharge (env := env) (entries := entries) (b := b.admission) (target := admitsE id new) a
    (by simp only [check, context, ca, Bool.true_and])
  have hp := Bundle.discharge (env := env) (entries := entries) (b := b.improvement)
    (target := paretoE id w new tr (Contract.bitsAt 256 (B mem 12))) p
    (by simp only [check, context, cp, Bool.true_and])
  have hm := Bundle.discharge (env := env) (entries := entries) (b := b.migration) (target := migratesE mg w new) m
    (by simp only [check, context, cm, Bool.true_and])
  refine ⟨⟨a.2.2.1.trans ha.1, p.2.2.1.trans hp.1, m.2.2.1.trans hm.1⟩, ?_⟩
  rcases ha.2 with bad | admitted
  · exact .inl bad
  rcases hp.2 with bad | better
  · exact .inr (.inl bad)
  rcases hm.2 with bad | move
  · exact .inr (.inr (.inl bad))
  exact .inr (.inr (.inr (defer_shown I admitted better move one one' run)))

/-- An empty list and a list of the wrong length cannot open a DAG.
In particular, one cannot present just the last proof of a longer cone. -/
theorem wrong_count {pages : List Page} {entries : List EnvEntry} {e : Env}
    (ne : pages.length ≠ sizeOfHead mem head) :
    check mem head er info e entries pages = false := by
  simp [check, checkPages, ne]

theorem empty {entries : List EnvEntry} {e : Env} :
    check mem head er info e entries [] = false := by
  simp [check, checkPages, Shards.linked]

theorem wrong_selected {st : Nat → Word} {i : Nat} (hi : i < 15)
    (wrong : t.entry (entryWord 0 i) ≠ st i) : checkTrace st t = false := by
  cases ok : checkTrace st t
  · rfl
  · simp only [checkTrace, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
    exact (wrong (ok.1.1.1.1.1.1 i hi)).elim

/-- Even a locally accepted export followed by an import inside the same
initial shard cannot supply a hypothesis to the kernel receiver. -/
theorem first_import {p : Port} {pages : List Page} {entries : List EnvEntry} {e : Env}
    {first : Page} (hp : p ∈ slots hashBlock mem (recAt mem head).a 0)
    (dir : p.importing = true) :
    check mem head er info e entries (first :: pages) = false := by
  have bad := Shards.mismatch_refused (old := []) hp dir (by simp)
  simp [check, checkPages, List.zipIdx_cons, Shards.linked, decodePage, block_eq, bad]

#assert_std_axioms Bundle.discharge deferred empty wrong_count wrong_selected first_import

open PanZk.Zkvm.SolanaSquared.AgileWrap (Outer Inner Room queried)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (compression)
open PanZk.Zkvm.TransparentMachine (IsProof)

/-- Starting at the installed outer verifier, retain each possible
descriptor or terms mismatch and each kernel query exception. The
interpreter and old chain are the receiver's. The proof does not extract
the traces, nor does it identify the old chain with the pre-state. -/
theorem checked_deferral {outer : Outer} {parent : Trace} {code cfg : Dg}
    (ds : Room → Inner) (registration : Registration)
    (proof : IsProof outer.child S)
    (replayed : BoundStateTrace.replay outer S parent = true)
    (pin : dgS (childStatement outer.child S) Fold.instAt =
      AgileWrap.terms compression (ds .step).name (ds .upgrade).name
        (chain (Contract.comp hashBlock) (expectedTerms registration code cfg er info)))
    (child : AgileWrap.checkStatement agileBook entryId
      (AgileWrap.statement (heapOf parent.arena)) t = true)
    (tag : (B (heapOf t.arena) 1).d = 6#64)
    {b : Deferral} {entries : List EnvEntry} {I : Interp}
    {id : PanZk.ZkLean.AgileVerifier.Identity} {w new im : Impl} {tr : Translation} {mg : Mig}
    (checked : b.checkAll (heapOf t.arena) er info entries id w new tr mg = true)
    (one : w.rounds = 0) (one' : new.rounds = 0)
    {start : Cell'} {es : List Event} {r : Nat} (run : Run' I id start es ⟨im,w,r⟩) :
    let m := heapOf t.arena
    let p := heapOf parent.arena
    let want := expectedTerms registration code cfg er info
    let args := chain (Contract.comp hashBlock) want
    let h := B m 19
    AgileWrap.TermsCollision p (ds .step).name (ds .upgrade).name args ∨
    AgileWrap.NameCollision p (ds (AgileWrap.roomOf p)).D ∨
    (termBlocks m ≠ want ∧ chain (Contract.comp hashBlock) (termBlocks m) = args ∧
      ChainIn (Contract.comp hashBlock) (Contract.asked (queried (BoundStateTrace.state entryId t)))
        Dg.zero (termBlocks m)) ∨
    (termBlocks m = want ∧ targets m id w new tr mg ∧
      (b.admission.fault (admitsE id new) m h.a registration entries ∨
       b.improvement.fault (paretoE id w new tr (Contract.bitsAt 256 (B m 12))) m h.b registration entries ∨
       b.migration.fault (migratesE mg w new) m h.c registration entries ∨
       Run' I id start es ⟨new,w,r⟩)) := by
  have kind : (B (heapOf t.arena) 1).d.toNat ∉ [1,2,3] := by rw [tag]; decide
  rcases checked_move_receipts ds registration code cfg er info proof replayed pin child kind with
    a | e | clash | ⟨same, certs, _⟩
  · exact .inl a
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl clash))
  · exact .inr (.inr (.inr ⟨same, deferred certs tag checked one one' run⟩))

#assert_std_axioms checked_deferral


namespace Control

/-- Two four-cell headers, two port pointers and the two eight-cell
records. Exercise the receiver's actual indexing and salted commitments
without claiming a kernel execution for this small table. -/
private def sample (salt : Word) : Heap :=
  let port := fun (dir s : Word) =>
    [(dir, Shards.propSchema), (0#64,0#64), (1#64,2#64), (3#64,4#64),
      (s,6#64), (7#64,8#64), (0#64,0#64), (0#64,0#64)]
  heapOf ([(0#64,8#64), (1#64,0#64), (0#64,0#64), (0#64,0#64),
    (0#64,9#64), (1#64,0#64), (0#64,0#64), (0#64,0#64),
    (0#64,10#64), (0#64,18#64)] ++ port 0#64 5#64 ++ port 1#64 salt)

private def read (salt : Word) (order : List Nat) :=
  Shards.linked [] (order.map (slots block (sample salt) 0#64))

#guard read 5#64 [0,1]
#guard !read 6#64 [0,1]
#guard !read 5#64 [1,0]
#guard !read 5#64 [0,0]

end Control
end PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver
