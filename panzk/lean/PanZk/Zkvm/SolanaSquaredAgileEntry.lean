-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryIds
import PanZk.Zkvm.SolanaSquaredAgileEntryPost
import PanZk.Zkvm.SolanaSquaredAgileEntryStep
import PanZk.Zkvm.SolanaSquaredAgileEvalTms

/-!
# What a successful run of region 19 checked

The terms and held commitments retain their sponge queries. The old implementation
is opened on every non-initial move. The Step body is retained with its actual
execution, including the recursive calls, so a proof about that body applies to
exactly the wires selected for settlement.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B dw_cs bit_mask mask_not isZeroW_bwp requireLeW_bwp withG_bwp)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (ScopedSemSponge SemSponge TraceQueriedSponge bookSem_extract_spongeQueries)
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp)

set_option autoImplicit false

/-- An actual, enabled subprogram of the accepted execution. -/
def Executed (mem : Heap) (sponge : SpongeRel) (V : Nat → Word) (n : Nat)
    {α : Type} (body : SemM α) (o : α) : Prop :=
  ∃ (g : W .mask) (es : ESt),
    let run := runSem body g n
    let done := evalSOps run.2.2 es
    es.vals.length = n ∧ g.id < n ∧ (V g.id).getLsbD 0 = true ∧
    Agree V done ∧ done.status = 0#64 ∧
    (∀ qr ∈ done.log, EnvLogOk mem sponge (BookSem agileBook mem sponge) qr) ∧ run.1 = o

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem weaken_chain {Q' : Block64 → Prop} (incl : ∀ b, Q b → Q' b) {x : Dg} {l : List Dg} :
    ChainIn (comp H) (asked Q) x l → ChainIn (comp H) (asked Q') x l := by
  induction l generalizing x with
  | nil => exact fun _ => trivial
  | cons _ _ ih => exact fun h => ⟨incl _ h.1, ih h.2⟩

/-- Recover the enabled result from the VM evaluation and all of its log
checks. This rule is used at the dictionary and at the guarded Step call. -/
theorem Executed.of_eval {α : Type} (body : SemM α) (g : W .mask) (es : ESt)
    (len : es.vals.length = n) (lt : g.id < n) (active : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem body g n).2.2 es))
    (ok : (evalSOps (runSem body g n).2.2 es).status = 0#64)
    (log : ∀ qr ∈ (evalSOps (runSem body g n).2.2 es).log,
      EnvLogOk mem sponge (BookSem agileBook mem sponge) qr) :
    Executed mem sponge V n body (runSem body g n).1 :=
  ⟨g, es, len, lt, active, agree, ok, log, rfl⟩

theorem Executed.apply {α : Type} {body : SemM α} {o : α} {P : α → Prop}
    (h : Executed mem sponge V n body o)
    (rule : ∀ g es, SemBWP mem sponge (BookSem agileBook mem sponge) V g true n es body (fun x _ _ => P x)) :
    P o := by
  obtain ⟨g, es, len, lt, on_, agree, ok, log, rfl⟩ := h
  exact (rule g es).hold len lt on_ agree ok log

private theorem keepRun {α : Type} {body : SemM α} {P : α → Nat → Prop}
    (rule : SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es body (fun o m _ => P o m)) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es body (fun o m _ =>
      n ≤ m ∧ P o m ∧ (gVal = true → Executed mem sponge V n body o)) := ⟨by
  intro len lt gate agree ok log
  exact ⟨((body g).wf n 0 []).2.2.2.2.1, rule.hold len lt gate agree ok log,
    fun t => Executed.of_eval body g es len lt (gate.trans t) agree ok log⟩⟩

def StepRan (mem : Heap) (sponge : SpongeRel)
    (curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward impl : Dg)
    (codePtr rounds : Word) (before : Dg) (gain0 gain1 box0 box1 : Word) : Prop :=
  ∃ (V : Nat → Word) (n : Nat) (z a b c k : W .u64)
      (r st sw cf t atw m i nr f u p id_ ns : DW) (im : ImplH) (pre : DW)
      (o : W .u64 × W .u64 × W .u64 × W .u64),
    V z.id = 0#64 ∧ V a.id = 1#64 ∧ V b.id = 2#64 ∧ V c.id = 3#64 ∧ V k.id = 15#64 ∧
    z.id < n ∧ a.id < n ∧ b.id < n ∧ c.id < n ∧ k.id < n ∧
    r.Lt n ∧ st.Lt n ∧ sw.Lt n ∧ cf.Lt n ∧ t.Lt n ∧ atw.Lt n ∧ m.Lt n ∧ i.Lt n ∧ nr.Lt n ∧
    f.Lt n ∧ u.Lt n ∧ p.Lt n ∧ id_.Lt n ∧ ns.Lt n ∧ im.digest.Lt n ∧ im.codePtr.id < n ∧ im.rounds.id < n ∧ pre.Lt n ∧
    Executed mem sponge V n (stepM z a b c k r st sw cf t atw m i nr f u p id_ ns im pre) o ∧
    [r, st, sw, cf, t, atw, m, i, nr, f, u, p, id_, ns, im.digest, pre].map (DW.v V) =
      [curRoot, s, steward, cfg, tx, at_, me, inst, newRoot, flows, swept, ptrsB, idAst, newSteward, impl, before] ∧
    [V im.codePtr.id, V im.rounds.id, V o.1.id, V o.2.1.id, V o.2.2.1.id, V o.2.2.2.id] =
      [codePtr, rounds, gain0, gain1, box0, box1]

private theorem stepSub {x y : W .u64} :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (subW x y) (fun o m _ => n ≤ m ∧ o.id < m) :=
  ⟨fun _ _ _ _ _ _ => ⟨Nat.le_succ n, Nat.lt_succ_self n⟩⟩

private theorem ignoreMask {x : W .u64} :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (isZeroW x) (fun o m _ => n ≤ m ∧ o.id < m) := by
  exact ⟨fun _ _ _ _ _ _ => ⟨Nat.le_succ n, Nat.lt_succ_self n⟩⟩

private theorem subBound {x y : W .u64} :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (subW x y) (fun o m _ => o.id < m) :=
  ⟨fun _ _ _ _ _ _ => Nat.lt_succ_self n⟩

set_option maxHeartbeats 1500000 in
/-- Only the four wire bounds are needed when Step is disabled. -/
private theorem stepResult
    {zero one two three kCode : W .u64}
    {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : DW}
    {curIm : ImplH} {beforeCom : DW} :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es
      (stepM zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB
        idAst newSteward curIm beforeCom)
      (fun o m _ => o.1.id < m ∧ o.2.1.id < m ∧ o.2.2.1.id < m ∧ o.2.2.2.id < m) := by
  unfold stepM
  try dsimp only
  iterate 10
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
  iterate 4
    refine SemBWP.step subBound ?_
    intro _ _ _ _ _
  repeat
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  refine .pure fun _ _ _ => ⟨by wlt, by wlt, by wlt, by wlt⟩

private theorem stepRun_bwp
    {zero one two three kCode : W .u64}
    {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : DW}
    {curIm : ImplH} {beforeCom : DW}
    (z0 : V zero.id = 0#64) (z1 : V one.id = 1#64) (z2 : V two.id = 2#64) (z3 : V three.id = 3#64)
    (zk : V kCode.id = 15#64) (h0 : zero.id < n) (h1 : one.id < n) (h2 : two.id < n) (h3 : three.id < n)
    (hk : kCode.id < n) (hc : curRoot.Lt n) (hst : s.Lt n) (hsw : steward.Lt n) (hcfg : cfg.Lt n)
    (htx : tx.Lt n) (ha : at_.Lt n) (hm : me.Lt n) (hi : inst.Lt n) (hn : newRoot.Lt n)
    (hf : flows.Lt n) (hu : swept.Lt n) (hp : ptrsB.Lt n) (hid : idAst.Lt n) (hns : newSteward.Lt n)
    (hd : curIm.digest.Lt n) (hcode : curIm.codePtr.id < n) (hr : curIm.rounds.id < n) (hb : beforeCom.Lt n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es
      (stepM zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB
        idAst newSteward curIm beforeCom)
      (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.id < n') ∧
        (gVal = true → StepRan mem sponge (curRoot.v V) (s.v V) (steward.v V) (cfg.v V)
          (tx.v V) (at_.v V) (me.v V) (inst.v V) (newRoot.v V) (flows.v V) (swept.v V) (ptrsB.v V)
          (idAst.v V) (newSteward.v V) (curIm.digest.v V) (V curIm.codePtr.id) (V curIm.rounds.id)
          (beforeCom.v V) (V o.1.id) (V o.2.1.id) (V o.2.2.1.id) (V o.2.2.2.id))) := by
  refine (keepRun stepResult).weaken ?_
  intro o m _ le ⟨_, ho, run⟩
  exact ⟨le, ho, fun active => ⟨V, n, zero, one, two, three, kCode,
    curRoot, s, steward, cfg, tx, at_, me, inst, newRoot, flows, swept, ptrsB, idAst, newSteward, curIm, beforeCom, o,
    z0, z1, z2, z3, zk, h0, h1, h2, h3, hk, hc, hst, hsw, hcfg, htx, ha, hm, hi, hn, hf, hu, hp, hid, hns, hd,
    hcode, hr, hb, run active, rfl, rfl⟩⟩

def termBlocks (mem : Heap) : List Dg := [B mem 3, B mem 4, B mem 5, B mem 6, B mem 7]

/-- What the account commits to of its verifiers: the one in force (block 22) and the one that its
root is written for (block 23), whose code takes the steps. -/
def implOf (H : Sponge64) (mem : Heap) : Dg := comp H (B mem 22) (B mem 23)

/-- The verifier in force, whose digest is at block 22, takes `was` steps by region 13's count. -/
def InForce (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel) (was : Word) : Prop :=
  ∃ ptr code rounds, ImplOpened H Q mem sponge ptr (B mem 22) code rounds ∧ StepsRead mem sponge code was

/-- What a deferral asks beside its certificates: a committed account, the root as it was, a verifier of
one message, whose digest is read off the program at block 18, and as prize the reward for each step that
it takes less than the one in force, up to the bounty. -/
def DeferFact (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel)
    (next : Dg) (codePtr rounds prize : Word) : Prop :=
  (B mem 4).b = 1#64 ∧ B mem 15 = B mem 0 ∧ ImplOpened H Q mem sponge (B mem 18).b next codePtr rounds ∧
    rounds = 0#64 ∧ ∃ was now, InForce H Q mem sponge was ∧ StepsRead mem sponge codePtr now ∧ now.toNat < was.toNat ∧
      prize.toNat = min ((B mem 4).c.toNat * (was.toNat - now.toNat)) (B mem 1).a.toNat

/-- What the entry checks of the transaction of a move that pays: its salt names this account, its two
commitments, its count and its gain, and it is of two parties, this account and the one at block 12. -/
def Agreed (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (before after : Dg) (gain : Word) : Prop :=
  let salt := [⟨portTag, 0#64, 0#64, 0#64⟩, B mem 10, B mem 14, before, after, ⟨(B mem 9).a, gain, (B mem 4).a, 0#64⟩]
  let parties := if (B mem 17).c ≠ 0#64 then [B mem 12, B mem 10] else [B mem 10, B mem 12]
  let tx := comp H (B mem 13) Dg.zero :: parties
  B mem 13 = chain (comp H) salt ∧ ChainIn (comp H) (asked Q) Dg.zero salt ∧ asked Q (B mem 13) Dg.zero ∧
    B mem 8 = chain (comp H) tx ∧ ChainIn (comp H) (asked Q) Dg.zero tx

/-- The key at the root `steward` signed `ctx` once. The record at `ptr` has the place of its leaf, the salt and where the signature and the path are. -/
def HolderSigned (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (steward : Dg) (ptr : Word) (ctx : Dg) : Prop :=
  let record := recAt mem ptr
  SigOk (comp H) (asked Q) steward record.a.toNat ctx ⟨record.b, Fold.blocksAt mem record.c sigChains⟩ (Fold.blocksAt mem record.d keyDepth)

/-- The actual interpreter calls and three checked ports at creation. -/
structure InitCalls (mem : Heap) (sponge : SpongeRel) (a b root steward : Dg) : Prop where
  com : TermChild mem sponge (recAt mem (a.b + 4#64)).a b.c 0#64 root
  inv : ChildEval mem sponge 15#64 (recAt mem (a.b + 4#64)).c b.c 0#64 1#64
  view : TmsCall mem sponge (recAt mem (a.b + 4#64)).b b.c a.d 3#64
  first : recAt mem a.d = Dg.zero
  second : recAt mem (a.d + 2#64) = Dg.zero
  key : recAt mem (a.d + 4#64) = steward

/-- Improve checks the old invariant and both commitments. The new state
header gives both the output pointer and the required length. -/
structure ImproveCalls (mem : Heap) (sponge : SpongeRel) (a b old new : Dg) : Prop where
  com : TermChild mem sponge (recAt mem (a.a + 4#64)).a b.c 0#64 old
  inv : ChildEval mem sponge 15#64 (recAt mem (a.a + 4#64)).c b.c 0#64 1#64
  count : ∃ steps, StepsRead mem sponge (recAt mem a.c).a steps
  translated : TmsCall mem sponge (recAt mem a.c).a b.c (mem a.d).1 (mem a.d).2
  result : TermChild mem sponge (recAt mem (a.b + 4#64)).a a.d 0#64 new

/-- Replace checks a three-element header, then invokes the opened verifier
with the supplied hint cursor and empty registers. It does not constrain
the two flow tapes or open the old state here. -/
structure MigrationCall (mem : Heap) (sponge : SpongeRel) (mig tb hint : Word)
    (oldRoot newRoot ctx : Dg) : Prop where
  rounds : (recAt mem mig).c = 0#64
  hdLen : (mem (tb + 1#64)).2 = 3#64
  old : recAt mem (mem (tb + 1#64)).1 = oldRoot
  new : recAt mem ((mem (tb + 1#64)).1 + 2#64) = newRoot
  context : recAt mem ((mem (tb + 1#64)).1 + 4#64) = ctx
  empty : (mem (tb + 4#64)).2 = 0#64
  run : ∃ sp fuel ret left, recAt mem sp = ⟨tb, 0#64, hint, 0#64⟩ ∧
    BookSem agileBook mem sponge ⟨15#64, (recAt mem mig).a, sp, fuel, ret, left, 0#64, []⟩

private theorem migPointers_bwp {p zero one : W .u64} (hp : p.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (openMigM p zero one)
      (fun o m _ => n ≤ m ∧ (o.2.2.2.2.1.id < m ∧ o.2.2.2.2.2.id < m) ∧
        (gVal = true → V o.2.2.2.2.1.id = (recAt mem (V p.id)).a ∧
          V o.2.2.2.2.2.id = (recAt mem (V p.id)).c)) := by
  unfold openMigM
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨code, vk, rounds, bound⟩ _ _ _ ⟨_, _, _, _, _, h, _⟩
  try dsimp only at *
  iterate 6
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun t => ⟨(h t).1, (h t).2.2.1⟩⟩

structure Took (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel) (cs : List Word) (ret : Word) : Prop where
  dictionary : ∃ V n, Executed mem sponge V n dictM ()
  terms : dgAt cs 4 = chain (comp H) (termBlocks mem) ∧ ChainIn (comp H) (asked Q) Dg.zero (termBlocks mem)
  store : (B mem 4).b.toNat ≤ 1
  kind : (B mem 1).d.toNat ≤ 6
  small : (B mem 1).a.toNat < lim ∧ (B mem 1).b.toNat < lim ∧ (B mem 1).c.toNat < lim
  init : (B mem 1).d = 0#64 → dgAt cs 0 = Dg.zero
  fund : (B mem 1).d = 1#64 → (B mem 9).c.toNat < lim
  deposit : (B mem 1).d = 2#64 → (B mem 9).c.toNat < lim ∧ (B mem 9).d.toNat < lim
  verifiers : asked Q (B mem 22) (B mem 23)
  moved : ∃ (impl : Dg) (codePtr rounds g0 g1 u v : Word), impl = implOf H mem ∧
    ((B mem 1).d ≠ 0#64 →
      ImplOpened H Q mem sponge (B mem 18).a (B mem 23) codePtr rounds ∧
      OpensHeld H Q (dgAt cs 0) impl (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c) ∧
    Selected H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) impl (B mem 0) (B mem 2)
      (B mem 1) (B mem 15) (B mem 21) g0 g1 u v ∧
    ((B mem 1).d = 3#64 → StepRan mem sponge (B mem 0) (B mem 1) (B mem 2) (B mem 4) (B mem 8)
      (B mem 9) (B mem 10) (B mem 11) (B mem 15) (B mem 16) (B mem 17) (B mem 19) (B mem 20)
      (B mem 21) impl codePtr rounds (dgAt cs 0) g0 g1 u v)
  deferred : (B mem 1).d = 6#64 → ∃ (next : Dg) (codePtr rounds prize : Word),
    DeferFact H Q mem sponge next codePtr rounds prize ∧
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next (B mem 23)) (B mem 0) (B mem 2)
      ((B mem 1).a - prize) (B mem 1).b (B mem 1).c (0#64 - prize) 0#64
  agreed : (B mem 1).d = 5#64 ∨ (B mem 1).d = 6#64 →
    Agreed H Q mem (dgAt cs 0) (recAt mem (mem ret).1) (spineWord mem (mem ret).2 1)
  begun : (B mem 1).d = 0#64 → ∃ next codePtr rounds, ImplOpened H Q mem sponge (B mem 18).b next codePtr rounds ∧
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next next) (B mem 15) (B mem 21) 0#64 0#64 0#64 0#64 0#64
  replaced : (B mem 1).d = 4#64 → ∃ next codePtr rounds, ImplOpened H Q mem sponge (B mem 18).b next codePtr rounds ∧
    HolderSigned H Q mem (B mem 2) (B mem 20).d (chain (comp H) [B mem 11, B mem 8, B mem 10, ⟨(B mem 9).a, (B mem 9).b, 0#64, 0#64⟩,
      dgAt cs 0, recAt mem (mem ret).1]) ∧
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next next) (B mem 15) (B mem 2)
      (B mem 1).a (B mem 1).b (B mem 1).c 0#64 0#64
  improved : (B mem 1).d = 5#64 → ∃ (next : Dg) (codePtr rounds prize : Word), ImplOpened H Q mem sponge (B mem 18).b next codePtr rounds ∧
    rounds = 0#64 ∧ (∃ was now, InForce H Q mem sponge was ∧ StepsRead mem sponge codePtr now ∧ now.toNat < was.toNat ∧
      prize.toNat = min ((B mem 4).c.toNat * (was.toNat - now.toNat)) (B mem 1).a.toNat) ∧
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next next) (B mem 15) (B mem 2)
      ((B mem 1).a - prize) (B mem 1).b (B mem 1).c (0#64 - prize) 0#64
  initialCalls : (B mem 1).d = 0#64 → InitCalls mem sponge (B mem 18) (B mem 19) (B mem 15) (B mem 21)
  migration : (B mem 1).d = 4#64 →
    MigrationCall mem sponge (B mem 18).c (B mem 19).c (B mem 19).d (B mem 0) (B mem 15)
      (chain (comp H) [B mem 11, B mem 8, B mem 10, ⟨(B mem 9).a, (B mem 9).b, 0#64, 0#64⟩,
        dgAt cs 0, recAt mem (mem ret).1])
  improvementCalls : (B mem 1).d = 5#64 → ImproveCalls mem sponge (B mem 18) (B mem 19) (B mem 0) (B mem 15)

set_option maxHeartbeats 14500000 in
set_option maxRecDepth 4096 in
theorem entry_bwp (hs : IsComp (comp H) (asked Q) sponge) {cs : List Word}
    (hv : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V ⟨10⟩ true 11 es entryProg
      (fun o _ _ => Took H Q mem sponge cs (V o.id)) := by
  unfold entryProg
  bstep zero z0
  bstep one z1
  bstep two z2
  bstep three z3
  bstep four z4
  bstep five z5
  refine SemBWP.step (keepRun ignoreResult_bwp) ?_
  intro dictOut _ _ _ ⟨_, _, dict⟩
  bfrag blockM_bwp 0 with curRoot b0
  bfrag blockM_bwp 1 with s b1
  bfrag blockM_bwp 2 with steward b2
  bfrag blockM_bwp 3 with idH b3
  bfrag blockM_bwp 4 with cfg b4
  bfrag blockM_bwp 5 with er b5
  bfrag blockM_bwp 6 with envMeta b6
  bfrag blockM_bwp 7 with zShape b7
  bfrag blockM_bwp 8 with tx b8
  bfrag blockM_bwp 9 with at_ b9
  bfrag blockM_bwp 10 with me b10
  bfrag blockM_bwp 11 with inst b11
  bfrag blockM_bwp 12 with other b12
  bfrag blockM_bwp 13 with salt b13
  bfrag blockM_bwp 14 with vk b14
  bfrag blockM_bwp 15 with newRoot b15
  bfrag blockM_bwp 16 with flows b16
  bfrag blockM_bwp 17 with swept b17
  bfrag blockM_bwp 18 with ptrsA b18
  bfrag blockM_bwp 19 with ptrsB b19
  bfrag blockM_bwp 20 with idAst b20
  bfrag blockM_bwp 21 with newSteward b21
  bfrag blockM_bwp 22 with byH b22
  bfrag blockM_bwp 23 with wrH b23
  bfrag blockM_bwp 24 with ptrsC b24
  unfold heldM
  bfrag hashD_bwp hs (by dlt) (by dlt) with implH eh
  rename DW.Lt s _ => sl
  rename DW.Lt cfg _ => cl
  rename DW.Lt at_ _ => al
  rename DW.Lt ptrsB _ => pb
  have := pb.c
  have := pb.d
  rename DW.Lt ptrsA _ => pl
  rename DW.Lt ptrsC _ => pc
  rename DW.Lt swept _ => swl
  rename DW.Lt idAst _ => idl
  have ⟨_, _, _, _⟩ := sl
  have := cl.b
  have := al.c
  have := al.d
  have := pl.a
  have := pl.b
  have := pl.c
  have := pl.d
  have := cl.c
  have := cl.a
  have := pc.a
  have := al.a
  have := swl.c
  have := idl.d
  have := al.b
  bfrag chainM_bwp hs _ (by dlt) (by dall) with terms et
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, eqTerms⟩
  bfrag requireLeW_bwp (by wlt) (by wlt) with _u1 store
  bstep six z6
  bfrag requireLeW_bwp (by wlt) (by wlt) with _u2 kind
  bfrag isZeroW_bwp (by wlt) with isInit k0
  bstep isFund k1
  bstep isDep k2
  bstep isStep k3
  bstep isRep k4
  bstep isImp k5
  bstep isDef k6
  bstep isPaid kp
  rw [z1] at k1 store
  rw [z2] at k2
  rw [z3] at k3
  rw [z4] at k4
  rw [z5] at k5
  rw [z6] at k6 kind
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  try dsimp only
  bstep notInit kn
  refine SemBWP.step (withG_bwp (body := openImplM ptrsA.a zero one)
    (fun o m => (o.digest.Lt m ∧ o.codePtr.id < m ∧ o.rounds.id < m ∧ o.comPtr.id < m ∧
      o.viewPtr.id < m ∧ o.invPtr.id < m) ∧ o.steps.id < m)
    (fun o => ImplOpened H Q mem sponge (V ptrsA.a.id) (o.digest.v V) (V o.codePtr.id) (V o.rounds.id) ∧
      StepsRead mem sponge (V o.codePtr.id) (V o.steps.id) ∧
      V o.comPtr.id = (recAt mem (V ptrsA.a.id + 4#64)).a ∧ V o.invPtr.id = (recAt mem (V ptrsA.a.id + 4#64)).c)
    (by wlt) fun _ _ _ _ _ _ => (SemBWP.both (openImplFields_bwp hs z0 z1 (by wlt) (by wlt) (by wlt))
      (openSteps_bwp z0 (by wlt) (by wlt))).weaken fun _ _ _ _ h => ⟨h.1.1, ⟨h.1.2.1, h.2.1⟩, fun t =>
        ⟨(h.1.2.2 t).1, h.2.2 t, (h.1.2.2 t).2.1, (h.1.2.2 t).2.2.2⟩⟩) ?_
  intro curIm _ _ _ ⟨_, ⟨⟨_, _, _, _, _, _⟩, _⟩, curFields⟩
  have openedAll := fun t u => And.intro (curFields t u).1 (curFields t u).2.1
  have opened := fun t u => (openedAll t u).1
  refine SemBWP.step (withG_bwp (body := sameD curIm.digest wrH) (fun _ _ => True)
    (fun _ => curIm.digest.v V = wrH.v V)
    (by wlt) fun _ _ _ _ _ _ => (sameD_bwp (by dlt) (by dlt)).weaken fun _ _ _ _ h => ⟨h.1, trivial, h.2⟩) ?_
  intro _ _ _ _ ⟨_, _, written⟩
  refine SemBWP.step (withG_bwp (body := heldComM zero implH curRoot steward s.a s.b s.c)
    (fun o m => o.Lt m)
    (fun o => OpensHeld H Q (o.v V) (implH.v V) (curRoot.v V) (steward.v V) (V s.a.id) (V s.b.id) (V s.c.id))
    (by wlt) fun _ _ _ _ _ _ => heldComM_bwp hs z0 (by wlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt)) ?_
  intro beforeCom _ _ _ ⟨_, _, old⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with wantBefore ew
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, eqBefore⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lb⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lu⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lv⟩
  bstep kTm zt
  bstep kCode zk
  bstep kLoop zl
  refine SemBWP.step (withG_bwp (fun (o : DW × DW × DW) m => o.1.Lt m ∧ o.2.1.Lt m ∧ o.2.2.Lt m)
    (fun o => ∃ next codePtr rounds, o.1.v V = comp H next next ∧ ImplOpened H Q mem sponge (V ptrsA.b.id) next codePtr rounds ∧
      o.2.1.v V = newRoot.v V ∧ o.2.2.v V = newSteward.v V ∧
      InitCalls mem sponge (ptrsA.v V) (ptrsB.v V) (newRoot.v V) (newSteward.v V))
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    refine SemBWP.step (openImplFields_bwp hs z0 z1 (by wlt) (by wlt) (by wlt)) ?_
    intro nxt _ _ _ ⟨_, ⟨_, _, _, _, _, _⟩, read⟩
    iterate 2
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bfrag allocD_bwp (x := ⟨ptrsB.c, zero, zero, zero⟩) (by dlt) with spI stI
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
    intro resI _ _ _ ⟨_, _, runI, _⟩
    bstep pairI pairEqI
    bfrag readD_bwp (by wlt) with rootI readRootI
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, sameI⟩
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
    intro irI _ _ _ ⟨_, _, invI, _⟩
    bstep ipI readInvI
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, isOneI⟩
    bstep mode modeEq
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)) ?_
    intro items _ _ _ ⟨_, _, terms, _⟩
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, lengthEq⟩
    bfrag readD_bwp (by wlt) with bal0 first
    bstep p2 e2
    bfrag readD_bwp (by wlt) with bal1 second
    bstep p4 e4
    bfrag readD_bwp (by wlt) with key keyEq
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, firstZero⟩
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, secondZero⟩
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, stewardEq⟩
    bfrag hashD_bwp hs (by dlt) (by dlt) with both eb
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt⟩, fun t => ?_⟩
    obtain ⟨impl, cp, vp, ip⟩ := read t
    have termI := (EvalCall.of_run (runI t) rfl).child (stI t) (pairEqI t).1.symm
    dsimp only [DW.v] at termI
    rw [zt, z0, cp] at termI
    have comI := termI.term ((readRootI t).symm.trans (sameI t))
    have checkI := (EvalCall.of_run (invI t) rfl).child (stI t)
      ((readInvI t).1.symm.trans ((isOneI t).trans z1))
    dsimp only [DW.v] at checkI
    rw [zk, z0, ip] at checkI
    have view := terms t
    simp only [List.map_cons, List.map_nil, zl, modeEq, vp, z0, lengthEq t, z3] at view
    refine ⟨_, _, _, (eb t).1, impl, sameI t, rfl, comI, checkI, TmsCall.of_run view,
      (first t).symm.trans ((firstZero t).trans (dw0 z0)), ?_, ?_⟩
    · have eq := (second t).symm.trans ((secondZero t).trans (dw0 z0))
      rw [e2] at eq
      exact eq
    · have eq := (keyEq t).symm.trans (stewardEq t)
      rw [e4] at eq
      exact eq
  intro init _ _ _ ⟨_, ⟨_, _, _⟩, initFact⟩
  try dsimp only
  bstep bountyAdd ab
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, lba⟩
  bstep dep0 ad0
  bstep dep1 ad1
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, ld0⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, ld1⟩
  refine SemBWP.step (withG_bwp
    (body := stepM zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward { curIm with digest := implH } beforeCom)
    (fun o m => o.1.id < m ∧ o.2.1.id < m ∧ o.2.2.1.id < m ∧ o.2.2.2.id < m)
    (fun o => StepRan mem sponge (curRoot.v V) (s.v V) (steward.v V) (cfg.v V)
      (tx.v V) (at_.v V) (me.v V) (inst.v V) (newRoot.v V) (flows.v V) (swept.v V) (ptrsB.v V)
      (idAst.v V) (newSteward.v V) (implH.v V) (V curIm.codePtr.id) (V curIm.rounds.id)
      (beforeCom.v V) (V o.1.id) (V o.2.1.id) (V o.2.2.1.id) (V o.2.2.2.id))
    (by wlt) fun _ _ _ _ _ _ => stepRun_bwp z0 z1 z2 z3 zk (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
      (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by dlt)) ?_
  intro st _ _ _ ⟨_, ⟨_, _, _, _⟩, ran⟩
  try dsimp only
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => ∃ next codePtr rounds, o.v V = comp H next next ∧ ImplOpened H Q mem sponge (V ptrsA.b.id) next codePtr rounds ∧
      HolderSigned H Q mem (steward.v V) (V idAst.d.id) (chain (comp H) [inst.v V, tx.v V, me.v V, ⟨V at_.a.id, V at_.b.id, 0#64, 0#64⟩,
        beforeCom.v V, chain (comp H) (heldBlocks (comp H next next) (newRoot.v V) (steward.v V) (V s.a.id) (V s.b.id) (V s.c.id))]) ∧
      MigrationCall mem sponge (V ptrsA.c.id) (V ptrsB.c.id) (V ptrsB.d.id) (curRoot.v V) (newRoot.v V)
        (chain (comp H) [inst.v V, tx.v V, me.v V, ⟨V at_.a.id, V at_.b.id, 0#64, 0#64⟩,
        beforeCom.v V, chain (comp H) (heldBlocks (comp H next next) (newRoot.v V) (steward.v V) (V s.a.id) (V s.b.id) (V s.c.id))]))
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    refine SemBWP.step (openImplM_bwp hs z0 z1 (by wlt) (by wlt) (by wlt)) ?_
    intro nxt _ _ _ ⟨_, ⟨_, _, _⟩, read⟩
    refine SemBWP.step (migPointers_bwp (by wlt)) ?_
    intro mg _ _ _ ⟨_, ⟨codeLt, _⟩, actual⟩
    try dsimp only
    bstep rzero noRounds
    bfrag hashD_bwp hs (by dlt) (by dlt) with both eb
    bfrag heldComM_bwp hs z0 (by wlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) with post ep
    bfrag chainM_bwp hs _ (by dlt) (by dall) with ctx ec
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    rintro ⟨k, salt, sig, path⟩ _ _ _ ⟨_, _, _, _, _, rec, _⟩
    try dsimp only at *
    refine SemBWP.step (signedAgileM_at_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) z0) ?_
    intro _ _ _ _ ⟨_, signed⟩
    iterate 4
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bstep ph eph
    bstep hd ehd
    bstep lenh lh
    bfrag readD_bwp (by wlt) with old eold
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, sold⟩
    bstep pn epn
    bfrag readD_bwp (by wlt) with new enew
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, snew⟩
    bstep pcx epc
    bfrag readD_bwp (by wlt) with context ectx
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, sctx⟩
    bstep pch epch
    bstep ch ech
    bstep lenc lc
    bfrag allocD_bwp (x := ⟨ptrsB.c, zero, ptrsB.d, zero⟩) (by dlt) with sp st
    refine SemBWP.step (bwp_callW (by wlt) (Nat.lt_of_lt_of_le codeLt (by omega)) (by wlt) (by simp)) ?_
    intro res _ _ _ ⟨_, _, run, _⟩
    refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t => ⟨_, _, _, (eb t).1, read t, ?_⟩⟩
    have c := (ec t).1
    simp only [List.map_cons, List.map_nil, dw0 z0, dwv, z0, (ep t).1, (eb t).1] at c
    have sg := signed t
    obtain ⟨r1, r2, r3, r4⟩ := rec t
    rw [r1, r2, r3, r4, c] at sg
    have hdRead := ehd t
    have chRead := ech t
    simp only [W.toConsPtr, eph, epch] at hdRead chRead
    refine ⟨sg, (actual t).2.symm.trans ((noRounds t).trans z0),
      hdRead.2.symm.trans ((lh t).trans z3), ?_, ?_, ?_,
      chRead.2.symm.trans ((lc t).trans z0), ?_⟩
    · rw [← hdRead.1, ← eold t]; exact sold t
    · rw [← hdRead.1, ← epn, ← enew t]; exact snew t
    · rw [← hdRead.1, ← epc, ← ectx t]; exact (sctx t).trans c
    · have r := run t
      rw [zk, (actual t).1] at r
      refine ⟨_, _, _, _, ?_, r⟩
      simpa only [DW.v, W.fromHashPtr, z0] using st t
  intro repBy _ _ _ ⟨_, _, repFact⟩
  bfrag eqD_bwp (by dlt) (by dlt) with settled esame
  bstep differ edif
  bstep opensBy eop
  refine SemBWP.step (withG_bwp (fun (o : W .u64) m => o.id < m)
    (fun o => ∃ c r, ImplOpened H Q mem sponge (V ptrsC.a.id) (byH.v V) c r ∧ StepsRead mem sponge c (V o.id))
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    refine SemBWP.step (SemBWP.both (openImplM_bwp hs z0 z1 (by wlt) (by wlt) (by wlt)) (openSteps_bwp z0 (by wlt) (by wlt))) ?_
    intro im _ _ _ ⟨⟨_, ⟨_, _, _⟩, read⟩, _, counted⟩
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, same⟩
    exact .pure fun _ _ _ => ⟨by omega, by wlt, fun t => ⟨_, _, by rw [← same t]; exact read t, counted t⟩⟩
  intro pendingSteps _ _ _ ⟨_, _, pendingRead⟩
  bstep bySteps esb
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.1.Lt m ∧ o.2.id < m)
    (fun o => ∃ next codePtr rounds, o.1.v V = comp H next next ∧
      ImplOpened H Q mem sponge (V ptrsA.b.id) next codePtr rounds ∧ rounds = 0#64 ∧
      (V s.d.id = 5#64 → ImproveCalls mem sponge (ptrsA.v V) (ptrsB.v V) (curRoot.v V) (newRoot.v V)) ∧
      ∃ now, StepsRead mem sponge codePtr now ∧ now.toNat < (V bySteps.id).toNat ∧
        (V o.2.id).toNat = min ((V cfg.c.id).toNat * ((V bySteps.id).toNat - now.toNat)) (V s.a.id).toNat)
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    refine SemBWP.step (SemBWP.both (openImplFields_bwp hs z0 z1 (by wlt) (by wlt) (by wlt)) (openSteps_bwp z0 (by wlt) (by wlt))) ?_
    intro nxt _ _ _ ⟨⟨_, ⟨_, _, _, _, _, _⟩, read⟩, _, counted⟩
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, one⟩
    refine SemBWP.step (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, fewer⟩
    bstep saved es
    refine SemBWP.step (Contract.mulW_bwp (by wlt) (by wlt)) ?_
    rintro ⟨lo, hi⟩ _ _ _ ⟨_, ⟨_, _⟩, product⟩
    try dsimp only at *
    bfrag isZeroW_bwp (by wlt) with small esm
    bstep less el
    bstep both eb
    bstep prize ep
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    rintro ⟨toPtr, nxtPtr, witPtr, backPtr⟩ _ _ _ ⟨_, toBound, _, _, _, transRead, _⟩
    try dsimp only at *
    iterate 2
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    refine SemBWP.step (astSteps_bwp z0 (by wlt) (by wlt)) ?_
    intro toAst _ _ _ ⟨_, _, toSteps⟩
    try dsimp only
    iterate 9
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bfrag allocD_bwp (x := ⟨ptrsB.c, zero, zero, zero⟩) (by dlt) with spOld stOld
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
    intro resOld _ _ _ ⟨_, _, runOld, _⟩
    bstep pairOld pairEqOld
    bfrag readD_bwp (by wlt) with rootOld readRootOld
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, sameOld⟩
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
    intro irOld _ _ _ ⟨_, _, invOld, _⟩
    bstep ipOld readInvOld
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, isOneOld⟩
    bstep header hdr
    bstep mode modeEq
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by agCarry)) ?_
    intro items _ _ _ ⟨_, _, terms, _⟩
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, lengthEq⟩
    bfrag allocD_bwp (x := ⟨ptrsA.d, zero, zero, zero⟩) (by dlt) with spNew stNew
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
    intro resNew _ _ _ ⟨_, _, runNew, _⟩
    bstep pairNew pairEqNew
    bfrag readD_bwp (by wlt) with rootNew readRootNew
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, sameNew⟩
    bfrag hashD_bwp hs (by dlt) (by dlt) with after ea
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t => ?_⟩
    refine ⟨_, _, _, (ea t).1, (read t).1, (one t).trans z0, ?_, V nxt.steps.id, counted t, fewer t, ?_⟩
    · intro h
      have on_ : (V notInit.id).getLsbD 0 = true := by rw [kn, k0, mask_not, bit_mask, h]; rfl
      obtain ⟨cp, ip⟩ := (curFields rfl on_).2.2
      have cp' := (read t).2.1
      have termOld := (EvalCall.of_run (runOld t) rfl).child (stOld t) (pairEqOld t).1.symm
      dsimp only [DW.v] at termOld
      rw [zt, z0, cp] at termOld
      have comOld := termOld.term ((readRootOld t).symm.trans (sameOld t))
      have checkOld := (EvalCall.of_run (invOld t) rfl).child (stOld t)
        ((readInvOld t).1.symm.trans ((isOneOld t).trans z1))
      dsimp only [DW.v] at checkOld
      rw [zk, z0, ip] at checkOld
      have termNew := (EvalCall.of_run (runNew t) rfl).child (stNew t) (pairEqNew t).1.symm
      dsimp only [DW.v] at termNew
      rw [zt, z0, cp'] at termNew
      have comNew := termNew.term ((readRootNew t).symm.trans (sameNew t))
      have tp : V toPtr.id = (recAt mem (V ptrsA.c.id)).a := (transRead t).1
      have translation := terms t
      simp only [List.map_cons, List.map_nil, zl, modeEq, tp, z0, ← lengthEq t,
        (hdr t).1, (hdr t).2] at translation
      have steps := toSteps t
      rw [tp] at steps
      exact ⟨comOld, checkOld, ⟨_, steps⟩, TmsCall.of_run translation, comNew⟩
    have lt := fewer t
    rw [es, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at product
    change (V prize.id).toNat = _
    rw [ep]
    have big := (V s.a.id).isLt
    by_cases c : (V both.id).getLsbD 0 = true
    · rw [if_pos c]
      rw [eb, BitVec.getLsbD_and, Bool.and_eq_true, el, esm, bit_mask, bit_mask, decide_eq_true_eq, decide_eq_true_eq] at c
      rw [if_pos c.1] at product
      have := c.2
      omega
    · rw [if_neg c]
      rw [eb, BitVec.getLsbD_and, Bool.and_eq_true, el, esm, bit_mask, bit_mask, decide_eq_true_eq, decide_eq_true_eq] at c
      by_cases h : V hi.id = 0#64
      · rw [if_pos h] at product
        have : ¬ (V lo.id).toNat < (V s.a.id).toNat := fun l => c ⟨h, l⟩
        omega
      · rw [if_neg h] at product
        omega
  intro imp _ _ _ ⟨_, ⟨_, _⟩, impFact⟩
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.1.Lt m ∧ o.2.id < m)
    (fun o => ∃ next codePtr rounds, o.1.v V = comp H next (wrH.v V) ∧ V cfg.b.id = 1#64 ∧ newRoot.v V = curRoot.v V ∧
      ImplOpened H Q mem sponge (V ptrsA.b.id) next codePtr rounds ∧ rounds = 0#64 ∧
      ∃ now, StepsRead mem sponge codePtr now ∧ now.toNat < (V bySteps.id).toNat ∧
        (V o.2.id).toNat = min ((V cfg.c.id).toNat * ((V bySteps.id).toNat - now.toNat)) (V s.a.id).toNat)
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, comm⟩
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, sameRoot⟩
    refine SemBWP.step (SemBWP.both (openImplM_bwp hs z0 z1 (by wlt) (by wlt) (by wlt)) (openSteps_bwp z0 (by wlt) (by wlt))) ?_
    intro nxt _ _ _ ⟨⟨_, ⟨_, _, _⟩, read⟩, _, counted⟩
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, one⟩
    refine SemBWP.step (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))) ?_
    intro _ _ _ _ ⟨_, _, fewer⟩
    bstep saved es
    refine SemBWP.step (Contract.mulW_bwp (by wlt) (by wlt)) ?_
    rintro ⟨lo, hi⟩ _ _ _ ⟨_, ⟨_, _⟩, product⟩
    try dsimp only at *
    bfrag isZeroW_bwp (by wlt) with small esm
    bstep less el
    bstep both eb
    bstep prize ep
    iterate 9
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
    iterate 6
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bfrag hashD_bwp hs (by dlt) (by dlt) with after ea
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t => ?_⟩
    refine ⟨_, _, _, (ea t).1, (comm t).trans z1, sameRoot t, read t, (one t).trans z0, V nxt.steps.id, counted t, fewer t, ?_⟩
    have lt := fewer t
    rw [es, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at product
    change (V prize.id).toNat = _
    rw [ep]
    have big := (V s.a.id).isLt
    by_cases c : (V both.id).getLsbD 0 = true
    · rw [if_pos c]
      rw [eb, BitVec.getLsbD_and, Bool.and_eq_true, el, esm, bit_mask, bit_mask, decide_eq_true_eq, decide_eq_true_eq] at c
      rw [if_pos c.1] at product
      have := c.2
      omega
    · rw [if_neg c]
      rw [eb, BitVec.getLsbD_and, Bool.and_eq_true, el, esm, bit_mask, bit_mask, decide_eq_true_eq, decide_eq_true_eq] at c
      by_cases h : V hi.id = 0#64
      · rw [if_pos h] at product
        have : ¬ (V lo.id).toNat < (V s.a.id).toNat := fun l => c ⟨h, l⟩
        omega
      · rw [if_neg h] at product
        omega
  intro defd _ _ _ ⟨_, ⟨_, _⟩, defFact⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with paidBy epb
  bstep prize epp
  try dsimp only
  have addB : V s.d.id = 1#64 → V bountyAdd.id = V at_.c.id := fun h => by rw [ab, k1, h]; rfl
  have add0 : V s.d.id = 2#64 → V dep0.id = V at_.c.id := fun h => by rw [ad0, k2, h]; rfl
  have add1 : V s.d.id = 2#64 → V dep1.id = V at_.d.id := fun h => by rw [ad1, k2, h]; rfl
  have paid : V isPaid.id = maskOf (decide (V s.d.id = 5#64) || decide (V s.d.id = 6#64)) := by
    rw [kp, k5, k6]
    by_cases a : V s.d.id = 5#64 <;> by_cases b : V s.d.id = 6#64 <;> simp [a, b, maskOf]
  let z : DW := ⟨zero, zero, zero, zero⟩
  let confirm := fun (held' : DW) (gain0 : W .u64) => withGuard isPaid (do
    let otherFirst ← neZeroW swept.c
    let left ← muxD otherFirst other me
    let right ← muxD otherFirst me other
    let tag ← constW portTag
    let c ← chainM z [⟨tag, zero, zero, zero⟩, me, vk, wantBefore, held', ⟨at_.a, gain0, cfg.a, zero⟩]
    sameD salt c
    let salted ← hashD salt z
    let wantTx ← chainM z [salted, left, right]
    sameD tx wantTx)
  change SemBWP _ _ _ _ _ _ _ _ (finishM zero isInit isFund isDep isStep isRep isPaid
    init.1 init.2.1 init.2.2 repBy paidBy prize implH curRoot s steward newRoot newSteward tx at_ me inst
    bountyAdd dep0 dep1 st.1 st.2.1 st.2.2.1 st.2.2.2 confirm) _
  refine (finish_bwp hs z0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) k0 k1 k2 k3 k4 paid addB add0 add1
    (C := fun held gain => (V isPaid.id).getLsbD 0 = true → Agreed H Q mem (wantBefore.v V) held gain) ?_).weaken ?_
  · intro m es' held gain le hheld hgain
    refine (withG_bwp (fun _ _ => True) (fun _ => Agreed H Q mem (wantBefore.v V) (held.v V) (V gain.id)) (by wlt) ?_).weaken
      fun _ _ _ _ h => ⟨h.1, h.2.2 rfl⟩
    intro _ _ k _ _ _
    have zl : z.Lt k := ⟨by show zero.id < k; omega, by show zero.id < k; omega, by show zero.id < k; omega, by show zero.id < k; omega⟩
    have zv : z.v V = Dg.zero := dw0 z0
    bstep first ef
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with left el
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with right er
    bstep tag et
    bfrag chainM_bwp hs _ (by dlt) (by dall) with c ec
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, isSalt⟩
    bfrag hashD_bwp hs (by dlt) (by dlt) with salted ed
    bfrag chainM_bwp hs _ (by dlt) (by dall) with want ew
    refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, isTx⟩
    refine ⟨by omega, trivial, fun t => ?_⟩
    have ec := ec t
    have ew := ew t
    have ed := ed t
    simp only [List.map_cons, List.map_nil, zv] at ec ew ed
    have t0 : (⟨tag, zero, zero, zero⟩ : DW).v V = ⟨portTag, 0#64, 0#64, 0#64⟩ := Dg.ext et z0 z0 z0
    have t5 : (⟨at_.a, gain, cfg.a, zero⟩ : DW).v V = ⟨(B mem 9).a, V gain.id, (B mem 4).a, 0#64⟩ := by
      rw [← b9, ← b4]; exact Dg.ext rfl rfl rfl z0
    rw [t0, t5, b10, b14] at ec
    rw [ed.1, el, er, b13, b12, b10] at ew
    rw [b13] at ed
    have want : (V first.id).getLsbD 0 = decide ((B mem 17).c ≠ 0#64) := by rw [ef, bit_mask, ← b17]; rfl
    have parties : (if (V first.id).getLsbD 0 = true then B mem 12 else B mem 10) ::
        (if (V first.id).getLsbD 0 = true then B mem 10 else B mem 12) :: ([] : List Dg) =
        (if (B mem 17).c ≠ 0#64 then [B mem 12, B mem 10] else [B mem 10, B mem 12]) := by
      rw [want]; by_cases h : (B mem 17).c = 0#64 <;> simp [h]
    rw [parties] at ew
    exact ⟨b13.symm.trans ((isSalt t).trans ec.1), ec.2, ed.2, b8.symm.trans ((isTx t).trans ew.1), ew.2⟩
  intro ret _ _ _ ⟨out, outPaid, outRep, outInit, outTx⟩
  have pre : (dwAt 2).v V = dgAt cs 0 := dw_cs hv 0 (by decide)
  have trm : (dwAt 6).v V = dgAt cs 4 := dw_cs hv 4 (by decide)
  have before := pre.symm.trans ((eqBefore rfl).trans ew)
  rw [k0, bit_mask, dw0 z0] at before
  have noninit : V s.d.id ≠ 0#64 → dgAt cs 0 = beforeCom.v V := by
    intro h
    simpa only [decide_eq_true_eq, ite_eq_right h] using before
  have enabled : V s.d.id ≠ 0#64 → (V notInit.id).getLsbD 0 = true := fun h => by
    rw [kn, k0, mask_not, bit_mask]
    simp [h]
  simp only [List.map_cons, List.map_nil, dw0 z0] at et
  rw [b22, b23] at eh
  refine ⟨⟨_, _, dict rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, eh.2, ⟨implH.v V, V curIm.codePtr.id,
    V curIm.rounds.id, V st.1.id, V st.2.1.id, V st.2.2.1.id, V st.2.2.2.id, eh.1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [termBlocks, ← b3, ← b4, ← b5, ← b6, ← b7]
    exact ⟨trm.symm.trans ((eqTerms rfl).trans et.1), et.2⟩
  · rw [← b4]; exact store
  · rw [← b1]; exact kind
  · rw [← b1]; exact ⟨lb rfl, lu rfl, lv rfl⟩
  · rw [← b1]
    intro h
    change V s.d.id = 0#64 at h
    simpa [h] using before
  · rw [← b1, ← b9]
    intro h
    change (V at_.c.id).toNat < lim
    rw [← addB h]
    exact lba rfl
  · rw [← b1, ← b9]
    intro h
    change (V at_.c.id).toNat < lim ∧ (V at_.d.id).toNat < lim
    rw [← add0 h, ← add1 h]
    exact ⟨ld0 rfl, ld1 rfl⟩
  · rw [← b1, ← b18, ← b0, ← b2]
    intro h
    rw [noninit h]
    rw [← b23, ← written rfl (enabled h)]
    exact ⟨opened rfl (enabled h), old rfl (enabled h)⟩
  · rw [← b8, ← b9, ← b10, ← b11, ← b0, ← b2, ← b1, ← b15, ← b21]
    exact out
  · rw [← b0, ← b1, ← b2, ← b4, ← b8, ← b9, ← b10, ← b11, ← b15, ← b16, ← b17, ← b19, ← b20, ← b21]
    intro h
    change V s.d.id = 3#64 at h
    rw [noninit (by rw [h]; decide)]
    exact ran rfl (by rw [k3, h]; rfl)
  · rw [← b1]
    intro h
    change V s.d.id = 6#64 at h
    have on_ : (V isDef.id).getLsbD 0 = true := by rw [k6, h]; rfl
    obtain ⟨next, p, r, e, comm, sameRoot, read, one, now, counted, fewer, amount⟩ := defFact rfl on_
    have settle := outPaid (.inr h)
    rw [epb, on_, epp, on_, sameRoot] at settle
    simp only [if_true, e] at settle
    refine ⟨next, p, r, V defd.2.id, ⟨?_, ?_, ?_, one, V bySteps.id, now, ?_, counted, fewer, ?_⟩, ?_⟩
    · rw [← b4]; exact comm
    · rw [← b15, ← b0]; exact sameRoot
    · rw [← b18]; exact read
    · have paidOn : (V isPaid.id).getLsbD 0 = true := by rw [paid, h]; rfl
      by_cases same : byH.v V = wrH.v V
      · have off : (V opensBy.id).getLsbD 0 = false := by
          rw [eop, BitVec.getLsbD_and, edif, BitVec.getLsbD_not, esame]; simp [same]
        have all := openedAll rfl (enabled (by rw [h]; decide))
        refine ⟨V ptrsA.a.id, V curIm.codePtr.id, V curIm.rounds.id, ?_, ?_⟩
        · rw [← b22, same, ← written rfl (enabled (by rw [h]; decide))]; exact all.1
        · rw [esb, off]; exact all.2
      · have on' : (V opensBy.id).getLsbD 0 = true := by
          rw [eop, BitVec.getLsbD_and, paidOn, edif, BitVec.getLsbD_not, esame]; simp [same]
        obtain ⟨c, r', read', counted'⟩ := pendingRead rfl on'
        refine ⟨V ptrsC.a.id, c, r', ?_, ?_⟩
        · rw [← b22]; exact read'
        · rw [esb, on']; exact counted'
    · rw [← b1, ← b4]; exact amount
    · rw [← b8, ← b9, ← b10, ← b11, ← b23, ← b0, ← b2]
      exact settle
  · rw [← b1]
    intro h
    change V s.d.id = 5#64 ∨ V s.d.id = 6#64 at h
    rw [← pre, eqBefore rfl]
    exact outTx (by rw [paid]; rcases h with h | h <;> rw [h] <;> rfl)
  · rw [← b1]
    intro h
    change V s.d.id = 0#64 at h
    obtain ⟨next, p, r, e, read, atRoot, atStew, _⟩ := initFact rfl (by rw [k0, h]; rfl)
    have settle := outInit h
    rw [e, atRoot, atStew] at settle
    refine ⟨next, p, r, ?_, ?_⟩
    · rw [← b18]; exact read
    · rw [← b8, ← b9, ← b10, ← b11, ← b15, ← b21]
      exact settle
  · rw [← b1]
    intro h
    change V s.d.id = 4#64 at h
    obtain ⟨next, p, r, e, read, signed, _⟩ := repFact rfl (by rw [k4, h]; rfl)
    have settle := outRep h
    rw [e] at settle
    rw [← settle.held.1, ← noninit (by rw [h]; decide)] at signed
    refine ⟨next, p, r, ?_, ?_, ?_⟩
    · rw [← b18]; exact read
    · rw [← b2, ← b20, ← b11, ← b8, ← b10, ← b9]
      exact signed
    · rw [← b8, ← b9, ← b10, ← b11, ← b15, ← b2]
      exact settle
  · rw [← b1]
    intro h
    change V s.d.id = 5#64 at h
    have on_ : (V isImp.id).getLsbD 0 = true := by rw [k5, h]; rfl
    have offD : (V isDef.id).getLsbD 0 = false := by rw [k6, h]; rfl
    obtain ⟨next, p, r, e, read, one, _, now, counted, fewer, amount⟩ := impFact rfl on_
    have settle := outPaid (.inl h)
    rw [epb, offD, epp, offD] at settle
    simp only [Bool.false_eq_true, if_false, e] at settle
    refine ⟨next, p, r, V imp.2.id, ?_, one, ⟨V bySteps.id, now, ?_, counted, fewer, ?_⟩, ?_⟩
    · rw [← b18]; exact read
    · have paidOn : (V isPaid.id).getLsbD 0 = true := by rw [paid, h]; rfl
      by_cases same : byH.v V = wrH.v V
      · have off : (V opensBy.id).getLsbD 0 = false := by
          rw [eop, BitVec.getLsbD_and, edif, BitVec.getLsbD_not, esame]; simp [same]
        have all := openedAll rfl (enabled (by rw [h]; decide))
        refine ⟨V ptrsA.a.id, V curIm.codePtr.id, V curIm.rounds.id, ?_, ?_⟩
        · rw [← b22, same, ← written rfl (enabled (by rw [h]; decide))]; exact all.1
        · rw [esb, off]; exact all.2
      · have on' : (V opensBy.id).getLsbD 0 = true := by
          rw [eop, BitVec.getLsbD_and, paidOn, edif, BitVec.getLsbD_not, esame]; simp [same]
        obtain ⟨c, r', read', counted'⟩ := pendingRead rfl on'
        refine ⟨V ptrsC.a.id, c, r', ?_, ?_⟩
        · rw [← b22]; exact read'
        · rw [esb, on']; exact counted'
    · rw [← b4]; exact amount
    · rw [← b8, ← b9, ← b10, ← b11, ← b15, ← b2]
      exact settle
  · rw [← b1, ← b18, ← b19, ← b15, ← b21]
    intro h
    change V s.d.id = 0#64 at h
    obtain ⟨_, _, _, _, _, _, _, calls⟩ := initFact rfl (by rw [k0, h]; rfl)
    exact calls
  · rw [← b1]
    intro h
    change V s.d.id = 4#64 at h
    obtain ⟨next, p, r, e, _, _, call⟩ := repFact rfl (by rw [k4, h]; rfl)
    have settle := outRep h
    rw [e] at settle
    rw [← settle.held.1, ← noninit (by rw [h]; decide)] at call
    rw [← b18, ← b19, ← b0, ← b15, ← b11, ← b8, ← b10, ← b9]
    exact call
  · rw [← b1, ← b18, ← b19, ← b0, ← b15]
    intro h
    change V s.d.id = 5#64 at h
    obtain ⟨_, _, _, _, _, _, calls, _⟩ := impFact rfl (by rw [k5, h]; rfl)
    exact calls h

/-- Region 19 on an accepted call must have run this program. All call
evidence in the result uses the same scoped sponge as the parent. -/
theorem agile_took {rec : SRec}
    (hsem : BookSem agileBook mem (SemSponge H) rec) (hentry : rec.region = 19#64) (hok : rec.status = 0#64) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge agileBook mem H x rec) ∧
      Took H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) rec.carry rec.ret := by
  obtain ⟨blocks, hq, hscoped⟩ := bookSem_extract_spongeQueries hsem
  refine ⟨blocks, hq, ?_⟩
  cases hscoped with
  | mk r calls hruns hcalls =>
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have he := agile_lookup entryId entrySrc rfl src hsrc (hreg.trans hentry)
    subst src
    rw [← hret]
    exact meets_of_bwp entryId "ssq_agile" 1 8 entryProg
      (P := fun _ _ cs ret => Took H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) cs ret)
      (K := BookSem agileBook mem (ScopedSemSponge H (· ∈ blocks)))
      (fun _ _ _ _ _ _ _ _ hv => entry_bwp (Contract.isComp_scoped H _) hv)
      _ _ _ _ rs hclen (hst.trans hok) fun qr hqr => ⟨hlogOk qr hqr, fun c hcr => hcalls c (by
        rw [← hfilt]
        exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩)⟩

#assert_std_axioms Executed.of_eval Executed.apply entry_bwp agile_took

end PanZk.Zkvm.SolanaSquared.Agile
