-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryIds
import PanZk.Zkvm.SolanaSquaredAgileEntryPost
import PanZk.Zkvm.SolanaSquaredAgileEntryStep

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

structure Took (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel) (cs : List Word) (ret : Word) : Prop where
  dictionary : ∃ V n, Executed mem sponge V n dictM ()
  terms : dgAt cs 4 = chain (comp H) (termBlocks mem) ∧ ChainIn (comp H) (asked Q) Dg.zero (termBlocks mem)
  store : (B mem 4).b.toNat ≤ 1
  kind : (B mem 1).d.toNat ≤ 5
  small : (B mem 1).a.toNat < lim ∧ (B mem 1).b.toNat < lim ∧ (B mem 1).c.toNat < lim
  init : (B mem 1).d = 0#64 → dgAt cs 0 = Dg.zero
  fund : (B mem 1).d = 1#64 → (B mem 9).c.toNat < lim
  deposit : (B mem 1).d = 2#64 → (B mem 9).c.toNat < lim ∧ (B mem 9).d.toNat < lim
  moved : ∃ (impl : Dg) (codePtr rounds g0 g1 u v : Word),
    ((B mem 1).d ≠ 0#64 →
      ImplOpened H Q mem sponge (B mem 18).a impl codePtr rounds ∧
      OpensHeld H Q (dgAt cs 0) impl (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c) ∧
    Selected H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) impl (B mem 0) (B mem 2)
      (B mem 1) (B mem 15) (B mem 21) g0 g1 u v ∧
    ((B mem 1).d = 3#64 → StepRan mem sponge (B mem 0) (B mem 1) (B mem 2) (B mem 4) (B mem 8)
      (B mem 9) (B mem 10) (B mem 11) (B mem 15) (B mem 16) (B mem 17) (B mem 19) (B mem 20)
      (B mem 21) impl codePtr rounds (dgAt cs 0) g0 g1 u v)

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
  rename DW.Lt s _ => sl
  rename DW.Lt cfg _ => cl
  rename DW.Lt at_ _ => al
  rename DW.Lt ptrsA _ => pl
  have ⟨_, _, _, _⟩ := sl
  have := cl.b
  have := al.c
  have := al.d
  have := pl.a
  bfrag chainM_bwp hs _ (by dlt) (by dall) with terms et
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, eqTerms⟩
  bfrag requireLeW_bwp (by wlt) (by wlt) with _u1 store
  bfrag requireLeW_bwp (by wlt) (by wlt) with _u2 kind
  bfrag isZeroW_bwp (by wlt) with isInit k0
  bstep isFund k1
  bstep isDep k2
  bstep isStep k3
  bstep isRep k4
  bstep isImp k5
  rw [z1] at k1 store
  rw [z2] at k2
  rw [z3] at k3
  rw [z4] at k4
  rw [z5] at k5 kind
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  try dsimp only
  bstep notInit kn
  refine SemBWP.step (withG_bwp (body := openImplM ptrsA.a zero one)
    (fun o m => o.digest.Lt m ∧ o.codePtr.id < m ∧ o.rounds.id < m)
    (fun o => ImplOpened H Q mem sponge (V ptrsA.a.id) (o.digest.v V) (V o.codePtr.id) (V o.rounds.id))
    (by wlt) fun _ _ _ _ _ _ => openImplM_bwp hs z0 z1 (by wlt) (by wlt) (by wlt)) ?_
  intro curIm _ _ _ ⟨_, ⟨_, _, _⟩, opened⟩
  refine SemBWP.step (withG_bwp (body := heldComM zero curIm.digest curRoot steward s.a s.b s.c)
    (fun o m => o.Lt m)
    (fun o => OpensHeld H Q (o.v V) (curIm.digest.v V) (curRoot.v V) (steward.v V) (V s.a.id) (V s.b.id) (V s.c.id))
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
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  bstep kCode zk
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  refine SemBWP.step ignoreResult_bwp ?_
  intro init _ _ _ _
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
    (body := stepM zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward curIm beforeCom)
    (fun o m => o.1.id < m ∧ o.2.1.id < m ∧ o.2.2.1.id < m ∧ o.2.2.2.id < m)
    (fun o => StepRan mem sponge (curRoot.v V) (s.v V) (steward.v V) (cfg.v V)
      (tx.v V) (at_.v V) (me.v V) (inst.v V) (newRoot.v V) (flows.v V) (swept.v V) (ptrsB.v V)
      (idAst.v V) (newSteward.v V) (curIm.digest.v V) (V curIm.codePtr.id) (V curIm.rounds.id)
      (beforeCom.v V) (V o.1.id) (V o.2.1.id) (V o.2.2.1.id) (V o.2.2.2.id))
    (by wlt) fun _ _ _ _ _ _ => stepRun_bwp z0 z1 z2 z3 zk (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
      (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by dlt)) ?_
  intro st _ _ _ ⟨_, ⟨_, _, _, _⟩, ran⟩
  try dsimp only
  refine SemBWP.step ignoreResult_bwp ?_
  intro repBy _ _ _ _
  refine SemBWP.step ignoreResult_bwp ?_
  intro imp _ _ _ _
  try dsimp only
  have addB : V s.d.id = 1#64 → V bountyAdd.id = V at_.c.id := fun h => by rw [ab, k1, h]; rfl
  have add0 : V s.d.id = 2#64 → V dep0.id = V at_.c.id := fun h => by rw [ad0, k2, h]; rfl
  have add1 : V s.d.id = 2#64 → V dep1.id = V at_.d.id := fun h => by rw [ad1, k2, h]; rfl
  let z : DW := ⟨zero, zero, zero, zero⟩
  let confirm := fun (held' : DW) (gain0 : W .u64) => withGuard isImp (do
    let otherFirst ← neZeroW swept.c
    let left ← muxD otherFirst other me
    let right ← muxD otherFirst me other
    let tag ← constW portTag
    let c ← chainM z [⟨tag, zero, zero, zero⟩, me, vk, wantBefore, held', ⟨at_.a, gain0, cfg.a, zero⟩]
    sameD salt c
    let salted ← hashD salt z
    let wantTx ← chainM z [salted, left, right]
    sameD tx wantTx)
  change SemBWP _ _ _ _ _ _ _ _ (finishM zero isInit isFund isDep isStep isRep isImp
    init.1 init.2.1 init.2.2 repBy imp.1 imp.2 curIm.digest curRoot s steward newRoot newSteward tx at_ me inst
    bountyAdd dep0 dep1 st.1 st.2.1 st.2.2.1 st.2.2.2 confirm) _
  refine (finish_bwp hs z0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) k0 k1 k2 k3 k4 k5 addB add0 add1).weaken ?_
  intro ret _ _ _ out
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
  refine ⟨⟨_, _, dict rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, curIm.digest.v V, V curIm.codePtr.id,
    V curIm.rounds.id, V st.1.id, V st.2.1.id, V st.2.2.1.id, V st.2.2.2.id, ?_, ?_, ?_⟩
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
    exact ⟨opened rfl (enabled h), old rfl (enabled h)⟩
  · rw [← b8, ← b9, ← b10, ← b11, ← b0, ← b2, ← b1, ← b15, ← b21]
    exact out
  · rw [← b0, ← b1, ← b2, ← b4, ← b8, ← b9, ← b10, ← b11, ← b15, ← b16, ← b17, ← b19, ← b20, ← b21]
    intro h
    change V s.d.id = 3#64 at h
    rw [noninit (by rw [h]; decide)]
    exact ran rfl (by rw [k3, h]; rfl)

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
