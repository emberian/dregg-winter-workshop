-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagChild
import PanZk.Zkvm.SolanaSquaredAgileDagGoal

/-! # The certificate obligations selected by the actual Agile entry -/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked B isZeroW_bwp withG_bwp bit_mask mask_not)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64)
open PanZk.ZkLean.KernelPrelude (indexE)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def Identity (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (id digest ports exit perm : Dg) : Prop :=
  Ast.Checked H Q mem id.a ports ∧ Nm H Q exit (indexE id.b.toNat) ∧ Ast.Checked H Q mem id.c perm ∧
  digest = chain (comp H) [ports, ⟨id.b, 0#64, 0#64, 0#64⟩, perm] ∧
  ChainIn (comp H) (asked Q) Dg.zero [ports, ⟨id.b, 0#64, 0#64, 0#64⟩, perm]

def Request (mem : Heap) (sp : SpongeRel) (head : Word) (er info shape goal : Dg) : Prop :=
  Invocation mem sp head er shape goal info.a info.b info.c

def Admission (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (er info shape a b ports exit perm : Dg) (im : ImplArgs) : Prop :=
  Opened H Q mem a.b im ∧ ∃ goal, Goal H Q .admits (ports :: exit :: perm :: im.args) goal ∧
    Request mem sp b.a er info shape goal

def Replace (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (er info shape a b ports exit perm : Dg) (cur : ImplArgs) : Prop :=
  ∃ im code vk rounds bound goal,
    Admission H Q mem sp er info shape a b ports exit perm im ∧
    Migration H Q mem a.c code vk rounds bound ∧
    Goal H Q .migrates (code :: vk :: rounds :: bound :: changeArgs cur im) goal ∧
    Request mem sp b.b er info shape goal

def Improve (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (er info shape a b ports exit perm other : Dg) (cur : ImplArgs) : Prop :=
  let h := recAt mem a.c
  let t := recAt mem (a.c + 2#64)
  ∃ im toH nxt wit back nxt' wit' goal,
    Admission H Q mem sp er info shape a b ports exit perm im ∧
    Ast.Checked H Q mem h.a toH ∧ Ast.Checked H Q mem h.b nxt ∧ Ast.Checked H Q mem h.c wit ∧
    Ast.Checked H Q mem h.d back ∧ Ast.Checked H Q mem t.a nxt' ∧ Ast.Checked H Q mem t.b wit' ∧
    Pareto H Q mem sp (paretoArgs ports cur im [toH, nxt, wit, back, nxt', wit']) other goal ∧
    Request mem sp b.b er info shape goal

/-- The three certificates of a deferral. Equivalence and the change of layout are from the verifier that
the root is written for, `cur`. -/
def Defer (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (er info shape a b ports exit perm other : Dg) (cur : ImplArgs) : Prop :=
  let h := recAt mem a.c
  let t := recAt mem (a.c + 2#64)
  ∃ im toH nxt wit back nxt' wit' goal code vk rounds bound mg,
    Admission H Q mem sp er info shape a b ports exit perm im ∧
    Ast.Checked H Q mem h.a toH ∧ Ast.Checked H Q mem h.b nxt ∧ Ast.Checked H Q mem h.c wit ∧
    Ast.Checked H Q mem h.d back ∧ Ast.Checked H Q mem t.a nxt' ∧ Ast.Checked H Q mem t.b wit' ∧
    Pareto H Q mem sp (paretoArgs ports cur im [toH, nxt, wit, back, nxt', wit']) other goal ∧
    Request mem sp b.b er info shape goal ∧
    Migration H Q mem a.d code vk rounds bound ∧
    Goal H Q .migrates (code :: vk :: rounds :: bound :: changeArgs cur im) mg ∧
    Request mem sp b.c er info shape mg

def Calls (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel) : Prop :=
  let kind := (B mem 1).d
  let er := B mem 5
  let info := B mem 6
  let shape := B mem 7
  let a := B mem 18
  let b := B mem 19
  ∃ ports exit perm cur,
    ((kind = 0#64 ∨ kind = 4#64 ∨ kind = 5#64 ∨ kind = 6#64) → Identity H Q mem (B mem 20) (B mem 3) ports exit perm) ∧
    (kind ≠ 0#64 → Opened H Q mem a.a cur) ∧
    (kind = 0#64 → ∃ im, Admission H Q mem sp er info shape a b ports exit perm im) ∧
    (kind = 4#64 → Replace H Q mem sp er info shape a b ports exit perm cur) ∧
    (kind = 5#64 → Improve H Q mem sp er info shape a b ports exit perm (B mem 12) cur) ∧
    (kind = 6#64 → Defer H Q mem sp er info shape a b ports exit perm (B mem 12) cur)

private theorem guarded {α : Type} {body : SemM α} {c : W .mask}
    (P : Prop) (hc : c.id < n)
    (rule : ∀ g' n' es', n < n' →
      SemBWP mem sp (BookSem agileBook mem sp) V g' true n' es' body (fun _ _ _ => P)) :
    SemBWP mem sp (BookSem agileBook mem sp) V g true n es (withGuard c body)
      (fun _ _ _ => (V c.id).getLsbD 0 = true → P) := by
  refine bwp_withGuard_tail hc ?_
  intro g' n' es' le _
  by_cases t : (V c.id).getLsbD 0 = true
  · rw [t]
    exact (rule g' n' es' le).weaken fun _ _ _ _ h _ => h
  · exact ignoreResult_bwp.weaken fun _ _ _ _ _ h => absurd h t

private theorem needs_bwp {a b c : W .mask} (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g true n es (orAllW a [b, c])
      (fun o m _ => n ≤ m ∧ o.id < m ∧ V o.id = (V a.id ||| V b.id) ||| V c.id) := by
  unfold orAllW
  rw [List.foldlM_cons]
  bstep ab e
  rw [List.foldlM_cons]
  bstep abc e'
  exact .pure fun _ _ _ => ⟨by omega, by wlt, by rw [e', e]⟩

set_option maxHeartbeats 18000000 in
theorem calls_bwp (hs : IsComp (comp H) (asked Q) sp) :
    SemBWP mem sp (BookSem agileBook mem sp) V ⟨10⟩ true 11 es entryProg
      (fun _ _ _ => Calls H Q mem sp) := by
  unfold entryProg
  bstep zero z0
  bstep one z1
  bstep two z2
  bstep three z3
  bstep four z4
  bstep five z5
  bfrag Ast.dictM_bwp hs with _dict dictOk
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
  rename DW.Lt ptrsA _ => pa
  rename DW.Lt ptrsB _ => pb
  rename DW.Lt envMeta _ => em
  rename DW.Lt idAst _ => ia
  have := sl.d
  have ⟨_, _, _, _⟩ := pa
  have := pb.a
  have := pb.b
  have := pb.c
  have ⟨_, _, _, _⟩ := em
  have ⟨_, _, _, _⟩ := ia
  iterate 7
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  bstep six z6
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  try dsimp only
  bfrag isZeroW_bwp (by wlt) with isInit k0
  bstep isFund k1
  bstep isDep k2
  bstep isStep k3
  bstep isRep k4
  bstep isImp k5
  bstep isDef k6
  bstep isPaid kp
  rw [z4] at k4
  rw [z5] at k5
  rw [z6] at k6
  bfrag needs_bwp (by wlt) (by wlt) (by wlt) with needs hn
  refine SemBWP.step (withG_bwp
    (fun (o : DW × DW × DW) m => o.1.Lt m ∧ o.2.1.Lt m ∧ o.2.2.Lt m)
    (fun o => Identity H Q mem (idAst.v V) (idH.v V) (o.1.v V) (o.2.1.v V) (o.2.2.v V))
    (by wlt) ?_) ?_
  · intro g' b n' es' _ _
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro p _ _ _ ⟨_, ⟨_, _⟩, hp⟩
    bfrag Ast.natHashM_bwp (Ast.nat_of_call hs) (by wlt) with e ex
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro l _ _ _ ⟨_, ⟨_, _⟩, hl⟩
    bfrag chainM_bwp hs _ (by dlt) (by dall) with got eq
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, same⟩
    refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt⟩, fun t => ?_⟩
    have cd := eq t
    simp only [List.map_cons, List.map_nil, dw0 z0] at cd
    have z : (⟨idAst.b, zero, zero, zero⟩ : DW).v V = ⟨V idAst.b.id, 0#64, 0#64, 0#64⟩ :=
      Dg.ext rfl z0 z0 z0
    rw [z] at cd
    exact ⟨hp t dictOk, ex t dictOk, hl t dictOk, (same t).symm.trans cd.1, cd.2⟩
  intro ids _ _ _ ⟨_, ⟨_, _, _⟩, idsRead⟩
  try dsimp only
  bstep notInit kn
  refine SemBWP.step (withG_bwp Below
    (fun o => Ast.Dict H Q mem → Opened H Q mem (V ptrsA.a.id) (implArgs V o))
    (by wlt) fun _ _ _ _ _ _ => open_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
  intro cur _ _ _ ⟨_, hcur, curOpened⟩
  iterate 10
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  refine SemBWP.step (guarded (∃ im, Admission H Q mem sp (er.v V) (envMeta.v V) (zShape.v V)
      (ptrsA.v V) (ptrsB.v V) (ids.1.v V) (ids.2.1.v V) (ids.2.2.v V) im) (by wlt) ?_) ?_
  · intro _ _ _ _
    refine SemBWP.step (open_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
    intro im _ _ _ ⟨_, him, imRead⟩
    bfrag admit_bwp hs (by dlt) (by dlt) (by dlt) (him.mono (by omega)) with adm eadm
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _ua da
    refine ignoreResult_bwp.weaken ?_
    intro _ _ _ _ _
    exact ⟨_, imRead rfl dictOk, _, eadm dictOk, da⟩
  intro _ _ _ _ init
  try dsimp only
  iterate 7
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  refine SemBWP.step (guarded (Replace H Q mem sp (er.v V) (envMeta.v V) (zShape.v V)
      (ptrsA.v V) (ptrsB.v V) (ids.1.v V) (ids.2.1.v V) (ids.2.2.v V) (implArgs V cur)) (by wlt) ?_) ?_
  · intro _ _ _ _
    refine SemBWP.step (open_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
    intro im _ _ _ ⟨_, him, imRead⟩
    refine SemBWP.step (mig_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
    intro mig _ _ _ ⟨_, ⟨_, _, _, _⟩, migRead⟩
    try dsimp only
    iterate 6
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bfrag admit_bwp hs (by dlt) (by dlt) (by dlt) (him.mono (by omega)) with adm eadm
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _ua da
    bfrag migrate_bwp hs (by dlt) (by dlt) (by dlt) (by dlt)
      (hcur.mono (by omega)) (him.mono (by omega)) with mg emg
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _um dm
    refine ignoreResult_bwp.weaken ?_
    intro _ _ _ _ _
    exact ⟨_, _, _, _, _, _, ⟨imRead rfl dictOk, _, eadm dictOk, da⟩, migRead dictOk, emg dictOk, dm⟩
  intro _ _ _ _ rep
  iterate 5
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  refine SemBWP.step (guarded (Improve H Q mem sp (er.v V) (envMeta.v V) (zShape.v V)
      (ptrsA.v V) (ptrsB.v V) (ids.1.v V) (ids.2.1.v V) (ids.2.2.v V) (other.v V) (implArgs V cur)) (by wlt) ?_) ?_
  · intro _ _ _ _
    refine SemBWP.step (open_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
    intro im _ _ _ ⟨_, him, imRead⟩
    iterate 9
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    rintro ⟨toPtr, nxtPtr, witPtr, backPtr⟩ _ _ _ ⟨_, _, _, _, _, hdr, _⟩
    try dsimp only at *
    bstep p2 e2
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    rintro ⟨nextPtr, witnessPtr, x, y⟩ _ _ _ ⟨_, _, _, _, _, more, _⟩
    try dsimp only at *
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro toH _ _ _ ⟨_, ⟨_, _⟩, etoH⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro nxt _ _ _ ⟨_, ⟨_, _⟩, enxt⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro wit _ _ _ ⟨_, ⟨_, _⟩, ewit⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro back _ _ _ ⟨_, ⟨_, _⟩, eback⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro next _ _ _ ⟨_, ⟨_, _⟩, enext⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro witness _ _ _ ⟨_, ⟨_, _⟩, ewitness⟩
    bfrag admit_bwp hs (by dlt) (by dlt) (by dlt) (him.mono (by omega)) with adm eadm
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _ua da
    bfrag pareto_bwp hs z0 (by wlt) (by dlt) (hcur.mono (by omega)) (him.mono (by omega))
      (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) with pg epg
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _up dp
    refine ignoreResult_bwp.weaken ?_
    intro _ _ _ _ _
    have h : (⟨V toPtr.id, V nxtPtr.id, V witPtr.id, V backPtr.id⟩ : Dg) = recAt mem (V ptrsA.c.id) :=
      Dg.ext (hdr rfl).1 (hdr rfl).2.1 (hdr rfl).2.2.1 (hdr rfl).2.2.2
    have m : (⟨V nextPtr.id, V witnessPtr.id, V x.id, V y.id⟩ : Dg) = recAt mem (V ptrsA.c.id + 2#64) := by
      rw [← e2]; exact Dg.ext (more rfl).1 (more rfl).2.1 (more rfl).2.2.1 (more rfl).2.2.2
    dsimp only [Improve, DW.v]
    rw [← h, ← m]
    exact ⟨_, _, _, _, _, _, _, _, ⟨imRead rfl dictOk, _, eadm dictOk, da⟩,
      etoH rfl dictOk, enxt rfl dictOk, ewit rfl dictOk, eback rfl dictOk, enext rfl dictOk,
      ewitness rfl dictOk, epg dictOk, dp⟩
  intro _ _ _ _ imp
  refine SemBWP.step (guarded (Defer H Q mem sp (er.v V) (envMeta.v V) (zShape.v V)
      (ptrsA.v V) (ptrsB.v V) (ids.1.v V) (ids.2.1.v V) (ids.2.2.v V) (other.v V) (implArgs V cur)) (by wlt) ?_) ?_
  · intro _ _ _ _
    iterate 2
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    refine SemBWP.step (open_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
    intro im _ _ _ ⟨_, him, imRead⟩
    iterate 9
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    rintro ⟨toPtr, nxtPtr, witPtr, backPtr⟩ _ _ _ ⟨_, _, _, _, _, hdr, _⟩
    try dsimp only at *
    bstep p2 e2
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    rintro ⟨nextPtr, witnessPtr, x, y⟩ _ _ _ ⟨_, _, _, _, _, more, _⟩
    try dsimp only at *
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro toH _ _ _ ⟨_, ⟨_, _⟩, etoH⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro nxt _ _ _ ⟨_, ⟨_, _⟩, enxt⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro wit _ _ _ ⟨_, ⟨_, _⟩, ewit⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro back _ _ _ ⟨_, ⟨_, _⟩, eback⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro next _ _ _ ⟨_, ⟨_, _⟩, enext⟩
    refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
    intro witness _ _ _ ⟨_, ⟨_, _⟩, ewitness⟩
    refine SemBWP.step (mig_bwp hs z1 (by wlt) (by wlt) (by wlt)) ?_
    intro mig _ _ _ ⟨_, ⟨_, _, _, _⟩, migRead⟩
    try dsimp only
    bfrag admit_bwp hs (by dlt) (by dlt) (by dlt) (him.mono (by omega)) with adm eadm
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _ua da
    bfrag pareto_bwp hs z0 (by wlt) (by dlt) (hcur.mono (by omega)) (him.mono (by omega))
      (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) with pg epg
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _up dp
    bfrag migrate_bwp hs (by dlt) (by dlt) (by dlt) (by dlt)
      (hcur.mono (by omega)) (him.mono (by omega)) with mg emg
    bfrag runDagM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)
      (by wlt) (by wlt) (by wlt) with _um dm
    refine ignoreResult_bwp.weaken ?_
    intro _ _ _ _ _
    have h : (⟨V toPtr.id, V nxtPtr.id, V witPtr.id, V backPtr.id⟩ : Dg) = recAt mem (V ptrsA.c.id) :=
      Dg.ext (hdr rfl).1 (hdr rfl).2.1 (hdr rfl).2.2.1 (hdr rfl).2.2.2
    have m : (⟨V nextPtr.id, V witnessPtr.id, V x.id, V y.id⟩ : Dg) = recAt mem (V ptrsA.c.id + 2#64) := by
      rw [← e2]; exact Dg.ext (more rfl).1 (more rfl).2.1 (more rfl).2.2.1 (more rfl).2.2.2
    dsimp only [Defer, DW.v]
    rw [← h, ← m]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨imRead rfl dictOk, _, eadm dictOk, da⟩,
      etoH rfl dictOk, enxt rfl dictOk, ewit rfl dictOk, eback rfl dictOk, enext rfl dictOk,
      ewitness rfl dictOk, epg dictOk, dp, migRead dictOk, emg dictOk, dm⟩
  intro _ _ _ _ dfr
  refine ignoreResult_bwp.weaken ?_
  intro _ _ _ _ _
  dsimp only [Calls]
  rw [← b1, ← b3, ← b5, ← b6, ← b7, ← b12, ← b18, ← b19, ← b20]
  refine ⟨ids.1.v V, ids.2.1.v V, ids.2.2.v V, implArgs V cur, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply idsRead rfl
    rw [hn, kp, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, k0, k4, k5, k6, bit_mask, bit_mask, bit_mask, bit_mask]
    change V s.d.id = 0#64 ∨ V s.d.id = 4#64 ∨ V s.d.id = 5#64 ∨ V s.d.id = 6#64 at h
    rcases h with h | h | h | h <;> rw [h] <;> rfl
  · intro h
    change V s.d.id ≠ 0#64 at h
    exact curOpened rfl (by rw [kn, k0, mask_not, bit_mask]; simp [h]) dictOk
  · intro h
    change V s.d.id = 0#64 at h
    exact init (by rw [k0, h]; rfl)
  · intro h
    change V s.d.id = 4#64 at h
    exact rep (by rw [k4, h]; rfl)
  · intro h
    change V s.d.id = 5#64 at h
    exact imp (by rw [k5, h]; rfl)
  · intro h
    change V s.d.id = 6#64 at h
    exact dfr (by rw [k6, h]; rfl)

theorem entry_calls {r : SRec} (hs : IsComp (comp H) (asked Q) sp)
    (run : BookSem agileBook mem sp r) (reg : r.region = 19#64) (ok : r.status = 0#64) :
    Took H Q mem sp r.carry r.ret ∧ Calls H Q mem sp :=
  ⟨eval_unpack run ok entryId "ssq_agile" 8 entryProg reg rfl
    (fun _ _ cs ret => Took H Q mem sp cs ret) (fun _ _ _ _ _ _ _ _ hv => entry_bwp hs hv),
   eval_unpack run ok entryId "ssq_agile" 8 entryProg reg rfl
    (fun _ _ _ _ => Calls H Q mem sp) (fun _ _ _ _ _ _ _ _ _ => calls_bwp hs)⟩

#assert_std_axioms calls_bwp entry_calls

end PanZk.Zkvm.SolanaSquared.Agile.Dag
