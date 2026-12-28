-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryClock
import PanZk.Zkvm.DirectoryEditChild.Auth

/-! Rules for the drained clock's replay, lease authority and metadata.
All offsets below are words from the start of the same heap. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryClock

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open DirectoryFrame (Wire)
open DirectoryEditChild
open DirectoryIndex (Canonical Node sameNodeM_bwp checkCanonicalM_bwp)
open PanZk.Zkvm.MlDsaBook (bwp_sameL vs)

set_option autoImplicit false

abbrev Input := Nat → Word
def values (V : Nat → Word) (x : Nat → Wire) : Input := fun i => V (x i).id
def blk (x : Input) (i : Nat) := dgS x (4*i)
def node (x : Input) (j : Nat) : D50 :=
  ⟨x j, x (j+1), x (j+2), x (j+3), x (j+4), x (j+5), x (j+6)⟩
def readMeta (x : Input) (j : Nat) : DirectoryMeta :=
  ⟨node x j, x (j+7), node x (j+8), x (j+15), dgS x (j+16), x (j+20), x (j+21),
    dgS x (j+24), dgS x (j+28)⟩
def roster (x : Input) : ReceiptRosterVal := ⟨x 424, x 425, fun i => blk x (96 + i.val)⟩
def lease (x : Input) : LeaseCfgVal := ⟨dgS x 366, x 370, x 371, x 372⟩
def ws (x : Input) : Input := fun i => x (84+i)

variable {mem : Heap} {sp : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask}
  {n : Nat} {es : ESt} {H : Comp} {Q : Asked} {P : Permutation}
  {x : Nat → Wire} {z : Wire}

def Small (x : Nat → Wire) (n : Nat) : Prop := ∀ i, (x i).id < n
theorem Small.mono {m : Nat} (hx : Small x n) (h : n ≤ m) : Small x m :=
  fun i => Nat.lt_of_lt_of_le (hx i) h
theorem Small.dg (hx : Small x n) (i : Nat) : (dwFrom x i).Lt n :=
  ⟨hx _, hx _, hx _, hx _⟩
theorem Small.bl (hx : Small x n) (i : Nat) : (block x i).Lt n := hx.dg _
theorem Small.nd (hx : Small x n) (i : Nat) : (nodeAt x i).Lt n :=
  ⟨hx.dg _, hx _, hx _, hx _⟩
theorem Small.mt (hx : Small x n) (i : Nat) : (metaAt x i).Lt n :=
  ⟨hx.nd _, hx _, hx.nd _, hx _, hx.dg _, hx _, hx _, hx.dg _, hx.dg _⟩

def clockEdit (P : Permutation) (x : Input) : Dg :=
  hashEdit P (node x 348) 4#64 (hashClock P (x 9)) Dg.zero

structure Replay (P : Permutation) (x : Input) : Prop where
  mono : (x 65).toNat ≤ (x 9).toNat
  op : blk x 16 = ⟨4#64, x 65, x 9, 0#64⟩
  noFee : blk x 17 = Dg.zero
  checked : blk x 18 = ⟨0#64, 0#64, 0#64, 1#64⟩
  counts : blk x 19 = ⟨0#64, 0xffffffffffffffff#64, x 199, x 199⟩
  digest : blk x 20 = clockEdit P x
  unchanged : ∀ i < 50, x (134+i) = x (84+i)

set_option maxHeartbeats 1000000 in
theorem replayM_bwp (hp : Book.IsPerm P sp) (len : ∀ l, l.length = 25 → (P l).length = 25)
    (hx : Small x n) (hz : z.id < n) (ez : V z.id = 0#64) :
    SemBWP mem sp C V g true n es (replayM x z) (fun _ m _ =>
      n ≤ m ∧ Replay P (values V x)) := by
  dsimp only [replayM]
  bstep one e1
  bstep op e4
  bstep deadline ed
  have y := hx 65
  have t := hx 9
  have l := hx 199
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, le⟩
  refine (sameD_bwp ((hx.bl 16).mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, a⟩
  refine (sameD_bwp ((hx.bl 17).mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, b⟩
  refine (sameD_bwp ((hx.bl 18).mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, c⟩
  refine (sameD_bwp ((hx.bl 19).mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, d⟩
  refine (hashClockM_bwp hp len (by omega) (by omega) ez).step ?_
  intro stmt _ _ _ ⟨_, bs, es', _⟩
  refine (hashEditM_bwp hp len ((hx.nd 348).mono (by omega)) (by omega) bs (by dlt)
    (by omega) ez).step ?_
  intro edit _ _ _ ⟨_, be, ee⟩
  refine (sameD_bwp ((hx.bl 20).mono (by omega)) be).step ?_
  intro _ _ _ _ ⟨_, e⟩
  refine (bwp_sameL rfl _ _ (by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact Nat.lt_of_lt_of_le (hx _) (by omega)) (by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact Nat.lt_of_lt_of_le (hx _) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, same⟩
  refine ⟨by omega, le rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [DW.v, e4, ez] using! a rfl
  · simpa only [DW.v, ez] using! b rfl
  · simpa only [DW.v, ez, e1] using! c rfl
  · simpa only [DW.v, ez, ed] using! d rfl
  · have vz : (⟨z,z,z,z⟩ : DW).v V = Dg.zero := Dg.ext ez ez ez ez
    rw [e4, es', vz] at ee
    exact (e rfl).trans ee
  · intro i hi
    simpa [vs, List.getD_eq_getElem?_getD, hi] using! same i (by simpa using hi) (by simpa using hi)

structure Roots (gap recRoot : D50) (nf : Dg) (m : DirectoryMeta) : Prop where
  gaps : m.gapRoot = gap
  records : m.recRoot = recRoot
  fees : m.nfRoot = nf
  room : m.liveCount.toNat < 0xffffffff
  next : m.nextFree = m.liveCount + 1#64

theorem rootsM_bwp {sf : StateFieldsW} {m : MetaW} (hsf : sf.Lt n) (hm : m.Lt n) :
    SemBWP mem sp C V g true n es (rootsM sf m) (fun _ k _ =>
      n ≤ k ∧ Roots (sf.gapRoot.val V) (sf.recRoot.val V) (sf.nfRoot.v V) (m.val V)) := by
  obtain ⟨bg, bn, br, bl, bf, _⟩ := hm
  unfold rootsM
  refine (sameNodeM_bwp bg hsf.1).step ?_
  intro _ _ _ _ ⟨_, eg⟩
  refine (sameNodeM_bwp (br.mono (by omega)) (hsf.2.1.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, er⟩
  refine (sameD_bwp (bf.mono (by omega)) (hsf.2.2.2.2.1.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, ef⟩
  bstep limit el
  bstep _ok hc
  bstep next en
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, eq⟩
  rw [el] at hc
  exact ⟨by omega, eg, er, ef rfl, hc, (eq rfl).trans en⟩

structure Metadata (H : Comp) (Q : Asked) (x : Input) (gap recRoot : D50) (nf : Dg) : Prop where
  before : blk x 10 = (readMeta x 184).commit H
  after : blk x 11 = (readMeta x 216).commit H
  roots : Roots gap recRoot nf (readMeta x 184)
  step : readMeta x 216 = { readMeta x 184 with metaSlot := x 9, v2Chain := H (readMeta x 184).v2Chain (blk x 20) }
  asked : Q (readMeta x 184).v2Chain (blk x 20)

private theorem metadata_step {m t : DirectoryMeta} {a b : D50} {c h : Dg} {s : Word}
    (p : Roots a b c m) (q : Roots a b c t) (l : t.liveCount = m.liveCount)
    (u : t.metaSlot = s) (v : t.mailCount = m.mailCount) (w : t.mailRoot = m.mailRoot)
    (j : t.v2Chain = h) : t = { m with metaSlot := s, v2Chain := h } := by
  cases m; cases t
  simp only [DirectoryMeta.mk.injEq]
  exact ⟨q.gaps.trans p.gaps.symm, q.next.trans (by rw [l, ← p.next]),
    q.records.trans p.records.symm, l, q.fees.trans p.fees.symm, u, v, w, j⟩

set_option maxHeartbeats 1000000 in
theorem metadataM_bwp {sf : StateFieldsW} (hs : IsComp H Q sp) (hx : Small x n)
    (hsf : sf.Lt n) (hz : z.id < n) (ez : V z.id = 0#64) :
    SemBWP mem sp C V g true n es (metadataM x sf z) (fun _ m _ => n ≤ m ∧
      Metadata H Q (values V x) (sf.gapRoot.val V) (sf.recRoot.val V) (sf.nfRoot.v V)) := by
  unfold metadataM
  refine (openMetaM_bwp hs (hx.bl 10) (hx.mt 184) hz ez).step ?_
  intro _ _ _ _ ⟨_, _, _, h0⟩
  refine (openMetaM_bwp hs ((hx.bl 11).mono (by omega)) ((hx.mt 216).mono (by omega))
    (by omega) ez).step ?_
  intro _ _ _ _ ⟨_, _, _, h1⟩
  refine (rootsM_bwp (hsf.mono (by omega)) ((hx.mt 184).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, h2⟩
  refine (rootsM_bwp (hsf.mono (by omega)) ((hx.mt 216).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, h3⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hx.mt 216).2.2.2.1 (by omega))
    (Nat.lt_of_lt_of_le (hx.mt 184).2.2.2.1 (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hl⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hx.mt 216).2.2.2.2.2.1 (by omega))
    (Nat.lt_of_lt_of_le (hx 9) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, ht⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hx.mt 216).2.2.2.2.2.2.1 (by omega))
    (Nat.lt_of_lt_of_le (hx.mt 184).2.2.2.2.2.2.1 (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hc⟩
  refine (sameD_bwp ((hx.mt 216).2.2.2.2.2.2.2.1.mono (by omega))
    ((hx.mt 184).2.2.2.2.2.2.2.1.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hr⟩
  refine (hashD_bwp hs ((hx.mt 184).2.2.2.2.2.2.2.2.mono (by omega))
    ((hx.bl 20).mono (by omega))).step ?_
  intro d _ _ _ ⟨_, bd, hd⟩
  refine (sameD_bwp ((hx.mt 216).2.2.2.2.2.2.2.2.mono (by omega)) bd).weaken ?_
  intro _ _ _ _ ⟨_, hv⟩
  exact ⟨by omega, h0, h1, h2, metadata_step h2 h3 (hl rfl) (ht rfl) (hc rfl) (hr rfl)
    ((hv rfl).trans (hd rfl).1), (hd rfl).2⟩

def authBlocks (H : Comp) (top home : D50) (cfg : LeaseCfgVal) (r : ReceiptRosterVal) :=
  [commitD50 H top, commitD50 H home, cfg.treasury,
    ⟨cfg.leasePrice, cfg.maxTerm, cfg.graceSlots, 0#64⟩, r.commit H]

def nodeAsked (Q : Asked) (a : D50) := Q ⟨a.a,a.b,a.c,a.d⟩ ⟨a.e,a.f,a.g,0#64⟩

structure Authority (H : Comp) (Q : Asked) (x : Input) (top : D50) : Prop where
  canonical : Canonical (node x 348)
  topAsked : nodeAsked Q top
  homeAsked : nodeAsked Q (node x 348)
  rosterAsked : ChainIn H Q Dg.zero
    (⟨x 424, x 425, 0#64, 0#64⟩ :: (List.finRange 10).map (roster x).rk)
  dir : blk x 13 = chain H (authBlocks H top (node x 348) (lease x) (roster x))
  dirAsked : ChainIn H Q Dg.zero (authBlocks H top (node x 348) (lease x) (roster x))
  auth : blk x 3 = chain H [blk x 13, blk x 14]
  authAsked : ChainIn H Q Dg.zero [blk x 13, blk x 14]
  enabled : blk x 4 ≠ Dg.zero

set_option maxHeartbeats 1600000 in
theorem authorityM_bwp {top : Node} (hs : IsComp H Q sp) (hx : Small x n)
    (ht : top.Lt n) (hz : z.id < n) (ez : V z.id = 0#64) :
    SemBWP mem sp C V g true n es (authorityM x top z) (fun _ m _ =>
      n ≤ m ∧ Authority H Q (values V x) (top.val V)) := by
  have vz : (⟨z,z,z,z⟩ : DW).v V = Dg.zero := Dg.ext ez ez ez ez
  unfold authorityM
  refine (checkCanonicalM_bwp (hx.nd 348)).step ?_
  intro _ _ _ _ ⟨_, can⟩
  refine (commitD50M_bwp hs (ht.mono (by omega)) (by omega) ez).step ?_
  intro tc _ _ _ ⟨_, bt, et, qt⟩
  refine (commitD50M_bwp hs ((hx.nd 348).mono (by omega)) (by omega) ez).step ?_
  intro hc _ _ _ ⟨_, bh, eh, qh⟩
  have u := hx 424
  have v := hx 425
  refine (chainM_bwp hs _ (by dlt) (fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · dlt
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact (hx.bl _).mono (by omega))).step ?_
  intro rc _ _ _ ⟨_, br, er⟩
  have r := er rfl
  have rh : (⟨x 424,x 425,z,z⟩ : DW).v V = ⟨V (x 424).id,V (x 425).id,0#64,0#64⟩ :=
    Dg.ext rfl rfl ez ez
  simp only [List.map_cons, List.map_map, Function.comp_def, vz, rh] at r
  have rr : rc.v V = (roster (values V x)).commit H := r.1
  have a := hx 370
  have b := hx 371
  have c := hx 372
  refine (chainM_bwp hs _ (by dlt) (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact bt.mono (by omega)
    · exact bh.mono (by omega)
    · exact (hx.dg _).mono (by omega)
    · dlt
    · exact br.mono (by omega))).step ?_
  intro dc _ _ _ ⟨_, bd, ed⟩
  have d := ed rfl
  have ld : (⟨x 370,x 371,x 372,z⟩ : DW).v V =
      ⟨V (x 370).id,V (x 371).id,V (x 372).id,0#64⟩ := Dg.ext rfl rfl rfl ez
  simp only [List.map_cons, List.map_nil, vz, et, eh, rr, ld] at d
  refine (sameD_bwp bd ((hx.bl 13).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, dd⟩
  refine (chainM_bwp hs _ (by dlt) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact (hx.bl _).mono (by omega))).step ?_
  intro ac _ _ _ ⟨_, ba, ea⟩
  have auth := ea rfl
  rw [vz] at auth
  refine (sameD_bwp ba ((hx.bl 3).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, da⟩
  refine (eqD_bwp ((hx.bl 4).mono (by omega)) (by dlt)).step ?_
  intro eq _ _ _ ⟨_, be, ee⟩
  bstep ne en
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hok⟩
  refine ⟨by omega, can, qt, qh, r.2, (dd rfl).symm.trans d.1, d.2,
    (da rfl).symm.trans auth.1, auth.2, ?_⟩
  intro bad
  have bad' : (block x 4).v V = Dg.zero := bad
  have h := hok rfl
  rw [en, BitVec.getLsbD_not, ee, vz, bad'] at h
  simp at h

#assert_std_axioms replayM_bwp rootsM_bwp metadataM_bwp authorityM_bwp
end PanZk.Zkvm.SolanaSquared.DirectoryClock
