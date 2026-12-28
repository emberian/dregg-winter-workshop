-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearWalk

/-! The pre-state and terms opened by the executable verifier, and the
actual ordered calls that justify the continuation of the clearing. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentMachine (has_of)
open PanZk.Pool.SwapClear (Each)

set_option autoImplicit false

def frameAt (mem : Heap) : Frame :=
  ⟨⟨(mem 7#64).2, recAt mem 8, recAt mem 10, recAt mem 12, recAt mem 14, recAt mem 16⟩,
    recAt mem 4, recAt mem 2, (mem 6#64).2, BitVec.ofNat 64 anchorBase, (mem 18#64).2, (mem 18#64).1⟩

def contextAt (mem : Heap) (P : Permutation) : Context :=
  let f := frameAt mem
  ⟨f.slot, f.count, f.scope P, f.terms.venue, f.terms.pool5Desc⟩

def orderRows (mem : Heap) (P : Permutation) : List SRec :=
  rowsAt mem (contextAt mem P) (mem 7#64).1.toNat (BitVec.ofNat 64 firstOrder) Dg.zero

def priorAt (mem : Heap) (P : Permutation) :=
  viewSpec P mem (frontierSpec P mem (BitVec.ofNat 64 preFront) (mem 18#64).1).2
    (mem 19#64).1 (readD50 mem 20) (mem 19#64).2 (BitVec.ofNat 64 anchorBase) (mem 18#64).2
    (mem 24#64).1 (mem 24#64).2 (mem 31#64).2 (readD50 mem 32)

structure Began (mem : Heap) (C : SRec → Prop) (H : Comp) (P : Permutation)
    (pre args : Dg) (ret : Word) : Prop where
  lo : 2 ≤ (mem 7#64).1.toNat
  hi : (mem 7#64).1.toNat ≤ 48
  live : 0 < (mem 7#64).2.toNat
  anchors : (mem 18#64).2.toNat ≤ 256
  pending : (mem 31#64).2.toNat < 2^24
  terms : (frameAt mem).terms.commit H = args
  prior : priorAt mem P = pre
  call : walkCall C (contextAt mem P) (BitVec.ofNat 64 firstOrder) (mem 7#64).1 Dg.zero (mem ret).1

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Book.Asked} {P : Permutation}
  {V : Nat → Word} {g : W .mask} {es : ESt} {n : Nat} {C : SRec → Prop}

set_option maxHeartbeats 5000000 in
private theorem orders_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hn : 10 ≤ n) :
    SemBWP mem sponge C V g true n es ordersProg (fun res _ _ =>
      Began mem C H P ((dwAt 2).v V) ((dwAt 6).v V) (V res.id)) := by
  unfold ordersProg k
  bstep zero hz
  let z : DW := ⟨zero, zero, zero, zero⟩
  have hzz : z.v V = Dg.zero := by simp [z, DW.v, hz, Dg.zero]
  have hzlt : z.Lt _ := ⟨by omega, by omega, by omega, by omega⟩
  bstep c2 hc2
  refine (readD_bwp (by omega)).step ?_
  intro account _ _ _ ⟨_, baccount, hacc⟩
  replace hacc := hacc rfl
  bstep c4 hc4
  refine (readD_bwp (by omega)).step ?_
  intro inst _ _ _ ⟨_, binst, hinst⟩
  replace hinst := hinst rfl
  bstep c6 hc6; bstep loc hloc
  bstep c7 hc7; bstep na hna
  bstep c8 hc8; bfrag readD_bwp (by omega) with vk hvk
  bstep c10 hc10
  refine (readD_bwp (by omega)).step ?_
  intro small _ _ _ ⟨_, bsmall, hsmall⟩
  replace hsmall := hsmall rfl
  bstep c12 hc12; bfrag readD_bwp (by omega) with wide hwide
  bstep c14 hc14
  refine (readD_bwp (by omega)).step ?_
  intro venue _ _ _ ⟨_, bvenue, hv⟩
  replace hv := hv rfl
  bstep c16 hc16; bfrag readD_bwp (by omega) with owner howner
  bstep c18 hc18; bstep nc hnc
  bstep c19 hc19; bstep dn hdn
  bstep c20 hc20
  refine (readNode_bwp (by omega)).step ?_
  intro root _ _ _ ⟨_, br, _, hr⟩
  bstep c24 hc24; bstep reserves hres
  bstep c31 hc31; bstep pending hpend
  bstep c32 hc32
  refine (readNode_bwp (by omega)).step ?_
  intro prior _ _ _ ⟨_, bp, _, hprior⟩
  bstep two htwo
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hlo⟩
  bstep maxN hnmax
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hhi⟩
  bstep positive hpos
  bstep maxA hamax
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hanchors⟩
  bstep maxP hpmax
  bstep fits hpending
  bstep cap hcap
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, _⟩
  bstep tag htag; bstep start hstart; bstep stop hstop
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with terms hterms
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, termsEq⟩
  bstep fp hfp
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro f _ _ _ ⟨_, _, tree, front⟩
  rcases f with ⟨left, t⟩
  dsimp only at tree front ⊢
  bstep anchor hanchor
  refine (viewM_bwp hp (tree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩)
    ⟨by dsimp; omega, br.mono (by omega), by dsimp; omega⟩ (by omega) (by omega) (by omega) (by omega)
    (by omega) (bp.mono (by omega))).step ?_
  intro view _ _ _ ⟨_, bv, v⟩
  refine (sameD_bwp bv (by dlt)).step ?_
  intro _ _ _ _ ⟨_, viewEq⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-scope/v1"
    (parts := [(32, inst.wires), (32, account.wires)]) ?_).step ?_
  · obtain ⟨_,_,_,_⟩ := baccount
    obtain ⟨_,_,_,_⟩ := binst
    intro part h u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl <;>
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
      rcases hu with rfl|rfl|rfl|rfl <;> omega
  intro sc _ _ _ ⟨_, bsc, hsc⟩
  bstep id hid; bstep p0 hp0
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · obtain ⟨_,_,_,_⟩ := bsc
    obtain ⟨_,_,_,_⟩ := bvenue
    obtain ⟨_,_,_,_⟩ := bsmall
    simp only [List.forall_mem_cons, DW.wires, List.cons_append, List.nil_append, List.not_mem_nil,
      false_implies, implies_true, and_true]
    repeat' first | apply And.intro | wlt
  intro result _ _ _ ⟨_, _, hcall, _⟩
  bstep cell hc
  refine .pure fun _ _ _ => ?_
  have slot : V loc.2.id = (mem 6#64).2 := by rw [hloc.2]; dsimp only [W.toConsPtr]; rw [hc6]
  have amount : V na.1.id = (mem 7#64).1 := by rw [hna.1]; dsimp only [W.toConsPtr]; rw [hc7]
  have asset : V na.2.id = (mem 7#64).2 := by rw [hna.2]; dsimp only [W.toConsPtr]; rw [hc7]
  have next : V nc.1.id = (mem 18#64).1 := by rw [hnc.1]; dsimp only [W.toConsPtr]; rw [hc18]
  have count : V nc.2.id = (mem 18#64).2 := by rw [hnc.2]; dsimp only [W.toConsPtr]; rw [hc18]
  have depth : V dn.1.id = (mem 19#64).1 := by rw [hdn.1]; dsimp only [W.toConsPtr]; rw [hc19]
  have nf : V dn.2.id = (mem 19#64).2 := by rw [hdn.2]; dsimp only [W.toConsPtr]; rw [hc19]
  have r0 : V reserves.1.id = (mem 24#64).1 := by rw [hres.1]; dsimp only [W.toConsPtr]; rw [hc24]
  have r1 : V reserves.2.id = (mem 24#64).2 := by rw [hres.2]; dsimp only [W.toConsPtr]; rw [hc24]
  have np : V pending.2.id = (mem 31#64).2 := by rw [hpend.2]; dsimp only [W.toConsPtr]; rw [hc31]
  rw [hc2] at hacc
  rw [hc4] at hinst
  rw [hc8] at hvk
  rw [hc10] at hsmall
  rw [hc12] at hwide
  rw [hc14] at hv
  rw [hc16] at howner
  rw [hc20] at hr
  rw [hc32] at hprior
  have wz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := hzz
  have wm : ∀ w : DW, w.wires.map (fun t => V t.id) = (w.v V).words := fun _ => rfl
  refine ⟨by simpa [htwo, amount] using hlo rfl, by simpa [hnmax, amount] using hhi rfl,
    by simpa [hz, asset] using hpos, by simpa [count,hamax] using hanchors rfl,
    by simpa [np,hpmax] using hpending, ?_, ?_, ?_⟩
  · have h := hterms.1.symm.trans (termsEq rfl)
    have a : DW.v V ⟨tag, na.2, start, stop⟩ = ⟨tagPool5Leg, (mem 7#64).2, 16, 40⟩ := by
      simp only [DW.v, htag, asset, hstart, hstop]; rfl
    simp only [List.map_cons, List.map_nil, wz, a, hvk, hsmall, hwide, hv, howner] at h
    exact h
  · have tEq : t.val V = _ := congrArg Prod.snd front
    have h := v.symm.trans (viewEq rfl)
    simp only [tEq, hfp, next, depth, hr, nf, hanchor, count, r0, r1, np, hprior] at h
    exact h
  · have h := hcall rfl
    simp only [List.map_cons, List.map_nil, wm, hinst, hacc] at hsc
    simp only [hid, hp0, amount, List.map_append, List.map_cons, List.map_nil, wm, hsc, slot, count, hv, hsmall, wz] at h
    dsimp only [W.fromConsPtr]
    rw [hc]
    exact ⟨_, _, h⟩

theorem orders_entry {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (run : BookSem spendBook mem sponge r)
    (rid : r.region = 10#64) (ok : r.status = 0#64) :
    Began mem (BookSem spendBook mem sponge) H P (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  refine accepted_region (prog := ordersProg) (ncarry := 8) (cost := 1) (name := "flow_orders")
    (Post := Began mem (BookSem spendBook mem sponge) H P (dgAt r.carry 0) (dgAt r.carry 4))
    (has_of spendBook 12 (by decide) spend_ids ordersId ordersRegion rfl) run rid ok ?_
  intro V e hc
  have pre : (dwAt 2).v V = dgAt r.carry 0 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← hc 0 (by decide), ← hc 1 (by decide), ← hc 2 (by decide), ← hc 3 (by decide)]
  have args : (dwAt 6).v V = dgAt r.carry 4 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← hc 4 (by decide), ← hc 5 (by decide), ← hc 6 (by decide), ← hc 7 (by decide)]
  rw [← args, ← pre]
  exact orders_bwp hs hp (by decide)

theorem orders_records {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (run : BookSem spendBook mem sponge r) (rid : r.region = 10#64) (ok : r.status = 0#64) :
    ∃ rs, Each (Agrees mem) rs (orderRows mem P) ∧
      (∀ item ∈ rs, BookSem spendBook mem sponge item) ∧
      recAt mem (mem r.ret).1 = endDigest mem (contextAt mem P) 806 Dg.zero (mem 7#64).1.toNat :=
  walk_records (orders_entry hs hp run rid ok).call

#assert_std_axioms orders_entry orders_records

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
