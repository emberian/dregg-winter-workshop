import PanZk.Bushel.RefinementContract

/-! # Instances of the hypotheses of the vat refinement contract

* `prefixSpineSlabCircuit_wf`: the prefix-spine circuit is well formed at every depth.
* `spineWordModel`: its word model for a `UmemHash`.
* `demo_unwinding`: `Unwinding` for the behaviours of `Demo.B` and every adversary, with the projection
  lemmas it is built from.
* `court_carriers`: `IntegrityCarriers` for `court B`, the ideal world's own court run as a chain runs it
  (proof-carrying actions, a watcher's challenge inside the window, settlement after it), from every start.
  `tooth_court_three_verdicts` has a run of each verdict: a challenged false claim is ruled against and
  forfeits its bond; an unchallenged one finalises, and its end is no world the ideal rules reach
  (`false_claim_past_window_stays`); a true one extracts.

`IntegrityCarriers` of a deployed system stays an assumption about that system. -/

namespace PanZk.Bushel.VatProofs

open Dsig
open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.UmemPcm
open PanZk.Bushel.IdealVat
open PanZk.Bushel.RefinementContract
open PanZk.Bushel.PrefixSpine
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open PanZk.Authmesh.CapFold (boolRow muxRow pw capDomain wordHash)

set_option autoImplicit false

/-! ## Prefix-spine circuit well-formedness -/

theorem boolRow_bounded' {x n : Nat} (hx : x < n) : (boolRow x).Bounded n :=
  ⟨bounded_zero n, bounded_zero n,
    bounded_xor (bounded_word hx) (bounded_shift hx _)⟩

theorem hiZeroRow_bounded' {x n : Nat} (hx : x < n) : (hiZeroRow x).Bounded n :=
  ⟨bounded_word hx, bounded_const _ _, bounded_zero n⟩

theorem muxRow_bounded' {m new old out n : Nat}
    (hm : m < n) (hnew : new < n) (hold : old < n) (hout : out < n) :
    (muxRow m new old out).Bounded n :=
  ⟨bounded_word hm, bounded_xor (bounded_word hnew) (bounded_word hold),
    bounded_xor (bounded_word hout) (bounded_word hold)⟩

theorem commitPubWords_bounded' {base n : Nat} (h : base + 326 ≤ n) :
    ∀ i ∈ commitPubWords base, i < n := by
  intro i hi
  simp only [commitPubWords, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem topW_bounded (s d : Nat) (hs : s = 0 ∨ s = 1) :
    ∀ i ∈ topW s d, i < lvBase + lvlW * d := by
  intro i hi
  simp only [topW, List.mem_map] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  have hk7 := List.mem_range.1 hk
  cases d with
  | zero =>
    simp only [curW, leafW]
    rcases hs with rfl | rfl <;> simp only [lvBase, lvlW] <;> omega
  | succ t =>
    simp only [curW, nxW, sdB, lvB, sideW, lvBase, lvlW]
    rcases hs with rfl | rfl <;> omega

theorem sideRows_bounded (d t s : Nat) (ht : t < d) (hs : s = 0 ∨ s = 1) :
    ∀ r ∈ sideRows t s, r.Bounded (lvBase + lvlW * d) := by
  have hcur : ∀ k, k < 7 → curW s t k < lvBase + lvlW * d := by
    intro k hk
    cases t with
    | zero =>
      simp only [curW, leafW, lvBase, lvlW]
      rcases hs with rfl | rfl <;> omega
    | succ u =>
      have hu : u < d := by omega
      simp only [curW, nxW, sdB, lvB, sideW, lvBase, lvlW]
      rcases hs with rfl | rfl <;> omega
  have hsib : ∀ k, k < 7 → sibW t k < lvBase + lvlW * d := by
    intro k hk
    simp only [sibW, lvB, lvBase, lvlW, sideW]
    omega
  have hab : aW t < lvBase + lvlW * d ∧ bW t < lvBase + lvlW * d := by
    simp only [aW, bW, lvB, lvBase, lvlW, sideW]
    omega
  have hside : sdB t s + 347 ≤ lvBase + lvlW * d := by
    simp only [sdB, lvB, sideW, lvBase, lvlW]
    rcases hs with rfl | rfl <;> omega
  have hnode : ∀ i ∈ nodeWords t s, i < lvBase + lvlW * d := by
    intro i hi
    simp only [nodeWords, List.mem_append, List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
      simp only [lW, rW] <;> have hk7 := List.mem_range.1 hk <;> omega
  unfold sideRows
  simp only [forall_mem_append', forall_mem_map_range]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact muxRow_bounded' hab.2 (hsib k hk) (hcur k hk)
      (by change sdB t s + k < lvBase + lvlW * d; have := hside; omega)
  · intro k hk
    exact muxRow_bounded' hab.2 (hcur k hk) (hsib k hk)
      (by change sdB t s + 7 + k < lvBase + lvlW * d; have := hside; omega)
  · apply emitTurboShake12Commit_bounded
    · simp only [ndC]
      omega
    · exact hnode
  · intro k hk
    exact muxRow_bounded' hab.1
      (by dsimp only [pw, ndC]; split <;> omega)
      (hcur k hk) (by change sdB t s + 340 + k < lvBase + lvlW * d; have := hside; omega)

theorem lvlRows_bounded (d t : Nat) (ht : t < d) :
    ∀ r ∈ lvlRows t, r.Bounded (lvBase + lvlW * d) := by
  have ha : aW t < lvBase + lvlW * d := by
    simp only [aW, lvB, lvBase, lvlW, sideW]
    omega
  have hb : bW t < lvBase + lvlW * d := by
    simp only [bW, lvB, lvBase, lvlW, sideW]
    omega
  have hs : sibW t 6 < lvBase + lvlW * d := by
    simp only [sibW, lvB, lvBase, lvlW, sideW]
    omega
  unfold lvlRows
  simp only [forall_mem_append', forall_mem_singleton']
  exact ⟨boolRow_bounded' ha, boolRow_bounded' hb, hiZeroRow_bounded' hs,
    sideRows_bounded d t 0 ht (.inl rfl), sideRows_bounded d t 1 ht (.inr rfl)⟩

/-- Every prefix-spine circuit is well formed, at every maximum depth. -/
theorem prefixSpineSlabCircuit_wf (d : Nat) : (prefixSpineSlabCircuit d).WF := by
  have hn : lvBase ≤ lvBase + lvlW * d := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold prefixSpineSlabCircuit
    simp only [forall_mem_append']
    refine ⟨⟨topW_bounded 0 d (.inl rfl), topW_bounded 1 d (.inr rfl)⟩, ?_⟩
    exact fun i hi => Nat.lt_of_lt_of_le (commitPubWords_bounded' (base := bC) (by simp [bC, lvBase]) i hi) hn
  · show ∀ r ∈ [hiZeroRow (leafW 0 6)] ++ ([hiZeroRow (leafW 1 6)] ++
      (emitTurboShake12Commit sC saltTag saltWords capDomain ++
      (emitTurboShake12Commit bC bindTag bindWords capDomain ++
      (List.range d).flatMap lvlRows))), r.Bounded (lvBase + lvlW * d)
    simp only [forall_mem_append', forall_mem_singleton']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hiZeroRow_bounded' (by simp [leafW, lvBase]; omega)
    · exact hiZeroRow_bounded' (by simp [leafW, lvBase]; omega)
    · apply emitTurboShake12Commit_bounded
      · simp only [sC, lvBase]
        omega
      · intro i hi
        simp only [saltWords, List.mem_append, List.mem_map] at hi
        rcases hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
          have hj' := List.mem_range.1 hj <;> simp only [saltW, leafW, lvBase] <;> omega
    · apply emitTurboShake12Commit_bounded
      · exact hn
      · intro i hi
        simp only [bindWords, List.mem_append, List.mem_map] at hi
        rcases hi with hi | ⟨j, hj, rfl⟩
        · exact Nat.lt_of_lt_of_le (commitPubWords_bounded' (base := sC) (n := lvBase)
            (by simp [sC, lvBase]) i hi) hn
        · have hj' := List.mem_range.1 hj
          simp only [leafW, lvBase]
          omega
    · intro r hr
      obtain ⟨t, ht, hr⟩ := List.mem_flatMap.1 hr
      exact lvlRows_bounded d t (List.mem_range.1 ht) r hr
  · intro r hr
    simp [prefixSpineSlabCircuit] at hr
  · intro t ht
    simp [prefixSpineSlabCircuit] at ht
  · intro rd hrd
    simp [prefixSpineSlabCircuit, SlabCircuit.allShoutReads] at hrd

/-- The pinned depth-four circuit is well formed. -/
theorem prefixSpineSlabCircuit_wf_d4 : (prefixSpineSlabCircuit 4).WF :=
  prefixSpineSlabCircuit_wf 4

/-! ## TurboSHAKE node-hash word model -/

/-- The abstract tree hash with the concrete circuit node hash. Leaf and empty domains remain
parameters because `SpineWordModel` constrains only branch nodes. -/
def spineUmemHash (emptyHash : Digest50) (leafHash : UmemLeaf → Digest50) : UmemHash where
  emptyHash := emptyHash
  leafHash := leafHash
  branchHash a b :=
    turboShake256Block50Digest (nodeTag ++ (a.toWords ++ b.toWords).flatMap le8) capDomain

/-- Canonical `Digest50` words instantiate the locked word model exactly. -/
def spineWordModel (emptyHash : Digest50) (leafHash : UmemLeaf → Digest50) :
    SpineWordModel (spineUmemHash emptyHash leafHash) where
  words := Digest50.toWords
  words_len := Digest50.toWords_length
  node := by
    intro a b
    simpa only [spineUmemHash, PrefixSpine.nodeHash, wordHash] using
      (turboShake256Block50Digest_toWords
        (nodeTag ++ (a.toWords ++ b.toWords).flatMap le8) capDomain)

/-! ## Adversary-projection transport -/

theorem advProject_getAt (A : Adversary) :
    ∀ (p : BitPrefix) (v : UmemValueTree),
      (advProject A v).getAt p = (v.getAt p).map (advProject A)
  | [], _ => rfl
  | b :: _, .empty => by cases b <;> rfl
  | b :: _, .leaf _ => by cases b <;> rfl
  | b :: _, .hole => by cases b <;> rfl
  | false :: p, .branch l _ => advProject_getAt A p l
  | true :: p, .branch _ r => advProject_getAt A p r

theorem advProject_setAt (A : Adversary) :
    ∀ (p : BitPrefix) (v sub : UmemValueTree),
      (v.setAt p sub).map (advProject A) =
        (advProject A v).setAt p (advProject A sub)
  | [], _, _ => rfl
  | b :: _, .empty, _ => by cases b <;> rfl
  | b :: _, .leaf _, _ => by cases b <;> rfl
  | b :: _, .hole, _ => by cases b <;> rfl
  | false :: p, .branch l r, sub => by
    simp only [UmemValueTree.setAt_branch_false, advProject, Option.map_map,
      Function.comp_apply]
    rw [← advProject_setAt A p l sub, Option.map_map]
    rfl
  | true :: p, .branch l r, sub => by
    simp only [UmemValueTree.setAt_branch_true, advProject, Option.map_map,
      Function.comp_apply]
    rw [← advProject_setAt A p r sub, Option.map_map]
    rfl

theorem getAt_project_leaf {A : Adversary} {v1 v2 : UmemValueTree} {p : BitPrefix}
    {s1 : ValLeaf} (hmem : advProject A v1 = advProject A v2)
    (hg : v1.getAt p = some (.leaf s1)) :
    ∃ s2, v2.getAt p = some (.leaf s2) ∧ projLeaf A s1 = projLeaf A s2 := by
  have hg' := congrArg (fun t => t.getAt p) hmem
  simp only [advProject_getAt, hg, Option.map_some] at hg'
  cases hg2 : v2.getAt p with
  | none => simp [hg2] at hg'
  | some sub =>
    cases sub with
    | empty | hole | branch _ _ => simp [hg2, advProject] at hg'
    | leaf s2 =>
      simp only [hg2, Option.map_some, advProject, Option.some.injEq] at hg'
      exact ⟨s2, rfl, UmemValueTree.leaf.inj hg'⟩

theorem advProject_setAt_congr {A : Adversary} {v1 v2 v1' v2' sub : UmemValueTree}
    {p : BitPrefix} (hmem : advProject A v1 = advProject A v2)
    (hs1 : v1.setAt p sub = some v1') (hs2 : v2.setAt p sub = some v2') :
    advProject A v1' = advProject A v2' := by
  have hp1 : (v1.setAt p sub).map (advProject A) = some (advProject A v1') := by rw [hs1]; rfl
  have hp2 : (v2.setAt p sub).map (advProject A) = some (advProject A v2') := by rw [hs2]; rfl
  rw [advProject_setAt] at hp1 hp2
  rw [hmem] at hp1
  exact Option.some.inj (hp1.symm.trans hp2)

theorem memOp_apply_project {A : Adversary} {v1 v2 v1' : UmemValueTree}
    (hmem : advProject A v1 = advProject A v2) {o : MemOp}
    (h : o.apply v1 = some v1') :
    ∃ v2', o.apply v2 = some v2' ∧ advProject A v1' = advProject A v2' := by
  cases o with
  | writeRw p ws =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i old hg
      obtain ⟨old2, hg2, hp⟩ := getAt_project_leaf hmem hg
      have heq : old2 = .rw old :=
        projLeaf_plain_inv A (.rw old) old2 (fun f p hh => by cases hh) hp
      subst old2
      obtain ⟨v2', hs2⟩ := UmemValueTree.setAt_isSome_of_getAt v2 p (.leaf (.rw ws))
        (by simp [hg2])
      exact ⟨v2', by simp only [MemOp.apply, hg2, hs2], advProject_setAt_congr hmem h hs2⟩
    · cases h
  | joinAt p x =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i c hg
      obtain ⟨old2, hg2, hp⟩ := getAt_project_leaf hmem hg
      have heq : old2 = .joined c :=
        projLeaf_plain_inv A (.joined c) old2 (fun f p hh => by cases hh) hp
      subst old2
      obtain ⟨v2', hs2⟩ := UmemValueTree.setAt_isSome_of_getAt v2 p (.leaf (.joined (c ||| x)))
        (by simp [hg2])
      exact ⟨v2', by simp only [MemOp.apply, hg2, hs2], advProject_setAt_congr hmem h hs2⟩
    · cases h
  | putSparse p k x =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i es hg
      obtain ⟨old2, hg2, hp⟩ := getAt_project_leaf hmem hg
      have heq : old2 = .sparse es :=
        projLeaf_plain_inv A (.sparse es) old2 (fun f p hh => by cases hh) hp
      subst old2
      obtain ⟨v2', hs2⟩ := UmemValueTree.setAt_isSome_of_getAt v2 p
        (.leaf (.sparse ((k, x) :: es.filter fun e => e.1 != k))) (by simp [hg2])
      exact ⟨v2', by simp only [MemOp.apply, hg2, hs2], advProject_setAt_congr hmem h hs2⟩
    · cases h
  | writeSealed p plain =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i f old hg
      obtain ⟨old2, hg2, hp⟩ := getAt_project_leaf hmem hg
      obtain ⟨p2, rfl, _, _⟩ := projLeaf_sealed_inv A f old old2 hp
      obtain ⟨v2', hs2⟩ := UmemValueTree.setAt_isSome_of_getAt v2 p (.leaf (.sealed f plain))
        (by simp [hg2])
      exact ⟨v2', by simp only [MemOp.apply, hg2, hs2], advProject_setAt_congr hmem h hs2⟩
    · cases h

theorem runOps_project (A : Adversary) :
    ∀ (ops : List MemOp) (v1 v2 v1' : UmemValueTree),
      advProject A v1 = advProject A v2 → runOps ops v1 = some v1' →
      ∃ v2', runOps ops v2 = some v2' ∧ advProject A v1' = advProject A v2'
  | [], v1, v2, v1', hmem, h => by
    simp only [runOps, Option.some.injEq] at h
    subst v1'
    exact ⟨v2, rfl, hmem⟩
  | o :: os, v1, v2, v1', hmem, h => by
    simp only [runOps] at h
    cases ho : o.apply v1 with
    | none => simp [ho] at h
    | some t1 =>
      simp only [ho] at h
      obtain ⟨t2, ho2, ht⟩ := memOp_apply_project hmem ho
      obtain ⟨v2', hr, hf⟩ := runOps_project A os t1 t2 v1' ht h
      exact ⟨v2', by simp only [runOps, ho2]; exact hr, hf⟩

theorem sensory_advProject (A : Adversary) (v : UmemValueTree) :
    sensory (advProject A v) = sensory v := by
  induction v with
  | empty | hole => rfl
  | leaf s =>
    cases s with
    | sealed f p =>
      by_cases hr : A.readsSeal f = true <;> simp [advProject, projLeaf, hr, sensory]
    | rw _ | ro _ | joined _ | sparse _ => rfl
  | branch l r ihl ihr => simp [advProject, sensory, ihl, ihr]

theorem worldProject_fields {A : Adversary} {w1 w2 : IdealVatWorld}
    (h : worldProject A w1 = worldProject A w2) :
    w1.era = w2.era ∧ w1.vats.map (projVat A) = w2.vats.map (projVat A) ∧
    w1.soup = w2.soup ∧ w1.pending = w2.pending ∧ w1.treasury = w2.treasury := by
  simpa only [worldProject, IdealVatWorld.mk.injEq] using h

theorem project_get_vat {A : Adversary} {w1 w2 : IdealVatWorld}
    (hvats : w1.vats.map (projVat A) = w2.vats.map (projVat A))
    {v : VatId} {vs1 : VatState} (hv : w1.vats[v]? = some vs1) :
    ∃ vs2, w2.vats[v]? = some vs2 ∧ projVat A vs1 = projVat A vs2 := by
  have h := congrArg (fun l => l[v]?) hvats
  simp only [List.getElem?_map, hv, Option.map_some] at h
  cases hv2 : w2.vats[v]? with
  | none => simp [hv2] at h
  | some vs2 =>
    have h' : some (projVat A vs1) = some (projVat A vs2) := by
      simpa only [List.getElem?_map, hv, hv2, Option.map_some] using h
    exact ⟨vs2, rfl, Option.some.inj h'⟩

theorem projVat_eq_fields {A : Adversary} {vs1 vs2 : VatState}
    (h : projVat A vs1 = projVat A vs2) :
    advProject A vs1.mem = advProject A vs2.mem ∧
    vs1.slices = vs2.slices ∧ vs1.facts = vs2.facts ∧
    vs1.balance = vs2.balance ∧ vs1.pendingHoles = vs2.pendingHoles ∧ vs1.hosts = vs2.hosts ∧
    vs1.mailbox = vs2.mailbox ∧ vs1.floorReserve = vs2.floorReserve := by
  simpa only [projVat, VatState.mk.injEq] using h

theorem mountView_eq_of_project {A : Adversary} {w1 w2 : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) (m : SensoryMount) :
    mountView w1 m = mountView w2 m := by
  obtain ⟨_, hvats, _, _, _⟩ := worldProject_fields hπ
  unfold mountView
  cases hv1 : w1.vats[m.target]? with
  | none =>
    have h := congrArg (fun l => l[m.target]?) hvats
    simp only [List.getElem?_map, hv1] at h
    cases hv2 : w2.vats[m.target]? with
    | none => rfl
    | some vs2 => simp [hv2] at h
  | some vs1 =>
    obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
    have hmem := (projVat_eq_fields hvs).1
    have hg := congrArg (fun t => t.getAt m.pfx) hmem
    simp only [advProject_getAt] at hg
    simp only [hv1, hv2]
    cases hg1 : vs1.mem.getAt m.pfx with
    | none =>
      cases hg2 : vs2.mem.getAt m.pfx with
      | none => rfl
      | some sub2 => simp [hg1, hg2] at hg
    | some sub1 =>
      cases hg2 : vs2.mem.getAt m.pfx with
      | none => simp [hg1, hg2] at hg
      | some sub2 =>
        simp only [hg1, hg2, Option.map_some, Option.some.injEq] at hg
        have hs := congrArg sensory hg
        rw [sensory_advProject, sensory_advProject] at hs
        simp [hg1, hg2, hs]

theorem commitEffect_project {A : Adversary} {era v : Nat} {vs1 vs2 : VatState}
    {env : Envelope} {resolved : Option HoleId} {eff : TurnEffect} {vs1' : VatState} {outs : List Envelope}
    (hvs : projVat A vs1 = projVat A vs2)
    (h : commitEffect era v vs1 env resolved eff = some (vs1', outs)) :
    ∃ vs2', commitEffect era v vs2 env resolved eff = some (vs2', outs) ∧
      projVat A vs1' = projVat A vs2' := by
  obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
  unfold commitEffect at h
  cases hr1 : runOps eff.ops vs1.mem with
  | none => simp [hr1] at h
  | some mem1 =>
    simp only [hr1] at h
    obtain ⟨mem2, hr2, hrmap⟩ := runOps_project A eff.ops vs1.mem vs2.mem mem1 hmem hr1
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hg2 : sumBy OutMsg.value eff.out + vs2.floorReserve ≤ vs2.balance + env.value ∧
          slicesBalanced (vs2.slices ++ env.slices) (eff.keepSlices ++ outSlices eff.out) = true := by
        simpa only [← hfloor, ← hbal, ← hsl] using hg
      refine ⟨{ vs2 with
        mem := mem2
        slices := eff.keepSlices
        balance := vs2.balance + env.value - sumBy OutMsg.value eff.out
        pendingHoles := applyPendingHoles era vs2.pendingHoles resolved eff.next }, ?_, ?_⟩
      · simp [commitEffect, hr2, hg2]
      · simp only [projVat, VatState.mk.injEq, hrmap, hsl, hfacts, hbal, hst, hhosts,
          hmail, hfloor, and_self]
    · cases h

theorem commitEffect_none_project {A : Adversary} {era v : Nat} {vs1 vs2 : VatState}
    {env : Envelope} {resolved : Option HoleId} {eff : TurnEffect} (hvs : projVat A vs1 = projVat A vs2)
    (h : commitEffect era v vs1 env resolved eff = none) :
    commitEffect era v vs2 env resolved eff = none := by
  cases h2 : commitEffect era v vs2 env resolved eff with
  | none => rfl
  | some res2 =>
    obtain ⟨res1, h1, _⟩ := commitEffect_project (A := A) (era := era)
      (vs1 := vs2) (vs2 := vs1) (resolved := resolved) hvs.symm h2
    simp [h] at h1

/-! ## Demo-program projection compatibility -/

theorem demo_turn_eq (A : Adversary) {w1 w2 : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v : VatId} {vs1 vs2 : VatState} {env : Envelope} {hole : Option Nat}
    (hvs : projVat A vs1 = projVat A vs2) :
    Demo.B.turn v (turnInput w1 v vs1 env hole) =
      Demo.B.turn v (turnInput w2 v vs2 env hole) := by
  obtain ⟨_, hvats, _⟩ := worldProject_fields hπ
  obtain ⟨_, hsl, hfacts, _, _, _, _, _⟩ := projVat_eq_fields hvs
  have hmounts : vs1.facts.map (mountView w1) = vs2.facts.map (mountView w2) := by
    rw [hfacts]
    exact List.map_congr_left fun m _ => mountView_eq_of_project hπ m
  by_cases hcm : v = Demo.cmId
  · subst v
    simp [Demo.B, Demo.cmId, Demo.cmBehavior, turnInput, hsl]
  · by_cases hpi : v = Demo.piId
    · subst v
      simp [Demo.B, Demo.cmId, Demo.piId, Demo.piBehavior, turnInput, hsl]
    · by_cases hkg : v = Demo.kgId
      · subst v
        simp [Demo.B, Demo.cmId, Demo.piId, Demo.kgId, Demo.kgBehavior, turnInput, hsl]
      · simp [Demo.B, hcm, hpi, hkg, Demo.subBehavior, turnInput, hsl, hmounts]

theorem runTurn_project {A : Adversary} {w1 w2 : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v : VatId} {vs1 vs2 vs1' : VatState} {env : Envelope} {hole : Option Nat}
    {outs : List Envelope} (hvs : projVat A vs1 = projVat A vs2)
    (h : runTurn Demo.B w1 v vs1 env hole = .accepted (vs1', outs)) :
    ∃ vs2', runTurn Demo.B w2 v vs2 env hole = .accepted (vs2', outs) ∧
      projVat A vs1' = projVat A vs2' := by
  obtain ⟨hera, hvats, _⟩ := worldProject_fields hπ
  have ht := demo_turn_eq A hπ (v := v) (vs1 := vs1) (vs2 := vs2) (env := env) (hole := hole) hvs
  unfold runTurn at h
  rw [ht] at h
  cases hb : Demo.B.turn v (turnInput w2 v vs2 env hole) with
  | refused r => simp [hb] at h
  | accepted y =>
    simp only [hb] at h
    cases hc : commitEffect w1.era v vs1 env hole y.effect with
    | none => simp [hc] at h
    | some res =>
      simp only [hc, StepOutcome.accepted.injEq] at h
      obtain ⟨vs2', hc2, hproj⟩ := commitEffect_project (A := A) (era := w1.era)
        (vs1 := vs1) (vs2 := vs2) (env := env) (resolved := hole) (eff := y.effect) hvs (by
          rw [← h]
          exact hc)
      refine ⟨vs2', ?_, hproj⟩
      unfold runTurn
      simp only [hb, ← hera, hc2]

theorem worldProject_set_vat {A : Adversary} {w1 w2 : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v : VatId} {vs1 vs2 : VatState} (hvs : projVat A vs1 = projVat A vs2) :
    worldProject A { w1 with vats := w1.vats.set v vs1 } =
      worldProject A { w2 with vats := w2.vats.set v vs2 } := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  simp only [worldProject, IdealVatWorld.mk.injEq, List.map_set, hera, hvats, hsoup,
    hpend, htr, hvs, and_self]

theorem installTurn_project {A : Adversary} {w1 w2 : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v : VatId} {env : Envelope} {vs1 vs2 : VatState} {outs : List Envelope}
    (hvs : projVat A vs1 = projVat A vs2) :
    worldProject A (installTurn w1 v env vs1 outs) =
      worldProject A (installTurn w2 v env vs2 outs) := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  simp only [worldProject, installTurn, IdealVatWorld.mk.injEq, List.map_set, hera, hvats,
    hsoup, hpend, htr, hvs, and_self]

theorem credit_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v : VatId} {amt : Nat} {sl : List SaysSlice}
    (h : IdealVat.credit w1 v amt sl = some w1') :
    ∃ w2', IdealVat.credit w2 v amt sl = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold IdealVat.credit at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1, Option.some.injEq] at h
    subst w1'
    obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
    obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
    refine ⟨{ w2 with
      vats := w2.vats.set v { vs2 with balance := vs2.balance + amt, slices := vs2.slices ++ sl } },
      by simp [IdealVat.credit, hv2], ?_⟩
    simp only [worldProject, IdealVatWorld.mk.injEq, List.map_set, hera, hvats, hsoup,
      hpend, htr, projVat, VatState.mk.injEq, hmem, hsl, hfacts, hbal, hst, hhosts, hmail,
      hfloor, and_self]

theorem deposit_project {A : Adversary} {vs1 vs2 a : VatState} {e : Envelope}
    (hvs : projVat A vs1 = projVat A vs2) (h : deposit vs1 e = some a) :
    ∃ b, deposit vs2 e = some b ∧ projVat A a = projVat A b := by
  obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
  simp only [deposit, joinMailbox, Option.map_eq_some_iff] at h
  obtain ⟨m1, hm1, rfl⟩ := h
  obtain ⟨m2, hm2, hproj⟩ := memOp_apply_project (A := A) (v1 := vs1.mem) (v2 := vs2.mem)
    (o := .joinAt vs1.mailbox e.payload) hmem hm1
  refine ⟨{ vs2 with mem := m2, balance := vs2.balance + e.value }, ?_, ?_⟩
  · simp only [deposit, joinMailbox, ← hmail, hm2, Option.map_some]
  · simp only [projVat, VatState.mk.injEq, hproj, hsl, hfacts, hbal, hst, hhosts, hmail,
      hfloor, and_self]

theorem runTurn_refused_project {A : Adversary} {w1 w2 : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v : VatId} {vs1 vs2 : VatState} {env : Envelope} {hole : Option Nat} {r : Refusal}
    (hvs : projVat A vs1 = projVat A vs2)
    (h : runTurn Demo.B w1 v vs1 env hole = .refused r) :
    runTurn Demo.B w2 v vs2 env hole = .refused r := by
  obtain ⟨hera, hvats, _⟩ := worldProject_fields hπ
  have ht := demo_turn_eq A hπ (v := v) (vs1 := vs1) (vs2 := vs2) (env := env) (hole := hole) hvs
  unfold runTurn at h ⊢
  rw [ht] at h
  cases hb : Demo.B.turn v (turnInput w2 v vs2 env hole) with
  | refused r' =>
    simp only [hb, StepOutcome.refused.injEq] at h
    subst r'
    rfl
  | accepted y =>
    cases hc1 : commitEffect w1.era v vs1 env hole y.effect with
    | none =>
      have hc2 := commitEffect_none_project (A := A) (era := w1.era)
        (vs1 := vs1) (vs2 := vs2) (env := env) (resolved := hole) (eff := y.effect) hvs hc1
      rw [hera] at hc2
      simp [hb, hc1] at h
      subst r
      simp [hb, hc2]
    | some res => simp [hb, hc1] at h

theorem runOps_none_project {A : Adversary} {ops : List MemOp} {v1 v2 : UmemValueTree}
    (hmem : advProject A v1 = advProject A v2) (h : runOps ops v1 = none) :
    runOps ops v2 = none := by
  cases h2 : runOps ops v2 with
  | none => rfl
  | some v2' =>
    obtain ⟨v1', h1, _⟩ := runOps_project A ops v2 v1 v2' hmem.symm h2
    simp [h] at h1

theorem projVat_with_mem {A : Adversary} {vs1 vs2 : VatState} {m1 m2 : UmemValueTree}
    (hvs : projVat A vs1 = projVat A vs2) (hm : advProject A m1 = advProject A m2) :
    projVat A { vs1 with mem := m1 } = projVat A { vs2 with mem := m2 } := by
  simp only [projVat, VatState.mk.injEq] at hvs ⊢
  exact ⟨hm, hvs.2⟩

theorem demo_turnStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v stepper : Nat} {env : Envelope}
    (h : turnStep Demo.B w1 v stepper env = some w1') :
    ∃ w2', turnStep Demo.B w2 v stepper env = some w2' ∧
      worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold turnStep at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1] at h
    split at h
    · rename_i hg
      obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
      obtain ⟨_, _, _, _, hst, hhosts, _, _⟩ := projVat_eq_fields hvs
      have hg2 : canStep vs2 stepper = true ∧ env ∈ w2.soup ∧
          env.dest = v ∧ env.port ≠ confluentPort := by
        simpa only [canStep, ← hhosts, ← hsoup] using hg
      cases hr1 : runTurn Demo.B w1 v vs1 env none with
      | refused r =>
        simp only [hr1, Option.some.injEq] at h
        subst w1'
        have hr2 := runTurn_refused_project hπ (v := v) (vs1 := vs1) (vs2 := vs2)
          (env := env) (hole := none) hvs hr1
        exact ⟨w2, by simp [turnStep, hv2, hg2, hr2], hπ⟩
      | accepted res =>
        obtain ⟨vs1', outs⟩ := res
        simp only [hr1] at h
        split at h
        · rename_i hrun
          simp only [Option.some.injEq] at h
          subst w1'
          obtain ⟨vs2', hr2, hvs'⟩ := runTurn_project hπ hvs hr1
          have hst' : vs1'.pendingHoles = vs2'.pendingHoles := by
            simpa only [projVat] using congrArg VatState.pendingHoles hvs'
          have hrun2 : vs2'.pendingHoles = vs2.pendingHoles := by rw [← hst', ← hst]; exact hrun
          refine ⟨installTurn w2 v env vs2' outs, ?_, installTurn_project hπ hvs'⟩
          simp [turnStep, hv2, hg2, hr2, hrun2]
        · cases h
    · cases h

theorem demo_suspendStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v stepper : Nat} {env : Envelope}
    (h : suspendStep Demo.B w1 v stepper env = some w1') :
    ∃ w2', suspendStep Demo.B w2 v stepper env = some w2' ∧
      worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold suspendStep at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1] at h
    split at h
    · rename_i hg
      obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
      obtain ⟨_, _, _, _, hst, hhosts, _, _⟩ := projVat_eq_fields hvs
      have hg2 : canStep vs2 stepper = true ∧ env ∈ w2.soup ∧
          env.dest = v ∧ env.port ≠ confluentPort := by
        simpa only [canStep, ← hhosts, ← hsoup] using hg
      cases hr1 : runTurn Demo.B w1 v vs1 env none with
      | refused r => simp [hr1] at h
      | accepted res =>
        obtain ⟨vs1', outs⟩ := res
        simp only [hr1] at h
        split at h
        · rename_i hrun
          simp only [Option.some.injEq] at h
          subst w1'
          obtain ⟨vs2', hr2, hvs'⟩ := runTurn_project hπ hvs hr1
          have hst' : vs1'.pendingHoles = vs2'.pendingHoles := by
            simpa only [projVat] using congrArg VatState.pendingHoles hvs'
          have hrun2 : vs2'.pendingHoles ≠ vs2.pendingHoles := by rw [← hst', ← hst]; exact hrun
          refine ⟨installTurn w2 v env vs2' outs, ?_, installTurn_project hπ hvs'⟩
          simp [suspendStep, hv2, hg2, hr2, hrun2]
        · cases h
    · cases h

theorem demo_resumeStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v stepper : Nat} {hid : HoleId} {env : Envelope}
    (h : resumeStep Demo.B w1 v stepper hid env = some w1') :
    ∃ w2', resumeStep Demo.B w2 v stepper hid env = some w2' ∧
      worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold resumeStep at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1] at h
    cases hlu1 : vs1.pendingHoles.lookup hid with
    | none => simp [hlu1] at h
    | some ph =>
      simp only [hlu1] at h
      split at h
      · rename_i hg
        obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
        obtain ⟨_, _, _, _, hst, hhosts, _, _⟩ := projVat_eq_fields hvs
        have hlu2 : vs2.pendingHoles.lookup hid = some ph := by rw [← hst]; exact hlu1
        have hg2 : canStep vs2 stepper = true ∧ env ∈ w2.soup ∧ env.dest = v ∧
            env.port = ph.expectedPort ∧ w2.era ≤ ph.expiryEra := by
          simpa only [canStep, ← hhosts, ← hsoup, ← hera] using hg
        cases hr1 : runTurn Demo.B w1 v vs1 env (some hid) with
        | refused r =>
          simp only [hr1, Option.some.injEq] at h
          subst w1'
          have hr2 := runTurn_refused_project hπ (v := v) (vs1 := vs1) (vs2 := vs2)
            (env := env) (hole := some hid) hvs hr1
          exact ⟨w2, by simp [resumeStep, hv2, hlu2, hg2, hr2], hπ⟩
        | accepted res =>
          obtain ⟨vs1', outs⟩ := res
          simp only [hr1, Option.some.injEq] at h
          subst w1'
          obtain ⟨vs2', hr2, hvs'⟩ := runTurn_project hπ hvs hr1
          refine ⟨installTurn w2 v env vs2' outs, ?_, installTurn_project hπ hvs'⟩
          simp [resumeStep, hv2, hlu2, hg2, hr2]
      · cases h

theorem demo_burstStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v stepper : Nat}
    (h : burstStep Demo.B w1 v stepper = some w1') :
    ∃ w2', burstStep Demo.B w2 v stepper = some w2' ∧
      worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold burstStep at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1] at h
    split at h
    · rename_i hg
      obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
      obtain ⟨hmem, _, _, _, _, hhosts, _, _⟩ := projVat_eq_fields hvs
      have hg2 : canStep vs2 stepper = true := by
        simpa only [canStep, ← hhosts] using hg
      have hb : Demo.B.burst v vs1.mem = Demo.B.burst v vs2.mem := by simp [Demo.B]
      cases hr1 : runOps (Demo.B.burst v vs1.mem) vs1.mem with
      | none =>
        simp only [hr1, Option.some.injEq] at h
        subst w1'
        have hr2 : runOps (Demo.B.burst v vs2.mem) vs2.mem = none := by
          rw [← hb]
          exact runOps_none_project hmem hr1
        exact ⟨w2, by simp [burstStep, hv2, hg2, hr2], hπ⟩
      | some mem1 =>
        simp only [hr1, Option.some.injEq] at h
        subst w1'
        obtain ⟨mem2, hr2, hproj⟩ := runOps_project A (Demo.B.burst v vs1.mem) vs1.mem vs2.mem
          mem1 hmem hr1
        have hr2' : runOps (Demo.B.burst v vs2.mem) vs2.mem = some mem2 := by rwa [← hb]
        have hvs' := projVat_with_mem (A := A) (vs1 := vs1) (vs2 := vs2) hvs hproj
        refine ⟨{ w2 with vats := w2.vats.set v { vs2 with mem := mem2 } }, ?_,
          worldProject_set_vat hπ hvs'⟩
        simp [burstStep, hv2, hg2, hr2']
    · cases h

theorem confluentStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {e : Envelope}
    (h : confluentStep w1 e = some w1') :
    ∃ w2', confluentStep w2 e = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  obtain ⟨he, hp, hs, vs1, a, hv1, hd1, rfl⟩ := confluentStep_spec h
  obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
  obtain ⟨b, hd2, hvs'⟩ := deposit_project hvs hd1
  refine ⟨{ w2 with vats := w2.vats.set e.dest b, soup := w2.soup.erase e }, ?_, ?_⟩
  · exact confluentStep_of (by rwa [← hsoup]) hp hs hv2 hd2
  · simp only [worldProject, IdealVatWorld.mk.injEq, List.map_set, hera, hvats, hsoup,
      hpend, htr, hvs', and_self]

theorem timeoutStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {v : VatId} {hid : HoleId}
    (h : timeoutStep w1 v hid = some w1') :
    ∃ w2', timeoutStep w2 v hid = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold timeoutStep at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1] at h
    cases hlu1 : vs1.pendingHoles.lookup hid with
    | none => simp [hlu1] at h
    | some ph =>
      simp only [hlu1] at h
      split at h
      · rename_i hlt
        simp only [Option.some.injEq] at h
        subst w1'
        obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
        obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
        have hlu2 : vs2.pendingHoles.lookup hid = some ph := by rw [← hst]; exact hlu1
        have hlt2 : ph.expiryEra < w2.era := by rwa [← hera]
        have hvsrun : projVat A { vs1 with pendingHoles := vs1.pendingHoles.erase hid } =
            projVat A { vs2 with pendingHoles := vs2.pendingHoles.erase hid } := by
          simp [projVat, hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor]
        refine ⟨{ w2 with
          vats := w2.vats.set v { vs2 with pendingHoles := vs2.pendingHoles.erase hid }
          soup := w2.soup ++
            [⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w2.era⟩] }, ?_, ?_⟩
        · simp [timeoutStep, hv2, hlu2, hlt2]
        · simp only [worldProject, IdealVatWorld.mk.injEq, List.map_set, hera, hvats, hsoup,
            hpend, htr, hvsrun, and_self]
      · cases h

theorem evictBucketStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {v : VatId} {stride bucketIdx : Nat}
    (h : evictBucketStep w1 v stride bucketIdx = some w1') :
    ∃ w2', evictBucketStep w2 v stride bucketIdx = some w2' ∧
      worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold evictBucketStep at h
  split at h
  · cases h
  · rename_i hne0
    cases hv1 : w1.vats[v]? with
    | none => simp [hv1] at h
    | some vs1 =>
      simp only [hv1] at h
      split at h
      · cases h
      · rename_i hne
        simp only [Option.some.injEq] at h
        subst w1'
        obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
        obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
        have hvsrun : projVat A { vs1 with pendingHoles := (vs1.pendingHoles.evictBucket stride bucketIdx w1.era).1 } =
            projVat A { vs2 with pendingHoles := (vs2.pendingHoles.evictBucket stride bucketIdx w2.era).1 } := by
          simp [projVat, hmem, hsl, hfacts, hbal, hst, hera, hhosts, hmail, hfloor]
        refine ⟨{ w2 with
          vats := w2.vats.set v { vs2 with pendingHoles := (vs2.pendingHoles.evictBucket stride bucketIdx w2.era).1 }
          soup := w2.soup ++ (vs2.pendingHoles.evictBucket stride bucketIdx w2.era).2.map fun ph =>
            ⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w2.era⟩ }, ?_, ?_⟩
        · simp [evictBucketStep, hne0, hv2, ← hst, ← hera, hne]
        · simp only [worldProject, List.map_set, hvsrun]
          simp only [hera, hvats, hsoup, hpend, htr, hst]

theorem notifyStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {cap : NotifyCap} {badge : BitVec 64}
    (h : notifyStep w1 cap badge = some w1') :
    ∃ w2', notifyStep w2 cap badge = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold notifyStep at h
  split at h
  · rename_i hadm
    cases hv1 : w1.vats[cap.target]? with
    | none => simp [hv1] at h
    | some vs1 =>
      simp only [hv1, Option.map_eq_some_iff] at h
      obtain ⟨m1, hm1, rfl⟩ := h
      obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
      obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
      obtain ⟨m2, hm2, hproj⟩ := memOp_apply_project (A := A) (v1 := vs1.mem) (v2 := vs2.mem)
        (o := .joinAt vs1.mailbox badge.toNat) hmem hm1
      have hvs' : projVat A { vs1 with mem := m1 } = projVat A { vs2 with mem := m2 } := by
        simp [projVat, hproj, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor]
      refine ⟨{ w2 with vats := w2.vats.set cap.target { vs2 with mem := m2 } }, ?_, ?_⟩
      · simp [notifyStep, hadm, hv2, joinMailbox, ← hmail, hm2]
      · simp only [worldProject, List.map_set, hera, hvats, hsoup, hpend, htr, hvs']
  · cases h

theorem postStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2)
    {v stepper : Nat} {c : PendingClaim}
    (h : postStep Demo.B w1 v stepper c = some w1') :
    ∃ w2', postStep Demo.B w2 v stepper c = some w2' ∧
      worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold postStep at h
  cases hv1 : w1.vats[v]? with
  | none => simp [hv1] at h
  | some vs1 =>
    simp only [hv1] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq] at h
      subst w1'
      obtain ⟨vs2, hv2, hvs⟩ := project_get_vat hvats hv1
      obtain ⟨hmem, hsl, hfacts, hbal, hst, hhosts, hmail, hfloor⟩ := projVat_eq_fields hvs
      have hmay : Demo.B.mayPost v vs1 c = Demo.B.mayPost v vs2 c := rfl
      have hg2 : canStep vs2 stepper = true ∧ c.worker = v ∧
          Demo.B.mayPost v vs2 c = true ∧ c.valueAtRisk ≤ c.bond ∧ w2.era < c.deadline ∧
          c.locked + vs2.floorReserve ≤ vs2.balance := by
        simpa only [canStep, ← hhosts, ← hmay, ← hera, ← hfloor, ← hbal] using hg
      have hup : projVat A { vs1 with balance := vs1.balance - c.locked } =
          projVat A { vs2 with balance := vs2.balance - c.locked } := by
        simp [projVat, hmem, hsl, hfacts, hst, hhosts, hmail, hfloor, hbal]
      refine ⟨{ w2 with
        vats := w2.vats.set v { vs2 with balance := vs2.balance - c.locked }
        pending := c :: w2.pending }, ?_, ?_⟩
      · simp [postStep, hv2, hg2]
      · simp only [worldProject, IdealVatWorld.mk.injEq, List.map_set, hera, hvats, hsoup,
          hpend, htr, hup, and_self]
    · cases h

theorem finalizeStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {c : PendingClaim}
    (h : finalizeStep Demo.B w1 c = some w1') :
    ∃ w2', finalizeStep Demo.B w2 c = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold finalizeStep at h
  split at h
  · rename_i hg
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w1a, hc1, rfl⟩ := h
    obtain ⟨w2a, hc2, hπa⟩ := credit_project hπ hc1
    have hg2 : c ∈ w2.pending ∧ c.deadline ≤ w2.era ∧ Demo.B.holds c.stmt = true := by
      simpa only [← hpend, ← hera] using hg
    refine ⟨{ w2a with
      soup := w2a.soup ++ [⟨c.worker, c.payee, c.payPort, c.stmt, c.payValue, [], w2.era + c.payTtl⟩]
      pending := w2a.pending.erase c }, ?_, ?_⟩
    · simp [finalizeStep, hg2, hc2]
    · obtain ⟨hera', hvats', hsoup', hpend', htr'⟩ := worldProject_fields hπa
      simp only [worldProject, IdealVatWorld.mk.injEq, hera, hera', hvats', hsoup', hpend', htr',
        and_self]
  · cases h

theorem slashStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {c : PendingClaim}
    (h : slashStep Demo.B w1 c = some w1') :
    ∃ w2', slashStep Demo.B w2 c = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold slashStep at h
  split at h
  · rename_i hg
    cases hc1 : IdealVat.credit w1 c.finder (finderShare c.bond) [] with
    | none => simp [hc1] at h
    | some w1a =>
      simp only [hc1, Option.map_eq_some_iff] at h
      obtain ⟨w1b, hc2, rfl⟩ := h
      obtain ⟨w2a, hc1', hπa⟩ := credit_project hπ hc1
      obtain ⟨w2b, hc2', hπb⟩ := credit_project hπa hc2
      have hg2 : c ∈ w2.pending ∧ w2.era < c.deadline ∧ Demo.B.holds c.stmt = false := by
        simpa only [← hpend, ← hera] using hg
      refine ⟨{ w2b with
        pending := w2b.pending.erase c
        treasury := w2b.treasury + (c.bond - finderShare c.bond) }, ?_, ?_⟩
      · simp [slashStep, hg2, hc1', hc2']
      · obtain ⟨hera', hvats', hsoup', hpend', htr'⟩ := worldProject_fields hπb
        simp only [worldProject, IdealVatWorld.mk.injEq, hera', hvats', hsoup', hpend', htr',
          and_self]
  · cases h

theorem bounceStep_project {A : Adversary} {w1 w2 w1' : IdealVatWorld}
    (hπ : worldProject A w1 = worldProject A w2) {e : Envelope}
    (h : bounceStep w1 e = some w1') :
    ∃ w2', bounceStep w2 e = some w2' ∧ worldProject A w1' = worldProject A w2' := by
  obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
  unfold bounceStep at h
  split at h
  · rename_i hg
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w1a, hc1, rfl⟩ := h
    obtain ⟨w2a, hc2, hπa⟩ := credit_project hπ hc1
    have hg2 : e ∈ w2.soup ∧ e.expiry < w2.era := by
      simpa only [← hsoup, ← hera] using hg
    refine ⟨{ w2a with soup := w2a.soup.erase e }, ?_, ?_⟩
    · simp [bounceStep, hg2, hc2]
    · obtain ⟨hera', hvats', hsoup', hpend', htr'⟩ := worldProject_fields hπa
      simp only [worldProject, IdealVatWorld.mk.injEq, hera', hvats', hsoup', hpend', htr',
        and_self]
  · cases h

/-- Every action of the actual four-vat demo program preserves the adversary projection. -/
theorem demo_unwinding (A : Adversary) : Unwinding Demo.B A := by
  intro w1 w2 w1' a hπ h
  cases a with
  | turn v stepper env => exact demo_turnStep_project hπ h
  | burst v stepper => exact demo_burstStep_project hπ h
  | confluent env => exact confluentStep_project hπ h
  | suspend v stepper env => exact demo_suspendStep_project hπ h
  | resume v stepper hid env => exact demo_resumeStep_project hπ h
  | timeout v hid => exact timeoutStep_project hπ h
  | evictBucket v stride b => exact evictBucketStep_project hπ h
  | notify cap badge => exact notifyStep_project hπ h
  | post v stepper c => exact postStep_project hπ h
  | finalize c => exact finalizeStep_project hπ h
  | slash c => exact slashStep_project hπ h
  | bounce env => exact bounceStep_project hπ h
  | tick =>
    simp only [applyAction, Option.some.injEq] at h
    subst w1'
    obtain ⟨hera, hvats, hsoup, hpend, htr⟩ := worldProject_fields hπ
    exact ⟨tick w2, rfl, by
      simp only [worldProject, tick, IdealVatWorld.mk.injEq, hera, hvats, hsoup, hpend, htr,
        and_self]⟩

/-! ## A court that meets the integrity carriers

`court B` is the ideal world held by a chain, with the two things a chain adds to the ideal rules: a
docket of the claims a watcher challenged inside their windows, and a ledger of the bonds the court took.
Every ideal action is a proof-carrying message. A claim whose window has passed is settled by one
optimistic message, in one of three ways: the statement holds and the claim finalises (`finalizeStep`);
it is false and on the docket, and the court rules against it, at whatever era that is
(`ruleAgainst`, which is `slashStep` without its window guard, so no ideal rule); it is false and nobody
challenged it, and it finalises as a true one would (`unrefutedFalseStep`). -/

/-- The world, the claims challenged in time, and the rulings booked. -/
structure CourtState where
  world : IdealVatWorld
  challenged : List PendingClaim
  ruled : List PendingClaim

inductive CourtMsg where
  /-- A proof-carrying step of the ideal world. -/
  | act (a : Action)
  /-- A watcher who holds the claim's data shows, inside the window, that the statement is false. -/
  | challenge (c : PendingClaim)
  /-- The claim is settled once its window has passed. -/
  | settle (c : PendingClaim)

/-- What a ruling against `c` does: the effect of `slashStep`, at whatever era the ruling is booked. -/
def ruleAgainst (w : IdealVatWorld) (c : PendingClaim) : Option IdealVatWorld :=
  match IdealVat.credit w c.finder (finderShare c.bond) [] with
  | none => none
  | some w1 =>
    (IdealVat.credit w1 c.worker c.payValue []).map fun w2 =>
      { w2 with
          pending := w2.pending.erase c
          treasury := w2.treasury + (c.bond - finderShare c.bond) }

def courtAccepts (B : Behaviors) (s : CourtState) : CourtMsg → CourtState → Prop
  | .act a, s' =>
    applyAction B s.world a = some s'.world ∧ s'.challenged = s.challenged ∧ s'.ruled = s.ruled
  | .challenge c, s' =>
    c ∈ s.world.pending ∧ s.world.era < c.deadline ∧ B.holds c.stmt = false ∧
      s' = { s with challenged := c :: s.challenged }
  | .settle c, s' =>
    c.valueAtRisk ≤ c.bond ∧
      ((finalizeStep B s.world c = some s'.world ∧ s'.challenged = s.challenged ∧ s'.ruled = s.ruled) ∨
       (c ∉ s.challenged ∧ unrefutedFalseStep B s.world c = some s'.world ∧
          s'.challenged = s.challenged ∧ s'.ruled = s.ruled) ∨
       (c ∈ s.challenged ∧ 0 < c.bond ∧ c ∈ s.world.pending ∧ c.deadline ≤ s.world.era ∧
          B.holds c.stmt = false ∧ ruleAgainst s.world c = some s'.world ∧
          s'.challenged = s.challenged ∧ s'.ruled = c :: s.ruled))

/-- The court as a `RealSystem`. A settlement is graded by the claim's own bond and puts the claim's
own value at risk; the author's recorded loss is one bond per ruling. The watcher of a settlement is a
challenge on the docket whenever the statement is false. Whoever challenged had the data, so
`dataAvailable` has nothing left to say here. -/
def court (B : Behaviors) : RealSystem where
  State := CourtState
  Msg := CourtMsg
  accepts s m s' := courtAccepts B s m s'
  cert m := match m with
    | .settle c => .optimisticWindow c.bond 0
    | _ => .immediateZk
  valueAtRisk m := match m with
    | .settle c => c.valueAtRisk
    | _ => 0
  forfeit s m := match m with
    | .settle c => c.bond * s.ruled.count c
    | _ => 0
  honestWatcherWithin s m := match m with
    | .settle c => B.holds c.stmt = false → c ∈ s.challenged
    | _ => True
  dataAvailable _ _ := True

/-- The court's state realises the world it holds. -/
def courtAbs (s : CourtState) (w : IdealVatWorld) : Prop := s.world = w

theorem unrefutedFalseStep_guard {B : Behaviors} {w w' : IdealVatWorld} {c : PendingClaim}
    (h : unrefutedFalseStep B w c = some w') :
    c ∈ w.pending ∧ c.deadline ≤ w.era ∧ B.holds c.stmt = false := by
  unfold unrefutedFalseStep at h
  split at h
  · assumption
  · cases h

/-- **The court meets the carriers, from every state and for every list of messages.** An action and a
challenge extract. A settlement with a watcher extracts when the statement holds, cannot be the
unchallenged finalisation of a false one, and otherwise books the whole bond against the author. The
grade of a settlement admits its value at risk because the court checks it. -/
theorem court_carriers (B : Behaviors) (s0 : CourtState) (ms : List CourtMsg) :
    IntegrityCarriers B (court B) courtAbs s0 ms where
  zk_extracts := by
    intro pre post s s' m w _ _ hacc hcert habs
    cases m with
    | act a =>
      obtain ⟨h, _, _⟩ : applyAction B s.world a = some s'.world ∧ _ ∧ _ := hacc
      cases habs
      exact ⟨s'.world, .tail (.refl _) ((idealStep_iff B _ _).mpr ⟨a, h⟩), rfl⟩
    | challenge c =>
      obtain ⟨_, _, _, rfl⟩ : _ ∧ _ ∧ _ ∧ s' = { s with challenged := c :: s.challenged } := hacc
      exact ⟨w, .refl w, habs⟩
    | settle c => cases hcert
  optimistic_extracts := by
    intro pre post s s' m w bond win _ _ hacc hcert habs hwatch _
    cases m with
    | act a => cases hcert
    | challenge c => cases hcert
    | settle c =>
      have hb : c.bond = bond := by injection hcert
      subst hb
      have hacc' : courtAccepts B s (.settle c) s' := hacc
      obtain ⟨_, hways⟩ := hacc'
      rcases hways with ⟨hfin, _, _⟩ | ⟨hno, hun, _, _⟩ | ⟨_, hpos, _, _, _, _, _, hruled⟩
      · cases habs
        exact .inl ⟨s'.world, .tail (.refl _) (.step_optimistic_finalize c hfin), rfl⟩
      · have hw : B.holds c.stmt = false → c ∈ s.challenged := hwatch
        exact absurd (hw (unrefutedFalseStep_guard hun).2.2) hno
      · refine .inr ?_
        show c.bond * s.ruled.count c + max 1 c.bond ≤ c.bond * s'.ruled.count c
        rw [hruled, List.count_cons_self, Nat.mul_add, Nat.mul_one, Nat.max_eq_right hpos]
        exact Nat.le_refl _
  cert_admits := by
    intro s s' m hacc
    cases m with
    | act a => trivial
    | challenge c => trivial
    | settle c =>
      have hacc' : courtAccepts B s (.settle c) s' := hacc
      exact hacc'.1

/-- **Once its window has passed, a false claim stays pending in the ideal world.** No rule finalises
it (the statement does not hold), none slashes it (the window is closed), and no other rule removes a
claim or turns the clock back. So a state of a real system in which such a claim is gone realises no
world the ideal rules reach. -/
theorem false_claim_past_window_stays {B : Behaviors} {w w' : IdealVatWorld} {c : PendingClaim}
    (h : IdealStep B w w') (hc : c ∈ w.pending) (hd : c.deadline ≤ w.era)
    (hf : B.holds c.stmt = false) : c ∈ w'.pending ∧ c.deadline ≤ w'.era := by
  have turnLike : ∀ {v : VatId} {env : Envelope}, TurnLike B w v env w' →
      c ∈ w'.pending ∧ c.deadline ≤ w'.era := by
    intro v env ht
    rcases ht with rfl | ⟨vs, vs', outs, hole, _, _, _, rfl⟩
    · exact ⟨hc, hd⟩
    · exact ⟨hc, hd⟩
  cases h with
  | step_turn v s env h => exact turnLike (turnStep_turnLike h)
  | step_suspend v s env h => exact turnLike (suspendStep_turnLike h)
  | step_resume v s hid env h => exact turnLike (resumeStep_turnLike h)
  | step_tick => exact ⟨hc, Nat.le_succ_of_le hd⟩
  | step_burst v s h =>
    unfold burstStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      split at h
      · cases hr : runOps (B.burst v vs.mem) vs.mem with
        | none =>
          simp only [hr, Option.some.injEq] at h
          subst h; exact ⟨hc, hd⟩
        | some mem' =>
          simp only [hr, Option.some.injEq] at h
          subst h; exact ⟨hc, hd⟩
      · cases h
  | step_confluent e h =>
    obtain ⟨_, _, _, vs, vs', _, _, rfl⟩ := confluentStep_spec h
    exact ⟨hc, hd⟩
  | step_timeout v hid h =>
    unfold timeoutStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      cases hlu : vs.pendingHoles.lookup hid with
      | none => simp [hlu] at h
      | some ph =>
        simp only [hlu] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h; exact ⟨hc, hd⟩
        · cases h
  | step_evict_bucket v stride b h =>
    unfold evictBucketStep at h
    split at h
    · cases h
    · cases hv : w.vats[v]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv] at h
        split at h
        · cases h
        · simp only [Option.some.injEq] at h
          subst h; exact ⟨hc, hd⟩
  | step_notify cap badge h =>
    unfold notifyStep at h
    split at h
    · cases hv : w.vats[cap.target]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨m, _, rfl⟩ := h
        exact ⟨hc, hd⟩
    · cases h
  | step_optimistic_post v s c' h =>
    unfold postStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨List.mem_cons_of_mem _ hc, hd⟩
      · cases h
  | step_optimistic_finalize c' h =>
    unfold finalizeStep at h
    split at h
    · rename_i hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨w1, hcr, rfl⟩ := h
      obtain ⟨_, _, _, hp, he, _⟩ := credit_sums hcr
      have hne : c ≠ c' := fun e => by
        rw [e, hg.2.2] at hf
        cases hf
      refine ⟨?_, ?_⟩
      · show c ∈ w1.pending.erase c'
        rw [hp]
        exact (List.mem_erase_of_ne hne).mpr hc
      · show c.deadline ≤ w1.era
        rw [he]
        exact hd
    · cases h
  | step_optimistic_slash c' h =>
    unfold slashStep at h
    split at h
    · rename_i hg
      cases hc1 : IdealVat.credit w c'.finder (finderShare c'.bond) [] with
      | none => simp [hc1] at h
      | some w1 =>
        simp only [hc1, Option.map_eq_some_iff] at h
        obtain ⟨w2, hc2, rfl⟩ := h
        obtain ⟨_, _, _, hp1, he1, _⟩ := credit_sums hc1
        obtain ⟨_, _, _, hp2, he2, _⟩ := credit_sums hc2
        have hne : c ≠ c' := fun e => by
          subst e
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hg.2.1 hd)
        refine ⟨?_, ?_⟩
        · show c ∈ w2.pending.erase c'
          rw [hp2, hp1]
          exact (List.mem_erase_of_ne hne).mpr hc
        · show c.deadline ≤ w2.era
          rw [he2, he1]
          exact hd
    · cases h
  | step_bounce e h =>
    unfold bounceStep at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨w1, hcr, rfl⟩ := h
      obtain ⟨_, _, _, hp, he, _⟩ := credit_sums hcr
      refine ⟨?_, ?_⟩
      · show c ∈ w1.pending
        rw [hp]
        exact hc
      · show c.deadline ≤ w1.era
        rw [he]
        exact hd
    · cases h

theorem false_claim_past_window_stays_steps {B : Behaviors} {w w' : IdealVatWorld} {c : PendingClaim}
    (h : IdealSteps B w w') (hc : c ∈ w.pending) (hd : c.deadline ≤ w.era)
    (hf : B.holds c.stmt = false) : c ∈ w'.pending ∧ c.deadline ≤ w'.era := by
  induction h with
  | refl => exact ⟨hc, hd⟩
  | tail _ hs ih => exact false_claim_past_window_stays hs ih.1 ih.2 hf

/-! ### A watcher with the pending list in hand

Use the existing slash rule once per false claim, including repeated claims. A missed window
or a missing vat stops the sweep. The fuel bounds the number of slashes, not the size of the
list searched. The clock does not advance during the sweep. -/

def sweep (B : Behaviors) : Nat → IdealVatWorld → Option IdealVatWorld
  | 0, w => if w.pending.all (fun c => B.holds c.stmt) then some w else none
  | n + 1, w =>
    match w.pending.find? (fun c => !B.holds c.stmt) with
    | none => some w
    | some c => (slashStep B w c).bind (sweep B n)

/-- A sweep is a replayable sequence of ordinary slash actions, at most one per unit of fuel. -/
theorem sweep_actions {B : Behaviors} {w u : IdealVatWorld} {n : Nat}
    (h : sweep B n w = some u) :
    ∃ cs : List PendingClaim, cs.length ≤ n ∧ runActions B (cs.map Action.slash) w = some u ∧
      ∀ c ∈ u.pending, B.holds c.stmt = true := by
  induction n generalizing w with
  | zero =>
    unfold sweep at h
    split at h
    · rename_i all
      cases h
      exact ⟨[], Nat.le_refl _, rfl, List.all_eq_true.mp all⟩
    · cases h
  | succ n ih =>
    rw [sweep] at h
    split at h
    · rename_i none
      cases h
      exact ⟨[], Nat.zero_le _, rfl, fun c hc => by simpa using List.find?_eq_none.mp none c hc⟩
    · rename_i c _
      obtain ⟨v, step, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs, bound, run, all⟩ := ih rest
      refine ⟨c :: cs, Nat.succ_le_succ bound, ?_, all⟩
      simpa only [List.map_cons, runActions, applyAction, step] using run

theorem sweep_sound {B : Behaviors} {w u : IdealVatWorld} {n : Nat}
    (h : sweep B n w = some u) :
    IdealSteps B w u ∧ ∀ c ∈ u.pending, B.holds c.stmt = true := by
  obtain ⟨_, _, run, all⟩ := sweep_actions h
  exact ⟨runActions_sound B _ w u run, all⟩

/-- Any ideal history that resolves its false claims certifies the window condition
at its start, regardless of the order in which the claims were resolved. -/
theorem watcher_of_resolved {B : Behaviors} {w u : IdealVatWorld} (run : IdealSteps B w u)
    (all : ∀ c ∈ u.pending, B.holds c.stmt = true) : HonestWatcherWithin B w := by
  intro c hc hf
  apply Nat.lt_of_not_ge
  intro late
  have stays := false_claim_past_window_stays_steps run hc late hf
  exact absurd hf (by simp [all c stays.1])

/-- A completed sweep certifies the window condition even at the start of any ideal
prefix leading to the sweep. The next tick, too, leaves no late false claim. -/
theorem watcher_of_sweep {B : Behaviors} {start w u : IdealVatWorld} {n : Nat}
    (before : IdealSteps B start w) (h : sweep B n w = some u) :
    HonestWatcherWithin B start ∧ HonestWatcherWithin B (tick u) := by
  obtain ⟨steps, all⟩ := sweep_sound h
  exact ⟨watcher_of_resolved (before.trans steps) all, fun c hc hf => by simp [all c hc] at hf⟩

/-- Finishing the sweep rules out the extra transition of the unwatched world
at every earlier state of the ideal run. -/
theorem ideal_step_of_sweep {B : Behaviors} {start next w u : IdealVatWorld} {n : Nat}
    (before : IdealSteps B start w) (h : sweep B n w = some u)
    (step : UnwatchedStep B start next) : IdealStep B start next :=
  watched_step_is_ideal (watcher_of_sweep before h).1 step

/-- With the finder and worker present, the sweep succeeds precisely while there is time.
This direction supplies progress. The other follows from `watcher_of_sweep`. -/
theorem sweep_complete {B : Behaviors} {w : IdealVatWorld} {n : Nat}
    (fuel : w.pending.length ≤ n) (hw : HonestWatcherWithin B w)
    (vats : ∀ c ∈ w.pending, B.holds c.stmt = false →
      c.finder < w.vats.length ∧ c.worker < w.vats.length) :
    ∃ u, sweep B n w = some u := by
  induction n generalizing w with
  | zero =>
    have e : w.pending = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨w, by simp [sweep, e]⟩
  | succ n ih =>
    rw [sweep]
    split
    · exact ⟨_, rfl⟩
    · rename_i c found
      have hc := List.mem_of_find?_eq_some found
      have hf : B.holds c.stmt = false := by simpa using List.find?_some found
      obtain ⟨f, k⟩ := vats c hc hf
      obtain ⟨v, step⟩ := slash_enabled_in_window hc (hw c hc hf) hf
        (List.getElem?_eq_getElem f) (List.getElem?_eq_getElem k)
      have facts : v.pending = w.pending.erase c ∧ v.era = w.era ∧ v.vats.length = w.vats.length := by
        unfold slashStep at step
        split at step
        · split at step
          · cases step
          · rename_i first
            obtain ⟨_, second, rfl⟩ := Option.map_eq_some_iff.mp step
            obtain ⟨_, _, rfl⟩ := credit_spec first
            obtain ⟨_, _, rfl⟩ := credit_spec second
            simp
        · cases step
      rw [step, Option.bind_some]
      obtain ⟨pending, era, len⟩ := facts
      apply ih
      · rw [pending, List.length_erase_of_mem hc]; omega
      · intro d hd
        rw [era]
        exact hw d (List.mem_of_mem_erase (pending ▸ hd))
      · intro d hd
        rw [len]
        exact vats d (List.mem_of_mem_erase (pending ▸ hd))

/-- State evidence alone decides the ideal window condition. No claim is made about
a host's access to this list or when the host runs a watcher. -/
theorem watcher_iff_sweep {B : Behaviors} {w : IdealVatWorld}
    (vats : ∀ c ∈ w.pending, B.holds c.stmt = false →
      c.finder < w.vats.length ∧ c.worker < w.vats.length) :
    HonestWatcherWithin B w ↔ ∃ u, sweep B w.pending.length w = some u :=
  ⟨fun hw => sweep_complete (Nat.le_refl _) hw vats,
    fun ⟨_, h⟩ => (watcher_of_sweep (.refl _) h).1⟩

/-- An ideal state is within its windows exactly when ordinary actions can clear
all false claims in at most the length of its pending list. Only the forward
direction needs both vats to exist. This says nothing about scheduling the actions. -/
theorem watcher_iff_actions {B : Behaviors} {w : IdealVatWorld}
    (vats : ∀ c ∈ w.pending, B.holds c.stmt = false →
      c.finder < w.vats.length ∧ c.worker < w.vats.length) :
    HonestWatcherWithin B w ↔ ∃ (as : List Action) (u : IdealVatWorld),
      as.length ≤ w.pending.length ∧ runActions B as w = some u ∧
      u.pending.all (fun c => B.holds c.stmt) = true := by
  constructor
  · intro hw
    obtain ⟨_, h⟩ := (watcher_iff_sweep vats).mp hw
    obtain ⟨cs, bound, run, all⟩ := sweep_actions h
    exact ⟨cs.map Action.slash, _, by simpa only [List.length_map] using bound, run, List.all_eq_true.mpr all⟩
  · rintro ⟨as, u, _, run, all⟩
    exact watcher_of_resolved (runActions_sound B as w u run) (List.all_eq_true.mp all)

/-! ### Occurrences of a run, read from its head -/

theorem not_occurs_nil {R : RealSystem} {start last u v : R.State} {m : R.Msg} :
    ¬ Occurs R start [] last u m v := by
  rintro ⟨pre, post, eq, _⟩
  have len := congrArg List.length eq
  simp at len

theorem occurs_cons_inv {R : RealSystem} {start last u v : R.State} {m n : R.Msg} {ms : List R.Msg}
    (h : Occurs R start (n :: ms) last u m v) :
    (u = start ∧ m = n ∧ R.accepts start n v ∧ RealTrace R v ms last) ∨
    ∃ next, R.accepts start n next ∧ Occurs R next ms last u m v := by
  obtain ⟨pre, post, eq, before, edge, after⟩ := h
  cases pre with
  | nil =>
    cases before
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact .inl ⟨rfl, rfl, edge, after⟩
  | cons a pre =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    cases before with
    | cons hacc rest => exact .inr ⟨_, hacc, pre, post, rfl, rest, edge, after⟩

/-- Check the challenge docket in message order. A later challenge cannot justify
a settlement. Acceptance of the trace supplies the deadline check on each challenge. -/
def docketCovers (B : Behaviors) : List PendingClaim → List CourtMsg → Bool
  | _, [] => true
  | ds, .act _ :: ms => docketCovers B ds ms
  | ds, .challenge c :: ms => docketCovers B (c :: ds) ms
  | ds, .settle c :: ms => (B.holds c.stmt || decide (c ∈ ds)) && docketCovers B ds ms

theorem court_watched_of_docket {B : Behaviors} {s t : CourtState} {ms : List CourtMsg}
    (ok : docketCovers B s.challenged ms = true) : Watched (court B) s ms t := by
  induction ms generalizing s with
  | nil => exact fun _ _ _ _ _ occ => absurd occ not_occurs_nil
  | cons m ms ih =>
    intro u a v bond win occ cert
    rcases occurs_cons_inv occ with ⟨rfl, rfl, _, _⟩ | ⟨next, edge, rest⟩
    · cases a with
      | act | challenge => cases cert
      | settle c =>
        refine ⟨?_, trivial⟩
        intro hf
        simpa only [hf, Bool.false_or, decide_eq_true_eq] using (Bool.and_eq_true_iff.mp ok).1
    · apply ih (s := next) _ u a v bond win rest cert
      change courtAccepts B s m next at edge
      cases m with
      | act a => rw [edge.2.1]; exact ok
      | challenge c => rw [edge.2.2.2]; exact ok
      | settle c =>
        have e : next.challenged = s.challenged := by
          rcases edge.2 with fin | missed | ruled
          · exact fin.2.1
          · exact missed.2.2.1
          · exact ruled.2.2.2.2.2.2.1
        rw [e]
        exact (Bool.and_eq_true_iff.mp ok).2

/-- A court trace whose docket checks conserves value and every issuer's units, or
records a loss covering the bond at a settlement in this trace. -/
theorem court_conserves_or_forfeits {B : Behaviors} {s t : CourtState} {ms : List CourtMsg}
    (run : RealTrace (court B) s ms t) (ok : docketCovers B s.challenged ms = true) :
    (worldValue t.world = worldValue s.world ∧ ∀ i, worldUnits i t.world = worldUnits i s.world) ∨
      Forfeited (court B) s ms t := by
  rcases real_trace_conserves_or_forfeits (court_carriers B s ms)
      (court_watched_of_docket ok) run s.world rfl with ⟨_, rfl, h⟩ | h
  · exact .inl h
  · exact .inr h

/-! ### One run of each verdict

`lateClaim` is a false claim of `lyingB` with bond and value at risk `10`, an effect of `4` and its
deadline at era `5`. -/

/-- Era `4`: the window is open. -/
def courtOpen : CourtState := ⟨{ lateWorld with era := 4 }, [], []⟩
def courtChallenged : CourtState := ⟨{ lateWorld with era := 4 }, [lateClaim], []⟩
def courtDue : CourtState := ⟨{ lateWorld with era := 5 }, [lateClaim], []⟩
/-- The ruling: the finder has a tenth of the bond, the worker has the cancelled effect back and has
lost the bond, the rest is in the treasury, and nothing was released. -/
def courtRuled : CourtState :=
  ⟨⟨5, [underVat 1, underVat 4], [], [], 9⟩, [lateClaim], [lateClaim]⟩

/-- Era `9`, nobody challenged. -/
def courtUnwatched : CourtState := ⟨lateWorld, [], []⟩
/-- The false claim finalised: the bond is back with its author and the effect is in the soup. -/
def courtLost : CourtState :=
  ⟨⟨9, [underVat 0, underVat 10], [⟨1, 0, 7, 3, 4, [], 10⟩], [], 0⟩, [], []⟩

/-- The same programs, with every statement true. -/
def truthfulB : Behaviors := { lyingB with holds := fun _ => true }

/-- The same false claim twice at era four needs two slashes. At its deadline no
sweep can clear even one copy. The court checks a challenge only before settlement. -/
#tooth tooth_sweep_and_docket :
    let twice := { courtOpen.world with pending := [lateClaim, lateClaim] }
    runActions lyingB [.slash lateClaim, .tick] courtOpen.world = some courtRuled.world ∧
    runActions lyingB [.tick, .slash lateClaim] courtOpen.world = none ∧
    sweep lyingB 2 twice = some ⟨4, [underVat 2, underVat 8], [], [], 18⟩ ∧
    sweep lyingB 1 twice = none ∧ sweep lyingB 1 courtDue.world = none ∧
    docketCovers lyingB [] [.challenge lateClaim, .act .tick, .settle lateClaim] = true ∧
    docketCovers lyingB [] [.settle lateClaim, .challenge lateClaim] = false ∧
    docketCovers truthfulB [] [.settle lateClaim] = true := by decide

#assert_std_axioms sweep_actions sweep_sound watcher_of_resolved watcher_iff_actions
  watcher_of_sweep ideal_step_of_sweep sweep_complete watcher_iff_sweep
  court_watched_of_docket court_conserves_or_forfeits tooth_sweep_and_docket

theorem court_watched_run :
    RealTrace (court lyingB) courtOpen [.challenge lateClaim, .act .tick, .settle lateClaim] courtRuled :=
  .cons (show courtAccepts lyingB courtOpen (.challenge lateClaim) courtChallenged from
      ⟨by decide, by decide, rfl, rfl⟩)
    (.cons (show courtAccepts lyingB courtChallenged (.act .tick) courtDue from ⟨rfl, rfl, rfl⟩)
      (.cons (show courtAccepts lyingB courtDue (.settle lateClaim) courtRuled from
          ⟨by decide, .inr (.inr ⟨by decide, by decide, by decide, by decide, rfl, by decide, rfl, rfl⟩)⟩)
        (.nil _)))

theorem court_unwatched_run :
    RealTrace (court lyingB) courtUnwatched [.settle lateClaim] courtLost :=
  .cons (show courtAccepts lyingB courtUnwatched (.settle lateClaim) courtLost from
      ⟨by decide, .inr (.inl ⟨by decide, by decide, rfl, rfl⟩)⟩) (.nil _)

theorem court_truthful_run :
    RealTrace (court truthfulB) courtUnwatched [.settle lateClaim] courtLost :=
  .cons (show courtAccepts truthfulB courtUnwatched (.settle lateClaim) courtLost from
      ⟨by decide, .inl ⟨by decide, rfl, rfl⟩⟩) (.nil _)

/-- **The three verdicts, each on a run of a court that meets the carriers.**

* A watcher challenges the false claim inside its window, the clock passes the deadline, and the
  settlement rules against it. Every optimistic occurrence of the run is watched, and the run is
  `Forfeited`: the debit on the settlement is the whole bond, which covers the value at risk.
* Nobody challenges. The same settlement finalises the false claim. The run is not `Watched`, books
  no debit, and ends in a state that realises no world the ideal rules reach from where it started:
  `real_trace_extracts_ideal_or_slashes` can give it the third verdict alone, and its guarantee of
  conservation is gone with the effect that was released.
* The statement holds. Nobody needs to challenge, the run is `Watched`, and it extracts. -/
#tooth tooth_court_three_verdicts :
    (Watched (court lyingB) courtOpen [.challenge lateClaim, .act .tick, .settle lateClaim] courtRuled ∧
      Forfeited (court lyingB) courtOpen [.challenge lateClaim, .act .tick, .settle lateClaim] courtRuled ∧
      (court lyingB).forfeit courtRuled (.settle lateClaim) =
        (court lyingB).forfeit courtDue (.settle lateClaim) + lateClaim.bond ∧
      lateClaim.valueAtRisk ≤ lateClaim.bond) ∧
    (¬ Watched (court lyingB) courtUnwatched [.settle lateClaim] courtLost ∧
      ¬ Forfeited (court lyingB) courtUnwatched [.settle lateClaim] courtLost ∧
      ¬ ∃ w, IdealSteps lyingB courtUnwatched.world w ∧ courtAbs courtLost w) ∧
    (Watched (court truthfulB) courtUnwatched [.settle lateClaim] courtLost ∧
      ∃ w, IdealSteps truthfulB courtUnwatched.world w ∧ courtAbs courtLost w) := by
  refine ⟨⟨?_, ?_, by decide, by decide⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact court_watched_of_docket (by decide)
  · exact ⟨courtDue, .settle lateClaim, courtRuled, 10, 0, 10,
      ⟨[.challenge lateClaim, .act .tick], [], rfl,
        .cons (show courtAccepts lyingB courtOpen (.challenge lateClaim) courtChallenged from
            ⟨by decide, by decide, rfl, rfl⟩)
          (.cons (show courtAccepts lyingB courtChallenged (.act .tick) courtDue from ⟨rfl, rfl, rfl⟩)
            (.nil _)),
        show courtAccepts lyingB courtDue (.settle lateClaim) courtRuled from
          ⟨by decide, .inr (.inr ⟨by decide, by decide, by decide, by decide, rfl, by decide, rfl, rfl⟩)⟩,
        .nil _⟩,
      rfl, by decide, by decide, by decide, by decide⟩
  · intro h
    have hw : lyingB.holds lateClaim.stmt = false → lateClaim ∈ courtUnwatched.challenged :=
      (h courtUnwatched (.settle lateClaim) courtLost 10 0
        ⟨[], [], rfl, .nil _, (show courtAccepts lyingB courtUnwatched (.settle lateClaim) courtLost from
          ⟨by decide, .inr (.inl ⟨by decide, by decide, rfl, rfl⟩)⟩), .nil _⟩ rfl).1
    exact absurd (hw rfl) (by decide)
  · rintro ⟨u, m, v, bond, win, paid, occ, _, debit, pos, _⟩
    rcases occurs_cons_inv occ with ⟨rfl, rfl, _, after⟩ | ⟨s1, _, occ⟩
    · cases after
      have : (10 : Nat) * 0 = 10 * 0 + paid := debit
      omega
    · exact absurd occ not_occurs_nil
  · rintro ⟨w, hsteps, habs⟩
    have hstay := (false_claim_past_window_stays_steps hsteps
      (show lateClaim ∈ lateWorld.pending by decide) (by decide) rfl).1
    have hw : courtLost.world = w := habs
    rw [← hw] at hstay
    exact absurd hstay (by decide)
  · exact court_watched_of_docket (by decide)
  · exact ⟨courtLost.world, .tail (.refl _) (.step_optimistic_finalize lateClaim (by decide)), rfl⟩

/-- The contract, applied to the watched run: with the carriers the court was shown to meet, the run
extracts or forfeits, and by the tooth it does forfeit. -/
theorem court_watched_run_extracts_or_forfeits :
    (∃ w, IdealSteps lyingB courtOpen.world w ∧ courtAbs courtRuled w) ∨
    Forfeited (court lyingB) courtOpen [.challenge lateClaim, .act .tick, .settle lateClaim] courtRuled :=
  real_trace_watched_extracts_ideal_or_forfeits (court_carriers lyingB _ _)
    tooth_court_three_verdicts.1.1 court_watched_run _ rfl

/-- The contract, applied to the unwatched run: it has the third verdict, and no other. -/
theorem court_unwatched_run_has_the_third_verdict :
    ∃ u m v bond win, Occurs (court lyingB) courtUnwatched [.settle lateClaim] courtLost u m v ∧
      (court lyingB).cert m = .optimisticWindow bond win ∧
      ¬ ((court lyingB).honestWatcherWithin u m ∧ (court lyingB).dataAvailable u m) := by
  cases real_trace_extracts_ideal_or_slashes (court_carriers lyingB _ _) court_unwatched_run
      courtUnwatched.world rfl with
  | ideal w hw habs => exact absurd ⟨w, hw, habs⟩ tooth_court_three_verdicts.2.1.2.2
  | forfeited loss => exact absurd loss tooth_court_three_verdicts.2.1.2.1
  | unwatched u m v bond win occ hcert hno => exact ⟨u, m, v, bond, win, occ, hcert, hno⟩

#assert_std_axioms court_carriers false_claim_past_window_stays false_claim_past_window_stays_steps
  not_occurs_nil occurs_cons_inv court_watched_run court_unwatched_run court_truthful_run
  tooth_court_three_verdicts court_watched_run_extracts_or_forfeits
  court_unwatched_run_has_the_third_verdict

end PanZk.Bushel.VatProofs
