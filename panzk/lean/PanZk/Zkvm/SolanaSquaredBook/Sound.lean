-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsTree
import PanZk.Zkvm.SolanaSquaredBook.RefineExec
import PanZk.Zkvm.SolanaSquaredBook.Court
import PanZk.Zkvm.SolanaSquaredBook.RegionsItem
import PanZk.Zkvm.SolanaSquaredBook.RegionsUpgrade
import PanZk.Zkvm.SolanaSquaredBook.RegionsWrite
import PanZk.Zkvm.SolanaSquaredBook.RegionsLeg
import PanZk.Zkvm.SolanaSquaredBook.RegionsEnds
import PanZk.Zkvm.SolanaSquaredBook.RegionsSig
import PanZk.Zkvm.SolanaSquaredBook.RegionsDeposit
import PanZk.Zkvm.SolanaSquaredBook.RegionsCreate
import PanZk.Zkvm.SolanaSquaredBook.RegionsRegister
import PanZk.Zkvm.SemBookLookFree
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.FractalSolanaSquared
import Dsig.Tooth

/-!
# What a proof of the step book says

* `solanaSquaredStepBook_sound`: an accepted run from `pre_root` is a `BookStep`: a tape of items from counters that
  `pre_root` commits to ones `settled_root` commits, whose claims, deposits and exits have the public digests.
* `step_refines`: from any state of the book under `pre_root`, a `BookStep` whose claims hold is `applyAll` of some actions,
  as many as the first public output says, to a state under the last root; or the blocks hashed are `Broken`.
* `settles_with_claims`: the same as a receiver meets it. It holds the deposits it made, the exits it pays and a bundle of
  discharges, one a claim; it checks each and compares three digests. `settles`: a run with no claims, where it looks at no
  action and at no other proof.
* `book_claim_unrefuted`: a tree over runs of the book of one action each is an honest claim, that no opened state refutes
  (`proven_claim_unrefuted` for this book, with the court of `Court.lean`). `chain_runs`: over runs of any length, one after
  another, it is one run of the kernel.

Every one of them holds unless the blocks `Q` that were compressed are `Broken`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P}

/-! ## A run -/

theorem Mid.busy {c : Cx} {s : L2State} {salt : Dg} {items : List EvItem} {gs : List (Leg P)} {l₁ l : Ledger}
    (h : Mid H Q cfg be c s salt items gs l₁ l) : c.op ≠ 0#64 := by
  rcases h.op with ⟨e, _⟩ | ⟨e, _⟩ <;> (rw [e]; decide)

theorem run_refines [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) {k : Nat} {c : Cx} {x : Left} {r : Dg}
    (run : Run H Q k c x r) : c.inst = inst → (∀ y ∈ x.claims, Held H Q be inst y) →
      (∀ s, c.op = 0#64 → Rel H Q c s → NextDeposits H Q cfg s.inbox x.deposits → Reaches H Q cfg be s [] x r) ∧
      ∀ s salt items gs l₁ l, Mid H Q cfg be c s salt items gs l₁ l → NextDeposits H Q cfg s.inbox x.deposits →
        Reaches H Q cfg be s (items.filterMap EvItem.exit?) x r := by
  induction run with
  | halt c idle h₁ h₂ =>
    intro _ _
    refine ⟨fun s _ h _ => ?_, fun s _ _ _ _ _ h _ => absurd idle h.busy⟩
    refine ⟨[], s, rfl, h.good, h.within, ?_, h.root, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← h.acc, ← h.done, h.fees, h.inbox, w64_of, w64_of]; exact h₁
    · have e : nar (header (commit H) s).accountTreeRoot = chain H (accBlocks c) := by
        simp only [header, commit, nar_wide, accBlocks, h.acc, h.done, h.fees, h.inbox, w64_of]
      rw [e, ← h.reg, h.vault.1, vaultW, ofInt_toNat, h.slot, w64_of, h.bond]; exact h₂
  | @more k k' c c' x y r step rest ih =>
    intro hi held
    subst hi
    have hx : ∀ z ∈ x.claims, Held H Q be c.inst z := fun z m => held z (List.mem_append_left _ m)
    have hy : ∀ z ∈ y.claims, Held H Q be c.inst z := fun z m => held z (List.mem_append_right _ m)
    cases step with
    | tick _ idle room =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨m, ap, h'⟩ := tick_refines (be := be) (cfg := cfg) h room
      exact .after ap rfl rfl (go m idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))
    | deposit _ k vk m fl cm pt pt' acc' data n idle room tag amount paid held_ old new put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.value] at first
      obtain ⟨t, ap, h'⟩ := deposit_refines (be := be) nb bc h room tag amount paid held_ old new put first
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact nd))
    | begin _ tx s₀ pay idle hs hn he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      exact .skip (go s (H s₀ pay) [] [] _ _ (open_refines (o := []) h hn he (by decide) (.inl rfl) (fun m => by cases m)) nd) rfl rfl
    | write _ k x m x' m' acc' there fn' fa₁ fv₁ fa' fv' first kind gone ok lamports out in_ old new put hw ha hn minted he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ => by rw [idle] at first; exact absurd first (by decide), fun s salt items gs l₁ l h nd => ?_⟩
      obtain ⟨it, l', e, h'⟩ := write_refines nb bc h first kind gone ok lamports out in_ old new put hw ha hn minted he
      refine .skip (go s salt _ _ _ _ h' nd) rfl ?_
      simp [List.filterMap_append, e]
    | leg _ k vk m fl cm pt cm' pt' acc' d0 a d1 fn' fa' fv' signed opened n later tag room moved lamports flow old new put u good hl hn he sig =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ => absurd idle opened, fun s salt items gs l₁ l h nd => ?_⟩
      obtain ⟨it, g, l', e, h'⟩ := leg_refines nb h sigs later tag room moved lamports flow old new put good hl hn he sig
        hx
      refine .skip (go s salt _ _ _ _ h' nd) rfl ?_
      simp [List.filterMap_append, e]
    | exit _ e rest opened amount small held_ told own plain hp owes he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ => absurd idle opened, fun s salt items gs l₁ l h nd => ?_⟩
      refine .skip (go s salt _ _ _ _ (exit_refines h amount small held_ he) nd) rfl ?_
      show _ = _ ++ [e.pays H]
      rw [List.filterMap_append, Crossing.pays_of plain]; rfl
    | send _ e rest fa' fv' opened amount token low flow hb known hp owes he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ => absurd idle opened, fun s salt items gs l₁ l h nd => ?_⟩
      refine .skip (go s salt _ _ _ _ (send_refines bc h (mintAsset_fromL1 H e.kind e.data) amount flow he) nd) rfl ?_
      show _ = _ ++ [e.pays H]
      rw [List.filterMap_append, Crossing.pays_token token]; rfl
    | finish _ fee done' opened some_ ran amount native other fees named paid put he =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ => absurd idle opened, fun s salt items gs l₁ l h nd => ?_⟩
      obtain ⟨e, t, ex, _, ap, h'⟩ := finish_refines nb bc h amount some_ native other fees named put he hx
      exact .after ap (by rw [ex]; exact (List.append_nil _).symm) rfl
        (go t rfl h' (by rw [h'.inbox, show c.inbox.toNat = s.inbox from h.base.inbox.symm]; exact nd))
    | upgrade _ k vk m fl cm pt vk' acc' done' signed idle n later tag room some_ known old new put hu hc hf putDone sig =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨a, t, ex, ap, h'⟩ := upgrade_refines nb bc h sigs later tag room some_ known old new put hu hc hf putDone sig hx
      exact .after ap (by rw [ex]; rfl) rfl (go t idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))
    | credit _ k x m acc' data there n idle room amount kind fresh total held_ old new put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.value] at first
      obtain ⟨t, ap, h'⟩ := credit_refines (be := be) nb bc h room amount kind fresh total held_ old new put first
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact nd))
    | call _ k x m acc' back s₀ tx pay there n idle room amount kind fresh total held_ old new put hd hs hn he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.call nb hd] at first
      obtain ⟨t, ap, h'⟩ := credit_refines (be := be) nb bc h room amount kind fresh total held_ old new put first
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      refine .after ap rfl rfl (go t (H s₀ pay) [.posted] [] _ _ (open_refines (o := [.posted]) h' hn he (by decide) (.inr rfl) fun _ =>
        ⟨s₀, pay, _, rfl, hs, by omega, by rw [ei]; exact first, rfl⟩) (by rw [ei]; exact nd))
    | arrive _ k acc' back what l n there idle room amount fresh total held_ old new put hd =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.account nb hd] at first
      obtain ⟨t, ap, h'⟩ := arrive_refines (be := be) nb bc h room amount fresh total held_ old new put first
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact nd))
    | tokens _ k back mint n kind token low idle room hd hb why =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.tokens nb token hd] at first
      obtain ⟨_, t, ap, h'⟩ := tokens_refines (be := be) nb bc h room why first
      refine .after ap ?_ rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact nd))
      show _ = [Crossing.pays H ⟨back, n, kind, mint⟩]
      rw [Crossing.pays_token token]; rfl
    | bring _ k vk m fl cm pt pt' acc' back mint n kind token low idle room tag amount used paid hb known old new put hd =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.tokens nb token hd] at first
      obtain ⟨t, ap, h'⟩ := bring_refines (be := be) nb bc h room tag amount used paid hb known old new put first
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact nd))
    | bounce _ k back s₀ n kind more idle room amount hd _ _ _ =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, next⟩ := NextDeposits.tail nd
      rcases more with rfl | rfl
      · rw [is.call nb hd] at first
        obtain ⟨t, ap, h'⟩ := back_rel (be := be) h room first (.inr (.inl rfl))
        exact .after ap (congrArg (fun p => [p]) (givenBack_pays back n c.inbox).symm) rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact next))
      · rw [is.account nb hd] at first
        obtain ⟨t, ap, h'⟩ := back_rel (be := be) h room first (.inr (.inr rfl))
        exact .after ap (congrArg (fun p => [p]) (givenBack_pays back n c.inbox).symm) rfl (go t idle h' (by rw [h'.inbox, succ_word room, ← h.inbox]; exact next))
    | create _ k vk fl cm acc' floored there number l idle some_ plain known home at_ old new put hf =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨a, t, ex, ap, h'⟩ := create_refines nb bc h some_ plain known home at_ old new put hf hx
      exact .after ap (by rw [ex]; rfl) rfl (go t idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))
    | register _ vk reg' idle some_ put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨t, ap, h'⟩ := register_refines (be := be) (cfg := cfg) nb h some_ put
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))
    | draw _ n idle amount has held_ =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨t, ap, h'⟩ := draw_refines (be := be) (cfg := cfg) h amount has held_
      exact .after ap (congrArg (fun p => [p]) (Crossing.pays_of (x := ⟨settlerName, n, kValue, Dg.zero⟩) (show kValue &&& 0xff#64 ≠ kToken by decide)).symm) rfl (go t idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))
    | mint _ k reg' idle some_ hashed put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨t, ap, h'⟩ := mint_refines (be := be) (cfg := cfg) nb h some_ put
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))
    | bridge _ mint reg' kind idle token low hashed put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ h nd => ?_, fun _ _ _ _ _ _ h _ => absurd idle h.busy⟩
      obtain ⟨t, ap, h'⟩ := bridge_refines (be := be) (cfg := cfg) nb h hashed put
      exact .after ap rfl rfl (go t idle h' (by rw [h'.inbox, ← h.inbox]; exact nd))

/-- What a proof of the book from the root `pre` to `post`, for the instance `inst`, leaves: `x`. -/
def BookStep (H : Comp) (Q : Asked) (pre inst post : Dg) (x : Left) : Prop :=
  ∃ (k : Nat) (c : Cx), c.op = 0#64 ∧ c.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks c) ∧ ChainIn H Q Dg.zero (topBlocks H c) ∧
    chain H (topBlocks H c) = pre ∧ Run H Q k c x post

/-- The counters under a root are the state's. -/
theorem rel_of_root (nb : ¬ Broken H Q) {c : Cx} {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (h₁ : ChainIn H Q Dg.zero (accBlocks c)) (h₂ : ChainIn H Q Dg.zero (topBlocks H c)) (e : chain H (topBlocks H c) = rootOf H s) : Rel H Q c s := by
  have e' : chain H (topBlocks H c) = chain H [nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [e]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have t := chain_eq nb h₂ ri.2 e'
  simp only [topBlocks, header, commit, nar_wide, List.cons.injEq, Dg.mk.injEq, and_true] at t
  obtain ⟨ta, tr, tv, ts, tb⟩ := t
  have u := chain_eq nb h₁ ri.1 ta
  simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at u
  obtain ⟨ua, ud, uf, ui⟩ := u
  obtain ⟨v, hv, ev⟩ := g.vault
  have vv : c.vault = w64 v := by rw [tv, ev]; exact ofInt_nat v
  have hf := lt_lim' g.fees
  exact ⟨g, w, ua, ud, tr, ⟨by rw [ev, vv, lim_word hv], by rw [vv, lim_word hv]; exact hv⟩, by rw [uf, w64_toNat hf], by rw [ui, w64_toNat g.inbox],
    by rw [ts, w64_toNat g.slot], tb.symm⟩
where
  lt_lim' {n : Nat} (h : n < lim) : n < 2 ^ 64 := by rw [lim_eq] at h; omega

/-- **A step of the book is a batch of the kernel.** -/
theorem step_refines [Nonempty P] (bc : BookCfg H Q cfg) {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst) (h : BookStep H Q pre inst post x)
    (held : ∀ y ∈ x.claims, Held H Q be inst y) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre)
    (nd : NextDeposits H Q cfg s.inbox x.deposits) :
    Broken H Q ∨ ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ acts.length = x.acts ∧ acts.flatMap exitsOf = x.exits.map fun e => e.pays H := by
  by_cases nb : Broken H Q
  · exact .inl nb
  · obtain ⟨k, c, op, ci, h₁, h₂, ep, run⟩ := h
    have rel := rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)
    exact .inr ((run_refines nb bc sigs run ci held).1 s op rel nd)

/-! ## The state entry -/

def zeroAc : Ac := ⟨Dg.zero, Dg.zero, Dg.zero, 0#64⟩

theorem book_noLook : solanaSquaredStepBook.srcs.all (fun s => s.ops.all PanZk.Zkvm.SemBookLookFree.sopNoLook) = true := by decide +kernel

theorem solanaSquaredStepBook_anchors_ok : checkBookAnchors solanaSquaredStepBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

-- As in `upgrade_region`.
attribute [local irreducible] upgradeProg registerProg in
/-- Every region of the book meets its contract. -/
theorem solanaSquaredStepBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ solanaSquaredStepBook.srcs, RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) src := by
  intro src m
  simp only [solanaSquaredStepBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry_region hs
  · exact climb_region hs
  · exact sig_region hs
  · exact halt_region hs
  · exact tick_region
  · exact deposit_region hs
  · exact begin_region hs
  · exact write_region hs
  · exact leg_region hs
  · exact exit_region hs
  · exact finish_region hs
  · exact upgrade_region hs
  · exact credit_region hs
  · exact arrive_region hs
  · exact create_region hs
  · exact register_region hs
  · exact call_region hs
  · exact bounce_region hs
  · exact tokens_region hs
  · exact bring_region hs
  · exact send_region hs
  · exact draw_region hs
  · exact tree_region
  · exact nest_region hs
  · exact lone_region hs

/-- The blocks a run's return names, as the public outputs. -/
theorem entry_step {mem : Heap} {pre inst : Dg} {ret : Word} (h : Entry H Q mem pre inst ret) :
    ∃ x : Left, BookStep H Q pre inst (recAt mem (mem ret).1) x ∧ zeroAc.In H Q x ∧
      (List.range 13).map (spineWord mem (mem ret).2) = (zeroAc.after H x).words := by
  obtain ⟨k, c, op, ci, h₁, h₂, ep, x, r, run, hin, hr, hw⟩ := h
  exact ⟨x, ⟨k, c, op, ci, h₁, h₂, ep, by rw [hr]; exact run⟩, hin, hw⟩

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a step. -/
theorem solanaSquaredStepBook_semantics {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem solanaSquaredStepBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    ∃ x : Left, BookStep H Q (dgAt rec.carry 0) (dgAt rec.carry 4) (recAt mem (mem rec.ret).1) x ∧ zeroAc.In H Q x ∧
      (List.range 13).map (spineWord mem (mem rec.ret).2) = (zeroAc.after H x).words :=
  entry_step (prove_sembook_sound solanaSquaredStepBook 0 solanaSquaredStepBook_anchors_ok sponge (stepContracts H Q)
    (solanaSquaredStepBook_regions hs) mem rec sem entry ok)

/-- **What an accepted proof of the step book says.** Lanes satisfying their circuits, the state entry satisfied on region `0`
with status `0`, and the link facts (as in `SemVmTabBatch.tab_batch_sound`): then `settled_root` is a step of the book from
`pre_root` for the instance the four argument words name, and the thirteen outputs are the number of its actions and the
digests of what it left. -/
theorem solanaSquaredStepBook_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ solanaSquaredStepBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit stepAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord stepAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts stepAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    ∃ x : Left, BookStep H Q (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs stepAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0) x ∧
      zeroAc.In H Q x ∧ (stateEntryOuts stepAbi obl).map we = (zeroAc.after H x).words := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract solanaSquaredStepBook stepAbi 0 obl solanaSquaredStepBook_anchors_ok sponge
    (stepContracts H Q) (solanaSquaredStepBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨x, st, hin, hw⟩ := entry_step hC
  refine ⟨x, ?_, hin, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact st
  · rw [← hw]
    simp only [stateEntryOuts, stepAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-! ## A run without claims -/

theorem dg_of_words {x y : Dg} (h : x.words = y.words) : x = y := by
  simp only [Dg.words, List.cons.injEq, and_true] at h
  exact Dg.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The outputs name the digests. -/
theorem outs_eq {x : Left} {n : Word} {a b c : Dg} (h : (zeroAc.after H x).words = n :: (a.words ++ (b.words ++ c.words))) :
    w64 x.acts = n ∧ chain H x.claims = a ∧ chain H (inBlocks x.deposits) = b ∧ chain H (outBlocks x.exits) = c := by
  simp only [Ac.words, List.cons.injEq] at h
  obtain ⟨h₀, h⟩ := h
  obtain ⟨h₁, h⟩ := List.append_inj h rfl
  obtain ⟨h₂, h₃⟩ := List.append_inj h rfl
  refine ⟨?_, dg_of_words h₁, dg_of_words h₂, dg_of_words h₃⟩
  rw [← h₀]; simp [Ac.after, zeroAc]

theorem blocks_inj {tag : Word} : ∀ {l m : List Crossing}, l.flatMap (Crossing.blocks tag) = m.flatMap (Crossing.blocks tag) → l = m
  | [], [], _ => rfl
  | [], y :: m, h => by simp [Crossing.blocks] at h
  | x :: l, [], h => by simp [Crossing.blocks] at h
  | ⟨a, n, k, d⟩ :: l, ⟨a', n', k', d'⟩ :: m, h => by
    simp only [List.flatMap_cons, Crossing.blocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, h⟩ := h
    rw [blocks_inj h]

theorem inBlocks_inj {l m : List Crossing} (h : inBlocks l = inBlocks m) : l = m := blocks_inj h

theorem outBlocks_inj {l m : List Crossing} (h : outBlocks l = outBlocks m) : l = m := blocks_inj h

/-! ### The claims, discharged

A `Discharge` is the statement of one claim, whole, with what shows it to the kernel's verifiers: the proof of a leg under
its account's key, of whatever kind; the present key's consent to an upgrade; that a key refines a floor; or the evidence of
the Solana accounts a transaction wrote. Its receiver recomputes the claim's digest from the statement and checks the proof. -/

inductive Discharge (P : Type) where
  | leg (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word) (p : P)
  | consent (vk key next : Dg) (n : Word) (p : P)
  | floor (f vk : Dg) (p : P)
  | evidence (tx : Dg) (slot fee : Word) (items : List EvItem) (e : Evidence P)
  | stuck (root k s : Dg) (n kind : Word) (p : P)

def Discharge.blocks (H : Comp) (inst : Dg) : Discharge P → List Dg
  | .leg tx key com d0 a d1 before vk nonce slot _ => legOf tx key com d0 a d1 before vk inst nonce slot
  | .consent vk key next n _ => consentOf vk (chain H (handoverOf key next n))
  | .floor f vk _ => floorOf f vk
  | .evidence tx slot fee items _ => evBlocks H tx slot fee items
  | .stuck root k s n kind _ => stuckOf root k s n kind

/-- The claim it discharges. -/
def Discharge.claim (H : Comp) (inst : Dg) (d : Discharge P) : Dg := chain H (d.blocks H inst)

/-- A Solana account or a mint the book keeps. -/
def goodSol : Account → Bool
  | .svm l none x => decide (l < lim) && decide (x = wide (nar x))
  | .svm l (some (a, n)) x => decide (l < lim) && decide (a ≠ native) && decide (n < lim) && decide (x = wide (nar x))
  | .mint l a n x => decide (l < lim) && decide (a ≠ native) && decide (n < lim) && decide (x = wide (nar x))
  | .vk _ => false

theorem goodSol_good {a : Account} (h : goodSol a = true) : GoodAcc a := by
  cases a with
  | svm l t x =>
    cases t with
    | none =>
      simp only [goodSol, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .svm _ _ h.1 h.2
    | some t =>
      obtain ⟨a, n⟩ := t
      simp only [goodSol, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .token _ _ _ _ h.1.1.1 h.1.1.2 h.1.2 h.2
  | mint l a n x =>
    simp only [goodSol, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .mint _ _ _ _ h.1.1.1 h.1.1.2 h.1.2 h.2
  | vk => cases h

def EvItem.good : EvItem → Bool
  | .write _ o n => goodSol n && (o.map goodSol).getD true
  | _ => true

/-- `OrderedAs`, decided. -/
def orderedAs (l : List EvItem) : Evidence P → Bool
  | .ordered _ => l.any fun | .posted => true | _ => false
  | _ => !l.any fun | .posted => true | _ => false

theorem orderedAs_ok {l : List EvItem} {e : Evidence P} (h : orderedAs l e = true) : OrderedAs l e := by
  have is : (l.any fun | .posted => true | _ => false) = true ↔ EvItem.posted ∈ l := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, m, t⟩; cases x <;> first | exact m | cases t
    · exact fun m => ⟨_, m, rfl⟩
  unfold OrderedAs
  cases e <;> simp only [orderedAs, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, is] at h <;> simp [h]

/-- **What the receiver of a claim checks**, given the kernel's verifiers. -/
def Discharge.ok (be : Backend P) : Discharge P → Bool
  | .leg tx key com d0 a d1 before vk nonce slot p => be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p
  | .consent vk key next n p => be.handover (wide vk) (wide (chain H (handoverOf key next n))) (wide key) n.toNat (wide next) p
  | .floor f vk p => be.floor (wide f) (wide vk) p
  | .evidence tx slot fee items e =>
    decide ((items.filterMap EvItem.write?).map (·.1)).Nodup && items.all EvItem.good && orderedAs items e && evidenceOk be (stOf tx slot fee items) e
  | .stuck root k s n kind p => be.stuck (wide root) (entryOf k s n kind) p

/-- The blocks it hashed doing so. -/
def EvItem.Hashed (H : Comp) (Q : Asked) (tx : Dg) : EvItem → Prop
  | .write k old new => ChainIn H Q Dg.zero [leafOf H k old, leafOf H k (some new)] ∧ ChainIn H Q Dg.zero (enc (wide k) new) ∧
      ∀ a, old = some a → ChainIn H Q Dg.zero (enc (wide k) a)
  | .call key com d0 a d1 => ChainIn H Q Dg.zero (callOf tx key com d0 a d1)
  | .exit _ | .sent _ _ | .posted => True

structure Discharge.Hashed (H : Comp) (Q : Asked) (inst : Dg) (d : Discharge P) : Prop where
  claim : ChainIn H Q Dg.zero (d.blocks H inst)
  handover : ∀ vk key next n p, d = .consent vk key next n p → ChainIn H Q Dg.zero (handoverOf key next n)
  items : ∀ tx slot fee items e, d = .evidence tx slot fee items e → ∀ x ∈ items, x.Hashed H Q tx

theorem Discharge.held {inst : Dg} {d : Discharge P} (ok : d.ok (H := H) be = true) (hq : d.Hashed H Q inst) :
    Held H Q be inst (d.claim H inst) := by
  refine ⟨d.blocks H inst, ?_, hq.claim, rfl⟩
  cases d with
  | leg tx key com d0 a d1 before vk nonce slot p => exact .leg _ _ _ _ _ _ _ _ _ _ p ok
  | consent vk key next n p => exact .consent _ _ _ _ p (hq.handover _ _ _ _ _ rfl) ok
  | floor f vk p => exact .floor _ _ p ok
  | stuck root k s n kind p => exact .stuck _ _ _ _ _ p ok
  | evidence tx slot fee items e =>
    simp only [Discharge.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine .evidence tx slot fee items e ok.1.1.1 (fun x m => ?_) (orderedAs_ok ok.1.2) ok.2
    have g := List.all_eq_true.1 ok.1.1.2 x m
    have q := hq.items _ _ _ _ _ rfl x m
    cases x with
    | write k old new =>
      simp only [EvItem.good, Bool.and_eq_true] at g
      refine ⟨q.1, goodSol_good g.1, q.2.1, fun a ea => ⟨?_, q.2.2 a ea⟩⟩
      subst ea; exact goodSol_good g.2
    | call => exact q
    | exit | sent | posted => trivial

/-- **What a receiver gets of a batch with claims.** It holds the state's root, the deposits `ds` it made, the exits `es` it is
asked to pay and a bundle of discharges, each of which it checked. It compares three digests with the proof's outputs, one of
them that of the bundle's claims in order. Then some `n` actions of the kernel, under the same verifiers, take the state under
`pre` to one under `post`, taking in `ds` and paying `es`, each in lamports or in the tokens that came for nobody here (`Crossing.pays`). No claim can be left out: the digests would differ. -/
theorem settles_with_claims [Nonempty P] (bc : BookCfg H Q cfg) {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst)
    (h : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x) {n : Word} {bundle : List (Discharge P)} {ds es : List Crossing}
    (ok : bundle.all (Discharge.ok (H := H) be) = true) (hb : ∀ d ∈ bundle, d.Hashed H Q inst)
    (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst)))
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (outs : (zeroAc.after H x).words = n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++
      ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ (x.claims = bundle.map (Discharge.claim H inst) ∧
      ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
        rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨o₀, o₁, o₂, o₃⟩ := outs_eq outs
  have c0 : x.claims = bundle.map (Discharge.claim H inst) := chain_eq nb hin.claims hc o₁
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd o₂)
  have e0 := outBlocks_inj (chain_eq nb hin.exits he o₃)
  have held : ∀ y ∈ x.claims, Held H Q be inst y := by
    intro y m
    rw [c0] at m
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 m
    exact Discharge.held (List.all_eq_true.1 ok d hd') (hb d hd')
  refine (step_refines bc sigs h held g w ri e (by rw [d0]; exact nd)).imp id ?_
  rintro ⟨acts, s', run, g', w', r', e', len, ex⟩
  exact ⟨c0, acts, s', run, g', w', r', e', by rw [len]; exact o₀, by rw [ex, e0]⟩

/-- **What a verifier that looks at no action gets**: `settles_with_claims` of a proof whose claims digest is zero, with nothing to
discharge. The cost of the check does not depend on `n`. -/
theorem settles [Nonempty P] (bc : BookCfg H Q cfg) {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst) (h : BookStep H Q pre inst post x)
    (hin : zeroAc.In H Q x) {n : Word} {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (outs : (zeroAc.after H x).words = n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H :=
  (settles_with_claims (bundle := []) bc sigs h hin rfl (fun _ m => by cases m) trivial hd he outs g w ri e nd).imp id (·.2)

theorem applyAll_append {s m n : L2State} : ∀ {l l' : List (Action P)}, applyAll cfg be s l = some m → applyAll cfg be m l' = some n →
    applyAll cfg be s (l ++ l') = some n := by
  intro l
  induction l generalizing s with
  | nil => intro l' h h'; obtain rfl := Option.some.inj h; exact h'
  | cons a l ih =>
    intro l' h h'
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i t e
      simp only [List.cons_append, applyAll, e]
      exact ih h h'

/-- What a receiver compares of one batch: a run of the book from `pre` to `post` with no claims, whose outputs name `n`
actions, the deposits `ds` and the exits `es`. -/
structure Checked (H : Comp) (Q : Asked) (inst pre post : Dg) (n : Word) (ds es : List Crossing) : Prop where
  run : ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧
    (zeroAc.after H x).words = n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))
  deposits : ChainIn H Q Dg.zero (inBlocks ds)
  exits : ChainIn H Q Dg.zero (outBlocks es)

/-- **What the receiver of a fold gets** (`SolanaSquaredFold.foldProg`): two such runs of one instance, the second from where the
first ends, are one batch of the kernel from the first root to the last, whose exits are both batches'. `second`: the
deposits said of the second batch are the next ones at the state between them. -/
theorem settles_two [Nonempty P] (bc : BookCfg H Q cfg) {inst pre mid post : Dg} (sigs : TakesSigs H Q be inst) {n₁ n₂ : Word} {ds₁ ds₂ es₁ es₂ : List Crossing}
    (one : Checked H Q inst pre mid n₁ ds₁ es₁) (two : Checked H Q inst mid post n₂ ds₂ es₂) {s : L2State} (g : Good s) (w : StateIn H Q s)
    (ri : RootIn H Q s) (e : rootOf H s = pre) (first : NextDeposits H Q cfg s.inbox ds₁)
    (second : ∀ m, rootOf H m = mid → NextDeposits H Q cfg m.inbox ds₂) :
    Broken H Q ∨ ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ rootOf H s' = post ∧
      w64 acts.length = n₁ + n₂ ∧ acts.flatMap exitsOf = (es₁ ++ es₂).map fun e => e.pays H := by
  obtain ⟨x, hx, inx, ox⟩ := one.run
  obtain ⟨y, hy, iny, oy⟩ := two.run
  rcases settles bc sigs hx inx one.deposits one.exits ox g w ri e first with b | ⟨as, m, run, gm, wm, rm, em, len, ex⟩
  · exact .inl b
  rcases settles bc sigs hy iny two.deposits two.exits oy gm wm rm em (second m em) with b | ⟨bs, s', run', g', _, _, e', len', ex'⟩
  · exact .inl b
  refine .inr ⟨as ++ bs, s', applyAll_append run run', g', e', ?_, by rw [List.flatMap_append, ex, ex', List.map_append]⟩
  rw [List.length_append, w64, BitVec.ofNat_add]
  exact congr (congrArg _ len) len'

/-! ## Recursion -/

section Recursion
variable [Nonempty P]
open PanZk.Zkvm.FixedPointSemVmVerifier

/-- A header whose words are the ones its root reads. -/
structure HeaderIn (H : Comp) (Q : Asked) (h : Header) : Prop where
  accounts : Narrow h.accountTreeRoot
  registry : Narrow h.vkRegistryRoot
  vault : ∃ v : Nat, v < lim ∧ h.l1BridgeVaultBalances = [(native, (v : Int))]
  slot : h.slot < 2 ^ 64
  bond : h.dreggBondPool < 2 ^ 64
  within : ChainIn H Q Dg.zero [nar h.accountTreeRoot, nar h.vkRegistryRoot, ⟨vaultW h.l1BridgeVaultBalances, w64 h.slot, w64 h.dreggBondPool, 0#64⟩]

/-- A leaf of the recursion: a proof of the book between the two headers, whose claims hold and whose deposits are L1's
next. -/
def BookLeaf (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst : Dg) (x : Header × Header) (y : Left) : Prop :=
  HeaderIn H Q x.2 ∧ BookStep H Q (headerRoot H x.1) inst (headerRoot H x.2) y ∧ (∀ z ∈ y.claims, Held H Q be inst z) ∧
    ∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox y.deposits

theorem header_of_root (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (ri : RootIn H Q s) {h : Header} (hh : HeaderIn H Q h)
    (e : rootOf H s = headerRoot H h) : header (commit H) s = h := by
  have ri2 : ChainIn H Q Dg.zero [nar (header (commit H) s).accountTreeRoot, nar (header (commit H) s).vkRegistryRoot,
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    have := ri.2
    simpa only [header, commit, nar_wide] using this
  have t := chain_eq nb ri2 hh.within e
  simp only [List.cons.injEq, Dg.mk.injEq, and_true] at t
  obtain ⟨ta, tr, tv, ts, tb⟩ := t
  obtain ⟨v, hv, ev⟩ := g.vault
  obtain ⟨v', hv', ev'⟩ := hh.vault
  have vv : v = v' := by
    rw [ev, ev'] at tv
    have : w64 v = w64 v' := by rw [← ofInt_nat, ← ofInt_nat]; exact tv
    rw [← lim_word hv, this, lim_word hv']
  obtain ⟨a, r, b, d, sl⟩ := h
  simp only at ta tr ts tb ev'
  have h1 : (header (commit H) s).accountTreeRoot = a := nar_inj (by simp only [header, commit]; exact narrow_wide _) hh.accounts ta
  have h2 : (header (commit H) s).vkRegistryRoot = r := nar_inj (by simp only [header, commit]; exact narrow_wide _) hh.registry tr
  have h3 : s.slot = sl := w64_inj g.slot hh.slot ts
  have h4 : s.bondPool = d := w64_inj g.bond hh.bond tb
  have h5 : s.vault = b := by rw [ev, ev', vv]
  rw [← h1, ← h2, ← h3, ← h4, ← h5]; rfl

/-- One leaf is a run of the kernel, from any state the book keeps under its first header. -/
theorem leaf_runs (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) {x : Header × Header} {y : Left}
    (leaf : BookLeaf H Q cfg be inst x y) {s : L2State} (hs : Kept H Q s) (e : header (commit H) s = x.1) :
    ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Kept H Q s' ∧ header (commit H) s' = x.2 ∧ acts.length = y.acts := by
  obtain ⟨hh, st, held, nd⟩ := leaf
  obtain ⟨acts, s', run, g', w', r', e', len, _⟩ :=
    (step_refines bc sigs st held hs.good hs.within hs.root (by rw [← e]; rfl) (nd s e)).resolve_left nb
  exact ⟨acts, s', run, ⟨g', w', r'⟩, header_of_root nb g' r' hh e', len⟩

/-- **A chain of leaves is one run of the kernel**, from a state of the book under the first header. -/
theorem chain_runs (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) :
    ∀ {xs : List (Header × Header)} {h h' : Header}, ChainTransitions xs h h' → (∀ x ∈ xs, ∃ y, BookLeaf H Q cfg be inst x y) →
      ∀ {s : L2State}, Kept H Q s → header (commit H) s = h →
        ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Kept H Q s' ∧ header (commit H) s' = h' := by
  intro xs h h' ch
  induction ch with
  | single a b =>
    intro all s hs e
    obtain ⟨y, hy⟩ := all _ List.mem_cons_self
    obtain ⟨acts, s', run, k', e', _⟩ := leaf_runs nb bc sigs hy hs e
    exact ⟨acts, s', run, k', e'⟩
  | @cons a b c rest _ ih =>
    intro all s hs e
    obtain ⟨y, hy⟩ := all _ List.mem_cons_self
    obtain ⟨acts, s', run, k', e', _⟩ := leaf_runs nb bc sigs hy hs e
    obtain ⟨acts', s'', run', k'', e''⟩ := ih (fun x m => all x (List.mem_cons_of_mem _ m)) k' e'
    exact ⟨acts ++ acts', s'', applyAll_append run run', k'', e''⟩

/-- **A chain of leaves of one action each is a claim**: the kernel's own run, action by action, with the leaves' headers, through
states the book keeps. -/
theorem chain_claim (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) :
    ∀ {xs : List (Header × Header)} {h h' : Header}, ChainTransitions xs h h' → (∀ x ∈ xs, ∃ y, BookLeaf H Q cfg be inst x y ∧ y.acts = 1) →
      ∀ {s : L2State}, Kept H Q s → header (commit H) s = h →
        ∃ (steps : List (Action P × Header)) (s' : L2State), Runs (commit H) cfg be s steps ∧ (∀ m ∈ states cfg be s steps, Kept H Q m) ∧
          steps.map (·.2) = xs.map (·.2) ∧ applyAll cfg be s (steps.map (·.1)) = some s' ∧ header (commit H) s' = h' := by
  have one : ∀ {x : Header × Header}, (∃ y, BookLeaf H Q cfg be inst x y ∧ y.acts = 1) → ∀ {s : L2State}, Kept H Q s → header (commit H) s = x.1 →
      ∃ a s', apply cfg be s a = some s' ∧ Kept H Q s' ∧ header (commit H) s' = x.2 := by
    rintro x ⟨y, hy, n⟩ s hs e
    obtain ⟨acts, s', run, k', e', len⟩ := leaf_runs nb bc sigs hy hs e
    rw [n] at len
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 len
    simp only [applyAll] at run
    split at run
    · cases run
    · rename_i m ap
      obtain rfl := Option.some.inj run
      exact ⟨a, m, ap, k', e'⟩
  intro xs h h' ch
  induction ch with
  | single a b =>
    intro all s hs e
    obtain ⟨act, s', ap, k', e'⟩ := one (all _ List.mem_cons_self) hs e
    refine ⟨[(act, b)], s', ⟨s', ap, e', trivial⟩, fun m hm => ?_, rfl, by simp only [List.map_cons, List.map_nil, applyAll, ap], e'⟩
    simp only [states, ap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hs
    · exact k'
  | @cons a b c rest _ ih =>
    intro all s hs e
    obtain ⟨act, s', ap, k', e'⟩ := one (all _ List.mem_cons_self) hs e
    obtain ⟨steps, s'', run, kept, hd, run', e''⟩ := ih (fun x m => all x (List.mem_cons_of_mem _ m)) k' e'
    refine ⟨(act, b) :: steps, s'', ⟨s', ap, e', run⟩, fun m hm => ?_, by simp only [List.map_cons, hd],
      by simp only [List.map_cons, applyAll, ap]; exact run', e''⟩
    simp only [states, ap] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hs
    · exact kept m hm

/-- **The batch a verified recursion over the step book proves is never refuted.** Take a recursion node the fixed-point
verifier accepts, from a state of the book under its first header, whose leaves are proofs of the book of one action each.
Then `AllLeavesSound`, and from that state there is a claim with the node's headers that is the kernel's run, which reaches a
state under the last header, and which the court does not refute at any step by any opened state the book keeps. Or among
the blocks `Q` compressed, those of the opened states included, two different ones have one digest, or one has the zero digest. -/
theorem book_claim_unrefuted {Vk : Type} [DecidableEq Vk] (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) {selfVk : Vk} {out : Nat}
    {u : UniformPlanConfig} {cl : FixedPointPublicClaim Vk Header} {cs : List (FixedPointTree Vk Header)}
    (verified : FixedPointTree.TreeVerified (.recFold selfVk out u cl cs))
    (leaves : ∀ x ∈ (FixedPointTree.recFold selfVk out u cl cs).leafTransitions, ∃ y, BookLeaf H Q cfg be inst x y ∧ y.acts = 1)
    {s : L2State} (hs : Kept H Q s) (e : header (commit H) s = cl.preState) :
    Broken H Q ∨ FixedPointTree.AllLeavesSound cl.leafVk cl.budget (.recFold selfVk out u cl cs) ∧
      ∃ (c : Claim P) (s' : L2State), c.start = cl.preState ∧ Runs (commit H) cfg be s c.steps ∧
        c.steps.map (·.2) = (FixedPointTree.recFold selfVk out u cl cs).leafTransitions.map (·.2) ∧
        applyAll cfg be s (c.steps.map (·.1)) = some s' ∧ header (commit H) s' = cl.postState ∧
        ∀ i t, Kept H Q t → refutes (commit H) cfg be c.start c.steps i t = false := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨all, chain⟩ := fixed_point_semvm_verifier_sound verified
  obtain ⟨steps, s', run, kept, hd, run', e'⟩ := chain_claim nb bc sigs chain leaves hs e
  exact .inr ⟨all, ⟨cl.preState, steps⟩, s', rfl, run, hd, run', e', fun i t ht =>
    by rw [← e]; exact (book_court_never_slashes_honest run kept i ht).resolve_left nb⟩

end Recursion

/-! ## The hypotheses are met

A configuration and verifiers the theorems apply to: `names` reads a transaction's accounts off the blocks that were hashed,
and a leg and a change of key are accepted on a signature `SigOk`. -/

open Classical in
/-- The accounts named by a digest made of blocks in `Q`. -/
noncomputable def namesIn (H : Comp) (Q : Asked) (d : Digest) : Option (List Key) :=
  if h : ∃ l : Dg × List Dg, ChainIn H Q Dg.zero (l.1 :: l.2) ∧ d = wide (chain H (l.1 :: l.2)) then some (h.choose.2.map wide) else none

open Classical in
/-- The salt of the transaction with a digest made of blocks in `Q`. -/
noncomputable def saltIn (H : Comp) (Q : Asked) (d : Digest) : Option Digest :=
  if h : ∃ l : Dg × Dg × List Dg, Q l.1 l.2.1 ∧ ChainIn H Q Dg.zero (H l.1 l.2.1 :: l.2.2) ∧ d = wide (chain H (H l.1 l.2.1 :: l.2.2)) then
    some (wide h.choose.1) else none

theorem saltIn_eq (nb : ¬ Broken H Q) {s pay : Dg} {ks : List Dg} (hs : Q s pay) (hq : ChainIn H Q Dg.zero (H s pay :: ks)) :
    saltIn H Q (wide (chain H (H s pay :: ks))) = some (wide s) := by
  have h : ∃ l : Dg × Dg × List Dg, Q l.1 l.2.1 ∧ ChainIn H Q Dg.zero (H l.1 l.2.1 :: l.2.2) ∧
      wide (chain H (H s pay :: ks)) = wide (chain H (H l.1 l.2.1 :: l.2.2)) := ⟨(s, pay, ks), hs, hq, rfl⟩
  have e := chain_eq nb hq h.choose_spec.2.1 (wide_inj h.choose_spec.2.2)
  unfold saltIn
  rw [dif_pos h, ← (block_inj nb hs h.choose_spec.1 (List.cons.inj e).1).1]

noncomputable def bookCfg (H : Comp) (Q : Asked) (deposits : List Deposit) : Config where
  bridged a := a == native || fromL1 a
  aside := fromL1
  room v a n := match v with | .vk v => roomW (portW v.port) a (w64 n) | _ => false
  assetOf k := (mintOf H (nar k)).a
  deposits := deposits
  empty := wide emptyData
  place := slot
  names := namesIn H Q
  salt := saltIn H Q
  handoverTx k n vk := wide (chain H (handoverOf (nar k) (nar vk) (w64 n)))
  home vk floor cm n := wide (chain H (homeOf floor.isSome (nar vk) ((floor.map nar).getD Dg.zero) (nar cm) (w64 n)))

theorem namesIn_eq (nb : ¬ Broken H Q) {salt : Dg} {ks : List Dg} (hq : ChainIn H Q Dg.zero (salt :: ks)) :
    namesIn H Q (wide (chain H (salt :: ks))) = some (ks.map wide) := by
  have h : ∃ l : Dg × List Dg, ChainIn H Q Dg.zero (l.1 :: l.2) ∧ wide (chain H (salt :: ks)) = wide (chain H (l.1 :: l.2)) := ⟨(salt, ks), hq, rfl⟩
  have e := chain_eq nb hq h.choose_spec.1 (wide_inj h.choose_spec.2)
  unfold namesIn
  rw [dif_pos h, ← (List.cons.inj e).2]

theorem bookCfg_ok (nb : ¬ Broken H Q) (ds : List Deposit) : BookCfg H Q (bookCfg H Q ds) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp only [bookCfg, w64_of], fun v _ _ h => (by cases v <;> first | rfl | cases h), fun k => by simp only [bookCfg, nar_wide], rfl, fun _ => rfl, fun k vk n => ?_, fun salt ks hq => namesIn_eq nb hq,
    fun floored vk fl cm n plain _ => by cases floored <;> simp [bookCfg, nar_wide, w64_of, plain],
    fun s pay ks hs hq => saltIn_eq nb hs hq⟩
  show wide (chain H (handoverOf (nar (wide k)) (nar (wide vk)) (w64 n.toNat))) = _
  rw [nar_wide, nar_wide, w64_of]

open Classical in
/-- Verifiers that accept a leg and a change of key on a one-time signature of its statement, and nothing else. A leg's signature is of the statement's slot or of a later one, the last that it
is good in (`GoodIn`). -/
noncomputable def sigBackend (H : Comp) (Q : Asked) (inst : Dg) : Backend (Sig × List Dg) where
  builtin _ _ := false
  bytecode _ _ := false
  leg vk st p := decide (∃ (tx key com : Dg) (d0 a d1 : Word) (before v : Dg) (nonce slot : Word), vk = wide v ∧
    st = legSt tx key com d0 a d1 before nonce slot ∧ nonce.toNat % 2 ^ keyDepth < legKeys ∧
      ∃ u : Word, slot.toNat ≤ u.toNat ∧ SigOk H Q v nonce.toNat (chain H (legOf tx key com d0 a d1 before v inst nonce u)) p.1 p.2)
  handover vk u key n next p := decide (∃ (v k x : Dg) (m : Word), vk = wide v ∧ key = wide k ∧ next = wide x ∧ n = m.toNat ∧
    u = wide (chain H (handoverOf k x m)) ∧ m.toNat % 2 ^ keyDepth < changeKeys ∧ SigOk H Q v m.toNat (chain H (changeOf H v k x m inst)) p.1 p.2)
  floor _ _ _ := false

theorem sigBackend_ok (inst : Dg) : TakesSigs H Q (sigBackend H Q inst) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path few still h := ⟨(ps, path), by
    classical
    exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, few, u, still, h⟩⟩
  change vk key next n ps path few _ h := ⟨(ps, path), by
    classical
    exact decide_eq_true ⟨vk, key, next, n, rfl, rfl, rfl, rfl, rfl, few, h⟩⟩

/-! ## What the book refuses

At the regions themselves: for every heap, every advice and every reply consistent with them, the lane does not end with
status `0`. -/

theorem refused {sponge : SpongeRel} {src : SemSrc} {k : Nat} (three : 3 ≤ k ∧ k < 3 + items) (ek : src.regionId = k) (en : src.ncarry = ncarry)
    (h : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) src) (cs : List Word) (hc : cs.length = ncarry)
    (no : ∀ x r, ¬ Run H Q k (Cx.of cs) x r) (mem : Heap) (a0 a1 fuel : Word) (rs : List Reply)
    (log : ∀ qr ∈ (evalSrc src a0 a1 fuel cs rs).log, EnvLogOk mem sponge (ContractCallOk (stepContracts H Q) mem) qr) :
    (evalSrc src a0 a1 fuel cs rs).status ≠ 0#64 := by
  intro z
  have := h mem a0 a1 fuel cs rs (hc.trans en.symm) z log
  rw [ek] at this
  obtain ⟨x, r, run, _⟩ := item_of_call three.1 three.2 this
  exact no x r run

/-- **An execution that moved one lamport out of nowhere does not end**, whatever fee it names. -/
#tooth tooth_unbalanced_execution_refused : ∀ {sponge : SpongeRel}, IsComp H Q sponge → ∀ (cs : List Word), cs.length = ncarry →
    (Cx.of cs).fn = 1#64 → ∀ (mem : Heap) (a0 a1 fuel : Word) (rs : List Reply),
    (∀ qr ∈ (evalSrc finishSrc a0 a1 fuel cs rs).log, EnvLogOk mem sponge (ContractCallOk (stepContracts H Q) mem) qr) →
      (evalSrc finishSrc a0 a1 fuel cs rs).status ≠ 0#64 := by
  intro sponge hs cs hc h1
  refine refused (k := 10) (by decide) rfl rfl (finish_region hs) cs hc fun x r run => ?_
  cases run with
  | more step _ =>
    cases step with
    | finish _ fee _ _ _ _ amount native =>
      rw [h1] at native
      have := lt_lim amount
      have t := congrArg BitVec.toNat native
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at t
      omega

/-- **Nothing leaves an empty vault**: from a vault of nothing the exit region ends only on an exit of nothing, which leaves
the flow as it was. -/
#tooth tooth_exit_beyond_the_vault : ∀ {c c' : Cx} {x : Left}, c.vault = 0#64 → Step H Q 9 c x c' →
    ∃ e, x.exits = [e] ∧ e.n = 0#64 ∧ c'.vault = 0#64 ∧ c'.fn = c.fn := by
  intro c c' x h0 step
  cases step with
  | exit _ e rest opened amount small held told own _ hp owes he =>
    rw [h0] at held
    have a₁ := lt_lim amount; have a₂ := lt_lim held
    have : e.n = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub] at a₂
      simp only [BitVec.toNat_zero] at a₂ ⊢; omega
    exact ⟨e, rfl, this, by simp [h0, this], by simp [this]⟩

/-- **A port does not go below zero**: with ten lamports in it, no leg takes eleven. -/
#tooth tooth_port_overdrawn : ∀ (a d1 : Word) (q : Dg), ¬ PortAdd ⟨1#64, 10#64, 0#64, 0#64⟩ (-11#64) a d1 q := by
  rintro a d1 q ⟨_, e, h, _⟩
  rw [e] at h
  exact absurd h (by decide)

/-- **No mint of lamports**: a write whose record is a mint of asset `0`. -/
#tooth tooth_mint_of_the_bridged_asset : ∀ (l n : Word), ¬ WriteOk ⟨3#64, l, 0#64, n⟩ := by
  rintro l n ⟨_, _, h | h⟩
  · exact absurd h.1 (show ¬ (3#64 : Word) = 1#64 by decide)
  · exact h.2 rfl

/-- **An account is made at its own address, and over no other.** What `create` puts at `k` is an account under the key, the floor and the commitment that `k` is
of: whoever has the address of an account of theirs, and hashed it, finds no other's there. And where it puts it nothing was, or lamports alone of a wallet at
`k`, which the account then has. -/
#tooth tooth_an_account_at_anothers_address : ¬ Broken H Q → ∀ {c c' : Cx} {x : Left} {s : L2State}, Rel H Q c s → Step H Q 14 c x c' →
    ∃ (k vk fl cm pt old : Dg) (floored : Bool),
      Put H Q (slotOf k) old (chain H [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, pt]) c.acc c'.acc ∧
      (∀ floored' vk' fl' cm' n', ChainIn H Q Dg.zero (homeOf floored' vk' fl' cm' n') → chain H (homeOf floored' vk' fl' cm' n') = k →
        floored' = floored ∧ vk' = vk ∧ fl' = fl ∧ cm' = cm) ∧
      ((pt = Dg.zero ∧ get (wide k) s.accounts = none ∧ ∀ e ∈ s.accounts, slot e.1 ≠ slotOf k) ∨
        ∃ n : Nat, pt = ⟨1#64, w64 n, 0#64, 0#64⟩ ∧ get (wide k) s.accounts = some (.svm n none (wide emptyData))) := by
  intro nb c c' x s h step
  cases step with
  | create _ k vk fl cm acc' floored there number l idle some_ plain known home at_ old new put hf =>
    have ev := put_was nb h.within.ledger.tree h.acc (val_if rfl (by simp [solRec]) old) (val_of rfl (by simp) new) put
    refine ⟨k, vk, fl, cm, _, _, floored, put, fun floored' vk' fl' cm' n' q e => ?_, ?_⟩
    · have t := chain_eq nb q home (e.trans at_)
      simp only [homeOf, List.cons.injEq, Dg.mk.injEq, and_true] at t
      refine ⟨?_, t.1, t.2.1, t.2.2.1⟩
      have := t.2.2.2.1
      cases floored' <;> cases floored <;> first | rfl | exact absurd this (by decide)
    · cases there with
      | true =>
        simp only [ite_true] at ev ⊢
        obtain ⟨a, ga, ea⟩ := get_of_leaf nb old rfl h.good.ledger.keys h.within.ledger.records ev.symm
        obtain ⟨m, rfl, _, em⟩ := wallet_of_enc (good_get h.good.ledger ga) (by rw [nar_wide]; exact ea)
        exact .inr ⟨m, by rw [em], ga⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at ev ⊢
        have away := absent_of_leaf nb h.within.ledger.records ev.symm
        exact .inl ⟨trivial, get_none away, away⟩

/-- **A key or a mint is registered once, and none for lamports**: what `register` adds was not there, nor anything kept by what it is kept by. That is the whole key, whose first word
is not zero; or of a mint the id of its asset, which is not zero either, and then the mint's address is shown. -/
#tooth tooth_register_twice : ¬ Broken H Q → ∀ {c c' : Cx} {x : Left} {s : L2State}, Rel H Q c s → Step H Q 15 c x c' →
    ∃ y : Digest, ((∃ vk : Dg, y = wide vk ∧ vk.a ≠ native ∧ Enters H Q vk Dg.zero c.reg c'.reg) ∨
        (∃ k : Dg, y = mintReg (mintOf H k) ∧ (mintOf H k).a ≠ native ∧ Enters H Q (idKey (mintOf H k).a) (mintOf H k) c.reg c'.reg) ∨
        ∃ (mint : Dg) (kind : Word), y = bridgeReg (bridgeOf H mint kind) ∧ kind &&& 0xff#64 = kToken ∧ Enters H Q (l1Key (mintAsset H kind mint)) (bridgeOf H mint kind) c.reg c'.reg) ∧
      y ∉ s.registry ∧ ∀ z ∈ s.registry, regKey z ≠ regKey y := by
  intro nb c c' x s h step
  have apart : ∀ {y : Digest}, GoodSet (y :: s.registry) → ∀ z ∈ s.registry, regKey z ≠ regKey y := fun g z m e =>
    (List.pairwise_cons.1 g.slots).1 z m (by rw [regNum, regNum, e])
  cases step with
  | register _ vk reg' idle some_ put =>
    have fresh := put.key_put nb h.good.registry h.within.registry (fun e => some_ (by rw [e]; rfl)) h.reg
    exact ⟨_, .inl ⟨vk, rfl, some_, put⟩, fresh.1, apart fresh.2.1⟩
  | mint _ k reg' idle some_ hashed put =>
    have fresh := put.mint_put nb h.good.registry h.within.registry (fun e => some_ (by rw [e]; rfl)) h.reg
    exact ⟨_, .inr (.inl ⟨k, rfl, some_, put⟩), fresh.1, apart fresh.2.1⟩
  | bridge _ mint reg' kind idle token low hashed put =>
    have fresh := put.bridge_put nb h.good.registry h.within.registry (chain_ne_zero nb hashed (by simp [bridgeOfL])) h.reg
    exact ⟨_, .inr (.inr ⟨mint, kind, rfl, token, put⟩), fresh.1, apart fresh.2.1⟩

/-- **A mint nobody registered is not written**, nor one whose asset is another's, nor one of an asset of the layer above. -/
#tooth tooth_an_unregistered_mint : ¬ Broken H Q → ∀ {c c' : Cx} {x : Left} {s : L2State}, Rel H Q c s → Step H Q 7 c x c' →
    ∃ k old x' m', c'.nm = H c.nm k ∧ c'.ev = chainFrom H c.ev [⟨6#64, 0#64, 0#64, 0#64⟩, chain H [old, chain H (solRec k x' m')]] ∧
      (m'.a = 3#64 → m'.c = (mintOf H k).a ∧ fromL1 m'.c = false ∧ mintReg (mintOf H k) ∈ s.registry) := by
  intro nb c c' x s h step
  cases step with
  | write _ k x m x' m' acc' there fn' fa₁ fv₁ fa' fv' first kind gone ok lamports out in_ old new put hw ha hn minted he =>
    refine ⟨k, _, x', m', rfl, rfl, fun t => ?_⟩
    obtain ⟨⟨a, own⟩, known⟩ := minted t
    exact ⟨a, own, known.mint_mem nb h.good.registry h.within.registry (chain_ne_zero nb ha (by simp [assetOfL])) h.reg⟩

/-- The rules are met: a run of two items from a state between actions, on any counters with room. -/
theorem a_run (c : Cx) (idle : c.op = 0#64) (room : c.slot + 1#64 ≠ 0#64) :
    Run H (fun _ _ => True) 4 c { acts := 1 } (chain H (topBlocks H { c with slot := c.slot + 1#64 })) :=
  .more (.tick c idle room) (.halt _ idle ⟨trivial, trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩)

/-! ## The artifact -/

/-- The `SVS1` bytes of the step book with its state entries. -/
def stepStateBook : ByteArray := encodeStateBook solanaSquaredStepBook stepAbi

/-- The digest that names the state book in a statement. -/
def stepBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List stepStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms run_refines step_refines solanaSquaredStepBook_regions solanaSquaredStepBook_semantics solanaSquaredStepBook_sound settles_with_claims settles settles_two
  chain_runs chain_claim book_claim_unrefuted tooth_unbalanced_execution_refused tooth_exit_beyond_the_vault tooth_port_overdrawn
  tooth_mint_of_the_bridged_asset tooth_an_account_at_anothers_address tooth_register_twice tooth_an_unregistered_mint a_run
  bookCfg_ok sigBackend_ok

end PanZk.Zkvm.SolanaSquared.Book
