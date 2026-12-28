-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntry
import PanZk.Zkvm.SolanaSquaredAgileStep
import Dsig.Tooth

/-!
# Step from the accepted entry of the Agile book

The execution retained by entry supplies the initial wires and actual subcalls.
The commitment in the checked context is the one returned by the same run.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (ScopedSemSponge SemSponge TraceQueriedSponge)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}

theorem StepRan.checked (hs : IsComp (comp H) (asked Q) sponge)
    {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward impl before : Dg}
    {codePtr rounds gain0 gain1 box0 box1 : Word}
    (ran : StepRan mem sponge curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward
      impl codePtr rounds before gain0 gain1 box0 box1) :
    StepChecked H Q mem sponge curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward
      impl codePtr rounds before gain0 gain1 box0 box1 := by
  obtain ⟨V, n, z, a, b, c, k, r, st, sw, cf, t, atw, m, i, nr, f, u, p, id_, ns, im, pre, o,
    z0, z1, z2, z3, zk, h0, h1, h2, h3, hk, hc, hst, hsw, hcfg, htx, ha, hm, hi, hn, hf, hu, hp, hid,
    hns, hd, hcode, hr, hb, run, ds, ws⟩ := ran
  simp only [List.map_cons, List.map_nil, List.cons.injEq, eq_self, and_true] at ds ws
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ds
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ws
  obtain ⟨g, es, len, lt, active, agree, ok, log, rfl⟩ := run
  have rule := stepM_bwp (g := g) (gVal := true) (es := es) (mem := mem) (curIm := im)
    hs z0 z1 z2 z3 zk h0 h1 h2 h3 hk hc hst hsw hcfg htx ha hm hi hn hf hu hp hid hns hd hcode hr hb
  exact (rule.hold len lt active agree ok log).2.2 rfl

structure StepAccepted (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel)
    (cs : List Word) (ret : Word) (impl : Dg) (codePtr rounds gain0 gain1 box0 box1 : Word) : Prop where
  impl_eq : impl = implOf H mem
  opened : ImplOpened H Q mem sponge (B mem 18).a (B mem 23) codePtr rounds
  old : OpensHeld H Q (dgAt cs 0) impl (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c
  settled : Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11)
    impl (B mem 15) (B mem 21) (B mem 1).a box0 box1 gain0 gain1
  checked : StepChecked H Q mem sponge (B mem 0) (B mem 1) (B mem 2) (B mem 4) (B mem 8)
    (B mem 9) (B mem 10) (B mem 11) (B mem 15) (B mem 16) (B mem 17) (B mem 19) (B mem 20)
    (B mem 21) impl codePtr rounds (dgAt cs 0) gain0 gain1 box0 box1

/-- The context carried on tape 1 commits to the two public commitments and
to the leg's published gains, nonce, slot, account, transaction and instance. -/
theorem StepAccepted.context {cs : List Word} {ret codePtr rounds gain0 gain1 box0 box1 : Word} {impl : Dg}
    (h : StepAccepted H Q mem sponge cs ret impl codePtr rounds gain0 gain1 box0 box1) :
    let ctx := chain (comp H) (contextBlocks (B mem 11) (B mem 8) (B mem 10) (B mem 9)
      gain0 gain1 (dgAt cs 0) (recAt mem (mem ret).1))
    StepTapes mem (B mem 19).c (B mem 0) (B mem 15) ctx (B mem 16) ∧
      ((B mem 4).b = 1#64 ∨ B mem 21 ≠ B mem 2 →
        StewardSig (comp H) (asked Q) mem ctx (B mem 2) (recAt mem (B mem 20).d)) := by
  dsimp only
  rw [h.settled.held.1]
  exact ⟨h.checked.tapes, h.checked.authorization⟩

/-- Recover the seed and challenge checks from the returned commitment and
the two signed words on the public spine. The tape length gives the rounds. -/
theorem StepAccepted.transcript {cs : List Word} {ret codePtr rounds gain0 gain1 box0 box1 : Word} {impl : Dg}
    (h : StepAccepted H Q mem sponge cs ret impl codePtr rounds gain0 gain1 box0 box1) :
    let ctx := chain (comp H) (contextBlocks (B mem 11) (B mem 8) (B mem 10) (B mem 9)
      (spineWord mem (mem ret).2 1) (spineWord mem (mem ret).2 2) (dgAt cs 0) (recAt mem (mem ret).1))
    let words := seedWords ctx (B mem 0) (B mem 15) (B mem 16)
    SeedIn (comp H) (asked Q) words ∧
      Challenges (comp H) (asked Q) mem sponge (words.foldr (comp H) Dg.zero)
        (mem ((B mem 19).c + 4#64)).2 (B mem 19).c := by
  have pub := h.settled.published.2
  dsimp only
  rw [pub 1 gain0 rfl, pub 2 gain1 rfl, h.settled.held.1, h.checked.challenges.2.1]
  exact h.checked.challenges

/-- Select the enabled branch. The witnesses for the implementation opening,
the prestate, the execution and the published words come from one move. -/
theorem Took.step {cs : List Word} {ret : Word} (h : Took H Q mem sponge cs ret)
    (kind : (B mem 1).d = 3#64) :
    ∃ impl p rounds g0 g1 u v, impl = implOf H mem ∧
      (ImplOpened H Q mem sponge (B mem 18).a (B mem 23) p rounds ∧
        OpensHeld H Q (dgAt cs 0) impl (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c) ∧
      Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11)
        impl (B mem 15) (B mem 21) (B mem 1).a u v g0 g1 ∧
      StepRan mem sponge (B mem 0) (B mem 1) (B mem 2) (B mem 4) (B mem 8) (B mem 9)
        (B mem 10) (B mem 11) (B mem 15) (B mem 16) (B mem 17) (B mem 19) (B mem 20)
        (B mem 21) impl p rounds (dgAt cs 0) g0 g1 u v := by
  obtain ⟨impl, p, rounds, g0, g1, u, v, ei, current, selected, ran⟩ := h.moved
  exact ⟨impl, p, rounds, g0, g1, u, v, ei, current (by rw [kind]; decide), selected.step kind, ran kind⟩

/-- The code digest was read by region 13 at the first word of the implementation
header. This is also the code pointer in the successful evaluator call. -/
theorem StepAccepted.code_read {cs : List Word} {ret p rounds g0 g1 u v : Word} {impl : Dg}
    (h : StepAccepted H Q mem sponge cs ret impl p rounds g0 g1 u v) :
    let codePtr := (recAt mem (B mem 18).a).a
    (∃ d, AstRead mem sponge codePtr d) ∧ StepEval mem sponge codePtr (B mem 19) := by
  obtain ⟨header, _, code, _, _, _, _, _, _, read, _⟩ := h.opened
  dsimp only
  rw [← header]
  exact ⟨⟨code, read⟩, h.checked.eval⟩

/-- All queries, including both sides of a signature, are taken from this run. -/
theorem agile_step {rec : SRec} (hsem : BookSem agileBook mem (SemSponge H) rec)
    (entry : rec.region = 19#64) (ok : rec.status = 0#64) (step : (B mem 1).d = 3#64) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge agileBook mem H x rec) ∧
      Took H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) rec.carry rec.ret ∧
      ∃ impl codePtr rounds gain0 gain1 box0 box1,
        StepAccepted H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) rec.carry rec.ret
          impl codePtr rounds gain0 gain1 box0 box1 := by
  obtain ⟨blocks, q, took⟩ := agile_took hsem entry ok
  obtain ⟨impl, codePtr, rounds, g0, g1, u, v, ei, ⟨opened, old⟩, settled, ran⟩ := took.step step
  exact ⟨blocks, q, took, impl, codePtr, rounds, g0, g1, u, v, ei, opened, old, settled,
    ran.checked (Contract.isComp_scoped H _)⟩

/-- The challenge count on an accepted tape cannot be one. -/
#tooth step_rejects_one_round : ∀ {rec : SRec}, rec.region = 19#64 →
    rec.status = 0#64 → (B mem 1).d = 3#64 → (mem ((B mem 19).c + 4#64)).2 = 1#64 →
    ¬ BookSem agileBook mem (SemSponge H) rec := by
  intro rec entry ok step one run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, accepted⟩ := agile_step run entry ok step
  rcases accepted.transcript.2.2 with zero | ⟨two, _⟩
  · exact absurd (one.symm.trans zero) (by decide)
  · exact absurd (one.symm.trans two) (by decide)

/-- Replacing the header length by a lower bound would admit extra reads. -/
#tooth step_rejects_long_header : ∀ {rec : SRec}, rec.region = 19#64 →
    rec.status = 0#64 → (B mem 1).d = 3#64 → (mem ((B mem 19).c + 1#64)).2 = 4#64 →
    ¬ BookSem agileBook mem (SemSponge H) rec := by
  intro rec entry ok step extra run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, accepted⟩ := agile_step run entry ok step
  exact absurd (extra.symm.trans accepted.checked.tapes.hdLen) (by decide)

/-- A changed steward requires the old steward's check even in the open
case. A committed Step requires that check even if the steward is unchanged.
Use the context in the returned leg and the salt of the actual record. -/
#tooth step_rejects_wrong_signature_sum : ∀ {rec : SRec}, rec.region = 19#64 →
    rec.status = 0#64 → (B mem 1).d = 3#64 →
    ((B mem 4).b = 1#64 ∨ B mem 21 ≠ B mem 2) →
    (let ctx := chain (comp H) (contextBlocks (B mem 11) (B mem 8) (B mem 10) (B mem 9)
      (spineWord mem (mem rec.ret).2 1) (spineWord mem (mem rec.ret).2 2)
      (dgAt rec.carry 0) (recAt mem (mem rec.ret).1))
     digitSum sigChains (salted (comp H) ctx (recAt mem (B mem 20).d).b) ≠ sigSum) →
    ¬ BookSem agileBook mem (SemSponge H) rec := by
  intro rec entry ok step need wrong run
  obtain ⟨_, _, _, _, _, _, g0, g1, _, _, accepted⟩ := agile_step run entry ok step
  have pub := accepted.settled.published.2
  rw [pub 1 g0 rfl, pub 2 g1 rfl] at wrong
  obtain ⟨_, _, _, digit, _⟩ := accepted.context.2 need
  exact wrong digit

#assert_std_axioms StepRan.checked StepAccepted.context StepAccepted.transcript
  Took.step StepAccepted.code_read agile_step
  step_rejects_one_round step_rejects_long_header
  step_rejects_wrong_signature_sum

end PanZk.Zkvm.SolanaSquared.Agile
