-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ZkLeanTraceSound
import PanZk.ZkLean.KernelGrammar

/-!
# `PanZk.ZkLean.ZkLeanTraceReceiver`: what a receiver learns from satisfied constraints

`ZkLeanTraceSound` takes a committed trace of the CIC book to a derivation, for an environment and a goal behind the digests of the
trace's own header. `HolographicEnv.receiver_sound` takes a run to a derivation, for the environment and the goal behind the settled root
that the receiver computed. `trace_receiver_sound` is their composition: from satisfied constraints and the receiver's settled root alone,
with nothing asked of the header and no premise on import ports. `trace_receiver_refutes` is its instance at `∀ P : Prop, P` over an environment of
`KernelGrammar`: what is left is a hash event or a link check that passes on few coins.
-/

namespace PanZk.ZkLean.TraceReceiver

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound PanZk.ZkLean.HolographicEnv PanZk.ZkLean.KernelGrammar
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink

set_option autoImplicit false
set_option maxRecDepth 8192

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Satisfied constraints and the receiver's settled root give a derivation**, or a hash event, or a link check that passes on few coins.
The hypotheses on the trace are those of `zkLeanSemBook_trace_typed`; the statement is the receiver's own computation. -/
theorem trace_receiver_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ zkLeanSemBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg → ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hEn : T.entry entryWEn = BitVec.allOnes 64) (hCopy : T.RootCopy entryRecord)
    (e : SRec) (he : e = recOfVals (entryRecord.map T.entry)) (hregion : e.region = 0#64) (hok : e.status = 0#64)
    (env env₀ env₁ : Env) (entries : List EnvEntry) (hE : entriesOk env entries = true) (goal : Expr) (hb : exprBounded64 goal)
    (hRoot : readHash4 (heapOf T.arena) e.ret =
      settledRoot (realSponge rounds dom) (holographicEnvRoot (realSponge rounds dom) env₀ entries) (tableDepth entries.length)
        (holographicGoalHash (realSponge rounds dom) env₁ goal) e.arg1) :
    (∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goal) ∨
    (∃ blocks : List Block64,
      (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook (heapOf T.arena) (realSponge rounds dom) x e) ∧
      HashEvent (realSponge rounds dom) (fun x => x ∈ blocks ∨ x ∈ statementBlocks (realSponge rounds dom) env₀ env₁ entries goal e.arg1)) ∨
    ∃ c ∈ T.checks (R := R) zkLeanSemBook, c.Small S := by
  rcases zkLeanSemBook_trace_sound S hS T hSat rounds dom hTab hComp hPerm with ⟨_, hentry⟩ | hsmall
  · have hsem := bookSem_realSponge (by kernel_decide) (hentry hEn hCopy)
    rw [← he] at hsem
    obtain ⟨blocks, hq, h | h⟩ := receiver_sound hsem hregion hok env env₀ env₁ entries hE goal hb hRoot
    · exact .inr (.inl ⟨blocks, hq, h⟩)
    · exact .inl h
  · exact .inr (.inr hsmall)

/-- **Satisfied constraints at `∀ P : Prop, P`** over an environment of the grammar leave a hash event or a link check that passes on few coins. -/
theorem trace_receiver_refutes (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ zkLeanSemBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg → ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hEn : T.entry entryWEn = BitVec.allOnes 64) (hCopy : T.RootCopy entryRecord)
    (e : SRec) (he : e = recOfVals (entryRecord.map T.entry)) (hregion : e.region = 0#64) (hok : e.status = 0#64)
    {cs : List ConstInfo} {ds : List Nat} (hB : Built 3 cs ds) (env₀ env₁ : Env) (entries : List EnvEntry)
    (hE : entriesOk ⟨cs, none⟩ entries = true)
    (hRoot : readHash4 (heapOf T.arena) e.ret =
      settledRoot (realSponge rounds dom) (holographicEnvRoot (realSponge rounds dom) env₀ entries) (tableDepth entries.length)
        (holographicGoalHash (realSponge rounds dom) env₁ KernelPreludeModel.falseE) e.arg1) :
    (∃ blocks : List Block64,
      (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook (heapOf T.arena) (realSponge rounds dom) x e) ∧
      HashEvent (realSponge rounds dom)
        (fun x => x ∈ blocks ∨ x ∈ statementBlocks (realSponge rounds dom) env₀ env₁ entries KernelPreludeModel.falseE e.arg1)) ∨
    ∃ c ∈ T.checks (R := R) zkLeanSemBook, c.Small S :=
  (trace_receiver_sound S hS T hSat rounds dom hTab hComp hPerm hEn hCopy e he hregion hok ⟨cs, none⟩ env₀ env₁ entries hE
    KernelPreludeModel.falseE (by simp [KernelPreludeModel.falseE, exprBounded64, levelBounded64]) hRoot).resolve_left
    (built_consistent KernelSets.threeUniverses (by decide) hB [])

end PanZk.ZkLean.TraceReceiver

#assert_std_axioms PanZk.ZkLean.TraceReceiver.trace_receiver_sound PanZk.ZkLean.TraceReceiver.trace_receiver_refutes
