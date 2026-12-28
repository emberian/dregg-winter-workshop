-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralReceipt
import SolanaLift.SolanaSquaredSbpfGeneralReading
import SolanaLift.SolanaSquaredSbpfGeneralName
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputEffects

/-! # Ordered evidence for the existing receiver

On empty tapes, turn a checked projection into the original Received
certificate. The outer claim supplies its leaf hashes through Effects.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP SolanaLift.Cpi
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Dg Word headD50 wide)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (programNameSpec compToH)

set_option autoImplicit false

variable {env : ExecEnv} {d : DeployedSparse env} {c : Call} {t₀ t : TxnCtx} {instr : InstrInfo}
  {key : Nat → Dg} {mark : Dg → Option Word} {ws : List Nat}
  {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}

def bankRun (d : DeployedSparse env) (t : TxnCtx) (instr : InstrInfo) :=
  bpfExecute (executeInstrN 1 env) env t instr 200000
    ⟨d.rc.loaded, d.rc.loaded.toProgram env.features⟩ false

/-- The older receiver admits invocation records only. An empty tape and
agreement on these keys suffice to build its certificate. -/
theorem ReadsRun.received (v : ReadsRun d c t₀ t instr key mark ws)
    (r : Receipt H mem sponge c) (hs : IsComp H Q sponge) (image : r.img = d.image H)
    (empty : c.tape = []) (tx : Dg) (slot : Word) (reader : Reading) (agree : v.Agrees H reader) :
    Received (compToH H) env reader (v.statement H tx slot) [r.bookRun d hs image]
      (fun i => wide (key i)) ws t₀ (bankRun d t instr) := by
  obtain ⟨sr, ser⟩ := v.entry.serialized
  refine .mk (free := 0) (rc := d.rc) (t := t) (instr := instr) (cu := 200000) (sr := sr)
    (b := r.bookRun d hs image) (budget := 200000#64) (tape := [])
    (last := entryCtx env t instr sr) (payer := 0) (by simp) (by simp) ?_ v.charged ?_ ?_
  · intro _
    have st := v.entry.states ser
    rw [show {c with tape := []} = c by rw [← empty]] at st
    exact st
  · rw [v.before]
    apply List.map_congr_left
    intro i hi
    rw [(agree i hi).1]
  · intro s ends
    change SolanaLift.SbpfZkExec.Ends (d.statement c) _ s at ends
    have eq := (returned_eq v.entry ser ends).trans (v.outcome_eq ser)
    dsimp only [Receipt.bookRun, entryCtx]
    rw [eq, v.after, writesOf, changes, List.map_map]
    refine ⟨rfl, List.map_congr_left ?_⟩
    intro i hi
    dsimp only [Function.comp_apply]
    rw [(agree i hi).2]

open PanZk.Zkvm.SolanaSquared (Backend)
open PanZk.Zkvm.SolanaSquared.Book (feeW stOf EvItem)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (Effects)

theorem ReadsRun.ordered {P : Type} (v : ReadsRun d c t₀ t instr key mark ws)
    (r : Receipt H mem sponge c) (hs : IsComp H Q sponge) (named : d.Named H r.img)
    (empty : c.tape = []) (tx : Dg) (slot : Word) (reader : Reading) (agree : v.Agrees H reader)
    (be : Backend P) :
    (∃ runs : List (BookRun (compToH H)),
      (withRuns (compToH H) env reader be).ordered (v.statement H tx slot) (.inr runs) = true) ∨
      d.NameClash H r.img ∨ d.DeployedClash H r.img := by
  apply (named.resolve r.len).imp_left
  intro image
  refine ⟨[r.bookRun d hs image], ?_⟩
  classical
  simp only [withRuns, Sum.elim_inr, decide_eq_true_eq]
  exact ⟨_, _, _, _, v.received r hs image empty tx slot reader agree⟩

/-- The exact conclusion requested by the general book's per-message
receiver, or a collision with the deployed name. -/
theorem ReadsRun.invocation {P : Type} (v : ReadsRun d c t₀ t instr key mark ws)
    (r : Receipt H mem sponge c) (hs : IsComp H Q sponge) (named : d.Named H r.img)
    (empty : c.tape = []) {tx claim : Dg} {slot : Word} (reader : Reading)
    (agree : v.Agrees H reader) (be : Backend P)
    (checked : Effects H Q tx slot claim (.posted :: v.items H)) :
    (∃ (items : List EvItem) (proof : P ⊕ List (BookRun (compToH H))),
      Effects H Q tx slot claim items ∧
      (withRuns (compToH H) env reader be).ordered (stOf tx slot feeW items) proof = true) ∨
      d.NameClash H r.img ∨ d.DeployedClash H r.img := by
  apply (v.ordered r hs named empty tx slot reader agree be).imp_left
  rintro ⟨runs, ok⟩
  exact ⟨_, .inr runs, checked, ok⟩

#assert_std_axioms ReadsRun.received ReadsRun.ordered ReadsRun.invocation

end SolanaLift.SolanaSquared.SbpfGeneral
