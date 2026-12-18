import PanZk.Solana.BankOpen
import Dsig.Compiler.SlabRunArx

/-!
# `PanZk.Solana.BankRun` — running the bank step circuits

Both bank step circuits (`BankStep.stepCircuit`, whole images; `BankOpen.stepCircuit`, tree
openings) have three call blocks: BLAKE3 compressions below the root and SHA-256 compressions as
`arx` blocks of width 32, and the root compressions as a packed block. `stepCalls` lists them as
`SlabCall.ArxCall`s (`stepCircuit_eq_calls`, by definition), so `SlabCall.arx_run_eq` applies:
for every satisfying witness whose arx output words are 32-bit values, running a checked order of
definitions from its input words gives it. `solana-consensus-emit` writes such an order
(`Circuit.schedule`, checked by `Circuit.runOkFast`) beside each step circuit as `SLRN`.
-/

namespace PanZk.Solana

open Dsig.Compiler.SlabCall (ArxCall arxFns arxCanon Def Circuit)

set_option autoImplicit false

/-- The call blocks of `BankStep.stepCircuit s`. -/
def BankStep.stepCalls (s : List BankStep.Change) : List ArxCall :=
  [.arx 32 Blake3Arx.prog (BankStep.stepInsts (BankStep.place s BankStep.changesBase)),
   .arx 32 Dsig.Curves.Sha256Arx.prog (BankSlab.bankInsts 0 ++ BankStep.openInsts s),
   .packed Blake3Arx.prog (BankStep.stepRootInsts (BankStep.place s BankStep.changesBase))]

theorem BankStep.stepCircuit_eq_calls (s : List BankStep.Change) :
    BankStep.stepCircuit s = ⟨(BankStep.stepCircuit s).base, (BankStep.stepCalls s).map ArxCall.block⟩ := rfl

/-- The call blocks of `BankOpen.stepCircuit s prev carry`. -/
def BankOpen.stepCalls (s : List BankOpen.Change) (prev : Nat := 0) (carry : List Nat := []) : List ArxCall :=
  [.arx 32 Blake3Arx.prog (BankOpen.stepInsts (BankOpen.stepPlace s prev carry)),
   .arx 32 Dsig.Curves.Sha256Arx.prog
     (BankSlab.bankInsts 0 ++ BankStep.openInstsAt (BankOpen.openBase s prev carry)),
   .packed Blake3Arx.prog (BankOpen.stepRootInsts (BankOpen.stepPlace s prev carry))]

theorem BankOpen.stepCircuit_eq_calls (s : List BankOpen.Change) (prev : Nat) (carry : List Nat) :
    BankOpen.stepCircuit s prev carry =
      ⟨(BankOpen.stepCircuit s prev carry).base, (BankOpen.stepCalls s prev carry).map ArxCall.block⟩ := rfl

/-- **Running the whole-image bank step's definitions gives its witness**: for every satisfying
witness whose arx output words are 32-bit values. Who discharges `hok`: `solana-consensus-emit`,
which writes the definitions only when `runOkFast` accepts them (`Circuit.runOk_of_fast`). -/
theorem BankStep.stepCircuit_run_eq (s : List BankStep.Change) (inputs : List Nat) (ds : List Def)
    (hok : (BankStep.stepCircuit s).runOk (arxFns (BankStep.stepCalls s)) inputs ds = true)
    (pubIo : List (BitVec 64)) (w w0 : Nat → BitVec 64) (hs : (BankStep.stepCircuit s).Sat pubIo w)
    (hcan : (BankStep.stepCircuit s).Canon (arxCanon (BankStep.stepCalls s)) w)
    (hw0 : ∀ i ∈ inputs, w0 i = w i) :
    ∀ k, k < (BankStep.stepCircuit s).base.numWords →
      (BankStep.stepCircuit s).run (arxFns (BankStep.stepCalls s)) ds w0 k = w k := by
  rw [BankStep.stepCircuit_eq_calls] at hok hs hcan ⊢
  exact Dsig.Compiler.SlabCall.arx_run_eq _ _ inputs ds hok pubIo w w0 hs hcan hw0

/-- **Running the tree-opened bank step's definitions gives its witness**: for every satisfying
witness whose arx output words are 32-bit values. Who discharges `hok`: `solana-consensus-emit`,
as for `BankStep.stepCircuit_run_eq`. -/
theorem BankOpen.stepCircuit_run_eq (s : List BankOpen.Change) (prev : Nat) (carry : List Nat) (inputs : List Nat) (ds : List Def)
    (hok : (BankOpen.stepCircuit s prev carry).runOk (arxFns (BankOpen.stepCalls s prev carry)) inputs ds = true)
    (pubIo : List (BitVec 64)) (w w0 : Nat → BitVec 64) (hs : (BankOpen.stepCircuit s prev carry).Sat pubIo w)
    (hcan : (BankOpen.stepCircuit s prev carry).Canon (arxCanon (BankOpen.stepCalls s prev carry)) w)
    (hw0 : ∀ i ∈ inputs, w0 i = w i) :
    ∀ k, k < (BankOpen.stepCircuit s prev carry).base.numWords →
      (BankOpen.stepCircuit s prev carry).run (arxFns (BankOpen.stepCalls s prev carry)) ds w0 k = w k := by
  rw [BankOpen.stepCircuit_eq_calls] at hok hs hcan ⊢
  exact Dsig.Compiler.SlabCall.arx_run_eq _ _ inputs ds hok pubIo w w0 hs hcan hw0

end PanZk.Solana

#assert_std_axioms PanZk.Solana.BankOpen.stepCircuit_run_eq
