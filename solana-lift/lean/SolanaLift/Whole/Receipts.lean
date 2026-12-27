-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Statement
import SolanaLift.Whole.MultiProof
import SolanaLift.LastProof.MachineCalls
import SolanaLift.LastProof.Machine

/-!
# Accounting for ledger movements with completed multi-call checks

The receipt establishes the verifier's part of a movement. The program
and ledger supply the correspondence to the ports in `Presented`. That the
opening of a presented proof failed (`Setup.OpeningBroke`) is an outcome
beside `Broke`, found at the movement it was presented for.
-/

namespace SolanaLift.SolanaSquared.Whole
open Dsig.LastProof.Ext Dsig.Piop
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

variable {ι M : Type}

def Setup.WithReceipts (s : Setup Ext ι M) : Prop :=
  s.Accounted fun c v v' =>
    MultiReceipt s.room c ∧ Presented turbo s.asked s.cfg s.be s.instance_ s.room c v v'

/-- **A proof that was presented for a movement of this vault has no receipt whose opening
held**: in every evidence for it the trees had a collision or a coin was in a bad set. It
names the run, the two ports and the check. -/
def Setup.OpeningBroke (s : Setup Ext ι M) : Prop :=
  ∃ r ∈ s.runs, ∃ P P', s.Took r P P' ∧ Moved P.v P'.v ∧ ∃ c ∈ s.checks,
    Presented turbo s.asked s.cfg s.be s.instance_ s.room c P.v P'.v ∧
      _root_.SolanaLift.SolanaSquared.Whole.OpeningBroke s.room c

variable {s : Setup Ext ι M}

/-- Supplies the `shown` field of the whole-system statement where no presented
proof's opening failed. `holds_of_receipts` splits on that, so it is an outcome
of the statement and no premise of it. -/
theorem Setup.WithReceipts.shown (h : s.WithReceipts) (ok : ¬ s.OpeningBroke) :
    s.Accounted (Shown turbo s.asked s.cfg s.be s.instance_ s.room) := by
  intro r hr P P' took moved
  rcases h r hr P P' took moved with b | ⟨c, mem, receipt, side⟩
  · exact .inl b
  · exact .inr ⟨c, mem, (receipt.shown side).resolve_right fun o =>
      ok ⟨r, hr, P, P', took, moved, c, mem, side, o⟩⟩

theorem Setup.WithReceipts.proved (h : s.WithReceipts) :
    ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → Moved P.v P'.v →
      s.OpeningBroke ∨ Broke s ∨ Proved turbo s.asked s.perm s.cfg s.be s.instance_ P.v P'.v := by
  intro r hr P P' took moved
  rcases h r hr P P' took moved with b | ⟨c, mem, receipt, side⟩
  · exact .inr (.inl b)
  rcases receipt.shown side with shown | o
  · rcases shown_proved (π := s.perm) shown with u | b | p
    · exact .inr (.inl (.inr (.inr (.inl ⟨c, mem, ⟨r, hr, P, P', took, moved, shown⟩, .inl u⟩))))
    · exact .inr (.inl (.inr (.inr (.inl ⟨c, mem, ⟨r, hr, P, P', took, moved, shown⟩, .inr b⟩))))
    · exact .inr (.inr p)
  · exact .inl ⟨r, hr, P, P', took, moved, c, mem, side, o⟩

/-- **What a user has, where the proofs that L1 took come as receipts**: the vault is safe,
final, and lets everybody out; or one of the four things of `Broke` happened; or a proof
presented for one of its movements had an opening that failed. `rest` is every other
premise of `Supposed`, which takes the `shown` field from here. -/
theorem holds_of_receipts (h : s.WithReceipts)
    (rest : s.Accounted (Shown turbo s.asked s.cfg s.be s.instance_ s.room) → Supposed s) :
    s.OpeningBroke ∨ Broke s ∨ Holds s := by
  by_cases ok : s.OpeningBroke
  · exact .inl ok
  · exact .inr (holds_of_life (rest (h.shown ok)))

section
open SolanaLift.LastProof
open Dsig.LastProof (cellAt bitE)
open PanZk.Zkvm.LastProofSteps (colsOf)

set_option linter.constructorNameAsVariable false

/-- Starting at successful machine runs, use the exact cap, proof input
and final account for this check. The verifier supplies its query contracts. The loaded image gives memory
definedness. Interpretation of the opening and the identification of
the committed table remain explicit. Nothing is asked of the coins: the
check was taken, or its opening failed. -/
theorem taken_of_calls {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan}
    {I state : Bytes} {base : UInt64}
    {image : MachineCalls.Image p (Cap.capBytes p R.circuit R.hashing)}
    {calls : List (MachineCalls.Call image.out)}
    (runs : MachineCalls.Recorded image calls I state base)
    (size : p.k = R.circuit.k) (cols : p.cols = colsOf R.circuit)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = image.out.image.rodata)
    (statement : c.stmt = (copiedStatement state base).take 32)
    (padding : ∀ j, 32 ≤ j → j < statementWords → SolanaLift.Asm.get64 state (base + adr (saidAt + 8 * j)) = 0)
    (challenges : c.coins = Front.coins p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I)
    (messages : c.sent = Front.sent p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I)
    (view : OracleView.View p (Cap.capBytes p R.circuit R.hashing) I)
    (binding : ∀ T, Opening.Close p OracleView.roots (view.ms 0) (view.words 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ r b u, r < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt r (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing r b u)) :
    calls.length = p.cuts.length + 1 ∧ SolanaLift.Asm.get64 state base = 2 ∧
      (c.Taken R ∨ view.Broke) := by
  let e : MultiEvidence R c p I state base :=
    ⟨⟨size, cols, bounds, image, calls, runs, load, statement, padding, challenges, messages, view⟩,
      binding, cells⟩
  exact ⟨runs.count, runs.checked.1, e.result⟩

end
#assert_std_axioms Setup.WithReceipts.shown Setup.WithReceipts.proved holds_of_receipts taken_of_calls
end SolanaLift.SolanaSquared.Whole
