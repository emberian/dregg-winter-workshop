-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralExecute
import SolanaLift.SolanaSquaredSbpfGeneralName
import SolanaLift.SolanaSquaredSbpfGeneralOrdered

/-! # The received execution and its ledger projection

The returned transaction table and units are conclusions. The input to the
account walk is fixed by the entry bytes and the authenticated after column.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP SolanaLift.Cpi
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Dg Word headD50 wide)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (programNameSpec compToH)

set_option autoImplicit false

variable {env : ExecEnv} {d : DeployedSparse env} {c : Call} {t₀ t : TxnCtx} {instr : InstrInfo}
  {key : Nat → Dg} {mark : Dg → Option Word} {ws : List Nat}
  {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}

theorem joinedRun_received (r : Receipt H mem sponge c) (hs : IsComp H Q sponge)
    (named : d.Named H r.img)
    (v : ReadsRun d c t₀ t instr key mark ws) (tape : TapeOk env c) (tx : Dg) (slot : Word) :
    (let o := bankRun d t instr
     let sv := v.statement H tx slot
     o.result = .ok () ∧ o.cu = 200000 - c.cu.toNat ∧ o.txn = v.walk.result ∧
     FeeCharged t₀ t 0 sv.fee ∧
     (∀ k ∉ ws, o.txn.accounts[k]? = t₀.accounts[k]?) ∧
     sv.before = (ws.map fun i =>
       (wide (key i), some ((readingOf H (key i) (mark (key i))).account (acct t₀ i)))) ∧
     sv.after = (ws.map fun i =>
       (wide (key i), (readingOf H (key i) (mark (key i))).account (ledgerAfter (acct t i) (acct o.txn i))))) ∨
    d.NameClash H r.img ∨ d.DeployedClash H r.img ∨ SbpfChipletSound.Clash (compToH H) sponge
      (SbpfSparseSound.sparseBlocks (d.statement c) (compToH H) SbpfChipletSound.zeroD) := by
  obtain img | conflict := named.resolve r.len
  case inr => exact Or.inr (conflict.imp_right Or.inl)
  have eq : headD50 (programNameSpec r.img) = d.name H := by rw [img]; rfl
  rcases r.executes hs eq v.entry tape with ⟨sr, ser, run⟩ | bad | bad
  case inr.inl => exact Or.inr (Or.inl bad)
  case inr.inr => exact Or.inr (Or.inr (Or.inr bad))
  left
  dsimp only [bankRun]
  rw [run, v.outcome_eq ser]
  exact ⟨rfl, rfl, rfl, v.charged,
    fun k hk => (v.walk.off v.covers hk).trans (v.charged.rest k (fun eq => hk (eq.symm ▸ v.payer))),
    v.before H tx slot, v.after H tx slot⟩

#assert_std_axioms joinedRun_received

end SolanaLift.SolanaSquared.SbpfGeneral
