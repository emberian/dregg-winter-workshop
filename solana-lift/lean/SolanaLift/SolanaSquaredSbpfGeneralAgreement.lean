-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralReading

/-! # A sufficient condition for a single ledger reader

Only a mint needs its own key in the reading. The crossing mark must be
determinable without inspecting the balance. A bank account erased only in
the ledger projection is excluded here.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared.Book (Dg Word Comp)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (tokenIdSpec)
open SolanaLift.SolanaSquared.SbpfEvidence (dgOfPubkey)

set_option autoImplicit false

structure Classifier where
  mint : Pubkey → ByteArray → Dg
  mark : Pubkey → ByteArray → Option Word

namespace Classifier

variable (f : Classifier) (H : Comp)

def atAccount (a : Account) := readingOf H (f.mint a.owner a.data) (f.mark a.owner a.data)

def reader : Reading where
  digest a := (f.atAccount H a).digest a
  asset a := (f.atAccount H a).asset a
  mint a := (f.atAccount H a).mint a
  blind _ _ := ⟨rfl, rfl, rfl⟩

structure Selects (k : Dg) (m : Option Word) (a : Account) : Prop where
  mark_eq : f.mark a.owner a.data = m
  mint_eq : m = none → dgOfPubkey a.owner = tokenIdSpec → a.data.size = 82 →
    f.mint a.owner a.data = k

theorem account {k : Dg} {m : Option Word} {a : Account} (s : f.Selects k m a) :
    (readingOf H k m).account a = (f.reader H).account a := by
  change _ = (readingOf H (f.mint a.owner a.data) (f.mark a.owner a.data)).account a
  rw [s.mark_eq]
  by_cases yes : m = none ∧ dgOfPubkey a.owner = tokenIdSpec ∧ a.data.size = 82
  · rw [s.mint_eq yes.1 yes.2.1 yes.2.2]
  have no : (m.isNone && decide (dgOfPubkey a.owner = tokenIdSpec) && a.data.size == 82) = false := by
    apply Bool.eq_false_iff.mpr
    simpa [and_assoc] using yes
  simp only [Reading.account, readingOf, no, Bool.false_eq_true, ↓reduceIte]

end Classifier

theorem ReadsRun.agrees_of_classifier {env : ExecEnv} {d : DeployedSparse env} {c : Call}
    {t₀ t : TxnCtx} {instr : InstrInfo} {key : Nat → Dg} {mark : Dg → Option Word} {ws : List Nat}
    (v : ReadsRun d c t₀ t instr key mark ws) (H : Comp) (f : Classifier)
    (selects : ∀ i ∈ ws, let k := key i
      f.Selects k (mark k) (acct t₀ i) ∧ f.Selects k (mark k) (acct v.walk.result i) ∧
        gone (acct t i) (acct v.walk.result i) = false) :
    v.Agrees H (f.reader H) := by
  intro i hi
  obtain ⟨before, after, keep⟩ := selects i hi
  refine ⟨f.account H before, ?_⟩
  rw [ledgerAfter, if_neg (Bool.eq_false_iff.mp keep)]
  exact f.account H after

#assert_std_axioms Classifier.account ReadsRun.agrees_of_classifier

end SolanaLift.SolanaSquared.SbpfGeneral
