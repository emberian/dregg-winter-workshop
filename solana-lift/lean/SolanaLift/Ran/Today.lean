-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Lives

/-!
# A transaction of today is one of the history

A `History` is of transactions on the older account layout, in which the accounts are one copied buffer. Solana hands them over as regions of their own today. `History.today`: a transaction that goes through today is the next one of a
history, with the accounts that it leaves today, unless it comes to a call that `Layout.SkipsAny` names.
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Layout SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

section
variable {out : Assembled} {Q : Asked} {I : Pubkey} {Vs : Dg → Prop}

/-- **What goes through today is the next transaction.** `env` is the runtime with the older layout, and `f'` the features of today. -/
theorem History.today {xs : List Event} {clock : Nat} {B : Pubkey → Account} (was : History out Q I Vs xs clock B) {env : ExecEnv} {f' : FeatureSet} (F : Layouts env.features f') {tx : Txn} {writable : Array Bool} {t : TxnCtx} {cu fuel now : Nat}
    {l : List Course} (went : (runInstructions { env with features := f' } tx writable t cu 0 fuel).status = .ok ()) (table : Layout.Fair t) (first : t.stack = []) (named : ∀ ix ∈ tx.instrs, Named t (tx.instrInfo writable ix))
    (all : ¬ SkipsAny { env with features := f' } tx writable t cu 0 fuel) (on : clock ≤ now) (slot : ∀ c ∈ l, c.clock.slot = now) (listed : ∀ (i : Nat) (k : Pubkey), t.keys[i]? = some k → t.accounts[i]? = some (B k)) (native : SystemNative t)
    (loader : Pubkey.nativeLoader ∉ t.keys) (log : LogAll I (Ours I Vs) env tx writable t cu 0 fuel l) (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
    (fit : Fit (look (runInstructions { env with features := f' } tx writable t cu 0 fuel).txn B)) (told : (look (runInstructions { env with features := f' } tx writable t cu 0 fuel).txn B Pubkey.sysvarInstructions).owner ≠ I) :
    History out Q I Vs (l.reverse.map (⟨B, ·⟩) ++ xs) now (look (runInstructions { env with features := f' } tx writable t cu 0 fuel).txn B) := by
  obtain ⟨e, -⟩ := (instructions_today_are_the_older_ones F tx writable fuel 0 t cu table first named went).resolve_left all
  rw [← e] at went fit told ⊢
  exact .transaction was on slot listed native loader went log fair fit told
end

#assert_std_axioms History.today
end SolanaLift.Ran
