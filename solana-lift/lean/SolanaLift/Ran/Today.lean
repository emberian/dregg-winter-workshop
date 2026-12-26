-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Lives
import Dsig.Tooth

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

/-- Once both budgets cover the remaining instructions, the complete result
agrees, including the transaction table, remaining units and error index. -/
theorem instructions_full (env : ExecEnv) (tx : Txn) (writable : Array Bool) :
    ∀ (fuel fuel' i : Nat) (t : TxnCtx) (cu : Nat),
      tx.instrs.size ≤ i + fuel → tx.instrs.size ≤ i + fuel' →
      runInstructions env tx writable t cu i fuel = runInstructions env tx writable t cu i fuel'
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, i, _, _, bound, _ => by
    simp only [runInstructions, Array.getElem?_eq_none (show tx.instrs.size ≤ i by omega)]
  | _ + 1, 0, i, _, _, _, bound => by
    simp only [runInstructions, Array.getElem?_eq_none (show tx.instrs.size ≤ i by omega)]
  | fuel + 1, fuel' + 1, i, t, cu, bound, bound' => by
    unfold runInstructions
    cases tx.instrs[i]? with
    | none => rfl
    | some ix =>
      dsimp only
      cases (executeTopLevel env t (tx.instrInfo writable ix) cu i).result with
      | error _ => rfl
      | ok _ => exact instructions_full env tx writable fuel fuel' (i + 1) _ _ (by omega) (by omega)

/-- The SVM transaction executor supplies exactly the number of instructions. -/
theorem full_transaction (env : ExecEnv) (tx : Txn) (writable : Array Bool) (t : TxnCtx) (cu : Nat)
    {fuel : Nat} (full : tx.instrs.size ≤ fuel) :
    runInstructions env tx writable t cu 0 fuel =
      runInstructions env tx writable t cu 0 tx.instrs.size :=
  instructions_full env tx writable fuel tx.instrs.size 0 t cu (by omega) (by omega)

/-- With no program at slot zero a single instruction fails, even though the
zero-budget loop returns success and leaves the table untouched. -/
#tooth tooth_truncated_transaction : ∀ env : ExecEnv,
    let tx : Txn := ⟨⟨0, 0, 0, #[], .empty, #[⟨0, #[], .empty⟩]⟩, .legacy⟩
    let t : TxnCtx := { keys := #[], accounts := #[] }
    (runInstructions env tx #[] t 100 0 0).status = .ok () ∧
    (runInstructions env tx #[] t 100 0 0).txn = t ∧
    (runInstructions env tx #[] t 100 0 tx.instrs.size).status = .fail (0, .unsupportedProgramId) := by
  intro env
  exact ⟨rfl, rfl, rfl⟩

/-- **What goes through today is the next transaction.** `env` is the runtime with the older layout, and `f'` the features of today. -/
theorem History.today {xs : List Event} {clock : Nat} {B : Pubkey → Account} (was : History out Q I Vs xs clock B) {env : ExecEnv} {f' : FeatureSet} (F : Layouts env.features f') {tx : Txn} {writable : Array Bool} {t : TxnCtx} {cu fuel now : Nat}
    {l : List Course} (full : tx.instrs.size ≤ fuel) (went : (runInstructions { env with features := f' } tx writable t cu 0 fuel).status = .ok ()) (table : Layout.Fair t) (first : t.stack = []) (named : ∀ ix ∈ tx.instrs, Named t (tx.instrInfo writable ix))
    (all : ¬ SkipsAny { env with features := f' } tx writable t cu 0 fuel) (on : clock ≤ now) (slot : ∀ c ∈ l, c.clock.slot = now) (listed : ∀ (i : Nat) (k : Pubkey), t.keys[i]? = some k → t.accounts[i]? = some (B k)) (native : SystemNative t)
    (loader : Pubkey.nativeLoader ∉ t.keys) (log : LogAll I (Ours Q I Vs) env tx writable t cu 0 fuel l) (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
    (fit : Fit (look (runInstructions { env with features := f' } tx writable t cu 0 fuel).txn B)) (told : (look (runInstructions { env with features := f' } tx writable t cu 0 fuel).txn B Pubkey.sysvarInstructions).owner ≠ I) :
    History out Q I Vs (l.reverse.map (⟨B, ·⟩) ++ xs) now (look (runInstructions { env with features := f' } tx writable t cu 0 tx.instrs.size).txn B) := by
  obtain ⟨e, -⟩ := (instructions_today_are_the_older_ones F tx writable fuel 0 t cu table first named went).resolve_left all
  rw [← full_transaction _ _ _ _ _ full]
  rw [← e] at went fit told ⊢
  exact .transaction (tx := tx) (fuel := ⟨fuel, full⟩) was on slot listed native loader went log fair fit told
end

#assert_std_axioms instructions_full full_transaction tooth_truncated_transaction History.today
end SolanaLift.Ran
