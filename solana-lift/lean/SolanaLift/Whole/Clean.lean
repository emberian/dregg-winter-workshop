-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Ran.Lives
import SolanaLift.Ran.CleanFrames
import SolanaLift.Ran.CleanReturn
import SolanaLift.Whole.Deployment
import SolanaLift.Vault.CleanHistory

/-!
# The history of `vault_node.so` on Solana

The image is the one written by `SolanaLiftVaultNode`. The runtime supplies
the account tables and the results of the invocations. The vault supplies
the handler transitions and settlement checks.
-/

-- What is proved of the full image's handlers takes long to check, and nothing here rests on it: not `ProgramWorld`, `ProgramLife`, `RecordsKept`, `ToldKept` or `Accepted`,
-- through one of which every sweep over those handlers comes.
assert_not_exists SolanaLift.Vault.StandsWith SolanaLift.Vault.asksFirst SolanaLift.Vault.Right SolanaLift.Vault.Settle.Telling SolanaLift.Vault.OurVault

namespace SolanaLift.Ran
open SolanaLift.Asm SolanaLift.Vault SolanaLift.Layout
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

theorem clean_life_of_history {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}
    {xs : List Event} {now : Nat} {B : Svm.Pubkey → Svm.Account}
    (built : Clean.build = .ok out) (own : I ≠ Svm.Pubkey.systemProgram)
    (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) (h : History out Q I Vs xs now B) :
    Life anyDay keccak Q (dgK I) Vs out (xs.map Event.past) now (worldOf B) ∧
      Fit B ∧ (B Svm.Pubkey.sysvarInstructions).owner ≠ I :=
  life_of_history_v3 (Clean.clean_loaded built).version own apart h

/-- The execution history supplies both heap footprints. No guest-memory
agreement across a call is assumed of the token program. -/
theorem clean_frames {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}
    {xs : List Event} {now : Nat} {B : Svm.Pubkey → Svm.Account}
    (built : Clean.build = .ok out) (own : I ≠ Svm.Pubkey.systemProgram)
    (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) (h : History out Q I Vs xs now B) :
    ∀ x ∈ xs, Clean.Framed x.course.runtime := by
  induction h with
  | deployed => simp
  | between _ _ _ _ _ ih => exact ih
  | @transaction xs clock B _ env tx writable t cu fuel now l _ _ _ native loader ok log fair _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have mem := List.mem_reverse.mp hc
      have story := (told_all loader own apart tx writable fuel 0 t cu l ⟨rfl, native⟩ log ok).1
      obtain ⟨_, set, done⟩ := story_mem story c mem
      have fc := fair c mem
      obtain ⟨_, _, w⟩ := went (x := ⟨B, c⟩) (Clean.clean_loaded built).version fc set done
      intro tidy
      refine ⟨tidy, ?_, ?_⟩
      · intro g m n b k F few call
        exact recorded_frame w.older fc.clean fc.careful.hashed F few call
      · intro g m r _ call
        exact returned_frame w.older fc.clean fc.careful.hashed call
    · exact ih x hx

#assert_std_axioms clean_life_of_history clean_frames

end SolanaLift.Ran

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault Dsig.Piop
open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

variable {E ι M : Type} [LawfulIntegralDomain E]

/-- Only the deployment and runtime premises of the custody history.
No proof of a port or execution of a full-image handler is required. -/
structure CleanAssumes (d : Deployment E ι M) : Prop where
  emitted : Clean.build = .ok d.setup.file
  program_ : d.setup.program ≠ Dg.zero
  instructions : d.setup.Apart (Ran.dgK Svm.Pubkey.sysvarInstructions)
  happened : Ran.History d.setup.file d.setup.asked d.address d.setup.vaults d.history d.setup.now d.bank

variable {d : Deployment E ι M}

/-- The runtime history gives a deployment with the actual Solana key, bank
and logged events. Its last bank still fits the machine and cannot place
the instructions sysvar under the deployment's control. -/
theorem CleanAssumes.of_history (built : Clean.build = .ok d.setup.file)
    (different : d.address ≠ Svm.Pubkey.systemProgram)
    (aside : ¬ Ran.Ours d.setup.asked d.address d.setup.vaults Svm.Pubkey.sysvarInstructions)
    (log : Ran.History d.setup.file d.setup.asked d.address d.setup.vaults d.history d.setup.now d.bank) :
    CleanAssumes d ∧ Ran.Fit d.bank ∧ (d.bank Svm.Pubkey.sysvarInstructions).owner ≠ d.address := by
  have key : Ran.dgK d.address ≠ Dg.zero :=
    fun eq => different (Ran.dgK_inj (eq.trans Ran.dgK_zero.symm))
  have free : d.setup.Apart (Ran.dgK Svm.Pubkey.sysvarInstructions) :=
    Classical.byContradiction (fun taken => aside taken)
  have valid : CleanAssumes d := ⟨built, key, free, log⟩
  exact ⟨valid, (Ran.clean_life_of_history built different aside log).2⟩

/-- Substituting the system program for the deployed vault falsifies the history premises. -/
#tooth clean_not_system : d.address = Svm.Pubkey.systemProgram → ¬ CleanAssumes d := by
  intro wrong h
  exact h.program_ ((congrArg Ran.dgK wrong).trans Ran.dgK_zero)

theorem CleanAssumes.life (a : CleanAssumes d) : d.setup.CleanLife :=
  ⟨a.emitted, (Ran.clean_life_of_history a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero)) (fun h => h a.instructions) a.happened).1⟩

/-- Every recorded run of this deployment is one of the seven custody
transitions. Its accounts after settlement contain the advanced root. -/
theorem solana_squared_clean_history (a : CleanAssumes d) :
    Clean.History d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults d.setup.runs d.setup.now := by
  refine Clean.history_of_life a.emitted a.life.life ?_
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (show r ∈ d.history.map Ran.Event.past from hr)
  exact Ran.clean_frames a.emitted (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) a.happened x hx

/-- Consecutive settlements on one vault in the recorded history cannot
use a receipt with the same pre-root, even across intervening bank steps. -/
theorem CleanAssumes.no_replay (a : CleanAssumes d)
    {front back : List Past_} {newer older : Past_}
    (adj : d.setup.runs = front ++ newer :: older :: back)
    {v x y : Dg} (first : Clean.Settlement d.setup.program older v x)
    (second : Clean.Settlement d.setup.program newer v y) :
    Clean.wordsAt (newer.before y) 168 ≠ Clean.wordsAt (older.before x) 168 :=
  Clean.no_adjacent_replay a.life.life adj first second

#assert_std_axioms CleanAssumes.of_history clean_not_system CleanAssumes.life solana_squared_clean_history CleanAssumes.no_replay

end SolanaLift.SolanaSquared.Whole
