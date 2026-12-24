-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Lives
import SolanaLift.Whole.Deadline

/-!
# What a user of SolanaSquared has, of what happened on Solana

One statement (`solana_squared_holds`). A `Deployment` is a program on Solana and what became of it: the transactions that the specification of Solana's runtime (`Svm`) ran with success, the runs of the program in them, and all accounts.
`Assumes` is what is taken for granted; of the program's runs it says that they were of the emitted file, and not that they were runs of the model that the file's proofs are about, for that follows (`Assumes.supposed`).
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open Dsig.Piop

set_option autoImplicit false

/-- **A deployment of SolanaSquared, and what happened since**, in the words of the specification of Solana's runtime. -/
structure Deployment (E ι M : Type) [LawfulIntegralDomain E] where
  /-- All that is not about Solana, and Solana from now on. Its address, runs and accounts are not read. -/
  base : Setup E ι M
  address : Svm.Pubkey
  /-- The runs of the program so far, the last first, and the account that there is at each address. -/
  history : List Ran.Event
  bank : Svm.Pubkey → Svm.Account

section
variable {E ι M : Type} [LawfulIntegralDomain E]

/-- The same, as the program's proofs have it: Solana's own runtime as a function of what a program shows it, its Keccak-256, and each run and each account in their words. -/
noncomputable def Deployment.setup (d : Deployment E ι M) : Setup E ι M :=
  { d.base with program := Ran.dgK d.address, day := Ran.anyDay, keccak := Ran.keccak, runs := d.history.map Ran.Event.past, world := Ran.worldOf d.bank }

variable [DecidableEq E] {d : Deployment E ι M}

/-- **All that is taken for granted.** `happened` is a history of transactions, each run by the specification of Solana's runtime, in which the program's account holds the emitted file; what else is asked of it is in `Ran.Fair` and
`Ran.History`, a field for each thing. The rest are the fields of `Grants`. -/
structure Assumes (d : Deployment E ι M) : Prop extends Grants d.setup where
  happened : Ran.History d.setup.file d.setup.asked d.address d.setup.vaults d.history d.setup.now d.bank
  /-- The account of a transaction's own instructions is no vault's and no record's. -/
  instructions : d.setup.Apart (Ran.dgK Svm.Pubkey.sysvarInstructions)

/-- **The runs of the program were runs of the model that its proofs are about.** -/
theorem Assumes.supposed (a : Assumes d) : Supposed d.setup :=
  { a.toGrants with life := (Ran.life_of_history a.emitted (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero)) (fun h => h a.instructions) a.happened).1 }

/-- **What a user of SolanaSquared has**, whoever sent whatever: the vault is safe, what it settled is final, and what is theirs they have out alone; or one of four things happened that nobody is known to be able to bring about. -/
theorem solana_squared_holds (a : Assumes d) : Broke d.setup ∨ Holds d.setup := holds_of_life a.supposed
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.solana_squared_holds
