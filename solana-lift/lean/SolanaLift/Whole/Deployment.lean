-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Proof
import SolanaLift.Vault.Clean
import SolanaLift.Ran.History
import PanZk.Zkvm.Samasika.CertifiedRule

/-!
# A deployment, and what became of it

`Setup` is a deployment in the words of the program's proofs, `Deployment` one in those of the specification of Solana's runtime, and `Deployment.setup` the first of the second. They are data, and of any file. What the full image's
vaults have in one is `Whole/Statement` and `Whole/Solana`; what those of the seven-instruction image have is `Whole/Clean`, of `Setup.CleanLife`.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Action native AllHomed Deposit)
open PanZk.Zkvm.SolanaSquared.Book (Asked Dg Native Vault Under Moves Port Acts Since Permutation Broken bookCfg bookCfg_ok rootOf still amt slot out nar port_reached ChainIn chain inBlocks inBlocks_inj chain_eq)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika (Block ssqParams)
open PanZk.Zkvm.Samasika.Finality (Net Votes Statement SignsAhead certified_blocks_agree signsAhead_ruled)
open Dsig.Piop

set_option autoImplicit false

/-- **The producers of blocks above a certified one**, with the facts that `CertifiedRun.theorem2_ssq_shown` counts by: that their blocks are chained and drawn as the rule says (`drawn`), that no two blocks
hashed among them have one digest (`records`), and what the lottery gives with a probability that `MarginNumbers` counts, a pivot in every 22,118 slots and in each window fewer slots off the rules than isolated ones on
them (`pivots`, `floor`). -/
structure Producers where
  name : List Block → Dg
  seed : Dg
  stakes : Dg
  wins : PanZk.Zkvm.Samasika.Wins
  upto : Nat
  forks : Nat → List Block → List Block → PanZk.Zkvm.Samasika.ForkCert
  Q : Asked
  run : PanZk.Zkvm.Samasika.Finality.CertifiedRun Block.slot wins PanZk.Zkvm.Samasika.designDelay upto (PanZk.Zkvm.Samasika.betterShown ssqParams turbo name seed stakes forks)
  drawn : PanZk.Zkvm.Samasika.Drawn ssqParams name run.cert run.after
  records : PanZk.Zkvm.Samasika.Records ssqParams turbo Q name seed stakes run.cert forks run.after
  start : Nat
  late : PanZk.Zkvm.Samasika.label Block.slot run.cert ≤ start
  soon : start ≤ PanZk.Zkvm.Samasika.label Block.slot run.cert + 49152
  pivots : PanZk.Zkvm.Samasika.Pivots (wins.after (PanZk.Zkvm.Samasika.label Block.slot run.cert) run.from_) PanZk.Zkvm.Samasika.designDelay 22118 start upto
  floor : PanZk.Zkvm.Samasika.ForkFloor ssqParams (wins.after (PanZk.Zkvm.Samasika.label Block.slot run.cert) run.from_) PanZk.Zkvm.Samasika.designDelay 22118 start upto

/-- **A deployment of SolanaSquared, and all that happened since.** Data: what is asked of it is `Supposed`. Only the producers come with
their facts, for the statement about them is of a run that has them. -/
structure Setup (E ι M : Type) [LawfulIntegralDomain E] where
  /-- The program: its file, its address, and the runtime on the day it was deployed. -/
  file : Assembled
  program : Dg
  day : Runtime
  /-- The addresses of the vaults that there are, and the one that this is about. -/
  vaults : Dg → Prop
  vault : Dg
  /-- Every run of the program so far, the last first; the present slot; and all accounts of Solana. -/
  runs : List Past_
  now : Nat
  world : World
  /-- The runtime that there is at each slot from now on, the machine that asks it, and what a byte's place on the chain costs then. -/
  later : Nat → Runtime
  machine : Nat → SyscallHandler
  rate : UInt64
  years : UInt64
  /-- Keccak, as the runtime has it, and the blocks that the ledger's own hash was asked of: in the runs so far, for the settled state, and for what holders may still show of it. -/
  keccak : List UInt8 → Nat → UInt64
  asked : Asked
  /-- The ledger: the name it goes by in what is signed, and the entries of its queue. -/
  instance_ : Dg
  queue : List Deposit
  /-- What L1 reads for a claim of a batch: of keys, and of the messages `M` that it carries out itself. -/
  reads : Native M
  /-- How the ledger names Solana's accounts, and what it keeps of one. -/
  name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key
  reading : Reading
  /-- What the vault reads of the key of an account that leaves a frozen vault. It carries out no message there. -/
  native : Native Unit
  /-- The permutation of the closed step book's own hash. -/
  perm : Permutation
  /-- What L1 checks a last proof by, and the proofs that it took for this vault. -/
  room : Room E
  checks : List (Check E (Evident M))
  /-- The stakers: their tables and signatures, who of them is off the rules, their votes; the state after each block; and the producers. -/
  net : Net ι Block
  off : ι → Bool
  votes : Statement Block → Votes ι (List Block)
  stateOf : List Block → Dg
  producers : Dg → Producers

section
variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] (s : Setup E ι M)

/-- No vault has this address and no record of one's. -/
abbrev Setup.Apart (k : Dg) : Prop := Nowhere s.day s.asked s.program s.vaults k

/-- A life of the seven-instruction program, on the runs and accounts
of this same deployment. Its emitter is `SolanaLiftVaultNode`. -/
structure Setup.CleanLife : Prop where
  emitted : Clean.build = .ok s.file
  life : Life s.day s.keccak s.asked s.program s.vaults s.file s.runs s.now s.world

end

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

end

end SolanaLift.SolanaSquared.Whole

namespace SolanaLift.SolanaSquared.Whole.Packet
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

/-- An actual execution of this particular element of the vault history. -/
def Machine (day : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (Vs : Dg → Prop)
    (out : Assembled) (r : Past_) (h : SyscallHandler) (j v : VmState) : Prop :=
  Host day r.runtime K I h r.slot ∧ Entry j ∧ j.mem = r.input ∧ (∃ k, Accepts out.prog h k j v) ∧
    ∀ {m : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks r.runtime r.input m →
      Began r.input m c A L D l → Turn day r.runtime K I Vs Q r.before r.after m v.mem c A D l

theorem machine_of_member {day K Q I Vs out rs now W r} (life : Life day K Q I Vs out rs now W)
    (mem : r ∈ rs) : ∃ h j v, Machine day K Q I Vs out r h j v := by
  induction life with
  | deployed => cases mem
  | other _ _ _ _ _ _ ih => exact ih mem
  | ran _ _ host en _ ran turn _ ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst r
      exact ⟨_, _, _, host, en, rfl, ⟨_, ran⟩, turn⟩
    · exact ih later

end SolanaLift.SolanaSquared.Whole.Packet
