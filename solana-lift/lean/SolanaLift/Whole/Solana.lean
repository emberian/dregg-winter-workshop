-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Lives
import SolanaLift.Whole.Deadline
import Dsig.Tooth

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

/-- A funded executable under the direct BPF loader. This is the loader
whose program bytes are precisely the account data. -/
structure Installed (out : Assembled) (I : Svm.Pubkey) (B : Svm.Pubkey → Svm.Account) : Prop where
  owner : (B I).owner = Svm.Pubkey.bpfLoader
  executable : (B I).executable = true
  funded : 0 < (B I).lamports
  bytes : (B I).data = out.elf

section
open SolanaLift.Ran SolanaLift.Vault.Life SolanaLift.Vault.Crossing
open PanZk.Zkvm.SolanaSquared.Book (Asked)
variable (out : Assembled) (Q : Asked) (I : Svm.Pubkey) (Vs : Dg → Prop)

/-- Keep the installation at every bank boundary, including transactions
which log no vault calls and changes between transactions. -/
inductive InstalledHistory : List Event → Nat → (Svm.Pubkey → Svm.Account) → Prop where
  /-- The day it was deployed: it owned no account, and nobody had one at an address of its vaults' records. -/
  | deployed {B : Svm.Pubkey → Svm.Account} (now : Nat) (fit : Fit B) (none_ : ∀ k, (B k).owner ≠ I)
      (free : ∀ V, Vs V → ∀ (t : Kind) (n : Nat) k, At anyDay Q (dgK I) V t n (dgK k) → (B k).owner = Svm.Pubkey.systemProgram)
      (installed : Installed out I B) : InstalledHistory [] now B
  /-- **A transaction went through**: the specification ran its instructions, from a table with the accounts that it names, and `l` are the program's runs in it. -/
  | transaction {xs : List Event} {clock : Nat} {B : Svm.Pubkey → Svm.Account} (was : InstalledHistory xs clock B) {env : Svm.ExecEnv} {tx : Svm.Txn} {writable : Array Bool} {t : Svm.TxnCtx} {cu fuel now : Nat} {l : List Course}
      (on : clock ≤ now) (slot : ∀ c ∈ l, c.clock.slot = now)
      (listed : ∀ (i : Nat) (k : Svm.Pubkey), t.keys[i]? = some k → t.accounts[i]? = some (B k)) (native : Svm.SystemNative t) (loader : Svm.Pubkey.nativeLoader ∉ t.keys)
      (enough : tx.instrs.size ≤ fuel) (went : (Svm.runInstructions env tx writable t cu 0 fuel).status = .ok ()) (log : LogAll I (Ours Q I Vs) env tx writable t cu 0 fuel l) (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
      (fit : Fit (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B)) (told : (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B Svm.Pubkey.sysvarInstructions).owner ≠ I)
      (installed : Installed out I (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B)) :
      InstalledHistory (l.reverse.map (⟨B, ·⟩) ++ xs) now (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B)
  /-- Between transactions: fees are taken and paid, sysvars are written, accounts without lamports are gone. -/
  | between {xs : List Event} {clock now : Nat} {B B' : Svm.Pubkey → Svm.Account} (was : InstalledHistory xs clock B) (on : clock ≤ now) (fit : Fit B') (aside : ∀ k, Aside I (Ours Q I Vs) k (B k) (B' k))
      (told : (B' Svm.Pubkey.sysvarInstructions).owner ≠ I) (installed : Installed out I B') : InstalledHistory xs now B'

variable {out Q I Vs} {xs : List Event} {clock : Nat} {B : Svm.Pubkey → Svm.Account}

/-- Forgetting the installation assertions gives exactly the transaction
history consumed by the runtime simulation. -/
theorem InstalledHistory.history (h : InstalledHistory out Q I Vs xs clock B) :
    Ran.History out Q I Vs xs clock B := by
  induction h with
  | deployed now fit none_ free _ => exact .deployed now fit none_ free
  | @transaction xs clock B was env tx writable t cu fuel now l on slot listed native loader enough went log fair fit told _ ih =>
    exact .transaction (tx := tx) (fuel := ⟨fuel, enough⟩) ih on slot listed native loader went log fair fit told
  | between was on fit aside told _ ih => exact .between ih on fit aside told

theorem InstalledHistory.resident (h : InstalledHistory out Q I Vs xs clock B) :
    Installed out I B ∧ ∀ x ∈ xs, Installed out I x.bank := by
  induction h with
  | deployed now fit none_ free installed => exact ⟨installed, by simp⟩
  | transaction was on slot listed native loader enough went log fair fit told installed ih =>
    refine ⟨installed, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with new | old
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 new
      exact ih.1
    · exact ih.2 x old
  | between was on fit aside told installed ih => exact ⟨installed, ih.2⟩

#tooth tooth_missing_program : ∀ {I out Q Vs xs clock},
    ¬ InstalledHistory out Q I Vs xs clock (fun _ => Svm.emptyAccount) := by
  intro I out Q Vs xs clock h
  exact Bool.false_ne_true h.resident.1.executable

#assert_std_axioms InstalledHistory.history InstalledHistory.resident tooth_missing_program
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

variable [DecidableEq E] {d : Deployment E ι M}

/-- **All that is taken for granted.** `happened` is a history of transactions, each run by the specification of Solana's runtime, in which the program's account holds the emitted file; what else is asked of it is in `Ran.Fair` and
`Ran.History`, a field for each thing. The rest are the fields of `Grants`. -/
structure Assumes (d : Deployment E ι M) : Prop extends Grants d.setup where
  happened : InstalledHistory d.setup.file d.setup.asked d.address d.setup.vaults d.history d.setup.now d.bank
  /-- The account of a transaction's own instructions is no vault's and no record's. -/
  instructions : d.setup.Apart (Ran.dgK Svm.Pubkey.sysvarInstructions)

/-- **The runs of the program were runs of the model that its proofs are about.** -/
theorem Assumes.supposed (a : Assumes d) : Supposed d.setup :=
  { a.toGrants with life := (Ran.life_of_history a.emitted (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero)) (fun h => h a.instructions) a.happened.history).1 }

/-- For each extension of the model, identify its actual accepted machine
run. A signed submission can be checked against the entry of this run and
its individual system calls. It need not supply any successful VM result.
The other input route is an independently replayed VM trace. -/
def Deployment.Delivers (d : Deployment E ι M) : Prop :=
  ∀ t ns data (post : World → Prop), d.setup.Does t ns data post →
    ∃ W h j v,
      let r : Past_ := ⟨d.setup.world, W, t, d.setup.later t, inputOf d.setup.world d.setup.program ns data⟩
      Life d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults d.setup.file
        (r :: d.setup.runs) t W ∧ post W ∧
      Packet.Machine d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults d.setup.file r h j v ∧
      ∀ (bank : Svm.SlotBank) (raw : ByteArray), bank.get = d.bank → bank.slot = t →
        (Packet.Supplied bank raw d.setup.file h j d.setup.program ns data d.setup.world ∨
         Packet.Available bank raw d.setup.program ns data d.setup.world W) →
        ∃ p next, Packet.prepare bank raw = some p ∧ p.bank = bank ∧ p.raw = raw ∧
          p.Names d.setup.program ns data ∧ p.Committed next d.setup.world W ns ∧
          ∀ to n cost sign write, Passed.new to sign write ∈ ns → d.setup.Gets to n cost W →
            (d.bank (Ran.keyOfDg to)).lamports + n ≤ (next.get (Ran.keyOfDg to)).lamports + cost

theorem Deployment.delivers (d : Deployment E ι M) (a : Assumes d) : d.Delivers := by
  rintro t ns data post ⟨W, life, after⟩
  obtain ⟨h, j, v, machine⟩ := Packet.machine_of_member life List.mem_cons_self
  refine ⟨W, h, j, v, life, after, machine, fun bank raw same _ request => ?_⟩
  have available := request.elim (Packet.available machine) id
  have fit := (Ran.life_of_history a.emitted (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero)) (fun h => h a.instructions) a.happened.history).2.1
  have before : Ran.ShowsW d.setup.world bank.get := by rw [same]; exact Ran.worldOf_shows fit
  obtain ⟨p, next, packet, here, bytes, names, c⟩ := Packet.submitted before available
  refine ⟨p, next, packet, here, bytes, names, c, fun to n cost sign write named gets => ?_⟩
  rw [← same, ← here]
  exact c.pays (s := d.setup) named gets

/-- The installed bytes and the transactions proved from this bank. The
ledger conclusions can fail only with one of the stated exceptions. -/
theorem solana_squared_holds (a : Assumes d) :
    Installed d.setup.file d.address d.bank ∧
    (∀ x ∈ d.history, Installed d.setup.file d.address x.bank) ∧
    (Broke d.setup ∨ Holds d.setup ∧ d.Delivers) := by
  obtain ⟨now, past⟩ := a.happened.resident
  exact ⟨now, past, (holds_of_life a.supposed).imp_right fun h => ⟨h, d.delivers a⟩⟩

#assert_std_axioms Deployment.delivers
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.solana_squared_holds
