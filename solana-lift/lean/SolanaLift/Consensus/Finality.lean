import SolanaLift.Consensus.Step
import Solana.Step
import Solana.Root
import Solana.Consensus
import Solana.AlpenglowBlock
import Solana.SlotReceipt
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Svm's execution of a chain of blocks, finalized, is what a receipt states

The runtime specification runs a chain of blocks with `Svm.executeBlocks b h sched`: each block on
a child of the bank the previous one left, from a finished bank `b` whose bank hash `h` the
verifier trusts. This module joins that run to the chain statement (`Solana.Chain`) and to
consensus (`Solana.Consensus`):

* `chain_of_run`: the run is a `Chain.Chain` from `b` to the last bank it reaches, whose blocks
  are Svm's blocks (`Runs`): at every bank the signature count and blockhash Svm hashed, and a
  change table that is exactly the accounts Svm changed (`Changes`), each as its address, account
  before and account after (`Step.changeAt`). Every write of a slot is in it: fees, sysvars,
  rewards, the epoch transition, the footer (`SolanaLift.Consensus.Step.executeBlock_step`).
* `executeBlocks_finalized`: with evidence that finalizes the run's last bank hash at a slot under
  a consensus regime, the run is a receipt finalized by that evidence (`Consensus.Finalized`).
* `finalized_is_execution`: when the two pieces of evidence agree, ANY receipt from the checkpoint
  finalized at that slot, with as many banks, removes and adds at every bank exactly the account images Svm's
  execution changed, unless an explicit SHA-256 collision or lattice relation is exhibited.
* `finalized_roots_are_execution`: the same for a receipt over BLAKE3 root records
  (`Solana.Root.Chain`, what the bank step with tree openings proves, `Solana.OpenStep`): its
  records are the root records of Svm's changed images, up to a SHA-256 collision, a lattice
  relation between root records, or a BLAKE3 compression collision.
* `received_roots_are_execution`: the same for Alpenglow as a receiver runs it. The receiver
  evaluates `Votor.receive (AlpenglowBlock.runChecks w)` on a certificate, the epoch's voters and an
  opening `w` of the certified BlockId (`blsVerify` on every aggregate, the opening computed), and a
  receipt over root records ends at the bank hash it returns; when Svm's run from the checkpoint is
  finalized at that slot, the receipt states Svm's changes, under Alpenglow's premises
  (`AlpenglowBlock.alpenglow_safe`: functional succession, the Votor fault bound with honest
  notarization, no collision of SHA-256 truncated to 20 bytes).

Who discharges each hypothesis:
* `run`: Svm's execution of the blocks, the statement's subject.
* `finished`, `noFork₀`, `sig₀`, `size₀`, `trusted`: the checkpoint. The verifier holds one bank
  hash (`trusted`) and takes it to be a finished bank's hash of a slot crossing no hard fork, with
  a `u64` signature count and a 2048-byte lattice hash; the loader checks the last three for a
  captured bank.
* `within` (`Limits` per block): the loader, as in `executeBlock_step`.
* `fin`: that the cluster finalized, at this slot, the bank hash that Svm's own run of the blocks comes
  to (`(final b h os).hash`). No receiver can check it, for none runs the blocks. It says that the
  specification and the cluster agree on this slot's hash, and the evidence for it is a replay of that
  slot. What a receiver does check is that its receipt's own last hash is finalized: `fin'`, and for
  Alpenglow `received`. So these theorems turn agreement on one hash into agreement on every account.
* `safe`: that the evidence of Svm's run and the receipt's evidence agree (`Regime.Agree`), the
  consensus assumption of those two, by `Consensus.signed_safe`, `Consensus.tower_safe` or
  `Consensus.alpenglow_safe`.
-/

namespace SolanaLift.Consensus.Finality

open SolanaLift.Consensus.Step (changeAt executeBlock_step bankHash_noFork)
open SolanaLift.Consensus.Track (Tracks)
open Solana.Chain (State Block Chain Checkpoint OpensWith Relation delta chain_append)
open Solana.Consensus (Regime)
open PanZk.Passkey (sha256)
open PanZk.Solana.Blake3 (compChain)

set_option autoImplicit false

/-- A finished Svm bank with bank hash `h`, as the chain statement's state. -/
def stateOf (b : Svm.SlotBank) (h : ByteArray) : State := ⟨Sha256.bytes h, BankHash.lanes b.lthash⟩

/-- `cs` is exactly the accounts whose account differs between `b` and `b'`. -/
def Changes (b b' : Svm.SlotBank) (cs : List PanZk.Solana.Change) : Prop :=
  ∀ c, c ∈ cs ↔ ∃ k, b'.account k ≠ b.account k ∧ c = changeAt b b' k

/-- The limits Agave enforces and Svm does not state, for one block run on a child of `b` at
`slot` with outcome `o` (the hypotheses of `executeBlock_step` beside the run and the size). -/
structure Limits (b : Svm.SlotBank) (slot : Nat) (blk : Svm.Block) (o : Svm.BlockOutcome) : Prop where
  noFork : ∀ f ∈ b.hardForks, ¬ (b.slot < f.1 ∧ f.1 ≤ slot)
  last : blk.blockhash.size = 32
  sig : o.bank.signatureCount < 2 ^ 64
  fits : ∀ k a, o.bank.account k ≠ b.account k → (b.account k = some a ∨ o.bank.account k = some a) →
    a.lamports < 2 ^ 64 ∧ a.data.size ≤ PanZk.Solana.maxData
  few : ∀ K : List Svm.Pubkey, K.Nodup → (∀ k ∈ K, o.bank.account k ≠ b.account k) → K.length ≤ 65536

/-- The limits of every block of a run, each against the bank it runs on. -/
def Within : Svm.SlotBank → List (Nat × Svm.Block) → List Svm.BlockOutcome → Prop
  | b, (slot, blk) :: rest, o :: os => Limits b slot blk o ∧ Within o.bank rest os
  | _, [], [] => True
  | _, _, _ => False

/-- A missing or extra outcome cannot pass the per-block limits. -/
#tooth tooth_within_wrong_count : ∀ {b : Svm.SlotBank} {sched : List (Nat × Svm.Block)}
    {os : List Svm.BlockOutcome}, sched.length ≠ os.length → ¬ Within b sched os := by
  intro b sched
  induction sched generalizing b with
  | nil =>
    intro os ne within
    cases os with
    | nil => exact ne rfl
    | cons _ _ => exact within
  | cons pair rest ih =>
    obtain ⟨slot, blk⟩ := pair
    intro os ne within
    cases os with
    | nil => exact within
    | cons o os => exact ih (b := o.bank) (os := os) (fun h => ne (congrArg Nat.succ h)) within.2

/-- The state a run ends at: the last outcome's bank and hash, or the start if there is none. -/
def final (b : Svm.SlotBank) (h : ByteArray) : List Svm.BlockOutcome → State
  | [] => stateOf b h
  | o :: os => final o.bank o.bankHash os

/-- The chain statement's blocks are Svm's: at every bank, the signature count and blockhash Svm
hashed and exactly the accounts Svm changed. -/
def Runs : Svm.SlotBank → List (Nat × Svm.Block) → List Svm.BlockOutcome → List Block → Prop
  | _, [], [], [] => True
  | b, (_, blk) :: rest, o :: os, x :: xs =>
    x.signatures = UInt64.ofNat o.bank.signatureCount ∧ x.last = Sha256.bytes blk.blockhash ∧
      Changes b o.bank x.changes ∧ Runs o.bank rest os xs
  | _, _, _, _ => False

theorem Runs.length : ∀ {b : Svm.SlotBank} {sched : List (Nat × Svm.Block)} {os : List Svm.BlockOutcome}
    {xs : List Block}, Runs b sched os xs → xs.length = os.length
  | _, [], [], [], _ => rfl
  | _, _ :: _, _ :: _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    exact Runs.length h.2.2.2
  | _, [], _ :: _, _, h | _, [], [], _ :: _, h | _, _ :: _, [], _, h | _, _ :: _, _ :: _, [], h =>
    h.elim

/-- Construct the first receipt block from the executed child. The same change
table witnesses the per-account specification and the lattice transition. The
size, hard fork and change limits are exactly the checks of the block loader. -/
theorem single_run {b : Svm.SlotBank} {h : ByteArray} {slot : Nat} {blk : Svm.Block}
    {o : Svm.BlockOutcome} (run : Svm.executeBlock (b.child h slot) blk = .ok o)
    (size : b.lthash.size = 2048)
    (noFork : ∀ f ∈ b.hardForks, ¬ (b.slot < f.1 ∧ f.1 ≤ slot))
    (last : blk.blockhash.size = 32) (sig : o.bank.signatureCount < 2 ^ 64)
    (fits : ∀ k a, o.bank.account k ≠ b.account k → (b.account k = some a ∨ o.bank.account k = some a) →
      a.lamports < 2 ^ 64 ∧ a.data.size ≤ PanZk.Solana.maxData)
    (few : ∀ K : List Svm.Pubkey, K.Nodup → (∀ k ∈ K, o.bank.account k ≠ b.account k) → K.length ≤ 65536) :
    ∃ x : Block, Runs b [(slot, blk)] [o] [x] ∧
      Chain (stateOf b h) [x] (stateOf o.bank o.bankHash) := by
  obtain ⟨cs, mem, step⟩ := executeBlock_step b h slot blk o run noFork size last sig fits few
  exact ⟨⟨UInt64.ofNat o.bank.signatureCount, Sha256.bytes blk.blockhash, cs⟩,
    ⟨rfl, rfl, mem, trivial⟩, Chain.snoc (Chain.nil _) (Solana.Step.step_of_table step)⟩

/-- The next run must start at the bank returned by the very first block. -/
theorem Runs.prepend {b : Svm.SlotBank} {slot : Nat} {blk : Svm.Block} {o : Svm.BlockOutcome}
    {x : Block} {rest : List (Nat × Svm.Block)} {os : List Svm.BlockOutcome} {xs : List Block}
    (first : Runs b [(slot, blk)] [o] [x]) (tail : Runs o.bank rest os xs) :
    Runs b ((slot, blk) :: rest) (o :: os) (x :: xs) :=
  ⟨first.1, first.2.1, first.2.2.1, tail⟩

/-- Changing the first receipt blockhash breaks agreement even when the
number of blocks, all signatures and all account images are unchanged. -/
#tooth tooth_runs_wrong_blockhash : ∀ {b : Svm.SlotBank} {slot : Nat} {blk : Svm.Block}
    {o : Svm.BlockOutcome} {x : Block} {rest os xs},
    x.last ≠ Sha256.bytes blk.blockhash →
    ¬ Runs b ((slot, blk) :: rest) (o :: os) (x :: xs) := by
  intro _ _ _ _ _ _ _ _ ne run
  exact ne run.2.1

/-- **A run of Svm is a chain of the chain statement.** From the state of the finished bank `b`
with hash `h` to the state the run ends at, through blocks that are Svm's (`Runs`). -/
theorem chain_of_run : ∀ (sched : List (Nat × Svm.Block)) (b : Svm.SlotBank) (h : ByteArray)
    (os : List Svm.BlockOutcome), Svm.executeBlocks b h sched = .ok os → b.lthash.size = 2048 →
    Within b sched os → ∃ xs : List Block, Runs b sched os xs ∧ Chain (stateOf b h) xs (final b h os)
  | [], b, h, os, run, _, _ => by
    simp only [Svm.executeBlocks, Except.ok.injEq] at run
    subst run
    exact ⟨[], trivial, Chain.nil _⟩
  | (slot, blk) :: rest, b, h, os, run, size, within => by
    simp only [Svm.executeBlocks, bind, Except.bind, pure, Except.pure] at run
    cases ho : Svm.executeBlock (b.child h slot) blk with
    | error e => simp [ho] at run
    | ok o =>
      cases hr : Svm.executeBlocks o.bank o.bankHash rest with
      | error e => simp [ho, hr] at run
      | ok os' =>
        simp only [ho, hr, Except.ok.injEq] at run
        subst run
        obtain ⟨lim, within'⟩ := within
        obtain ⟨x, first, step⟩ :=
          single_run (b := b) (h := h) (slot := slot) ho size lim.noFork lim.last lim.sig lim.fits lim.few
        have size' : o.bank.lthash.size = 2048 := (Tracks.executeBlock ho).size size
        obtain ⟨xs, runs, chain⟩ := chain_of_run rest o.bank o.bankHash os' hr size' within'
        exact ⟨x :: xs, first.prepend runs, chain_append step chain⟩

#assert_std_axioms tooth_within_wrong_count single_run Runs.prepend tooth_runs_wrong_blockhash chain_of_run

/-- The 32-byte inner hash opening the finished bank `b` at blockhash `bh`. -/
def finishedInner (b : Svm.SlotBank) (bh : ByteArray) : List UInt8 :=
  sha256 (Sha256.bytes b.parentBankHash ++
    PanZk.Solana.BankSlab.le64 (UInt64.ofNat b.signatureCount) ++ Sha256.bytes bh)

/-- The checkpoint opens to a finished bank: a bank hash of a slot crossing no hard fork is
`SHA-256` of `finishedInner b bh` and the bank's lattice vector. -/
theorem opens_of_finished {cp : Checkpoint} {b : Svm.SlotBank} {h bh : ByteArray}
    (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048)
    (trusted : cp.bank = Sha256.bytes h) : OpensWith cp (finishedInner b bh) (stateOf b h) := by
  refine ⟨trusted.symm, Solana.Chain.sha256_length _, ?_⟩
  rw [trusted, finished, bankHash_noFork b bh noFork₀,
    BankHash.bankHash_eq _ _ _ _ sig₀ size₀]
  rfl

/-- **Svm's run, finalized, is a finalized receipt.** When evidence `e` finalizes the run's last
bank hash at `slot` under the regime `r`, the run's blocks (`Runs`) are a receipt from the
checkpoint finalized by `e`. -/
theorem executeBlocks_finalized {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {r : Regime} {held : r.Held} {e : r.Evidence} {slot : Nat}
    (fin : r.Finalizes held e slot (final b h os).hash) :
    ∃ xs : List Block, Runs b sched os xs ∧
      Solana.Consensus.Finalized r held cp (finishedInner b bh) (stateOf b h) xs e slot := by
  obtain ⟨xs, runs, chain⟩ := chain_of_run sched b h os run size₀ within
  exact ⟨xs, runs, _, fin, opens_of_finished finished noFork₀ sig₀ size₀ trusted, _, chain, rfl⟩

/-- **A finalized receipt states Svm's execution.** Under a safe regime, every receipt from the
checkpoint finalized at `slot` with as many banks as Svm's run, where evidence finalizes the
run's last bank hash at `slot`, removes and adds at every bank exactly the account images of the
accounts Svm changed (`Runs`: `Changes`), unless two SHA-256 inputs hashed along the two receipts
collide or an explicit lattice relation between the two tables of some bank is exhibited. -/
theorem finalized_is_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {r : Regime} {held : r.Held} {e : r.Evidence} {slot : Nat}
    (fin : r.Finalizes held e slot (final b h os).hash)
    {inner : List UInt8} {s0 : State} {bs : List Block} {e' : r.Evidence}
    (receipt : Solana.Consensus.Finalized r held cp inner s0 bs e' slot) (safe : r.Agree held e e')
    (len : bs.length = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (x y : Block), xs[k]? = some x → bs[k]? = some y →
          delta y.changes = delta x.changes) ∨
        Dsig.CollisionIn sha256
          (Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs ++
            Solana.Chain.receiptInputs inner s0 bs) ∨
        ∃ k : Nat, ∃ x y : Block, xs[k]? = some x ∧ bs[k]? = some y ∧ Relation x.changes y.changes) := by
  obtain ⟨xs, runs, ours⟩ :=
    executeBlocks_finalized run finished noFork₀ sig₀ size₀ within trusted fin
  refine ⟨xs, runs, ?_⟩
  rcases Solana.Consensus.finalized_binds safe ours receipt (runs.length.trans len.symm) with
    all | c | rel
  · exact .inl fun k x y hx hy => (all k x y hx hy).symm
  · exact .inr (.inl c)
  · exact .inr (.inr rel)

/-- **A finalized receipt over root records states Svm's execution.** -/
theorem finalized_roots_are_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {r : Regime} {held : r.Held} {e : r.Evidence} {slot : Nat}
    (fin : r.Finalizes held e slot (final b h os).hash)
    {inner : List UInt8} {s0 s : State} {bs : List Solana.Root.Block}
    (o : OpensWith cp inner s0) (hc : Solana.Root.Chain s0 bs s)
    {e' : r.Evidence} (fin' : r.Finalizes held e' slot s.hash) (safe : r.Agree held e e')
    (len : bs.length = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
          Solana.Root.Same y (Solana.Root.block x)) ∨
        Dsig.CollisionIn sha256
          (Solana.Root.receiptInputs inner s0 bs ++
            Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs) ∨
        (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
          Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
        Dsig.CollisionIn compChain (xs.flatMap Solana.Root.blockBlake3Inputs)) := by
  obtain ⟨xs, runs, chain⟩ := chain_of_run sched b h os run size₀ within
  refine ⟨xs, runs, ?_⟩
  have same := safe.symm slot _ _ fin' fin
  exact Solana.Root.chain_binds_images o (opens_of_finished finished noFork₀ sig₀ size₀ trusted) hc
    chain (len.trans runs.length.symm) same

/-- **A received Alpenglow certificate makes a receipt state Svm's execution.** -/
theorem received_roots_are_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {ws : List Solana.AlpenglowBlock.Witness}
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition))
    (noCollision : ¬ Dsig.CollisionIn Solana.AlpenglowBlock.sha20 (ws.flatMap Solana.AlpenglowBlock.witnessInputs))
    {w : Solana.AlpenglowBlock.Witness} (hw : w ∈ ws)
    {c : Solana.Votor.Certificate} {f : Solana.Votor.Footer} {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c f = some t)
    {e : Solana.Votor.Certificate × Solana.Votor.Footer}
    (fin : (Solana.Consensus.alpenglow (Solana.AlpenglowBlock.opensTargetIn ws) transition).Finalizes held e t.slot
      (final b h os).hash)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition) s bad
            (e.1.signatures ++ c.signatures))
    {inner : List UInt8} {s0 s : State} {bs : List Solana.Root.Block}
    (o : OpensWith cp inner s0) (hc : Solana.Root.Chain s0 bs s)
    (ends : s.hash = PanZk.Passkey.beBytes 32 t.bank) (len : bs.length = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
          Solana.Root.Same y (Solana.Root.block x)) ∨
        Dsig.CollisionIn sha256
          (Solana.Root.receiptInputs inner s0 bs ++
            Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs) ∨
        (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
          Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
        Dsig.CollisionIn compChain (xs.flatMap Solana.Root.blockBlake3Inputs)) := by
  have fin' := Solana.AlpenglowBlock.run_finalizes transition hw (s := held.1) (changes := held.2) received
  rw [← ends] at fin'
  exact finalized_roots_are_execution run finished noFork₀ sig₀ size₀ within trusted fin o hc fin'
    (Solana.AlpenglowBlock.alpenglow_safe canonical noCollision discipline) len

/-- **A received slot receipt states Svm's execution of its block.** -/
theorem slot_is_execution (hE : Dsig.Bls12381.EndoG1) {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {ws : List Solana.AlpenglowBlock.Witness}
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {rh : Solana.SlotReceipt.Held} {r : Solana.SlotReceipt.SlotReceipt} {st : Solana.SlotReceipt.Statement}
    (hw : r.opening ∈ ws)
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition))
    (noCollision : ¬ Dsig.CollisionIn Solana.AlpenglowBlock.sha20 (ws.flatMap Solana.AlpenglowBlock.witnessInputs))
    (ok : Solana.SlotReceipt.receive rh r = some st) (parent : rh.parent = cp.bank)
    (cert : Dsig.Sidecar.Bls.Received st.payload
      (Solana.Consensus.keyTable (Solana.Votor.ranks rh.schedule) r.cert.notar.bits) st.signature)
    {s : PanZk.Solana.BankOpen.Shape} (hs : s.Ok) (hr : s.reads = 0)
    {w : Nat → BitVec 64} (bank : (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w)
    {e : Solana.Votor.Certificate × Solana.Votor.Footer}
    (fin : (Solana.Consensus.alpenglow (Solana.AlpenglowBlock.opensTargetIn ws) transition).Finalizes (rh.schedule, [])
      e st.target.slot (final b h os).hash)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition)
        rh.schedule [] s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition) s bad
            (e.1.signatures ++ r.cert.signatures))
    (len : 1 = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), [Solana.OpenStep.blockOf w s][k]? = some y →
          xs[k]? = some x → Solana.Root.Same y (Solana.Root.block x)) ∨
        Dsig.CollisionIn sha256
          (Solana.Root.receiptInputs
              (PanZk.Solana.BankStep.openInnerAt (PanZk.Solana.BankOpen.openBase s) w)
              (Solana.Step.parentState w) [Solana.OpenStep.blockOf w s] ++
            Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs) ∨
        (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, [Solana.OpenStep.blockOf w s][k]? = some y ∧
          xs[k]? = some x ∧ Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
        Dsig.CollisionIn compChain (xs.flatMap Solana.Root.blockBlake3Inputs)) := by
  obtain ⟨received, ⟨oh, xl, hx⟩, hc, ends, _⟩ := Solana.SlotReceipt.receive_sound hE ok cert hs hr bank
  have o : OpensWith cp (PanZk.Solana.BankStep.openInnerAt (PanZk.Solana.BankOpen.openBase s) w)
      (Solana.Step.parentState w) := ⟨oh.trans parent, xl, parent ▸ hx⟩
  exact received_roots_are_execution (held := (rh.schedule, [])) run finished noFork₀ sig₀ size₀ within
    trusted canonical noCollision hw received fin discipline o hc ends len

end SolanaLift.Consensus.Finality
