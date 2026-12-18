import SolanaLift.Consensus.Step
import Solana.Step
import Solana.Root
import Solana.Consensus
import Solana.AlpenglowBlock
import Solana.SlotReceipt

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
* `finalized_is_execution`: under a safe regime, ANY receipt from the checkpoint finalized at that
  slot, with as many banks, removes and adds at every bank exactly the account images Svm's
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
* `fin`: the evidence the receiver checks (votes or a certificate).
* `safe`: the consensus assumption, by `Consensus.signed_safe`, `Consensus.tower_safe` or
  `Consensus.alpenglow_safe`.
-/

namespace SolanaLift.Consensus.Finality

open SolanaLift.Consensus.Step (changeAt executeBlock_step bankHash_noFork)
open SolanaLift.Consensus.Track (Tracks)
open Solana.Chain (State Block Chain Checkpoint Opens Collision Relation delta chain_append)
open Solana.Consensus (Regime)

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
  | _, _, _ => True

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
        obtain ⟨cs, mem, step⟩ :=
          executeBlock_step b h slot blk o ho lim.noFork size lim.last lim.sig lim.fits lim.few
        have size' : o.bank.lthash.size = 2048 := (Tracks.executeBlock ho).size size
        obtain ⟨xs, runs, chain⟩ := chain_of_run rest o.bank o.bankHash os' hr size' within'
        let x : Block := ⟨UInt64.ofNat o.bank.signatureCount, Sha256.bytes blk.blockhash, cs⟩
        have first : Chain (stateOf b h) [x] (stateOf o.bank o.bankHash) :=
          Chain.snoc (Chain.nil _) (Solana.Step.step_of_table step)
        exact ⟨x :: xs, ⟨rfl, rfl, mem, runs⟩, chain_append first chain⟩

/-- The checkpoint opens to a finished bank: a bank hash of a slot crossing no hard fork is
`SHA-256` of a 32-byte inner hash and the bank's lattice vector. -/
theorem opens_of_finished {cp : Checkpoint} {b : Svm.SlotBank} {h bh : ByteArray}
    (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048)
    (trusted : cp.bank = Sha256.bytes h) : Opens cp (stateOf b h) := by
  refine ⟨trusted.symm, PanZk.Passkey.sha256 (Sha256.bytes b.parentBankHash ++
    PanZk.Solana.BankSlab.le64 (UInt64.ofNat b.signatureCount) ++ Sha256.bytes bh),
    Solana.Chain.sha256_length _, ?_⟩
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
    ∃ xs : List Block, Runs b sched os xs ∧ Solana.Consensus.Finalized r held cp xs e slot := by
  obtain ⟨xs, runs, chain⟩ := chain_of_run sched b h os run size₀ within
  exact ⟨xs, runs, _, fin, _, _, opens_of_finished finished noFork₀ sig₀ size₀ trusted, chain, rfl⟩

/-- **A finalized receipt states Svm's execution.** Under a safe regime, every receipt from the
checkpoint finalized at `slot` with as many banks as Svm's run, where evidence finalizes the
run's last bank hash at `slot`, removes and adds at every bank exactly the account images of the
accounts Svm changed (`Runs`: `Changes`), unless an explicit SHA-256 collision or an explicit
lattice relation between the two tables of some bank is exhibited. -/
theorem finalized_is_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {r : Regime} {held : r.Held} (safe : r.Safe held) {e : r.Evidence} {slot : Nat}
    (fin : r.Finalizes held e slot (final b h os).hash)
    {bs : List Block} {e' : r.Evidence} (receipt : Solana.Consensus.Finalized r held cp bs e' slot)
    (len : bs.length = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (x y : Block), xs[k]? = some x → bs[k]? = some y →
          delta y.changes = delta x.changes) ∨
        Collision ∨
        ∃ k : Nat, ∃ x y : Block, xs[k]? = some x ∧ bs[k]? = some y ∧ Relation x.changes y.changes) := by
  obtain ⟨xs, runs, ours⟩ :=
    executeBlocks_finalized run finished noFork₀ sig₀ size₀ within trusted fin
  refine ⟨xs, runs, ?_⟩
  rcases Solana.Consensus.finalized_binds safe ours receipt (runs.length.trans len.symm) with
    all | c | rel
  · exact .inl fun k x y hx hy => (all k x y hx hy).symm
  · exact .inr (.inl c)
  · exact .inr (.inr rel)

/-- **A finalized receipt over root records states Svm's execution.** A chain over BLAKE3 root
records (`Solana.Root.Chain`, what a bank step with tree openings proves) from an opening of the
checkpoint, ending at a bank hash that evidence `e'` finalizes at `slot`, with as many banks as
Svm's run, removes and adds at every bank the root records of exactly the images Svm's execution
changed (`Root.block`), unless a SHA-256 collision, a lattice relation between root records or a
BLAKE3 compression collision is exhibited. -/
theorem finalized_roots_are_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {r : Regime} {held : r.Held} (safe : r.Safe held) {e : r.Evidence} {slot : Nat}
    (fin : r.Finalizes held e slot (final b h os).hash)
    {s0 s : State} {bs : List Solana.Root.Block} (o : Opens cp s0) (hc : Solana.Root.Chain s0 bs s)
    {e' : r.Evidence} (fin' : r.Finalizes held e' slot s.hash) (len : bs.length = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
          Solana.Root.Same y (Solana.Root.block x)) ∨
        Collision ∨
        (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
          Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
        PanZk.Solana.Blake3.Collision) := by
  obtain ⟨xs, runs, chain⟩ := chain_of_run sched b h os run size₀ within
  refine ⟨xs, runs, ?_⟩
  have same := safe e' e slot _ _ fin' fin
  exact Solana.Root.chain_binds_images o (opens_of_finished finished noFork₀ sig₀ size₀ trusted) hc
    chain (len.trans runs.length.symm) same

/-- **A received Alpenglow certificate makes a receipt state Svm's execution.** The receiver runs
`Votor.receive` with `AlpenglowBlock.runChecks w` on the held schedules, a certificate and a footer,
and gets a target `t`; a receipt over root records from an opening of the checkpoint ends at the
bank hash `t` names. If Svm's run from the checkpoint, with as many banks, is finalized at `t`'s slot
by Alpenglow's regime (any evidence `e`), the receipt removes and adds at every bank the root records
of exactly the images Svm changed, unless a SHA-256 collision, a lattice relation between root
records or a BLAKE3 compression collision is exhibited.

Who discharges the hypotheses: `run` through `trusted` as in `finalized_roots_are_execution`;
`received` is what the receiver computes (`alpenglow-cert-emit` evaluates it on mainnet slots
482,658,308 and 482,658,395); `o`, `hc` are the receipt's proofs (`Solana.OpenStep.stepCircuit_step`,
chained by `Solana.Root`); `fin` is the consensus claim that Svm's run is the chain consensus
finalized; `canonical`, `discipline`, `noCollision` are Alpenglow's safety premises
(`AlpenglowBlock.alpenglow_safe`). -/
theorem received_roots_are_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition))
    (noCollision : ¬ Solana.AlpenglowBlock.Collision20)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition) s bad)
    {w : Solana.AlpenglowBlock.Witness} {c : Solana.Votor.Certificate} {f : Solana.Votor.Footer}
    {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c f = some t)
    {e : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Evidence}
    (fin : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Finalizes held e t.slot
      (final b h os).hash)
    {s0 s : State} {bs : List Solana.Root.Block} (o : Opens cp s0) (hc : Solana.Root.Chain s0 bs s)
    (ends : s.hash = PanZk.Passkey.beBytes 32 t.bank) (len : bs.length = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
          Solana.Root.Same y (Solana.Root.block x)) ∨
        Collision ∨
        (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
          Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
        PanZk.Solana.Blake3.Collision) := by
  have fin' := Solana.AlpenglowBlock.run_finalizes transition (s := held.1) (changes := held.2) received
  rw [← ends] at fin'
  exact finalized_roots_are_execution run finished noFork₀ sig₀ size₀ within trusted
    (Solana.AlpenglowBlock.alpenglow_safe canonical noCollision discipline) fin o hc fin' len

/-- **A received slot receipt states Svm's execution of its block.** The receiver of a slot's
receipt (`Solana.SlotReceipt.receive`) holding the epoch's schedule and a parent bank hash that is
the checkpoint's returns a statement `st`; the epoch's and the certificate's proofs are received on
its public inputs (`cert`) and a trace satisfies the bank step of shape `s` on its public words
(`bank`). If Svm's run of one block from the checkpoint is finalized at `st`'s slot by Alpenglow's
regime, the bank step removes and adds the root records of exactly the images Svm changed, unless a
SHA-256 collision, a lattice relation between root records or a BLAKE3 compression collision is
exhibited.

Who discharges the hypotheses: `run` through `trusted` and `fin` as in
`received_roots_are_execution`; `parent`: the receiver, which holds the checkpoint's bank hash as
its parent; `ok`: the receiver's evaluation (`slot-receive`, `panzk-zkvm` `solana_slot`); `cert`,
`bank`, `hs`, `hr`, `hE` as in `Solana.SlotReceipt.receive_sound` (the epoch and certificate proofs, the
bank step's proof on its emitted key, the key's emitter, `DsigReal.Bls12381Group.endoG1`);
`canonical`, `noCollision`, `discipline`: Alpenglow's safety premises (`AlpenglowBlock.alpenglow_safe`). -/
theorem slot_is_execution (hE : Dsig.Bls12381.EndoG1) {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {rh : Solana.SlotReceipt.Held} {r : Solana.SlotReceipt.SlotReceipt} {st : Solana.SlotReceipt.Statement}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition))
    (noCollision : ¬ Solana.AlpenglowBlock.Collision20)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition)
        rh.schedule [] s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition) s bad)
    (ok : Solana.SlotReceipt.receive rh r = some st) (parent : rh.parent = cp.bank)
    (cert : Dsig.Sidecar.Bls.Received st.payload
      (Solana.Consensus.keyTable (Solana.Votor.ranks rh.schedule) r.cert.notar.bits) st.signature)
    {s : List PanZk.Solana.BankOpen.Change} (hs : ∀ c ∈ s, c.WF) (hr : ∀ c ∈ s, c.read = none)
    {w : Nat → BitVec 64} (bank : (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w)
    {e : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Evidence}
    (fin : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Finalizes (rh.schedule, [])
      e st.target.slot (final b h os).hash)
    (len : 1 = os.length) :
    ∃ xs : List Block, Runs b sched os xs ∧
      ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), [Solana.OpenStep.blockOf w s][k]? = some y →
          xs[k]? = some x → Solana.Root.Same y (Solana.Root.block x)) ∨
        Collision ∨
        (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, [Solana.OpenStep.blockOf w s][k]? = some y ∧
          xs[k]? = some x ∧ Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
        PanZk.Solana.Blake3.Collision) := by
  obtain ⟨received, ⟨oh, x, xl, hx⟩, hc, ends, _⟩ := Solana.SlotReceipt.receive_sound hE ok cert hs hr bank
  have o : Opens cp (Solana.Step.parentState w) := ⟨oh.trans parent, x, xl, parent ▸ hx⟩
  exact received_roots_are_execution (held := (rh.schedule, [])) run finished noFork₀ sig₀ size₀ within
    trusted canonical noCollision discipline received fin o hc ends len

end SolanaLift.Consensus.Finality
