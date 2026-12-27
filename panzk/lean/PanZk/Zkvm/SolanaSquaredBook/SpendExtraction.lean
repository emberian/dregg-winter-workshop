-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SpendCircuit
import Dsig.Piop.SlabExtractorBridge
import Dsig.Tactics.StdAxioms

/-!
# From `ZkSlab` PIOP proofs of `pool5SpendCircuit` to `Book.SpendSeen`

Composes `Dsig.Piop.SlabExtractorBridge.slab_circuit_knowledge_soundness_bridge` with
`PanZk.Zkvm.SolanaSquared.Book.SpendCircuit.payment_of_trace` and `NotesOut.a_frozen_vault_pays_every_note`:

* `payment_of_zk_slab`: an accepting `ZkSlab` PIOP proof of `pool5SpendCircuit d` (above the
  explicit `zkErr desc K / |S|` challenge floor, compiled via `SlabPiopCompilation`) extracts
  `extractedSlabWitness plan wTable` satisfying `(pool5SpendCircuit d).Sat`, yielding
  `PaymentOpening` directly without postulating a clear `SpendTrace`.
* `payment_of_zk_slab_digest`: ties the circuit's public binding to the vault's seven-block digest
  `noteOut`, localizing any mismatch to a hash collision within the 14 blocks of the two chains.
* `spendSeen_of_zk_slab`: establishes `Book.SpendSeen` directly for any `Native` verifier whose
  accepted exit proofs carry such a `ZkSlab` PIOP proof.
* `frozen_vault_pays_zk_slab_note`: applies `spendSeen_of_zk_slab` to
  `a_frozen_vault_pays_every_note`, discharging `SpendSeen`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Pool.Pool5Spend
open PanZk.Pool.NoteLedger (Notes Break)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)
open PanZk.Zkvm.ShieldedFrozenExit (ExitOpen Behind exitWords)
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.BinField Dsig.Ir Dsig.Piop Dsig.Piop.ZkSound CommRingOps
open Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.Twist
open Dsig.Piop.SlabExtractorBridge

set_option autoImplicit false

section ZkSlabSpend

variable {F : Type} [LawfulField F] [DecidableEq F]
  {d : Nat} {scope : List Word} {P : PanZk.Pool.NoteLedger.Asked}

/-- **A `ZkSlab` PIOP proof of `pool5SpendCircuit d` directly extracts a `PaymentOpening`.**
Replaces the clear-trace premise `(pool5SpendCircuit d).Sat ... w` of `payment_of_trace` with the
actual `ZkSlab` verifier acceptance floor `zkErr desc K / |S|` via
`SlabExtractorBridge.slab_circuit_knowledge_soundness_bridge`. -/
theorem payment_of_zk_slab
    (ι : Fp61 → F) (limb : Nat → F) (desc : CanonicalDescriptor)
    (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
    (prover : List F → Nat → List F) (K : Nat)
    (hwf : (pool5SpendCircuit d).WF) (plan : SlabPlan) (hplan : plan.Lowers (pool5SpendCircuit d))
    {L : Notes} {nf₀ nf₁ : Dg} {n : Nat}
    (hd : 2 * d < 64) (hs : scope.length = 4) (pos : 0 < n) (fits : n < 2 ^ 64)
    {binding : List Word} (hb : binding.length = 4) {x : SpendPub} (hx : x.Shaped)
    (e₀ : x.nf₀ = nf₀.words) (e₁ : x.nf₁ = nf₁.words)
    (known : x.anchor ∈ L.anchors) (fresh : nf₀.words ∉ L.spent ∧ nf₁.words ∉ L.spent)
    (wTable : Nat → GF2_64)
    (compilation : SlabPiopCompilation (pool5SpendCircuit d) plan desc pub Chat
      (exitWords scope binding x (w64 n)) wTable)
    (hι : FpHom ι) (hval : validateDescriptor desc = .ok ())
    (hvalEv : validateEvalChecks desc = .ok ()) (hp2 : desc.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr desc K * S.length ^ numChallengesZk desc
      < ((tuples S (numChallengesZk desc)).filter
        (RunGoodZk ι limb desc pub Chat Gc Psi prover K)).length * S.length)
    (asked : ∀ q ∈ slotQueries d 0 (extractedSlabWitness plan wTable) ++
      slotQueries d 1 (extractedSlabWitness plan wTable), P q.1 q.2) :
    PaymentOpening P d scope L nf₀ nf₁ n := by
  have hlen : (exitWords scope binding x (w64 n)).length = (pool5SpendCircuit d).pubIoWords.length := by
    simp [exitWords, pool5SpendCircuit, hx.anchor, hs, hx.nf₀, hx.nf₁, hx.intent, hx.keep₀, hx.keep₁,
      ShieldedFrozenExit.lamports, ShieldedPublicLiquidity.noteAsset, hb]
  have hsat := slab_circuit_knowledge_soundness_bridge ι limb desc pub Chat Gc Psi prover K
    (pool5SpendCircuit d) hwf plan hplan (exitWords scope binding x (w64 n)) hlen wTable
    compilation hι hval hvalEv hp2 hK S hS hmany
  exact payment_of_trace hd hs pos fits hb hx e₀ e₁ known fresh hsat asked

/-- **Digest-bound `ZkSlab` extraction**: ties the circuit's binding digest to the vault's
`noteOut` digest, or locates a collision inside the 14 blocks of the two chains. -/
theorem payment_of_zk_slab_digest {H : Comp} {vault k cm : Dg} {L : Notes} {log : SpendLog}
    (ι : Fp61 → F) (limb : Nat → F) (desc : CanonicalDescriptor)
    (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
    (prover : List F → Nat → List F) (K : Nat)
    (hwf : (pool5SpendCircuit d).WF) (plan : SlabPlan) (hplan : plan.Lowers (pool5SpendCircuit d))
    (hd : 2 * d < 64) (hs : scope.length = 4)
    {r : NoteRequest} {anchor intent keep₀ keep₁ : Dg}
    {to nf₀ nf₁ : Dg} {n : Nat} (fits : n < 2 ^ 64)
    (pos : 0 < r.amount.toNat)
    (known : anchor.words ∈ L.anchors)
    (fresh : r.nf₀.words ∉ L.spent ∧ r.nf₁.words ∉ L.spent)
    (digest : chain H (r.blocks vault k cm) = noteOut H vault k to cm nf₀ nf₁ n)
    (wTable : Nat → GF2_64)
    (compilation : SlabPiopCompilation (pool5SpendCircuit d) plan desc pub Chat
      (exitWords scope (chain H (r.blocks vault k cm)).words
        (SpendTrace.pub ⟨anchor, intent, keep₀, keep₁, extractedSlabWitness plan wTable⟩ r) r.amount)
      wTable)
    (hι : FpHom ι) (hval : validateDescriptor desc = .ok ())
    (hvalEv : validateEvalChecks desc = .ok ()) (hp2 : desc.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr desc K * S.length ^ numChallengesZk desc
      < ((tuples S (numChallengesZk desc)).filter
        (RunGoodZk ι limb desc pub Chat Gc Psi prover K)).length * S.length)
    (asked : ∀ q ∈ slotQueries d 0 (extractedSlabWitness plan wTable) ++
      slotQueries d 1 (extractedSlabWitness plan wTable), q ∈ log) :
    PaymentOpening (fun tag a => (tag, a) ∈ log) d scope L nf₀ nf₁ n ∨
      Broken H (fun a b => (a, b) ∈ chainInputs H Dg.zero (r.blocks vault k cm) ++
        chainInputs H Dg.zero (NoteRequest.blocks ⟨to, nf₀, nf₁, w64 n⟩ vault k cm)) := by
  let t : SpendTrace := ⟨anchor, intent, keep₀, keep₁, extractedSlabWitness plan wTable⟩
  have hlen : (exitWords scope (chain H (r.blocks vault k cm)).words (t.pub r) r.amount).length =
      (pool5SpendCircuit d).pubIoWords.length := by
    simp [exitWords, pool5SpendCircuit, SpendTrace.pub, t, hs, Dg.words, ShieldedFrozenExit.lamports,
      ShieldedPublicLiquidity.noteAsset]
  have hsat := slab_circuit_knowledge_soundness_bridge ι limb desc pub Chat Gc Psi prover K
    (pool5SpendCircuit d) hwf plan hplan
    (exitWords scope (chain H (r.blocks vault k cm)).words (t.pub r) r.amount) hlen wTable
    compilation hι hval hvalEv hp2 hK S hS hmany
  have hchk : t.check d scope L log r (chain H (r.blocks vault k cm)) = true :=
    decide_eq_true ⟨pos, known, fresh, asked, hsat⟩
  exact payment_of_finished_trace hd hs fits digest hchk

/-- **Producer for `Book.SpendSeen` from `ZkSlab` PIOP proofs of `pool5SpendCircuit d`.**
Whenever `N.proves x (noteOut H vault k to cm nf₀ nf₁ n) = true` is witnessed by an accepting
`ZkSlab` PIOP proof on `pool5SpendCircuit d` beating `zkErr desc K / |S|` with anchor membership,
nullifier freshness, and logged queries for `extractedSlabWitness plan wTable`, `Book.SpendSeen`
holds directly. -/
theorem spendSeen_of_zk_slab {M : Type} {N : Native M} {H : Comp} {vault k x cm : Dg}
    {L : Notes} {log : SpendLog}
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (hwf : (pool5SpendCircuit d).WF) (hd : 2 * d < 64) (hs : scope.length = 4)
    (hProof : ∀ to nf₀ nf₁ n, n < 2 ^ 64 →
      N.proves x (noteOut H vault k to cm nf₀ nf₁ n) = true →
      ∃ (desc : CanonicalDescriptor) (plan : SlabPlan) (pub Chat : TableAssignment)
        (Gc Psi : Nat → Nat → Nat → Fp61) (prover : List F → Nat → List F) (K : Nat)
        (wTable : Nat → GF2_64) (sp : SpendPub),
        plan.Lowers (pool5SpendCircuit d) ∧
        0 < n ∧ sp.Shaped ∧ sp.nf₀ = nf₀.words ∧ sp.nf₁ = nf₁.words ∧
        sp.anchor ∈ L.anchors ∧ nf₀.words ∉ L.spent ∧ nf₁.words ∉ L.spent ∧
        SlabPiopCompilation (pool5SpendCircuit d) plan desc pub Chat
          (exitWords scope (noteOut H vault k to cm nf₀ nf₁ n).words sp (w64 n)) wTable ∧
        validateDescriptor desc = .ok () ∧ validateEvalChecks desc = .ok () ∧
        desc.secondPhase = none ∧ dzkOf (3 + max K 1) + 1 ≤ p61 ∧
        zkErr desc K * S.length ^ numChallengesZk desc
          < ((tuples S (numChallengesZk desc)).filter
            (RunGoodZk ι limb desc pub Chat Gc Psi prover K)).length * S.length ∧
        ∀ q ∈ slotQueries d 0 (extractedSlabWitness plan wTable) ++
          slotQueries d 1 (extractedSlabWitness plan wTable), q ∈ log) :
    SpendSeen N H (fun tag a => (tag, a) ∈ log) d scope vault k x cm L := by
  intro to nf₀ nf₁ n fits ok
  obtain ⟨desc, plan, pub, Chat, Gc, Psi, prover, K, wTable, sp, hplan, pos, hx, e₀, e₁,
    known, fresh₀, fresh₁, comp, hval, hvalEv, hp2, hK, hmany, asked⟩ :=
    hProof to nf₀ nf₁ n fits ok
  exact payment_of_zk_slab (P := fun tag a => (tag, a) ∈ log) ι limb desc pub Chat Gc Psi prover K
    hwf plan hplan hd hs pos fits (binding := (noteOut H vault k to cm nf₀ nf₁ n).words)
    (by simp [Dg.words]) hx e₀ e₁ known ⟨fresh₀, fresh₁⟩ wTable comp hι hval hvalEv hp2 hK S hS
    hmany asked

/-- **End-to-end frozen-vault payment backed by `ZkSlab` PIOP extraction** (discharging the
`SpendSeen` premise of `a_frozen_vault_pays_every_note`). -/
theorem frozen_vault_pays_zk_slab_note {M : Type} {N : Native M} {H : Comp} {Q : Asked}
    {vault : Dg} (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true)
    {s : L2State} (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts)
    {L₀ L : Notes} {log : SpendLog} {F_left : PanZk.Zkvm.ShieldedFrozenExit.Left}
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (hwf : (pool5SpendCircuit d).WF) (hd : 2 * d < 64) (hs : scope.length = 4)
    (covered : L₀.live PanZk.Zkvm.ShieldedFrozenExit.lamports ≤ lam (.vk w))
    (behind : Behind (fun tag a => (tag, a) ∈ log) d scope L₀ F_left L)
    (paid : out v.escaped (slot k) = F_left.paid)
    (marks : ∀ m ∈ F_left.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v.shown)
    {now n : Nat} {to nf₀ nf₁ : Dg}
    (shown : N.proves (nar w.vk)
      (noteOut H vault (nar k) to (stand v.went (slot k) (nar w.commitment)) nf₀ nf₁ n) = true)
    (new : (slot k, nf₀) ∉ v.shown ∧ (slot k, nf₁) ∉ v.shown) (pos : 0 < n) (word : n < 2 ^ 64)
    (hProof : ∀ to' nf₀' nf₁' n', n' < 2 ^ 64 →
      N.proves (nar w.vk)
        (noteOut H vault (nar k) to' (stand v.went (slot k) (nar w.commitment)) nf₀' nf₁' n') = true →
      ∃ (desc : CanonicalDescriptor) (plan : SlabPlan) (pub Chat : TableAssignment)
        (Gc Psi : Nat → Nat → Nat → Fp61) (prover : List F → Nat → List F) (K : Nat)
        (wTable : Nat → GF2_64) (sp : SpendPub),
        plan.Lowers (pool5SpendCircuit d) ∧
        0 < n' ∧ sp.Shaped ∧ sp.nf₀ = nf₀'.words ∧ sp.nf₁ = nf₁'.words ∧
        sp.anchor ∈ L₀.anchors ∧ nf₀'.words ∉ L₀.spent ∧ nf₁'.words ∉ L₀.spent ∧
        SlabPiopCompilation (pool5SpendCircuit d) plan desc pub Chat
          (exitWords scope
            (noteOut H vault (nar k) to' (stand v.went (slot k) (nar w.commitment)) nf₀' nf₁' n').words
            sp (w64 n')) wTable ∧
        validateDescriptor desc = .ok () ∧ validateEvalChecks desc = .ok () ∧
        desc.secondPhase = none ∧ dzkOf (3 + max K 1) + 1 ≤ p61 ∧
        zkErr desc K * S.length ^ numChallengesZk desc
          < ((tuples S (numChallengesZk desc)).filter
            (RunGoodZk ι limb desc pub Chat Gc Psi prover K)).length * S.length ∧
        ∀ q ∈ slotQueries d 0 (extractedSlabWitness plan wTable) ++
          slotQueries d 1 (extractedSlabWitness plan wTable), q ∈ log) :
    (∃ v' G L', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧
        Behind (fun tag a => (tag, a) ∈ log) d scope L₀ G L' ∧ out v'.escaped (slot k) = G.paid ∧
        ∀ m ∈ G.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v'.shown) ∨
      ∃ o : ExitOpen d scope, ∃ y ∈ [o.in₀, o.in₁], Break (fun tag a => (tag, a) ∈ log) d L₀.made y :=
  a_frozen_vault_pays_every_note nb h f u here
    (spendSeen_of_zk_slab ι limb hι S hS hwf hd hs hProof)
    covered behind paid marks shown new pos word

end ZkSlabSpend

#assert_std_axioms
  payment_of_zk_slab
  payment_of_zk_slab_digest
  spendSeen_of_zk_slab
  frozen_vault_pays_zk_slab_note

end PanZk.Zkvm.SolanaSquared.Book
