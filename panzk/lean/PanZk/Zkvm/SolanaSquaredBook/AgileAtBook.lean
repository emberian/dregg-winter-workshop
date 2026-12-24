-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramMeaning
import PanZk.ZkLean.AgileVerifierPending

/-!
# Replacing a verifier, said of the hash that the ledger computes

The theorems of `AgileVerifier` about chains of verifiers hold for every reading of the hash, and end in "or a block that a commitment hashed has a second preimage"
(`AgileVerifier.Clash`). For a hash whose inputs are longer than its outputs nearly every block has one, so that alternative says nothing. Read at the hash that the
ledger's book computes (`bookInterp H Q`, whose hash is `bookH`), it is the collision of two blocks among `Q`, those the run asked (`bookH_inj`), and nothing else:

* `Excused.luck`: under a hash with no two pairs of one value, an excused run is excused by a challenge that was one of the few bad ones, named where it was drawn (`Luck`).
* `genealogy_chain_sound_at_book`, `deferred_chain_sound_at_book`: every chain of replacements and deferrals keeps the identity, or a challenge was bad, or two asked
  blocks collide (`Broken H Q`).
* `pending_migration_step_sound_at_book`: the holders' first move after a deferral, likewise.
* `paretoEquiv_eliminates_ransom_at_book`: after an improvement nobody needs its author, or two asked blocks collide.

`AgileVerifier.way_out` has no such alternative and needs no reading. What `Q` is: the blocks that the run hashed. `bookH` is the machine's hash on those, and a
number that is no word and no other pair's on the rest, so these theorems are of the machine whose hash calls were `Q`.
-/

namespace PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

open PanZk.ZkLean.VaultFloor (num)

section
variable (I : Interp)

/-- **An excuse without a second preimage**: a challenge of an accepted transcript, at a named event, was one of the few bad ones. -/
inductive Luck (id : Identity) (g : Impl) (s₀ : Nat → Nat) : List Event → Prop where
  | step {es : List Event} {im : Impl} {s : Nat → Nat} {post : Nat} {inn out : Nat → Nat} {msgs : Nat → Nat → Nat}
      {chals : Nat → Nat} : Tracks I id g s₀ es im s →
      Lucky (accOf I im.code im.vk (head (root I.H I.alu I.sg I.ex im.com s) post es.length) inn out) (num im.bound)
        (stepGoal I id im s post es.length inn out) im.rounds noMsgs zeros msgs chals →
      Luck id g s₀ (es ++ [.step post inn out msgs chals])
  | upgrade {es : List Event} {im new : Impl} {mg : Mig} {s : Nat → Nat} {post : Nat} {msgs : Nat → Nat → Nat}
      {chals : Nat → Nat} : Tracks I id g s₀ es im s →
      Lucky (accOf I mg.code mg.vk (pair (root I.H I.alu I.sg I.ex im.com s) post) zeros zeros) (num mg.bound)
        (moveGoal I im new s post) mg.rounds noMsgs zeros msgs chals →
      Luck id g s₀ (es ++ [.upgrade new mg post msgs chals])
  | later {es : List Event} (e : Event) : Luck id g s₀ es → Luck id g s₀ (es ++ [e])

end

variable {I : Interp}

/-- **Under a hash with no two pairs of one value an excuse is luck.** -/
theorem Excused.luck (hinj : ∀ a b a' b', I.H a b = I.H a' b' → a = a' ∧ b = b') {id : Identity} {g : Impl} {s₀ : Nat → Nat} {es : List Event}
    (h : Excused I id g s₀ es) : Luck I id g s₀ es := by
  induction h with
  | clash _ cl => exact absurd cl (no_clash _ _ _ hinj _ _)
  | luckyStep tr l => exact .step tr l
  | luckyUpgrade tr l => exact .upgrade tr l
  | later e _ ih => exact .later e ih

end PanZk.ZkLean.AgileVerifier

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.ZkLean
open PanZk.ZkLean.VaultFloor (num)
open PanZk.ZkLean.AgileVerifier (Identity Impl Event Mig Translation Cell Cell' Admits LobCost Tracks Luck Lucky accOf head pair stepGoal moveGoal noMsgs zeros
  Equivalent Carries Resigned Floor Acc single tab seen landed look dig vkOf Took)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

theorem bookH_injective (nb : ¬ Broken H Q) : ∀ a b a' b', (bookInterp H Q).H a b = (bookInterp H Q).H a' b' → a = a' ∧ b = b' :=
  fun _ _ _ _ e => bookH_inj nb e

theorem no_clash_at_book (nb : ¬ Broken H Q) (com : AgileVerifier.Tm) (s : Nat → Nat) : ¬ AgileVerifier.Clash (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex com s :=
  AgileVerifier.no_clash _ _ _ (bookH_injective nb) com s

/-- **Every chain of replacements keeps the identity**, at the ledger's hash: after any run from an admitted verifier, the verifier in force is admitted, and a state
with its invariant opens the root and is reached by the history that the identity allows; or a challenge was one of the few bad ones, at a named event; or two
blocks that the run asked have one digest. -/
theorem genealogy_chain_sound_at_book {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g) (h₀ : AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex g.inv s₀) {es : List Event} {c : Cell}
    (run : AgileVerifier.Run (bookInterp H Q) id ⟨g, AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex g.com s₀⟩ es c) (cost : LobCost (bookInterp H Q) g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex c.impl.com s ∧ AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex c.impl.inv s ∧ Tracks (bookInterp H Q) id g s₀ es c.impl s) ∨
        Luck (bookInterp H Q) id g s₀ es ∨ Broken H Q) := by
  obtain ⟨a, r⟩ := AgileVerifier.genealogy_chain_sound AgileVerifier.alu64_lawful hg h₀ run cost
  refine ⟨a, ?_⟩
  by_cases nb : Broken H Q
  · exact .inr (.inr nb)
  rcases r with t | e
  · exact .inl t
  · exact .inr (.inl (e.luck (bookH_injective nb)))

/-- **The identity is kept through deferrals**, at the ledger's hash. -/
theorem deferred_chain_sound_at_book {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g) (h₀ : AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex g.inv s₀) {es : List Event} {c : Cell'}
    (run : AgileVerifier.Run' (bookInterp H Q) id ⟨g, g, AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex g.com s₀⟩ es c) (cost : LobCost (bookInterp H Q) g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex c.written.com s ∧ AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex c.written.inv s ∧ Tracks (bookInterp H Q) id g s₀ es c.written s) ∨
        Luck (bookInterp H Q) id g s₀ es ∨ Broken H Q) := by
  obtain ⟨a, r⟩ := AgileVerifier.deferred_chain_sound AgileVerifier.alu64_lawful hg h₀ run cost
  refine ⟨a, ?_⟩
  by_cases nb : Broken H Q
  · exact .inr (.inr nb)
  rcases r with t | e
  · exact .inl t
  · exact .inr (.inl (e.luck (bookH_injective nb)))

/-- **The holders' first move after a deferral**, at the ledger's hash: the change of layout lands on a state of the new layout that reads as the old one at every
port, and the step after it within the floor; or a challenge of one of the two transcripts was bad; or two blocks that the run asked have one digest. -/
theorem pending_migration_step_sound_at_book {id : Identity} {old new : Impl} {mg : Mig} (ha : Admits id new)
    (lbl : AgileVerifier.Holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex (vkOf (bookInterp H Q) new.vk) new.labels) (hc : Carries mg old new) {s : Nat → Nat}
    (hi : AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex old.inv s) {mid post ctx : Nat} {inn out : Nat → Nat} {msgs msgs' : Nat → Nat → Nat} {chals chals' : Nat → Nat}
    (moved : Took (bookInterp H Q) mg.code mg.vk mg.rounds (pair (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex old.com s) mid) zeros zeros msgs chals)
    (took : Took (bookInterp H Q) new.code new.vk new.rounds (head mid post ctx) inn out msgs' chals') :
    (∃ s₁, mid = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex new.com s₁ ∧ AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex new.inv s₁ ∧ (∀ i, look (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex old.view s i = look (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex new.view s₁ i) ∧
        ((∃ s₂, post = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex new.com s₂ ∧ AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex new.inv s₂ ∧
            Floor (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex id.ports new.view (dig (bookInterp H Q).H id.ports ctx mid post inn out) s₁ s₂ inn out) ∨
          Lucky (accOf (bookInterp H Q) new.code new.vk (head mid post ctx) inn out) (num new.bound) (stepGoal (bookInterp H Q) id new s₁ post ctx inn out) new.rounds noMsgs zeros msgs' chals')) ∨
      Lucky (accOf (bookInterp H Q) mg.code mg.vk (pair (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex old.com s) mid) zeros zeros) (num mg.bound) (moveGoal (bookInterp H Q) old new s mid) mg.rounds noMsgs zeros msgs chals ∨
      Broken H Q := by
  by_cases nb : Broken H Q
  · exact .inr (.inr nb)
  rcases AgileVerifier.pending_migration_step_sound AgileVerifier.alu64_lawful ha lbl hc hi moved took with ⟨s₁, hm, hi₁, same, r⟩ | cl | l
  · rcases r with p | cl | l
    · exact .inl ⟨s₁, hm, hi₁, same, .inl p⟩
    · exact absurd cl (no_clash_at_book nb _ _)
    · exact .inl ⟨s₁, hm, hi₁, same, .inr l⟩
  · exact absurd cl (no_clash_at_book nb _ _)
  · exact .inr (.inl l)

/-- **After an improvement nobody needs its author**, at the ledger's hash: whoever has a message that the first verifier takes computes one that the second takes for
the same step, once its holders have signed again; or two blocks that the run asked have one digest. -/
theorem paretoEquiv_eliminates_ransom_at_book {id : Identity} {a b : Impl} {t : Translation} (he : Equivalent id a b t) {s : Nat → Nat}
    (hi : AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.inv s) {post ctx : Nat} {inn out m : Nat → Nat}
    (took : Acc (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.code (vkOf (bookInterp H Q) a.vk) (head (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.com s) post ctx) inn out (single m) zeros) :
    (∀ g : Nat → Nat,
        Resigned (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex id.ports a.view s (dig (bookInterp H Q).H id.ports ctx (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.com s) post inn out)
          (dig (bookInterp H Q).H id.ports ctx (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex b.com (look (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex t.to s))
            (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex b.com (landed (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.com t.nxt s post ctx inn out m)) inn out) g →
        Acc (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex b.code (vkOf (bookInterp H Q) b.vk)
          (head (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex b.com (look (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex t.to s)) (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex b.com (landed (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.com t.nxt s post ctx inn out m)) ctx)
          inn out (single (tab (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex (seen s (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex a.com s) post ctx inn out g m) t.wit zeros)) zeros) ∨
      Broken H Q := by
  by_cases nb : Broken H Q
  · exact .inr nb
  rcases AgileVerifier.paretoEquiv_eliminates_ransom AgileVerifier.alu64_lawful he hi took with h | cl
  · exact .inl h
  · exact absurd cl (no_clash_at_book nb _ _)

/-- The premises are met by the real objects: at the ledger's hash, with any blocks asked, the wallet's verifier over a tree is admitted with the labels it
assumes, the move from the chain's layout carries to it, and every state of the chain's layout has its invariant. -/
example (s : Nat → Nat) : Admits AgileVerifier.wallet AgileVerifier.treeImpl ∧ AgileVerifier.Holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex (vkOf (bookInterp H Q) AgileVerifier.treeImpl.vk) AgileVerifier.treeImpl.labels ∧
    Carries AgileVerifier.toTree AgileVerifier.directImpl AgileVerifier.treeImpl ∧ AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex AgileVerifier.directImpl.inv s :=
  ⟨AgileVerifier.tree_admits, trivial, AgileVerifier.chain_to_tree, trivial⟩

end PanZk.Zkvm.SolanaSquared.Book

#assert_std_axioms PanZk.ZkLean.AgileVerifier.Excused.luck PanZk.Zkvm.SolanaSquared.Book.genealogy_chain_sound_at_book
  PanZk.Zkvm.SolanaSquared.Book.deferred_chain_sound_at_book PanZk.Zkvm.SolanaSquared.Book.pending_migration_step_sound_at_book
  PanZk.Zkvm.SolanaSquared.Book.paretoEquiv_eliminates_ransom_at_book
