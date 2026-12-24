-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierChain

/-!
# PanZk.ZkLean.AgileVerifierPending — a better verifier for a state that nobody shows

An improvement that nobody signs (`Run.improve`) computes the new root from the state that the old one opens to, so
that state is in the move. Of a private cell only its holders have it, and they need not be there. Here the cell
takes the better verifier and keeps its root: `Cell'` names beside the verifier in force the one that the root is
written for, and the change of layout is made later, by a proof in the holders' own move.

* `Run'.defer`: from anybody. It is the improvement without its state: the new verifier is admitted, it is
  `Equivalent` to the one the root is written for, and a verifier of the change of layout between them is shown to
  carry. The root does not move, and none of the conditions mentions it (`defer_any_root`).
* `Run'.move`: the holders' move from the root as it is written to one in a new layout. To the verifier in force it
  settles what was deferred.
* `Run'.step`: a step is taken by the verifier that the root is written for. So before the holders settle, every
  step that they could take they still can (`deferred_way_out`): that no proof of the change of layout can be found, or
  that its author keeps something back, costs them nothing but the improvement.

`run'_run`: a history with deferrals is a history without them, of the cell under the verifier its root is
written for. So all that `genealogy_chain_sound` and `asset_conserved` say of those holds here
(`deferred_chain_sound`). `pending_migration_step_sound` is the holders' first move in one piece: the change of layout
and a step of the new verifier, in the terms of the state before.

What a proof of the change of layout shows of the state is that verifier's matter. The statement asks that it is
sound and that there is a proof, not that it hides.
-/

namespace PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

open PanZk.ZkLean.VaultFloor (Bits num)

/-- A cell whose root may still be in the layout of an earlier verifier. -/
structure Cell' where
  /-- The verifier in force. -/
  impl : Impl
  /-- The one that the root is written for. -/
  written : Impl
  root : Nat

/-- The cell as the chain without deferrals has it. -/
def Cell'.plain (c : Cell') : Cell := ⟨c.written, c.root⟩

section

variable (I : Interp)

/-- **The chain's rule with deferrals.** The events are those of the cell under the verifier its root is written for;
a deferral is none, for it moves nothing that a holder would sign. -/
inductive Run' (id : Identity) (start : Cell') : List Event → Cell' → Prop where
  | nil : Run' id start [] start
  | step {es : List Event} {c : Cell'} {post : Nat} {inn out : Nat → Nat} {msgs : Nat → Nat → Nat} {chals : Nat → Nat} :
      Run' id start es c → Took I c.written.code c.written.vk c.written.rounds (head c.root post es.length) inn out msgs chals →
      Run' id start (es ++ [.step post inn out msgs chals]) ⟨c.impl, c.written, post⟩
  | defer {es : List Event} {c : Cell'} {new : Impl} {t : Translation} {mg : Mig} :
      Run' id start es c → Admits id new → Equivalent id c.written new t → c.written.rounds = 0 → new.rounds = 0 →
      Carries mg c.written new → Run' id start es ⟨new, c.written, c.root⟩
  | move {es : List Event} {c : Cell'} {new : Impl} {mg : Mig} {post : Nat} {msgs : Nat → Nat → Nat} {chals : Nat → Nat}
      {shown : Nat → Nat} {ctx : Nat} :
      Run' id start es c → Admits id new → Carries mg c.written new →
      Took I mg.code mg.vk mg.rounds (pair c.root post) zeros zeros msgs chals →
      c.root = root I.H I.alu I.sg I.ex c.written.com shown → Consents I id c.written shown ctx →
      Run' id start (es ++ [.upgrade new mg post msgs chals]) ⟨new, new, post⟩

variable {I}

/-- **Deferring changes no history.** -/
theorem run'_run {id : Identity} {start : Cell'} {es : List Event} {c : Cell'} (run : Run' I id start es c) :
    Run I id start.plain es c.plain := by
  induction run with
  | nil => exact .nil
  | step _ took ih => exact .step ih took
  | defer _ _ _ _ _ _ ih => exact ih
  | move _ ha hc took opens signed ih => exact .upgrade ih ha hc took opens signed

/-- The verifier in force is one admitted for the identity, whether or not the root is written for it. -/
theorem run'_admits {id : Identity} {g : Impl} {r₀ : Nat} (hg : Admits id g) {es : List Event} {c : Cell'}
    (run : Run' I id ⟨g, g, r₀⟩ es c) : Admits id c.impl := by
  induction run with
  | nil => exact hg
  | step _ _ ih => exact ih
  | defer _ ha _ _ _ _ _ => exact ha
  | move _ ha _ _ _ _ _ => exact ha

/-- **The identity is kept through deferrals.** After any run from an admitted verifier and a state with its
invariant, the verifier in force is admitted, and a state with the invariant of the one the root is written for
opens the root and is reached from the first by the history the identity allows; or the run is excused, at a
named place. -/
theorem deferred_chain_sound (hl : Lawful I.alu) {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g)
    (h₀ : holds I.H I.alu I.sg I.ex g.inv s₀) {es : List Event} {c : Cell'}
    (run : Run' I id ⟨g, g, root I.H I.alu I.sg I.ex g.com s₀⟩ es c) (cost : LobCost I g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = root I.H I.alu I.sg I.ex c.written.com s ∧ holds I.H I.alu I.sg I.ex c.written.inv s ∧
          Tracks I id g s₀ es c.written s) ∨
        Excused I id g s₀ es) :=
  ⟨run'_admits hg run, (genealogy_chain_sound hl hg h₀ (run'_run run) cost).2⟩

/-- **Who defers needs nothing of the state**: what a deferral asks holds of a cell with one root exactly when it
holds of the cell with any other. -/
theorem defer_any_root {id : Identity} {im w new : Impl} {t : Translation} {mg : Mig} (ha : Admits id new)
    (he : Equivalent id w new t) (h0 : w.rounds = 0) (h1 : new.rounds = 0) (hc : Carries mg w new) (r : Nat) :
    Run' I id ⟨im, w, r⟩ [] ⟨new, w, r⟩ := .defer .nil ha he h0 h1 hc

/-- **A deferral keeps nobody in.** Whatever better verifiers were put in force since, from the state that the root
opens to there is a step in which everything leaves that the chain takes, once the holders it asks have signed it:
the way out of the verifier that the root is written for. -/
theorem deferred_way_out (hl : Lawful I.alu) {id : Identity} {start c : Cell'} {es : List Event} (run : Run' I id start es c)
    (adm : Admits id c.written) (lbl : Holds I.H I.alu I.sg I.ex (vkOf I c.written.vk) c.written.labels) {s : Nat → Nat}
    (opens : c.root = root I.H I.alu I.sg I.ex c.written.com s) (hi : holds I.H I.alu I.sg I.ex c.written.inv s) :
    ∃ (inn out : Nat → Nat) (post : Nat), Leaves I.H I.alu I.sg I.ex id.ports id.exit c.written.view s inn out ∧
      (Authd I.H I.alu I.sg I.ex id.ports id.exit c.written.view (dig I.H id.ports es.length c.root post inn out) s →
        ∀ chals : Nat → Nat, ∃ msgs : Nat → Nat → Nat,
          Run' I id start (es ++ [.step post inn out msgs chals]) ⟨c.impl, c.written, post⟩) := by
  obtain ⟨inn, out, post, lv, w⟩ := way_out hl adm lbl s hi es.length
  refine ⟨inn, out, post, lv, fun au chals => ?_⟩
  rw [opens] at au
  obtain ⟨msgs, took⟩ := w au chals
  exact ⟨msgs, .step run (by rw [opens]; exact took)⟩

/-- **The holders' first move after a deferral**: a proof of the change of layout from the root held `root s` to
`mid`, and a step of the new verifier from `mid` to `post`. Then `mid` opens to a state of the new layout that reads at
every port as `s` does, and `post` to one that a step within the floor reaches from it, each with the new
invariant. Otherwise a block hashed in `s` or in that state has a second preimage, or a challenge of one of the two
transcripts was one of the few bad ones. -/
theorem pending_migration_step_sound (hl : Lawful I.alu) {id : Identity} {old new : Impl} {mg : Mig} (ha : Admits id new)
    (lbl : Holds I.H I.alu I.sg I.ex (vkOf I new.vk) new.labels) (hc : Carries mg old new) {s : Nat → Nat}
    (hi : holds I.H I.alu I.sg I.ex old.inv s) {mid post ctx : Nat} {inn out : Nat → Nat} {msgs msgs' : Nat → Nat → Nat}
    {chals chals' : Nat → Nat}
    (moved : Took I mg.code mg.vk mg.rounds (pair (root I.H I.alu I.sg I.ex old.com s) mid) zeros zeros msgs chals)
    (took : Took I new.code new.vk new.rounds (head mid post ctx) inn out msgs' chals') :
    (∃ s₁, mid = root I.H I.alu I.sg I.ex new.com s₁ ∧ holds I.H I.alu I.sg I.ex new.inv s₁ ∧
        (∀ i, look I.H I.alu I.sg I.ex old.view s i = look I.H I.alu I.sg I.ex new.view s₁ i) ∧
        ((∃ s₂, post = root I.H I.alu I.sg I.ex new.com s₂ ∧ holds I.H I.alu I.sg I.ex new.inv s₂ ∧
            Floor I.H I.alu I.sg I.ex id.ports new.view (dig I.H id.ports ctx mid post inn out) s₁ s₂ inn out) ∨
          Clash I.H I.alu I.sg I.ex new.com s₁ ∨
          Lucky (accOf I new.code new.vk (head mid post ctx) inn out) (num new.bound) (stepGoal I id new s₁ post ctx inn out)
            new.rounds noMsgs zeros msgs' chals')) ∨
      Clash I.H I.alu I.sg I.ex old.com s ∨
      Lucky (accOf I mg.code mg.vk (pair (root I.H I.alu I.sg I.ex old.com s) mid) zeros zeros) (num mg.bound)
        (moveGoal I old new s mid) mg.rounds noMsgs zeros msgs chals := by
  rcases sound_located _ _ _ _ _ _ msgs chals ((hc I.H I.alu I.sg I.ex hl s hi).1 mid) moved with p | l
  · rcases either_iff.1 p with ⟨s₁, hm, same, hi₁⟩ | cl
    · refine .inl ⟨s₁, hm, hi₁, same, ?_⟩
      subst hm
      rcases sound_located _ _ _ _ _ _ msgs' chals' ((ha.2 I.H I.alu I.sg I.ex hl lbl).1 s₁ post ctx inn out hi₁) took with p | l
      · rcases either_iff.1 p with ⟨s₂, hp, hf, hi₂⟩ | cl
        · exact .inl ⟨s₂, hp, hi₂, hf⟩
        · exact .inr (.inl cl)
      · exact .inr (.inr l)
    · exact .inr (.inl cl)
  · exact .inr (.inr l)

/-- **It happens**: anybody puts the tree's verifier in force over a wallet whose root is a chain's, knowing the root
alone; and the holder, whose signature this needs, moves the root to the tree's layout. -/
theorem deferred_then_settled (s₀ : Nat → Nat) (ctx : Nat) (signed : Signed I.sg (s₀ 2) ctx) :
    ∃ es, Run' I wallet ⟨directImpl, directImpl, root I.H I.alu I.sg I.ex chainCom s₀⟩ es
      ⟨treeImpl, treeImpl, root I.H I.alu I.sg I.ex treeCom (look I.H I.alu I.sg I.ex chainToTree.to s₀)⟩ :=
  ⟨_, .move (mg := toTree) (msgs := fun _ => s₀) (chals := zeros) (shown := s₀) (ctx := ctx)
    (defer_any_root (mg := toTree) tree_admits chain_tree_equivalent rfl rfl chain_to_tree _) tree_admits chain_to_tree
    ⟨rfl, rfl⟩ rfl (wallet_consents signed)⟩

end

#assert_std_axioms run'_run run'_admits deferred_chain_sound defer_any_root deferred_way_out pending_migration_step_sound
  deferred_then_settled

end PanZk.ZkLean.AgileVerifier
