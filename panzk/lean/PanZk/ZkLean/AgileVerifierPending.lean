-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierChain
import Dsig.Crypto.PadCouplingZk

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
theorem deferred_chain_sound {Q : Nat → Nat → Prop} (cover : QueryCover I Q) (hl : Lawful I.alu) {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g)
    (h₀ : holds I.H I.alu I.sg I.ex g.inv s₀) {es : List Event} {c : Cell'}
    (run : Run' I id ⟨g, g, root I.H I.alu I.sg I.ex g.com s₀⟩ es c) (cost : LobCost I g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = root I.H I.alu I.sg I.ex c.written.com s ∧ holds I.H I.alu I.sg I.ex c.written.inv s ∧
          Tracks I id g s₀ es c.written s) ∨
        Excused I Q id g s₀ es) :=
  ⟨run'_admits hg run, (genealogy_chain_sound cover hl hg h₀ (run'_run run) cost).2⟩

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
invariant. Otherwise two inputs in the fixed query set collide, or a challenge of one of the two
transcripts was one of the few bad ones. -/
theorem pending_migration_step_sound {Q : Nat → Nat → Prop} (cover : QueryCover I Q) (hl : Lawful I.alu) {id : Identity} {old new : Impl} {mg : Mig} (ha : Admits id new)
    (lbl : Holds I.H I.alu I.sg I.ex (vkOf I new.vk) new.labels) (hc : Carries mg old new) {s : Nat → Nat}
    (hi : holds I.H I.alu I.sg I.ex old.inv s) {mid post ctx : Nat} {inn out : Nat → Nat} {msgs msgs' : Nat → Nat → Nat}
    {chals chals' : Nat → Nat}
    (moved : Took I mg.code mg.vk mg.rounds (pair (root I.H I.alu I.sg I.ex old.com s) mid) zeros zeros msgs chals)
    (took : Took I new.code new.vk new.rounds (head mid post ctx) inn out msgs' chals') :
    (∃ s₁, mid = root I.H I.alu I.sg I.ex new.com s₁ ∧ holds I.H I.alu I.sg I.ex new.inv s₁ ∧
        (∀ i, look I.H I.alu I.sg I.ex old.view s i = look I.H I.alu I.sg I.ex new.view s₁ i) ∧
        ((∃ s₂, post = root I.H I.alu I.sg I.ex new.com s₂ ∧ holds I.H I.alu I.sg I.ex new.inv s₂ ∧
            Floor I.H I.alu I.sg I.ex id.ports new.view (dig I.H id.ports ctx mid post inn out) s₁ s₂ inn out) ∨
          RecordedAt I Q s₁ new.com ∨
          Lucky (accOf I new.code new.vk (head mid post ctx) inn out) (num new.bound) (stepGoal I id new s₁ post ctx inn out)
            new.rounds noMsgs zeros msgs' chals')) ∨
      RecordedAt I Q s old.com ∨
      Lucky (accOf I mg.code mg.vk (pair (root I.H I.alu I.sg I.ex old.com s) mid) zeros zeros) (num mg.bound)
        (moveGoal I old new s mid) mg.rounds noMsgs zeros msgs chals := by
  rcases sound_located _ _ _ _ _ _ msgs chals ((hc I.H I.alu I.sg I.ex hl s hi).1 mid) moved with p | l
  · rcases either_iff.1 p with ⟨s₁, hm, same, hi₁⟩ | cl
    · refine .inl ⟨s₁, hm, hi₁, same, ?_⟩
      subst hm
      rcases sound_located _ _ _ _ _ _ msgs' chals' ((ha.2 I.H I.alu I.sg I.ex hl lbl).1 s₁ post ctx inn out hi₁) took with p | l
      · rcases either_iff.1 p with ⟨s₂, hp, hf, hi₂⟩ | cl
        · exact .inl ⟨s₂, hp, hi₂, hf⟩
        · exact .inr (.inl (recorded_of_clash I cover cl))
      · exact .inr (.inr l)
    · exact .inr (.inl (recorded_of_clash I cover cl))
  · exact .inr (.inr l)

/-- The tree verifier takes effect without a signature and keeps the chain root. The
holder's signature then permits the specified migration both from that deferred cell and
as a continuation of the original history. -/
theorem deferred_then_settled (s₀ : Nat → Nat) :
    let old := root I.H I.alu I.sg I.ex chainCom s₀
    let post := root I.H I.alu I.sg I.ex treeCom (look I.H I.alu I.sg I.ex chainToTree.to s₀)
    let start : Cell' := ⟨directImpl, directImpl, old⟩
    let pending : Cell' := ⟨treeImpl, directImpl, old⟩
    let settled : Cell' := ⟨treeImpl, treeImpl, post⟩
    let es : List Event := [.upgrade treeImpl toTree post (fun _ => s₀) zeros]
    Run' I wallet start [] pending ∧
      ∀ ctx, Signed I.sg (s₀ 2) ctx →
        Run' I wallet pending es settled ∧ Run' I wallet start es settled := by
  intro old post start pending settled es
  have deferred : Run' I wallet start [] pending :=
    defer_any_root (mg := toTree) tree_admits chain_tree_equivalent rfl rfl chain_to_tree old
  refine ⟨deferred, fun ctx signed => ?_⟩
  have settle : ∀ {c}, Run' I wallet c [] pending → Run' I wallet c es settled :=
    fun prior => .move (es := []) (c := pending) (mg := toTree) (shown := s₀) (ctx := ctx)
      prior tree_admits chain_to_tree ⟨rfl, rfl⟩ rfl (wallet_consents signed)
  exact ⟨settle .nil, settle deferred⟩

/-! ### Where no two blocks have one hash

The query scope is fixed before choosing either state. The closed book's `bookH` uses a disjoint
encoding outside it. Where the interpretation is injective we can use the empty query set,
leaving a bad challenge as the only excuse, and for verifiers of one message none. -/

/-- No two blocks have one hash. -/
def OneToOne (I : Interp) : Prop := ∀ a b a' b', I.H a b = I.H a' b' → a = a' ∧ b = b'

/-- **A challenge of an accepted transcript was one of the few bad ones**, at a step or a replacement of this history: `Excused` without its first case. -/
inductive Lucked (I : Interp) (id : Identity) (g : Impl) (s₀ : Nat → Nat) : List Event → Prop where
  | step {es : List Event} {im : Impl} {s : Nat → Nat} {post : Nat} {inn out : Nat → Nat} {msgs : Nat → Nat → Nat} {chals : Nat → Nat} : Tracks I id g s₀ es im s →
      Lucky (accOf I im.code im.vk (head (root I.H I.alu I.sg I.ex im.com s) post es.length) inn out) (num im.bound) (stepGoal I id im s post es.length inn out) im.rounds noMsgs zeros msgs chals →
      Lucked I id g s₀ (es ++ [.step post inn out msgs chals])
  | upgrade {es : List Event} {im new : Impl} {mg : Mig} {s : Nat → Nat} {post : Nat} {msgs : Nat → Nat → Nat} {chals : Nat → Nat} : Tracks I id g s₀ es im s →
      Lucky (accOf I mg.code mg.vk (pair (root I.H I.alu I.sg I.ex im.com s) post) zeros zeros) (num mg.bound) (moveGoal I im new s post) mg.rounds noMsgs zeros msgs chals →
      Lucked I id g s₀ (es ++ [.upgrade new mg post msgs chals])
  | later {es : List Event} (e : Event) : Lucked I id g s₀ es → Lucked I id g s₀ (es ++ [e])

theorem Excused.lucked {Q : Nat → Nat → Prop} (one : OneToOne I) {id : Identity} {g : Impl} {s₀ : Nat → Nat} {es : List Event} (x : Excused I Q id g s₀ es) : Lucked I id g s₀ es := by
  induction x with
  | clash _ c =>
    obtain ⟨a, b, x, y, _, _, ne, e⟩ := c.queried
    obtain ⟨rfl, rfl⟩ := one a b x y e
    exact (ne rfl).elim
  | luckyStep t l => exact .step t l
  | luckyUpgrade t l => exact .upgrade t l
  | later e _ ih => exact .later e ih

/-- The verifiers of this history take one message: the first, each that was put in force, and those of the changes of layout. -/
def OneMessage (g : Impl) (es : List Event) : Prop :=
  g.rounds = 0 ∧ ∀ e ∈ es, (∀ new, e.puts = some new → new.rounds = 0) ∧ ∀ new mg post msgs chals, e = .upgrade new mg post msgs chals → mg.rounds = 0

theorem OneMessage.before {g : Impl} {es : List Event} {e : Event} (h : OneMessage g (es ++ [e])) : OneMessage g es := ⟨h.1, fun x m => h.2 x (List.mem_append_left _ m)⟩

theorem Tracks.oneMessage {id : Identity} {g im : Impl} {s₀ s : Nat → Nat} {es : List Event} (t : Tracks I id g s₀ es im s) (h : OneMessage g es) : im.rounds = 0 := by
  induction t with
  | nil => exact h.1
  | step _ _ ih => exact ih h.before
  | upgrade _ _ _ => exact (h.2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl))).1 _ rfl
  | improve _ _ _ => exact (h.2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl))).1 _ rfl

/-- **Whoever draws no challenge is not lucky.** -/
theorem Lucked.none {id : Identity} {g : Impl} {s₀ : Nat → Nat} {es : List Event} (x : Lucked I id g s₀ es) : ¬ OneMessage g es := by
  induction x with
  | step t l => intro h; rw [t.oneMessage h.before] at l; exact l
  | upgrade t l => intro h; rw [(h.2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl))).2 _ _ _ _ _ rfl] at l; exact l
  | later _ _ ih => exact fun h => ih h.before

/-- **Every history of replacements, deferred or not, keeps the identity**, where no two blocks have one hash: the verifier in force is admitted, and a state with the invariant of the one that the root is written for opens the root and
was reached from the first by the history that the identity allows; or a challenge was a bad one, at a named place, which is no outcome when all verifiers take one message. -/
theorem history_kept (one : OneToOne I) (hl : Lawful I.alu) {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g) (h₀ : holds I.H I.alu I.sg I.ex g.inv s₀) {es : List Event} {c : Cell'}
    (run : Run' I id ⟨g, g, root I.H I.alu I.sg I.ex g.com s₀⟩ es c) (cost : LobCost I g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = root I.H I.alu I.sg I.ex c.written.com s ∧ holds I.H I.alu I.sg I.ex c.written.inv s ∧ Tracks I id g s₀ es c.written s) ∨ (¬ OneMessage g es ∧ Lucked I id g s₀ es)) :=
  have h := deferred_chain_sound (empty_query_cover I one) hl hg h₀ run cost
  ⟨h.1, h.2.elim .inl fun x => .inr ⟨(x.lucked one).none, x.lucked one⟩⟩

/-- The same of the chain without deferrals (`genealogy_chain_sound`). -/
theorem genealogy_kept (one : OneToOne I) (hl : Lawful I.alu) {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g) (h₀ : holds I.H I.alu I.sg I.ex g.inv s₀) {es : List Event} {c : Cell}
    (run : Run I id ⟨g, root I.H I.alu I.sg I.ex g.com s₀⟩ es c) (cost : LobCost I g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = root I.H I.alu I.sg I.ex c.impl.com s ∧ holds I.H I.alu I.sg I.ex c.impl.inv s ∧ Tracks I id g s₀ es c.impl s) ∨ (¬ OneMessage g es ∧ Lucked I id g s₀ es)) :=
  have h := genealogy_chain_sound (empty_query_cover I one) hl hg h₀ run cost
  ⟨h.1, h.2.elim .inl fun x => .inr ⟨(x.lucked one).none, x.lucked one⟩⟩

/-- **After an improvement nobody needs its author**, where no two blocks have one hash: whoever has a proof for the old verifier, and the signatures of the new step, has one for the new by the programs of the move. -/
theorem ransom_eliminated (one : OneToOne I) (hl : Lawful I.alu) {id : Identity} {a b : Impl} {t : Translation}
    (he : Equivalent id a b t) {s : Nat → Nat} (hi : holds I.H I.alu I.sg I.ex a.inv s) {post ctx : Nat} {inn out m : Nat → Nat}
    (took : Acc I.H I.alu I.sg I.ex a.code (vkOf I a.vk) (head (root I.H I.alu I.sg I.ex a.com s) post ctx) inn out (single m) zeros) (g : Nat → Nat)
    (signed : Resigned I.H I.alu I.sg I.ex id.ports a.view s (dig I.H id.ports ctx (root I.H I.alu I.sg I.ex a.com s) post inn out)
      (dig I.H id.ports ctx (root I.H I.alu I.sg I.ex b.com (look I.H I.alu I.sg I.ex t.to s))
        (root I.H I.alu I.sg I.ex b.com (landed I.H I.alu I.sg I.ex a.com t.nxt s post ctx inn out m)) inn out) g) :
    Acc I.H I.alu I.sg I.ex b.code (vkOf I b.vk)
      (head (root I.H I.alu I.sg I.ex b.com (look I.H I.alu I.sg I.ex t.to s))
        (root I.H I.alu I.sg I.ex b.com (landed I.H I.alu I.sg I.ex a.com t.nxt s post ctx inn out m)) ctx)
      inn out (single (tab I.H I.alu I.sg I.ex (seen s (root I.H I.alu I.sg I.ex a.com s) post ctx inn out g m) t.wit zeros)) zeros := by
  have translated := (paretoEquiv_eliminates_ransom hl he hi (post := post) (ctx := ctx) (inn := inn)
    (out := out) (m := m) took).resolve_right (fun c => no_clash _ _ _ one _ _ (ClashAt.clash c.2))
  exact translated.1 g signed

/-- **The holders' first move after a deferral, and the next step**, where no two blocks have one hash: the state behind the root held reads the same at every port in the new layout, and the step from there is within the floor; or a
challenge of one of the two transcripts was a bad one. -/
theorem pending_step_kept (one : OneToOne I) (hl : Lawful I.alu) {id : Identity} {old new : Impl} {mg : Mig} (ha : Admits id new)
    (lbl : Holds I.H I.alu I.sg I.ex (vkOf I new.vk) new.labels) (hc : Carries mg old new) {s : Nat → Nat}
    (hi : holds I.H I.alu I.sg I.ex old.inv s) {mid post ctx : Nat} {inn out : Nat → Nat} {msgs msgs' : Nat → Nat → Nat}
    {chals chals' : Nat → Nat}
    (moved : Took I mg.code mg.vk mg.rounds (pair (root I.H I.alu I.sg I.ex old.com s) mid) zeros zeros msgs chals)
    (took : Took I new.code new.vk new.rounds (head mid post ctx) inn out msgs' chals') :
    (∃ s₁, mid = root I.H I.alu I.sg I.ex new.com s₁ ∧ holds I.H I.alu I.sg I.ex new.inv s₁ ∧
        (∀ i, look I.H I.alu I.sg I.ex old.view s i = look I.H I.alu I.sg I.ex new.view s₁ i) ∧
        ((∃ s₂, post = root I.H I.alu I.sg I.ex new.com s₂ ∧ holds I.H I.alu I.sg I.ex new.inv s₂ ∧
            Floor I.H I.alu I.sg I.ex id.ports new.view (dig I.H id.ports ctx mid post inn out) s₁ s₂ inn out) ∨
          Lucky (accOf I new.code new.vk (head mid post ctx) inn out) (num new.bound) (stepGoal I id new s₁ post ctx inn out)
            new.rounds noMsgs zeros msgs' chals')) ∨
      Lucky (accOf I mg.code mg.vk (pair (root I.H I.alu I.sg I.ex old.com s) mid) zeros zeros) (num mg.bound)
        (moveGoal I old new s mid) mg.rounds noMsgs zeros msgs chals := by
  rcases pending_migration_step_sound (empty_query_cover I one) hl ha lbl hc hi moved took with ⟨s₁, h1, h2, h3, h4 | c | l⟩ | c | l
  · exact .inl ⟨s₁, h1, h2, h3, .inl h4⟩
  · obtain ⟨_, _, _, _, h, _⟩ := c.queried; exact h.elim
  · exact .inl ⟨s₁, h1, h2, h3, .inr l⟩
  · obtain ⟨_, _, _, _, h, _⟩ := c.queried; exact h.elim
  · exact .inr l

end

#assert_std_axioms Excused.lucked Lucked.none history_kept genealogy_kept ransom_eliminated pending_step_kept
#assert_std_axioms run'_run run'_admits deferred_chain_sound defer_any_root deferred_way_out pending_migration_step_sound
  deferred_then_settled

/-- A verifier testing b+1 consecutive challenges can supply the distinct
challenges required by round soundness, at any starting challenge. -/
theorem consecutive_challenges (start b : Nat) : Distinct (fun i => start + i) b := by
  intro i d r hb eq
  have step : VkRefinement.add i (Nat.succ d) = i + d + 1 := by
    clear hb eq
    induction d with
    | zero => rfl
    | succ d ih => exact congrArg Nat.succ ih
  change start + i = start + VkRefinement.add i (Nat.succ d) at eq
  omega

namespace PendingMigration

variable (I : Interp) (blind : Nat → Nat → Nat)

/-- The statement proved inside a hidden step, with a separate guard signature on its public digest. -/
def Accepted (p : PendingMigration) : Prop :=
  (∃ w, p.Opens I.H blind wallet.ports w) ∧ Signed I.sg p.guard p.signedDigest

/-- The public guard check supplies the signature used by the implementation.
The signature is on the randomized digest of this particular opening. -/
theorem guard_signed {p : PendingMigration} {w : Opening}
    (opened : p.Opens I.H blind wallet.ports w) (r s : Nat)
    (checked : I.sg p.guard p.signedDigest r s = 1) :
    Signed I.sg p.guard (dig I.H wallet.ports (I.H w.fresh p.ctx) (I.H (I.H w.a w.b) p.guard)
      (I.H (I.H w.a' w.b') p.guard) p.inn p.out) := by
  rw [← opened.2.2.1]
  exact ⟨r, s, checked⟩

/-- Refinement of the hidden relation to the two original machine predicates. Only one public step
is needed. Its holder can reconstruct both messages directly, even for an exit. -/
theorem one_move_sound {p : PendingMigration} (accepted : Accepted I blind p) :
    ∃ (w : Opening) (msg : Nat → Nat),
      let s := w.before p.guard
      let next := w.after p.guard
      let moved := look I.H I.alu I.sg I.ex chainToTree.to s
      let old := root I.H I.alu I.sg I.ex chainCom s
      let mid := root I.H I.alu I.sg I.ex treeCom moved
      let post := root I.H I.alu I.sg I.ex treeCom next
      p.oldRoot = wrap blind w.prior old ∧ p.newRoot = blind w.fresh post ∧
      (∀ i, look I.H I.alu I.sg I.ex chainView s i = look I.H I.alu I.sg I.ex treeView moved i) ∧
      Took I toTree.code toTree.vk 0 (pair old mid) zeros zeros (fun _ => s) zeros ∧
      Took I treeImpl.code treeImpl.vk 0 (head mid post (I.H w.fresh p.ctx)) p.inn p.out (fun _ => msg) zeros ∧
      Floor I.H I.alu I.sg I.ex wallet.ports treeView p.signedDigest moved next p.inn p.out := by
  obtain ⟨⟨w, ho, hn, hd, ha, hb⟩, r, t, hs⟩ := accepted
  refine ⟨w, push w.a (push w.b (push p.guard (push w.a' (push w.b' (push p.guard (push r (push t zeros))))))),
    ho, hn, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro (_ | _ | _ | i) <;> rfl
  · rw [hd] at hs
    exact ⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, fun _ _ yes => yes hs⟩
  · rintro (_ | _ | _ | i)
    · exact ha
    · exact hb
    · exact fun _ _ yes => yes ⟨r, t, hs⟩
    · trivial

/-- An explicit opening for taking both balances out. No migration witness has to be supplied
by the party who offered the upgrade. -/
theorem exit_opens (a b k ctx fresh : Nat) (prior : Option Nat) :
    let d := dig I.H wallet.ports (I.H fresh ctx) (I.H (I.H a b) k) (I.H (I.H 0 0) k) zeros (pair a b)
    Opens I.H blind wallet.ports ⟨wrap blind prior (I.H a (I.H b (I.H k 0))), blind fresh (I.H (I.H 0 0) k),
      k, ctx, zeros, pair a b, d⟩ ⟨a,b,0,0,prior,fresh⟩ := by
  have plus : ∀ n, n = VkRefinement.add 0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  exact ⟨rfl, rfl, rfl, plus a, plus b⟩

theorem exit_available (a b k ctx fresh : Nat) (prior : Option Nat) :
    let d := dig I.H wallet.ports (I.H fresh ctx) (I.H (I.H a b) k) (I.H (I.H 0 0) k) zeros (pair a b)
    Signed I.sg k d →
    Accepted I blind ⟨wrap blind prior (I.H a (I.H b (I.H k 0))), blind fresh (I.H (I.H 0 0) k),
      k, ctx, zeros, pair a b, d⟩ := by
  intro d signed
  exact ⟨⟨_, exit_opens I blind a b k ctx fresh prior⟩, signed⟩

open Dsig.Crypto.PadCouplingZk

/-- The private input slots of this relation always have the same shape. -/
def Opening.tape (w : Opening) : List (BitVec 64) :=
  let limbs := fun n : Nat => (List.range 4).map fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i))
  [w.a, w.b, w.a', w.b'].map (BitVec.ofNat 64) ++ limbs (w.prior.getD 0) ++ limbs w.fresh

/-- One-time pads on the private input messages admit a bijective change of coins. This
concerns the masked view, leaving the hiding of commitments to the opening protocol. -/
theorem private_view (G : Char2Group (BitVec 64)) (w v : Opening) (pads : PadStream (BitVec 64)) :
    let x := w.tape
    let y := v.tape
    maskStream G pads x = maskStream G (shiftStream G x y pads) y ∧
    shiftStream G x y (shiftStream G x y pads) = pads :=
  ⟨maskStream_shift G w.tape v.tape rfl pads, shiftStream_involutive G w.tape v.tape pads⟩

#assert_std_axioms consecutive_challenges guard_signed one_move_sound exit_opens exit_available private_view

end PendingMigration

end PanZk.ZkLean.AgileVerifier
