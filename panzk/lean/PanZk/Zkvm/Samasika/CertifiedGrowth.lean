-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Finality
import PanZk.Zkvm.Samasika.Theorem2

/-!
# The chain grows while the quorum is away, and the quorum certifies what grew

`Finality` has the certificates: a block that more than two thirds of the stake signed is final. Here is what the
producers and the stakers do between two certificates, however long that is.

**Producers** build in every slot they win, on the chain they hold: of the chains they are shown, those that have the
last block they know certified or locked, and among those what the lottery's rule prefers (`tipHaving`, the fold of
`Finality.takeTip`). They do not wait for a lock.

* `CertifiedRun`: a run in which, from some slot on, every producer on the rules builds so. `CertifiedRun.has`: its
  blocks all have the certified block. `CertifiedRun.after`: the blocks above the certified one are a run of
  `Theorem2` under the same rule, with the slots before that slot counted as won off the rules. So for every rule
  that `Theorem2.Rule` holds of, the chain above a certificate has common prefix, existential chain quality, chain
  growth and chain quality whether or not another certificate ever comes (`CertifiedRun.sound`), and the two facts
  that `Finality.CertRun` assumes of its producers are consequences of the rule (`CertifiedRun.certRun`). A run of
  `Theorem2` is the case in which only the genesis block is certified (`CertifiedRun.genesis`).

**Stakers** vote, after the last lock, for a block at any height above it; a lock there locks every block up to it,
and the statements stay one a block, in order (`spanOn`, `Next`, `LockedAhead`).

* `stakers_sign_one_statement`: stakers on the rules sign one statement a number between them, the same history and
  the same block, however far ahead of the last lock each lock was.
* `lockedAhead_one_block`, `lockedAhead_height`: statement number `k` is of a chain of `k` blocks, each statement's
  the one before it and one block, so a staker that signs by the rule keeps `Net.Ruled.onward` (`signsAhead_onward`).
* Votes follow a lock, never a certificate alone: a statement inside a locked span is certified before the span's
  last, and a lock by the votes after it locks nothing (`tooth_votes_follow_a_lock_not_a_certificate`). A staker on
  the rules precommits only after a lock it holds (`VotesAtLocks`), so whoever is shown a lock may sign the statements
  of its span without knowing the locks before it (`holder_signs_locked`).
* A staker on the rules prevotes only a block of a chain it holds (`PrevotesHeld`). So a locked block is on a chain
  that a staker on the rules held when it voted (`locked_is_held`), and against any chain a party on the rules holds
  then or later it has, or is within, the block of every pivot that was `delay` old when the votes were cast
  (`lock_keeps_what_settled`): the quorum that returns certifies the chain that grew, and nothing the lottery had
  settled is left. `next_statements_are_held` is that for the statements signed after the lock.
* `a_returning_quorum_locks`: the block of such a pivot is on the chain of every staker on the rules, so the rules let
  all of them prevote it, and stakers with more than two thirds of the stake that are back lock it in one round.

Not covered: that the votes end when messages are delayed; `Theorem2.Rule` for `betterChain` on the chains above a
certificate (`Run.rule_ours` is from the genesis block: its windows and seeds are counted from there); that a block
whose parent is not locked carries no orders (the ledger's rule, in the node).
-/

namespace PanZk.Zkvm.Samasika.Finality

set_option autoImplicit false

/-! ## A lock ahead of the last one -/

section Ahead

variable {ι α : Type}

/-- The statements of the blocks `w`, newest first, that stand on the chain `c`, after the statement `h`: one a
block. -/
def spanOn (h : Statement α) (c : List α) : List α → Statement α
  | [] => h
  | b :: w => (b :: w ++ c) :: spanOn h c w

theorem suffix_spanOn (h : Statement α) (c : List α) : ∀ w, h <:+ spanOn h c w
  | [] => List.suffix_refl _
  | _ :: w => (suffix_spanOn h c w).trans (List.suffix_cons _ _)

theorem spanOn_length (h : Statement α) (c : List α) : ∀ w, (spanOn h c w).length = w.length + h.length
  | [] => by simp [spanOn]
  | _ :: w => by simp [spanOn, spanOn_length h c w]; omega

theorem spanOn_head (h : Statement α) : ∀ w, (spanOn h (h.headD []) w).headD [] = w ++ h.headD []
  | [] => rfl
  | _ :: _ => rfl

/-- The statements of a part of the span are within those of the whole. -/
theorem spanOn_suffix (h : Statement α) (c : List α) : ∀ {w w' : List α}, w' <:+ w → spanOn h c w' <:+ spanOn h c w
  | [], _, s => by rw [List.eq_nil_of_suffix_nil s]; exact List.suffix_refl _
  | b :: w, w', s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact List.suffix_refl _
    · exact (spanOn_suffix h c s).trans (List.suffix_cons _ _)

/-- **The next lock after the statement `h`**: by the votes that follow `h`, with its table, of the block `w ++ c` some
blocks above the block `c` that `h` has last. It locks every block of `w`, and `p` is the statement of the last. -/
def Next (N : Net ι α) (V : Statement α → Votes ι (List α)) (h p : Statement α) : Prop :=
  ∃ (w : List α) (r : Nat), w ≠ [] ∧ Locked (N.table h) (V h) r (w ++ h.headD []) ∧ p = spanOn h (h.headD []) w

/-- Locks lead from the statement `h` to the statement `q`. -/
inductive LockedTo (N : Net ι α) (V : Statement α → Votes ι (List α)) : Statement α → Statement α → Prop
  | refl (h : Statement α) : LockedTo N V h h
  | step {h m q : Statement α} : LockedTo N V h m → Next N V m q → LockedTo N V h q

/-- **A statement whose blocks are locked**: it is within the statements that the locks lead to from the genesis block. -/
def LockedAhead (N : Net ι α) (V : Statement α → Votes ι (List α)) (s : Statement α) : Prop :=
  ∃ p, LockedTo N V [] p ∧ s <:+ p

/-- **The decision rule.** A staker on the rules signs a statement whose blocks are locked. Which statements were
certified, and which of them it has seen, does not enter. -/
def SignsAhead (N : Net ι α) (off : ι → Bool) (V : Statement α → Votes ι (List α)) : Prop :=
  ∀ i s, off i = false → N.signs i s → LockedAhead N V s

variable {N : Net ι α} {V : Statement α → Votes ι (List α)}

theorem Next.suffix {h p : Statement α} (n : Next N V h p) : h <:+ p := by
  obtain ⟨w, _, _, _, rfl⟩ := n
  exact suffix_spanOn _ _ w

theorem LockedTo.suffix {h q : Statement α} (l : LockedTo N V h q) : h <:+ q := by
  induction l with
  | refl => exact List.suffix_refl _
  | step _ n ih => exact ih.trans n.suffix

theorem LockedTo.trans {a b c : Statement α} (l : LockedTo N V a b) (l' : LockedTo N V b c) : LockedTo N V a c := by
  induction l' with
  | refl => exact l
  | step _ n ih => exact .step ih n

/-- The first lock on the way. -/
theorem LockedTo.first {h q : Statement α} (l : LockedTo N V h q) : h = q ∨ ∃ p, Next N V h p ∧ LockedTo N V p q := by
  induction l with
  | refl => exact .inl rfl
  | step _ n ih =>
    rcases ih with e | ⟨p, np, lp⟩
    · subst e; exact .inr ⟨_, n, .refl _⟩
    · exact .inr ⟨p, np, .step lp n⟩

/-- **One lock follows a statement**, while at most a third of each table's stake is off the rules. -/
theorem Next.unique {off : ι → Bool} (hV : ∀ h, Follows (N.table h) off (V h)) (ho : ∀ h, (N.table h).Third off)
    {h p p' : Statement α} (n : Next N V h p) (n' : Next N V h p') : p = p' := by
  obtain ⟨w, r, _, l, rfl⟩ := n
  obtain ⟨w', r', _, l', rfl⟩ := n'
  rw [List.append_cancel_right (one_lock (hV h) (ho h) l l')]

/-- Of two statements that locks lead to, the locks lead from one to the other. -/
theorem lockedTo_comparable {off : ι → Bool} (hV : ∀ h, Follows (N.table h) off (V h))
    (ho : ∀ h, (N.table h).Third off) {a p q : Statement α} (lp : LockedTo N V a p) (lq : LockedTo N V a q) :
    LockedTo N V p q ∨ LockedTo N V q p := by
  induction lp with
  | refl => exact .inl lq
  | step _ n ih =>
    rcases ih with l | l
    · rcases l.first with e | ⟨p', n', l'⟩
      · subst e; exact .inr (.step (.refl _) n)
      · rw [Next.unique hV ho n n']; exact .inl l'
    · exact .inr (.step l n)

/-- **Statements of one number whose blocks are locked are one statement**, however far ahead of the lock before it
each lock was. -/
theorem lockedAhead_unique {off : ι → Bool} (hV : ∀ h, Follows (N.table h) off (V h))
    (ho : ∀ h, (N.table h).Third off) {s s' : Statement α} (l : LockedAhead N V s) (l' : LockedAhead N V s')
    (e : s.length = s'.length) : s = s' := by
  obtain ⟨p, lp, sp⟩ := l
  obtain ⟨q, lq, sq⟩ := l'
  have both : ∃ t, s <:+ t ∧ s' <:+ t := by
    rcases lockedTo_comparable hV ho lp lq with c | c
    · exact ⟨q, sp.trans c.suffix, sq⟩
    · exact ⟨p, sp, sq.trans c.suffix⟩
  obtain ⟨t, a, b⟩ := both
  exact (List.suffix_of_suffix_length_le a b (Nat.le_of_eq e)).eq_of_length e

/-- **Stakers on the rules sign one statement a number between them**, while at most a third of each table's stake is
off the rules: the same history and the same block, so their signatures add up, whether each block was locked in its
turn or a lock came many blocks ahead of the one before. Each then also signs one statement a number itself
(`Net.Ruled.once`), which it does in any case by what it wrote down before it signed. -/
theorem stakers_sign_one_statement {off : ι → Bool} (hV : ∀ h, Follows (N.table h) off (V h))
    (ho : ∀ h, (N.table h).Third off) (hS : SignsAhead N off V) {i j : ι} (hi : off i = false) (hj : off j = false)
    {s s' : Statement α} (si : N.signs i s) (sj : N.signs j s') (e : s.length = s'.length) : s = s' :=
  lockedAhead_unique hV ho (hS i s hi si) (hS j s' hj sj) e

/-- A lock makes every statement of its span a statement whose blocks are locked. -/
theorem locked_span {h : Statement α} (lh : LockedTo N V [] h) {w w' : List α} {r : Nat} (ne : w ≠ [])
    (l : Locked (N.table h) (V h) r (w ++ h.headD [])) (s : w' <:+ w) : LockedAhead N V (spanOn h (h.headD []) w') :=
  ⟨_, .step lh ⟨w, r, ne, l, rfl⟩, spanOn_suffix h _ s⟩

/-- Each statement's chain is the chain of the statement before it and one block. -/
def OneABlock (s : Statement α) : Prop := ∀ b g, b :: g <:+ s → ∃ x, b = x :: g.headD []

theorem oneABlock_spanOn {h : Statement α} (o : OneABlock h) : ∀ w, OneABlock (spanOn h (h.headD []) w)
  | [] => o
  | x :: w => fun b g s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨x, by rw [spanOn_head]; rfl⟩
    · exact oneABlock_spanOn o w b g s

theorem LockedTo.oneABlock {h q : Statement α} (l : LockedTo N V h q) (o : OneABlock h) : OneABlock q := by
  induction l with
  | refl => exact o
  | step _ n ih =>
    obtain ⟨w, _, _, _, rfl⟩ := n
    exact oneABlock_spanOn ih w

/-- **One statement a block.** A statement whose blocks are locked has the chain of the statement before it and one
block more; the first has one block. -/
theorem lockedAhead_one_block {b : List α} {g : Statement α} (l : LockedAhead N V (b :: g)) : ∃ x, b = x :: g.headD [] := by
  obtain ⟨p, lp, sp⟩ := l
  exact lp.oneABlock (fun _ _ s => absurd (List.eq_nil_of_suffix_nil s) (List.cons_ne_nil _ _)) b g sp

/-- So statement number `k` is of a chain of `k` blocks. -/
theorem lockedAhead_height : ∀ (g : Statement α) (b : List α), LockedAhead N V (b :: g) → b.length = g.length + 1
  | [], b, l => by
    obtain ⟨x, rfl⟩ := lockedAhead_one_block l
    rfl
  | c :: g, b, l => by
    obtain ⟨x, rfl⟩ := lockedAhead_one_block l
    obtain ⟨p, lp, sp⟩ := l
    have := lockedAhead_height g c ⟨p, lp, (List.suffix_cons _ _).trans sp⟩
    simp only [List.headD_cons, List.length_cons] at this ⊢
    omega

/-- A staker that signs by the rule signs for a block that has the block certified before it (`Net.Ruled.onward`). -/
theorem signsAhead_onward {off : ι → Bool} (hS : SignsAhead N off V) {i : ι} (hi : off i = false) (b c : List α)
    (h : Statement α) (s : N.signs i (b :: c :: h)) : c <:+ b := by
  obtain ⟨x, rfl⟩ := lockedAhead_one_block (hS i _ hi s)
  exact List.suffix_cons _ _

/-- **Votes follow a lock.** A staker on the rules precommits only in the votes after a statement that locks lead to:
a lock it holds, never a certificate alone, since a statement inside a locked span is certified before the span's last. -/
def VotesAtLocks (N : Net ι α) (off : ι → Bool) (V : Statement α → Votes ι (List α)) : Prop :=
  ∀ i h r v, off i = false → (V h).precommit r i v = true → LockedTo N V [] h

/-- So every lock anybody is shown is a lock after a lock, while at most two thirds of each table's stake are off the
rules: a staker need not know the locks before it. -/
theorem lock_is_at_a_lock {off : ι → Bool} (two : ∀ h, (N.table h).TwoThirds off) (hv : VotesAtLocks N off V)
    {h : Statement α} {r : Nat} {v : List α} (l : Locked (N.table h) (V h) r v) : LockedTo N V [] h := by
  obtain ⟨i, _, pi, oi⟩ := Table.quorum_has (two h) l
  exact hv i h r v oi pi

/-- **Whoever holds a lock may sign the statements of its span**: they are statements whose blocks are locked. -/
theorem holder_signs_locked {off : ι → Bool} (two : ∀ h, (N.table h).TwoThirds off) (hv : VotesAtLocks N off V)
    {h : Statement α} {w w' : List α} {r : Nat} (ne : w ≠ []) (l : Locked (N.table h) (V h) r (w ++ h.headD []))
    (s : w' <:+ w) : LockedAhead N V (spanOn h (h.headD []) w') :=
  locked_span (lock_is_at_a_lock two hv l) ne l s

/-! ### Votes after a certificate inside a span -/

/-- After the genesis block three of `toyTable`'s four stakers lock block 8 on block 7, two blocks ahead. After the
statement of block 7 alone, which is inside that span, the same three lock block 9 on block 7. -/
def toyAheadVotes : Statement Nat → Votes Nat (List Nat) := fun h =>
  ⟨fun r i v => decide (r = 0 ∧ i < 3 ∧ (h = [] ∧ v = [8, 7] ∨ h = [[7]] ∧ v = [9, 7])),
   fun r i v => decide (r = 0 ∧ i < 3 ∧ (h = [] ∧ v = [8, 7] ∨ h = [[7]] ∧ v = [9, 7]))⟩

def toyAhead : Net Nat Nat := ⟨fun _ => toyTable, fun _ _ => False⟩

theorem toyAheadVotes_follow (h : Statement Nat) : Follows toyTable toyOff (toyAheadVotes h) where
  prevote_once i r v w _ h₁ h₂ := by
    simp only [toyAheadVotes, decide_eq_true_eq] at h₁ h₂
    rcases h₁.2.2 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h₂.2.2 with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | (rw [a] at b; cases b)
  precommit_polka i r v _ h₁ := by
    simp only [toyAheadVotes, decide_eq_true_eq] at h₁
    obtain ⟨rfl, _, c⟩ := h₁
    rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  locked i r r' v w _ lt h₁ h₂ _ := by
    simp only [toyAheadVotes, decide_eq_true_eq] at h₁ h₂
    omega

/-- **A lock by the votes after a statement inside a span locks nothing.** The lock two blocks ahead makes the
statements of blocks 7 and 8. The votes after the statement of block 7 lock block 9 with every staker following the
rules of the two votes, and the statement of block 9 is not one whose blocks are locked: had votes followed any
certified statement, two statements of number 2 would both be signed by stakers on the rules. -/
theorem tooth_votes_follow_a_lock_not_a_certificate :
    (∀ h, Follows (toyAhead.table h) toyOff (toyAheadVotes h)) ∧ LockedAhead toyAhead toyAheadVotes [[8, 7], [7]] ∧
      LockedAhead toyAhead toyAheadVotes [[7]] ∧ Next toyAhead toyAheadVotes [[7]] [[9, 7], [7]] ∧
      ¬ LockedAhead toyAhead toyAheadVotes [[9, 7], [7]] := by
  have two : LockedTo toyAhead toyAheadVotes [] [[8, 7], [7]] :=
    .step (.refl _) ⟨[8, 7], 0, by decide, by decide, rfl⟩
  have a : LockedAhead toyAhead toyAheadVotes [[8, 7], [7]] := ⟨_, two, List.suffix_refl _⟩
  refine ⟨toyAheadVotes_follow, a, ⟨_, two, List.suffix_cons _ _⟩, ⟨[9], 0, by decide, by decide, rfl⟩, fun b => ?_⟩
  exact absurd (lockedAhead_unique (off := toyOff) toyAheadVotes_follow (fun _ => (by decide : toyTable.Third toyOff)) b a rfl) (by decide)

end Ahead

/-! ## What a producer builds on -/

section Producers

variable {β : Type} [DecidableEq β]

/-- **The chain a party holds that has the block `cert`**, certified or locked, after it was shown the chains `evs`
in order: it begins at that block and takes a chain it is shown when the chain has the block and the rule prefers it
to the one it holds. Beyond the block the rule is the lottery's own. -/
def tipHaving (better : Nat → List β → List β → Bool) (cert : List β) (evs : List (Nat × List β)) : List β :=
  evs.foldl (fun cur e => if cert.isSuffixOf e.2 && better e.1 e.2 cur then e.2 else cur) cert

theorem fold_has (better : Nat → List β → List β → Bool) (cert : List β) : ∀ (evs : List (Nat × List β)) (cur : List β),
    cert <:+ cur → cert <:+ evs.foldl (fun cur e => if cert.isSuffixOf e.2 && better e.1 e.2 cur then e.2 else cur) cur
  | [], _, h => h
  | e :: evs, cur, h => by
    rw [List.foldl_cons]
    refine fold_has better cert evs _ ?_
    by_cases c : (cert.isSuffixOf e.2 && better e.1 e.2 cur) = true
    · rw [ite_eq_left c]
      simp only [Bool.and_eq_true, List.isSuffixOf_iff_suffix] at c
      exact c.1
    · rw [ite_eq_right c]; exact h

/-- **The chain it holds has the block**, whatever it is shown and whatever the rule prefers. -/
theorem tipHaving_has (better : Nat → List β → List β → Bool) (cert : List β) (evs : List (Nat × List β)) :
    cert <:+ tipHaving better cert evs :=
  fold_has better cert evs cert (List.suffix_refl _)

theorem fold_having (better : Nat → List β → List β → Bool) (cert : List β) : ∀ (evs : List (Nat × List β)) (cur : List β),
    evs.foldl (fun cur e => if cert.isSuffixOf e.2 && better e.1 e.2 cur then e.2 else cur) cur =
      (having Prod.snd cert evs).foldl (fun cur e => if better e.1 e.2 cur then e.2 else cur) cur
  | [], _ => rfl
  | e :: evs, cur => by
    unfold having
    rw [List.filter_cons, List.foldl_cons]
    cases c : cert.isSuffixOf e.2 with
    | true =>
      simp only [↓reduceIte, List.foldl_cons, Bool.true_and]
      exact fold_having better cert evs _
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact fold_having better cert evs _

/-- It is the lottery's rule on the candidates of `Finality.takeTip`: the chains shown that have the block. -/
theorem tipHaving_eq_having (better : Nat → List β → List β → Bool) (cert : List β) (evs : List (Nat × List β)) :
    tipHaving better cert evs =
      (having Prod.snd cert evs).foldl (fun cur e => if better e.1 e.2 cur then e.2 else cur) cert :=
  fold_having better cert evs cert

/-- With nothing certified but the genesis block it is the chain of `Theorem2.tipAfter`. -/
theorem tipHaving_nil (better : Nat → List β → List β → Bool) (evs : List (Nat × List β)) :
    tipHaving better [] evs = tipAfter better evs := by
  unfold tipHaving tipAfter
  congr 1

/-- The chains shown that have `cert`, as their blocks above it. -/
def aboveEvents (cert : List β) (evs : List (Nat × List β)) : List (Nat × List β) :=
  evs.filterMap fun e => if cert.isSuffixOf e.2 then some (e.1, e.2.take (e.2.length - cert.length)) else none

omit [DecidableEq β] in
theorem take_above (x cert : List β) : (x ++ cert).take ((x ++ cert).length - cert.length) = x := by simp

theorem mem_aboveEvents {cert : List β} {evs : List (Nat × List β)} {n : Nat} {x : List β} :
    (n, x) ∈ aboveEvents cert evs ↔ (n, x ++ cert) ∈ evs := by
  unfold aboveEvents
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, l⟩, he, h⟩
    by_cases c : cert.isSuffixOf l = true
    · obtain ⟨y, rfl⟩ := List.isSuffixOf_iff_suffix.mp c
      simp only [c, ↓reduceIte, take_above, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he
    · simp only [c] at h
      cases h
  · intro he
    refine ⟨(n, x ++ cert), he, ?_⟩
    have c : cert.isSuffixOf (x ++ cert) = true := List.isSuffixOf_iff_suffix.mpr (List.suffix_append _ _)
    simp only [c, ↓reduceIte, take_above]

theorem fold_above (better : Nat → List β → List β → Bool) (cert : List β) : ∀ (evs : List (Nat × List β)) (x : List β),
    (aboveEvents cert evs).foldl (fun cur e => if better e.1 (e.2 ++ cert) (cur ++ cert) then e.2 else cur) x ++ cert =
      evs.foldl (fun cur e => if cert.isSuffixOf e.2 && better e.1 e.2 cur then e.2 else cur) (x ++ cert)
  | [], _ => rfl
  | (n, l) :: evs, x => by
    by_cases c : cert.isSuffixOf l = true
    · obtain ⟨y, rfl⟩ := List.isSuffixOf_iff_suffix.mp c
      have e : aboveEvents cert ((n, y ++ cert) :: evs) = (n, y) :: aboveEvents cert evs := by
        unfold aboveEvents
        rw [List.filterMap_cons_some (b := (n, y)) (by simp only [c, ↓reduceIte, take_above])]
      rw [e, List.foldl_cons, List.foldl_cons, c, Bool.true_and]
      by_cases b : better n (y ++ cert) (x ++ cert) = true
      · simp only [b, ↓reduceIte]; exact fold_above better cert evs y
      · simp only [b]; exact fold_above better cert evs x
    · have e : aboveEvents cert ((n, l) :: evs) = aboveEvents cert evs := by
        unfold aboveEvents
        rw [List.filterMap_cons_none (by simp [c])]
      rw [e, List.foldl_cons]
      simp only [c, Bool.false_and]
      exact fold_above better cert evs x

variable (slot : β → Nat)

/-- **A run with a certified block, by what its producers do.** Every chain anybody made up to slot `upto`, as in
`Theorem2.Run`, and the block `cert` that every producer on the rules holds from slot `from_` on: certified, locked, or
with a quorum of prevotes. From then on a producer on the rules builds on `tipHaving`: of the chains it was shown, on
what the rule prefers among those that have the block. Of what was built before `from_`, by whom and on what, nothing
is asked. -/
structure CertifiedRun (W : Wins) (delay upto : Nat) (better : Nat → List β → List β → Bool) where
  chain : List β → Prop
  ruled : List β → Bool
  shown : List β → Prop
  delay_pos : 0 < delay
  tail : ∀ {b : β} {l : List β}, chain (b :: l) → chain l
  later : ∀ {b : β} {l : List β}, chain (b :: l) → label slot l < slot b
  ruled_chain : ∀ {l : List β}, ruled l = true → chain l
  ruled_nil : ruled [] = false
  ruled_before : ∀ {l : List β}, ruled l = true → label slot l < upto
  on_rules : ∀ {l : List β}, ruled l = true → W.hon (label slot l) = true
  off_rules : ∀ {b : β} {l : List β}, chain (b :: l) → ruled (b :: l) = false → W.off (slot b) = true
  one : ∀ {l l' : List β}, ruled l = true → ruled l' = true → label slot l = label slot l' →
    W.sole (label slot l) = true → l = l'
  made : ∀ t, 0 < t → t < upto → W.hon t = true → ∃ l, ruled l = true ∧ label slot l = t
  cert : List β
  from_ : Nat
  cert_chain : chain cert
  cert_before : label slot cert < from_
  built : ∀ {b : β} {l : List β}, ruled (b :: l) = true → from_ ≤ slot b →
    ∃ evs, Seen slot ruled shown delay (slot b) evs ∧ tipHaving better cert evs = l

variable {slot} {W : Wins} {delay upto : Nat} {better : Nat → List β → List β → Bool}

/-- **No certified block is left.** Every block that a producer on the rules makes from `from_` on has the certified
block, whatever chains it was shown: longer ones, denser ones. -/
theorem CertifiedRun.has (R : CertifiedRun slot W delay upto better) {l : List β} (r : R.ruled l = true)
    (f : R.from_ ≤ label slot l) : R.cert <:+ l := by
  cases l with
  | nil => rw [R.ruled_nil] at r; exact absurd r (by decide)
  | cons b l =>
    obtain ⟨evs, _, e⟩ := R.built r f
    exact (e ▸ tipHaving_has better R.cert evs).trans (List.suffix_cons _ _)

/-- **The blocks above the certified one are a run of `Theorem2` under the same rule**: a chain is the blocks that
follow `cert`, a block is on the rules when its producer is and it is of slot `from_` or later, and the slots before
`from_` count as won off the rules. A producer's chain above the block is what the rule prefers among the chains above
the block that it was shown. -/
def CertifiedRun.after (R : CertifiedRun slot W delay upto better) :
    Run slot (W.after R.from_) delay upto (fun n c l => better n (c ++ R.cert) (l ++ R.cert)) where
  chain l := R.chain (l ++ R.cert)
  ruled l := R.ruled (l ++ R.cert) && !l.isEmpty && decide (R.from_ ≤ label slot l)
  shown l := R.shown (l ++ R.cert)
  delay_pos := R.delay_pos
  root := R.cert_chain
  tail h := R.tail h
  later {b l} h := by
    have := R.later h
    cases l with
    | nil => exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
    | cons c l => exact this
  ruled_chain h := by
    simp only [Bool.and_eq_true] at h
    exact R.ruled_chain h.1.1
  ruled_nil := by simp
  ruled_before {l} h := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    rw [← label_append R.cert h.1.2]
    exact R.ruled_before h.1.1
  on_rules {l} h := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    have := R.on_rules h.1.1
    rw [label_append R.cert h.1.2] at this
    simp only [Wins.after, Bool.and_eq_true]
    exact ⟨this, h.2⟩
  off_rules {b l} hc hr := by
    simp only [Wins.after, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    cases r : R.ruled (b :: l ++ R.cert) with
    | false => exact .inl (R.off_rules hc r)
    | true =>
      refine .inr ⟨R.on_rules r, ?_⟩
      simp only [r, List.isEmpty_cons, Bool.not_false, Bool.and_self, Bool.true_and, decide_eq_false_iff_not] at hr
      exact Nat.lt_of_not_le hr
  one {l l'} h h' e s := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h h'
    simp only [Wins.after, Bool.and_eq_true] at s
    refine List.append_cancel_right (R.one h.1.1 h'.1.1 ?_ ?_)
    · rw [label_append R.cert h.1.2, label_append R.cert h'.1.2]; exact e
    · rw [label_append R.cert h.1.2]; exact s.1
  made t t0 tu w := by
    simp only [Wins.after, Bool.and_eq_true, decide_eq_true_eq] at w
    obtain ⟨L, r, e⟩ := R.made t t0 tu w.1
    obtain ⟨l, rfl⟩ := R.has r (e ▸ w.2)
    have ne : l ≠ [] := fun n => by
      subst n
      have := R.cert_before
      simp only [List.nil_append] at e
      omega
    refine ⟨l, ?_, (label_append R.cert ne).symm.trans e⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
    exact ⟨⟨r, ne⟩, by rw [← label_append R.cert ne, e]; exact w.2⟩
  built {b l} r := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    obtain ⟨evs, seen, tip⟩ := R.built (b := b) (l := l ++ R.cert) r.1.1 r.2
    refine ⟨aboveEvents R.cert evs, ⟨fun e he => ?_, ?_, fun g rg due => ?_⟩, ?_⟩
    · obtain ⟨n, x⟩ := e
      obtain ⟨lt, sh, lb⟩ := seen.early _ (mem_aboveEvents.mp he)
      refine ⟨lt, sh, ?_⟩
      cases x with
      | nil => exact Nat.zero_le _
      | cons y x => exact lb
    · refine seen.order.filterMap _ fun a a' le c hc c' hc' => ?_
      have fst : ∀ (a c : Nat × List β),
          (if R.cert.isSuffixOf a.2 then some (a.1, a.2.take (a.2.length - R.cert.length)) else none) = some c →
            c.1 = a.1 := fun a c h => by
        by_cases s : R.cert.isSuffixOf a.2 = true
        · simp only [s, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
        · simp only [s] at h
          cases h
      rw [fst a c hc, fst a' c' hc']
      exact le
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at rg
      obtain ⟨e, he, e2, lt⟩ := seen.told (g ++ R.cert) rg.1.1 (by rw [label_append R.cert rg.1.2]; exact due)
      refine ⟨(e.1, g), mem_aboveEvents.mpr (by rw [← e2]; exact he), rfl, ?_⟩
      rw [label_append R.cert rg.1.2] at lt
      exact lt
    · have := fold_above better R.cert evs []
      unfold tipHaving at tip
      rw [List.nil_append, tip] at this
      exact List.append_cancel_right this

/-- **A run of `Theorem2` is the case in which only the genesis block is certified.** -/
def CertifiedRun.genesis (R : Run slot W delay upto better) : CertifiedRun slot W delay upto better where
  chain := R.chain
  ruled := R.ruled
  shown := R.shown
  delay_pos := R.delay_pos
  tail := R.tail
  later := R.later
  ruled_chain := R.ruled_chain
  ruled_nil := R.ruled_nil
  ruled_before := R.ruled_before
  on_rules := R.on_rules
  off_rules := R.off_rules
  one := R.one
  made := R.made
  cert := []
  from_ := 1
  cert_chain := R.root
  cert_before := Nat.lt_succ_self 0
  built r _ := by
    obtain ⟨evs, seen, tip⟩ := R.built r
    exact ⟨evs, seen, (tipHaving_nil better evs).trans tip⟩

/-- **The chain grows without a quorum.** For every rule that goes by length in its short range and keeps a viable chain
against any other (`Theorem2.Rule`, of the chains above the certified block), with a pivot in every `k` slots after the
slot by which the producers hold the certificate: what a producer on the rules builds on is viable, and viable chains
have common prefix, existential chain quality, chain growth and chain quality, as from the genesis block. No further
certificate is asked for. -/
theorem CertifiedRun.sound (R : CertifiedRun slot W delay upto better) {near : Nat → List β → List β → Prop}
    (rule : Rule R.after near) {k start : Nat} (ps : Pivots (W.after R.from_) delay k start upto) :
    R.after.Sound rule k start :=
  Run.theorem2 rule ps

/-- **What `Finality.CertRun` assumes of its producers is what the rule gives**: `has` because a producer takes no
chain without the certified block, `heard` because among the chains with it the rule keeps one as long as every block
on the rules it was shown in time. -/
def CertifiedRun.certRun (R : CertifiedRun slot W delay upto better) {near : Nat → List β → List β → Prop}
    (rule : Rule R.after near) : CertRun slot W delay upto where
  chain := R.chain
  ruled := R.ruled
  delay_pos := R.delay_pos
  tail := R.tail
  later := R.later
  ruled_chain := R.ruled_chain
  ruled_before := R.ruled_before
  on_rules := R.on_rules
  off_rules := R.off_rules
  one := R.one
  made := R.made
  cert := R.cert
  from_ := R.from_
  cert_chain := R.cert_chain
  cert_before := R.cert_before
  has r f := R.has r f
  heard {l l'} r r' f c f' d := by
    obtain ⟨x, rfl⟩ := R.has r f
    obtain ⟨y, rfl⟩ := c
    have cb := R.cert_before
    have nx : x ≠ [] := fun n => by subst n; simp only [List.nil_append] at f; omega
    have ny : y ≠ [] := fun n => by subst n; simp only [List.nil_append] at f'; omega
    rw [label_append R.cert nx] at f d
    rw [label_append R.cert ny] at f' d
    have rx : R.after.ruled x = true := by
      simp only [CertifiedRun.after, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
      exact ⟨⟨r, nx⟩, f⟩
    have ry : R.after.ruled y = true := by
      simp only [CertifiedRun.after, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
      exact ⟨⟨r', ny⟩, f'⟩
    have := Run.heard rule (label slot x) rx ry (Nat.le_refl _) d
    simp only [List.length_append]
    omega

end Producers

/-! ## What the quorum that returns certifies -/

section Return

variable {ι β : Type} {slot : β → Nat} {W : Wins} {delay upto : Nat}

/-- **What a staker on the rules prevotes**: a block of a chain it holds, at a slot from `since` on. `T` is the tree of
the chains above the last lock (`CertifiedRun.after`, `CertRun.tree`), and a block is its chain above that lock. -/
def PrevotesHeld (T : Tree slot W delay upto) (off : ι → Bool) (V : Votes ι (List β)) (since : Nat) : Prop :=
  ∀ i r v, off i = false → V.prevote r i v = true → ∃ n t, since ≤ n ∧ n ≤ upto ∧ T.Viable n t ∧ v <:+ t

variable {Tb : Table ι} {off : ι → Bool} {V : Votes ι (List β)} {T : Tree slot W delay upto} {since : Nat}

/-- **A locked block is on a chain that a staker on the rules held when it voted**, while at most a third of the stake
is off the rules. -/
theorem locked_is_held (hV : Follows Tb off V) (ho : Tb.Third off) (hp : PrevotesHeld T off V since) {r : Nat}
    {v : List β} (l : Locked Tb V r v) : ∃ n t, since ≤ n ∧ n ≤ upto ∧ T.Viable n t ∧ v <:+ t := by
  obtain ⟨i, _, pi, oi⟩ := Tb.quorum_has ho.twoThirds (lock_has_polka hV ho l)
  exact hp i r v oi pi

/-- **The quorum that returns certifies the chain that grew.** Let the votes be cast from slot `since` on, and take any
pivot that was `delay` slots old by then. Against every chain that a party on the rules holds from then on, the locked
block has the pivot's block, which that chain has too, or is itself within it: the lock leaves no block that the
lottery had settled, and what it locks beyond is on a chain that was held. -/
theorem lock_keeps_what_settled (hV : Follows Tb off V) (ho : Tb.Third off) (hp : PrevotesHeld T off V since) {r : Nat}
    {v : List β} (l : Locked Tb V r v) {s : Nat} (p : Pivot W delay s) (hs : s + delay ≤ since) {n₂ : Nat} {t₂ : List β}
    (v₂ : T.Viable n₂ t₂) (h₂ : s + delay ≤ n₂) (u₂ : n₂ ≤ upto) :
    ∃ P, T.ruled P = true ∧ label slot P = s ∧ P <:+ t₂ ∧ (P <:+ v ∨ v <:+ P) := by
  obtain ⟨n, t, sn, un, vt, vs⟩ := locked_is_held hV ho hp l
  have hd := T.delay_pos
  have su : s < upto := by omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p su
  have a := T.viable_through_pivot p su hP eP vt (by omega) un
  have b := T.viable_through_pivot p su hP eP v₂ h₂ u₂
  exact ⟨P, hP, eP, b, List.suffix_or_suffix_of_suffix a vs⟩

/-- **The rules let a quorum that is back lock what grew, in one round.** The block of a pivot `delay` slots old is on
the chain of every staker on the rules, so each of them may prevote it; when those awake have more than two thirds of
the stake, there are votes on the rules that lock it. -/
theorem a_returning_quorum_locks [DecidableEq β] {awake : ι → Bool} {s : Nat} (p : Pivot W delay s)
    (hs : s + delay ≤ since) (hu : since ≤ upto) (q : Tb.Quorum (fun i => awake i && !off i))
    (hold : ∀ i, awake i = true → off i = false → ∃ t, T.Viable since t) :
    ∃ (P : List β) (V : Votes ι (List β)), T.ruled P = true ∧ label slot P = s ∧ Follows Tb off V ∧
      PrevotesHeld T off V since ∧ Locked Tb V 0 P := by
  have hd := T.delay_pos
  have su : s < upto := by omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p su
  let vote : Nat → ι → List β → Bool := fun r i v => decide (r = 0) && decide (v = P) && (awake i && !off i)
  have all : Tb.Quorum (fun i => vote 0 i P) := by
    have e : (fun i => vote 0 i P) = fun i => awake i && !off i := funext fun i => by simp [vote]
    rw [e]; exact q
  refine ⟨P, ⟨vote, vote⟩, hP, eP, ⟨fun i r v w _ h₁ h₂ => ?_, fun i r v _ h => ?_, fun i r r' v w _ lt h₁ h₂ _ => ?_⟩,
    fun i r v oi pv => ?_, all⟩
  · simp only [vote, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    rw [h₁.1.2, h₂.1.2]
  · simp only [vote, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h
    exact all
  · simp only [vote, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    omega
  · simp only [vote, Bool.and_eq_true, decide_eq_true_eq] at pv
    obtain ⟨⟨_, rfl⟩, aw, _⟩ := pv
    obtain ⟨t, vt⟩ := hold i aw oi
    exact ⟨since, t, Nat.le_refl _, hu, vt, T.viable_through_pivot p su hP eP vt hs hu⟩

/-- The votes for chains, as votes for the blocks above the block `c`. -/
def _root_.PanZk.Zkvm.Samasika.Finality.Votes.above (V : Votes ι (List β)) (c : List β) : Votes ι (List β) :=
  ⟨fun r i w => V.prevote r i (w ++ c), fun r i w => V.precommit r i (w ++ c)⟩

theorem Follows.above (hV : Follows Tb off V) (c : List β) : Follows Tb off (V.above c) where
  prevote_once i r _ _ o h₁ h₂ := List.append_cancel_right (hV.prevote_once i r _ _ o h₁ h₂)
  precommit_polka i r _ o h := hV.precommit_polka i r _ o h
  locked i r r' _ _ o lt h₁ h₂ ne := hV.locked i r r' _ _ o lt h₁ h₂ fun e => ne (List.append_cancel_right e)

/-- **The statements signed after the quorum is back are of a chain that was held.** The lock that follows the
statement `h` is of blocks `w` above its last block, the statements are theirs, one a block, and `w` is on a chain
that a staker on the rules held when the votes were cast. -/
theorem next_statements_are_held {N : Net ι β} {Vs : Statement β → Votes ι (List β)} {h p : Statement β}
    (hV : Follows (N.table h) off (Vs h)) (ho : (N.table h).Third off)
    (hp : PrevotesHeld T off ((Vs h).above (h.headD [])) since) (n : Next N Vs h p) :
    ∃ w m t, p = spanOn h (h.headD []) w ∧ since ≤ m ∧ m ≤ upto ∧ T.Viable m t ∧ w <:+ t := by
  obtain ⟨w, r, _, l, rfl⟩ := n
  obtain ⟨m, t, a, b, c, d⟩ := locked_is_held (hV.above (h.headD [])) ho hp (r := r) (v := w) l
  exact ⟨w, m, t, rfl, a, b, c, d⟩

end Return

#assert_std_axioms stakers_sign_one_statement lockedAhead_unique lockedAhead_one_block lockedAhead_height
  signsAhead_onward holder_signs_locked tooth_votes_follow_a_lock_not_a_certificate tipHaving_has tipHaving_eq_having
  CertifiedRun.has CertifiedRun.after CertifiedRun.genesis CertifiedRun.sound CertifiedRun.certRun locked_is_held lock_keeps_what_settled
  a_returning_quorum_locks next_statements_are_held

end PanZk.Zkvm.Samasika.Finality
