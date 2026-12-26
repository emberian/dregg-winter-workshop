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

* `CertifiedRun`: a run in which, from some slot on, every producer on the rules builds so with one block `cert`.
  `CertifiedRun.has`: its blocks all have that block, whatever longer or denser chains are shown
  (`tooth_a_longer_chain_without_the_block`). `CertifiedRun.after`: the blocks above it are a run of `Theorem2`, whose
  rule compares two chains above the block as the lottery's rule compares the whole chains, with the slots between the
  block's and that slot counted as won off the rules. So for every rule that `Theorem2.Rule` holds of, the chain above a certificate has
  common prefix, existential chain quality, chain growth and chain quality whether or not another certificate ever
  comes (`CertifiedRun.sound`; for the rule we run, `CertifiedRule`), and the two facts that `Finality.CertRun` assumes of its producers are consequences of
  the rule (`CertifiedRun.certRun`). A run of `Theorem2` is the case in which only the genesis block is certified
  (`CertifiedRun.genesis`).
* The block the producers keep moves on with the locks. The blocks that locks lead to are on one chain
  (`LockedTo.head_suffix`), so a producer that goes on to a later lock keeps every block locked before
  (`keeps_every_lock`), and from the slot by which the producers on the rules hold a lock, every block they make has
  every block locked up to it (`no_locked_block_is_left`). Before that slot a producer that was not yet shown the lock
  may build beside it.

**Stakers** vote, after the last lock, for a block at any height above it; a lock there locks every block up to it,
and the statements stay one a block, in order (`spanOn`, `Next`, `LockedAhead`).

* `stakers_sign_one_statement`: stakers on the rules sign one statement a number between them, the same history and
  the same block, however far ahead of the last lock each lock was. `signsAhead_ruled`: each is then on the rules of
  `Finality` (`Net.Ruled`), so its theorems are about them. `certified_is_locked`: nothing is certified that is not
  locked.
* `lockedAhead_one_block`, `lockedAhead_height`: statement number `k` is of a chain of `k` blocks, each statement's
  the one before it and one block.
* What a staker can check with the locks it is shown (`VotesAtLocks`, `PrevotesAbove`, `SignsSpans`): it precommits only
  after a statement that ends the span of a lock, never after a certificate alone; it prevotes only a block above the
  last locked one; it signs the statements of the span of a lock. Then every lock is a lock after a lock
  (`lock_is_at_a_lock`), the stakers sign statements whose blocks are locked (`signsSpans_ahead`), and whatever locks
  is the next lock (`lock_makes_next`: no quorum locks a block beside the chain, after which no statement could
  follow). `tooth_votes_follow_a_lock_not_a_certificate`: a statement inside a locked span is certified before the
  span's last, and stakers that vote after it, breaking no other rule, are convicted of two statements of one number.
* A staker on the rules prevotes only a block of the chain it holds, or one that a quorum prevoted in an earlier round
  (`PrevotesHeld`). So a locked block is on the chain that a staker on the rules held (`locked_is_held`), and against
  any chain a party on the rules holds from then on it has, or is within, the block of every pivot that was `delay`
  old when the votes were cast (`lock_keeps_what_settled`): the quorum that returns certifies the chain that grew, and
  nothing the lottery had settled is left. `lock_keeps_what_grew`: that is so for what grew during the outage too,
  whatever the stakers that stayed had prevoted before, when those that are back vote only for what they hold by then:
  a staker that was away has to have the chain of the others before it votes. `next_statements_are_held` is that for the statements signed after the
  lock, and `CertifiedRun.next_is_of_what_grew` for a run whose producers keep the last locked block.
* `a_returning_quorum_locks`: the block of such a pivot is on the chain of every staker on the rules, so the rules let
  all of them prevote it, and after any votes in which no quorum prevoted anything, stakers with more than two thirds
  of the stake that are back lock it in one round.

Not covered: a clock for the votes (that they are cast, arrive and end when messages are delayed; "held when it voted"
is a slot from `since` on, not the round's); `Theorem2.Rule` for `betterChain` on the chains above a certificate
(`Run.rule_ours` is from the genesis block: a least density is over a chain's whole history; `CertifiedRule` has the
rule with the fork shown); the table that L1 measures a
late certificate by (`Certify`): here the votes after a statement have one table; that a block whose parent is not
locked carries no orders (the ledger's rule, in the node).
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

/-- A staker that signs by the rule is on the rules of `Finality` (`Net.Ruled`): one statement a number, for a block
that has the block certified before it. So every theorem of `Finality` about stakers on the rules is about these. -/
theorem signsAhead_ruled {off : ι → Bool} (hV : ∀ h, Follows (N.table h) off (V h)) (ho : ∀ h, (N.table h).Third off)
    (hS : SignsAhead N off V) {i : ι} (hi : off i = false) : N.Ruled i where
  once _ _ s s' e := stakers_sign_one_statement hV ho hS hi hi s s' e
  onward b c h s := signsAhead_onward hS hi b c h s

/-- **Nothing is certified that is not locked**, while at most two thirds of the table's stake are off the rules: a
quorum of signatures has one of a staker on the rules. -/
theorem certified_is_locked {off : ι → Bool} {b : List α} {h : Statement α} (two : (N.table h).TwoThirds off)
    (hS : SignsAhead N off V) (c : N.Certified (b :: h)) : LockedAhead N V (b :: h) := by
  obtain ⟨s, hs, q⟩ := c
  obtain ⟨i, hi, si, oi⟩ := Table.quorum_has two q
  exact hS i _ oi (hs i hi si)

/-- The blocks that locks lead to are on one chain, each lock's block having those before it. -/
theorem LockedTo.head_suffix {h q : Statement α} (l : LockedTo N V h q) : h.headD [] <:+ q.headD [] := by
  induction l with
  | refl => exact List.suffix_refl _
  | step _ n ih =>
    obtain ⟨w, _, _, _, rfl⟩ := n
    rw [spanOn_head]
    exact ih.trans (List.suffix_append _ _)

/-! ### What a staker can check

`SignsAhead` and `LockedTo` speak of all the locks there are. A staker sees one lock at a time. These are the rules it
can follow with what it is shown, and the two above follow from them. `StakerProgram` has the program that keeps them, and those
of the votes for the chain it holds. -/

/-- The statement ends the span of a lock, or is the genesis block's. -/
def EndsLock (N : Net ι α) (V : Statement α → Votes ι (List α)) (h : Statement α) : Prop :=
  h = [] ∨ ∃ h₀, Next N V h₀ h

/-- **Votes follow a lock.** A staker on the rules precommits only in the votes after a statement that ends the span
of a lock: never after a certificate alone, since a statement inside a locked span is certified before the span's
last. -/
def VotesAtLocks (N : Net ι α) (off : ι → Bool) (V : Statement α → Votes ι (List α)) : Prop :=
  ∀ i h r v, off i = false → (V h).precommit r i v = true → EndsLock N V h

/-- **And for a block above the lock.** A staker on the rules prevotes, after the statement `h`, only a block that has
the block `h` has last and is above it. -/
def PrevotesAbove (off : ι → Bool) (V : Statement α → Votes ι (List α)) : Prop :=
  ∀ i h r v, off i = false → (V h).prevote r i v = true → ∃ w, w ≠ [] ∧ v = w ++ h.headD []

/-- **A staker signs the statements of the span of a lock.** -/
def SignsSpans (N : Net ι α) (off : ι → Bool) (V : Statement α → Votes ι (List α)) : Prop :=
  ∀ i s, off i = false → N.signs i s → ∃ h p, Next N V h p ∧ s <:+ p

theorem Next.longer {h p : Statement α} (n : Next N V h p) : h.length < p.length := by
  obtain ⟨w, _, ne, _, rfl⟩ := n
  have := List.length_pos_iff.mpr ne
  rw [spanOn_length]
  omega

/-- **Every lock is a lock after a lock**, while at most two thirds of each table's stake are off the rules: a lock
has the precommit of a staker on the rules, who voted after a lock, which had one too. So a staker that is shown a
lock need not know the locks before it. -/
theorem lock_is_at_a_lock {off : ι → Bool} (two : ∀ h, (N.table h).TwoThirds off) (hv : VotesAtLocks N off V) :
    ∀ (n : Nat) {h : Statement α} {r : Nat} {v : List α}, h.length = n → Locked (N.table h) (V h) r v →
      LockedTo N V [] h := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h r v e l
    obtain ⟨i, _, pi, oi⟩ := Table.quorum_has (two h) l
    rcases hv i h r v oi pi with rfl | ⟨h₀, nx⟩
    · exact .refl _
    · obtain ⟨w, r₀, ne, l₀, eq⟩ := nx
      have lt := Next.longer ⟨w, r₀, ne, l₀, eq⟩
      exact .step (ih h₀.length (e ▸ lt) rfl l₀) ⟨w, r₀, ne, l₀, eq⟩

/-- **Whoever is shown a lock may sign the statements of its span**: they are statements whose blocks are locked. -/
theorem holder_signs_locked {off : ι → Bool} (two : ∀ h, (N.table h).TwoThirds off) (hv : VotesAtLocks N off V)
    {h : Statement α} {w w' : List α} {r : Nat} (ne : w ≠ []) (l : Locked (N.table h) (V h) r (w ++ h.headD []))
    (s : w' <:+ w) : LockedAhead N V (spanOn h (h.headD []) w') :=
  locked_span (lock_is_at_a_lock two hv _ rfl l) ne l s

/-- **The rule a staker can check gives the rule.** Stakers that vote after locks and sign the statements of the spans
of locks sign statements whose blocks are locked. -/
theorem signsSpans_ahead {off : ι → Bool} (two : ∀ h, (N.table h).TwoThirds off) (hv : VotesAtLocks N off V)
    (hS : SignsSpans N off V) : SignsAhead N off V := fun i s oi si => by
  obtain ⟨h, p, nx, sp⟩ := hS i s oi si
  obtain ⟨w, r, ne, l, eq⟩ := nx
  exact ⟨p, .step (lock_is_at_a_lock two hv _ rfl l) ⟨w, r, ne, l, eq⟩, sp⟩

/-- **No lock is beside the chain.** Whatever locks after a statement that locks lead to is a block above its last
block, so it is the next lock, and the statements go on from it. Without `PrevotesAbove` a quorum could lock a block
that parts from the last locked one, and no statement would ever follow. -/
theorem lock_makes_next {off : ι → Bool} {h : Statement α} (hV : Follows (N.table h) off (V h))
    (ho : (N.table h).Third off) (pa : PrevotesAbove off V) {r : Nat} {v : List α}
    (l : Locked (N.table h) (V h) r v) : ∃ p, Next N V h p := by
  obtain ⟨i, _, pi, oi⟩ := Table.quorum_has ho.twoThirds (lock_has_polka hV ho l)
  obtain ⟨w, ne, rfl⟩ := pa i h r v oi pi
  exact ⟨_, w, r, ne, l, rfl⟩

/-! ### Votes after a certificate inside a span -/

/-- After the genesis block three of `toyTable`'s four stakers lock block 8 on block 7, two blocks ahead. After the
statement of block 7 alone, which is inside that span, the same three lock block 9 on block 7. -/
def toyAheadVotes : Statement Nat → Votes Nat (List Nat) := fun h =>
  ⟨fun r i v => decide (r = 0 ∧ i < 3 ∧ (h = [] ∧ v = [8, 7] ∨ h = [[7]] ∧ v = [9, 7])),
   fun r i v => decide (r = 0 ∧ i < 3 ∧ (h = [] ∧ v = [8, 7] ∨ h = [[7]] ∧ v = [9, 7]))⟩

/-- And they sign the statements of the spans of both locks. -/
def toyAhead : Net Nat Nat :=
  ⟨fun _ => toyTable, fun i s => i < 3 ∧ (s = [[7]] ∨ s = [[8, 7], [7]] ∨ s = [[9, 7], [7]])⟩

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

/-- **Votes after a certificate inside a span convict stakers that broke no other rule.** The lock two blocks ahead
makes the statements of blocks 7 and 8, and the statement of block 7 is certified first. The votes after it lock block
9, with every staker following the rules of the two votes and voting for a block above block 7; the stakers sign the
statements of the spans of the locks they are shown, and are on two statements of number 2. Only `VotesAtLocks` is
broken: the statement of block 7 ends no lock. -/
theorem tooth_votes_follow_a_lock_not_a_certificate :
    (∀ h, Follows (toyAhead.table h) toyOff (toyAheadVotes h)) ∧ PrevotesAbove toyOff toyAheadVotes ∧
      SignsSpans toyAhead toyOff toyAheadVotes ∧ toyAhead.Certified [[7]] ∧ toyOff 0 = false ∧ toyAhead.Convicted 0 ∧
      ¬ VotesAtLocks toyAhead toyOff toyAheadVotes ∧ ¬ LockedAhead toyAhead toyAheadVotes [[9, 7], [7]] := by
  have n8 : Next toyAhead toyAheadVotes [] [[8, 7], [7]] := ⟨[8, 7], 0, by decide, by decide, rfl⟩
  have n9 : Next toyAhead toyAheadVotes [[7]] [[9, 7], [7]] := ⟨[9], 0, by decide, by decide, rfl⟩
  have a : LockedAhead toyAhead toyAheadVotes [[8, 7], [7]] := ⟨_, .step (.refl _) n8, List.suffix_refl _⟩
  have third : ∀ h, (toyAhead.table h).Third toyOff := fun _ => (by decide : toyTable.Third toyOff)
  have no9 : ¬ LockedAhead toyAhead toyAheadVotes [[9, 7], [7]] := fun b =>
    absurd (lockedAhead_unique toyAheadVotes_follow third b a rfl) (by decide)
  refine ⟨toyAheadVotes_follow, fun i h r v _ pv => ?_, fun i s _ si => ?_,
    ⟨fun i => decide (i < 3), fun i _ hs => ⟨by simpa using hs, .inl rfl⟩, by decide⟩, by decide,
    ⟨[[8, 7], [7]], [[9, 7], [7]], ⟨by decide, .inr (.inl rfl)⟩, ⟨by decide, .inr (.inr rfl)⟩, rfl, by decide⟩,
    fun hv => ?_, no9⟩
  · simp only [toyAheadVotes, decide_eq_true_eq] at pv
    rcases pv.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[8, 7], by decide, rfl⟩
    · exact ⟨[9], by decide, rfl⟩
  · rcases si.2 with rfl | rfl | rfl
    · exact ⟨_, _, n8, List.suffix_cons _ _⟩
    · exact ⟨_, _, n8, List.suffix_refl _⟩
    · exact ⟨_, _, n9, List.suffix_refl _⟩
  · have l9 : Locked (toyAhead.table [[7]]) (toyAheadVotes [[7]]) 0 [9, 7] := by decide
    exact no9 ⟨_, .step (lock_is_at_a_lock (fun h => (third h).twoThirds) hv _ rfl l9) n9, List.suffix_refl _⟩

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

/-- **A longer chain without the block is not taken.** A party that holds block 3 is shown a chain of four blocks that
lacks it and one of three that has it, and its rule goes by length: it takes the one of three. -/
theorem tooth_a_longer_chain_without_the_block :
    tipHaving (fun _ c l => decide (l.length < c.length)) [3] [(6, [6, 5, 2, 1]), (6, [6, 5, 3])] = [6, 5, 3] ∧
      tipAfter (fun _ c l => decide (l.length < c.length)) [(6, [6, 5, 2, 1]), (6, [6, 5, 3])] = [6, 5, 2, 1] := by
  decide

/-- `better` goes by length first among the chains `S`: those that parted lately (`ForkChoice.better_short`). -/
def ByLength (better : Nat → List β → List β → Bool) (S : List β → Prop) : Prop :=
  ∀ n c l, S c → S l → (l.length < c.length → better n c l = true) ∧ (better n c l = true → l.length ≤ c.length)

theorem fold_longest {better : Nat → List β → List β → Bool} {S : List β → Prop} (hb : ByLength better S) (cert : List β) :
    ∀ (evs : List (Nat × List β)) (cur : List β), S cur → (∀ e, e ∈ evs → cert <:+ e.2 → S e.2) →
      let l := evs.foldl (fun cur e => if cert.isSuffixOf e.2 && better e.1 e.2 cur then e.2 else cur) cur
      cur.length ≤ l.length ∧ ∀ e, e ∈ evs → cert <:+ e.2 → e.2.length ≤ l.length
  | [], _, _, _ => ⟨Nat.le_refl _, fun _ h => absurd h (by simp)⟩
  | e :: evs, cur, hc, hs => by
    simp only [List.foldl_cons]
    have rest : ∀ x, x ∈ evs → cert <:+ x.2 → S x.2 := fun x hx => hs x (by simp [hx])
    by_cases c : (cert.isSuffixOf e.2 && better e.1 e.2 cur) = true
    · rw [ite_eq_left c]
      simp only [Bool.and_eq_true, List.isSuffixOf_iff_suffix] at c
      have he := hs e (by simp) c.1
      have ih := fold_longest hb cert evs e.2 he rest
      refine ⟨Nat.le_trans ((hb _ _ _ he hc).2 c.2) ih.1, fun x hx h => ?_⟩
      rcases List.mem_cons.mp hx with g | g
      · rw [g]; exact ih.1
      · exact ih.2 x g h
    · rw [ite_eq_right c]
      have ih := fold_longest hb cert evs cur hc rest
      refine ⟨ih.1, fun x hx h => ?_⟩
      rcases List.mem_cons.mp hx with g | g
      · subst g
        refine Nat.le_trans (Nat.le_of_not_lt fun lt => c ?_) ih.1
        simp only [Bool.and_eq_true, List.isSuffixOf_iff_suffix]
        exact ⟨h, (hb _ _ _ (hs x (by simp) h) hc).1 lt⟩
      · exact ih.2 x g h

/-- **No chain that a party was shown is longer than the one it holds**, of those that have the block and parted lately,
in whatever order they came. -/
theorem tipHaving_longest {better : Nat → List β → List β → Bool} {S : List β → Prop} (hb : ByLength better S)
    {cert : List β} {evs : List (Nat × List β)} (hc : S cert) (hs : ∀ e, e ∈ evs → cert <:+ e.2 → S e.2) :
    ∀ e, e ∈ evs → cert <:+ e.2 → e.2.length ≤ (tipHaving better cert evs).length :=
  (fold_longest hb cert evs cert hc hs).2

/-- **The better of two blocks, and a second one on the worse.** Block 5 is preferred to block 4 of the same number, and
block 6 stands on block 4: whoever is shown all three chains holds the one with block 4. -/
theorem tooth_a_second_block_on_the_worse_of_two :
    let better := fun (_ : Nat) (c l : List Nat) =>
      decide (l.length < c.length ∨ l.length = c.length ∧ l.headD 0 < c.headD 0)
    tipHaving better [3] [(6, [4, 3]), (6, [5, 3])] = [5, 3] ∧
      tipHaving better [3] [(6, [4, 3]), (6, [5, 3]), (6, [6, 4, 3])] = [6, 4, 3] := by
  decide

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

/-- **A run with a block that the producers keep, by what they do.** Every chain anybody made up to slot `upto`, as
in `Theorem2.Run`, and a block `cert` of it: from slot `from_` on a producer on the rules builds on `tipHaving`, of the
chains it was shown on what the rule prefers among those that have the block. Of what was built before `from_`, by
whom and on what, nothing is asked. The structure does not say why the producers keep the block: a certificate or a
lock they were all shown by `from_` is what makes them, and the blocks that locks lead to are on one chain
(`LockedTo.head_suffix`), so a producer that goes on to a later lock keeps every earlier one (`keeps_every_lock`). -/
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

/-- **The blocks above the certified one are a run of `Theorem2`**: a chain is the blocks that follow `cert`, a block
is on the rules when its producer is and it is of slot `from_` or later, and the slots after the block's and before
`from_` count as won off the rules, those up to the block's for nobody (`Wins.after`). Its rule compares two chains above the block as `better` compares the whole chains, and a producer's chain
above the block is what that prefers among the chains above the block that it was shown. -/
def CertifiedRun.after (R : CertifiedRun slot W delay upto better) :
    Run slot (W.after (label slot R.cert) R.from_) delay upto (fun n c l => better n (c ++ R.cert) (l ++ R.cert)) where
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
    refine ⟨above_of_later (chain := R.chain) R.tail R.later R.cert hc, ?_⟩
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

/-- **A producer that goes on to a later lock keeps every earlier one.** The chain it holds at a block that has the
last block of a statement whose blocks are locked has every block of that statement. -/
theorem keeps_every_lock {ι : Type} {N : Net ι β} {V : Statement β → Votes ι (List β)} {s : Statement β}
    (ls : LockedAhead N V s) (better : Nat → List β → List β → Bool) (evs : List (Nat × List β)) {c : List β}
    (hc : s.headD [] <:+ c) : ∀ x ∈ s, x <:+ tipHaving better c evs := by
  obtain ⟨p, lp, sp⟩ := ls
  have o : OneABlock s := fun b g su =>
    lp.oneABlock (fun _ _ s => absurd (List.eq_nil_of_suffix_nil s) (List.cons_ne_nil _ _)) b g (su.trans sp)
  have lin : ∀ (q : Statement β), OneABlock q → Linear q := by
    intro q
    induction q with
    | nil => intro _; trivial
    | cons b q ih =>
      intro oq
      cases q with
      | nil => trivial
      | cons c q =>
        obtain ⟨x, rfl⟩ := oq b (c :: q) (List.suffix_refl _)
        exact ⟨List.suffix_cons _ _, ih fun b' g s => oq b' g (s.trans (List.suffix_cons _ _))⟩
  intro x hx
  cases s with
  | nil => simp at hx
  | cons b s => exact (((lin _ o).head_has x hx).trans hc).trans (tipHaving_has better c evs)

/-- **No locked block is left by a producer that holds its lock.** Take a statement whose blocks are locked, and a slot
`f` from which every producer on the rules holds it: each builds on `tipHaving` at a block that has the statement's
last, that block itself or one locked later. Then every block they make from `f` on has every block of the statement.
Before `f` a producer that was not yet shown the lock may build beside it; nothing can prevent that. With
`certified_is_locked` this is every certified block. -/
theorem no_locked_block_is_left {ι : Type} {N : Net ι β} {V : Statement β → Votes ι (List β)} {s : Statement β}
    (ls : LockedAhead N V s) {slot : β → Nat} {better : Nat → List β → List β → Bool} {ruled : List β → Bool}
    (ruled_nil : ruled [] = false) {f : Nat}
    (built : ∀ {b : β} {l : List β}, ruled (b :: l) = true → f ≤ slot b →
      ∃ c evs, s.headD [] <:+ c ∧ tipHaving better c evs = l)
    {l : List β} (r : ruled l = true) (fl : f ≤ label slot l) : ∀ x ∈ s, x <:+ l := by
  cases l with
  | nil => rw [ruled_nil] at r; exact absurd r (by decide)
  | cons b l =>
    obtain ⟨c, evs, hc, e⟩ := built r fl
    intro x hx
    exact (e ▸ keeps_every_lock ls better evs hc x hx).trans (List.suffix_cons _ _)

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
against any other (`Theorem2.Rule`, of the chains above the certified block), with a pivot in every `k` slots from
`start` on: what a producer on the rules builds on is viable, and viable chains have common prefix, existential chain
quality, chain growth and chain quality, as from the genesis block. No further certificate is asked for. The slots
before `from_` are no pivots (`Wins.after`), so `start` is `from_` or later. This is `Run.theorem2` of
`CertifiedRun.after`; what is new is that the run is one. -/
theorem CertifiedRun.sound (R : CertifiedRun slot W delay upto better) {near : Nat → List β → List β → Prop}
    (rule : Rule R.after near) {k start : Nat} (ps : Pivots (W.after (label slot R.cert) R.from_) delay k start upto) :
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

/-- **What a staker on the rules prevotes**: a block of the chain it holds at some slot from `since` on, or a block
that a quorum prevoted in an earlier round (so a staker that precommitted a block may vote for it again when the
lottery's chain has moved on). `holds i n l` says that staker `i` held the chain `l`, above the last lock, at slot `n`: it may change its
chain within a slot. -/
def PrevotesHeld (holds : ι → Nat → List β → Prop) (Tb : Table ι) (off : ι → Bool) (V : Votes ι (List β)) (since upto : Nat) :
    Prop :=
  ∀ i r v, off i = false → V.prevote r i v = true →
    (∃ n l, since ≤ n ∧ n ≤ upto ∧ holds i n l ∧ v <:+ l) ∨ ∃ r', r' < r ∧ Polka Tb V r' v

/-- **A staker on the rules votes on a longest chain of all it was shown.** `shown i n` is what reached staker `i` by slot
`n`, and it holds what the rule takes of that (`tipHaving`, above the last lock `cert`). A block it prevotes that no
quorum prevoted before is on a chain than which it was shown none longer, of those that parted lately. So which of two
blocks gets a number depends on what stands on them too. -/
theorem prevote_is_on_a_longest_chain [DecidableEq β] {Tb : Table ι} {off : ι → Bool} {V : Votes ι (List β)}
    {since upto : Nat} {better : Nat → List β → List β → Bool} {S : List β → Prop} (hb : ByLength better S)
    {cert : List β} (hc : S cert) {shown : ι → Nat → List (Nat × List β)}
    (hs : ∀ i n e, e ∈ shown i n → cert <:+ e.2 → S e.2)
    (held : PrevotesHeld (fun i n l => l = tipHaving better cert (shown i n)) Tb off V since upto) {r : Nat} {i : ι}
    {v : List β} (hi : off i = false) (hv : V.prevote r i v = true) (first : ∀ r', r' < r → ¬ Polka Tb V r' v) :
    ∃ n, since ≤ n ∧ n ≤ upto ∧ v <:+ tipHaving better cert (shown i n) ∧
      ∀ e, e ∈ shown i n → cert <:+ e.2 → e.2.length ≤ (tipHaving better cert (shown i n)).length := by
  rcases held i r v hi hv with ⟨n, _, h1, h2, rfl, h3⟩ | ⟨r', h1, h2⟩
  · exact ⟨n, h1, h2, h3, tipHaving_longest hb hc (hs i n)⟩
  · exact absurd h2 (first r' h1)

/-- What the stakers on the rules hold from slot `since` on are chains that parties on the rules hold in the tree `T`
of the chains above the last lock (`CertifiedRun.after`, `CertRun.tree`). -/
def HoldsViable (T : Tree slot W delay upto) (off : ι → Bool) (holds : ι → Nat → List β → Prop) (since : Nat) : Prop :=
  ∀ i n l, off i = false → since ≤ n → n ≤ upto → holds i n l → T.Viable n l

variable {Tb : Table ι} {off : ι → Bool} {V : Votes ι (List β)} {T : Tree slot W delay upto} {since : Nat}
  {holds : ι → Nat → List β → Prop}

/-- A block that a quorum prevoted is on the chain that some staker on the rules held, while at most two thirds of the
stake are off the rules: the first quorum for it has a staker that voted for what it held. -/
theorem polka_is_held (two : Tb.TwoThirds off) (hp : PrevotesHeld holds Tb off V since upto) : ∀ (r : Nat) {v : List β},
    Polka Tb V r v → ∃ i n l, off i = false ∧ since ≤ n ∧ n ≤ upto ∧ holds i n l ∧ v <:+ l := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro v pk
    obtain ⟨i, _, pi, oi⟩ := Tb.quorum_has two pk
    rcases hp i r v oi pi with ⟨n, l, a, b, c⟩ | ⟨r', lt, pk'⟩
    · exact ⟨i, n, l, oi, a, b, c⟩
    · exact ih r' lt pk'

/-- **A locked block is on the chain that a staker on the rules held**, while at most a third of the stake is off the
rules. -/
theorem locked_is_held (hV : Follows Tb off V) (ho : Tb.Third off) (hp : PrevotesHeld holds Tb off V since upto)
    {r : Nat} {v : List β} (l : Locked Tb V r v) : ∃ i n c, off i = false ∧ since ≤ n ∧ n ≤ upto ∧ holds i n c ∧ v <:+ c :=
  polka_is_held ho.twoThirds hp r (lock_has_polka hV ho l)

/-- **The quorum that returns certifies the chain that grew.** Let the votes be cast from slot `since` on, and take any
pivot that was `delay` slots old by then. Against every chain that a party on the rules holds from then on, the locked
block has the pivot's block, which that chain has too, or is itself within it: the lock leaves no block that the
lottery had settled, and what it locks beyond is on a chain that a staker on the rules held. The locked block may
be the pivot's or one before it: that the votes are for the newest such block is not said. -/
theorem lock_keeps_what_settled (hV : Follows Tb off V) (ho : Tb.Third off) (hh : HoldsViable T off holds since)
    (hp : PrevotesHeld holds Tb off V since upto) {r : Nat} {v : List β} (l : Locked Tb V r v) {s : Nat}
    (p : Pivot W delay s) (hs : s + delay ≤ since) {n₂ : Nat} {t₂ : List β} (v₂ : T.Viable n₂ t₂) (h₂ : s + delay ≤ n₂)
    (u₂ : n₂ ≤ upto) : ∃ P, T.ruled P = true ∧ label slot P = s ∧ P <:+ t₂ ∧ (P <:+ v ∨ v <:+ P) := by
  obtain ⟨i, n, c, oi, sn, un, hc, vs⟩ := locked_is_held hV ho hp l
  have vt := hh i n c oi sn un hc
  have hd := T.delay_pos
  have su : s < upto := by omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p su
  have a := T.viable_through_pivot p su hP eP vt (by omega) un
  have b := T.viable_through_pivot p su hP eP v₂ h₂ u₂
  exact ⟨P, hP, eP, b, List.suffix_or_suffix_of_suffix a vs⟩

/-- **What stakers voted before the quorum was back does not lock an old block.** The stakers `gone` and those off the
rules are at most two thirds of the stake: the ones that voted before slot `since`, while the others were away. Those
that are back prevote from `since` on, and only what they hold then, a chain of the run and not the one they had when
they left. However the others voted before, at whatever chains, the locked block has, or is within, the block of every
pivot that was `delay` old at `since`. (With `lock_keeps_what_settled` alone `since` would have to be before the first
vote of the number, and what grew during the outage could be left.) -/
theorem lock_keeps_what_grew {gone : ι → Bool} (hV : Follows Tb off V) (ho : Tb.Third off)
    (few : Tb.TwoThirds (fun i => off i || gone i)) (hh : HoldsViable T (fun i => off i || gone i) holds since)
    (hp : PrevotesHeld holds Tb (fun i => off i || gone i) V since upto) {r : Nat} {v : List β} (l : Locked Tb V r v)
    {s : Nat} (p : Pivot W delay s) (hs : s + delay ≤ since) {n₂ : Nat} {t₂ : List β} (v₂ : T.Viable n₂ t₂)
    (h₂ : s + delay ≤ n₂) (u₂ : n₂ ≤ upto) :
    ∃ P, T.ruled P = true ∧ label slot P = s ∧ P <:+ t₂ ∧ (P <:+ v ∨ v <:+ P) := by
  obtain ⟨i, n, c, oi, sn, un, hc, vs⟩ := polka_is_held few hp r (lock_has_polka hV ho l)
  have vt := hh i n c oi sn un hc
  have hd := T.delay_pos
  have su : s < upto := by omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p su
  have a := T.viable_through_pivot p su hP eP vt (by omega) un
  have b := T.viable_through_pivot p su hP eP v₂ h₂ u₂
  exact ⟨P, hP, eP, b, List.suffix_or_suffix_of_suffix a vs⟩

/-- **The rules let a quorum that is back lock what grew, in one round.** Take any votes so far in which no quorum
prevoted anything (the quorum was away), and a round `r` nobody has voted in. The block of a pivot `delay` slots old is
on every chain that a staker on the rules holds by then, and each of those awake holds one (`some_`), so each of them may prevote it; when those awake have more than two thirds
of the stake, the votes so far and theirs in round `r` are votes on the rules that lock it. (That they are cast and
arrive is not said: there is no clock for the votes here.) -/
theorem a_returning_quorum_locks [DecidableEq β] {awake : ι → Bool} {s since₀ : Nat} (p : Pivot W delay s)
    (hs : s + delay ≤ since) (hu : since ≤ upto) (le : since₀ ≤ since) (q : Tb.Quorum (fun i => awake i && !off i))
    (some_ : ∀ i, awake i = true → off i = false → ∃ l, holds i since l) (hh : HoldsViable T off holds since) {V₀ : Votes ι (List β)} {r : Nat} (hV₀ : Follows Tb off V₀)
    (hp₀ : PrevotesHeld holds Tb off V₀ since₀ upto)
    (fresh : ∀ r' i v, r ≤ r' → V₀.prevote r' i v = false ∧ V₀.precommit r' i v = false)
    (away : ∀ r' v, ¬ Polka Tb V₀ r' v) :
    ∃ (P : List β) (V : Votes ι (List β)), T.ruled P = true ∧ label slot P = s ∧
      (∀ r' i v, r' < r → V.prevote r' i v = V₀.prevote r' i v ∧ V.precommit r' i v = V₀.precommit r' i v) ∧
      Follows Tb off V ∧ PrevotesHeld holds Tb off V since₀ upto ∧ Locked Tb V r P := by
  have hd := T.delay_pos
  have su : s < upto := by omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p su
  let vote : Nat → ι → List β → Bool := fun r' i v => decide (r' = r) && decide (v = P) && (awake i && !off i)
  have vote_iff : ∀ r' i v, vote r' i v = true ↔ (r' = r ∧ v = P) ∧ awake i = true ∧ off i = false := fun r' i v => by
    simp only [vote, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  have old_before : ∀ {r' i v}, V₀.prevote r' i v = true → r' < r := fun {r' i v} h =>
    Nat.lt_of_not_le fun c => by rw [(fresh r' i v c).1] at h; exact absurd h (by decide)
  have oldc_before : ∀ {r' i v}, V₀.precommit r' i v = true → r' < r := fun {r' i v} h =>
    Nat.lt_of_not_le fun c => by rw [(fresh r' i v c).2] at h; exact absurd h (by decide)
  have all : Tb.Quorum (fun i => V₀.prevote r i P || vote r i P) := by
    have m : Tb.signed (fun i => awake i && !off i) ≤ Tb.signed (fun i => V₀.prevote r i P || vote r i P) :=
      weight_mono _ fun i _ h => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        simp only [Bool.or_eq_true]
        exact .inr ((vote_iff r i P).mpr ⟨⟨rfl, rfl⟩, h.1, h.2⟩)
    unfold Table.Quorum at q ⊢
    omega
  have allc : Tb.Quorum (fun i => V₀.precommit r i P || vote r i P) := by
    have m : Tb.signed (fun i => awake i && !off i) ≤ Tb.signed (fun i => V₀.precommit r i P || vote r i P) :=
      weight_mono _ fun i _ h => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        simp only [Bool.or_eq_true]
        exact .inr ((vote_iff r i P).mpr ⟨⟨rfl, rfl⟩, h.1, h.2⟩)
    unfold Table.Quorum at q ⊢
    omega
  refine ⟨P, ⟨fun r' i v => V₀.prevote r' i v || vote r' i v, fun r' i v => V₀.precommit r' i v || vote r' i v⟩, hP, eP,
    fun r' i v lt => ?_, ⟨fun i r' v w oi h₁ h₂ => ?_, fun i r' v oi h => ?_, fun i r₁ r₂ v w oi lt h₁ h₂ _ => ?_⟩,
    fun i r' v oi pv => ?_, allc⟩
  · have z : vote r' i v = false := Bool.eq_false_iff.mpr fun h => by have := (vote_iff r' i v).mp h; omega
    simp only [z, Bool.or_false, and_self]
  · simp only [Bool.or_eq_true] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hV₀.prevote_once i r' v w oi h₁ h₂
    · have := old_before h₁; have := (vote_iff r' i w).mp h₂; omega
    · have := old_before h₂; have := (vote_iff r' i v).mp h₁; omega
    · rw [((vote_iff r' i v).mp h₁).1.2, ((vote_iff r' i w).mp h₂).1.2]
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd (hV₀.precommit_polka i r' v oi h) (away r' v)
    · obtain ⟨⟨rfl, rfl⟩, _⟩ := (vote_iff r' i v).mp h
      exact all
  · simp only [Bool.or_eq_true] at h₁ h₂
    rcases h₁ with h₁ | h₁
    · exact absurd (hV₀.precommit_polka i r₁ v oi h₁) (away r₁ v)
    · have e₁ := ((vote_iff r₁ i v).mp h₁).1.1
      rcases h₂ with h₂ | h₂
      · have := old_before h₂; omega
      · have := ((vote_iff r₂ i w).mp h₂).1.1; omega
  · simp only [Bool.or_eq_true] at pv
    rcases pv with pv | pv
    · rcases hp₀ i r' v oi pv with h | ⟨r'', _, pk⟩
      · exact .inl h
      · exact absurd pk (away r'' v)
    · obtain ⟨⟨_, rfl⟩, up, _⟩ := (vote_iff r' i v).mp pv
      obtain ⟨l, hl⟩ := some_ i up oi
      exact .inl ⟨since, l, le, hu, hl, T.viable_through_pivot p su hP eP (hh i since l oi (Nat.le_refl _) hu hl) hs hu⟩

/-- The votes for chains, as votes for the blocks above the block `c`. -/
def _root_.PanZk.Zkvm.Samasika.Finality.Votes.above (V : Votes ι (List β)) (c : List β) : Votes ι (List β) :=
  ⟨fun r i w => V.prevote r i (w ++ c), fun r i w => V.precommit r i (w ++ c)⟩

theorem Follows.above (hV : Follows Tb off V) (c : List β) : Follows Tb off (V.above c) where
  prevote_once i r _ _ o h₁ h₂ := List.append_cancel_right (hV.prevote_once i r _ _ o h₁ h₂)
  precommit_polka i r _ o h := hV.precommit_polka i r _ o h
  locked i r r' _ _ o lt h₁ h₂ ne := hV.locked i r r' _ _ o lt h₁ h₂ fun e => ne (List.append_cancel_right e)

/-- **The statements signed after the quorum is back are of a chain that was held.** The lock that follows the
statement `h` is of blocks `w` above its last block, the statements are theirs, one a block, and `w` is on the chain
that a staker on the rules held when the votes were cast. -/
theorem next_statements_are_held {N : Net ι β} {Vs : Statement β → Votes ι (List β)} {h p : Statement β}
    (hV : Follows (N.table h) off (Vs h)) (ho : (N.table h).Third off)
    (hp : PrevotesHeld holds (N.table h) off ((Vs h).above (h.headD [])) since upto) (n : Next N Vs h p) :
    ∃ w i m c, p = spanOn h (h.headD []) w ∧ off i = false ∧ since ≤ m ∧ m ≤ upto ∧ holds i m c ∧ w <:+ c := by
  obtain ⟨w, r, _, l, rfl⟩ := n
  obtain ⟨i, m, x, a, b, c, d, e⟩ := locked_is_held (hV.above (h.headD [])) ho hp (r := r) (v := w) l
  exact ⟨w, i, m, x, rfl, a, b, c, d, e⟩

/-- **In a run whose producers keep the last locked block**, the statements that the next lock makes are of blocks of
a chain of the run that has that block: the two halves of this file in one statement. -/
theorem CertifiedRun.next_is_of_what_grew [DecidableEq β] {better : Nat → List β → List β → Bool}
    (R : CertifiedRun slot W delay upto better) {near : Nat → List β → List β → Prop} (rule : Rule R.after near)
    {N : Net ι β} {Vs : Statement β → Votes ι (List β)} {h p : Statement β} (hc : h.headD [] = R.cert)
    (hV : Follows (N.table h) off (Vs h)) (ho : (N.table h).Third off)
    (hh : HoldsViable (R.after.tree rule) off holds since)
    (hp : PrevotesHeld holds (N.table h) off ((Vs h).above R.cert) since upto) (n : Next N Vs h p) :
    ∃ w i m c, p = spanOn h R.cert w ∧ off i = false ∧ since ≤ m ∧ m ≤ upto ∧ holds i m c ∧ w <:+ c ∧
      R.chain (c ++ R.cert) := by
  rw [← hc] at hp
  obtain ⟨w, i, m, x, e, oi, a, b, c, d⟩ := next_statements_are_held hV ho hp n
  exact ⟨w, i, m, x, hc ▸ e, oi, a, b, c, d, (hh i m x oi a b c).1⟩

end Return

#assert_std_axioms stakers_sign_one_statement lockedAhead_unique lockedAhead_one_block lockedAhead_height
  signsAhead_onward signsAhead_ruled certified_is_locked lock_is_at_a_lock holder_signs_locked signsSpans_ahead
  lock_makes_next tooth_votes_follow_a_lock_not_a_certificate tipHaving_has tipHaving_longest
  prevote_is_on_a_longest_chain tooth_a_second_block_on_the_worse_of_two tipHaving_eq_having
  tooth_a_longer_chain_without_the_block keeps_every_lock no_locked_block_is_left CertifiedRun.has CertifiedRun.after CertifiedRun.genesis
  CertifiedRun.sound CertifiedRun.certRun polka_is_held locked_is_held lock_keeps_what_settled lock_keeps_what_grew a_returning_quorum_locks
  next_statements_are_held CertifiedRun.next_is_of_what_grew

end PanZk.Zkvm.Samasika.Finality
