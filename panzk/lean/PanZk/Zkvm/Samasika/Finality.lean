-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Execution

/-!
# Blocks that more than two thirds of the stake certified

The slot lottery alone settles a block in hours (`MarginNumbers`). Here the stakers also sign: a block that more than
two thirds of the stake signed is final at once, and while fewer are there the chain goes on by the lottery.

**Statements.** Statement number `k` is the list of the `k` chains certified so far, newest first, so it names its whole
history (a node signs its digest, a chain of hashes; `Digest` below). It is signed with the stake table that the lottery
uses at the block certified before it (`Net.table`), and is certified when stakers with more than two thirds of that
table's total signed it (`Table.Quorum`: `2 * total < 3 * signed`, in stake, with no rounding).

**The rule** (`Net.Ruled`). A staker signs one statement a number, and only for a block that has the block certified
before it. That is all the safety of certificates rests on:

* `conflict_convicts`: of two chains of certificates neither of which continues the other, the first statements that
  differ follow one statement, so one table certified both, and stakers with more than a third of its total signed
  two statements of one number. Each is convicted by its own two signatures (`Convicted`), and a staker on the rules
  never is (`ruled_never_convicted`), however many others are off the rules.
* `certified_blocks_agree`: so while at most a third of each table's stake is off the rules, any two certified blocks
  lie on one chain. `conflicting_blocks_convict`: and while at most two thirds are, two certified blocks that do not
  convict more than a third of one table.

**After a conviction** the convicted stake signs nothing more. It may also leave the total that a quorum is two thirds
of: `Table.quorums_share_without`, two quorums of what was left of one table at two times, the later with no less
convicted, still show that the stake convicted by then and the stake that signed both are more than a third of the
whole table. So a table that lost a third to convictions certifies again by the rest, and conflicting statements cost
what they did.

**When a staker may sign.** A number that honest stakers split their one signature over never gets a quorum. So they
first agree by two votes with a lock, the committee's of `BlindSequencing` weighted by stake (`Votes`, `Follows`,
`one_lock`). A staker signs a statement whose blocks are locked (`CertifiedGrowth.SignsAhead`: a lock may be of a block
many blocks above the last, and the statements stay one a block); which statements it has seen certified does not
enter, so stakers on the rules sign one statement a number between them, the same history and the same block
(`CertifiedGrowth`'s `stakers_sign_one_statement`). A locked block is the only one its number can have
(`locked_takes_the_number`), so whoever holds a lock keeps its block as it keeps a certified one. A staker that signed
what it merely voted for is convicted while following the rules of the votes as soon as a later round locks another
block (`tooth_signing_a_vote_convicts`). What stakers on the rules check before they sign, every certified statement
has (`final_checked`): that the block is one the ledger allows, that its data is there.

**Stake behind a signer.** A staker stands behind a seat holder (`behind`); the table lists seat holders, as few as the
certificate should have signers. `quorum_of_seats_is_of_stakers`: a quorum of such a table is more than two thirds of
all stake, by the stakers behind those who signed. Stake behind nobody on the table counts in the total and for no
statement. For a scheme whose signers must weigh the same (a threshold signature's shares), `seats` gives a stake its
share of `S` equal seats, rounded down: `seat_quorum_is_stake_quorum` (more than two thirds of the seats is more than
two thirds of the stake, exactly), `stake_reaches_seats` (what stake surely has `T` seats: `T` and one seat for each
holder), `third_of_stake_third_of_seats`.

**The chain a reader takes** (`takeTip`). Of the tips it knows, those whose chain has its last certified block; among
them any rule chooses. `certified_stays`: a block certified once is on every chain the reader takes from then on,
whatever it is told later. `certified_on_canonical_tip` is that with `ForkChoice.canonicalTip` for the rule, which is
then Samasika's own among the tips left; a certificate is a checkpoint in the sense of `ForkCert.checkpoint_or_count`,
by the block itself where that one is by the boundary records.

**Without a quorum the chain goes on.** `CertRun` is a run in which, from slot `from_` on, the producers on the rules
build on chains that have the certified block, and among those on one at least as long as every block on the rules
that has it too, is of slot `from_` or later, and is `delay` slots old. `CertRun.tree`: the blocks after the certified one are a `Tree`
(`Execution`), with the slots after the block's and before `from_` counted as won off the rules. So common prefix, chain growth and chain
quality hold after a certificate as they do from the genesis block, whether or not another certificate ever comes
(`after_certificate_common_prefix`, `after_certificate_growth`, `after_certificate_quality`). A run of `Execution` is
the case in which only the genesis block is certified (`CertRun.genesis`). `CertRun` is about any block that the
producers on the rules all build on from some slot; a certificate is what makes them (`takeTip_has`), and its two
fields `has` and `heard` are what the producers' rule gives (`CertifiedGrowth`: `CertifiedRun.certRun`).

The genesis block is the empty chain, as in `Execution`, so the first statement's block has it.

Not covered: that a quorum signs when more than two thirds of the stake are awake and on the rules (liveness of the two
votes under delays); that every producer on the rules has a certificate by `from_`; the signatures themselves, and
that a signature on a vote is none on a statement; that a block's hash names its chain (`Lock`, `Boundaries`) and a
statement's digest is what was signed (`Digest.names_one` is the hashing of a history, which the wire's statement
does link by link); that a table's stake is still at risk when it signs, without which a conviction takes nothing
(`Slashing`, for the vault).
-/

namespace PanZk.Zkvm.Samasika.Finality

open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken chain ChainIn chain_eq)

set_option autoImplicit false

/-! ## Stake -/

section Stake

variable {ι : Type}

/-- The stake of the stakers of `l` that `s` marks. -/
def weight (stake : ι → Nat) (l : List ι) (s : ι → Bool) : Nat := ((l.filter s).map stake).sum

theorem weight_nil (stake : ι → Nat) (s : ι → Bool) : weight stake [] s = 0 := rfl

theorem weight_cons (stake : ι → Nat) (x : ι) (l : List ι) (s : ι → Bool) :
    weight stake (x :: l) s = (if s x = true then stake x else 0) + weight stake l s := by
  unfold weight
  cases h : s x <;> simp [h]

theorem weight_and_or (stake : ι → Nat) (l : List ι) (a b : ι → Bool) :
    weight stake l a + weight stake l b = weight stake l (fun i => a i && b i) + weight stake l (fun i => a i || b i) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [weight_cons]
    cases a x <;> cases b x <;> simp <;> omega

theorem weight_mono (stake : ι → Nat) {l : List ι} {a b : ι → Bool} (h : ∀ i ∈ l, a i = true → b i = true) :
    weight stake l a ≤ weight stake l b := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have ih := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hx := h x (List.mem_cons_self ..)
    simp only [weight_cons]
    cases ha : a x
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp only [hx ha, ↓reduceIte]; omega

theorem weight_le_all (stake : ι → Nat) (l : List ι) (s : ι → Bool) : weight stake l s ≤ weight stake l (fun _ => true) :=
  weight_mono stake fun _ _ _ => rfl

/-- The stake that `s` marks is that marked off the rules and that marked on them. -/
theorem weight_split (stake : ι → Nat) (l : List ι) (s c : ι → Bool) :
    weight stake l s ≤ weight stake l (fun i => s i && !c i) + weight stake l c := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [weight_cons]
    cases s x <;> cases c x <;> simp <;> omega

theorem exists_of_weight_pos {stake : ι → Nat} {l : List ι} {s : ι → Bool} (h : 0 < weight stake l s) :
    ∃ i, i ∈ l ∧ s i = true := by
  induction l with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons x l ih =>
    cases hs : s x with
    | true => exact ⟨x, List.mem_cons_self .., hs⟩
    | false =>
      rw [weight_cons, hs] at h
      obtain ⟨i, hi, hsi⟩ := ih (by simpa using h)
      exact ⟨i, List.mem_cons_of_mem _ hi, hsi⟩

theorem weight_congr (stake : ι → Nat) {l : List ι} {a b : ι → Bool} (h : ∀ i ∈ l, a i = b i) :
    weight stake l a = weight stake l b :=
  Nat.le_antisymm (weight_mono stake fun i hi e => (h i hi) ▸ e) (weight_mono stake fun i hi e => (h i hi).symm ▸ e)

/-- The stakes that sign, with the total they are measured against: all the stake of the lottery's table, on the list or
not. -/
structure Table (ι : Type) where
  voters : List ι
  stake : ι → Nat
  total : Nat
  total_ge : weight stake voters (fun _ => true) ≤ total
  /-- A staker is on the list once. -/
  nodup : voters.Nodup

/-- The stake of the table's signers that `s` marks. -/
def Table.signed (T : Table ι) (s : ι → Bool) : Nat := weight T.stake T.voters s

/-- **More than two thirds of the stake.** -/
def Table.Quorum (T : Table ι) (s : ι → Bool) : Prop := 2 * T.total < 3 * T.signed s

/-- At most a third of the stake is of stakers that `off` marks. -/
def Table.Third (T : Table ι) (off : ι → Bool) : Prop := 3 * T.signed off ≤ T.total

/-- At most two thirds are. -/
def Table.TwoThirds (T : Table ι) (off : ι → Bool) : Prop := 3 * T.signed off ≤ 2 * T.total

instance (T : Table ι) (s : ι → Bool) : Decidable (T.Quorum s) := inferInstanceAs (Decidable (_ < _))
instance (T : Table ι) (s : ι → Bool) : Decidable (T.Third s) := inferInstanceAs (Decidable (_ ≤ _))
instance (T : Table ι) (s : ι → Bool) : Decidable (T.TwoThirds s) := inferInstanceAs (Decidable (_ ≤ _))

variable {T : Table ι} {a b off : ι → Bool}

/-- **Two quorums share more than a third of the stake.** -/
theorem Table.quorums_share (qa : T.Quorum a) (qb : T.Quorum b) : T.total < 3 * T.signed (fun i => a i && b i) := by
  have h := weight_and_or T.stake T.voters a b
  have h' := Nat.le_trans (weight_le_all T.stake T.voters fun i => a i || b i) T.total_ge
  unfold Table.Quorum Table.signed at *
  omega

/-- A quorum has a staker that is not marked, when at most two thirds of the stake are. -/
theorem Table.quorum_has (ho : T.TwoThirds off) (qa : T.Quorum a) : ∃ i, i ∈ T.voters ∧ a i = true ∧ off i = false := by
  have h := weight_split T.stake T.voters a off
  obtain ⟨i, hi, hs⟩ := exists_of_weight_pos (stake := T.stake) (l := T.voters) (s := fun i => a i && !off i) (by
    unfold Table.Quorum Table.TwoThirds Table.signed at *; omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  exact ⟨i, hi, hs.1, hs.2⟩

/-- Two quorums share a staker that is not marked, when at most a third of the stake is. -/
theorem Table.quorums_share_ruled (ho : T.Third off) (qa : T.Quorum a) (qb : T.Quorum b) :
    ∃ i, i ∈ T.voters ∧ a i = true ∧ b i = true ∧ off i = false := by
  have h := T.quorums_share qa qb
  have h' := weight_split T.stake T.voters (fun i => a i && b i) off
  obtain ⟨i, hi, hs⟩ := exists_of_weight_pos (stake := T.stake) (l := T.voters) (s := fun i => (a i && b i) && !off i) (by
    unfold Table.Third Table.signed at *; omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  exact ⟨i, hi, hs.1.1, hs.1.2, hs.2⟩

theorem Table.Third.twoThirds (h : T.Third off) : T.TwoThirds off := by
  unfold Table.Third Table.TwoThirds at *; omega

/-! ## Stake behind a seat holder -/

section Behind

variable {σ : Type} [DecidableEq σ]

/-- The stake of the stakers `l` that stand behind seat holder `j`. -/
def behind (stake : ι → Nat) (l : List ι) (to : ι → σ) (j : σ) : Nat := weight stake l (fun i => decide (to i = j))

theorem weight_disjoint (stake : ι → Nat) (l : List ι) {a b : ι → Bool} (h : ∀ i ∈ l, a i = true → b i = false) :
    weight stake l (fun i => a i || b i) = weight stake l a + weight stake l b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hx := h x (List.mem_cons_self ..)
    simp only [weight_cons, ih]
    cases ha : a x
    · cases b x <;> simp <;> omega
    · simp [hx ha]; omega

theorem weight_none (stake : ι → Nat) (l : List ι) : weight stake l (fun _ => false) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [weight_cons, ih]

/-- **The stake of a set of seat holders is the stake of the stakers behind them.** -/
theorem weight_behind (stake : ι → Nat) (l : List ι) (to : ι → σ) (s : σ → Bool) : ∀ (holders : List σ), holders.Nodup →
    weight (behind stake l to) holders s = weight stake l (fun i => s (to i) && decide (to i ∈ holders))
  | [], _ => by simp [weight_nil, weight_none]
  | j :: js, nd => by
    rw [List.nodup_cons] at nd
    rw [weight_cons, weight_behind stake l to s js nd.2]
    have split : weight stake l (fun i => s (to i) && decide (to i ∈ j :: js)) =
        weight stake l (fun i => (s j && decide (to i = j)) || (s (to i) && decide (to i ∈ js))) := by
      refine weight_congr stake fun i _ => ?_
      by_cases e : to i = j
      · subst e; simp [nd.1]
      · simp [e]
    rw [split, weight_disjoint stake l fun i _ h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.2, nd.1]]
    congr 1
    cases hs : s j
    · simp [weight_none]
    · simp [behind]

/-- The table of seat holders `holders` for the stakers `l`, each behind `to` of them; `total` is all their stake. -/
def seatTable (stake : ι → Nat) (l : List ι) (to : ι → σ) (holders : List σ) (nd : holders.Nodup) : Table σ where
  voters := holders
  stake := behind stake l to
  total := weight stake l (fun _ => true)
  total_ge := by
    rw [weight_behind stake l to _ holders nd]
    exact weight_le_all ..
  nodup := nd

/-- **A quorum of seat holders is more than two thirds of all stake**, by the stakers behind those who signed. -/
theorem quorum_of_seats_is_of_stakers (stake : ι → Nat) (l : List ι) (to : ι → σ) (holders : List σ) (nd : holders.Nodup)
    {s : σ → Bool} (q : (seatTable stake l to holders nd).Quorum s) :
    2 * weight stake l (fun _ => true) < 3 * weight stake l (fun i => s (to i) && decide (to i ∈ holders)) := by
  have := weight_behind stake l to s holders nd
  unfold Table.Quorum Table.signed seatTable at q
  simp only at q
  omega

end Behind

/-! ## Stake that was convicted -/

/-- More than two thirds of the stake that `c` does not mark: of what is left when the stake convicted so far is taken
out of the total, its signatures counting for nothing. -/
def Table.QuorumWithout (T : Table ι) (c s : ι → Bool) : Prop := 2 * (T.total - T.signed c) < 3 * T.signed s

instance (T : Table ι) (c s : ι → Bool) : Decidable (T.QuorumWithout c s) := inferInstanceAs (Decidable (_ < _))

/-- **Convicted stake may leave the total.** Let two sets of signers each be a quorum of what was left of one table when
it was counted, the second no earlier than the first, so with no less convicted, and no convicted staker among either.
Then the stake convicted by the second count, together with the stake that signed with both, is more than a third of the
whole table. So two statements after one statement still cost more than a third of its table, and a table that lost a
third to convictions certifies again by the rest. -/
theorem Table.quorums_share_without {T : Table ι} {c₁ c₂ a b : ι → Bool}
    (grow : ∀ i ∈ T.voters, c₁ i = true → c₂ i = true) (ca : ∀ i ∈ T.voters, a i = true → c₁ i = false)
    (cb : ∀ i ∈ T.voters, b i = true → c₂ i = false) (qa : T.QuorumWithout c₁ a) (qb : T.QuorumWithout c₂ b) :
    T.total < 3 * T.signed (fun i => c₂ i || (a i && b i)) := by
  have h₁ := weight_and_or T.stake T.voters a b
  have notc : ∀ i ∈ T.voters, (a i || b i) = true → c₁ i = false := fun i hi h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ca i hi h
    · cases e : c₁ i with
      | false => rfl
      | true => exact absurd ((grow i hi e).symm.trans (cb i hi h)) (by decide)
  have h₂ := weight_disjoint T.stake T.voters notc
  have h₃ := weight_disjoint T.stake T.voters (a := c₂) (b := fun i => a i && b i) fun i hi h => by
    cases hb : b i with
    | false => simp
    | true => exact absurd (h.symm.trans (cb i hi hb)) (by decide)
  have h₄ := Nat.le_trans (weight_le_all T.stake T.voters fun i => (a i || b i) || c₁ i) T.total_ge
  have h₅ := Nat.le_trans (weight_le_all T.stake T.voters c₂) T.total_ge
  have h₆ := weight_mono T.stake grow
  unfold Table.QuorumWithout Table.signed at *
  omega

/-- With nothing convicted it is `quorums_share`. -/
theorem Table.quorumWithout_none {T : Table ι} (s : ι → Bool) : T.QuorumWithout (fun _ => false) s ↔ T.Quorum s := by
  unfold Table.QuorumWithout Table.Quorum Table.signed
  rw [weight_none]
  exact Iff.rfl

/-! ## Equal seats -/

/-- The seats of a stake `w` when `S` seats stand for `total`, rounded down. -/
def seats (S total w : Nat) : Nat := w * S / total

/-- Seats are never more than the stake's share. -/
theorem seats_floor (S total : Nat) (stake : ι → Nat) (l : List ι) (s : ι → Bool) :
    total * weight (fun i => seats S total (stake i)) l s ≤ S * weight stake l s := by
  induction l with
  | nil => simp [weight_nil]
  | cons x l ih =>
    simp only [weight_cons]
    split
    · rw [Nat.mul_add, Nat.mul_add]
      have : total * seats S total (stake x) ≤ S * stake x := by
        rw [Nat.mul_comm S]; exact Nat.mul_div_le ..
      omega
    · simpa using ih

/-- And less by under one seat a holder. -/
theorem seats_ceil {S total : Nat} (ht : 0 < total) (stake : ι → Nat) (l : List ι) (s : ι → Bool) :
    S * weight stake l s ≤ total * (weight (fun i => seats S total (stake i)) l s + weight (fun _ => 1) l s) := by
  induction l with
  | nil => simp [weight_nil]
  | cons x l ih =>
    simp only [weight_cons]
    split
    · have h := Nat.div_add_mod (stake x * S) total
      have hm := Nat.mod_lt (stake x * S) ht
      have e : S * stake x = stake x * S := Nat.mul_comm ..
      have d : total * (seats S total (stake x) + weight (fun i => seats S total (stake i)) l s + (1 + weight (fun _ => 1) l s)) =
          total * seats S total (stake x) + total +
            total * (weight (fun i => seats S total (stake i)) l s + weight (fun _ => 1) l s) := by
        simp only [Nat.mul_add, Nat.mul_one]; omega
      rw [Nat.mul_add, d]
      unfold seats at *
      omega
    · simpa using ih

theorem weight_zero (l : List ι) (s : ι → Bool) : weight (fun _ => 0) l s = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [weight_cons, ih]

/-- **More than two thirds of the seats is more than two thirds of the stake.** -/
theorem seat_quorum_is_stake_quorum {S total : Nat} (stake : ι → Nat) (l : List ι) (s : ι → Bool)
    (h : 2 * S < 3 * weight (fun i => seats S total (stake i)) l s) : 2 * total < 3 * weight stake l s := by
  have f := seats_floor S total stake l s
  refine Nat.lt_of_not_le fun hS => ?_
  by_cases t0 : total = 0
  · subst t0
    have z : weight (fun i => seats S 0 (stake i)) l s = 0 := by
      have : (fun i => seats S 0 (stake i)) = fun _ => 0 := funext fun i => by simp [seats]
      rw [this]; exact weight_zero l s
    omega
  · have h1 : total * (3 * weight (fun i => seats S total (stake i)) l s) ≤ total * (2 * S) := by
      calc total * (3 * weight (fun i => seats S total (stake i)) l s)
          = 3 * (total * weight (fun i => seats S total (stake i)) l s) := by ac_rfl
        _ ≤ 3 * (S * weight stake l s) := Nat.mul_le_mul_left _ f
        _ = S * (3 * weight stake l s) := by ac_rfl
        _ ≤ S * (2 * total) := Nat.mul_le_mul_left _ hS
        _ = total * (2 * S) := by ac_rfl
    have := Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero t0)
    omega

/-- **Stake that surely has `T` seats**: its share of the seats is `T` and one more for each of its `k` holders. -/
theorem stake_reaches_seats {S total T : Nat} (ht : 0 < total) (stake : ι → Nat) (l : List ι) (s : ι → Bool)
    (h : total * (T + weight (fun _ => 1) l s) ≤ S * weight stake l s) :
    T ≤ weight (fun i => seats S total (stake i)) l s := by
  have c := seats_ceil (S := S) ht stake l s
  have := Nat.le_trans h c
  have := Nat.le_of_mul_le_mul_left this ht
  omega

/-- **A third of the stake has at most a third of the seats.** -/
theorem third_of_stake_third_of_seats {S total : Nat} (ht : 0 < total) (stake : ι → Nat) (l : List ι) (off : ι → Bool)
    (h : 3 * weight stake l off ≤ total) : 3 * weight (fun i => seats S total (stake i)) l off ≤ S := by
  have f := seats_floor S total stake l off
  have h1 : total * (3 * weight (fun i => seats S total (stake i)) l off) ≤ total * S := by
    calc total * (3 * weight (fun i => seats S total (stake i)) l off)
        = 3 * (total * weight (fun i => seats S total (stake i)) l off) := by ac_rfl
      _ ≤ 3 * (S * weight stake l off) := Nat.mul_le_mul_left _ f
      _ = S * (3 * weight stake l off) := by ac_rfl
      _ ≤ S * total := Nat.mul_le_mul_left _ h
      _ = total * S := Nat.mul_comm ..
  exact Nat.le_of_mul_le_mul_left h1 ht

end Stake

/-! ## The two votes, by stake -/

section Lock

variable {ι β : Type}

/-- The votes of one number: round, staker, block. A staker off the rules may vote for several. -/
structure Votes (ι β : Type) where
  prevote : Nat → ι → β → Bool
  precommit : Nat → ι → β → Bool

/-- A quorum prevoted block `v` in round `r`. -/
abbrev Polka (T : Table ι) (V : Votes ι β) (r : Nat) (v : β) : Prop := T.Quorum (fun i => V.prevote r i v)

/-- A quorum precommitted block `v` in round `r`: the lock. -/
abbrev Locked (T : Table ι) (V : Votes ι β) (r : Nat) (v : β) : Prop := T.Quorum (fun i => V.precommit r i v)

/-- What the stakers on the rules do (`BlindSequencing.Follows`, by stake): one prevote a round; a precommit for what a
quorum prevoted; after a precommit, a prevote for another block only on a later quorum of prevotes for it. -/
structure Follows (T : Table ι) (off : ι → Bool) (V : Votes ι β) : Prop where
  prevote_once : ∀ i r v w, off i = false → V.prevote r i v = true → V.prevote r i w = true → v = w
  precommit_polka : ∀ i r v, off i = false → V.precommit r i v = true → Polka T V r v
  locked : ∀ i r r' v w, off i = false → r < r' → V.precommit r i v = true → V.prevote r' i w = true → v ≠ w →
    ∃ r'', r ≤ r'' ∧ r'' < r' ∧ Polka T V r'' w

variable {T : Table ι} {off : ι → Bool} {V : Votes ι β}

theorem polka_unique (hV : Follows T off V) (ho : T.Third off) {r : Nat} {v w : β} (hv : Polka T V r v)
    (hw : Polka T V r w) : v = w := by
  obtain ⟨i, _, h₁, h₂, hc⟩ := T.quorums_share_ruled ho hv hw
  exact hV.prevote_once i r v w hc h₁ h₂

theorem lock_has_polka (hV : Follows T off V) (ho : T.Third off) {r : Nat} {v : β} (hv : Locked T V r v) :
    Polka T V r v := by
  obtain ⟨i, _, h₁, hc⟩ := T.quorum_has ho.twoThirds hv
  exact hV.precommit_polka i r v hc h₁

theorem polka_after_lock (hV : Follows T off V) (ho : T.Third off) {r : Nat} {v : β} (hv : Locked T V r v) :
    ∀ r' w, r ≤ r' → Polka T V r' w → v = w := by
  intro r'
  induction r' using Nat.strongRecOn with
  | ind r' ih =>
    intro w hr hw
    rcases Nat.eq_or_lt_of_le hr with e | lt
    · subst e
      exact polka_unique hV ho (lock_has_polka hV ho hv) hw
    · obtain ⟨i, _, h₁, h₂, hc⟩ := T.quorums_share_ruled ho hv hw
      refine Classical.byContradiction fun e => e ?_
      obtain ⟨r'', ge, lt', p⟩ := hV.locked i r r' v w hc lt h₁ h₂ e
      exact ih r'' lt' w ge p

/-- **One number locks one block**, over all of its rounds, while at most a third of the stake is off the rules. -/
theorem one_lock (hV : Follows T off V) (ho : T.Third off) {r r' : Nat} {v w : β} (hv : Locked T V r v)
    (hw : Locked T V r' w) : v = w := by
  rcases Nat.le_total r r' with h | h
  · exact polka_after_lock hV ho hv r' w h (lock_has_polka hV ho hw)
  · exact (polka_after_lock hV ho hw r v h (lock_has_polka hV ho hv)).symm

/-- **The decision rule.** A staker on the rules signs for a block it holds the lock of. -/
def SignsLocked (T : Table ι) (off : ι → Bool) (V : Votes ι β) (S : ι → β → Bool) : Prop :=
  ∀ i v, off i = false → S i v = true → ∃ r, Locked T V r v

/-- **Stakers on the rules sign one block a number between them**, so their signatures add up to one statement. -/
theorem signers_agree {S : ι → β → Bool} (hV : Follows T off V) (ho : T.Third off) (hS : SignsLocked T off V S)
    {i j : ι} {v w : β} (hi : off i = false) (hj : off j = false) (si : S i v = true) (sj : S j w = true) : v = w := by
  obtain ⟨r, lv⟩ := hS i v hi si
  obtain ⟨r', lw⟩ := hS j w hj sj
  exact one_lock hV ho lv lw

/-- **A locked block is the only one its number can have.** Whatever a staker on the rules signs for the number is the
block that any lock of the number shows. So a block that is locked and not yet certified is not given up by those who
hold its lock, as a certified one is not: no other block can take its number, and a chain without it would never be
certified again. -/
theorem locked_takes_the_number {S : ι → β → Bool} (hV : Follows T off V) (ho : T.Third off) (hS : SignsLocked T off V S)
    {r : Nat} {v w : β} (lv : Locked T V r v) {i : ι} (hi : off i = false) (si : S i w = true) : w = v := by
  obtain ⟨r', lw⟩ := hS i w hi si
  exact one_lock hV ho lw lv

end Lock

/-! ### A signature that rides on a vote -/

/-- Four stakers of one stake each; the fourth is off the rules. -/
def toyTable : Table Nat := ⟨[0, 1, 2, 3], fun _ => 1, 4, by decide, by decide⟩
def toyOff : Nat → Bool := fun i => decide (i = 3)

/-- Three rounds of one number. Staker 0 alone hears the prevotes for block 7 in time and precommits it; round 1
prevotes block 8 with the fourth staker's help; round 2 locks it. -/
def toyVotes : Votes Nat Nat where
  prevote r i v := decide (r = 0 ∧ i < 3 ∧ v = 7 ∨ r = 1 ∧ 1 ≤ i ∧ i ≤ 3 ∧ v = 8 ∨ r = 2 ∧ i < 3 ∧ v = 8)
  precommit r i v := decide (r = 0 ∧ i = 0 ∧ v = 7 ∨ r = 1 ∧ i = 1 ∧ v = 8 ∨ r = 2 ∧ i < 3 ∧ v = 8)

theorem toyVotes_follow : Follows toyTable toyOff toyVotes where
  prevote_once i r v w o h₁ h₂ := by
    simp only [toyOff, toyVotes, decide_eq_false_iff_not, decide_eq_true_eq] at o h₁ h₂
    omega
  precommit_polka i r v o h := by
    simp only [toyVotes, decide_eq_true_eq] at h
    rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> decide
  locked i r r' v w o lt h₁ h₂ ne := by
    simp only [toyOff, toyVotes, decide_eq_false_iff_not, decide_eq_true_eq] at o h₁ h₂
    refine ⟨1, ?_, ?_, ?_⟩
    · omega
    · omega
    · have : w = 8 := by omega
      subst this
      decide

/-! ## Certificates -/

section Certificates

variable {ι α : Type}

/-- Statement number `k`: the `k` chains certified so far, newest first. A chain is its blocks, newest first. -/
abbrev Statement (α : Type) := List (List α)

/-- Who signed what, and by which stakes a statement is certified. -/
structure Net (ι α : Type) where
  /-- The stakes that certify the statement after `h`: the lottery's table at the block that `h` certified last. -/
  table : Statement α → Table ι
  signs : ι → Statement α → Prop

variable (N : Net ι α)

/-- A quorum of the table that the statement before leaves signed the statement. -/
def Net.Certified : Statement α → Prop
  | [] => True
  | b :: h => ∃ s : ι → Bool, (∀ i ∈ (N.table h).voters, s i = true → N.signs i (b :: h)) ∧ (N.table h).Quorum s

/-- A chain of certificates: every statement up to this one is certified. -/
def Net.Final : Statement α → Prop
  | [] => True
  | b :: h => N.Certified (b :: h) ∧ Net.Final h

/-- **What a staker on the rules does with its signature.** -/
structure Net.Ruled (i : ι) : Prop where
  /-- One statement a number. -/
  once : ∀ h h', N.signs i h → N.signs i h' → h.length = h'.length → h = h'
  /-- For a block that has the block certified before it. -/
  onward : ∀ b c h, N.signs i (b :: c :: h) → c <:+ b

/-- **The evidence**: two statements of one number with the staker's signature. -/
def Net.Convicted (i : ι) : Prop := ∃ h h', N.signs i h ∧ N.signs i h' ∧ h.length = h'.length ∧ h ≠ h'

/-- Each certified chain has the one certified before it. -/
def Linear : Statement α → Prop
  | b :: c :: h => c <:+ b ∧ Linear (c :: h)
  | _ => True

variable {N}

/-- **A staker on the rules is never convicted**, whatever the others do. -/
theorem ruled_never_convicted {i : ι} (r : N.Ruled i) : ¬ N.Convicted i := fun ⟨h, h', s, s', e, ne⟩ =>
  ne (r.once h h' s s' e)

/-! ### A signature that rides on a vote -/

/-- Stakers that sign the statement of every block they precommit. -/
def toyRiding : Net Nat Nat where
  table _ := toyTable
  signs i h := ∃ r v, toyVotes.precommit r i v = true ∧ h = [[v]]

/-- Stakers that sign the statement of a block that is locked. -/
def toyDecided : Net Nat Nat where
  table _ := toyTable
  signs _ h := ∃ v, (∃ r, Locked toyTable toyVotes r v) ∧ h = [[v]]

/-- **Signing what one voted for convicts a staker on the rules.** In `toyVotes` staker 0 follows the rules of the two
votes and precommits block 7 and then block 8, of which the number locks only block 8. Had its signature ridden on its
precommits, it would be on two statements of the number, and the staker convicted. Signing after the lock convicts
nobody, whatever the fourth staker does. -/
theorem tooth_signing_a_vote_convicts :
    Follows toyTable toyOff toyVotes ∧ toyOff 0 = false ∧ toyRiding.Convicted 0 ∧ ∀ i, ¬ toyDecided.Convicted i := by
  refine ⟨toyVotes_follow, by decide, ⟨[[7]], [[8]], ⟨0, 7, by decide, rfl⟩, ⟨2, 8, by decide, rfl⟩, rfl, by decide⟩,
    fun i ⟨h, h', s, s', _, ne⟩ => ?_⟩
  obtain ⟨v, ⟨r, lv⟩, rfl⟩ := s
  obtain ⟨w, ⟨r', lw⟩, rfl⟩ := s'
  exact ne (by rw [one_lock toyVotes_follow (by decide) lv lw])

theorem final_suffix : ∀ {h g : Statement α}, N.Final h → g <:+ h → N.Final g
  | [], g, f, s => by rw [List.eq_nil_of_suffix_nil s]; exact f
  | b :: h, g, f, s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact f
    · exact final_suffix f.2 s

/-- Two lists neither of which ends in the other part at some place: after the same entries, two different ones. -/
theorem parted {γ : Type} : ∀ (n : Nat) (h h' : List γ), h.length + h'.length = n → ¬ h <:+ h' → ¬ h' <:+ h →
    ∃ b b' g, b ≠ b' ∧ b :: g <:+ h ∧ b' :: g <:+ h' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h h' e n₁ n₂
    cases h with
    | nil => exact absurd List.nil_suffix n₁
    | cons b t =>
      cases h' with
      | nil => exact absurd List.nil_suffix n₂
      | cons b' t' =>
        simp only [List.length_cons] at e
        rcases Nat.lt_trichotomy t.length t'.length with lt | eq | gt
        · -- the right one is longer: drop its newest
          have n₁' : ¬ (b :: t) <:+ t' := fun s => n₁ (List.suffix_cons_iff.mpr (.inr s))
          have n₂' : ¬ t' <:+ (b :: t) := fun s => by
            have le := s.length_le
            simp only [List.length_cons] at le
            exact n₁ ((s.eq_of_length (by simp only [List.length_cons]; omega)) ▸ List.suffix_cons _ _)
          obtain ⟨x, y, g, ne, s₁, s₂⟩ := ih (t.length + 1 + t'.length) (by omega) (b :: t) t'
            (by simp only [List.length_cons]) n₁' n₂'
          exact ⟨x, y, g, ne, s₁, List.suffix_cons_iff.mpr (.inr s₂)⟩
        · by_cases et : t = t'
          · subst et
            refine ⟨b, b', t, fun eb => n₁ (by rw [eb]; exact List.suffix_refl _), List.suffix_refl _, List.suffix_refl _⟩
          · have n₁' : ¬ t <:+ t' := fun s => et (s.eq_of_length eq)
            have n₂' : ¬ t' <:+ t := fun s => et (s.eq_of_length eq.symm).symm
            obtain ⟨x, y, g, ne, s₁, s₂⟩ := ih (t.length + t'.length) (by omega) t t' rfl n₁' n₂'
            exact ⟨x, y, g, ne, List.suffix_cons_iff.mpr (.inr s₁), List.suffix_cons_iff.mpr (.inr s₂)⟩
        · have n₂' : ¬ (b' :: t') <:+ t := fun s => n₂ (List.suffix_cons_iff.mpr (.inr s))
          have n₁' : ¬ t <:+ (b' :: t') := fun s => by
            have le := s.length_le
            simp only [List.length_cons] at le
            exact n₂ ((s.eq_of_length (by simp only [List.length_cons]; omega)) ▸ List.suffix_cons _ _)
          obtain ⟨x, y, g, ne, s₁, s₂⟩ := ih (t.length + (t'.length + 1)) (by omega) t (b' :: t')
            (by simp only [List.length_cons]) n₁' n₂'
          exact ⟨x, y, g, ne, List.suffix_cons_iff.mpr (.inr s₁), s₂⟩

/-- **Two chains of certificates that part convict more than a third of one table's stake.** Nothing is assumed of how
many stakers are on the rules. -/
theorem conflict_convicts {h h' : Statement α} (f : N.Final h) (f' : N.Final h') (n₁ : ¬ h <:+ h') (n₂ : ¬ h' <:+ h) :
    ∃ (g : Statement α) (s : ι → Bool), (∀ i ∈ (N.table g).voters, s i = true → N.Convicted i) ∧
      (N.table g).total < 3 * (N.table g).signed s := by
  obtain ⟨b, b', g, ne, s₁, s₂⟩ := parted _ h h' rfl n₁ n₂
  obtain ⟨a, ha, qa⟩ := (final_suffix f s₁).1
  obtain ⟨a', ha', qa'⟩ := (final_suffix f' s₂).1
  refine ⟨g, fun i => a i && a' i, fun i hi hs => ?_, Table.quorums_share qa qa'⟩
  simp only [Bool.and_eq_true] at hs
  exact ⟨b :: g, b' :: g, ha i hi hs.1, ha' i hi hs.2, rfl, fun e => ne (List.cons.inj e).1⟩

/-- **One chain of certificates**, while at most a third of each table's stake is off the rules. -/
theorem final_comparable {off : ι → Bool} (third : ∀ g, (N.table g).Third off) (ruled : ∀ i, off i = false → N.Ruled i)
    {h h' : Statement α} (f : N.Final h) (f' : N.Final h') : h <:+ h' ∨ h' <:+ h := by
  refine Classical.byContradiction fun c => ?_
  obtain ⟨g, s, conv, big⟩ := conflict_convicts f f' (fun x => c (.inl x)) (fun x => c (.inr x))
  have le : (N.table g).signed s ≤ (N.table g).signed off := weight_mono _ fun i hi hs =>
    Classical.byContradiction fun o => ruled_never_convicted (ruled i (by simpa using o)) (conv i hi hs)
  have := third g
  unfold Table.Third at this
  omega

/-- A chain of certificates is of blocks one after another, while at most two thirds of each table's stake are off the
rules: a quorum has a staker on them. -/
theorem final_linear {off : ι → Bool} (two : ∀ g, (N.table g).TwoThirds off) (ruled : ∀ i, off i = false → N.Ruled i) :
    ∀ {h : Statement α}, N.Final h → Linear h
  | [], _ => trivial
  | [_], _ => trivial
  | b :: c :: h, f => by
    obtain ⟨s, hs, q⟩ := f.1
    obtain ⟨i, hi, si, oi⟩ := Table.quorum_has (two (c :: h)) q
    exact ⟨(ruled i oi).onward b c h (hs i hi si), final_linear two ruled f.2⟩

theorem Linear.head_has : ∀ {b : List α} {h : Statement α}, Linear (b :: h) → ∀ x ∈ b :: h, x <:+ b
  | b, [], _, x, hx => by rw [List.mem_singleton.mp hx]; exact List.suffix_refl _
  | b, c :: h, l, x, hx => by
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact List.suffix_refl _
    · exact (Linear.head_has l.2 x hx).trans l.1

theorem Linear.tail : ∀ {b : List α} {h : Statement α}, Linear (b :: h) → Linear h
  | _, [], _ => trivial
  | _, _ :: _, l => l.2

theorem Linear.comparable : ∀ {h : Statement α}, Linear h → ∀ x ∈ h, ∀ y ∈ h, x <:+ y ∨ y <:+ x
  | [], _, x, hx, _, _ => by simp at hx
  | b :: h, l, x, hx, y, hy => by
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · rw [ex, ey]; exact .inl (List.suffix_refl _)
    · rw [ex]; exact .inr (l.head_has y hy)
    · rw [ey]; exact .inl (l.head_has x hx)
    · exact Linear.comparable l.tail x hx' y hy'

/-- **No two certified blocks conflict**, while at most a third of each table's stake is off the rules: of any two, one
chain has the other. -/
theorem certified_blocks_agree {off : ι → Bool} (third : ∀ g, (N.table g).Third off)
    (ruled : ∀ i, off i = false → N.Ruled i) {h h' : Statement α} (f : N.Final h) (f' : N.Final h') {x y : List α}
    (hx : x ∈ h) (hy : y ∈ h') : x <:+ y ∨ y <:+ x := by
  have two : ∀ g, (N.table g).TwoThirds off := fun g => (third g).twoThirds
  rcases final_comparable third ruled f f' with s | s
  · exact (final_linear two ruled f').comparable x (s.subset hx) y hy
  · exact (final_linear two ruled f).comparable x hx y (s.subset hy)

/-- **Two certified blocks that conflict convict more than a third of one table's stake**, while at most two thirds of
each table's are off the rules. -/
theorem conflicting_blocks_convict {off : ι → Bool} (two : ∀ g, (N.table g).TwoThirds off)
    (ruled : ∀ i, off i = false → N.Ruled i) {h h' : Statement α} (f : N.Final h) (f' : N.Final h') {x y : List α}
    (hx : x ∈ h) (hy : y ∈ h') (n₁ : ¬ x <:+ y) (n₂ : ¬ y <:+ x) :
    ∃ (g : Statement α) (s : ι → Bool), (∀ i ∈ (N.table g).voters, s i = true → N.Convicted i) ∧
      (N.table g).total < 3 * (N.table g).signed s := by
  refine conflict_convicts f f' (fun s => ?_) (fun s => ?_)
  · exact ((final_linear two ruled f').comparable x (s.subset hx) y hy).elim n₁ n₂
  · exact ((final_linear two ruled f).comparable x hx y (s.subset hy)).elim n₁ n₂

/-- **What stakers on the rules check before they sign, a certified statement has**, while at most two thirds of each
table's stake are off the rules: that its block is a block the ledger's rules allow, that its data is there, whatever
`P` they sign only with. -/
theorem final_checked {off : ι → Bool} (two : ∀ g, (N.table g).TwoThirds off) {P : Statement α → Prop}
    (hP : ∀ i, off i = false → ∀ s, N.signs i s → P s) {h : Statement α} (f : N.Final h) :
    ∀ g, g <:+ h → g ≠ [] → P g
  | [], _, ne => absurd rfl ne
  | b :: g, sf, _ => by
    obtain ⟨s, hs, q⟩ := (final_suffix f sf).1
    obtain ⟨i, hi, si, oi⟩ := Table.quorum_has (two g) q
    exact hP i oi _ (hs i hi si)

/-! ### Two signatures of one number -/

/-- Stakers 1 and 3 of `toyTable` sign two statements of number 1. -/
def toyNet : Net Nat Nat where
  table _ := toyTable
  signs i h := h = [[7]] ∧ (i = 0 ∨ i = 1 ∨ i = 3) ∨ h = [[8]] ∧ (i = 1 ∨ i = 2 ∨ i = 3)

/-- **Without the rule, two chains of certificates.** Two of four equal stakers that sign twice certify two blocks
neither of which has the other, and it is they whom `conflict_convicts` names. -/
theorem tooth_two_signatures_two_chains :
    toyNet.Final [[7]] ∧ toyNet.Final [[8]] ∧ ¬ ([7] <:+ [8] ∨ [8] <:+ [7]) ∧ toyNet.Convicted 1 ∧ toyNet.Convicted 3 ∧
      ¬ toyNet.Convicted 0 ∧ ¬ toyNet.Convicted 2 := by
  have none : ∀ i, (i = 0 ∨ i = 2) → ¬ toyNet.Convicted i := fun i hi ⟨h, h', s, s', _, ne⟩ => by
    simp only [toyNet] at s s'
    rcases s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases s' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact ne rfl | omega
  refine ⟨⟨⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 3), fun i _ hs => .inl ⟨rfl, by simpa using hs⟩, by decide⟩, trivial⟩,
    ⟨⟨fun i => decide (i = 1 ∨ i = 2 ∨ i = 3), fun i _ hs => .inr ⟨rfl, by simpa using hs⟩, by decide⟩, trivial⟩,
    by decide, ⟨[[7]], [[8]], .inl ⟨rfl, by omega⟩, .inr ⟨rfl, by omega⟩, rfl, by decide⟩,
    ⟨[[7]], [[8]], .inl ⟨rfl, by omega⟩, .inr ⟨rfl, by omega⟩, rfl, by decide⟩, none 0 (.inl rfl), none 2 (.inr rfl)⟩

/-- Three of `toyTable`'s stakers certify block 7 and then block 8 after it; the fourth signs nothing. -/
def toyChain : Net Nat Nat where
  table _ := toyTable
  signs i h := i < 3 ∧ (h = [[7]] ∨ h = [[8, 7], [7]])

/-- **The rule can be kept.** In `toyChain` every staker is on the rules and the two statements are a chain of
certificates. -/
theorem tooth_a_chain_on_the_rules : (∀ i, toyChain.Ruled i) ∧ toyChain.Final [[8, 7], [7]] := by
  refine ⟨fun i => ⟨fun h h' s s' e => ?_, fun b c h s => ?_⟩, ⟨fun i => decide (i < 3), fun i _ hs => ?_, by decide⟩,
    ⟨fun i => decide (i < 3), fun i _ hs => ?_, by decide⟩, trivial⟩
  · rcases s.2 with rfl | rfl <;> rcases s'.2 with rfl | rfl <;> first | rfl | exact absurd e (by decide)
  · rcases s.2 with e | e
    · exact absurd (congrArg List.length e) (by simp)
    · obtain ⟨rfl, e'⟩ := List.cons.inj e
      obtain ⟨rfl, -⟩ := List.cons.inj e'
      exact List.suffix_cons _ _
  · exact ⟨by simpa using hs, .inr rfl⟩
  · exact ⟨by simpa using hs, .inl rfl⟩

/-! ## The chain a reader takes -/

variable [DecidableEq α] {τ : Type}

/-- The candidates whose chain has the block `c`. A candidate is whatever the reader compares (a tip with its summary);
`chainOf` is the chain it stands for. -/
def having (chainOf : τ → List α) (c : List α) (tips : List τ) : List τ := tips.filter fun t => c.isSuffixOf (chainOf t)

/-- **The reader's rule.** Of the candidates it knows, those whose chain has its last certified block; `best` chooses
among them. -/
def takeTip (chainOf : τ → List α) (best : List τ → Option τ) (h : Statement α) (tips : List τ) : Option τ :=
  best (having chainOf (h.headD []) tips)

/-- What any rule that chooses among candidates does. -/
def Chooses (best : List τ → Option τ) : Prop := ∀ l t, best l = some t → t ∈ l

theorem takeTip_has {chainOf : τ → List α} {best : List τ → Option τ} (cb : Chooses best) {h : Statement α} (l : Linear h)
    {tips : List τ} {t : τ} (e : takeTip chainOf best h tips = some t) : ∀ x ∈ h, x <:+ chainOf t := by
  cases h with
  | nil => intro x hx; simp at hx
  | cons b h =>
    intro x hx
    have m := cb _ _ e
    simp only [having, List.headD_cons, List.mem_filter, List.isSuffixOf_iff_suffix] at m
    exact (l.head_has x hx).trans m.2

/-- **A certified block is on every chain a reader takes from then on.** The reader holds some chain of certificates at
least as long as the one that certified the block, and chooses among the candidates that have its last block; then
whatever it is shown, and whatever `best` prefers, the block is on the chain it takes. -/
theorem certified_stays {off : ι → Bool} (third : ∀ g, (N.table g).Third off) (ruled : ∀ i, off i = false → N.Ruled i)
    {chainOf : τ → List α} {best : List τ → Option τ} (cb : Chooses best) {h h' : Statement α} (f : N.Final h)
    (f' : N.Final h') (le : h.length ≤ h'.length) {x : List α} (hx : x ∈ h) {tips : List τ} {t : τ}
    (e : takeTip chainOf best h' tips = some t) : x <:+ chainOf t := by
  have s : h <:+ h' := (final_comparable third ruled f f').elim id fun s =>
    (s.eq_of_length (Nat.le_antisymm s.length_le le)) ▸ List.suffix_refl _
  exact takeTip_has cb (final_linear (fun g => (third g).twoThirds) ruled f') e x (s.subset hx)

/-- `ForkChoice.canonicalTip` is a rule that chooses among the tips it is given. -/
theorem canonicalTip_chooses (p : Params) (now : Nat) : Chooses (canonicalTip p now) := fun _ _ h =>
  (mem_candidates.mp (mem_champions.mp (canonicalTip_spec h).1).1).1

/-- **With Samasika's own rule.** A reader that takes the canonical tip of the tips whose chains have its last certified
block has every certified block on the chain of the tip it takes. Among those tips the rule is `ForkChoice`'s as it
was: the best of each short-range class, then the densest. -/
theorem certified_on_canonical_tip {off : ι → Bool} (third : ∀ g, (N.table g).Third off)
    (ruled : ∀ i, off i = false → N.Ruled i) (p : Params) (now : Nat) {chainOf : Tip → List α} {h h' : Statement α}
    (f : N.Final h) (f' : N.Final h') (le : h.length ≤ h'.length) {x : List α} (hx : x ∈ h) {tips : List Tip} {t : Tip}
    (e : takeTip chainOf (canonicalTip p now) h' tips = some t) : x <:+ chainOf t :=
  certified_stays third ruled (canonicalTip_chooses p now) f f' le hx e

end Certificates

/-! ## A statement's digest -/

/-- What is signed: the number, and the chain of the certified blocks' hashes, oldest first. -/
def Digest (H : Comp) (names : List Dg) : Nat × Dg := (names.length, chain H names)

/-- **A digest names one history**, unless the blocks hashed hold a collision. -/
theorem Digest.names_one {H : Comp} {Q : Asked} (nb : ¬ Broken H Q) {l m : List Dg} (hl : ChainIn H Q Dg.zero l)
    (hm : ChainIn H Q Dg.zero m) (e : Digest H l = Digest H m) : l = m :=
  chain_eq nb hl hm (Prod.mk.inj e).2

/-! ## Without a quorum the chain goes on -/

section Growth

variable {β : Type} (slot : β → Nat)

/-- The slots won, as the chains above a block of slot `c` have them when the producers on the rules hold that block
from slot `t` on. A slot after `c` and before `t` counts as won off the rules. A slot up to `c` is won by nobody: no
chain above the block has a block there, and a pivot's count goes back over every earlier slot (`Pivot.left`), so
with those slots counted there is no pivot until the slots won since `t` outnumber every slot won before
(`tooth_slots_before_the_block`). -/
def _root_.PanZk.Zkvm.Samasika.Wins.after (W : Wins) (c t : Nat) : Wins where
  hon s := W.hon s && decide (t ≤ s)
  off s := decide (c < s) && (W.off s || (W.hon s && decide (s < t)))
  sole s := W.sole s && decide (t ≤ s)
  sole_hon s h := by
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨W.sole_hon s h.1, h.2⟩

/-- **The slots before the block.** Every slot is won by one producer on the rules and by nobody off them; a block of
slot 99 is certified, and the producers hold it from slot 100 on. With the slots before it counted as won off the
rules, no slot before 199 is a pivot, and after a history of `N` slots none before `2 N`; counted for nobody, slot 100
is one. -/
theorem tooth_slots_before_the_block :
    (∀ s, s < 199 → ¬ Pivot (Quiet.W.after 0 100) 1 s) ∧ Pivot (Quiet.W.after 99 100) 1 100 := by
  refine ⟨fun s lt pv => ?_, ?_⟩
  · have d : 1 ≤ s := pv.late
    have all : ∀ s, s < 199 → ¬ slotsIn (Quiet.W.after 0 100).off (0 + 1) (s + 1) <
        slotsIn (isolated 1 (Quiet.W.after 0 100).hon) (0 + 1) (s + 1) := by decide +kernel
    exact all s lt (pv.left 0 (by omega))
  · have none : ∀ a b, slotsIn (Quiet.W.after 99 100).off a b = 0 := fun a b => by
      refine List.countP_eq_zero.mpr fun t _ => ?_
      simp only [Wins.after, Quiet.W, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
      omega
    refine ⟨by decide, by decide, fun t h1 h2 ne => absurd (show t = 100 by omega) ne, fun a le => ?_, fun b _ => ?_⟩
    · have iso : isolated 1 (Quiet.W.after 99 100).hon 100 = true := by decide
      rw [none, slotsIn_step le iso]
      exact Nat.succ_pos _
    · rw [none]; exact Nat.zero_le _

/-- **A run with a certified block.** Every chain anybody made up to slot `upto`, as in `Tree`, but for what the
producers on the rules build on: from slot `from_` on, by which they all have the certificate, a chain that has the
certified block `cert`, and among those one at least as long as every block on the rules that has it, is of slot
`from_` or later, and is `delay` slots old. A block on the rules that lacks it no longer counts, however long its
chain, and one made before `from_` counts as one off the rules (`Wins.after`). -/
structure CertRun (W : Wins) (delay upto : Nat) where
  chain : List β → Prop
  ruled : List β → Bool
  delay_pos : 0 < delay
  tail : ∀ {b : β} {l : List β}, chain (b :: l) → chain l
  later : ∀ {b : β} {l : List β}, chain (b :: l) → label slot l < slot b
  ruled_chain : ∀ {l : List β}, ruled l = true → chain l
  ruled_before : ∀ {l : List β}, ruled l = true → label slot l < upto
  on_rules : ∀ {l : List β}, ruled l = true → W.hon (label slot l) = true
  off_rules : ∀ {b : β} {l : List β}, chain (b :: l) → ruled (b :: l) = false → W.off (slot b) = true
  one : ∀ {l l' : List β}, ruled l = true → ruled l' = true → label slot l = label slot l' →
    W.sole (label slot l) = true → l = l'
  made : ∀ t, 0 < t → t < upto → W.hon t = true → ∃ l, ruled l = true ∧ label slot l = t
  /-- The certified block, and the slot by which every producer on the rules has its certificate. -/
  cert : List β
  from_ : Nat
  cert_chain : chain cert
  cert_before : label slot cert < from_
  /-- The chain a producer on the rules takes has the certified block (`takeTip_has`). -/
  has : ∀ {l : List β}, ruled l = true → from_ ≤ label slot l → cert <:+ l
  heard : ∀ {l l' : List β}, ruled l = true → ruled l' = true → from_ ≤ label slot l → cert <:+ l' →
    from_ ≤ label slot l' → label slot l' + delay ≤ label slot l → l'.length < l.length

variable {slot} {W : Wins} {delay upto : Nat}

theorem label_append {l : List β} (c : List β) (h : l ≠ []) : label slot (l ++ c) = label slot l := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => rfl

/-- The blocks of a chain above `cert` are later than its last. -/
theorem above_of_later {chain : List β → Prop} (tail : ∀ {b : β} {l : List β}, chain (b :: l) → chain l)
    (later : ∀ {b : β} {l : List β}, chain (b :: l) → label slot l < slot b) (cert : List β) :
    ∀ {l : List β} {b : β}, chain (b :: l ++ cert) → label slot cert < slot b
  | [], _, h => later h
  | _ :: _, _, h => Nat.lt_trans (above_of_later tail later cert (tail h)) (later h)

/-- **The blocks after a certified one are a tree of chains as from the genesis block**: a chain is the blocks that
follow `cert`, and a block is on the rules when its producer is and it is of slot `from_` or later. -/
def CertRun.tree (R : CertRun slot W delay upto) : Tree slot (W.after (label slot R.cert) R.from_) delay upto where
  chain l := R.chain (l ++ R.cert)
  ruled l := R.ruled (l ++ R.cert) && !l.isEmpty && decide (R.from_ ≤ label slot l)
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
  heard {l l'} h h' d := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at h h'
    have := R.heard h.1.1 h'.1.1 (by rw [label_append R.cert h.1.2]; exact h.2) (List.suffix_append _ _)
      (by rw [label_append R.cert h'.1.2]; exact h'.2)
      (by rw [label_append R.cert h.1.2, label_append R.cert h'.1.2]; exact d)
    simpa using this

/-- **A run without a certificate is the case of the genesis block**, and a run of `Execution` in which the chains of
the producers on the rules have a block from some slot on is a run with that block certified. -/
def CertRun.ofTree (T : Tree slot W delay upto) (cert : List β) (from_ : Nat) (hc : T.chain cert)
    (hb : label slot cert < from_) (has : ∀ {l : List β}, T.ruled l = true → from_ ≤ label slot l → cert <:+ l) :
    CertRun slot W delay upto where
  chain := T.chain
  ruled := T.ruled
  delay_pos := T.delay_pos
  tail := T.tail
  later := T.later
  ruled_chain := T.ruled_chain
  ruled_before := T.ruled_before
  on_rules := T.on_rules
  off_rules := T.off_rules
  one := T.one
  made := T.made
  cert := cert
  from_ := from_
  cert_chain := hc
  cert_before := hb
  has := has
  heard r r' _ _ _ d := T.heard r r' d

/-- Every run of `Execution` is one, with nothing certified but the genesis block. -/
def CertRun.genesis (T : Tree slot W delay upto) : CertRun slot W delay upto :=
  CertRun.ofTree T [] 1 T.root (Nat.lt_succ_self 0) fun _ _ => List.nil_suffix

/-- **Common prefix after a certificate.** Two chains that parties on the rules hold after it have the same blocks up
to any pivot `delay` old, of the slots from `from_` on, counted from the block's. No further certificate is asked
for. -/
theorem after_certificate_common_prefix (R : CertRun slot W delay upto) {s n₁ n₂ : Nat} {t₁ t₂ : List β}
    (p : Pivot (W.after (label slot R.cert) R.from_) delay s) (v₁ : R.tree.Viable n₁ t₁) (v₂ : R.tree.Viable n₂ t₂) (h₁ : s + delay ≤ n₁)
    (h₂ : s + delay ≤ n₂) (u₁ : n₁ ≤ upto) (u₂ : n₂ ≤ upto) :
    t₁.filter (fun x => decide (slot x ≤ s)) = t₂.filter (fun x => decide (slot x ≤ s)) :=
  R.tree.common_prefix p v₁ v₂ h₁ h₂ u₁ u₂

/-- **Chain growth after a certificate**: between two pivots a chain that a party on the rules holds has a block for
every slot that a producer on the rules won alone, with nobody else on the rules near. -/
theorem after_certificate_growth (R : CertRun slot W delay upto) {s₁ s₂ now : Nat} {t : List β}
    (p₁ : Pivot (W.after (label slot R.cert) R.from_) delay s₁) (p₂ : Pivot (W.after (label slot R.cert) R.from_) delay s₂) (lt : s₁ < s₂)
    (v : R.tree.Viable now t) (h : s₂ + delay ≤ now) (u : now ≤ upto) :
    slotsIn (isolated delay (W.after (label slot R.cert) R.from_).hon) (s₁ + delay) (s₂ + 1) ≤ inSpan slot (s₁ + 1) (s₂ + 1) t :=
  R.tree.growth p₁ p₂ lt v h u

/-- **Chain quality after a certificate**: of a chain that a party on the rules holds, the blocks on the rules between
two pivots and the slots won off the rules there are at least the slots a producer on the rules won alone. -/
theorem after_certificate_quality (R : CertRun slot W delay upto) {s₁ s₂ now : Nat} {t : List β}
    (p₁ : Pivot (W.after (label slot R.cert) R.from_) delay s₁) (p₂ : Pivot (W.after (label slot R.cert) R.from_) delay s₂) (lt : s₁ < s₂)
    (v : R.tree.Viable now t) (h : s₂ + delay ≤ now) (u : now ≤ upto) :
    slotsIn (isolated delay (W.after (label slot R.cert) R.from_).hon) (s₁ + delay) (s₂ + 1) ≤
      R.tree.ruledIn (s₁ + 1) (s₂ + 1) t + slotsIn (W.after (label slot R.cert) R.from_).off (s₁ + 1) (s₂ + 1) :=
  R.tree.quality p₁ p₂ lt v h u

end Growth

#assert_std_axioms weight_behind quorum_of_seats_is_of_stakers Table.quorums_share_without seat_quorum_is_stake_quorum stake_reaches_seats
  third_of_stake_third_of_seats one_lock signers_agree locked_takes_the_number tooth_signing_a_vote_convicts ruled_never_convicted
  final_checked after_certificate_quality tooth_slots_before_the_block
  conflict_convicts final_comparable certified_blocks_agree conflicting_blocks_convict
  tooth_two_signatures_two_chains tooth_a_chain_on_the_rules CertRun.ofTree certified_stays certified_on_canonical_tip Digest.names_one CertRun.tree after_certificate_common_prefix
  after_certificate_growth

end PanZk.Zkvm.Samasika.Finality
