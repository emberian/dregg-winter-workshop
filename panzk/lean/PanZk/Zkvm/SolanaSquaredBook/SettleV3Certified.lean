-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettledData
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Sound
import PanZk.Zkvm.Samasika.CertifiedRule
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# A custody settlement that its committee approved is of a certified block, if honest seats sign only those

A proof of the custody book gives `Approved H Q inst s` of a settlement `s` that names a committee (`SettledBy`): the key `s.committee`
signed `settleWord H inst s d k`, which has the settlement's roots, successor, exits and inbox and a data root `d` in it.
That the state `s.post` is one the network certified is nothing the book reads. It is what an honest seat is asked to check before it signs
(`CertifiesSamasika`), and that is a premise here. What is proved is that one honest signer is enough and that there is one, so the premise
about seats becomes a fact about the settlement.

* `Committee.toTable`: a custody committee as a table of `Samasika.Finality`, with the same stake (`toTable_signed`).
* `CertifiesSamasika`: the rule for an honest seat. Whatever is signed under its key is the word of a settlement whose state after is
  that of a block `b` of a certified statement (`net.Final h`, `b ∈ h`), and whose data root is `headerDg b`.
* `custody_approved_is_samasika_certified`, `settledBy_is_samasika_certified`: with at most a third of the committee's stake off that rule,
  an approved settlement has such a block, or a block that was hashed has a digest that only chance gives (`OddBlock`).
* `custody_two_settlements_agree`: the blocks of two approved settlements are on one chain, if the network's stakers keep their rules too.

`net`, `stateOf` and `headerDg` are the caller's. A `Block` has no field for the state it leaves or for its data, so the theorems say as much as
the functions given for them, and `net.Final` as much as the signatures that `net` records. `headerDg` is a function of one chain of blocks:
a settlement of several batches, which signs `spanData` of their roots, is not under this rule.

A settlement that names no committee (`s.committee = Dg.zero`, the force window) has no approval, and nothing here is about it. That the key
of a settlement that names one is `quorumKey` of the committee in question is a premise (`key`).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.FocilInclusionList (weigh quorumStake totalStake)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Table Net Votes Statement SignsAhead certified_blocks_agree signsAhead_ruled)

set_option autoImplicit false

section Bridge

variable {H : Comp} {Q : Asked} {P : Permutation}

/-- `Samasika.Finality.weight` and `FocilInclusionList.weigh` compute the exact same stake sum. -/
theorem finality_weight_eq_weigh {n : Nat} (stake : Fin n → Nat) (S : Fin n → Bool) :
    ∀ l : List (Fin n), Samasika.Finality.weight stake l S = weigh stake S l
  | [] => rfl
  | v :: l => by
    rw [Samasika.Finality.weight_cons, weigh, finality_weight_eq_weigh stake S l]

/-- Embed a custody committee `c : Committee n` as a `Samasika.Finality.Table (Fin n)`. -/
def Committee.toTable {n : Nat} (c : Committee n) : Table (Fin n) where
  voters := List.finRange n
  stake := c.stake
  total := totalStake c.stake
  total_ge := by
    rw [finality_weight_eq_weigh]
    exact Nat.le_refl _
  nodup := List.nodup_finRange n

theorem Committee.toTable_signed {n : Nat} (c : Committee n) (S : Fin n → Bool) :
    c.toTable.signed S = quorumStake c.stake S :=
  finality_weight_eq_weigh c.stake S (List.finRange n)

/-- **What an honest seat keeps to.** Whatever is signed under its key is the word of a settlement, in some instance, whose state after is that of
a block `b` of a statement that the network certified, and whose data root is `headerDg b`. Signatures are those that the blocks `Q` show, whoever
made them, so that nobody else signs under the key is in this too.

The instance is the signature's own. A rule that fixed it could not be asked for every instance: a word is of one instance (`word_inj`), so a seat
that kept to it in two would have signed nothing. -/
def CertifiesSamasika {n : Nat} {ι : Type} (H : Comp) (Q : Asked) (c : Committee n)
    (net : Net ι Block) (stateOf headerDg : List Block → Dg) (v : Fin n) : Prop :=
  ∀ i m, c.Signed H Q i m v → ∃ (inst : Dg) (s : Settled) (d : Dg) (k : Word)
    (h : Statement Block) (b : List Block),
    m = settleWord H inst s d k ∧ WordIn H Q inst s d k ∧
    net.Final h ∧ b ∈ h ∧ headerDg b = d ∧ stateOf b = s.post

open Classical in
/-- **The state after an approved settlement is that of a certified block**, if honest seats sign only for such (`CertifiesSamasika`) and at most a
third of the committee's stake is off that rule. A word under the key has signatures of more than two thirds of the stake
(`a_word_is_two_thirds`), so one of them is of an honest seat, and it signed this settlement and this data root (`word_inj`).
Or a block that was hashed is an `OddBlock`. One honest signer is enough, so two thirds off the rule would do (`Table.TwoThirds`). -/
theorem custody_approved_is_samasika_certified {n : Nat} {ι : Type}
    (nb : ¬ Broken H Q) (c : Committee n) {t : Word}
    (enough : 2 * totalStake c.stake < 3 * t.toNat)
    (hq : QuorumIn H Q t c.places)
    {net : Net ι Block} {stateOf headerDg : List Block → Dg}
    {off : Fin n → Bool} (third : c.toTable.Third off)
    {inst : Dg} (honest : ∀ v, off v = false → CertifiesSamasika H Q c net stateOf headerDg v)
    {s : Settled} (key : s.committee = quorumKey H t c.places)
    (approved : Approved H Q inst s) :
    (∃ t' i, OddBlock H Q t' i) ∨
      ∃ (d : Dg) (k : Word) (h : Statement Block) (b : List Block),
        WordIn H Q inst s d k ∧
        Says H Q s.committee k.toNat (settleWord H inst s d k) ∧
        net.Final h ∧ b ∈ h ∧ headerDg b = d ∧ stateOf b = s.post := by
  obtain ⟨d, k, _, h₁, h₂, says⟩ := approved
  have word : WordIn H Q inst s d k := ⟨h₁, h₂⟩
  rcases a_word_is_two_thirds nb c enough hq (key ▸ says) with ⟨t', o | o⟩ | two
  · exact .inl ⟨_, _, o⟩
  · exact .inl ⟨_, _, o⟩
  have hqT : c.toTable.Quorum (fun v => decide (c.Signed H Q k.toNat (settleWord H inst s d k) v)) := by
    unfold Table.Quorum
    rw [c.toTable_signed]
    exact two
  obtain ⟨v, _, hsig, hoff⟩ := c.toTable.quorum_has third.twoThirds hqT
  obtain ⟨_, s', d', k', h, b, e, w', hfin, hmem, hdg, hst⟩ :=
    honest v hoff k.toNat (settleWord H inst s d k) (of_decide_eq_true hsig)
  obtain ⟨_, eq_settle⟩ := word_inj nb word w' e
  obtain ⟨_, epost, _, _, _, ed, _⟩ := settleOf_inj eq_settle
  exact .inr ⟨d, k, h, b, word, says, hfin, hmem, hdg.trans ed.symm, hst.trans epost.symm⟩

/-- **The same of what a proof of the custody book says** (`custodyBook_sound`), for a settlement that names a committee. The instance is
one of the vault's (`InstOf`). -/
theorem settledBy_is_samasika_certified {n : Nat} {ι : Type}
    (nb : ¬ Broken H Q) (c : Committee n) {t : Word}
    (enough : 2 * totalStake c.stake < 3 * t.toNat)
    (hq : QuorumIn H Q t c.places)
    {net : Net ι Block} {stateOf headerDg : List Block → Dg}
    {off : Fin n → Bool} (third : c.toTable.Third off)
    {pre vault : Dg} {s : Settled}
    (settled : SettledBy H Q P pre vault s)
    (nz : s.committee ≠ Dg.zero)
    (key : s.committee = quorumKey H t c.places)
    (honest : ∀ v, off v = false → CertifiesSamasika H Q c net stateOf headerDg v) :
    (∃ t' i, OddBlock H Q t' i) ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (d : Dg) (k : Word) (h : Statement Block) (b : List Block),
        InstOf P vault inst here ∧ WordIn H Q inst s d k ∧
        Says H Q s.committee k.toNat (settleWord H inst s d k) ∧
        net.Final h ∧ b ∈ h ∧ headerDg b = d ∧ stateOf b = s.post := by
  obtain ⟨inst, here, _, _, _, _, _, _, io, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, approved, _⟩ := settled
  rcases custody_approved_is_samasika_certified nb c enough hq third honest key (approved nz) with
    odd | ⟨d, k, h, b, w, says, hfin, hmem, hdg, hst⟩
  · exact .inl odd
  · exact .inr ⟨inst, here, d, k, h, b, io, w, says, hfin, hmem, hdg, hst⟩

/-- **The blocks of two approved settlements are on one chain**, if at most a third of each table of the network is off its rules, the others
vote and sign by them, and honest seats keep to `CertifiesSamasika`. It does not say which was settled first, nor that the one starts
where the other ended. -/
theorem custody_two_settlements_agree {n : Nat} {ι : Type}
    (nb : ¬ Broken H Q) (c : Committee n) {t : Word}
    (enough : 2 * totalStake c.stake < 3 * t.toNat)
    (hq : QuorumIn H Q t c.places)
    {net : Net ι Block} {netOff : ι → Bool} {votes : Statement Block → Votes ι (List Block)}
    (netThird : ∀ h, (net.table h).Third netOff)
    (netVotes : ∀ h, Samasika.Finality.Follows (net.table h) netOff (votes h))
    (netSigns : SignsAhead net netOff votes)
    {stateOf headerDg : List Block → Dg}
    {off : Fin n → Bool} (third : c.toTable.Third off)
    {inst₁ inst₂ : Dg}
    (honest : ∀ v, off v = false → CertifiesSamasika H Q c net stateOf headerDg v)
    {s₁ s₂ : Settled}
    (key₁ : s₁.committee = quorumKey H t c.places)
    (key₂ : s₂.committee = quorumKey H t c.places)
    (app₁ : Approved H Q inst₁ s₁) (app₂ : Approved H Q inst₂ s₂) :
    (∃ t' i, OddBlock H Q t' i) ∨
      ∃ (d₁ d₂ : Dg) (k₁ k₂ : Word) (h₁ h₂ : Statement Block) (b₁ b₂ : List Block),
        WordIn H Q inst₁ s₁ d₁ k₁ ∧ Says H Q s₁.committee k₁.toNat (settleWord H inst₁ s₁ d₁ k₁) ∧
        net.Final h₁ ∧ b₁ ∈ h₁ ∧ headerDg b₁ = d₁ ∧ stateOf b₁ = s₁.post ∧
        WordIn H Q inst₂ s₂ d₂ k₂ ∧ Says H Q s₂.committee k₂.toNat (settleWord H inst₂ s₂ d₂ k₂) ∧
        net.Final h₂ ∧ b₂ ∈ h₂ ∧ headerDg b₂ = d₂ ∧ stateOf b₂ = s₂.post ∧
        (b₁ <:+ b₂ ∨ b₂ <:+ b₁) := by
  rcases custody_approved_is_samasika_certified nb c enough hq third honest key₁ app₁ with
    odd | ⟨d₁, k₁, h₁, b₁, w₁, says₁, fin₁, mem₁, dg₁, st₁⟩
  · exact .inl odd
  rcases custody_approved_is_samasika_certified nb c enough hq third honest key₂ app₂ with
    odd | ⟨d₂, k₂, h₂, b₂, w₂, says₂, fin₂, mem₂, dg₂, st₂⟩
  · exact .inl odd
  have ruled : ∀ j, netOff j = false → net.Ruled j := fun j hj =>
    signsAhead_ruled netVotes netThird netSigns hj
  exact .inr ⟨d₁, d₂, k₁, k₂, h₁, h₂, b₁, b₂, w₁, says₁, fin₁, mem₁, dg₁, st₁, w₂, says₂, fin₂, mem₂, dg₂, st₂,
    certified_blocks_agree netThird ruled fin₁ fin₂ mem₁ mem₂⟩

/-! ## Controls -/

/-- Where a settlement names no committee, what `SettledBy` says of its approval holds with no approval: here nothing was hashed. So
no theorem draws an approval from `SettledBy` alone. -/
#tooth tooth_custody_zero_committee_has_no_approval :
    ∀ (H : Comp) (inst : Dg) (s : Settled),
      s.committee = Dg.zero →
      (s.committee ≠ Dg.zero → Approved H (fun _ _ => False) inst s) ∧
      ¬ Approved H (fun _ _ => False) inst s := by
  intro H inst s hz
  refine ⟨fun h => absurd hz h, fun ⟨d, nonce, _, h1, _, _⟩ => ?_⟩
  simp only [settleOf, ChainIn] at h1
  exact h1.1

/-- Three of four equal seats off the rules are a quorum by themselves, so a word can have no honest signer. The share off the rules is then above
two thirds; between one third and two there still is one. -/
#tooth tooth_custody_corrupt_seats_are_a_quorum :
    let c : Committee 4 := ⟨fun _ => Dg.zero, fun _ => 1⟩
    let off : Fin 4 → Bool := fun v => decide (v.val < 3)
    ¬ c.toTable.TwoThirds off ∧ c.toTable.Quorum off := by
  decide

/-- One settlement with two data roots has two words. This is of the word alone, and not of who signed. -/
#tooth tooth_custody_word_names_one_data_root :
    ∀ (nb : ¬ Broken H Q) (inst : Dg) (s : Settled) (d₁ d₂ : Dg) (k : Word)
      (w₁ : WordIn H Q inst s d₁ k) (w₂ : WordIn H Q inst s d₂ k),
      d₁ ≠ d₂ → settleWord H inst s d₁ k ≠ settleWord H inst s d₂ k := by
  intro nb inst s d₁ d₂ k w₁ w₂ hne heq
  obtain ⟨_, eq_settle⟩ := word_inj nb w₁ w₂ heq
  exact hne (settleOf_inj eq_settle).2.2.2.2.2.1

end Bridge

#assert_std_axioms finality_weight_eq_weigh Committee.toTable_signed
  custody_approved_is_samasika_certified settledBy_is_samasika_certified
  custody_two_settlements_agree tooth_custody_zero_committee_has_no_approval
  tooth_custody_corrupt_seats_are_a_quorum tooth_custody_word_names_one_data_root

end PanZk.Zkvm.SolanaSquared.Book
