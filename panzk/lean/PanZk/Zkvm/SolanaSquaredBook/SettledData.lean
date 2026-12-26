-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.FocilInclusionList

/-!
# Who has the data of a settled batch

A custody vault settles on a proof whose program read its committee's word (`Approved`). That word names the root of what the batch publishes (`settleOf`), so it says of the data what it says of the
roots: every seat that signed, signed this one.

* `settleOf_inj`, `word_inj`: one signed digest is of one settlement, one data root and one number, unless the blocks hashed are `Broken`.
* `Committee`: seats with a key and a stake each; the vault's 32 bytes are the key of several of their places (`quorum_seat::Quorum::by_stake`), of which more than two thirds sign.
* `a_word_is_two_thirds`: a word under that key has signatures of seats with more than two thirds of the stake.
* `settled_data_is_held`: **of a settled batch, honest seats with more than a third of all the stake each hold a body with the signed root, which takes the ledger from the root before to the root
  after.** Each holds all of it, so any one of them serves the batch alone. What is asked of an honest seat is what `Seat::certify` does: it signs a settlement that it made itself, from the body that it
  has (`Keeps`).
* `served_body_is_the_batch`: whoever takes a body from anybody and finds the signed root over it has the body that those seats hold, or two bodies with one root.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.FocilInclusionList (weigh quorumStake totalStake weigh_not)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## One digest, one settlement -/

theorem settleOf_inj {s s' : Settled} {d d' : Dg} {n n' : Word} (e : settleOf s d n = settleOf s' d' n') :
    s.pre = s'.pre ∧ s.post = s'.post ∧ s.rotation = s'.rotation ∧ s.exits = s'.exits ∧ s.inbox = s'.inbox ∧ d = d' ∧ n = n' := by
  simp only [settleOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
  obtain ⟨a, b, c, x, _, i, f, m⟩ := e
  exact ⟨a, b, c, x, i, f, m⟩

/-- What is signed of the settlement `s` with the data root `d`, by the one-time keys number `n`. -/
def settleWord (H : Comp) (inst : Dg) (s : Settled) (d : Dg) (n : Word) : Dg := chain H (sealOf (chain H (settleOf s d n)) inst)

/-- Its blocks were asked. -/
def WordIn (H : Comp) (Q : Asked) (inst : Dg) (s : Settled) (d : Dg) (n : Word) : Prop :=
  ChainIn H Q Dg.zero (settleOf s d n) ∧ ChainIn H Q Dg.zero (sealOf (chain H (settleOf s d n)) inst)

theorem word_inj (nb : ¬ Broken H Q) {inst inst' : Dg} {s s' : Settled} {d d' : Dg} {n n' : Word} (h : WordIn H Q inst s d n) (h' : WordIn H Q inst' s' d' n')
    (e : settleWord H inst s d n = settleWord H inst' s' d' n') : inst = inst' ∧ settleOf s d n = settleOf s' d' n' := by
  have o := chain_eq nb h.2 h'.2 e
  simp only [sealOf, List.cons.injEq, and_true] at o
  exact ⟨o.2, chain_eq nb h.1 h'.1 o.1⟩

/-! ## Places -/

/-- `n` seats, each with its key and what it has at stake. -/
structure Committee (n : Nat) where
  key : Fin n → Dg
  stake : Fin n → Nat

/-- The places of the seats `l`: each seat's key as often as it has stake. -/
def Committee.placesOf {n : Nat} (c : Committee n) (l : List (Fin n)) : List Dg := l.flatMap fun v => List.replicate (c.stake v) (c.key v)

def Committee.places {n : Nat} (c : Committee n) : List Dg := c.placesOf (List.finRange n)

/-- There is a good signature of `m` under the seat's key. -/
def Committee.Signed {n : Nat} (H : Comp) (Q : Asked) (c : Committee n) (i : Nat) (m : Dg) (v : Fin n) : Prop := ∃ s path, SigOk H Q (c.key v) i m s path

open Classical in
/-- Of the places `ks`, as many have a signature as were counted. -/
theorem Members.counted {i : Nat} {m : Dg} {ks : List Dg} {k : Nat} (h : Members H Q i m ks k) :
    k ≤ (ks.filter fun x => decide (∃ s path, SigOk H Q x i m s path)).length := by
  induction h with
  | none => exact Nat.zero_le _
  | signs x ks c s path ok _ ih =>
    rw [List.filter_cons_of_pos (by exact decide_eq_true ⟨s, path, ok⟩), List.length_cons]
    omega
  | skips x ks c _ ih =>
    refine Nat.le_trans ih ?_
    exact ((List.sublist_cons_self x ks).filter _).length_le

theorem filter_replicate_length {α : Type} (p : α → Bool) (n : Nat) (x : α) : ((List.replicate n x).filter p).length = if p x then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.filter_cons]
    cases h : p x <;> simp_all

theorem Committee.counted_stake {n : Nat} (c : Committee n) (p : Dg → Bool) :
    ∀ l : List (Fin n), ((c.placesOf l).filter p).length = weigh c.stake (fun v => p (c.key v)) l
  | [] => rfl
  | v :: l => by
    have ih := c.counted_stake p l
    simp only [Committee.placesOf] at ih
    simp only [Committee.placesOf, List.flatMap_cons, List.filter_append, List.length_append, filter_replicate_length, ih, weigh]

/-! ## A word is more than two thirds -/

/-- A block whose digest is one of the three that only chance gives (`several_is_not_one`). -/
def OddBlock (H : Comp) (Q : Asked) (t : Word) (i : Nat) : Prop := ∃ a b, Q a b ∧ (H a b = tailBlock ∨ H a b = quorumHead t ∨ H a b = genOf i)

theorem comb_of_quorum (nb : ¬ Broken H Q) {t t' : Word} {ks ks' : List Dg} (h : QuorumIn H Q t ks) (h' : QuorumIn H Q t' ks') (e : quorumKey H t ks = quorumKey H t' ks') :
    (t = t' ∧ ks = ks') ∨ ∃ a b, Q a b ∧ (H a b = quorumHead t' ∨ H a b = quorumHead t) := by
  rcases comb_inj nb _ (Nat.le_refl _) h h' e with ⟨z, l⟩ | ⟨a, b, q, o⟩
  · exact .inl ⟨congrArg Dg.b z, List.append_cancel_right l⟩
  · exact .inr ⟨a, b, q, o.symm⟩

open Classical in
/-- **A word under the committee's key is of more than two thirds of its stake.** `t` of the places sign (`Quorum::by_stake`: two thirds of them, and one). -/
theorem a_word_is_two_thirds (nb : ¬ Broken H Q) {n : Nat} (c : Committee n) {t : Word} (enough : 2 * totalStake c.stake < 3 * t.toNat) (hq : QuorumIn H Q t c.places)
    {i : Nat} {m : Dg} (says : Says H Q (quorumKey H t c.places) i m) :
    (∃ t', OddBlock H Q t' i ∨ OddBlock H Q t i) ∨ 2 * totalStake c.stake < 3 * quorumStake c.stake fun v => decide (c.Signed H Q i m v) := by
  cases says with
  | one s path ok => exact .inl ⟨t, .inr (several_is_not_one nb hq ok)⟩
  | several t' ks asks key hashed signed =>
    rcases comb_of_quorum nb hq hashed key with ⟨rfl, rfl⟩ | ⟨a, b, q, o | o⟩
    · have k := signed.counted
      rw [Committee.places, c.counted_stake] at k
      have k : t.toNat ≤ quorumStake c.stake fun v => decide (c.Signed H Q i m v) := k
      exact .inr (by omega)
    · exact .inl ⟨t', .inl ⟨a, b, q, .inr (.inl o)⟩⟩
    · exact .inl ⟨t', .inr ⟨a, b, q, .inr (.inl o)⟩⟩

/-! ## Who holds the data -/

/-- **What an honest seat keeps to**, in the instance `inst`. A signature under its key is its own, and it signs a settlement that it made itself: from a body that it holds, whose root is the one it signs,
and which takes the ledger under the root before to the one under the root after. -/
def Keeps {n : Nat} {B : Type} (H : Comp) (Q : Asked) (c : Committee n) (rootOf : B → Dg) (runs : Dg → B → Option Dg) (holds : Fin n → B → Prop) (inst : Dg) (v : Fin n) : Prop :=
  ∀ i m, c.Signed H Q i m v → ∃ (s : Settled) (d : Dg) (k : Word) (b : B),
    m = settleWord H inst s d k ∧ WordIn H Q inst s d k ∧ holds v b ∧ rootOf b = d ∧ runs s.pre b = some s.post

theorem weigh_and {n : Nat} (stake : Fin n → Nat) (S W : Fin n → Bool) : ∀ l, weigh stake S l ≤ weigh stake (fun v => S v && !W v) l + weigh stake W l
  | [] => Nat.le_refl 0
  | v :: l => by
    have ih := weigh_and stake S W l
    simp only [weigh]
    by_cases hS : S v = true <;> by_cases hW : W v = true <;> simp [hS, hW] <;> omega

theorem weigh_mono {n : Nat} (stake : Fin n → Nat) {S W : Fin n → Bool} (h : ∀ v, S v = true → W v = true) : ∀ l, weigh stake S l ≤ weigh stake W l
  | [] => Nat.le_refl 0
  | v :: l => by
    have ih := weigh_mono stake h l
    have := h v
    simp only [weigh]
    by_cases hS : S v = true
    · rw [ite_eq_left hS, ite_eq_left (this hS)]; omega
    · rw [ite_eq_right hS]; omega

open Classical in
/-- **The data of a settled batch is held.** The vault's committee is `c`, with less than a third of its stake in `bad`, and the settlement `s` is approved, as it is of every accepted proof with a committee
(`custodyBook_sound`). Then there is one data root `d` that the word names, and honest seats with more than a third of all the stake each hold a body with that root, which takes the ledger from `s.pre` to
`s.post`. Or the blocks hashed are `Broken`, or one of them has a digest that only chance gives. -/
theorem settled_data_is_held (nb : ¬ Broken H Q) {n : Nat} {B : Type} (c : Committee n) {t : Word} (enough : 2 * totalStake c.stake < 3 * t.toNat)
    (hq : QuorumIn H Q t c.places) {rootOf : B → Dg} {runs : Dg → B → Option Dg} {holds : Fin n → B → Prop} {bad : Fin n → Bool}
    (few : 3 * quorumStake c.stake bad < totalStake c.stake) {inst : Dg} (keeps : ∀ v, bad v = false → Keeps H Q c rootOf runs holds inst v)
    {s : Settled} (key : s.committee = quorumKey H t c.places) (approved : Approved H Q inst s) :
    (∃ t' i, OddBlock H Q t' i) ∨ ∃ (d : Dg) (k : Word), WordIn H Q inst s d k ∧ Says H Q s.committee k.toNat (settleWord H inst s d k) ∧
      totalStake c.stake < 3 * quorumStake c.stake fun v => !bad v && decide (∃ b, holds v b ∧ rootOf b = d ∧ runs s.pre b = some s.post) := by
  obtain ⟨d, k, _, h₁, h₂, says⟩ := approved
  have word : WordIn H Q inst s d k := ⟨h₁, h₂⟩
  rcases a_word_is_two_thirds nb c enough hq (key ▸ says) with ⟨t', o | o⟩ | two
  · exact .inl ⟨_, _, o⟩
  · exact .inl ⟨_, _, o⟩
  refine .inr ⟨d, k, word, says, ?_⟩
  have split := weigh_and c.stake (fun v => decide (c.Signed H Q k.toNat (settleWord H inst s d k) v)) bad (List.finRange n)
  have more := weigh_mono c.stake (S := fun v => decide (c.Signed H Q k.toNat (settleWord H inst s d k) v) && !bad v)
    (W := fun v => !bad v && decide (∃ b, holds v b ∧ rootOf b = d ∧ runs s.pre b = some s.post)) (fun v hv => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv ⊢
      obtain ⟨signed, good⟩ := hv
      obtain ⟨s', d', k', b, e, w', has, root, run⟩ := keeps v good _ _ signed
      obtain ⟨ep, eq, _, _, _, ed, _⟩ := settleOf_inj (word_inj nb word w' e).2
      exact ⟨good, b, has, root.trans ed.symm, by rw [ep, eq]; exact run⟩) (List.finRange n)
  have two : 2 * totalStake c.stake < 3 * weigh c.stake (fun v => decide (c.Signed H Q k.toNat (settleWord H inst s d k) v)) (List.finRange n) := two
  have few : 3 * weigh c.stake bad (List.finRange n) < totalStake c.stake := few
  show totalStake c.stake < 3 * weigh c.stake (fun v => !bad v && decide (∃ b, holds v b ∧ rootOf b = d ∧ runs s.pre b = some s.post)) (List.finRange n)
  omega

open Classical in
/-- One of them is enough: some honest seat that signed has the whole body. -/
theorem somebody_honest_has_it {n : Nat} {c : Committee n} {bad : Fin n → Bool} {p : Fin n → Prop}
    (h : totalStake c.stake < 3 * quorumStake c.stake fun v => !bad v && decide (p v)) : ∃ v, bad v = false ∧ p v := by
  apply Classical.byContradiction
  intro no
  have none_ : ∀ l, weigh c.stake (fun v => !bad v && decide (p v)) l = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
      have : (!bad v && decide (p v)) = false := by
        cases hb : bad v with
        | true => rfl
        | false => simpa using fun hp => no ⟨v, hb, hp⟩
      simp only [weigh, this, ih]
      rfl
  simp only [quorumStake, none_] at h
  omega

/-- **A body that is served is the batch's.** Whoever takes `b` from anybody and finds the signed root over it has what an honest seat that signed holds, or `b` and that are two bodies with one root. -/
theorem served_body_is_the_batch {B : Type} {rootOf : B → Dg} {runs : Dg → B → Option Dg} {pre post d : Dg} {b held : B} (root : rootOf held = d) (run : runs pre held = some post)
    (served : rootOf b = d) : (b = held ∧ runs pre b = some post) ∨ (b ≠ held ∧ rootOf b = rootOf held) := by
  by_cases e : b = held
  · exact .inl ⟨e, e ▸ run⟩
  · exact .inr ⟨e, served.trans root.symm⟩

#assert_std_axioms settleOf_inj word_inj Members.counted a_word_is_two_thirds settled_data_is_held somebody_honest_has_it served_body_is_the_batch

end PanZk.Zkvm.SolanaSquared.Book
