-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.ShieldedFrozenExit

/-!
# A frozen vault pays every note

`WindOut.Moves.note` pays what a spend moves out of a shielded account when a check of the spend has finished, and asks that the account's record still has the
lamports. `ShieldedFrozenExit` says what such spends do to the notes behind the account. Here the two meet: the lamports are there for every owner, whoever left before.

* `SpendSeen`: what a finished check of a note's exit is of: a spend whose trace opens, under a root that the account's settled notes keep, with the nullifiers the vault is
  shown, which those notes do not have. It is the soundness of the spend's proof and of the vault's reading of the account's state, taken as given here, as that of every
  proof the vault checks is.
* `a_frozen_vault_pays_every_note`: in a frozen vault, of an account whose notes its lamports covered when the last batch settled and out of which only its notes'
  exits were paid since (`paid`; a proved leg of the account's key is refused once a note has left, `Moves.leave`'s `unshown`), the vault pays every exit a check
  finished of, with nullifiers it has not been shown. And the same holds after it: what the vault keeps then is behind the notes' ledger again (`Behind`), so the next owner
  is paid as well. At the freeze nothing has left and the settled notes are behind an empty hand (`behind_at_freeze`).

Otherwise two blocks that a spend's trace hashed collide.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Pool.NoteLedger (Notes Break)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)
open PanZk.Zkvm.ShieldedFrozenExit (ExitOpen Behind the_port_refuses_no_exit takes_behind takes_some)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg} {d : Nat} {scope : List Word} {P : PanZk.Pool.NoteLedger.Asked}

theorem Dg.words_inj {a b : Dg} (h : a.words = b.words) : a = b := by
  cases a; cases b
  simp only [Dg.words, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The opening for a single payment. Its amount is a natural number
that must agree exactly with the public word of the spend. -/
def PaymentOpening (P : PanZk.Pool.NoteLedger.Asked) (d : Nat) (scope : List Word)
    (L₀ : Notes) (nf₀ nf₁ : Dg) (n : Nat) : Prop :=
  ∃ (pub : SpendPub) (q : Word) (o : ExitOpen d scope), ExitOpen.Of pub q o ∧ q.toNat = n ∧ o.in₀.Hashed P ∧ o.in₁.Hashed P ∧
      pub.nf₀ = nf₀.words ∧ pub.nf₁ = nf₁.words ∧ pub.anchor ∈ L₀.anchors ∧ pub.nf₀ ∉ L₀.spent ∧ pub.nf₁ ∉ L₀.spent

/-- The word of an amount is that of the amount `2^64` more. -/
theorem w64_wraps (n : Nat) : w64 (n + 2 ^ 64) = w64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [w64, BitVec.toNat_ofNat]
  omega

/-- What the vault is shown of an exit says the amount by its word alone, so two amounts `2^64` apart are shown as one. -/
theorem noteOut_wraps (H : Comp) (vault k to cm nf₀ nf₁ : Dg) (n : Nat) :
    noteOut H vault k to cm nf₀ nf₁ (n + 2 ^ 64) = noteOut H vault k to cm nf₀ nf₁ n := by
  unfold noteOut
  rw [w64_wraps]

/-- **What a finished check of a note's exit is of**, for the account at `k` under the key `x` whose notes, in the state with the commitment `cm` that the account stands in, are `L₀`: a spend whose
trace opens, under a root those notes keep, with the two nullifiers the vault is shown, which the notes do not have, and that moves out the lamports the vault pays. It is said of the amounts that a word
holds, which are those the check binds (`noteOut_wraps`). -/
def SpendSeen (N : Native M) (H : Comp) (P : PanZk.Pool.NoteLedger.Asked) (d : Nat) (scope : List Word) (vault k x cm : Dg) (L₀ : Notes) : Prop :=
  ∀ to nf₀ nf₁ n, n < 2 ^ 64 → N.proves x (noteOut H vault k to cm nf₀ nf₁ n) = true → PaymentOpening P d scope L₀ nf₀ nf₁ n

/-- **Said of every natural number, it is said of a system that finishes no check.** An opening has the amount in a word, and the check of `n` is the check of `n + 2^64`, which no word is. So the
bound in `SpendSeen` is what lets a system that checks an exit have it. -/
theorem seen_of_every_amount_checks_none {x k cm : Dg} {L₀ : Notes}
    (seen : ∀ to nf₀ nf₁ n, N.proves x (noteOut H vault k to cm nf₀ nf₁ n) = true → PaymentOpening P d scope L₀ nf₀ nf₁ n)
    (to nf₀ nf₁ : Dg) (n : Nat) : N.proves x (noteOut H vault k to cm nf₀ nf₁ n) = false := by
  cases h : N.proves x (noteOut H vault k to cm nf₀ nf₁ n) with
  | false => rfl
  | true =>
    have h' : N.proves x (noteOut H vault k to cm nf₀ nf₁ (n + 2 ^ 64)) = true := by rw [noteOut_wraps]; exact h
    obtain ⟨_, q, _, _, en, _⟩ := seen to nf₀ nf₁ (n + 2 ^ 64) h'
    have lt := q.isLt
    exfalso
    omega

/-- **A frozen vault pays every note.** The account at `k` holds notes that its lamports covered at the last settlement. `F` is what the vault paid out of it since the freeze
and the nullifiers it was shown, with the notes' ledger `L` behind. A check has finished of a spend that moves `n` lamports to `to`, with nullifiers the vault has not been
shown. Then the vault pays them, and what it keeps after is behind the notes again. -/
theorem a_frozen_vault_pays_open_note (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State} (u : Under H Q v s)
    {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) {L₀ L : Notes} {F : PanZk.Zkvm.ShieldedFrozenExit.Left}
    (covered : L₀.live PanZk.Zkvm.ShieldedFrozenExit.lamports ≤ lam (.vk w)) (behind : Behind P d scope L₀ F L)
    (paid : out v.escaped (slot k) = F.paid) (marks : ∀ m ∈ F.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v.shown)
    {now n : Nat} {to nf₀ nf₁ : Dg}
    (opening : PaymentOpening P d scope L₀ nf₀ nf₁ n)
    (shown : N.proves (nar w.vk) (noteOut H vault (nar k) to (stand v.went (slot k) (nar w.commitment)) nf₀ nf₁ n) = true)
    (new : (slot k, nf₀) ∉ v.shown ∧ (slot k, nf₁) ∉ v.shown) (pos : 0 < n) :
    (∃ v' G L', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ Behind P d scope L₀ G L' ∧ out v'.escaped (slot k) = G.paid ∧
        ∀ m ∈ G.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v'.shown) ∨
      ∃ o : ExitOpen d scope, ∃ y ∈ [o.in₀, o.in₁], Break P d L₀.made y := by
  obtain ⟨pub, q, o, of, en, h₀, h₁, e₀, e₁, known, s₀, s₁⟩ := opening
  have m₀ : pub.nf₀ ∉ F.marks := fun hm => by
    obtain ⟨nf, e, sh⟩ := marks _ hm
    obtain rfl : nf = nf₀ := Dg.words_inj (e.trans e₀)
    exact new.1 sh
  have m₁ : pub.nf₁ ∉ F.marks := fun hm => by
    obtain ⟨nf, e, sh⟩ := marks _ hm
    obtain rfl : nf = nf₁ := Dg.words_inj (e.trans e₁)
    exact new.2 sh
  rcases the_port_refuses_no_exit covered behind of h₀ h₁ known ⟨s₀, s₁⟩ ⟨m₀, m₁⟩ with ⟨G, t⟩ | br
  · obtain ⟨rfl, fits⟩ := takes_some t
    rw [en] at fits
    rcases takes_behind behind of h₀ h₁ t with ⟨L', b'⟩ | br
    · obtain ⟨v', mv, f', u', o', sh₀, sh₁⟩ := every_note_can_leave_frozen_vault nb h f u here (now := now) shown new (fun e => of.two (e₀.trans ((congrArg Dg.words e).trans e₁.symm))) pos (by rw [paid]; exact fits)
      refine .inl ⟨v', _, L', mv, f', u', b', by rw [o', paid, en], fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨nf₁, e₁.symm, sh₁⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨nf₀, e₀.symm, sh₀⟩
        · obtain ⟨nf, e, sh⟩ := marks m hm
          exact ⟨nf, e, shown_stays mv _ sh⟩
    · exact .inr ⟨o, br⟩
  · exact .inr ⟨o, br⟩

theorem a_frozen_vault_pays_every_note (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State} (u : Under H Q v s)
    {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) {L₀ L : Notes} {F : PanZk.Zkvm.ShieldedFrozenExit.Left}
    (seen : SpendSeen N H P d scope vault (nar k) (nar w.vk) (stand v.went (slot k) (nar w.commitment)) L₀)
    (covered : L₀.live PanZk.Zkvm.ShieldedFrozenExit.lamports ≤ lam (.vk w)) (behind : Behind P d scope L₀ F L)
    (paid : out v.escaped (slot k) = F.paid) (marks : ∀ m ∈ F.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v.shown)
    {now n : Nat} {to nf₀ nf₁ : Dg}
    (shown : N.proves (nar w.vk) (noteOut H vault (nar k) to (stand v.went (slot k) (nar w.commitment)) nf₀ nf₁ n) = true)
    (new : (slot k, nf₀) ∉ v.shown ∧ (slot k, nf₁) ∉ v.shown) (pos : 0 < n) (word : n < 2 ^ 64) :
    (∃ v' G L', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ Behind P d scope L₀ G L' ∧ out v'.escaped (slot k) = G.paid ∧
        ∀ m ∈ G.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v'.shown) ∨
      ∃ o : ExitOpen d scope, ∃ y ∈ [o.in₀, o.in₁], Break P d L₀.made y :=
  a_frozen_vault_pays_open_note nb h f u here covered behind paid marks
    (seen to nf₀ nf₁ n word shown) shown new pos

#assert_std_axioms Dg.words_inj w64_wraps noteOut_wraps seen_of_every_amount_checks_none a_frozen_vault_pays_open_note a_frozen_vault_pays_every_note

end PanZk.Zkvm.SolanaSquared.Book
