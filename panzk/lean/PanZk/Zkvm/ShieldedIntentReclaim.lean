-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedPublicLiquidity

/-!
# An intent that is not filled costs its owner nothing

An intent is a proof its owner hands to whoever clears: that a note of the account becomes an intent note and change. The note itself stays
where it is until a swap's leg spends it, and the intent note is made and used up in that one leg. So an owner whose intent is ignored, passed
over, or late needs nobody: the note is spendable as it was. A *renewal* (`Op::Renew`) spends it into new notes of the same account and moves
nothing out. Whichever of the two the ledger takes first, the other is refused by the note's nullifier.

* `renewal_is_an_act`: the proof of a renewal is a leg of the notes' ledger that adds up.
* `unfilled_intent_unilateral_reclaim_live`: while no leg has taken the note's nullifier and its root is kept, the ledger takes the renewal. The
  account's unspent notes are then worth what they were. And no swap with the intent is taken after it, whatever comes between.
* `filled_intent_is_not_reclaimed`: after a swap took the intent, no leg that spends the note again is taken.
* `late_intent_is_not_filled`: past its last slot an intent is in no swap a receiver takes, but by a second preimage of what it was bound to.
* `tooth_forgotten_nullifier`: a receiver that forgets the nullifier of a filled intent takes the renewal as well.

The reclaim asks for no word of whoever clears. It does ask that the ledger still takes legs at all; what an owner does when it does not is
the vault's wind-out. That a witness exists for the renewal of a note one owns is the prover's (`Spending::prove`), which its tests run.
-/

namespace PanZk.Zkvm.ShieldedIntentReclaim

open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (pool5SpendCircuit)
open PanZk.Zkvm.SolanaSquared (Asset)
open PanZk.Zkvm.ShieldedPublicLiquidity

set_option autoImplicit false

variable {d : Nat} {scope : List Word}

/-- The leg a renewal is: what a spend consumes and makes, and nothing moves. -/
def renewal (o : SpendOpen d scope) : Act d scope := ⟨[o.in₀, o.in₁], [o.intent, o.keep₀, o.keep₁], fun _ => 0, fun _ => 0⟩

/-- **A renewal's proof is a leg that adds up.** Its public words are those of a spend of a swap, bound to something else. -/
theorem renewal_is_an_act (hd : 2 * d < 64) {binding : List Word} {x : SpendPub} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (x.words scope binding) w) : ∃ o : SpendOpen d scope, SpendOpen.Of x o ∧ (renewal o).Even ∧
      (renewal o).outs.map Note.cm = [x.intent, x.keep₀, x.keep₁] ∧ ∀ Q : Asked, o.Hashed Q → (renewal o).Hashed Q := by
  obtain ⟨o, h⟩ := spend_opens hd hx hs hb sat
  obtain ⟨a₀, a₁, k₀, k₁⟩ := h.assets
  have v := h.value
  refine ⟨o, h, fun a => ?_, ?_, fun Q q => ⟨fun y m => ?_, fun n m => ?_⟩⟩
  · simp only [renewal, taken, total, a₀, a₁, k₀, k₁]; split <;> omega
  · simp only [renewal, List.map_cons, List.map_nil, h.cms.1, h.cms.2.1, h.cms.2.2]
  · simp only [renewal, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact q.in₀
    · exact q.in₁
  · simp only [renewal, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact ⟨h.shaped.1, q.intent⟩
    · exact ⟨h.shaped.2.1, q.keep₀⟩
    · exact ⟨h.shaped.2.2, q.keep₁⟩

/-! ## Nullifiers stay -/

theorem spendAll_spent : ∀ (l : List (Input d scope)) {L M : Notes}, L.spendAll l = some M → (∀ n ∈ L.spent, n ∈ M.spent) ∧ (∀ x ∈ l, x.nf ∈ M.spent) ∧
    ∀ x ∈ l, x.nf ∉ L.spent
  | [], L, M, h => by obtain rfl := Option.some.inj h; exact ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | y :: l, L, M, h => by
    simp only [Notes.spendAll] at h
    split at h
    · rename_i c
      obtain ⟨h₁, h₂, h₃⟩ := spendAll_spent l h
      have up : ∀ n ∈ L.spent, n ∈ (L.spend y).spent := fun n m => List.mem_cons_of_mem _ m
      refine ⟨fun n m => h₁ n (up n m), fun x m => ?_, fun x m => ?_⟩ <;> rcases List.mem_cons.1 m with rfl | m
      · exact h₁ _ List.mem_cons_self
      · exact h₂ x m
      · exact c.2
      · exact fun e => h₃ x m (up _ e)
    · cases h

theorem act_spent {L M : Notes} {t : Act d scope} (h : L.act t = some M) : (∀ n ∈ L.spent, n ∈ M.spent) ∧ (∀ x ∈ t.ins, x.nf ∈ M.spent) ∧
    ∀ x ∈ t.ins, x.nf ∉ L.spent := by
  simp only [Notes.act, Option.map_eq_some_iff] at h
  obtain ⟨A, hA, rfl⟩ := h
  have := spendAll_spent t.ins hA
  exact this

theorem acts_spent : ∀ (ts : List (Act d scope)) {L M : Notes} {port port' : List Word → Int}, L.acts port ts = some (M, port') →
    ∀ n ∈ L.spent, n ∈ M.spent
  | [], _, _, _, _, h => by
    simp only [Notes.acts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; exact fun _ h => h
  | t :: ts, _, _, _, _, h => by
    simp only [Notes.acts, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, h⟩ := h
    exact fun n m => acts_spent ts h n ((act_spent hA).1 n m)

/-- A leg that spends what was spent is refused. -/
theorem act_refused {L : Notes} {t : Act d scope} {x : Input d scope} (hx : x ∈ t.ins) (old : x.nf ∈ L.spent) : L.act t = none := by
  cases h : L.act t with
  | none => rfl
  | some M => exact absurd old ((act_spent h).2.2 x hx)

/-! ## Either, and not both -/

/-- **Whoever has an intent that was not filled takes the note back, alone.** `o` opens the owner's renewal: it spends the intent's note (`in₀`) and
an input of nothing. Of the ledger it asks that it keeps their root and has neither nullifier. Then the ledger takes the renewal; what
is unspent is worth what it was, or something hashed is broken; and after any legs `ts` more, a swap `t` with the intent, or any other leg that spends the
same note, is refused. -/
theorem unfilled_intent_unilateral_reclaim_live {Q : Asked} {L : Notes} (g : Good Q d scope L) {o : SpendOpen d scope} (even : (renewal o).Even)
    (hq : (renewal o).Hashed Q) (known : o.in₀.anchor ∈ L.anchors ∧ o.in₁.anchor ∈ L.anchors) (unfilled : o.in₀.nf ∉ L.spent)
    (fresh : o.in₁.nf ∉ L.spent) (apart : o.in₁.nf ≠ o.in₀.nf) :
    ∃ M, L.act (renewal o) = some M ∧
      ((∀ a, M.live a = L.live a) ∨ ∃ x ∈ (renewal o).ins, Break Q d L.made x) ∧
      ∀ (ts : List (Act d scope)) {port port' : List Word → Int} {N : Notes}, M.acts port ts = some (N, port') →
        ∀ (t : Act d scope) (x : Input d scope), x ∈ t.ins → x.nf = o.in₀.nf → N.act t = none := by
  have takes : (L.act (renewal o)).isSome = true := by
    have f : o.in₁.nf ∉ (L.spend o.in₀).spent := fun h => (List.mem_cons.1 h).elim apart fresh
    have k : o.in₁.anchor ∈ (L.spend o.in₀).anchors := known.2
    simp only [Notes.act, renewal, Notes.spendAll, known.1, unfilled, k, f, not_false_eq_true, and_self, ite_true, Option.map_some, Option.isSome_some]
  obtain ⟨M, h⟩ := Option.isSome_iff_exists.1 takes
  refine ⟨M, h, ?_, fun ts _ _ N hN t x hx e => ?_⟩
  · rcases act_ok g hq h with ⟨_, v⟩ | b
    · refine .inl fun a => ?_
      have := v a
      have e := even a
      simp only [renewal] at this e; omega
    · exact .inr b
  · exact act_refused hx (e ▸ acts_spent ts hN _ ((act_spent h).2.1 o.in₀ List.mem_cons_self))

/-- **What was filled is not reclaimed**: after a swap that took the intent, and any legs more, the renewal is refused. -/
theorem filled_intent_is_not_reclaimed {L M N : Notes} {t : Act d scope} (swap : L.act t = some M) {o : SpendOpen d scope} {x : Input d scope}
    (hx : x ∈ t.ins) (same : o.in₀.nf = x.nf) {ts : List (Act d scope)} {port port' : List Word → Int} (more : M.acts port ts = some (N, port')) :
    N.act (renewal o) = none :=
  act_refused (x := o.in₀) List.mem_cons_self (same ▸ acts_spent ts more _ ((act_spent swap).2.1 x hx))

/-- **A late intent is in no swap.** Its owner proved the spend `mine` for swaps up to the slot `last`. A swap taken after it that shows the very
statement the owner proved has two slots that `bind` takes to one binding. -/
theorem late_intent_is_not_filled {n : Nat} {token : Asset} {bind : Nat → List Word} {slot last : Nat} {s : SwapPub}
    (h : Shown d n token scope bind slot s) (late : last < slot) {mine x : SpendPub} (sm : mine.Shaped) (hx : x ∈ s.spends)
    (same : x.words scope (bind x.untilSlot) = mine.words scope (bind last)) : x.untilSlot ≠ last ∧ bind x.untilSlot = bind last := by
  refine ⟨fun e => by have := h.inTime x hx; omega, ?_⟩
  have sx := h.shaped.1 x hx
  simp only [SpendPub.words] at same
  refine (List.append_inj same ?_).2
  simp only [List.length_append, sx.anchor, sx.nf₀, sx.nf₁, sx.intent, sx.keep₀, sx.keep₁, sm.anchor, sm.nf₀, sm.nf₁, sm.intent, sm.keep₀, sm.keep₁]

/-- **The nullifier is what keeps the two apart.** A receiver that took a swap of the one intent and forgot its nullifiers takes the renewal as well. -/
#tooth tooth_forgotten_nullifier : ∀ {L M : Notes} {o : SpendOpen d scope} {outs : List Note} {moved : List Word → Int} {rest : List Word → Nat},
    L.act ⟨[o.in₀, o.in₁], outs, moved, rest⟩ = some M → M.act (renewal o) = none ∧
      (o.in₀.anchor ∈ L.anchors → o.in₁.anchor ∈ L.anchors → o.in₁.nf ≠ o.in₀.nf → ({ M with spent := L.spent }.act (renewal o)).isSome = true) := by
  intro L M o outs moved rest h
  refine ⟨act_refused (x := o.in₀) List.mem_cons_self ((act_spent h).2.1 o.in₀ List.mem_cons_self), fun h₀ h₁ apart => ?_⟩
  have f₀ := (act_spent h).2.2 o.in₀ List.mem_cons_self
  have f₁ := (act_spent h).2.2 o.in₁ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keeps : ∀ a ∈ L.anchors, a ∈ M.anchors := by
    simp only [Notes.act, Notes.spendAll] at h
    split at h
    · split at h
      · simp only [Option.map_some, Option.some.injEq] at h
        subst h; exact fun a m => List.mem_cons_of_mem _ m
      · cases h
    · cases h
  have f : o.in₁.nf ∉ (Notes.spend { M with spent := L.spent } o.in₀).spent := fun h => (List.mem_cons.1 h).elim apart f₁
  have k : o.in₁.anchor ∈ (Notes.spend { M with spent := L.spent } o.in₀).anchors := keeps _ h₁
  simp only [Notes.act, renewal, Notes.spendAll, keeps _ h₀, f₀, k, f, not_false_eq_true, and_self, ite_true, Option.map_some, Option.isSome_some]

#assert_std_axioms renewal_is_an_act unfilled_intent_unilateral_reclaim_live filled_intent_is_not_reclaimed late_intent_is_not_filled
  tooth_forgotten_nullifier

end PanZk.Zkvm.ShieldedIntentReclaim
