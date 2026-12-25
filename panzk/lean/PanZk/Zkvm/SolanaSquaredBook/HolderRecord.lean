-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Holder
import PanZk.Zkvm.SignsOnce

/-!
# A wallet that writes down what it signs signs one message with each one-time key

`Holder.one_message_a_key` is of a holder that keeps to `Signs`: every signature is for a later nonce than all before it in that
instance, or is of a message signed before. A wallet that signs an update again with another key of its choice, because the
first was taken by somebody, signs for a nonce that is not later than all before it, and does not keep to that. What the
theorem uses of the rule is less: one message a nonce in each instance.

That is what a wallet has which writes down what it signs before the signature leaves (`SignsOnce.write`, with instance and
nonce for the place; `wallet.ts` `#keepUses`, `holder.rs` `Signed::keep`), in whatever order it is asked, wherever its machine
stops, and through any number of tries (`record_keeper_signs_once`). So such a wallet signs one message with each one-time key,
or the blocks hashed for its keys are broken, or it has one tree of keys in two instances (`one_message_a_key_of_the_record`).
What it takes of the wallet's disk is that no older record is put back (`SignsOnce.Kept`).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SignsOnce

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

deriving instance DecidableEq for Signed

/-- Where a holder's signature is: an instance, and a nonce of its account there. -/
def Signed.place (x : Signed) : Dg × Nat := (x.inst, x.nonce)

/-- **What left a wallet that writes before it signs is one message a nonce in each instance.** `r` is the record it began
with, `es` all that happened to it since. -/
theorem record_keeper_signs_once {r : Record (Dg × Nat) Signed} {es : List (Ev (Dg × Nat) Signed)} (o : SignsOnce.One r) (k : SignsOnce.Kept es) :
    ∀ x ∈ (run Signed.place r es).2, ∀ y ∈ (run Signed.place r es).2, x.inst = y.inst → x.nonce = y.nonce → x = y :=
  fun _ mx _ my ei en => signs_once Signed.place o k mx my (Prod.ext ei en)

/-- **One message a one-time key, of such a wallet.** No rule is assumed of it. -/
theorem one_message_a_key_of_the_record {ends : Dg → Nat → Nat → List Dg} {r : Record (Dg × Nat) Signed} {es : List (Ev (Dg × Nat) Signed)}
    (o : SignsOnce.One r) (k : SignsOnce.Kept es) (full : ∀ i g j, (ends i g j).length = sigChains) (small : ∀ x ∈ (run Signed.place r es).2, x.nonce < 2 ^ 64)
    {x y : Signed} (mx : x ∈ (run Signed.place r es).2) (my : y ∈ (run Signed.place r es).2) (same : x.oneTime (heldKey H ends) = y.oneTime (heldKey H ends)) :
    x.msg = y.msg ∨ Broken H (fun a b => (a, b) ∈ keysAsked H ends (run Signed.place r es).2) ∨
      (x.inst ≠ y.inst ∧ x.nonce = y.nonce ∧ ∀ j, j < 2 ^ keyDepth → ends x.inst (x.nonce / 2 ^ keyDepth) j = ends y.inst (x.nonce / 2 ^ keyDepth) j) :=
  one_message_a_key_once (record_keeper_signs_once o k) (fun z m => ⟨small z m, keys_were_made full _ z m⟩) mx my same

/-- A wallet that signs a second try with an earlier nonce than its first is no `Signs`, and is one message a nonce all the same. -/
example (i a b : Dg) : ¬ Signs [⟨i, 3, b⟩, ⟨i, 7, a⟩] ∨ a = b := by
  by_cases e : a = b
  · exact .inr e
  · refine .inl fun h => ?_
    cases h with
    | next _ _ later => exact absurd (later ⟨i, 7, a⟩ (List.mem_singleton_self _) rfl) (by show ¬ (7 < 3); omega)
    | again _ old =>
      have : (⟨i, 3, b⟩ : Signed) = ⟨i, 7, a⟩ := List.mem_singleton.1 old
      exact absurd (congrArg Signed.nonce this) (by show ¬ (3 = 7); omega)

end PanZk.Zkvm.SolanaSquared.Book
