-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Policy.GuardrailTree

/-!
# `Dsig.Policy.GuardrailToken` — the issuer token over the accumulator

`StatefulGuardrail.TokenScheme` leaves a token's verification abstract and assumes of the tokens shown
that a verified one was admitted (`TokenScheme.Unforgeable`). In `dsig-agg` a token is concrete
(`guardrail_envelope::IssuerToken`): a leaf index, an accumulator root with the number of leaves under
it, the notary's signature on that pair, and the commitment's authentication path. `IssuerToken::verify`
checks the path against the root, the index against the count, and the signature.

* `RootToken`, `RootToken.Opens`: the token and what its verification checks beside the signature.
* `rootScheme H depth signed log`: the token scheme these make, the issuer's log being the commitments
  in the order the accumulator took them: `(C, e)` is admitted when `C` is among the first `e`.
* `rootScheme_unforgeable`: the tokens shown are unforgeable in `TokenScheme`'s sense, or two of the node
  inputs that their paths and the accumulator hash collide (`GuardrailTree.tree_extract`).
* `opened_source_in_accumulator`: so the source state of an opened view is a commitment the accumulator
  holds.
* `rootScheme_accepts_honest`: a token the accumulator makes verifies.

What is assumed, and stays so: `hsig`, that a signature shown which verifies on `(root, n)` is on the
accumulator's root when it had `n` leaves. That is the notary's signature scheme (XMSS in `dsig-agg`) being
unforgeable and the notary signing nothing else; neither is modelled here.
-/

namespace Dsig.Policy.StatefulGuardrail

set_option autoImplicit false

open Dsig.BinField

/-- An issuer token: the leaf's index, the root the notary signed with the number of leaves under it,
the signature, and the commitment's authentication path, from the leaf up. -/
structure RootToken (Sig : Type) where
  leaf : Nat
  root : Digest
  leaves : Nat
  sig : Sig
  path : List PathStep

/-- **What a token's verification checks of the commitment `C` at the issuer epoch `e`**, the signature
aside: the path has the accumulator's depth and spells the leaf's index, the leaf is below the signed
count, the count is the epoch, and the path from `C` ends in the signed root. (That digests have four
words is their type in the implementation.) -/
def RootToken.Opens {Sig : Type} (σ : RootToken Sig) (H : Hash) (depth : Nat) (C : Digest) (e : Nat) : Prop :=
  σ.path.length = depth ∧ (∀ s ∈ σ.path, s.2.length = 4) ∧ C.length = 4 ∧
    pathIndex (σ.path.map Prod.fst) = σ.leaf ∧ σ.leaf < σ.leaves ∧ σ.leaves = e ∧
    treeFold H C σ.path = σ.root

/-- **The accumulator's token scheme.** A token verifies for the message of `(C, e)` when it opens `C` at
`e` and the notary's signature on its root and count verifies (`signed`). The issuer's log is `log`, the
commitments in the order admitted: `(C, e)` is admitted when the log had `e` of them and `C` among them. -/
def rootScheme {Sig : Type} (H : Hash) (depth : Nat) (signed : Digest → Nat → Sig → Prop) (log : List Digest) :
    TokenScheme (RootToken Sig) where
  verify m σ := ∃ C e, m = tokenMessage C e ∧ σ.Opens H depth C e ∧ signed σ.root σ.leaves σ.sig
  admitted C e := e ≤ log.length ∧ ∃ i, i < e ∧ log[i]? = some C

/-- What a shown token and the accumulator it was signed for hash: the token's path from the message's
commitment, and the accumulator over the first `leaves` commitments. -/
def tokenInputs {Sig : Type} (H : Hash) (depth : Nat) (log : List Digest) (t : Query × RootToken Sig) :
    List Query :=
  foldInputs H (t.1.2.drop 1) t.2.path ++ treeInputs H (log.take t.2.leaves) depth 0

theorem getD_take_of_lt {α : Type} (l : List α) (d : α) {i n : Nat} (hi : i < n) (hn : n ≤ l.length) :
    l[i]? = some ((l.take n).getD i d) := by
  have hl : i < l.length := Nat.lt_of_lt_of_le hi hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi, List.getElem?_eq_getElem hl, Option.getD_some]

/-- **The accumulator's tokens are unforgeable**, up to a located collision. `log` is the accumulator's
commitments (four words each, fewer than `2^40`), and `hsig` the notary's part: a signature shown that
verifies on `(root, n)` is on the accumulator's root when it had `n` leaves. Then every token shown that
verifies is the token message of a commitment the log had by its epoch, or two of the node inputs that a
shown token's path and its accumulator hash collide. -/
theorem rootScheme_unforgeable {Sig : Type} (H : Hash) (hH : H.Four) (depth : Nat)
    (signed : Digest → Nat → Sig → Prop) (log : List Digest) (hl : ∀ l ∈ log, l.length = 4)
    (hcap : log.length < 2 ^ 40) (shown : List (Query × RootToken Sig))
    (hsig : ∀ m σ, (m, σ) ∈ shown → signed σ.root σ.leaves σ.sig →
      σ.leaves ≤ log.length ∧ σ.root = treeRoot H depth (log.take σ.leaves)) :
    (rootScheme H depth signed log).Unforgeable shown ∨
      CollisionIn H (shown.flatMap (tokenInputs H depth log)) := by
  refine Classical.byCases (fun hc : CollisionIn H (shown.flatMap (tokenInputs H depth log)) => .inr hc)
    fun hn => .inl ?_
  intro m σ hm hv
  obtain ⟨C, e, rfl, ⟨hlen, hsib, hC, hidx, hlt, rfl, hroot⟩, hs⟩ := hv
  obtain ⟨hle, hr⟩ := hsig _ σ hm hs
  have hl' : ∀ l ∈ log.take σ.leaves, l.length = 4 := fun l h => hl l (List.mem_of_mem_take h)
  rcases tree_extract hH hl' depth σ.path C 0 hlen hC hsib (hroot.trans hr) with h | hc
  · rw [Nat.zero_mul, Nat.zero_add, hidx] at h
    refine ⟨C, σ.leaves, Nat.lt_of_le_of_lt hle hcap, ⟨hle, σ.leaf, hlt, ?_⟩, rfl⟩
    rw [h]
    exact getD_take_of_lt log zeroDigest hlt hle
  · exact absurd (hc.mono fun q hq => List.mem_flatMap.2 ⟨_, hm, hq⟩) hn

/-- **The source state of an opened view is in the accumulator.** When membership is carried by the
accumulator's tokens among those shown, the commitment of an opened view's source state is one the log
had by the token's epoch, or a shown token's path collides with its accumulator. -/
theorem opened_source_in_accumulator {Sig : Type} (H : Hash) (hH : H.Four) (depth : Nat)
    (signed : Digest → Nat → Sig → Prop) (log : List Digest) (hl : ∀ l ∈ log, l.length = 4)
    (hcap : log.length < 2 ^ 40) (shown : List (Query × RootToken Sig))
    (hsig : ∀ m σ, (m, σ) ∈ shown → signed σ.root σ.leaves σ.sig →
      σ.leaves ≤ log.length ∧ σ.root = treeRoot H depth (log.take σ.leaves))
    (P : Policy) {sc co tl : Nat} {c : K192} {v : TurnView} {S S' : State} {s s' : Salt}
    (h : Opens H P (fun C => ∃ (e : Nat) (σ : RootToken Sig), e < 2 ^ 40 ∧ (tokenMessage C e, σ) ∈ shown ∧
        (rootScheme H depth signed log).verify (tokenMessage C e) σ)
      sc co tl c v S s S' s') :
    (∃ e, e ≤ log.length ∧ ∃ i, i < e ∧ log[i]? = some (commitment H S s)) ∨
      CollisionIn H (shown.flatMap (tokenInputs H depth log)) := by
  rcases rootScheme_unforgeable H hH depth signed log hl hcap shown hsig with hT | hc
  · obtain ⟨e, -, hadm⟩ := opened_source_was_admitted (rootScheme H depth signed log) hT H P h
    exact .inl ⟨e, hadm⟩
  · exact .inr hc

/-- **An honest token verifies, and its commitment is admitted**: the token of the second of two
commitments, under any hash, with the signature check that accepts exactly the accumulator's roots (which
meets `hsig` by its definition). So the scheme's verification is met by a token the accumulator makes. -/
theorem rootScheme_accepts_honest (H : Hash) (C0 C1 : Digest) (h0 : C0.length = 4) (h1 : C1.length = 4) :
    let log := [C0, C1]
    let signed : Digest → Nat → Nat → Prop := fun ρ n _ => n ≤ log.length ∧ ρ = treeRoot H 1 (log.take n)
    let σ : RootToken Nat := ⟨1, treeRoot H 1 log, 2, 0, [(true, C0)]⟩
    (rootScheme H 1 signed log).verify (tokenMessage C1 2) σ ∧ (rootScheme H 1 signed log).admitted C1 2 := by
  intro log signed σ
  refine ⟨⟨C1, 2, rfl, ⟨rfl, ?_, h1, rfl, Nat.lt_succ_self 1, rfl, rfl⟩, ⟨Nat.le_refl _, rfl⟩⟩,
    ⟨Nat.le_refl _, 1, Nat.lt_succ_self 1, rfl⟩⟩
  intro s hs
  rw [List.mem_singleton.1 hs]; exact h0

#assert_std_axioms Dsig.Policy.StatefulGuardrail.rootScheme_unforgeable
  Dsig.Policy.StatefulGuardrail.opened_source_in_accumulator
  Dsig.Policy.StatefulGuardrail.rootScheme_accepts_honest

end Dsig.Policy.StatefulGuardrail
