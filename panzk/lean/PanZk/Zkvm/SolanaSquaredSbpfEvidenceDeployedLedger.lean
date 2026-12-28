-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolana
import PanZk.Zkvm.SolanaSquaredBook.Accounts
import PanZk.Zkvm.DeployedPrograms

/-! A deployed program uses the plain verifier account encoding. The first
lemma keeps the nonce and port of the opening, even though the program name
alone suffices to use the persistence theorem in `DeployedPrograms`. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {s : L2State} {P vk name port : Dg} {n : Word}

/-- The exact six blocks opened at the address are the ledger's own account.
The reverse direction constructs the opening from the ledger's queries. -/
theorem plain_record_opens_iff (nb : ¬ Book.Broken H Q) (good : GoodLedger s.accounts)
    (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) :
    Opens H Q (rootOf H s) (slotOf P)
      [P, vk, ⟨tagPlain, n, 0#64, 0#64⟩, Dg.zero, name, port] ↔
    ∃ v : VkAccount, get (wide P) s.accounts = some (.vk v) ∧
      v.vk = wide vk ∧ v.floor = none ∧ v.commitment = wide name ∧
      v.nonce = n.toNat ∧ portW v.port = port := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, record, ⟨len, path⟩, low, high, root⟩
    have accounts := (root_is nb asked low high root).1
    have leaf := found_opens nb (val_of rfl len record) path within.tree accounts
    obtain ⟨a, lookup, encoded⟩ := get_of_leaf nb record rfl good.keys within.records leaf
    obtain ⟨v, rfl, _, fields⟩ := vk_of_enc (good_get good lookup) encoded (.inl rfl)
    exact ⟨v, lookup, fields.vk, fields.plain (show tagPlain ≠ tagFloor by decide), fields.commitment,
      fields.nonce, fields.port⟩
  · rintro ⟨v, lookup, key, floor, commitment, nonce, balances⟩
    have h := state_opens nb good within asked (mem_of_get_at lookup)
    simpa only [slot_wide, enc, key, floor, commitment, nonce, balances, nar_wide,
      Option.isSome_none, Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none,
      w64_of] using h

/-- Forget exactly the two fields which may change while the program stays
named. All other blocks, including the verifier key and empty floor, are fixed. -/
theorem named_iff_plain_opening (nb : ¬ Book.Broken H Q) (good : GoodLedger s.accounts)
    (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) :
    DeployedPrograms.Named s.accounts (wide P) (wide vk) (wide name) ↔
    ∃ n port, Opens H Q (rootOf H s) (slotOf P)
      [P, vk, ⟨tagPlain, n, 0#64, 0#64⟩, Dg.zero, name, port] := by
  constructor
  · rintro ⟨v, lookup, key, floor, commitment⟩
    have bounds := good_get good lookup
    cases bounds with
    | vk _ hv =>
      exact ⟨w64 v.nonce, portW v.port, (plain_record_opens_iff nb good within asked).2
        ⟨v, lookup, key, floor, commitment, (w64_toNat hv.nonce).symm, rfl⟩⟩
  · rintro ⟨n, port, h⟩
    obtain ⟨v, lookup, key, floor, commitment, _⟩ :=
      (plain_record_opens_iff nb good within asked).1 h
    exact ⟨v, lookup, key, floor, commitment⟩

#assert_std_axioms plain_record_opens_iff named_iff_plain_opening

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
