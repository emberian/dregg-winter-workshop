import Svm.Spec.Txn.Wire
import Svm.Spec.Program.Vote
import Solana.Consensus

/-!
# Tower votes, decoded by the runtime specification

Before Alpenglow (slots up to `Solana.Consensus.alpenglowStart - 1` on mainnet), a validator votes
by signing a transaction whose vote-program instruction `TowerSync` (bincode tag 14, or 15 with a
switch proof) carries its tower: the voted slots as offsets from a root, and the bank hash of the
last of them. The tower regime (`Solana.Consensus.tower key votesFor`) is stated over a relation
`votesFor m slot hash` on the signed message bytes `m`. Here that relation is the runtime
specification's own reading of the bytes:

* `decodeMessage`: Svm's decoder of a legacy or v0 message (`Svm.Wire.readLegacyOrV0`, the layout
  `fd_txn_parse_core` reads), consuming every byte;
* `towerVotes m`: for every instruction of the message whose program is the vote program and
  whose data Svm decodes as `TowerSync` (`Svm.Vote.decodeInstr`, Firedancer
  `fd_vote_instruction_deserialize`), the last voted slot and the bank hash;
* `votesFor m slot hash`: `(slot, hash)` is one of them; `tower key` is the regime with it.

The `#guard` reads a vote that landed in mainnet slot 459,652,999 (captured through Helius,
`consensus/helius/mainnet/votes-459652998.json`, vote account
`CcaHc2L43ZWjwCHART3oZoJvHLAe9hzT2DJNUpBzoTN1`): it votes for slot 459,652,998 with bank hash
`3da1…af00`, as Agave's decoder read it.
-/

namespace SolanaLift.Consensus.Tower

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- A signed legacy or v0 message, decoded as Svm reads it; every byte is read. -/
def decodeMessage (m : ByteArray) : Option Svm.Txn := do
  let (tx, stop) ← Svm.Wire.readLegacyOrV0 ⟨m, 0⟩
  guard (stop.pos = m.size)
  return tx

/-- The `(slot, bank hash)` a `TowerSync` instruction votes for: its last lockout's slot and its
hash. -/
def voteOf (u : Svm.Vote.TowerUpdate) : Option (Nat × Bytes) :=
  u.lockouts.back?.map fun l => (l.slot, u.hash.data.toList)

/-- Every `(slot, bank hash)` the message's vote-program `TowerSync` instructions vote for, in
instruction order. -/
def towerVotes (m : Bytes) : List (Nat × Bytes) :=
  match decodeMessage ⟨m.toArray⟩ with
  | none => []
  | some tx => tx.instrs.toList.filterMap fun ix =>
    if tx.staticKeys[ix.programIdx]? = some Svm.Pubkey.voteProgram then
      match Svm.Vote.decodeInstr ix.data with
      | some (.towerSync u) => voteOf u
      | _ => none
    else none

/-- The signed message `m` votes for `hash` at `slot`. -/
def votesFor (m : Bytes) (slot : Nat) (hash : Bytes) : Prop := (slot, hash) ∈ towerVotes m

instance (m : Bytes) (slot : Nat) (hash : Bytes) : Decidable (votesFor m slot hash) :=
  inferInstanceAs (Decidable ((slot, hash) ∈ towerVotes m))

/-- Tower votes with Svm's decoding: Ed25519 signatures of vote transactions under each voter's
authorized key, two thirds of the stake (`Solana.Consensus.tower`). -/
def tower (key : Solana.Votor.Voter → Bytes) : Solana.Consensus.Regime :=
  Solana.Consensus.tower key votesFor

/-- **Two sets of tower votes decoded by Svm agree** when less than a third of the stake is faulty
and, among their votes, honest voters sign one hash per slot (`Solana.Consensus.tower_safe`). -/
theorem tower_safe {key : Solana.Votor.Voter → Bytes} {s : Solana.Votor.Schedule} {e e' : Solana.Consensus.Votes}
    (bad : Solana.Votor.Voter → Bool)
    (faults : 3 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s))
    (honest : Solana.Consensus.HonestSigners Solana.Consensus.ed25519 key votesFor s bad (e.signed ++ e'.signed)) :
    (tower key).Agree s e e' :=
  Solana.Consensus.tower_safe bad faults honest

/-! ## A mainnet vote -/

private def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def unhex : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: unhex rest
  | _ => []

/-- The signed message of the vote above. -/
private def mainnetVote : Bytes := unhex
  ("01000103d943fd92896810ee8270844f1c0dd98a1eb446341ce1763fdb9bbde9ba7c8ac5ac8d857b8e1b3ce2fc58" ++
   "fd5b76529953ec3cddfa3b39ea764689497158bf56aa0761481d357474bb7c4d7624ebd3bdb3d8355e73d11043fc" ++
   "0da35380000000009f7dfa38d2522f71b57352eaed70b5fd6ddd974adb9f0c78ab9a77b96b94851a01020201009401" ++
   "0e00000067bf651b000000001f011f011e011d011c011b011a0119011801170116011501140113011201110110010f" ++
   "010e010d010c010b010a0109010801070106010501040103010201013da1b9aaee697b690ea2c4f2ce600b375131fb" ++
   "086a406cd574b2603fd194af0001f8c3d86a0000000057a99ca8c07041e1217c13df884a0992994c0782460ed5b2c0" ++
   "c320b9daebf88c").toList

#guard towerVotes mainnetVote =
  [(459652998, unhex "3da1b9aaee697b690ea2c4f2ce600b375131fb086a406cd574b2603fd194af00".toList)]

end SolanaLift.Consensus.Tower
