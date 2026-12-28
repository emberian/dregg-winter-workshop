-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanExitPath
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaDecode

/-!
# Recovering a claim from retained exit bodies

The proposed extension appends the bodies of the indexed leaves to the
344-byte outbox. A reader needs the vault, outbox and index. The sequence
selects the outbox account and does not occur in an exit leaf.

This is a reader contract. It does not change the header-only handler.
-/

namespace SolanaLift.Vault.Clean.Outbox

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Book.Keep

set_option autoImplicit false

/-- Bytes 17 through 128 of the claim, in leaf order. -/
def body (x : ExitV3) : List UInt8 :=
  dgBytes x.mint ++ wordBytes x.amount ++ wordBytes x.decimals ++ dgBytes x.recipient ++ dgBytes x.callHash

theorem body_length (x : ExitV3) : (body x).length = 112 := by
  simp [body, dgBytes_length, wordBytes, leBytes_length]

def readBody (b : List UInt8) : ExitV3 :=
  ⟨dgOfBytes (b.take 32), BitVec.ofNat 64 (bytesNat ((b.drop 32).take 8)),
    BitVec.ofNat 64 (bytesNat ((b.drop 40).take 8)), dgOfBytes ((b.drop 48).take 32),
    dgOfBytes ((b.drop 80).take 32)⟩

set_option maxRecDepth 2048 in
theorem read_body (x : ExitV3) : readBody (body x) = x := by
  change ExitV3.mk (dgOfBytes (dgBytes x.mint)) (BitVec.ofNat 64 (bytesNat (wordBytes x.amount)))
    (BitVec.ofNat 64 (bytesNat (wordBytes x.decimals))) (dgOfBytes (dgBytes x.recipient))
    (dgOfBytes (dgBytes x.callHash)) = x
  rw [dg_roundtrip, word_roundtrip, word_roundtrip, dg_roundtrip, dg_roundtrip]

def readBodies : Nat → List UInt8 → List ExitV3
  | 0, _ => []
  | n + 1, b => readBody (b.take 112) :: readBodies n (b.drop 112)

theorem bodies_length (xs : List ExitV3) : (xs.flatMap body).length = 112 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, body_length, ih, List.length_cons]
    omega

theorem read_bodies (xs : List ExitV3) : readBodies xs.length (xs.flatMap body) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t : (body x ++ xs.flatMap body).take 112 = body x := by rw [← body_length x]; simp
    have d : (body x ++ xs.flatMap body).drop 112 = xs.flatMap body := by rw [← body_length x]; simp
    rw [List.length_cons, List.flatMap_cons, readBodies, t, d, read_body, ih]

/-- Inputs from the authenticated header, its bitmap and the requested index.
Only a body area of the exact size is used. -/
def recover (F : Permutation) (vault root : Dg) (n : Nat) (b : List UInt8) (claimed : Nat → Bool) (i : Nat) :
    Option (ExitV3 × (Nat → Dg)) :=
  if n ≤ 88 ∧ b.length = 112 * n ∧ i < n ∧ claimed i = false then
    let xs := readBodies n b
    if exitRoot F vault xs = root then
      xs[i]?.map fun x => (x, ExitPath.siblingsOf F (leavesFrom F vault 0 xs) i)
    else none
  else none

theorem fits (n : Nat) : outboxLen + 112 * n ≤ 10240 ↔ n ≤ 88 := by
  unfold outboxLen
  omega

/-- Every unclaimed index has a claim path obtainable from the retained
bytes alone. The result meets the predicate checked by the claim handler. -/
theorem available (F : Permutation) (vault : Dg) (xs : List ExitV3) (claimed : Nat → Bool) (i : Nat)
    (room : outboxLen + (xs.flatMap body).length ≤ 10240) (inside : i < xs.length) (live : claimed i = false) :
    ∃ path, recover F vault (exitRoot F vault xs) xs.length (xs.flatMap body) claimed i = some (xs[i], path) ∧
      ExitPath.Verified F vault (exitRoot F vault xs) xs.length i xs[i] path := by
  rw [bodies_length, fits] at room
  have bound : xs.length ≤ maxExits := Nat.le_trans room (by decide)
  refine ⟨ExitPath.siblingsOf F (leavesFrom F vault 0 xs) i, ?_, (ExitPath.honest_path F vault xs i inside bound).1⟩
  unfold recover
  rw [bodies_length]
  simp [room, live, inside, read_bodies]

theorem already_claimed (F : Permutation) (vault root : Dg) (n : Nat) (b : List UInt8) (claimed : Nat → Bool) (i : Nat)
    (paid : claimed i = true) : recover F vault root n b claimed i = none := by
  simp [recover, paid]

#assert_std_axioms read_body read_bodies fits available already_claimed

end SolanaLift.Vault.Clean.Outbox
