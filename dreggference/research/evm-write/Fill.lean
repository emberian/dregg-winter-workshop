-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
Native Solana-order fill, specialized to the repository fixture's terms.
The generated block below was recovered from the emitted runtime by a
partial evaluator outside Lean (see docs/notes/evm-write.md). The kernel proves the subsequent optimization, not the
bytecode frontend. Hashes are arbitrary functions throughout the proofs.
-/
namespace Dreggference.Evm.Fill

structure Inputs where
  declared : Nat
  payout : Nat
  now : Nat
  paid : Nat
  replay : Nat
  debt : Nat
  pos : Nat

/-- `note` closes over the static prefix and suffix of the packed commitment.
    `quad base` closes over the three prestate siblings at base through base+2. -/
structure Hashes where
  note : Nat → Nat
  quad : Nat → Nat → Nat

abbrev Writes := List (Nat × Nat)

structure Effects where
  writes : Writes
  logs : List (List Nat × List Nat)
  output : List Nat
  deriving BEq

inductive Frame where
  | revert (attempted : Writes) (selector : Nat) (args : List Nat)
  | ok (effects : Effects)
  deriving BEq

def Frame.commit : Frame → Option Effects
  | .revert .. => none
  | .ok e => some e

/-- The slot and value of the sole frontier write. The renderer recognized
    this recurrence by matching all 17 lifted success leaves. -/
def carry (h : Hashes) (pos base node : Nat) : Nat → Nat × Nat
  | 0 => (base, node)
  | d+1 =>
    if pos % 4 ≠ 3 then (base + pos % 4, node)
    else carry h (pos / 4) (base + 3) (h.quad base node) d

-- BEGIN GENERATED
def replaySlot : Nat := 0x3654ceb47aa0ee7392f2d18d7515258f4d032d64b2a773425506efd9b088ae5c
def debtSlot : Nat := 0x6f48904484b35701cf1f41ad9068b394adf7e2f8a59d2309a04d10a155eaa72b
def intent : Nat := 0x4ca0e1f98b0d61890520955ee3fc84f976ad07ff79cc4ac718df04a288950c8d
def key : Nat := 0xe1e25acc838646d4303fd8d0152e9d45f8ab6493e06ae96ef38e6a723b6f5901
def origin : Nat := 0x5be02b6c63f477da0af8b905a87cd8e7e493778c061595a5e8c75192019a72c1
def inserted : Nat := 0x5ce0ba598187230f65a277f1004e92db75fd513d935ffd3e7810cbd7c656f1f7
def filled : Nat := 0x831af3cf7517cfe0a2b35e5fe58f4edf7bb4dd894145ebad0c4fb12dbb825ac3

def extracted (x : Inputs) (h : Hashes) : Frame :=
  if (x.declared / 2^128) ≠ 0 then
    .revert [] 0x0256965f []
  else if x.payout = 0 then
    .revert [] 0x0256965f []
  else if x.now > 1797339501 then
    .revert [] 0xc56873ba []
  else if x.declared < 90 then
    .revert [] 0x45ca016d [x.declared, 90]
  else if x.replay ≠ 0 then
    .revert [] 0xefece901 []
  else if (x.paid / 2^128) ≠ 0 then
    .revert [] 0x94697444 []
  else if x.paid < x.declared then
    .revert [] 0x45ca016d [x.paid, x.declared]
  else if x.paid < 90 then
    .revert [] 0x45ca016d [x.paid, 90]
  else if (((x.debt + x.paid) % 2^256) / 2^128) ≠ 0 then
    .revert [(replaySlot, 1)] 0x94697444 []
  else if x.pos ≥ 4294967296 then
    .revert [(replaySlot, 1), (debtSlot, ((x.debt + x.paid) % 2^256))] 0x9e80781c []
  else
    .ok ⟨[(replaySlot, 1), (debtSlot, ((x.debt + x.paid) % 2^256)), carry h x.pos 30 (h.note x.paid) 16, (8, ((x.pos + 1) % 2^256))],
      [([inserted, x.pos, h.note x.paid], []),
       ([filled, intent, key, origin], [x.payout, x.paid, h.note x.paid, x.now])],
      [intent, key, h.note x.paid]⟩
-- END GENERATED

abbrev admissible (x : Inputs) : Prop :=
  x.payout ≠ 0 ∧ x.now ≤ 1797339501 ∧ x.replay = 0 ∧
  90 ≤ x.declared ∧ x.declared ≤ x.paid ∧
  x.debt + x.paid < 2^128 ∧ x.pos < 2^32

def success (x : Inputs) (h : Hashes) : Effects :=
  let cm := h.note x.paid
  ⟨[(replaySlot, 1), (debtSlot, x.debt + x.paid), carry h x.pos 30 cm 16, (8, x.pos + 1)],
   [([inserted, x.pos, cm], []), ([filled, intent, key, origin], [x.payout, x.paid, cm, x.now])],
   [intent, key, cm]⟩

/-- A consumer of committed effects can erase three guards, the ordered
    error payloads and two word reductions. A bound on the prestate debt
    prevents a wrapped EVM addition from looking like a valid small debt. -/
theorem optimize (x : Inputs) (h : Hashes) (bounded : x.debt < 2^128) :
    (extracted x h).commit =
      if admissible x then some (success x h) else none := by
  unfold extracted admissible
  simp only [apply_ite Frame.commit]
  simp only [Frame.commit]
  repeat' (first | split | rfl | omega)
  rw [Nat.mod_eq_of_lt (show x.debt + x.paid < 2^256 by omega),
      Nat.mod_eq_of_lt (show x.pos + 1 < 2^256 by omega)]
  rfl

private theorem carry_bounds (h : Hashes) (pos base node d : Nat) :
    base ≤ (carry h pos base node d).1 ∧ (carry h pos base node d).1 ≤ base + 3*d := by
  induction d generalizing pos base node with
  | zero => simp [carry]
  | succ d ih =>
    rw [carry]
    split
    · simp only
      omega
    · have bounds := ih (pos / 4) (base + 3) (h.quad base node)
      omega

/-- Apply committed writes in order. REVERT leaves the incoming value alone. -/
def readAfter (effect : Option Effects) (slot old : Nat) : Nat :=
  match effect with
  | none => old
  | some e => e.writes.foldl (fun prev w => if slot = w.1 then w.2 else prev) old

/-- The carried node cannot overwrite the replay mark, native liability or index. -/
theorem observe (x : Inputs) (h : Hashes) (bounded : x.debt < 2^128) :
    let read := readAfter (extracted x h).commit
    (read replaySlot x.replay, read debtSlot x.debt, read 8 x.pos) =
      if admissible x then (1, x.debt + x.paid, x.pos + 1) else (x.replay, x.debt, x.pos) := by
  rw [optimize x h bounded]
  split
  · have bounds := carry_bounds h x.pos 30 (h.note x.paid) 16
    have r : replaySlot ≠ (carry h x.pos 30 (h.note x.paid) 16).1 := by unfold replaySlot; omega
    have d : debtSlot ≠ (carry h x.pos 30 (h.note x.paid) 16).1 := by unfold debtSlot; omega
    have p : 8 ≠ (carry h x.pos 30 (h.note x.paid) 16).1 := by omega
    simp [readAfter, success, r, d, p, show replaySlot ≠ debtSlot by decide,
      show replaySlot ≠ 8 by decide, show debtSlot ≠ 8 by decide]
  · rfl

end Dreggference.Evm.Fill
