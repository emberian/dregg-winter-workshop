import PanZk.Solana.FoldJoinRows
import Dsig.Compiler.SlabBlock

/-!
# `PanZk.Solana.FoldJoinBlocks` — the Join program with its 68 SHA-256 compressions as one block

`FoldJoin.joinRows` writes the rows of `Sha256Slab.compressRows` 68 times, at the words
`shaBase + 936 i`. Each copy already reads its inputs and writes its outputs at words of its own
region (`Sha256ArxChain.instRows` links them to the caller's words by equality rows), so the
copies are instances of one template once their regions are slots of one power-of-two stride.

`joinBlocked` moves region `i` to the 1024-word slot at `slotBase + 1024 i` (`Circuit.rename`
by `place`) and replaces the 68 copies by one `UniformRowBlock` of count 68 (`formBlock`), which
checks that every instance row of the block is a row of the circuit.

* `joinBlocked_sound`: a satisfying witness of the result, read through `place`, satisfies the
  Join program (`joinBlocked_rows`: every row of `joinRows`, which is what the theorems of
  `FoldJoinRows` take).
* `joinBlocked_complete`: a satisfying witness of the Join program, read through `unplace`,
  satisfies the result. So the blocked program accepts exactly the public words the Join program
  accepts (`joinBlocked_accepts`).

`PanZk.Solana.FoldBlocksCycle.joinBlocked_jact` states what a Join key registering the result
performs.

The block is a word region over the lanes of the slots (`Dsig.Compiler.SlabCall.ofUniform` at
`k = 10`), the form a registered program carries.
-/

namespace PanZk.Solana.FoldJoin

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

set_option autoImplicit false

/-- The Join program's rows as a slab circuit. Its public words are the program's ports in
order: the left state, the right state, the joined state. -/
def joinSlab : Circuit :=
  ⟨{ numWords := joinWords, pubIoWords := List.range (3 * PanZk.Solana.Fold.stateWords), andRows := joinRows }, []⟩

/-- The first slot: the first multiple of 1024 from `shaBase`. -/
def slotBase : Nat := (shaBase + 1023) / 1024 * 1024

/-- Where a word goes: word `j` of compression region `i` to word `j` of slot `i`. -/
def place (j : Nat) : Nat :=
  if shaBase ≤ j then slotBase + (j - shaBase) / 936 * 1024 + (j - shaBase) % 936 else j

def blockedWords : Nat := slotBase + 1024 * 68

/-- The compression at slot 0 as the template of 68 instances at stride 1024. -/
def shaBlock : UniformRowBlock :=
  templateOf (PanZk.Passkey.Sha256Slab.compressRows slotBase) slotBase 936 1024 68

/-- The Join program with its compressions as one block, if the block's instances are its rows. -/
def joinBlocked : Option Circuit := formBlock shaBlock (joinSlab.rename place blockedWords)

/-- Where a word of the blocked layout came from: word `j` of slot `i` from word `j` of
compression region `i`. -/
def unplace (k : Nat) : Nat :=
  if slotBase ≤ k then shaBase + (k - slotBase) / 1024 * 936 + (k - slotBase) % 1024 else k

theorem shaBase_le_slotBase : shaBase ≤ slotBase := by
  unfold slotBase
  omega

theorem unplace_place (j : Nat) : unplace (place j) = j := by
  have hb := shaBase_le_slotBase
  unfold unplace place
  by_cases hj : shaBase ≤ j
  · simp only [hj, ↓reduceIte]
    split <;> omega
  · simp only [hj, ↓reduceIte]
    split <;> omega

/-- **The blocked program enforces the Join program.** A satisfying witness of the blocked
circuit, read through `place`, satisfies the Join program on the same public words. Who
discharges `h`: the emitter, which writes the circuit `joinBlocked` returns. -/
theorem joinBlocked_sound {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : joinSlab.Sat pubIo fun i => w (place i) :=
  rename_sound place blockedWords joinSlab rfl pubIo w ((formBlock_sat shaBlock _ c h pubIo w).1 hs)

/-- Every row of `joinRows` holds on a satisfying witness of the blocked circuit read through
`place`. -/
theorem joinBlocked_rows {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : ∀ r ∈ joinRows, r.Sat fun i => w (place i) :=
  fun r hr => (joinBlocked_sound h pubIo w hs).1.2.2.1 r (List.mem_append_right _ hr)

/-- **The blocked program has a witness whenever the Join program does.** A satisfying witness
of the Join program, read through `unplace`, satisfies the blocked circuit on the same public
words: the slot words that are no word of a compression region are free. -/
theorem joinBlocked_complete {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : joinSlab.Sat pubIo w) : c.Sat pubIo fun k => w (unplace k) :=
  (formBlock_sat shaBlock _ c h pubIo _).2
    (rename_complete place blockedWords joinSlab rfl pubIo w _
      (fun i _ => congrArg w (unplace_place i)) hs)

/-- The blocked program and the Join program accept the same public words. -/
theorem joinBlocked_accepts {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64)) :
    (∃ w, c.Sat pubIo w) ↔ ∃ w, joinSlab.Sat pubIo w :=
  ⟨fun ⟨w, hs⟩ => ⟨_, joinBlocked_sound h pubIo w hs⟩,
    fun ⟨w, hs⟩ => ⟨_, joinBlocked_complete h pubIo w hs⟩⟩

end PanZk.Solana.FoldJoin

#assert_std_axioms PanZk.Solana.FoldJoin.joinBlocked_sound PanZk.Solana.FoldJoin.joinBlocked_complete
