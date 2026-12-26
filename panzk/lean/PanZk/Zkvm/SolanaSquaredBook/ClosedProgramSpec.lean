-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program
import PanZk.Zkvm.SolanaSquaredBook.CrossRootPanel
import PanZk.ZkLean.AgileVerifierMachine

/-!
# A key that is a program

An account's key may be a program of the verifier machine (`PanZk.ZkLean.AgileVerifier`: `Code`, a bounded program over words that reads its key, a statement
and a message, hashes, computes and asserts). A leg of such an account is taken when the program accepts it (`Ran`): on the commitment before, the commitment
after and the leg's digest; on what comes in and goes out at two ports, lamports and one asset; and on a message that whoever makes the leg has and nobody else
needs.

The machine's symbols are read as the step book has them (`bookInterp`): a word is a digest's four words as a number, the hash is the book's on the blocks that a
run asked (`bookH`), the 64-bit unit is `alu64`, a signature is a one-time signature under a tree of one-time keys, and no external verifier answers. What is
proved of a verifier for every reading of the symbols (`AdmitsVerifier`) holds of this one.

The programs are those of the list `programs`: each is compiled into a lane of the closed step book (`ClosedProgram`), so a key names its program by its place
in the list.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.ZkLean.AgileVerifier (Code Interp alu64 accepts tapeOf directCode treeCode hashInj)

set_option autoImplicit false

/-- The low 256 bits of a number, as a digest: its first word lowest. -/
def cellOf (n : Nat) : Dg := ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64), BitVec.ofNat 64 (n / 2 ^ 128), BitVec.ofNat 64 (n / 2 ^ 192)⟩

open Classical in
/-- **The book's hash, on numbers.** Of two words of the machine whose block was asked, it is the book's digest. Of anything else it is a number that is no word,
and that no other pair has: a verifier's statements are about a hash of all numbers, and a run hashes the blocks it asks. So two pairs with one hash are two
asked blocks with one digest (`ClosedProgramMeaning.bookH_inj`), which `Broken` names. -/
noncomputable def bookH (H : Comp) (Q : Asked) (x y : Nat) : Nat :=
  if x < 2 ^ 256 ∧ y < 2 ^ 256 ∧ Q (cellOf x) (cellOf y) then (H (cellOf x) (cellOf y)).nat else 2 ^ 256 + hashInj x y

open Classical in
/-- **The symbols as the book reads them.** The hash is `bookH`. A signature `sg k m r _` is a one-time signature of `m` under the tree of one-time keys `k`, by
the key whose number is the low word of `r`: such a key signs once, so whoever signs for a program gives each signature a number of its own. No external
verifier answers. -/
noncomputable def bookInterp (H : Comp) (Q : Asked) : Interp where
  H := bookH H Q
  alu := alu64
  sg k m r _ := if ∃ s path, SigOk H Q (cellOf k) (r % 2 ^ 64) (cellOf m) s path then 1 else 0
  ex _ _ := 0

/-- A program that keys may be, with how many words the tape of such a key has. -/
structure Prog where
  code : Code
  keyWords : Nat

/-- **The programs of this book**: the two verifiers of one message of the wallet with two assets and a guard key (`AgileVerifier.wallet`), which open a chain and
a tree; and an account that a panel of arbiters lets go (`CrossRoot.panelCode`). -/
def programs : List Prog := [⟨directCode, 0⟩, ⟨treeCode, 0⟩, ⟨CrossRoot.panelCode, CrossRoot.keyWords⟩]

/-- Where the digest of a key that is program `i` starts: a block of its own, with the asset of its second port. -/
def progHead (asset : Word) (i : Nat) : Dg := ⟨16#64, asset, BitVec.ofNat 64 i, 0#64⟩

/-- The block that such a digest ends with, as many times as a tree of one-time keys has levels. -/
def progTail : Dg := ⟨17#64, 0#64, 0#64, 0#64⟩

/-- **The key that is program `i` with the tape `vkw`**, whose second port is of `asset`. As a key of several does, it starts at a block of its own and ends in as
many blocks of another as a tree of one-time keys has levels, so no path of that many levels leads from it to a one-time key. -/
def programKey (H : Comp) (i : Nat) (asset : Word) (vkw : List Dg) : Dg := chainFrom H (progHead asset i) (vkw ++ List.replicate keyDepth progTail)

/-- What comes in at a port by a signed amount, and what goes out. -/
def flowIn (d : Word) : Word := if d.msb then 0#64 else d
def flowOut (d : Word) : Word := if d.msb then 0#64 - d else 0#64

/-- **The program that the key `vk` is takes a leg.** The leg has the digest `y`, goes from the commitment `before` to `com`, and moves `d0` lamports and `d1` of the
asset `a`. The program accepts the statement of those and a message `msg`: its first port is lamports, its second the key's asset, and a leg that moves
another asset is not taken. The words of the message are words of the machine. -/
def Ran (H : Comp) (Q : Asked) (before com : Dg) (d0 a d1 : Word) (vk y : Dg) : Prop :=
  ∃ (i : Nat) (p : Prog) (asset : Word) (vkw msg : List Dg), programs[i]? = some p ∧ vkw.length = p.keyWords ∧
    vk = programKey H i asset vkw ∧ ChainIn H Q (progHead asset i) (vkw ++ List.replicate keyDepth progTail) ∧ (d1 = 0#64 ∨ a = asset) ∧
    accepts (bookInterp H Q) p.code (tapeOf (vkw.map Dg.nat)) 0 (tapeOf [before.nat, com.nat, y.nat])
      (tapeOf [(flowIn d0).toNat, (flowIn d1).toNat]) (tapeOf [(flowOut d0).toNat, (flowOut d1).toNat]) y.nat [msg.map Dg.nat] = true

end PanZk.Zkvm.SolanaSquared.Book
