-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program
import PanZk.ZkLean.AgileVerifierMachine

/-!
# An account that a panel of arbiters lets go, as a program of the closed step book

A step across instances that know nothing of each other ends as a panel of `m` arbiters says, `l` of whom decide (`ArbiterPanel`). What a party gives is in an account whose key is the program
`panelCode`: so the closed step book itself reads the arbiters' signatures, and a proof of a batch with a leg of such an account leaves nobody a claim to check (`CrossRootPanelSound`).

**The key's tape** (`keyWords`): the panel's root, the step, the payee's key, the payer's key, and what the payee is to have, in lamports and in the asset of the key's second port. The key is a digest
of these words, so none of them changes after the account is made.

**The panel's root** (`rootAt`) starts at the block of `m` and `l` and takes in the keys of `seats` places, one after another. Each arbiter's key is a tree of one-time keys that it has for this step
alone, and its one-time key number `v` seals what it accepts in view `v`.

**What an arbiter seals** (`sealed`): the step, the view, the outcome and its own place. So a seal counts at one place of one panel's list, though the same key be at two.

**The account** is `open_` until it has paid and `done` after:
* anybody adds to it, and its state stays;
* it goes from `open_` to `done` once, on the seals of `l` arbiters of one outcome in one view: on a commit exactly what the key says leaves and the payee signs the leg, on a fail the payer does;
* the payer takes what is there afterwards.

The program reads its message at: `0` `m`, `1` `l`, `2` the view, `3` the outcome, `4` the number of the one-time key by which the payee or the payer signs, from `5` the arbiters' keys, from `13`
whether each has sealed, from `21` what each sealed.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.CrossRoot

open PanZk.ZkLean.AgileVerifier (Tm Fm Code)
open PanZk.ZkLean.VaultFloor (Bits)

set_option autoImplicit false

/-- Places of a panel. -/
def seats : Nat := 8

/-- Words of the key's tape. -/
def keyWords : Nat := 6

def commit : Nat := 1
def fail : Nat := 2

/-- The last word of what an arbiter seals before its place: no other digest is made of a block with it. -/
def tag : Nat := 21

/-- The states of the account. -/
def open_ : Nat := 1
def done : Nat := 2

/-- A number below 256, by its bits. -/
def lit : Nat → Nat → Bits
  | 0, _ => .nil
  | f + 1, k => if k = 0 then .nil else if k % 2 = 0 then .b0 (lit f (k / 2)) else .b1 (lit f (k / 2))

def num (k : Nat) : Tm := .lit (lit 8 k)

/-- Word `i` of tape `t`. -/
def word (t i : Nat) : Tm := .rd (num t) (num i)

/-- Word `k + i` of the message, where `i` is a register. -/
def nth (k r : Nat) : Tm := .rd (num 5) (.add (.reg r) (num k))

def below (a b : Tm) : Tm := .op (lit 8 4) a b

/-- `a` has 64 bits: the unit's sum with zero is `a`. -/
def short (a : Tm) : Fm := .eq (.op (lit 8 0) a (num 0)) a

/-! ### The registers

A read of a tape is most of what the lane costs, so a word that is asked for more than once is read once and kept. A loop's turn finds what it needs at the same places as the turn before, so each
turn sets again what it is given. -/

/-- One place. The registers are the place, the root so far, how many sealed so far, the vote, the view, `m`, `l` and the outcome, before and after. On the way the first three are what the place sealed, its key and
whether it has sealed. -/
def seatCode : Code :=
  .seq (.set (nth 13 0)) (.seq (.set (nth 5 1)) (.seq (.set (nth 21 2))
    (.seq (.assert (.or (.eq (.reg 2) (num 0))
        (.and (.eq (.reg 2) (num 1)) (.and (.eq (below (.reg 3) (.reg 8)) (num 1))
          (.and (.eq (.hash (.reg 6) (.reg 3)) (.reg 0)) (.eq (.sig (.reg 1) (.reg 0) (.reg 7) (num 0)) (num 1)))))))
      (.seq (.set (.reg 10)) (.seq (.set (.reg 10)) (.seq (.set (.reg 10)) (.seq (.set (.reg 10)) (.seq (.set (.reg 10))
        (.seq (.set (.add (.reg 10) (.reg 7))) (.seq (.set (.hash (.reg 10) (.reg 7))) (.set (.add (.reg 10) (num 1)))))))))))))

/-- Before the places: the outcome, `l`, `m` and the view, what all who are of one mind in that view seal but for the place, and the count, the root and the place to begin with. -/
def startCode : Code :=
  .seq (.set (word 5 3)) (.seq (.set (word 5 1)) (.seq (.set (word 5 0)) (.seq (.set (word 5 2))
    (.seq (.set (.hash (word 0 1) (.hash (.reg 0) (.hash (.reg 3) (num tag))))) (.seq (.set (num 0)) (.seq (.set (.hash (.reg 3) (.reg 4))) (.set (num 0))))))))

/-- After them: the statement's words and the number of the one-time key. Then the registers are that number, what goes out at the second port and the first, what comes in at them, the leg's digest, the state after
and before, and from the eighth on those of the loop. -/
def readCode : Code :=
  .seq (.set (word 1 0)) (.seq (.set (word 1 1)) (.seq (.set (word 1 2)) (.seq (.set (word 2 0)) (.seq (.set (word 2 1)) (.seq (.set (word 3 0)) (.seq (.set (word 3 1)) (.set (word 5 4))))))))

/-- Nothing comes in. -/
def noneIn : Fm := .and (.eq (.reg 4) (num 0)) (.eq (.reg 3) (num 0))

/-- The holder of the key at word `k` of the key's tape signed the leg. -/
def signed (k : Nat) : Fm := .eq (.sig (word 0 k) (.reg 5) (.reg 0) (num 0)) (num 1)

/-- Anybody adds to it. -/
def fundFm : Fm := .and (.eq (.reg 7) (.reg 6)) (.and (.eq (.reg 2) (num 0)) (.eq (.reg 1) (num 0)))

/-- The payer takes what is left. -/
def restFm : Fm := .and (.eq (.reg 7) (num done)) (.and (.eq (.reg 6) (num done)) (.and noneIn (signed 3)))

/-- The numbers of the panel are those of one whose decisions share an arbiter, and `l` sealed. -/
def quorumFm : Fm :=
  .and (short (.reg 13)) (.and (short (.reg 14)) (.and (short (.reg 12)) (.and (.eq (.reg 9) (word 0 0))
    (.and (.eq (below (.reg 13) (num (seats + 1))) (num 1)) (.and (.eq (below (.reg 13) (.reg 14)) (num 0))
      (.and (.eq (below (.reg 13) (.add (.reg 14) (.reg 14))) (num 1)) (.eq (below (.reg 10) (.reg 14)) (num 0))))))))

/-- What leaves by the outcome, and who signs for it. -/
def paysFm : Fm :=
  .or (.and (.eq (.reg 15) (num commit)) (.and (.eq (.reg 2) (word 0 4)) (.and (.eq (.reg 1) (word 0 5)) (signed 2))))
    (.and (.eq (.reg 15) (num fail)) (signed 3))

/-- It pays by what the arbiters decided. -/
def takeFm : Fm := .and (.eq (.reg 7) (num open_)) (.and (.eq (.reg 6) (num done)) (.and noneIn (.and quorumFm paysFm)))

/-- **The program.** -/
def panelCode : Code := .seq startCode (.seq (.loop (lit 8 seats) seatCode) (.seq readCode (.assert (.or fundFm (.or restFm takeFm)))))

end PanZk.Zkvm.SolanaSquared.Book.CrossRoot
