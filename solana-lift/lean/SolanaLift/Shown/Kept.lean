-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Safe
import SolanaLift.Shown.Program

/-!
# Where the functions of the claims write

By their text (`Safe.safe_ok`): the heap and the claims account behind its name, and nothing else, whatever they are given. The instructions themselves set the account's place first, and that
`known` holds after that is not proved here.
-/

namespace SolanaLift.Shown
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-- A place of an account or of a leg in the head, or none. -/
def pointer : Ab := .opt (aData + 8 * hCall) (aData + 8 * (hImage + imageWords * (maxImages - 1)))
/-- The words of the heap of which something is known all the while: the account, how far a block of the hash is, and the places in the head. -/
def known : Slots := (gClaims, .acc 0 0) :: (sPos, .num 0 135) :: [fiP, kImg, eImg, tImg, zImg, uA, uB, jImg, bP].map (·, pointer)
/-- The functions that these handlers call. -/
def fine (f : Nat) : Bool := f == fPermute || f == fAbsorb || (fBase ≤ f && f < fBase + functions.length)

/-- **Every function of the claims writes where it may.** -/
theorem parts_safe : known.good = true ∧ (functions.all fun s => s.safe known headLen 8 fine) = true := by decide +kernel

#assert_std_axioms parts_safe

end SolanaLift.Shown
