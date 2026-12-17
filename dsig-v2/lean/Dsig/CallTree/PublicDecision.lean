-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# The public clauses of a call-tree action, on machine words

`Dsig.CallTree.Authorization.Authorized` has clauses about public values: each identifier the
outbound request carries is 1 to 64 bytes of `[0-9A-Za-z_]` (`validId`), the action's amount is
the order's amount capped by the manifest's cap (`synth`), and the cap is below the policy
automaton's bound (`accepts_iff`). `dsig-calltree`'s build compiles this file by itself and links
these exports; `Dsig.CallTree.PublicDecisionSound` proves each of them is the clause it decides.
The Rust walks the bytes of an identifier and asks `idByte8` of each; it decides nothing else.

This file imports nothing, so that the build needs only the toolchain.
-/
namespace Dsig.CallTree.PublicDecision
set_option autoImplicit false

/-- Whether byte `b` may appear in an identifier: a digit, a letter or `_`. -/
@[export dww_calltree_id_byte]
def idByte8 (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

/-- Whether an identifier of `n` bytes has an allowed length: 1 through 64. -/
@[export dww_calltree_id_len]
def idLen64 (n : UInt64) : Bool := 0 < n && n ≤ 64

/-- The amount a synthesized action carries: the order's amount, at most the manifest's cap. -/
@[export dww_calltree_amount]
def amount64 (amount cap : UInt64) : UInt64 := min amount cap

/-- Whether a manifest's cap is below the policy automaton's bound, `2^24`. -/
@[export dww_calltree_cap_ok]
def capOk64 (cap : UInt64) : Bool := cap < 16777216

end Dsig.CallTree.PublicDecision
