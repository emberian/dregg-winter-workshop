-- SPDX-License-Identifier: AGPL-3.0-or-later
/-! Scalar decisions used in custody::crossing_of and Custody::new.
The crate links these exports without a Lean runtime. SettleV3Kernel
relates them to EntersAs, Taken and the kernel queue. -/

namespace PanZk.Zkvm.SolanaSquared.Book

@[export dww_custody_kind]
def custodyKind (a b c d decimals : UInt64) : UInt64 :=
  if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 0 else (decimals <<< 8) ||| 5

@[export dww_custody_in_order]
def custodyInOrder (expected seq posted ref : UInt64) : Bool :=
  decide (seq = expected ∧ posted ≤ ref)

end PanZk.Zkvm.SolanaSquared.Book
