-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenBookSound
import PanZk.Zkvm.SemVmTwistBooks
import PanZk.Zkvm.PancakeSemVmWeld

/-! The two memory books and the capability ring's book pass the source scan. This proves the layout and link
side conditions of `book_hidden_trace_sound`. Memory consistency itself belongs
to the Twist argument. -/

namespace PanZk.Zkvm.HiddenBooks

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmTwistBooks HiddenBookSound LaneWords

theorem twistVmBook_ok : BookOk twistVmBook := bookOk_of_ops _ (by kernel_decide)
theorem twistVmMuxBook_ok : BookOk twistVmMuxBook := bookOk_of_ops _ (by kernel_decide)
theorem pancakeCapRingBook_ok : BookOk PancakeSemVmWeld.pancakeCapRingBook := bookOk_of_ops _ (by kernel_decide)

/-- The read value fits at offset two, but the null flag at offset three does not. -/
#tooth tooth_short_twist_cell : ∀ cell : Nat,
    twRv cell < cell + 3 ∧ tidyOp (cell + 3) (.twistWr cell 0) = false ∧
    tidyOp (cell + 3) (.twistRd twRam cell 0 0) = false := by
  intro cell
  simp [tidyOp, twRv, twT]

#assert_std_axioms twistVmBook_ok twistVmMuxBook_ok pancakeCapRingBook_ok tooth_short_twist_cell

end PanZk.Zkvm.HiddenBooks
