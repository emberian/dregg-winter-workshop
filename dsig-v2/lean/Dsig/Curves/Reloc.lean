-- SPDX-License-Identifier: AGPL-3.0-or-later
namespace Dsig.Curves

/-- Field and word programs redirect input reads through `ins`. Every later read
uses the same offset into `out`, including reads past its end that return `d`. -/
theorem getD_relocReg {α : Type} {ins : List Nat} {vs out : List α}
    (hn : ∀ i ∈ ins, i < vs.length) (r : Nat) (d : α) :
    (vs ++ out).getD (if r < ins.length then ins.getD r 0 else vs.length + (r - ins.length)) d =
      (ins.map (fun i => vs.getD i d) ++ out).getD r d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : r < ins.length
  · rw [if_pos h]
    have hlt : ins[r] < vs.length := hn _ (List.getElem_mem h)
    simp only [List.getElem?_eq_getElem h, Option.getD_some]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [if_neg h, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    simp

end Dsig.Curves
