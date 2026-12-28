import Dsig.Sheetpan.Pool
import Dsig.Sheetpan.WeightSound

/-!
# `Dsig.Sheetpan.PoolSound`: the pooled rows run on the tables' own values

`head_sigmas`, `last_claim` and `weight_in`: the cells that `Forest.head`
combines and checks hold each table's claim, the claim after the last round
and each table's weight. `head_rows`: a table that satisfies `Pool.head`
satisfies `Forest.head`, whose theorems are in `ForestSound`.
`fibers_combined`: the slot that the second fiber is compared with holds
`sum_(i < n) e_i F_i`, `e_i` the index weights and `F_i` table `i`'s fold in
its own segment.
-/

namespace Dsig.Sheetpan.PoolSound

open Lean.Grind
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Pool
open Dsig.Sheetpan.Forest (P v)
open Dsig.Sheetpan.ForestSound (sumTo sumTo_congr g X Y fib)
open Dsig.Sheetpan.FibersSound (E reading lawful instE bySched_eval)
open Dsig.Sheetpan.WeightSound (at')

set_option autoImplicit false

attribute [local instance] instE

theorem carry_eq {seg : Nat → Seg} {ps env : List Nat} {src base stride dst target step n : Ex} {copy : Bool}
    (h : ((carry src base stride dst target step n copy).inst ps env).Holds seg) (i : Nat) (hi : i < n.eval ps env) :
    at' (seg (dst.eval ps env)) (target.eval ps env + i * 2 ^ step.eval ps env) =
      at' (seg (src.eval ps env)) (base.eval ps env + i * 2 ^ stride.eval ps env) := by
  have w : ∀ j, j < 5 → seg (dst.eval ps env) (target.eval ps env + i * 2 ^ step.eval ps env + j) =
      seg (src.eval ps env) (base.eval ps env + i * 2 ^ stride.eval ps env + j) := fun j hj =>
    (h i hi (j, j) (by
      show (j, j) ∈ (ofList _).eval pairInst _ _
      rw [eval_ofList, List.map_map]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)).symm
  have w0 := w 0 (by decide)
  simp only [Nat.add_zero] at w0
  simp only [at', w0, w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide)]

section
variable {seg : Nat → Seg} {ps : List Nat}

/-- **The other tables' claims.** The cell of `sigma_i` that `Forest.head`
    combines holds the element at the word the parameters name in table `i`. -/
theorem head_sigmas (h : (head.piece ps).Holds reading seg) (i : Nat) (h1 : 1 ≤ i) (hi : i < 2 ^ g ps 0) :
    at' (seg 0) (8 * g ps (5 + 3 * g ps 0 + 2 * i)) =
      at' (seg i) (g ps (5 + 3 * g ps 0 + 2 * 2 ^ g ps 0 + i)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have l := h.2 (sigmaIn.inst ps [j]) (List.mem_filterMap.2 ⟨.link (sigmaIn.inst ps [j]), by
    simp only [head, Tmpl.piece, Many.eval, List.mem_append, List.mem_flatMap, List.mem_range]
    exact .inl ⟨j, by show j < 1 * 2 ^ g ps 0 - 1; omega, List.mem_singleton_self _⟩, rfl⟩)
  have e := carry_eq l 0 Nat.zero_lt_one
  simp only [Nat.zero_mul, Nat.add_zero] at e
  have e : at' (seg 0) (8 * g ps (5 + 3 * g ps 0 + 2 * (j + 1))) =
    at' (seg (j + 1)) (g ps (5 + 3 * g ps 0 + 2 * (1 * 2 ^ g ps 0) + (j + 1))) := e
  rwa [Nat.one_mul] at e

theorem head_rows (h : (head.piece ps).Holds reading seg) : (Forest.head.piece ps).Holds reading seg := by
  have sub : ∀ x ∈ (Forest.head.piece ps).items, x ∈ (head.piece ps).items := fun x hx => by
    simp only [head, Tmpl.piece, Many.eval, List.mem_append]; exact .inr hx
  refine ⟨fun r hr => ?_, fun l hl => ?_⟩
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hr
    exact h.1 r (List.mem_filterMap.2 ⟨x, sub x hx, e⟩)
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hl
    exact h.2 l (List.mem_filterMap.2 ⟨x, sub x hx, e⟩)

theorem last_claim {a b : Nat} (h : (last.piece [a, b]).Holds reading seg) : at' (seg 0) (8 * b) = at' (seg 0) (8 * a) := by
  have e := carry_eq (h.2 _ (List.mem_singleton_self _)) 0 Nat.zero_lt_one
  simp only [Nat.zero_mul, Nat.add_zero] at e
  exact e

/-- **A table's weight**, from the cell where `Weight.weight` leaves it. -/
theorem weight_in {port sel : Nat} (h2 : sel < 2) (h : (weightIn.piece [port, sel]).Holds reading seg) :
    at' (seg 1) (8 * port) = at' (seg 0) (Weight.globalWord (Weight.dim (.of sel))) := by
  have l := h.2 ((carry 0 (.lit (Weight.globalWord (Weight.dim (.of sel)))) 3 1 (8 * P 0) 3 1 false).inst [port, sel] [])
    (List.mem_filterMap.2 ⟨.link _, by
      simp only [weightIn, Tmpl.piece]
      rw [bySched_eval _ _ _ _ _ (by exact h2)]; exact List.mem_singleton_self _, rfl⟩)
  have e := carry_eq l 0 Nat.zero_lt_one
  simp only [Nat.zero_mul, Nat.add_zero] at e
  exact e

/-- **The combined fold.** `n = p1` tables, `p4` the fold's slot, `p7` the word
    of `e_0` in segment `n`, and lanes of `2 ^ p(8 + i)` words in table `i`. -/
theorem fibers_combined (hn : 1 ≤ g ps 1) (h0 : g ps 8 = 11) (h : (fibers.piece ps).Holds reading seg)
    (q : Nat) (hq : q < g ps 0) :
    at' (seg 0) (8 * (g ps 6 + g ps 1 - 1) + q * 2 ^ 11) =
      sumTo (fun i => at' (seg (g ps 1)) (g ps 7 + i * 8) * at' (seg i) (8 * g ps 4 + q * 2 ^ g ps (8 + i))) (g ps 1) := by

  have link : ∀ l : Link, .link l ∈ (fibers.piece ps).items → l.Holds seg := fun l hl =>
    h.2 _ (List.mem_filterMap.2 ⟨_, hl, rfl⟩)
  have rows : (Forest.fibers.piece ps).Holds reading seg := by
    have sub : ∀ x ∈ (Forest.fibers.piece ps).items, x ∈ (fibers.piece ps).items := fun x hx => by
      simp only [fibers, Tmpl.piece, Many.eval, List.mem_append]; exact .inr (.inr hx)
    refine ⟨fun r hr => ?_, fun l hl => ?_⟩
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hr
      exact h.1 r (List.mem_filterMap.2 ⟨x, sub x hx, e⟩)
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hl
      exact h.2 l (List.mem_filterMap.2 ⟨x, sub x hx, e⟩)
  have s := ForestSound.fibers_sound lawful seg rfl hn rows q hq
  have y : ∀ l i, Y reading (seg 0) l i = at' (seg 0) ((l * 2 ^ 8 + i) * 8) := fun _ _ => rfl
  rw [y] at s
  rw [show 8 * (g ps 6 + g ps 1 - 1) + q * 2 ^ 11 = (q * 2 ^ 8 + (g ps 6 + g ps 1 - 1)) * 8 by omega, s]
  refine sumTo_congr fun i hi => ?_
  have hw := carry_eq (link (indexIn.inst ps []) (by
    simp only [fibers, Tmpl.piece, Many.eval, List.mem_append]
    exact .inr (.inl (List.mem_singleton_self _)))) i hi
  have hw : at' (seg 0) (8 * (256 * g ps 2 + g ps 3) + i * 2 ^ 3) = at' (seg (g ps 1)) (g ps 7 + i * 2 ^ 3) := hw
  rw [y, show (g ps 2 * 2 ^ 8 + (g ps 3 + i)) * 8 = 8 * (256 * g ps 2 + g ps 3) + i * 2 ^ 3 by omega, hw]
  congr 1
  cases i with
  | zero =>
    show Y reading (seg 0) q (g ps 4) = _
    rw [y, h0]; congr 1; omega
  | succ j =>
    have hf := carry_eq (link (foldsIn.inst ps [j]) (by
      simp only [fibers, Tmpl.piece, Many.eval, List.mem_append, List.mem_flatMap, List.mem_range]
      exact .inl ⟨j, by show j < g ps 1 - 1; omega, List.mem_singleton_self _⟩)) q hq
    have hf : at' (seg 0) (8 * (g ps 5 + j) + q * 2 ^ 11) = at' (seg (j + 1)) (8 * g ps 4 + q * 2 ^ g ps (8 + (j + 1))) := hf
    rw [← hf]
    show fib reading (seg 0) ps (j + 1) q = _
    rw [fib, if_neg (by omega), y, show g ps 5 + (j + 1) - 1 = g ps 5 + j by omega,
      show (q * 2 ^ 8 + (g ps 5 + j)) * 8 = 8 * (g ps 5 + j) + q * 2 ^ 11 by omega]

end

#assert_std_axioms head_sigmas head_rows last_claim weight_in fibers_combined

end Dsig.Sheetpan.PoolSound
