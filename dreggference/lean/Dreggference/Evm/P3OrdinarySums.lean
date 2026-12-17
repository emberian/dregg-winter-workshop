-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinarySelectors
import Dreggference.Evm.P3OrdinaryForm

/-!
# The two forms of the ordinary tape are the sums over the graph

`P3OrdinaryTape` writes the matrix and the constant reading of a shape's
ordinary gates as polynomial forms over the inputs and nine equality
tables. This file proves, in every commutative ring of characteristic two
and for every shape meeting `Shape.Ok` whose sides and rows fit its tables
(`Shape.Bounded`), that evaluating them on the table values `tableVal S inp`
gives the plain sums over the shape's lists of `P3OrdinaryMeaning`:

* `matrixForm_eval`: `matrixForm S` is `matrixVal S`, the sum of `entryVal`
  over `entries`, at rows whose top bits are set;
* `constantForm_eval`: `constantForm S` is `constantVal S`, the sum of
  `constVal` over `constEntries` plus the value of the shape's `fixed` form,
  at the same rows.

For S03, `fixedForm_eval` evaluates its `fixed` form to `fixedVal`, and
`s03_bounded` gives the bounds from `P3S03Program.Layout`
(`entries_bounds`, `constEntries_bounds`). The optimizer's proposals enter
only through `Form.checked` (`Form.checked_eval`), the shift selectors
through their shape tests (`selector_eval`); the graph's lists and
`proposal` are never evaluated.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dreggference.Evm.P3S03Graph

variable {R : Type} [LawfulCommRing R]

/-- `Form.eval` of a sum and a product, as rewriting lemmas: `simp` and `rw`
use them through their proofs, so the kernel never unfolds `Form.eval` on a
form built from the graph. -/
theorem eval_add_form (ρ : Nat → Nat → R) (a b : Form) :
    (Form.add a b).eval ρ = add (a.eval ρ) (b.eval ρ) := by rw [Form.eval]

theorem eval_mul_form (ρ : Nat → Nat → R) (a b : Form) :
    (Form.mul a b).eval ρ = mul (a.eval ρ) (b.eval ρ) := by rw [Form.eval]

/-! ## Joining the three sides by powers of `gamma` -/

section Horner
variable {S : Shape} (inp : Nat → R)

/-- The terms of one side, grouped by their keys in order of first
appearance. -/
def sideSum {α β : Type} [BEq (Nat × β)] [DecidableEq β] (l : List α) (key : α → Nat × β)
    (g : α → R) (side : Nat) : R :=
  total ((((l.map key).eraseDups).filter (·.1 = side)).map fun k =>
    total ((l.filter fun a => key a = k).map g))

theorem gPow_zero : gPow S inp 0 = one := rfl
theorem gPow_one : gPow S inp 1 = inp S.gammaNode := rfl
theorem gPow_two : gPow S inp 2 = mul (inp S.gammaNode) (inp S.gammaNode) := rfl

/-- A sum of terms weighted by the power of `gamma` of their side is the
Horner combination of the three side sums, each grouped by key. -/
theorem horner_regroup {α β : Type} [BEq (Nat × β)] [LawfulBEq (Nat × β)] [DecidableEq β]
    (l : List α) (key : α → Nat × β) (g : α → R) (hk : ∀ a ∈ l, (key a).1 < 3) :
    total (l.map fun a => mul (gPow S inp (key a).1) (g a)) =
      add (sideSum l key g 0)
        (mul (inp S.gammaNode) (add (sideSum l key g 1) (mul (inp S.gammaNode) (sideSum l key g 2)))) := by
  rw [total_by_eraseDups key]
  have h1 : ∀ k ∈ (l.map key).eraseDups,
      total ((l.filter fun a => key a = k).map fun a => mul (gPow S inp (key a).1) (g a)) =
        mul (gPow S inp k.1) (total ((l.filter fun a => key a = k).map g)) := by
    intro k _
    rw [← total_map_mul_left]
    apply total_map_congr
    intro a ha
    rw [of_decide_eq_true (List.mem_filter.1 ha).2]
  rw [total_map_congr h1]
  have hK : ∀ k ∈ (l.map key).eraseDups, k.1 ∈ [0, 1, 2] := by
    intro k hk'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hk')
    have := hk a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [total_by_keys Prod.fst _ [0, 1, 2] (by decide) _ hK]
  have h2 : ∀ s ∈ [0, 1, 2],
      total ((((l.map key).eraseDups).filter fun k => k.1 = s).map fun k =>
        mul (gPow S inp k.1) (total ((l.filter fun a => key a = k).map g))) =
        mul (gPow S inp s) (sideSum l key g s) := by
    intro s _
    rw [sideSum, ← total_map_mul_left]
    apply total_map_congr
    intro k hk
    rw [of_decide_eq_true (List.mem_filter.1 hk).2]
  rw [total_map_congr h2]
  simp only [List.map_cons, List.map_nil, total_cons, total_nil, gPow_zero, gPow_one, gPow_two, add_zero,
    LawfulCommRing.one_mul, left_distrib, mul_assoc]

end Horner

/-- Every side of a shape is below three, and every row and word it reads
fits the row and word coordinates. -/
structure Shape.Bounded (S : Shape) : Prop where
  entries : ∀ e ∈ S.entries, e.1 < 3 ∧ e.2.2.1 < 2 ^ S.rowBits ∧ e.2.2.2 < 2 ^ S.wordBits
  consts : ∀ e ∈ S.constEntries, e.1 < 3 ∧ e.2.2 < 2 ^ S.rowBits

/-- `top` multiplies by the top coordinates' values. -/
theorem eval_top {S : Shape} (hS : S.Ok) (inp : Nat → R) (f : Form) :
    (top S f).eval (tableVal S inp) = topVal S inp (f.eval (tableVal S inp)) := by
  have hn : ∀ n ∈ S.topNodes, n ∈ S.uNodes ++ S.vNodes ++ [S.gammaNode] :=
    fun n hn => List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop hn))
  unfold top topVal
  generalize S.topNodes = l at hn
  induction l generalizing f with
  | nil => rfl
  | cons n l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ fun k hk => hn k (List.mem_cons_of_mem _ hk),
      eval_mul_form, eval_inp hS inp (hn n List.mem_cons_self)]

section Two
variable (two : ∀ x : R, add x x = zero)
include two

/-! ## The matrix -/

section Matrix
variable {S : Shape} (hS : S.Ok) (hB : S.Bounded) (inp : Nat → R)
include hS hB

omit hS hB in
/-- A key's matrix has the value of its plain sum, whether or not the
proposal for it was accepted. -/
theorem keyFormOf_eval (props : List ((Nat × Nat × Nat) × Form)) (ρ : Nat → Nat → R)
    (key : Nat × SlabShiftOp) : (keyFormOf S props key).eval ρ = (keyNaive S key).eval ρ := by
  unfold keyFormOf
  split
  · exact Form.checked_eval two _ _ _
  · rfl

omit two in
theorem keyNaive_eval (key : Nat × SlabShiftOp) :
    (keyNaive S key).eval (tableVal S inp) =
      total ((S.entries.filter fun e => (e.1, e.2.1) = key).map fun e =>
        mul (tab (rV S inp) e.2.2.1) (tab (sV S inp) e.2.2.2)) := by
  rw [keyNaive, eval_sum, List.map_map]
  apply total_map_congr
  intro e he
  have hb := hB.entries e (List.mem_filter.1 he).1
  exact mono_eval hS inp hb.2.1 hb.2.2

/-- **One key of the matrix**: `Σ R[row] S[word]` over the entries with
that (side, shift). -/
theorem keyForm_eval (props : List ((Nat × Nat × Nat) × Form)) (key : Nat × SlabShiftOp) :
    (keyFormOf S props key).eval (tableVal S inp) =
      total ((S.entries.filter fun e => (e.1, e.2.1) = key).map fun e =>
        mul (tab (rV S inp) e.2.2.1) (tab (sV S inp) e.2.2.2)) := by
  rw [keyFormOf_eval two, keyNaive_eval hS hB inp]

/-- **The matrix reading of the ordinary gates**: `matrixForm` evaluates to
the sum of `entryVal` over every (side, shift, row, word) an ordinary gate
side reads, times the two top row coordinates. -/
theorem matrixForm_eval : (matrixForm S).eval (tableVal S inp) = matrixVal S inp := by
  have hside : ∀ side : Nat,
      (Form.sum (((keys S).filter (·.1 = side)).map fun k =>
        Form.mul (selector S k.2) (keyFormOf S (proposal S) k))).eval (tableVal S inp) =
        sideSum S.entries (fun e => (e.1, e.2.1))
          (fun e => mul (shiftVal S inp e.2.1) (mul (tab (rV S inp) e.2.2.1) (tab (sV S inp) e.2.2.2)))
          side := by
    intro side
    rw [eval_sum, List.map_map, sideSum, keys]
    apply total_map_congr
    intro k _
    rw [Function.comp_apply, eval_mul_form, selector_eval two hS, keyForm_eval two hS hB inp,
      ← total_map_mul_left]
    apply total_map_congr
    intro e he
    rw [← of_decide_eq_true (List.mem_filter.1 he).2]
  have hr := horner_regroup (S := S) inp S.entries (fun e => (e.1, e.2.1))
    (fun e => mul (shiftVal S inp e.2.1) (mul (tab (rV S inp) e.2.2.1) (tab (sV S inp) e.2.2.2)))
    (fun e he => (hB.entries e he).1)
  rw [matrixForm, eval_top hS]
  simp only [horner, eval_add_form, eval_mul_form]
  rw [hside 0, hside 1, hside 2, eval_gamma hS, matrixVal,
    show total (S.entries.map (entryVal S inp)) = _ from hr]

end Matrix

/-! ## The constant -/

section Constant
variable {S : Shape} (hS : S.Ok) (inp : Nat → R)
include hS

/-- The rows of one side constant: `Σ R[row]`, whether the proposal was
accepted or not. -/
theorem rowsForm_eval (rows : List Nat) (h : ∀ i ∈ rows, i < 2 ^ S.rowBits) :
    (rowsForm rows).eval (tableVal S inp) = total (rows.map (tab (rV S inp))) := by
  rw [rowsForm, Form.checked_eval two, eval_sum, List.map_map]
  apply total_map_congr
  intro i hi
  have hi' := h i hi
  have := hS.rowBits
  show mul (tableVal S inp tHiR (i >>> 7)) (tableVal S inp tLow7 (i % 128)) = _
  have e : (2 : Nat) ^ 7 = 128 := rfl
  rw [Nat.shiftRight_eq_div_pow, tableVal_tHiR hS inp (div_pow_lt hi' hS.rowBits), e,
    tableVal_tLow7 hS inp (by omega), tab_split (rV S inp) 7 (by rw [rV_length hS]; omega), e]
  exact mul_comm _ _

/-- The weight of a constant word: its set bits on the bit weights of `u[0:6]`. -/
theorem constSel_eval (c : BitVec 64) : (constSel c).eval (tableVal S inp) = wordVal S inp c := by
  unfold constSel wordVal
  split
  · next h =>
    subst h
    have hb : ∀ b ∈ List.range 64,
        mul (bitVal ((BitVec.allOnes 64).getLsbD b)) (tab (uLoV S inp) b) = tab (uLoV S inp) b := by
      intro b hb
      rw [BitVec.getLsbD_allOnes, decide_eq_true (List.mem_range.1 hb)]
      exact LawfulCommRing.one_mul _
    rw [total_map_congr hb, show (64 : Nat) = 2 ^ (uLoV S inp).length by rw [uLoV_length hS], sum_tab two]
    rfl
  · rw [eval_sum, List.map_map, total_filter]
    apply total_map_congr
    intro b hb
    have hb := List.mem_range.1 hb
    cases hc : c.getLsbD b
    · exact (LawfulCommRing.zero_mul _).symm
    · show tableVal S inp tU b = _
      rw [tableVal_tU hS inp hb]
      exact (LawfulCommRing.one_mul _).symm

omit hS in
theorem belowRev_eval (ρ : Nat → Nat → R) : ∀ (ys : List Form) (n : Nat), n ≤ 2 ^ ys.length →
    (belowRev ys n).eval ρ = total ((List.range n).map (tab (ys.map (Form.eval ρ)).reverse))
  | [], n, h => by
    unfold belowRev
    by_cases h0 : n = 0
    · subst h0; rfl
    · rw [ite_eq_right h0]
      have : n = 1 := by simp at h; omega
      subst this
      show one = add (tab [] 0) zero
      rw [add_zero]; rfl
  | x :: xs, n, h => by
    have hl : ((xs.map (Form.eval ρ)).reverse).length = xs.length := by simp
    have h' : n ≤ 2 * 2 ^ xs.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm] at h; exact h
    rw [belowRev, List.map_cons, List.reverse_cons]
    by_cases h0 : n = 0
    · subst h0; rfl
    rw [ite_eq_right h0]
    by_cases hb : 2 ^ xs.length ≤ n
    · rw [ite_eq_left hb]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [Nat.add_sub_cancel_left]
      simp only [Form.eval]
      rw [belowRev_eval ρ xs m (by omega), total_range_add]
      have lo : ∀ i ∈ List.range (2 ^ xs.length),
          tab ((xs.map (Form.eval ρ)).reverse ++ [x.eval ρ]) i =
            mul (tab (xs.map (Form.eval ρ)).reverse i) (add one (x.eval ρ)) := by
        intro i hi
        exact tab_snoc_lo _ _ (by rw [hl]; exact List.mem_range.1 hi)
      have hi : ∀ i ∈ List.range m,
          tab ((xs.map (Form.eval ρ)).reverse ++ [x.eval ρ]) (2 ^ xs.length + i) =
            mul (tab (xs.map (Form.eval ρ)).reverse i) (x.eval ρ) := by
        intro i hi
        have := tab_snoc_hi (x.eval ρ) (xs.map (Form.eval ρ)).reverse
          (i := i) (by rw [hl]; have := List.mem_range.1 hi; omega)
        rw [hl] at this
        exact this
      rw [total_map_congr lo, total_map_congr hi, total_map_mul_right, total_map_mul_right,
        show 2 ^ xs.length = 2 ^ ((xs.map (Form.eval ρ)).reverse).length by rw [hl], sum_tab two,
        LawfulCommRing.one_mul, mul_comm _ (x.eval ρ)]
    · rw [ite_eq_right hb]
      simp only [Form.eval]
      rw [belowRev_eval ρ xs n (by omega)]
      have lo : ∀ i ∈ List.range n,
          tab ((xs.map (Form.eval ρ)).reverse ++ [x.eval ρ]) i =
            mul (tab (xs.map (Form.eval ρ)).reverse i) (add one (x.eval ρ)) := by
        intro i hi
        exact tab_snoc_lo _ _ (by rw [hl]; have := List.mem_range.1 hi; omega)
      rw [total_map_congr lo, total_map_mul_right, mul_comm]

omit hS in
/-- `below pt n` is the sum of the weights of the indices below `n`. -/
theorem below_eval (ρ : Nat → Nat → R) (pt : List Form) (n : Nat) (h : n ≤ 2 ^ pt.length) :
    (below pt n).eval ρ = total ((List.range n).map (tab (pt.map (Form.eval ρ)))) := by
  rw [below, belowRev_eval two ρ _ n (by rwa [List.length_reverse]), List.map_reverse,
    List.reverse_reverse]

omit two hS in
theorem length_pairUp : ∀ vs : List Form, (pairUp vs).length = (vs.length + 1) / 2
  | _ :: _ :: rest => by
    rw [pairUp, List.length_cons, length_pairUp rest, List.length_cons, List.length_cons]
    omega
  | [_] => by simp [pairUp]
  | [] => by simp [pairUp]

omit two hS in
/-- Entry `k` of a folded level: `a + t (a + b)` of entries `2k` and `2k + 1`,
zero past the end. -/
theorem getD_pairUp (ρ : Nat → Nat → R) (t : Form) (g : Form × Form → Form)
    (hg : ∀ a b : Form, (g (a, b)).eval ρ =
      add (a.eval ρ) (mul (t.eval ρ) (add (a.eval ρ) (b.eval ρ)))) :
    ∀ (vs : List Form) (k : Nat), (((pairUp vs).map g).getD k .zero).eval ρ =
      add ((vs.getD (2 * k) .zero).eval ρ)
        (mul (t.eval ρ) (add ((vs.getD (2 * k) .zero).eval ρ) ((vs.getD (2 * k + 1) .zero).eval ρ)))
  | a :: b :: rest, 0 => hg a b
  | a :: b :: rest, k + 1 => by
    rw [pairUp, List.map_cons, List.getD_cons_succ, getD_pairUp ρ t g hg rest k,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega, show 2 * k + 1 + 1 + 1 = 2 * k + 1 + 1 + 1 from rfl,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
  | [a], 0 => hg a .zero
  | [a], k + 1 => by
    rw [pairUp, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_nil,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_nil, List.getD_nil]
    show zero = add zero (mul _ (add zero zero))
    rw [add_zero, mul_zero, add_zero]
  | [], k => by
    rw [pairUp, List.map_nil, List.getD_nil, List.getD_nil, List.getD_nil]
    show zero = add zero (mul _ (add zero zero))
    rw [add_zero, mul_zero, add_zero]

omit two hS in
/-- `foldForm ts vs` is the multilinear extension of `vs` at `ts`:
`Σ_i T[i] vs[i]`, the missing entries zero. -/
theorem foldForm_eval (ρ : Nat → Nat → R) : ∀ (ts vs : List Form), vs.length ≤ 2 ^ ts.length →
    (foldForm ts vs).eval ρ = total ((List.range (2 ^ ts.length)).map fun i =>
      mul (tab (ts.map (Form.eval ρ)) i) ((vs.getD i .zero).eval ρ))
  | [], vs, h => by
    rw [foldForm]
    show _ = add (mul (tab [] 0) ((vs.getD 0 .zero).eval ρ)) zero
    rw [add_zero, tab_nil, LawfulCommRing.one_mul]
    cases vs <;> rfl
  | t :: ts, vs, h => by
    have h' : vs.length ≤ 2 * 2 ^ ts.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm] at h; exact h
    rw [foldForm, foldForm_eval ρ ts _ (by rw [List.length_map, length_pairUp]; omega),
      List.map_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ ts.length) 2, total_range_double]
    apply total_map_congr
    intro k _
    rw [getD_pairUp ρ t _ (fun _ _ => rfl), tab_even, tab_odd]
    simp only [left_distrib, right_distrib, LawfulCommRing.one_mul]
    ac_rfl

omit two in
theorem rForms_drop (n : Nat) :
    ((rForms S).drop n).map (Form.eval (tableVal S inp)) = (rV S inp).drop n := by
  rw [List.map_drop, rForms_eval hS]

omit two in
theorem rForms_take (n : Nat) :
    ((rForms S).take n).map (Form.eval (tableVal S inp)) = (rV S inp).take n := by
  rw [List.map_take, rForms_eval hS]

end Constant

section S03
variable (inp : Nat → R)

omit two in
theorem rowForms_drop (n : Nat) :
    (rowForms.drop n).map (Form.eval (tableVal s03 inp)) = (rV s03 inp).drop n :=
  rForms_drop s03_ok inp n

omit two in
theorem rowForms_take (n : Nat) :
    (rowForms.take n).map (Form.eval (tableVal s03 inp)) = (rV s03 inp).take n :=
  rForms_take s03_ok inp n

/-- **The fixed gates**: the all-ones left sides of the copies and of the
statement and zero gates, and the projected statement words on the right
sides of the statement gates. -/
theorem fixedForm_eval (lay : P3S03Program.Layout) : fixedForm.eval (tableVal s03 inp) = fixedVal inp := by
  have hg : (P3OrdinaryTape.inp gammaNode).eval (tableVal s03 inp) = inp s03.gammaNode :=
    eval_gamma s03_ok inp
  have lay' : copies.length ≤ 512 := lay
  have hc : copyRow = 4096 := rfl
  have hp : publicRow = 4608 := rfl
  have e9 : (2 : Nat) ^ 9 = 512 := rfl
  have e6 : (2 : Nat) ^ 6 = 64 := rfl
  have l9 : (rowForms.take 9).length = 9 := by decide
  have l6 : (rowForms.take 6).length = 6 := by decide
  -- the copies
  have hcp : mul ((rowSel rowForms copyRow 9).eval (tableVal s03 inp))
      ((below (rowForms.take 9) copies.length).eval (tableVal s03 inp)) =
      total ((List.range copies.length).map fun i => tab (rV s03 inp) (copyRow + i)) := by
    rw [eval_rowSel, below_eval two _ _ _ (by rw [l9, e9]; exact lay'), rowForms_drop, rowForms_take,
      ← total_map_mul_left]
    apply total_map_congr
    intro i hi
    have hi := List.mem_range.1 hi
    rw [tab_split (rV s03 inp) 9 (by rw [rV_length s03_ok]; decide) (copyRow + i), e9, hc,
      show (4096 + i) % 512 = i by omega, show (4096 + i) / 512 = 4096 / 512 by omega]
    exact mul_comm _ _
  -- the statement and zero gates
  have hpub : ∀ i, i < 64 → tab (rV s03 inp) (publicRow + i) =
      mul (tab ((rV s03 inp).drop 6) (publicRow / 2 ^ 6)) (tab ((rV s03 inp).take 6) i) := by
    intro i hi
    rw [tab_split (rV s03 inp) 6 (by rw [rV_length s03_ok]; decide) (publicRow + i), e6, hp,
      show (4608 + i) % 64 = i by omega, show (4608 + i) / 64 = 4608 / 64 by omega]
    exact mul_comm _ _
  have hfix : mul ((rowSel rowForms publicRow 6).eval (tableVal s03 inp))
      ((below (rowForms.take 6) 45).eval (tableVal s03 inp)) =
      total ((List.range 45).map fun i => tab (rV s03 inp) (publicRow + i)) := by
    rw [eval_rowSel, below_eval two _ _ _ (by rw [l6]; decide), rowForms_drop, rowForms_take,
      ← total_map_mul_left]
    apply total_map_congr
    intro i hi
    exact (hpub i (by have := List.mem_range.1 hi; omega)).symm
  -- the statement words
  have hw : ∀ i, i < 64 → ((pubNodes.map P3OrdinaryTape.inp).getD i .zero).eval (tableVal s03 inp) =
      if i < 44 then inp (48 + i) else zero := by
    intro i hi
    by_cases h : i < 44
    · rw [ite_eq_left h, pubNodes, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range h]
      exact (tableVal_input s03_ok inp (show i + 48 < 92 by omega)).trans (congrArg inp (Nat.add_comm i 48))
    · rw [ite_eq_right h, pubNodes, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by rw [List.length_range]; omega)]
      rfl
  have hfold : (foldForm (rowForms.take 6) (pubNodes.map P3OrdinaryTape.inp)).eval (tableVal s03 inp) =
      total ((List.range 44).map fun i => mul (tab ((rV s03 inp).take 6) i) (inp (48 + i))) := by
    rw [foldForm_eval _ _ _ (by rw [l6]; decide), l6, rowForms_take, e6,
      show (64 : Nat) = 44 + 20 from rfl, total_range_add]
    rw [total_map_zero (List.range 20) _ fun i hi => by
        have := List.mem_range.1 hi
        rw [hw (44 + i) (by omega), ite_eq_right (by omega), mul_zero],
      add_zero]
    apply total_map_congr
    intro i hi
    have := List.mem_range.1 hi
    rw [hw i (by omega), ite_eq_left this]
  have hstat : total ((List.range 44).map fun i => mul (tab (rV s03 inp) (publicRow + i)) (inp (48 + i))) =
      mul (tab ((rV s03 inp).drop 6) (publicRow / 2 ^ 6))
        (total ((List.range 44).map fun i => mul (tab ((rV s03 inp).take 6) i) (inp (48 + i)))) := by
    rw [← total_map_mul_left]
    apply total_map_congr
    intro i hi
    rw [hpub i (by have := List.mem_range.1 hi; omega), mul_assoc]
  simp only [fixedForm, eval_add_form, eval_mul_form]
  rw [hcp, hfix, hfold, hg, fixedVal, hstat, gPow_two, eval_rowSel, rowForms_drop]
  ac_rfl

end S03

/-- **The constant reading of the ordinary gates**: `constantForm S`
evaluates to the sum of `constVal` over every nonzero literal side constant
plus the value of the shape's `fixed` form, times the top coordinates. -/
theorem constantForm_eval {S : Shape} (hS : S.Ok) (hB : S.Bounded) (inp : Nat → R) :
    (constantForm S).eval (tableVal S inp) = constantVal S inp (S.fixed.eval (tableVal S inp)) := by
  have hside : ∀ side : Nat,
      (Form.sum (((constKeys S).filter (·.1 = side)).map fun k =>
        Form.mul (rowsForm ((S.constEntries.filter fun e => (e.1, e.2.1) = k).map (·.2.2)))
          (constSel k.2))).eval (tableVal S inp) =
        sideSum S.constEntries (fun e => (e.1, e.2.1))
          (fun e => mul (tab (rV S inp) e.2.2) (wordVal S inp e.2.1)) side := by
    intro side
    rw [eval_sum, List.map_map, sideSum, constKeys]
    apply total_map_congr
    intro k _
    rw [Function.comp_apply, eval_mul_form, rowsForm_eval two hS inp _ (fun i hi => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
        exact (hB.consts e (List.mem_filter.1 he).1).2),
      constSel_eval two hS inp, List.map_map, ← total_map_mul_right]
    apply total_map_congr
    intro e he
    rw [← of_decide_eq_true (List.mem_filter.1 he).2]
    rfl
  have hr := horner_regroup (S := S) inp S.constEntries (fun e => (e.1, e.2.1))
    (fun e => mul (tab (rV S inp) e.2.2) (wordVal S inp e.2.1))
    (fun e he => (hB.consts e he).1)
  rw [constantForm, eval_top hS]
  simp only [horner, eval_add_form, eval_mul_form]
  rw [hside 0, hside 1, hside 2, eval_gamma hS, constantVal,
    show total (S.constEntries.map (constVal S inp)) = _ from hr]

omit two in
/-- The S03 sides are below three and its rows and words fit the tables, by
`P3S03Program.Layout`. -/
theorem s03_bounded (lay : P3S03Program.Layout) : s03.Bounded := by
  have h14 : 2 ^ s03.rowBits = 16384 := by decide
  have h16 : 2 ^ s03.wordBits = 65536 := by decide
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [h14, h16]
    exact entries_bounds lay e he
  · rw [h14]
    have hc : s03.constEntries = constEntries := by simp only [s03]
    rw [hc] at he
    have := constEntries_bounds e he
    exact ⟨this.1, Nat.lt_trans this.2 (by decide)⟩

/-- `constantForm_eval` for S03, its `fixed` form evaluated to `fixedVal`. -/
theorem constantForm_s03 (inp : Nat → R) (lay : P3S03Program.Layout) :
    (constantForm s03).eval (tableVal s03 inp) = constantVal s03 inp (fixedVal inp) := by
  rw [constantForm_eval two s03_ok (s03_bounded lay) inp]
  exact congrArg (constantVal s03 inp) (fixedForm_eval two inp lay)

end Two

#assert_std_axioms matrixForm_eval constantForm_eval constantForm_s03 s03_bounded

end Dreggference.Evm.P3OrdinaryTape
