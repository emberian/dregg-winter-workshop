-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinarySelectors
import Dreggference.Evm.P3OrdinaryForm

/-!
# The two forms of the ordinary tape are the sums over the graph

`P3OrdinaryTape` writes the matrix and the constant reading of the ordinary
S03 gates as polynomial forms over the inputs and nine equality tables.
This file proves, in every commutative ring of characteristic two, that
evaluating them on the table values `tableVal inp` gives the plain sums over
the compiler's lists of `P3OrdinaryMeaning`:

* `matrixForm_eval`: `matrixForm` is `matrixVal`, the sum of `entryVal` over
  `entries`, at rows whose two top bits are set;
* `constantForm_eval`: `constantForm` is `constantVal`, the sum of
  `constVal` over `constEntries` plus `fixedVal`, at the same rows.

The optimizer's proposals enter only through `Form.checked`
(`Form.checked_eval`), the shift selectors through their shape tests
(`selector_eval`), and the graph only through `P3S03Program.Layout` and the
bounds it implies (`entries_bounds`, `constEntries_bounds`); `words`,
`copies` and `proposal` are never evaluated.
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
variable (inp : Nat → R)

/-- The terms of one side, grouped by their keys in order of first
appearance. -/
def sideSum {α β : Type} [BEq (Nat × β)] [DecidableEq β] (l : List α) (key : α → Nat × β)
    (g : α → R) (side : Nat) : R :=
  total ((((l.map key).eraseDups).filter (·.1 = side)).map fun k =>
    total ((l.filter fun a => key a = k).map g))

theorem gPow_zero : gPow inp 0 = one := rfl
theorem gPow_one : gPow inp 1 = inp gammaNode := rfl
theorem gPow_two : gPow inp 2 = mul (inp gammaNode) (inp gammaNode) := rfl

/-- A sum of terms weighted by the power of `gamma` of their side is the
Horner combination of the three side sums, each grouped by key. -/
theorem horner_regroup {α β : Type} [BEq (Nat × β)] [LawfulBEq (Nat × β)] [DecidableEq β]
    (l : List α) (key : α → Nat × β) (g : α → R) (hk : ∀ a ∈ l, (key a).1 < 3) :
    total (l.map fun a => mul (gPow inp (key a).1) (g a)) =
      add (sideSum l key g 0)
        (mul (inp gammaNode) (add (sideSum l key g 1) (mul (inp gammaNode) (sideSum l key g 2)))) := by
  rw [total_by_eraseDups key]
  have h1 : ∀ k ∈ (l.map key).eraseDups,
      total ((l.filter fun a => key a = k).map fun a => mul (gPow inp (key a).1) (g a)) =
        mul (gPow inp k.1) (total ((l.filter fun a => key a = k).map g)) := by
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
        mul (gPow inp k.1) (total ((l.filter fun a => key a = k).map g))) =
        mul (gPow inp s) (sideSum l key g s) := by
    intro s _
    rw [sideSum, ← total_map_mul_left]
    apply total_map_congr
    intro k hk
    rw [of_decide_eq_true (List.mem_filter.1 hk).2]
  rw [total_map_congr h2]
  simp only [List.map_cons, List.map_nil, total_cons, total_nil, gPow_zero, gPow_one, gPow_two, add_zero,
    LawfulCommRing.one_mul, left_distrib, mul_assoc]

theorem eval_gamma : gamma.eval (tableVal inp) = inp gammaNode := tableVal_input inp (by decide)

end Horner

section Two
variable (two : ∀ x : R, add x x = zero)
include two

/-! ## The matrix -/

section Matrix
variable (inp : Nat → R) (lay : P3S03Program.Layout)
include lay

omit lay in
/-- A key's matrix has the value of its plain sum, whether or not the
proposal for it was accepted. -/
theorem keyFormOf_eval (props : List ((Nat × Nat × Nat) × Form)) (ρ : Nat → Nat → R)
    (key : Nat × SlabShiftOp) : (keyFormOf props key).eval ρ = (keyNaive key).eval ρ := by
  unfold keyFormOf
  split
  · exact Form.checked_eval two _ _ _
  · rfl

omit two in
theorem keyNaive_eval (key : Nat × SlabShiftOp) :
    (keyNaive key).eval (tableVal inp) =
      total ((entries.filter fun e => (e.1, e.2.1) = key).map fun e =>
        mul (tab (rV inp) e.2.2.1) (tab (sV inp) e.2.2.2)) := by
  rw [keyNaive, eval_sum, List.map_map]
  apply total_map_congr
  intro e he
  have hb := entries_bounds lay e (List.mem_filter.1 he).1
  exact mono_eval inp hb.2.1 hb.2.2

/-- **One key of the matrix**: `Σ R[row] S[word]` over the entries with
that (side, shift). -/
theorem keyForm_eval (key : Nat × SlabShiftOp) :
    (keyForm key).eval (tableVal inp) =
      total ((entries.filter fun e => (e.1, e.2.1) = key).map fun e =>
        mul (tab (rV inp) e.2.2.1) (tab (sV inp) e.2.2.2)) := by
  rw [keyForm, keyFormOf_eval two, keyNaive_eval inp lay]

/-- **The matrix reading of the ordinary gates**: `matrixForm` evaluates to
the sum of `entryVal` over every (side, shift, row, word) an ordinary gate
side reads, times the two top row coordinates. -/
theorem matrixForm_eval : matrixForm.eval (tableVal inp) = matrixVal inp := by
  have hside : ∀ side : Nat,
      (Form.sum ((keys.filter (·.1 = side)).map fun k => Form.mul (selector k.2) (keyForm k))).eval
          (tableVal inp) =
        sideSum entries (fun e => (e.1, e.2.1))
          (fun e => mul (shiftVal inp e.2.1) (mul (tab (rV inp) e.2.2.1) (tab (sV inp) e.2.2.2))) side := by
    intro side
    rw [eval_sum, List.map_map, sideSum, keys]
    apply total_map_congr
    intro k _
    rw [Function.comp_apply, eval_mul_form, selector_eval two, keyForm_eval two inp lay,
      ← total_map_mul_left]
    apply total_map_congr
    intro e he
    rw [← of_decide_eq_true (List.mem_filter.1 he).2]
  have hr := horner_regroup inp entries (fun e => (e.1, e.2.1))
    (fun e => mul (shiftVal inp e.2.1) (mul (tab (rV inp) e.2.2.1) (tab (sV inp) e.2.2.2)))
    (fun e he => (entries_bounds lay e he).1)
  simp only [matrixForm, top, horner, eval_add_form, eval_mul_form]
  rw [hside 0, hside 1, hside 2, eval_gamma, eval_inp inp (n := 22) (by decide),
    eval_inp inp (n := 23) (by decide), matrixVal,
    show total (entries.map (entryVal inp)) = _ from hr]

end Matrix

/-! ## The constant -/

section Constant
variable (inp : Nat → R)

/-- The rows of one side constant: `Σ R[row]`, whether the proposal was
accepted or not. -/
theorem rowsForm_eval (rows : List Nat) (h : ∀ i ∈ rows, i < 16384) :
    (rowsForm rows).eval (tableVal inp) = total (rows.map (tab (rV inp))) := by
  rw [rowsForm, Form.checked_eval two, eval_sum, List.map_map]
  apply total_map_congr
  intro i hi
  have := h i hi
  show mul (tableVal inp tHiR (i >>> 7)) (tableVal inp tLow7 (i % 128)) = _
  have e : (2 : Nat) ^ 7 = 128 := rfl
  rw [Nat.shiftRight_eq_div_pow, e, tableVal_tHiR inp (by omega), tableVal_tLow7 inp (by omega),
    tab_split (rV inp) 7 (by rw [rV_length]; decide), e]
  exact mul_comm _ _

/-- The weight of a constant word: its set bits on the bit weights of `u[0:6]`. -/
theorem constSel_eval (c : BitVec 64) : (constSel c).eval (tableVal inp) = wordVal inp c := by
  unfold constSel wordVal
  split
  · next h =>
    subst h
    have hb : ∀ b ∈ List.range 64,
        mul (bitVal ((BitVec.allOnes 64).getLsbD b)) (tab (uLoV inp) b) = tab (uLoV inp) b := by
      intro b hb
      rw [BitVec.getLsbD_allOnes, decide_eq_true (List.mem_range.1 hb)]
      exact LawfulCommRing.one_mul _
    rw [total_map_congr hb, show (64 : Nat) = 2 ^ (uLoV inp).length by rw [uLoV_length], sum_tab two]
    rfl
  · rw [eval_sum, List.map_map, total_filter]
    apply total_map_congr
    intro b hb
    have hb := List.mem_range.1 hb
    cases hc : c.getLsbD b
    · exact (LawfulCommRing.zero_mul _).symm
    · show tableVal inp tU b = _
      rw [tableVal_tU inp hb]
      exact (LawfulCommRing.one_mul _).symm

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

/-- `below pt n` is the sum of the weights of the indices below `n`. -/
theorem below_eval (ρ : Nat → Nat → R) (pt : List Form) (n : Nat) (h : n ≤ 2 ^ pt.length) :
    (below pt n).eval ρ = total ((List.range n).map (tab (pt.map (Form.eval ρ)))) := by
  rw [below, belowRev_eval two ρ _ n (by rwa [List.length_reverse]), List.map_reverse,
    List.reverse_reverse]

omit two in
theorem length_pairUp : ∀ vs : List Form, (pairUp vs).length = (vs.length + 1) / 2
  | _ :: _ :: rest => by
    rw [pairUp, List.length_cons, length_pairUp rest, List.length_cons, List.length_cons]
    omega
  | [_] => by simp [pairUp]
  | [] => by simp [pairUp]

omit two in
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

omit two in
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
theorem rForms_drop (n : Nat) : (rForms.drop n).map (Form.eval (tableVal inp)) = (rV inp).drop n := by
  rw [List.map_drop, rForms_eval]

omit two in
theorem rForms_take (n : Nat) : (rForms.take n).map (Form.eval (tableVal inp)) = (rV inp).take n := by
  rw [List.map_take, rForms_eval]

/-- **The fixed gates**: the all-ones left sides of the copies and of the
statement and zero gates, and the projected statement words on the right
sides of the statement gates. -/
theorem fixedForm_eval (lay : P3S03Program.Layout) : fixedForm.eval (tableVal inp) = fixedVal inp := by
  have lay' : copies.length ≤ 512 := lay
  have hc : copyRow = 4096 := rfl
  have hp : publicRow = 4608 := rfl
  have e9 : (2 : Nat) ^ 9 = 512 := rfl
  have e6 : (2 : Nat) ^ 6 = 64 := rfl
  have l9 : (rForms.take 9).length = 9 := by decide
  have l6 : (rForms.take 6).length = 6 := by decide
  -- the copies
  have hcp : mul ((rowSel copyRow 9).eval (tableVal inp))
      ((below (rForms.take 9) copies.length).eval (tableVal inp)) =
      total ((List.range copies.length).map fun i => tab (rV inp) (copyRow + i)) := by
    rw [eval_rowSel, below_eval two _ _ _ (by rw [l9, e9]; exact lay'), rForms_drop, rForms_take,
      ← total_map_mul_left]
    apply total_map_congr
    intro i hi
    have hi := List.mem_range.1 hi
    rw [tab_split (rV inp) 9 (by rw [rV_length]; decide) (copyRow + i), e9, hc,
      show (4096 + i) % 512 = i by omega, show (4096 + i) / 512 = 4096 / 512 by omega]
    exact mul_comm _ _
  -- the statement and zero gates
  have hpub : ∀ i, i < 64 → tab (rV inp) (publicRow + i) =
      mul (tab ((rV inp).drop 6) (publicRow / 2 ^ 6)) (tab ((rV inp).take 6) i) := by
    intro i hi
    rw [tab_split (rV inp) 6 (by rw [rV_length]; decide) (publicRow + i), e6, hp,
      show (4608 + i) % 64 = i by omega, show (4608 + i) / 64 = 4608 / 64 by omega]
    exact mul_comm _ _
  have hfix : mul ((rowSel publicRow 6).eval (tableVal inp))
      ((below (rForms.take 6) 45).eval (tableVal inp)) =
      total ((List.range 45).map fun i => tab (rV inp) (publicRow + i)) := by
    rw [eval_rowSel, below_eval two _ _ _ (by rw [l6]; decide), rForms_drop, rForms_take,
      ← total_map_mul_left]
    apply total_map_congr
    intro i hi
    exact (hpub i (by have := List.mem_range.1 hi; omega)).symm
  -- the statement words
  have hw : ∀ i, i < 64 → ((pubNodes.map P3OrdinaryTape.inp).getD i .zero).eval (tableVal inp) =
      if i < 44 then inp (48 + i) else zero := by
    intro i hi
    by_cases h : i < 44
    · rw [ite_eq_left h, pubNodes, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range h]
      exact (tableVal_input inp (show i + 48 < 92 by omega)).trans (congrArg inp (Nat.add_comm i 48))
    · rw [ite_eq_right h, pubNodes, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by rw [List.length_range]; omega)]
      rfl
  have hfold : (foldForm (rForms.take 6) (pubNodes.map P3OrdinaryTape.inp)).eval (tableVal inp) =
      total ((List.range 44).map fun i => mul (tab ((rV inp).take 6) i) (inp (48 + i))) := by
    rw [foldForm_eval _ _ _ (by rw [l6]; decide), l6, rForms_take, e6,
      show (64 : Nat) = 44 + 20 from rfl, total_range_add]
    rw [total_map_zero (List.range 20) _ fun i hi => by
        have := List.mem_range.1 hi
        rw [hw (44 + i) (by omega), ite_eq_right (by omega), mul_zero],
      add_zero]
    apply total_map_congr
    intro i hi
    have := List.mem_range.1 hi
    rw [hw i (by omega), ite_eq_left this]
  have hstat : total ((List.range 44).map fun i => mul (tab (rV inp) (publicRow + i)) (inp (48 + i))) =
      mul (tab ((rV inp).drop 6) (publicRow / 2 ^ 6))
        (total ((List.range 44).map fun i => mul (tab ((rV inp).take 6) i) (inp (48 + i)))) := by
    rw [← total_map_mul_left]
    apply total_map_congr
    intro i hi
    rw [hpub i (by have := List.mem_range.1 hi; omega), mul_assoc]
  simp only [fixedForm, eval_add_form, eval_mul_form]
  rw [hcp, hfix, hfold, eval_gamma, fixedVal, hstat, gPow_two, eval_rowSel, rForms_drop]
  ac_rfl

end Constant

/-- **The constant reading of the ordinary gates**: `constantForm` evaluates
to the sum of `constVal` over every nonzero side constant plus the fixed
gates `fixedVal`, times the two top row coordinates. -/
theorem constantForm_eval (inp : Nat → R) (lay : P3S03Program.Layout) :
    constantForm.eval (tableVal inp) = constantVal inp := by
  have hside : ∀ side : Nat,
      (Form.sum ((constKeys.filter (·.1 = side)).map fun k =>
        Form.mul (rowsForm ((constEntries.filter fun e => (e.1, e.2.1) = k).map (·.2.2)))
          (constSel k.2))).eval (tableVal inp) =
        sideSum constEntries (fun e => (e.1, e.2.1))
          (fun e => mul (tab (rV inp) e.2.2) (wordVal inp e.2.1)) side := by
    intro side
    rw [eval_sum, List.map_map, sideSum, constKeys]
    apply total_map_congr
    intro k _
    rw [Function.comp_apply, eval_mul_form, rowsForm_eval two inp _ (fun i hi => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
        have := (constEntries_bounds e (List.mem_filter.1 he).1).2
        omega),
      constSel_eval two inp, List.map_map, ← total_map_mul_right]
    apply total_map_congr
    intro e he
    rw [← of_decide_eq_true (List.mem_filter.1 he).2]
    rfl
  have hr := horner_regroup inp constEntries (fun e => (e.1, e.2.1))
    (fun e => mul (tab (rV inp) e.2.2) (wordVal inp e.2.1))
    (fun e he => (constEntries_bounds e he).1)
  simp only [constantForm, top, horner, eval_add_form, eval_mul_form]
  rw [hside 0, hside 1, hside 2, eval_gamma, eval_inp inp (n := 22) (by decide),
    eval_inp inp (n := 23) (by decide), fixedForm_eval two inp lay, constantVal,
    show total (constEntries.map (constVal inp)) = _ from hr]

end Two

#assert_std_axioms matrixForm_eval constantForm_eval

end Dreggference.Evm.P3OrdinaryTape
