import Dsig.Sheetpan.Opening
import Dsig.Sheetpan.ForestSound
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Sheetpan.OpeningSound`: what the opening's sum-check rows state

On every table satisfying `Opening.rounds` at parameter words `ps`, with
`s_u` the lane cells, `x_j` the point cells and `n = ps[1]`, `f = ps[2]`:

* `lanes_value`: the value cell holds `mle s x 6`, the lane fold of
  `lev`; `lanes_value_eq` restates it as `sum_(u<64) s_u * eq(x, u)`, the
  check `dsig_binfield::pcs::verify_inner` makes with `eq_table(&z[..6])`;
* `rounds_claim`: the cell `claimOut n p7 base` holds the start claim after
  the `n` rounds, `sentAll claim_0 [(c0'_i, c2_i, r_i)]_(i<n)`, with
  `c0'_i = foldC0 c0_i e0_i e1_i r_i beta_i` for `i < f` and `c0_i` after.

The subjects are the template `dsig-sheetpan` loads, for all parameter
words and any lawful reading of words: nothing assumes the named cells are
distinct.
-/

namespace Dsig.Sheetpan.OpeningSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Opening
open Dsig.Sheetpan.ForestSound (sent sentAll rounds_chain sumTo prodTo sumTo_congr prodTo_congr
  X g mem_one mem_appL mem_appR mem_range tsum lin_eval gate_eq limbs_zero at_eval hgate_eq)

set_option autoImplicit false

/-! ## The lane fold and the fold round -/

section algebra
variable {F : Type} [CommRing F]

/-- The lane fold: level 0 is `s`, and cell `a` of level `l + 1` is
    `v_(2a) + x_l * (v_(2a) + v_(2a+1))`, `v` level `l`. Level `l` binds
    `x_0, …, x_(l-1)` to the low `l` bits of the lane index. The in-circuit
    fold of `arena` in `dsig-sheetpan/src/transition/wrap/sumcheck.rs` before
    this template, and the fold its pooled test computes natively. -/
def lev (s x : Nat → F) : Nat → Nat → F
  | 0, a => s a
  | l + 1, a => lev s x l (2 * a) + x l * (lev s x l (2 * a) + lev s x l (2 * a + 1))

/-- The multilinear extension of `s_0, …, s_(2^k - 1)` at `x_0, …, x_(k-1)`,
    `x_0` binding bit 0. -/
def mle (s x : Nat → F) (k : Nat) : F := lev s x k 0

/-- `eq(x, u) = prod_(j<k) (if bit j of u then x_j else 1 + x_j)`: entry `u`
    of `eq_table(x)` (`dsig_field::poly::eq_table`) in characteristic two. -/
def eqAt (x : Nat → F) (k u : Nat) : F :=
  prodTo (fun j => if u.testBit j then x j else 1 + x j) k

/-- The constant term of a fold round's claim: `fold_challenge` in
    `dsig_binfield::pcs` adds `beta * (e0 + alpha * e1)` to the round
    polynomial at `alpha`, whose constant term `c0` this replaces. -/
def foldC0 (c0 e0 e1 r beta : F) : F := c0 + beta * (e0 + r * e1)

/-- A fold round with `foldC0` is `pcs::fold_challenge`'s update,
    `c0 + alpha * (c1 + alpha * c2) + beta * (e0 + alpha * e1)`,
    `c1 = claim + c2`. -/
theorem sent_foldC0 (claim c0 c2 e0 e1 r beta : F) :
    sent claim (foldC0 c0 e0 e1 r beta) c2 r =
      c0 + r * ((claim + c2) + r * c2) + beta * (e0 + r * e1) := by
  simp only [sent, foldC0]; grind

theorem sumTo_append (f : Nat → F) (m : Nat) :
    ∀ n, sumTo f (m + n) = sumTo f m + sumTo (fun t => f (m + t)) n
  | 0 => by simp only [sumTo, Nat.add_zero]; grind
  | n + 1 => by rw [← Nat.add_assoc, sumTo, sumTo_append f m n, sumTo]; grind

theorem sumTo_mul_right (c : F) (f : Nat → F) : ∀ n, sumTo f n * c = sumTo (fun t => f t * c) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [← sumTo_mul_right c f n]; grind

theorem eqAt_low (x : Nat → F) (l b : Nat) (hb : b < 2 ^ l) :
    eqAt x (l + 1) b = eqAt x l b * (1 + x l) := by
  simp only [eqAt, prodTo, Nat.testBit_lt_two_pow hb, Bool.false_eq_true, ite_false]

theorem eqAt_high (x : Nat → F) (l b : Nat) (hb : b < 2 ^ l) :
    eqAt x (l + 1) (2 ^ l + b) = eqAt x l b * x l := by
  simp only [eqAt, prodTo, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hb, Bool.not_false,
    ite_true]
  congr 1
  exact prodTo_congr fun j hj => by rw [Nat.testBit_two_pow_add_gt hj]

/-- Level `l` of the fold, cell `a`, is the multilinear extension of the
    `2 ^ l` cells of `s` from `2 ^ l * a`. -/
theorem lev_sum (s x : Nat → F) :
    ∀ l a, lev s x l a = sumTo (fun b => s (2 ^ l * a + b) * eqAt x l b) (2 ^ l)
  | 0, a => by simp only [lev, sumTo, eqAt, prodTo, Nat.pow_zero, Nat.one_mul, Nat.add_zero]; grind
  | l + 1, a => by
    rw [lev, lev_sum s x l (2 * a), lev_sum s x l (2 * a + 1),
      show 2 ^ (l + 1) = 2 ^ l + 2 ^ l by rw [Nat.pow_succ]; omega, sumTo_append]
    have lo : sumTo (fun b => s ((2 ^ l + 2 ^ l) * a + b) * eqAt x (l + 1) b) (2 ^ l) =
        sumTo (fun b => s (2 ^ l * (2 * a) + b) * eqAt x l b) (2 ^ l) * (1 + x l) := by
      rw [sumTo_mul_right]
      exact sumTo_congr fun b hb => by
        rw [eqAt_low x l b hb, show (2 ^ l + 2 ^ l) * a + b = 2 ^ l * (2 * a) + b by grind]; grind
    have hi : sumTo (fun t => s ((2 ^ l + 2 ^ l) * a + (2 ^ l + t)) * eqAt x (l + 1) (2 ^ l + t))
          (2 ^ l) =
        sumTo (fun b => s (2 ^ l * (2 * a + 1) + b) * eqAt x l b) (2 ^ l) * x l := by
      rw [sumTo_mul_right]
      exact sumTo_congr fun b hb => by
        rw [eqAt_high x l b hb,
          show (2 ^ l + 2 ^ l) * a + (2 ^ l + b) = 2 ^ l * (2 * a + 1) + b by grind]; grind
    rw [lo, hi]
    grind

/-- `mle s x k = sum_(u < 2^k) s_u * eq(x, u)`. -/
theorem mle_eq_sum (s x : Nat → F) (k : Nat) :
    mle s x k = sumTo (fun u => s u * eqAt x k u) (2 ^ k) := by
  rw [mle, lev_sum]
  exact sumTo_congr fun u _ => by rw [Nat.mul_zero, Nat.zero_add]

end algebra

/-! ## Rows -/

theorem mem_when {α β : Type} {inst : List Nat → List Nat → α → β} {ps env : List Nat}
    {c : Ex} {body : Many α} {y : β} (hc : c.eval ps env ≠ 0) (h : y ∈ body.eval inst ps env) :
    y ∈ (Many.when c body).eval inst ps env := by
  simp only [Many.eval, hc, ite_false]; exact h

section rows
variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (ps : List Nat)

/-- The cell named by parameter word `i`. -/
def cv (i : Nat) : F := X d w (g ps i)
/-- `s_u`. -/
def lanesF (u : Nat) : F := X d w (g ps 4 + u)
/-- `x_j`. -/
def ptF (j : Nat) : F := X d w (g ps 5 + j)

/-- Round `i`: `(c0'_i, c2_i, r_i)`. -/
def roundOf (i : Nat) : F × F × F :=
  let n := g ps 1
  (if i < g ps 2 then
      foldC0 (cv d w ps (8 + 3 * i)) (cv d w ps (8 + 3 * n + 3 * i)) (cv d w ps (9 + 3 * n + 3 * i))
        (cv d w ps (10 + 3 * i)) (cv d w ps (10 + 3 * n + 3 * i))
    else cv d w ps (8 + 3 * i),
   cv d w ps (9 + 3 * i), cv d w ps (10 + 3 * i))

/-- Cell `a` of level `l` of the lane fold. -/
def vc (l a : Nat) : Nat := if l = 0 then g ps 4 + a else g ps 3 + 64 - 2 ^ (7 - l) + a

/-- `claim_j`. -/
def cc (j : Nat) : Nat := if j = 0 then g ps 7 else g ps 3 + 63 + 2 * j - 1

variable {d w ps}

/-- The rows of a satisfied `rounds`. -/
theorem hall (seg : Nat → Seg) (hw : seg 0 = w) (h : (rounds.piece ps).Holds d seg) :
    ∀ r ∈ region.rows.eval TRow.inst ps [], r.Holds d 9 w := by
  have hreg := h.1 (region.inst ps []) (by
    simp [Tmpl.piece, rounds, Many.eval, TItem.inst, Piece.regions])
  have e : seg (region.inst ps []).seg = w := hw
  rw [e] at hreg
  exact fun r hr => hreg.1 r hr

/-- Evaluate the expressions of `rounds` to natural numbers. -/
local macro "oev" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Ex.eval, Forest.P, Forest.v, nR, nF, Opening.base, lane, pt, value, start,
    Opening.c0, Opening.c2, Opening.rr, e0, e1, beta, vCell, rBase, hCell, claimCell, fBase, eCell,
    foldCell, c0Eff, eval_add, eval_sub, eval_mul, eval_ofNat, List.getD_cons_zero,
    List.getD_cons_succ, List.foldr_cons, List.foldr_nil, Nat.one_mul, Nat.add_one_ne_zero,
    ite_false] $(loc)?)

set_option linter.unusedSimpArgs false

theorem lev_row (hd : d.Lawful) (hall : ∀ r ∈ region.rows.eval TRow.inst ps [], r.Holds d 9 w)
    (l a : Nat) (hl : l < 6) (ha : a < 2 ^ (5 - l)) :
    X d w (vc ps (l + 1) a) =
      ptF d w ps l * (X d w (vc ps l (2 * a)) + X d w (vc ps l (2 * a + 1))) + X d w (vc ps l (2 * a)) := by
  have r := gate_eq hd (hall _ (mem_appL (mem_appL (mem_range (j := l) (by oev; omega)
    (mem_range (j := a) (by oev; omega) (mem_one levRow)))))) (l := 0) (by simp [Ex.eval])
  simp only [lin_eval hd, tsum, List.foldr_cons, List.foldr_nil, at_eval hd, limbs_zero hd] at r
  oev at r
  simp only [vc, ptF, g, Nat.add_one_ne_zero, ite_false]
  grind

theorem lanes_check (hd : d.Lawful) (hall : ∀ r ∈ region.rows.eval TRow.inst ps [], r.Holds d 9 w) :
    cv d w ps 6 = X d w (vc ps 6 0) := by
  have h := hall _ (mem_appL (mem_appR (mem_one lanesCheck)))
  have row := h 0 (Nat.le_refl 0) (by simp [lanesCheck, TRow.inst, Ex.eval])
  simp only [lanesCheck, TRow.inst, lin_eval hd, tsum, List.foldr_cons, List.foldr_nil, at_eval hd,
    limbs_zero hd] at row
  oev at row
  have := hd.char2 (cv d w ps 6)
  simp only [vc, cv, g] at this ⊢
  grind

theorem lanes_levels (hd : d.Lawful) (hall : ∀ r ∈ region.rows.eval TRow.inst ps [], r.Holds d 9 w) :
    ∀ l, l ≤ 6 → ∀ a, a < 2 ^ (6 - l) → X d w (vc ps l a) = lev (lanesF d w ps) (ptF d w ps) l a := by
  intro l
  induction l with
  | zero => intro _ a _; simp only [vc, lev, lanesF, ite_true]
  | succ l ih =>
    intro hl a ha
    have e : 6 - l = (5 - l) + 1 := by omega
    have ha' : a < 2 ^ (5 - l) := by rw [show 6 - (l + 1) = 5 - l by omega] at ha; exact ha
    have h2 : 2 * a + 1 < 2 ^ (6 - l) := by rw [e, Nat.pow_succ]; omega
    rw [lev_row hd hall l a (by omega) ha', ih (by omega) (2 * a) (by omega),
      ih (by omega) (2 * a + 1) h2, lev]
    grind

/-- On a table satisfying `rounds`, the value cell is the multilinear
    extension of the 64 lane cells at the six point cells. -/
theorem lanes_value (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (rounds.piece ps).Holds d seg) :
    cv d w ps 6 = mle (lanesF d w ps) (ptF d w ps) 6 := by
  have hall := hall seg hw h
  rw [lanes_check hd hall, lanes_levels hd hall 6 (Nat.le_refl 6) 0 (by decide)]
  rfl

/-- `lanes_value` as `pcs::verify_inner` states its lane check:
    `value = sum_(u<64) s_u * eq_table(x)[u]`. -/
theorem lanes_value_eq (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (rounds.piece ps).Holds d seg) :
    cv d w ps 6 = sumTo (fun u => lanesF d w ps u * eqAt (ptF d w ps) 6 u) 64 := by
  rw [lanes_value hd seg hw h, mle_eq_sum]

theorem round_rows (hd : d.Lawful) (hall : ∀ r ∈ region.rows.eval TRow.inst ps [], r.Holds d 9 w)
    (i : Nat) (hi : i < g ps 1) :
    let n := g ps 1
    let hc := g ps 3 + 63 + 2 * i
    let c0e := if i < g ps 2 then g ps 3 + 63 + 2 * n + 2 * i + 1 else g ps (8 + 3 * i)
    X d w hc = cv d w ps (10 + 3 * i) * cv d w ps (9 + 3 * i) + (X d w (cc ps i) + cv d w ps (9 + 3 * i)) ∧
    X d w (cc ps (i + 1)) = cv d w ps (10 + 3 * i) * X d w hc + X d w c0e := by
  have rh := hgate_eq hd (hall _ (mem_appR (mem_range (j := i) (by oev; simpa [g] using hi)
    (mem_appR (mem_appL (mem_one hRow))))))
  have rc := hgate_eq hd (hall _ (mem_appR (mem_range (j := i) (by oev; simpa [g] using hi)
    (mem_appR (mem_appR (mem_one cRow))))))
  oev at rh rc
  dsimp only
  simp only [cc, cv, g, Nat.add_one_ne_zero, ite_false] at rh rc ⊢
  by_cases hf : i < ps.getD 2 0
  · simp only [hf, ite_true, decide_true] at rc ⊢
    refine ⟨?_, ?_⟩ <;> grind
  · simp only [hf, ite_false] at rc ⊢
    refine ⟨?_, ?_⟩ <;> grind

theorem fold_rows (hd : d.Lawful) (hall : ∀ r ∈ region.rows.eval TRow.inst ps [], r.Holds d 9 w)
    (i : Nat) (hi : i < g ps 1) (hf : i < g ps 2) :
    let n := g ps 1
    let ec := g ps 3 + 63 + 2 * n + 2 * i
    X d w (ec + 1) = cv d w ps (10 + 3 * n + 3 * i) *
      (cv d w ps (10 + 3 * i) * cv d w ps (9 + 3 * n + 3 * i) + cv d w ps (8 + 3 * n + 3 * i)) +
        cv d w ps (8 + 3 * i) := by
  have hc : (Ex.lt (Forest.v 0) nF).eval ps [i] ≠ 0 := by
    simp only [g] at hf
    simp only [Ex.eval, Forest.v, nF, Forest.P, List.getD_cons_zero]
    simp only [hf, ite_true]
    decide
  have re := hgate_eq hd (hall _ (mem_appR (mem_range (j := i) (by oev; simpa [g] using hi)
    (mem_appL (mem_when hc (mem_appL (mem_one eRow)))))))
  have rf := hgate_eq hd (hall _ (mem_appR (mem_range (j := i) (by oev; simpa [g] using hi)
    (mem_appL (mem_when hc (mem_appR (mem_one fRow)))))))
  oev at re rf
  dsimp only
  simp only [cv, g] at re rf ⊢
  grind

/-- On a table satisfying `rounds`, the cell `claimOut n p7 base` holds the
    claim of cell `p7` after the `n` rounds, the first `f` of them fold
    rounds: `sentAll claim_0 [(c0'_i, c2_i, r_i)]_(i<n)`, each step
    `pcs::fold_challenge` (`sent_foldC0`) for `i < f` and
    `pcs::sumcheck_challenge` (`sent`) after. -/
theorem rounds_claim (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (rounds.piece ps).Holds d seg) :
    X d w (claimOut (g ps 1) (g ps 7) (g ps 3)) =
      sentAll (cv d w ps 7) ((List.range (g ps 1)).map (roundOf d w ps)) := by
  have hall := hall seg hw h
  have hC := rounds_chain (fun j => X d w (cc ps j)) (fun i => (roundOf d w ps i).1)
    (fun i => (roundOf d w ps i).2.1) (fun i => (roundOf d w ps i).2.2) (g ps 1)
    (fun i hi => by
      obtain ⟨rh, rc⟩ := round_rows hd hall i hi
      simp only [roundOf, sent]
      by_cases hf : i < g ps 2
      · have rf := fold_rows hd hall i hi hf
        simp only [hf, ite_true] at rc ⊢
        rw [rc, rh, rf, foldC0]
        grind
      · simp only [hf, ite_false] at rc ⊢
        rw [rc, rh]
        simp only [cv]
        grind)
  have e : (List.range (g ps 1)).map (roundOf d w ps) =
      (List.range (g ps 1)).map fun j =>
        ((roundOf d w ps j).1, (roundOf d w ps j).2.1, (roundOf d w ps j).2.2) := rfl
  have h0 : X d w (cc ps 0) = cv d w ps 7 := by simp only [cc, cv, ite_true]
  rw [h0] at hC
  rw [e, ← hC]
  simp only [claimOut, cc, cv]
  by_cases hn : g ps 1 = 0
  · simp only [hn, ite_true]
  · simp only [hn, ite_false]
    congr 1
    omega

end rows

#assert_std_axioms lanes_value lanes_value_eq rounds_claim sent_foldC0

end Dsig.Sheetpan.OpeningSound
