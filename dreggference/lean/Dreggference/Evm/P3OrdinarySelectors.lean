-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryTables

/-!
# The value of a shift selector

`selector op` is the sum `Σ U[b] V[s]` over the (gate bit, table bit) pairs
`opMap op` of a shift, where `U` and `V` are the equality weights of
`u[0:6]` and `v[0:6]`. It writes that sum as a shorter expression when
`opMap op` has one of four shapes, and as the plain sum otherwise.
`selector_eval` shows that every branch has the value `shiftVal`, in any
commutative ring of characteristic two. Each branch is justified by the
shape test it is taken under, never by what the shift does to a word:

* the identity map: `Σ_b U[b] V[b] = Π_j (1 + u_j + v_j)` (`sum_tab_tab`);
* the map `b + 1 ↦ b`: the two-register recurrence of `decrement`
  (`decFold`);
* a single table bit: the gate weights add up to one (`sum_tab`);
* a map of whole bytes: the low three coordinates pair index by index and
  the high three follow the byte map (`eval_byte`);
* otherwise the plain sum over `opMap op`.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit

variable {R : Type} [LawfulCommRing R]

/-- Every pair of a shift's map is a gate bit and a table bit. -/
theorem opMap_bounds (op : SlabShiftOp) : ∀ x ∈ opMap op, x.1 < 64 ∧ x.2 < 64 := by
  intro x hx
  obtain ⟨b, hb, h⟩ := List.mem_filterMap.1 hx
  have hb := List.mem_range.1 hb
  cases hs : P3S03Program.opBit op b with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases h
    exact ⟨hb, P3S03Program.opBit_lt op b hb s hs⟩

/-! ## The decrement recurrence -/

/-- One coordinate of `decrement`, on values. -/
def decStep (s p : R × R) : R × R :=
  (add (mul s.1 (add (add one p.1) p.2)) (mul s.2 (add p.1 (mul p.1 p.2))),
    mul s.2 (add p.2 (mul p.1 p.2)))

theorem eval_decrement (ρ : Nat → Nat → R) (x y : List Form) :
    (decrement x y).eval ρ =
      (((x.map (Form.eval ρ)).zip (y.map (Form.eval ρ))).foldl decStep (zero, one)).1 := by
  unfold decrement
  rw [List.zip_map, List.foldl_map]
  refine congrArg Prod.fst
    (List.foldl_hom (fun s : Form × Form => (s.1.eval ρ, s.2.eval ρ)) (init := (Form.zero, Form.one)) ?_).symm
  intro s p
  rfl

/-- `Σ_{1 ≤ b < 2^n} X[b] Y[b - 1]`. -/
def decSum (xs ys : List R) : R :=
  total ((List.range (2 ^ xs.length - 1)).map fun b => mul (tab xs (b + 1)) (tab ys b))

/-- `X[0] Y[2^n - 1]`. -/
def decEdge (xs ys : List R) : R := mul (tab xs 0) (tab ys (2 ^ xs.length - 1))

section Two
variable (two : ∀ x : R, add x x = zero)
include two

theorem decStep_snoc (xs ys : List R) (h : xs.length = ys.length) (a c : R) :
    decStep (decSum xs ys, decEdge xs ys) (a, c) = (decSum (xs ++ [a]) (ys ++ [c]), decEdge (xs ++ [a]) (ys ++ [c])) := by
  have hN : 0 < 2 ^ xs.length := Nat.two_pow_pos _
  have e : 2 ^ (xs ++ [a]).length - 1 = 2 ^ xs.length + (2 ^ xs.length - 1) := by
    rw [List.length_append, List.length_singleton, Nat.pow_succ]; omega
  have hy : 2 ^ ys.length = 2 ^ xs.length := by rw [h]
  unfold decStep decSum decEdge
  simp only
  rw [e]
  congr 1
  · -- the sum
    rw [total_range_add, show 2 ^ xs.length = (2 ^ xs.length - 1) + 1 by omega, total_range_succ,
      show 2 ^ xs.length - 1 + 1 - 1 = 2 ^ xs.length - 1 by omega]
    have lo : ∀ b ∈ List.range (2 ^ xs.length - 1),
        mul (tab (xs ++ [a]) (b + 1)) (tab (ys ++ [c]) b) =
          mul (mul (tab xs (b + 1)) (tab ys b)) (mul (add one a) (add one c)) := by
      intro b hb
      have hb := List.mem_range.1 hb
      rw [tab_snoc_lo a xs (by omega), tab_snoc_lo c ys (by omega)]
      ac_rfl
    have hi : ∀ b ∈ List.range (2 ^ xs.length - 1),
        mul (tab (xs ++ [a]) (2 ^ xs.length - 1 + 1 + b + 1)) (tab (ys ++ [c]) (2 ^ xs.length - 1 + 1 + b)) =
          mul (mul (tab xs (b + 1)) (tab ys b)) (mul a c) := by
      intro b hb
      have hb := List.mem_range.1 hb
      rw [show 2 ^ xs.length - 1 + 1 + b + 1 = 2 ^ xs.length + (b + 1) by omega,
        show 2 ^ xs.length - 1 + 1 + b = 2 ^ ys.length + b by omega,
        tab_snoc_hi a xs (by omega), tab_snoc_hi c ys (by omega)]
      ac_rfl
    have mid : mul (tab (xs ++ [a]) (2 ^ xs.length - 1 + 1)) (tab (ys ++ [c]) (2 ^ xs.length - 1)) =
        mul (mul (tab xs 0) (tab ys (2 ^ xs.length - 1))) (mul a (add one c)) := by
      rw [show 2 ^ xs.length - 1 + 1 = 2 ^ xs.length + 0 by omega, tab_snoc_hi a xs hN,
        tab_snoc_lo c ys (by omega)]
      ac_rfl
    rw [total_map_congr lo, total_map_congr hi, mid, total_map_mul_right, total_map_mul_right]
    rw [show ∀ X Y P Q S : R, add (add (mul X P) (mul Y Q)) (mul X S) = add (mul X (add P S)) (mul Y Q) by
      intro X Y P Q S; rw [left_distrib]; ac_rfl, pair_eq two, left_distrib a, LawfulCommRing.mul_one]
  · -- the edge
    rw [tab_snoc_lo a xs hN, show 2 ^ xs.length + (2 ^ xs.length - 1) = 2 ^ ys.length + (2 ^ ys.length - 1) by
      rw [hy], tab_snoc_hi c ys (by omega), hy]
    rw [show add c (mul a c) = mul (add one a) c by rw [right_distrib, LawfulCommRing.one_mul]]
    ac_rfl

theorem decFold (zs : List (R × R)) : ∀ xs ys : List R, xs.length = ys.length →
    zs.foldl decStep (decSum xs ys, decEdge xs ys) =
      (decSum (xs ++ zs.map Prod.fst) (ys ++ zs.map Prod.snd),
        decEdge (xs ++ zs.map Prod.fst) (ys ++ zs.map Prod.snd)) := by
  induction zs with
  | nil => intro xs ys _; simp
  | cons z zs ih =>
    intro xs ys h
    rw [List.foldl_cons, show z = (z.1, z.2) from rfl, decStep_snoc two xs ys h,
      ih (xs ++ [z.1]) (ys ++ [z.2]) (by simp [h])]
    simp

/-- **The decrement shape**: `decrement x y` is `Σ_{b < 2^n - 1} X[b + 1] Y[b]`. -/
theorem decrement_val (xs ys : List R) (h : xs.length = ys.length) :
    ((xs.zip ys).foldl decStep (zero, one)).1 = decSum xs ys := by
  have h0 : ((zero : R), (one : R)) = (decSum [] [], decEdge [] []) := by
    simp only [decSum, decEdge, List.length_nil, Nat.pow_zero, Nat.sub_self, List.range_zero,
      List.map_nil, total_nil, tab_nil, LawfulCommRing.mul_one]
  rw [h0, decFold two _ [] [] rfl, List.nil_append, List.nil_append,
    List.map_fst_zip (Nat.le_of_eq h), List.map_snd_zip (Nat.le_of_eq h.symm)]

/-! ## The five branches -/

section Branches
variable {S : Shape} (hS : S.Ok) (inp : Nat → R)
include hS

/-- The summand of `shiftVal`. -/
def pairVal (S : Shape) (inp : Nat → R) (p : Nat × Nat) : R :=
  mul (tab (uLoV S inp) p.1) (tab (vLoV S inp) p.2)

omit two hS in
theorem shiftVal_eq (op : SlabShiftOp) : shiftVal S inp op = total ((opMap op).map (pairVal S inp)) := rfl

theorem eval_identity :
    (agree (uLo S) (vLo S)).eval (tableVal S inp) =
      total (((List.range 64).map fun b => (b, b)).map (pairVal S inp)) := by
  rw [eval_agree, uLo_eval hS, vLo_eval hS, ← sum_tab_tab two _ _ (by rw [uLoV_length hS, vLoV_length hS]),
    uLoV_length hS, List.map_map]
  rfl

theorem eval_decrement_shape :
    (decrement (uLo S) (vLo S)).eval (tableVal S inp) =
      total (((List.range 63).map fun b => (b + 1, b)).map (pairVal S inp)) := by
  rw [eval_decrement, uLo_eval hS, vLo_eval hS,
    decrement_val two _ _ (by rw [uLoV_length hS, vLoV_length hS]), decSum, uLoV_length hS, List.map_map]
  rfl

theorem eval_column (s : Nat) :
    (point (vLo S) s).eval (tableVal S inp) =
      total (((List.range 64).map fun b => (b, s)).map (pairVal S inp)) := by
  rw [eval_point, vLo_eval hS, List.map_map]
  show _ = total ((List.range 64).map fun b => mul (tab (uLoV S inp) b) (tab (vLoV S inp) s))
  rw [total_map_mul_right, show (64 : Nat) = 2 ^ (uLoV S inp).length by rw [uLoV_length hS],
    sum_tab two, LawfulCommRing.one_mul]

theorem eval_byte (q : List (Nat × Nat)) (hq : ∀ xy ∈ q, xy.1 < 8 ∧ xy.2 < 8) :
    (Form.mul (agree ((uLo S).take 3) ((vLo S).take 3))
        (Form.sum (q.map fun (x, y) => .mul (.atom tUhi x) (.atom tVhi y)))).eval (tableVal S inp) =
      total ((byteMap q).map (pairVal S inp)) := by
  have lu : ((uLoV S inp).take 3).length = 3 := by rw [List.length_take, uLoV_length hS]; decide
  have lv : ((vLoV S inp).take 3).length = 3 := by rw [List.length_take, vLoV_length hS]; decide
  rw [Form.eval, eval_agree, List.map_take, List.map_take, uLo_eval hS, vLo_eval hS,
    ← sum_tab_tab two _ _ (lu.trans lv.symm), lu, eval_sum, List.map_map, byteMap, total_flatMap,
    ← total_map_mul_left]
  apply total_map_congr
  intro ⟨x, y⟩ hxy
  have hxy := hq _ hxy
  show mul _ (mul (tableVal S inp tUhi x) (tableVal S inp tVhi y)) = _
  rw [tableVal_tUhi hS inp hxy.1, tableVal_tVhi hS inp hxy.2, List.map_map, ← total_map_mul_right]
  apply total_map_congr
  intro l hl
  have hl := List.mem_range.1 hl
  show _ = mul (tab (uLoV S inp) (8 * x + l)) (tab (vLoV S inp) (8 * y + l))
  rw [tab_split (uLoV S inp) 3 (by rw [uLoV_length hS]; decide),
    tab_split (vLoV S inp) 3 (by rw [vLoV_length hS]; decide),
    show (8 * x + l) % 2 ^ 3 = l by omega, show (8 * x + l) / 2 ^ 3 = x by omega,
    show (8 * y + l) % 2 ^ 3 = l by omega, show (8 * y + l) / 2 ^ 3 = y by omega]
  ac_rfl

omit two in
theorem eval_plain (p : List (Nat × Nat)) (hp : ∀ x ∈ p, x.1 < 64 ∧ x.2 < 64) :
    (Form.sum (p.map fun (b, s) => .mul (.atom tU b) (point (vLo S) s))).eval (tableVal S inp) =
      total (p.map (pairVal S inp)) := by
  rw [eval_sum, List.map_map]
  apply total_map_congr
  intro ⟨b, s⟩ hbs
  show mul (tableVal S inp tU b) ((point (vLo S) s).eval (tableVal S inp)) = _
  rw [tableVal_tU hS inp (hp _ hbs).1, eval_point, vLo_eval hS]
  rfl

/-- **A shift selector has the value `shiftVal`**, whichever branch it takes. -/
theorem selector_eval (op : SlabShiftOp) : (selector S op).eval (tableVal S inp) = shiftVal S inp op := by
  have hp := opMap_bounds op
  rw [shiftVal_eq]
  unfold selector
  dsimp only
  generalize opMap op = p at hp ⊢
  split
  · next h => rw [h]; exact eval_identity two hS inp
  · split
    · next h => rw [h]; exact eval_decrement_shape two hS inp
    · split
      · next h =>
        conv => rhs; rw [h]
        exact eval_column two hS inp _
      · split
        · next h =>
          conv => rhs; rw [h]
          refine eval_byte two hS inp _ ?_
          intro xy hxy
          obtain ⟨⟨b, s⟩, hbs, rfl⟩ := List.mem_map.1 hxy
          have := hp _ (List.mem_filter.1 hbs).1
          show b / 8 < 8 ∧ s / 8 < 8
          exact ⟨by omega, by omega⟩
        · exact eval_plain hS inp p hp

end Branches

end Two

#assert_std_axioms selector_eval

end Dreggference.Evm.P3OrdinaryTape
