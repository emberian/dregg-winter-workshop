-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryDag

/-!
# Sums, equality tables and the table entries of the ordinary tape

Lemmas the evaluation of `P3OrdinaryTape.matrixForm` and `constantForm`
rests on, in any commutative ring:

* sums of lists (`total`) over appends, maps, filters, `List.range`, and the
  regrouping of a sum by the distinct keys of its terms (`total_by_keys`);
* the value of `Form.sum`, `Form.prod`, `lit` and `point`;
* the equality weights `tab`: a split point is a product of the weights of
  its parts (`tab_append`), the weights of a point sum to one
  (`sum_tab`, characteristic two) and the weights of two points pair to the
  product of `1 + x + y` (`sum_tab_tab`);
* for any shape meeting `Shape.Ok`, what entry `i` of each of the nine
  tables holds (`tableVal_tU` …), and `mono_eval`: the five table entries
  `mono i w` multiplies are the weight of row `i` times the weight of word
  `w`;
* `entries_bounds`: every row and word an ordinary gate side reads fits
  those tables, from `P3S03Program.Layout`, `words_length`, `moveRow_fits`,
  `checkpoint_lt` and `address_lt`.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dreggference.Evm.P3S03Graph

section Ring
variable {R : Type} [LawfulCommRing R]

scoped instance addAssoc : Std.Associative (CommRingOps.add (R := R)) := ⟨add_assoc⟩
scoped instance addComm : Std.Commutative (CommRingOps.add (R := R)) := ⟨add_comm⟩
scoped instance mulAssoc : Std.Associative (CommRingOps.mul (R := R)) := ⟨mul_assoc⟩
scoped instance mulComm : Std.Commutative (CommRingOps.mul (R := R)) := ⟨mul_comm⟩

/-! ## Sums of lists -/

theorem total_nil : total ([] : List R) = zero := rfl

theorem total_cons (x : R) (xs : List R) : total (x :: xs) = add x (total xs) := rfl

theorem total_append (xs ys : List R) : total (xs ++ ys) = add (total xs) (total ys) := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons x xs ih => rw [List.cons_append, total_cons, total_cons, ih, add_assoc]

theorem total_map_add {α : Type} (l : List α) (f g : α → R) :
    total (l.map fun a => add (f a) (g a)) = add (total (l.map f)) (total (l.map g)) := by
  induction l with
  | nil => exact (add_zero _).symm
  | cons a l ih =>
    simp only [List.map_cons, total_cons, ih]
    ac_rfl

theorem total_map_mul_left {α : Type} (c : R) (l : List α) (f : α → R) :
    total (l.map fun a => mul c (f a)) = mul c (total (l.map f)) := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons a l ih => simp only [List.map_cons, total_cons, ih, left_distrib]

theorem total_map_mul_right {α : Type} (c : R) (l : List α) (f : α → R) :
    total (l.map fun a => mul (f a) c) = mul (total (l.map f)) c := by
  induction l with
  | nil => exact (zero_mul _).symm
  | cons a l ih => simp only [List.map_cons, total_cons, ih, right_distrib]

theorem total_map_zero {α : Type} (l : List α) (f : α → R) (h : ∀ a ∈ l, f a = zero) :
    total (l.map f) = zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, total_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), add_zero]

theorem total_map_congr {α : Type} {l : List α} {f g : α → R} (h : ∀ a ∈ l, f a = g a) :
    total (l.map f) = total (l.map g) := by
  rw [List.map_congr_left h]

theorem total_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → R) :
    total ((l.flatMap g).map f) = total (l.map fun a => total ((g a).map f)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, total_append, ih]; rfl

theorem total_filter {α : Type} (l : List α) (p : α → Bool) (f : α → R) :
    total ((l.filter p).map f) = total (l.map fun a => if p a then f a else zero) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases hp : p a
    · rw [ite_eq_left hp, List.map_cons, List.map_cons, total_cons, total_cons, ih, ite_eq_left hp]
    · rw [ite_eq_right hp, List.map_cons, total_cons, ih, ite_eq_right hp, zero_add]

theorem total_range_succ (n : Nat) (f : Nat → R) :
    total ((List.range (n + 1)).map f) = add (total ((List.range n).map f)) (f n) := by
  rw [List.range_succ, List.map_append, total_append]
  simp only [List.map_cons, List.map_nil, total_cons, total_nil, add_zero]

theorem total_range_add (n m : Nat) (f : Nat → R) :
    total ((List.range (n + m)).map f) =
      add (total ((List.range n).map f)) (total ((List.range m).map fun i => f (n + i))) := by
  rw [List.range_add, List.map_append, total_append, List.map_map]
  rfl

theorem total_range_double (n : Nat) (f : Nat → R) :
    total ((List.range (2 * n)).map f) =
      total ((List.range n).map fun k => add (f (2 * k)) (f (2 * k + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, total_range_succ, total_range_succ, ih,
      total_range_succ, add_assoc]

/-! ## Regrouping a sum by keys -/

theorem total_single {α : Type} [DecidableEq α] (k : α) (x : R) :
    ∀ K : List α, K.Nodup → k ∈ K → total (K.map fun j => if k = j then x else zero) = x
  | [], _, h => absurd h List.not_mem_nil
  | j :: K, nd, h => by
    rw [List.map_cons, total_cons]
    have nd' := List.nodup_cons.1 nd
    by_cases e : k = j
    · subst e
      rw [ite_eq_left rfl, total_map_zero K _ fun j hj => ite_eq_right fun e => by subst e; exact nd'.1 hj, add_zero]
    · rw [ite_eq_right e, zero_add]
      exact total_single k x K nd'.2 ((List.mem_cons.1 h).resolve_left e)

/-- A sum is the sum, over any list of distinct keys that holds every term's
key, of the sums of the terms with each key. -/
theorem total_by_keys {α κ : Type} [DecidableEq κ] (key : α → κ) (f : α → R) (K : List κ)
    (nd : K.Nodup) : ∀ l : List α, (∀ a ∈ l, key a ∈ K) →
      total (l.map f) = total (K.map fun k => total ((l.filter fun a => key a = k).map f))
  | [], _ => (total_map_zero K _ fun _ _ => rfl).symm
  | a :: l, h => by
    have step : ∀ k : κ, total (((a :: l).filter fun b => key b = k).map f) =
        add (if key a = k then f a else zero) (total ((l.filter fun b => key b = k).map f)) := by
      intro k
      rw [List.filter_cons]
      by_cases e : key a = k
      · rw [ite_eq_left (by simpa using e), ite_eq_left e, List.map_cons, total_cons]
      · rw [ite_eq_right (by simpa using e), ite_eq_right e, zero_add]
    rw [List.map_cons, total_cons, List.map_congr_left fun k _ => step k, total_map_add,
      total_single (key a) (f a) K nd (h a List.mem_cons_self),
      total_by_keys key f K nd l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    have : (l.filter fun b => !b == a).length < l.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length

/-- `total_by_keys` with the distinct keys in order of first appearance. -/
theorem total_by_eraseDups {α κ : Type} [BEq κ] [LawfulBEq κ] [DecidableEq κ] (key : α → κ) (f : α → R)
    (l : List α) :
    total (l.map f) =
      total ((l.map key).eraseDups.map fun k => total ((l.filter fun a => key a = k).map f)) :=
  total_by_keys key f _ (nodup_eraseDups _) l fun _ ha =>
    List.mem_eraseDups.2 (List.mem_map_of_mem ha)

/-! ## Forms -/

/-- The product of a list. -/
def prodL (xs : List R) : R := xs.foldr mul one

theorem prodL_nil : prodL ([] : List R) = one := rfl

theorem prodL_cons (x : R) (xs : List R) : prodL (x :: xs) = mul x (prodL xs) := rfl

theorem eval_foldl_add (ρ : Nat → Nat → R) :
    ∀ (fs : List Form) (a : Form),
      (fs.foldl Form.add a).eval ρ = add (a.eval ρ) (total (fs.map (Form.eval ρ)))
  | [], a => (add_zero _).symm
  | f :: fs, a => by
    rw [List.foldl_cons, eval_foldl_add ρ fs, Form.eval, List.map_cons, total_cons, add_assoc]

theorem eval_sum (ρ : Nat → Nat → R) (fs : List Form) :
    (Form.sum fs).eval ρ = total (fs.map (Form.eval ρ)) := by
  rw [Form.sum, eval_foldl_add, Form.eval, zero_add]

theorem eval_foldl_mul (ρ : Nat → Nat → R) :
    ∀ (fs : List Form) (a : Form),
      (fs.foldl Form.mul a).eval ρ = mul (a.eval ρ) (prodL (fs.map (Form.eval ρ)))
  | [], a => (LawfulCommRing.mul_one _).symm
  | f :: fs, a => by
    rw [List.foldl_cons, eval_foldl_mul ρ fs, Form.eval, List.map_cons, prodL_cons, mul_assoc]

theorem eval_prod (ρ : Nat → Nat → R) (fs : List Form) :
    (Form.prod fs).eval ρ = prodL (fs.map (Form.eval ρ)) := by
  rw [Form.prod, eval_foldl_mul, Form.eval, LawfulCommRing.one_mul]

/-! ## Equality weights -/

theorem tab_nil (i : Nat) : tab ([] : List R) i = one := rfl

theorem tab_cons (x : R) (xs : List R) (i : Nat) :
    tab (x :: xs) i = mul (if i % 2 = 1 then x else add one x) (tab xs (i / 2)) := rfl

theorem tab_append : ∀ (p q : List R) (i : Nat),
    tab (p ++ q) i = mul (tab p (i % 2 ^ p.length)) (tab q (i / 2 ^ p.length))
  | [], q, i => by
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.mod_one, Nat.div_one]
    exact (LawfulCommRing.one_mul _).symm
  | x :: p, q, i => by
    have e1 : i % 2 ^ (p.length + 1) % 2 = i % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    have e2 : i % 2 ^ (p.length + 1) / 2 = i / 2 % 2 ^ p.length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have e3 : i / 2 ^ (p.length + 1) = i / 2 / 2 ^ p.length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [List.cons_append, tab_cons, tab_append p q, tab_cons, List.length_cons, e1, e2, e3, mul_assoc]

/-- Only the low `length` bits of an index matter. -/
theorem tab_mod (p : List R) (i : Nat) : tab p i = tab p (i % 2 ^ p.length) := by
  have h := tab_append p [] i
  rw [List.append_nil, tab_nil, LawfulCommRing.mul_one] at h
  exact h

/-- The weight at a point split after `n` coordinates. -/
theorem tab_split (l : List R) (n : Nat) (hn : n ≤ l.length) (i : Nat) :
    tab l i = mul (tab (l.take n) (i % 2 ^ n)) (tab (l.drop n) (i / 2 ^ n)) := by
  have h := tab_append (l.take n) (l.drop n) i
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at h
  exact h

theorem tab_even (x : R) (xs : List R) (k : Nat) : tab (x :: xs) (2 * k) = mul (add one x) (tab xs k) := by
  rw [tab_cons, ite_eq_right (by omega), show 2 * k / 2 = k by omega]

theorem tab_odd (x : R) (xs : List R) (k : Nat) : tab (x :: xs) (2 * k + 1) = mul x (tab xs k) := by
  rw [tab_cons, ite_eq_left (by omega), show (2 * k + 1) / 2 = k by omega]

theorem tab_snoc_lo (x : R) (xs : List R) {i : Nat} (hi : i < 2 ^ xs.length) :
    tab (xs ++ [x]) i = mul (tab xs i) (add one x) := by
  rw [tab_snoc, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, ite_eq_right (by decide)]

theorem tab_snoc_hi (x : R) (xs : List R) {i : Nat} (hi : i < 2 ^ xs.length) :
    tab (xs ++ [x]) (2 ^ xs.length + i) = mul (tab xs i) x := by
  have hm : (2 ^ xs.length + i) % 2 ^ xs.length = i := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hd : (2 ^ xs.length + i) / 2 ^ xs.length = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hi]
  rw [tab_snoc, hm, hd, ite_eq_left rfl]

section Two
variable (two : ∀ x : R, add x x = zero)
include two

theorem one_add_add_self (x : R) : add (add one x) x = one := by
  rw [add_assoc, two, add_zero]

theorem add_pair (a b : R) : add a (add b b) = a := by rw [two, add_zero]

/-- `(1 + x)(1 + y) + x y = 1 + x + y`. -/
theorem pair_eq (x y : R) : add (mul (add one x) (add one y)) (mul x y) = add (add one x) y := by
  rw [show add (mul (add one x) (add one y)) (mul x y) = add (add (add one x) y) (add (mul x y) (mul x y)) by
    simp only [left_distrib, right_distrib, LawfulCommRing.one_mul, LawfulCommRing.mul_one]; ac_rfl, add_pair two]

/-- The weights of a point add up to one. -/
theorem sum_tab : ∀ xs : List R, total ((List.range (2 ^ xs.length)).map (tab xs)) = one
  | [] => by
    show add (tab [] 0) zero = one
    rw [add_zero]; rfl
  | x :: xs => by
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, total_range_double]
    simp only [tab_even, tab_odd]
    rw [List.map_congr_left fun k _ => (right_distrib (add one x) x (tab xs k)).symm,
      one_add_add_self two, total_map_mul_left, sum_tab xs, LawfulCommRing.one_mul]

/-- The weights of two points of the same length, paired index by index. -/
theorem sum_tab_tab : ∀ xs ys : List R, xs.length = ys.length →
    total ((List.range (2 ^ xs.length)).map fun b => mul (tab xs b) (tab ys b)) =
      prodL ((xs.zip ys).map fun p => add (add one p.1) p.2)
  | [], [], _ => by
    show add (mul (tab [] 0) (tab [] 0)) zero = one
    rw [add_zero, tab_nil, LawfulCommRing.mul_one]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, total_range_double]
    simp only [tab_even, tab_odd]
    have key : ∀ k : Nat,
        add (mul (mul (add one x) (tab xs k)) (mul (add one y) (tab ys k)))
          (mul (mul x (tab xs k)) (mul y (tab ys k))) =
        mul (add (add one x) y) (mul (tab xs k) (tab ys k)) := by
      intro k
      rw [show mul (mul (add one x) (tab xs k)) (mul (add one y) (tab ys k)) =
          mul (mul (add one x) (add one y)) (mul (tab xs k) (tab ys k)) by ac_rfl,
        show mul (mul x (tab xs k)) (mul y (tab ys k)) = mul (mul x y) (mul (tab xs k) (tab ys k)) by
          ac_rfl, ← right_distrib, pair_eq two]
    rw [List.map_congr_left fun k _ => key k, total_map_mul_left, sum_tab_tab xs ys h',
      List.zip_cons_cons, List.map_cons, prodL_cons]

end Two

/-! ## Literals, points and coordinate lists -/

theorem eval_lit (ρ : Nat → Nat → R) (x : Form) (b : Bool) :
    (lit x b).eval ρ = if b then x.eval ρ else add one (x.eval ρ) := by
  unfold lit
  cases b
  · rfl
  · rfl

/-- The product of the literals of the coordinates from `k` on is the weight
of the index shifted down by `k`. -/
theorem prod_lits (ρ : Nat → Nat → R) (i : Nat) : ∀ (xs : List Form) (k : Nat),
    prodL (((xs.zipIdx k).map fun (p : Form × Nat) => lit p.1 (i.testBit p.2)).map (Form.eval ρ)) =
      tab (xs.map (Form.eval ρ)) (i / 2 ^ k)
  | [], _ => rfl
  | x :: xs, k => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, prodL_cons, prod_lits ρ i xs (k + 1),
      List.map_cons, tab_cons, eval_lit, Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases h : i / 2 ^ k % 2 = 1
    · rw [ite_eq_left (by simpa using h), ite_eq_left h]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]

/-- `point pt i` is the weight of `i` at the point's values. -/
theorem eval_point (ρ : Nat → Nat → R) (pt : List Form) (i : Nat) :
    (point pt i).eval ρ = tab (pt.map (Form.eval ρ)) i := by
  rw [point, eval_prod, show pt.zipIdx = pt.zipIdx 0 from rfl]
  have h := prod_lits ρ i pt 0
  rw [Nat.pow_zero, Nat.div_one] at h
  exact h

theorem drop_zipIdx {α : Type} : ∀ (l : List α) (k n : Nat), (l.zipIdx k).drop n = (l.drop n).zipIdx (k + n)
  | [], _, _ => by simp
  | _ :: _, k, 0 => rfl
  | _ :: l, k, n + 1 => by
    rw [List.zipIdx_cons, List.drop_succ_cons, List.drop_succ_cons, drop_zipIdx l (k + 1) n,
      Nat.add_assoc, Nat.add_comm 1 n]

/-- `rowSel rs pos n` is the weight of the coordinates of `rs` from `n` up
at the high part of `pos`. -/
theorem eval_rowSel (ρ : Nat → Nat → R) (rs : List Form) (pos n : Nat) :
    (rowSel rs pos n).eval ρ = tab ((rs.drop n).map (Form.eval ρ)) (pos / 2 ^ n) := by
  rw [rowSel, eval_prod, show rs.zipIdx = rs.zipIdx 0 from rfl, drop_zipIdx, Nat.zero_add]
  exact prod_lits ρ pos _ n

/-- `agree a b` is the product of `1 + x + y` over the paired coordinates. -/
theorem eval_agree (ρ : Nat → Nat → R) : ∀ a b : List Form,
    (agree a b).eval ρ =
      prodL (((a.map (Form.eval ρ)).zip (b.map (Form.eval ρ))).map fun p => add (add one p.1) p.2)
  | a, b => by
    rw [agree, eval_prod, List.map_map]
    induction a generalizing b with
    | nil => rfl
    | cons x a ih =>
      cases b with
      | nil => rfl
      | cons y b =>
        simp only [List.zip_cons_cons, List.map_cons, prodL_cons, Function.comp]
        rw [← ih b]
        rfl


/-! ## The nine tables -/

section Tables
variable {S : Shape} (hS : S.Ok) (inp : Nat → R)
include hS

theorem tableVal_input {n : Nat} (hn : n < S.inputCount) : tableVal S inp 0 n = inp n := by
  rw [tableVal, ite_eq_left rfl, ite_eq_left hn]

omit hS in
theorem tableVal_tab {t : Nat} (ht : t ≠ 0) {pt : List Nat} (hp : S.tablePoints[t - 1]? = some pt)
    {i : Nat} (hi : i < 2 ^ pt.length) : tableVal S inp t i = tab (pt.map inp) i := by
  rw [tableVal, ite_eq_right ht, hp]
  exact ite_eq_left hi

omit [LawfulCommRing R] in
theorem rV_length : (rV S inp).length = S.rowBits := by
  rw [rV, List.length_map, hS.rows]

omit [LawfulCommRing R] in
theorem sV_length : (sV S inp).length = S.wordBits := by
  rw [sV, List.length_map, hS.words]

omit [LawfulCommRing R] in
theorem uLoV_length : (uLoV S inp).length = 6 := by
  rw [uLoV, List.length_map, hS.bits]

omit [LawfulCommRing R] in
theorem vLoV_length : (vLoV S inp).length = 6 := by
  rw [vLoV, List.length_map, hS.vbits]

theorem tableVal_tU {b : Nat} (hb : b < 64) : tableVal S inp tU b = tab (uLoV S inp) b :=
  tableVal_tab inp (by decide) (pt := S.uNodes.take 6) rfl (by rw [hS.bits]; exact hb)

theorem tableVal_tUhi {x : Nat} (hx : x < 8) : tableVal S inp tUhi x = tab ((uLoV S inp).drop 3) x := by
  rw [tableVal_tab inp (by decide) (pt := (S.uNodes.take 6).drop 3) rfl
    (by rw [List.length_drop, hS.bits]; exact hx), List.map_drop]; rfl

theorem tableVal_tVhi {x : Nat} (hx : x < 8) : tableVal S inp tVhi x = tab ((vLoV S inp).drop 3) x := by
  rw [tableVal_tab inp (by decide) (pt := (S.vNodes.take 6).drop 3) rfl
    (by rw [List.length_drop, hS.vbits]; exact hx), List.map_drop]; rfl

theorem tableVal_tLow {k : Nat} (hk : k < 64) :
    tableVal S inp tLow k = tab ((sV S inp).take 3 ++ (rV S inp).take 3) k := by
  have := hS.rowBits; have := hS.wordBits
  rw [tableVal_tab inp (by decide) (pt := S.sNodes.take 3 ++ S.rNodes.take 3) rfl
    (by rw [List.length_append, List.length_take, List.length_take, hS.rows, hS.words,
      Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]; exact hk),
    List.map_append, List.map_take, List.map_take]; rfl

theorem tableVal_tMid {k : Nat} (hk : k < 64) :
    tableVal S inp tMid k = tab (((sV S inp).drop 3).take 2 ++ ((rV S inp).drop 3).take 4) k := by
  have := hS.rowBits; have := hS.wordBits
  rw [tableVal_tab inp (by decide) (pt := (S.sNodes.drop 3).take 2 ++ (S.rNodes.drop 3).take 4) rfl
    (by rw [List.length_append, List.length_take, List.length_take, List.length_drop,
      List.length_drop, hS.rows, hS.words, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        exact hk),
    List.map_append, List.map_take, List.map_take, List.map_drop, List.map_drop]; rfl

theorem tableVal_tHiR {k : Nat} (hk : k < 2 ^ (S.rowBits - 7)) :
    tableVal S inp tHiR k = tab ((rV S inp).drop 7) k := by
  rw [tableVal_tab inp (by decide) (pt := S.rNodes.drop 7) rfl
    (by rw [List.length_drop, hS.rows]; exact hk), List.map_drop]; rfl

theorem tableVal_tHiLo {k : Nat} (hk : k < 32) :
    tableVal S inp tHiLo k = tab (((sV S inp).drop 5).take 5) k := by
  have := hS.wordBits
  rw [tableVal_tab inp (by decide) (pt := (S.sNodes.drop 5).take 5) rfl
    (by rw [List.length_take, List.length_drop, hS.words, Nat.min_eq_left (by omega)]; exact hk),
    List.map_take, List.map_drop]; rfl

theorem tableVal_tHiHi {k : Nat} (hk : k < 2 ^ (S.wordBits - 10)) :
    tableVal S inp tHiHi k = tab ((sV S inp).drop 10) k := by
  rw [tableVal_tab inp (by decide) (pt := S.sNodes.drop 10) rfl
    (by rw [List.length_drop, hS.words]; exact hk), List.map_drop]; rfl

theorem tableVal_tLow7 {k : Nat} (hk : k < 128) : tableVal S inp tLow7 k = tab ((rV S inp).take 7) k := by
  have := hS.rowBits
  rw [tableVal_tab inp (by decide) (pt := S.rNodes.take 7) rfl
    (by rw [List.length_take, hS.rows, Nat.min_eq_left (by omega)]; exact hk), List.map_take]; rfl

/-- The weight of a row: its low three bits, the next four, and the rest. -/
theorem tab_rV (i : Nat) : tab (rV S inp) i =
    mul (tab ((rV S inp).take 3) (i % 8))
      (mul (tab (((rV S inp).drop 3).take 4) (i / 8 % 16)) (tab ((rV S inp).drop 7) (i / 128))) := by
  have := hS.rowBits
  rw [tab_split (rV S inp) 3 (by rw [rV_length hS]; omega),
    tab_split ((rV S inp).drop 3) 4 (by rw [List.length_drop, rV_length hS]; omega), List.drop_drop,
    show i / 2 ^ 3 / 2 ^ 4 = i / 128 by rw [Nat.div_div_eq_div_mul]]

/-- The weight of a word: bits 0-2, 3-4, 5-9 and the rest. -/
theorem tab_sV (w : Nat) : tab (sV S inp) w =
    mul (tab ((sV S inp).take 3) (w % 8))
      (mul (tab (((sV S inp).drop 3).take 2) (w / 8 % 4))
        (mul (tab (((sV S inp).drop 5).take 5) (w / 32 % 32)) (tab ((sV S inp).drop 10) (w / 1024)))) := by
  have := hS.wordBits
  rw [tab_split (sV S inp) 3 (by rw [sV_length hS]; omega),
    tab_split ((sV S inp).drop 3) 2 (by rw [List.length_drop, sV_length hS]; omega), List.drop_drop,
    tab_split ((sV S inp).drop 5) 5 (by rw [List.length_drop, sV_length hS]; omega), List.drop_drop,
    show w / 2 ^ 3 / 2 ^ 2 = w / 32 by rw [Nat.div_div_eq_div_mul],
    show w / 32 / 2 ^ 5 = w / 1024 by rw [Nat.div_div_eq_div_mul]]

omit hS in
theorem shift_or (a b : Nat) (hb : b < 4) : a <<< 2 ||| b = a * 4 + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show b < 2 ^ 2 from hb), Nat.shiftLeft_eq]

omit hS in
theorem div_pow_lt {i n k : Nat} (h : i < 2 ^ n) (hk : k ≤ n) : i / 2 ^ k < 2 ^ (n - k) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hk]
  exact h

/-- **One entry of the matrix**: the five table entries `mono i w` multiplies
are the weight of row `i` times the weight of word `w`. -/
theorem mono_eval {i w : Nat} (hi : i < 2 ^ S.rowBits) (hw : w < 2 ^ S.wordBits) :
    (mono i w).eval (tableVal S inp) = mul (tab (rV S inp) i) (tab (sV S inp) w) := by
  have hm : ((i >>> 3) % 16) <<< 2 ||| (w >>> 3) % 4 = i / 8 % 16 * 4 + w / 8 % 4 := by
    rw [shift_or _ _ (Nat.mod_lt _ (by decide)), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h7 : i >>> 7 = i / 128 := Nat.shiftRight_eq_div_pow _ _
  have h10 : w >>> 10 = w / 1024 := Nat.shiftRight_eq_div_pow _ _
  have h5 : w >>> 5 = w / 32 := Nat.shiftRight_eq_div_pow _ _
  have hr : i / 128 < 2 ^ (S.rowBits - 7) := div_pow_lt hi hS.rowBits
  have hs : w / 1024 < 2 ^ (S.wordBits - 10) := div_pow_lt hw hS.wordBits
  simp only [mono, Form.eval]
  rw [hm, h7, h10, h5, tableVal_tLow hS inp (by omega), tableVal_tMid hS inp (by omega),
    tableVal_tHiR hS inp hr, tableVal_tHiHi hS inp hs, tableVal_tHiLo hS inp (by omega),
    tab_append, tab_append, tab_rV hS, tab_sV hS]
  have := hS.wordBits
  have l1 : ((sV S inp).take 3).length = 3 := by
    rw [List.length_take, sV_length hS]; omega
  have l2 : (((sV S inp).drop 3).take 2).length = 2 := by
    rw [List.length_take, List.length_drop, sV_length hS]; omega
  rw [l1, l2, show (i % 8 * 8 + w % 8) % 2 ^ 3 = w % 8 by omega,
    show (i % 8 * 8 + w % 8) / 2 ^ 3 = i % 8 by omega,
    show (i / 8 % 16 * 4 + w / 8 % 4) % 2 ^ 2 = w / 8 % 4 by omega,
    show (i / 8 % 16 * 4 + w / 8 % 4) / 2 ^ 2 = i / 8 % 16 by omega]
  ac_rfl

theorem eval_inp {n : Nat} (hn : n ∈ S.uNodes ++ S.vNodes ++ [S.gammaNode]) :
    (P3OrdinaryTape.inp n).eval (tableVal S inp) = inp n :=
  tableVal_input hS inp (hS.nodes n hn)

theorem uLo_eval : (uLo S).map (Form.eval (tableVal S inp)) = uLoV S inp := by
  rw [uLo, uLoV, List.map_map]
  exact List.map_congr_left fun n hn =>
    eval_inp hS inp (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hn)))

theorem vLo_eval : (vLo S).map (Form.eval (tableVal S inp)) = vLoV S inp := by
  rw [vLo, vLoV, List.map_map]
  exact List.map_congr_left fun n hn =>
    eval_inp hS inp (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take hn)))

theorem rForms_eval : (rForms S).map (Form.eval (tableVal S inp)) = rV S inp := by
  rw [rForms, rV, List.map_map]
  exact List.map_congr_left fun n hn =>
    eval_inp hS inp (List.mem_append_left _ (List.mem_append_left _
      (List.mem_of_mem_drop (List.mem_of_mem_take hn))))

theorem eval_gamma : (gamma S).eval (tableVal S inp) = inp S.gammaNode :=
  eval_inp hS inp (List.mem_append_right _ (List.mem_singleton_self _))

end Tables

/-! ## Rows and words an ordinary gate side reads -/

theorem mem_words_fits {row : SlabAndRow} (h : row ∈ words) : P3S03Program.RowFits row := by
  unfold words at h
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 h
  exact P3S03Program.moveRow_fits r

theorem side_fits {row : SlabAndRow} (h : P3S03Program.RowFits row) {l : SlabLin} (hl : l ∈ sides row) :
    P3S03Program.SideFits l := by
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Every (side, shift, row, word) an ordinary gate side reads has side
below three, row below 2^14 and word below 2^16. -/
theorem entries_bounds (lay : P3S03Program.Layout) :
    ∀ e ∈ entries, e.1 < 3 ∧ e.2.2.1 < 16384 ∧ e.2.2.2 < 65536 := by
  have hwl := P3S03Program.words_length
  have lay' : copies.length ≤ 512 := lay
  have hc : copyRow = 4096 := rfl
  have hp : publicRow = 4608 := rfl
  have hs : start = 49152 := rfl
  have hz : PanZk.Pool.Pool5JoinSplitEvm.Ports.zeroWord = 859 := rfl
  intro e he
  unfold entries at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨⟨row, i⟩, hri, he⟩ := List.mem_flatMap.1 he
      obtain ⟨⟨l, side⟩, hls, he⟩ := List.mem_flatMap.1 he
      obtain ⟨⟨w, op⟩, hw, rfl⟩ := List.mem_map.1 he
      have hi := List.mk_mem_zipIdx_iff_getElem?.1 hri
      have il : i < words.length := (List.getElem?_eq_some_iff.1 hi).1
      have hrow : row ∈ words := List.mem_of_getElem? hi
      have hs' := List.mk_mem_zipIdx_iff_getElem?.1 hls
      have sl : side < (sides row).length := (List.getElem?_eq_some_iff.1 hs').1
      have hl : l ∈ sides row := List.mem_of_getElem? hs'
      have := side_fits (mem_words_fits hrow) hl (w, op) hw
      simp only [sides, List.length_cons, List.length_nil] at sl
      exact ⟨sl, by show i < 16384; omega, this⟩
    · obtain ⟨⟨⟨dst, src⟩, i⟩, hci, he⟩ := List.mem_flatMap.1 he
      have hi := List.mk_mem_zipIdx_iff_getElem?.1 hci
      have il : i < copies.length := (List.getElem?_eq_some_iff.1 hi).1
      have hcp : (dst, src) ∈ copies := List.mem_of_getElem? hi
      unfold copies at hcp
      obtain ⟨c, hc', hce⟩ := List.mem_map.1 hcp
      have hcm := (List.mem_filter.1 hc').1
      have h1 := P3S03Program.checkpoint_lt hcm
      have h2 := P3S03Program.address_lt c.1
      simp only [Prod.mk.injEq] at hce
      obtain ⟨rfl, rfl⟩ := hce
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨(by simp), by show copyRow + i < 16384; omega, by show c.2 < 65536; omega⟩
      · exact ⟨(by simp), by show copyRow + i < 16384; omega, h2⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi := List.mem_range.1 hi
    refine ⟨(by simp), by show publicRow + i < 16384; omega, ?_⟩
    show start + (if i < 44 then i else PanZk.Pool.Pool5JoinSplitEvm.Ports.zeroWord) < 65536
    split <;> omega

/-- Every nonzero side constant has side below three and row below 2,195. -/
theorem constEntries_bounds : ∀ e ∈ constEntries, e.1 < 3 ∧ e.2.2 < 2195 := by
  have hwl := P3S03Program.words_length
  intro e he
  unfold constEntries at he
  obtain ⟨⟨row, i⟩, hri, he⟩ := List.mem_flatMap.1 he
  obtain ⟨⟨l, side⟩, hls, he⟩ := List.mem_filterMap.1 he
  have hi := List.mk_mem_zipIdx_iff_getElem?.1 hri
  have il : i < words.length := (List.getElem?_eq_some_iff.1 hi).1
  have hs' := List.mk_mem_zipIdx_iff_getElem?.1 hls
  have sl : side < (sides row).length := (List.getElem?_eq_some_iff.1 hs').1
  simp only [sides, List.length_cons, List.length_nil] at sl
  dsimp only at he
  by_cases hz : l.constWord = 0#64
  · rw [ite_eq_left hz] at he; cases he
  · rw [ite_eq_right hz] at he
    cases he
    exact ⟨sl, by show i < 2195; omega⟩

end Ring

#assert_std_axioms total_by_eraseDups sum_tab sum_tab_tab eval_point eval_rowSel eval_agree mono_eval
  entries_bounds constEntries_bounds

end Dreggference.Evm.P3OrdinaryTape
