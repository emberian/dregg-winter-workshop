-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3HidingCert

/-!
# The wiring fields of a sparse table

`P3HidingMaps.wirePacket` is the wiring prover's message stream on a
committed table: the share round, then one product round per variable of the
weights against the table folded at the coins so far. `P3HidingCert.wiresOK`
needs those fields on every generator of a certificate, and a generator has
few nonzero bits next to the `2^23` of the table.

This module evaluates the fields over the entries of a sparse table. A table
is a list of (index, value) entries (`sem`). Folding it at a coin folds each
entry (`foldS`, `foldS_sem`), and the two fields of a product round are sums
over the entries (`lowS`, `leadS`, `lowS_eq`, `leadS_eq`), so with the weight
tables of the rounds (`tables`: the weights, then the weights folded at each
coin) the whole stream is `sparseFields` (`sparse_round`), and `wire_sparse`
is the statement for `wirePacket`: for every weight table, every tape and
every table whose share fold is `sem sp`,

    fields (wirePacket w z n) [] (s :: ts) = dotS w sp0 :: sparseFields (tables w ts) sp ts.

The cost is two products per entry and round, given the weight tables. The
weight tables do not depend on the sparse table, so one tape needs them
once. Nothing here computes them fast: `tables w ts` is the definition, and
for the S03 weights (`P3S03Program.system`'s `weight`, a sum over all gate
bits for each table bit) a table built from the gate sides' terms, with a
theorem that it equals `tables`, is still to be written.
-/
namespace Dreggference.Evm.P3HidingWire
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3HidingMaps

/-! ## Sparse tables -/

section Sparse
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The table with value `e.2` at index `e.1` and zero elsewhere. -/
def single (e : Nat × R) (j : Nat) : R := if e.1 = j then e.2 else zero

/-- The table a list of (index, value) entries stands for: entry values at
the same index add. -/
def sem (sp : List (Nat × R)) (j : Nat) : R := (sp.map fun e => single e j).foldr add zero

omit [DecidableEq R] in
/-- An additive reading of a sparse table is the sum of its readings of the
entries. -/
theorem sem_linear (Φ : (Nat → R) → R) (h0 : Φ (fun _ => zero) = zero)
    (hadd : ∀ f g, Φ (fun j => add (f j) (g j)) = add (Φ f) (Φ g)) :
    ∀ sp : List (Nat × R), Φ (sem sp) = (sp.map fun e => Φ (single e)).foldr add zero
  | [] => h0
  | e :: sp => by
    show Φ (fun j => add (single e j) (sem sp j)) = add (Φ (single e)) _
    rw [hadd, sem_linear Φ h0 hadd sp]

omit [DecidableEq R] in
private theorem foldr_congr {f g : Nat × R → R} : ∀ (sp : List (Nat × R)),
    (∀ e ∈ sp, f e = g e) → (sp.map f).foldr add zero = (sp.map g).foldr add zero
  | [], _ => rfl
  | e :: sp, h => by
    show add (f e) _ = add (g e) _
    rw [h e List.mem_cons_self, foldr_congr sp fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `Σ_i w i · b i` over the entries of `b`. -/
def dotS (w : Nat → R) (sp : List (Nat × R)) : R := (sp.map fun e => mul (w e.1) e.2).foldr add zero

/-- The value at zero of a product round, over the entries of `b`. -/
def lowS (a : Nat → R) (sp : List (Nat × R)) : R :=
  (sp.map fun e => if e.1 % 2 = 0 then mul (a e.1) e.2 else zero).foldr add zero

/-- The leading coefficient of a product round, over the entries of `b`. -/
def leadS (a : Nat → R) (sp : List (Nat × R)) : R :=
  (sp.map fun e => mul (add (a (2 * (e.1 / 2))) (a (2 * (e.1 / 2) + 1))) e.2).foldr add zero

/-- One fold of a sparse table at the coin `t`, entry by entry. -/
def foldS (sp : List (Nat × R)) (t : R) : List (Nat × R) :=
  sp.map fun e => (e.1 / 2, if e.1 % 2 = 1 then mul t e.2 else mul (add one t) e.2)

omit [DecidableEq R] in
theorem dot_eq (w : Nat → R) (n : Nat) (sp : List (Nat × R)) (bound : ∀ e ∈ sp, e.1 < 2 ^ n) :
    sumTo (fun i => mul (w i) (sem sp i)) (2 ^ n) = dotS w sp := by
  rw [sem_linear (fun b => sumTo (fun i => mul (w i) (b i)) (2 ^ n))
    (sumTo_eq_zero _ fun _ _ => LawfulCommRing.mul_zero _)
    (fun f g => by simp only [LawfulCommRing.left_distrib, sumTo_add])]
  apply foldr_congr
  intro e he
  show sumTo (fun i => mul (w i) (single e i)) (2 ^ n) = mul (w e.1) e.2
  rw [P3HidingCert.sumTo_single _ e.1 _ (bound e he) (fun i _ ne => by
    rw [single, ite_eq_right (Ne.symm ne), LawfulCommRing.mul_zero]), single, ite_eq_left rfl]

omit [DecidableEq R] in
private theorem half_lt {i m : Nat} (h : i < 2 ^ (m + 1)) : i / 2 < 2 ^ m := by
  rw [Nat.pow_succ] at h
  omega

omit [DecidableEq R] in
theorem lowS_eq (a : Nat → R) (m : Nat) (sp : List (Nat × R)) (bound : ∀ e ∈ sp, e.1 < 2 ^ (m + 1)) :
    low a (sem sp) m = lowS a sp := by
  rw [sem_linear (fun b => low a b m)
    (sumTo_eq_zero _ fun _ _ => LawfulCommRing.mul_zero _)
    (fun f g => by simp only [low, LawfulCommRing.left_distrib, sumTo_add])]
  apply foldr_congr
  intro e he
  show sumTo (fun j => mul (a (2 * j)) (single e (2 * j))) (2 ^ m) = _
  by_cases even : e.1 % 2 = 0
  · rw [ite_eq_left even, P3HidingCert.sumTo_single _ (e.1 / 2) _ (half_lt (bound e he))
      (fun j _ ne => by
        rw [single, ite_eq_right (by omega), LawfulCommRing.mul_zero]),
      show 2 * (e.1 / 2) = e.1 by omega, single, ite_eq_left rfl]
  · rw [ite_eq_right even]
    exact sumTo_eq_zero _ fun j _ => by
      rw [single, ite_eq_right (by omega), LawfulCommRing.mul_zero]

omit [DecidableEq R] in
theorem leadS_eq (a : Nat → R) (m : Nat) (sp : List (Nat × R)) (bound : ∀ e ∈ sp, e.1 < 2 ^ (m + 1)) :
    lead a (sem sp) m = leadS a sp := by
  rw [sem_linear (fun b => lead a b m)
    (sumTo_eq_zero _ fun _ _ => by
      rw [LawfulCommRing.add_zero, LawfulCommRing.mul_zero])
    (fun f g => by
      simp only [lead]
      rw [← sumTo_add]
      apply sumTo_congr
      intro j _
      rw [add_add_add_comm (f (2 * j)), LawfulCommRing.left_distrib])]
  apply foldr_congr
  intro e he
  show sumTo (fun j => mul (add (a (2 * j)) (a (2 * j + 1)))
    (add (single e (2 * j)) (single e (2 * j + 1)))) (2 ^ m) = _
  rw [P3HidingCert.sumTo_single _ (e.1 / 2) _ (half_lt (bound e he)) (fun j _ ne => by
    rw [single, single, ite_eq_right (by omega), ite_eq_right (by omega), LawfulCommRing.add_zero,
      LawfulCommRing.mul_zero])]
  congr 1
  by_cases even : e.1 % 2 = 0
  · rw [single, single, ite_eq_left (by omega), ite_eq_right (by omega), LawfulCommRing.add_zero]
  · rw [single, single, ite_eq_right (by omega), ite_eq_left (by omega), LawfulCommRing.zero_add]

omit [DecidableEq R] in
private theorem sub2 (two : ∀ x : R, add x x = zero) (x y : R) : sub x y = add x y := by
  have neg : neg y = y := by
    apply add_left_cancel (a := y)
    rw [add_right_neg, two]
  rw [sub_eq_add_neg, neg]

omit [DecidableEq R] in
private theorem fold_single (two : ∀ x : R, add x x = zero) (e : Nat × R) (t : R) :
    foldLow (single e) t =
      single (e.1 / 2, if e.1 % 2 = 1 then mul t e.2 else mul (add one t) e.2) := by
  funext j
  unfold foldLow
  rw [sub2 two]
  by_cases hj : e.1 / 2 = j
  · by_cases odd : e.1 % 2 = 1
    · rw [single, single, single, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hj,
        ite_eq_left odd, LawfulCommRing.zero_add, LawfulCommRing.add_zero]
    · rw [single, single, single, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hj,
        ite_eq_right odd, LawfulCommRing.zero_add, LawfulCommRing.right_distrib,
        LawfulCommRing.one_mul]
  · rw [single, single, single, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hj,
      LawfulCommRing.add_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

omit [DecidableEq R] in
/-- **Folding a sparse table folds its entries.** -/
theorem foldS_sem (two : ∀ x : R, add x x = zero) (t : R) :
    ∀ sp : List (Nat × R), foldLow (sem sp) t = sem (foldS sp t)
  | [] => by
    funext j
    show add zero (mul t (sub zero zero)) = zero
    rw [sub2 two, LawfulCommRing.add_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | e :: sp => by
    show foldLow (fun j => add (single e j) (sem sp j)) t = fun j => add (single _ j) (sem (foldS sp t) j)
    rw [foldLow_add, foldS_sem two t sp, fold_single two]

/-! ## The product rounds over the entries -/

/-- The fields the product rounds of `Σ_j a j * b j` send along the coins. -/
def roundFields (a b : Nat → R) : Nat → List R → List R
  | m + 1, t :: ts => low a b m :: lead a b m :: roundFields (foldLow a t) (foldLow b t) m ts
  | _, _ => []

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem fields_shift (f : List R → Packet R) (pre : List R) :
    ∀ (ts pref : List R), fields f (pre ++ pref) ts = fields (fun p => f (pre ++ p)) pref ts
  | [], _ => rfl
  | t :: ts, pref => by
    simp only [fields]
    rw [← fields_shift f pre ts (pref ++ [t]), List.append_assoc]

omit [DecidableEq R] in
theorem fields_round : ∀ (ts : List R) (k : Nat) (a b : Nat → R), ts.length ≤ k →
    fields (roundPacket a b k) [] ts = roundFields a b k ts
  | [], k, _, _, _ => by cases k <;> rfl
  | t :: ts, 0, _, _, h => by simp at h
  | t :: ts, m + 1, a, b, h => by
    have shift := fields_shift (roundPacket a b (m + 1)) [t] ts []
    simp only [List.append_nil] at shift
    show low a b m :: ([lead a b m] ++ fields (roundPacket a b (m + 1)) ([] ++ [t]) ts) = _
    rw [List.nil_append, shift]
    show low a b m :: lead a b m :: fields (roundPacket (foldLow a t) (foldLow b t) m) [] ts = _
    rw [fields_round ts m _ _ (by simpa using h)]
    rfl

/-- The weight tables of the rounds: `a`, then `a` folded at each coin. -/
def tables (a : Nat → R) : List R → List (Nat → R)
  | [] => []
  | t :: ts => a :: tables (foldLow a t) ts

/-- The product rounds against a sparse table, over its entries. -/
def sparseFields : List (Nat → R) → List (Nat × R) → List R → List R
  | a :: as, sp, t :: ts => lowS a sp :: leadS a sp :: sparseFields as (foldS sp t) ts
  | _, _, _ => []

omit [DecidableEq R] in
/-- **The product rounds of a sparse table**: with the weight tables of the
rounds, the fields are sums over the table's entries. -/
theorem sparse_round (two : ∀ x : R, add x x = zero) : ∀ (ts : List R) (k : Nat) (a : Nat → R)
    (sp : List (Nat × R)), ts.length ≤ k → (∀ e ∈ sp, e.1 < 2 ^ k) →
    sparseFields (tables a ts) sp ts = roundFields a (sem sp) k ts
  | [], k, _, _, _, _ => by cases k <;> rfl
  | t :: ts, 0, _, _, h, _ => by simp at h
  | t :: ts, m + 1, a, sp, h, bound => by
    show lowS a sp :: leadS a sp :: sparseFields (tables (foldLow a t) ts) (foldS sp t) ts =
      low a (sem sp) m :: lead a (sem sp) m :: roundFields (foldLow a t) (foldLow (sem sp) t) m ts
    rw [sparse_round two ts m (foldLow a t) (foldS sp t) (by simpa using h) (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        exact half_lt (bound x hx)),
      lowS_eq a m sp bound, leadS_eq a m sp bound, foldS_sem two t sp]

omit [DecidableEq R] in
/-- **The wiring fields of a table whose share fold is sparse.** `sp0` holds
the first share (the table at even indices) and `sp` the table folded at the
share coin `s`. -/
theorem wire_sparse (two : ∀ x : R, add x x = zero) (w z : Nat → R) (n : Nat) (s : R) (ts : List R)
    (sp0 sp : List (Nat × R)) (len : ts.length ≤ n)
    (h0 : (fun i => z (2 * i)) = sem sp0) (b0 : ∀ e ∈ sp0, e.1 < 2 ^ n)
    (hs : foldLow z s = sem sp) (bs : ∀ e ∈ sp, e.1 < 2 ^ n) :
    fields (wirePacket w z n) [] (s :: ts) = dotS w sp0 :: sparseFields (tables w ts) sp ts := by
  have shift := fields_shift (wirePacket w z n) [s] ts []
  simp only [List.append_nil] at shift
  show sumTo (fun i => mul (w i) (z (2 * i))) (2 ^ n) ::
    ([] ++ fields (wirePacket w z n) ([] ++ [s]) ts) = _
  rw [List.nil_append, List.nil_append, shift]
  show _ :: fields (roundPacket w (foldLow z s) n) [] ts = _
  rw [fields_round ts n _ _ len, hs, ← sparse_round two ts n w sp len bs, ← dot_eq w n sp0 b0, ← h0]

end Sparse

end Dreggference.Evm.P3HidingWire

open Dreggference.Evm.P3HidingWire in
#assert_std_axioms sem_linear dot_eq lowS_eq leadS_eq foldS_sem fields_round sparse_round wire_sparse
