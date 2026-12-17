-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinarySplit
import Dreggference.Evm.P3OrdinaryTables
import Dsig.Piop.TwistOneBit

/-!
# The compiler's sums are the ordinary gates of the S03 program

`P3OrdinaryMeaning` states the ordinary gates' part of the verifier's last
check twice: read off `P3S03Program.system` (`ordConst`, `ordMatrix`) and as
the sums over the compiler's lists `constEntries` and `entries` that the tape
is built from (`constantVal`, `matrixVal`). This file proves the two equal on
the inputs `inputs u v g pub` that `P3NativeOrdinary.progLayout` places, for
every gate point `u`, table point `v`, `gamma` and statement, in every ring of
characteristic two:

* `matrixVal_spec`: `matrixVal s03 (inputs u v g pub) = ordMatrix pub u g (v.take 22)`.
* `constantVal_spec`: `constantVal s03 (inputs u v g pub) (fixedVal (inputs u v g pub)) = ordConst pub u g`.

The proofs never evaluate `words`, `copies` or `entries`: they split the 2^14
ordinary rows by kind (`rows_split`) with the one fact about the graph that is
a hypothesis, `P3S03Program.Layout`, and `words_length`.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.P3S03Graph Dreggference.Evm.P3S03Program Dreggference.Evm.P3Linear

variable {R : Type} [LawfulIntegralDomain R]

/-! ## Sums of lists -/

theorem total_range (f : Nat → R) : ∀ n, total ((List.range n).map f) = sumTo f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, total_append, total_range f n]
    show add _ (add (f n) zero) = add _ (f n)
    rw [add_zero]

theorem mle_total {α : Type} (l : List α) (F : α → Nat → R) (rs : List R) :
    mle (fun x => total (l.map fun t => F t x)) rs = total (l.map fun t => mle (F t) rs) := by
  induction l with
  | nil => exact mle_const zero rs
  | cons t ts ih =>
    show mle (fun x => add (F t x) (total (ts.map fun t => F t x))) rs =
      add (mle (F t) rs) (total (ts.map fun t => mle (F t) rs))
    rw [mle_add, ih]

theorem sumTo_succ_left (f : Nat → R) (m : Nat) :
    sumTo f (m + 1) = add (f 0) (sumTo (fun i => f (i + 1)) m) := by
  rw [Nat.add_comm, sumTo_add_len]
  show add (add zero (f 0)) _ = _
  rw [zero_add]
  congr 1
  apply sumTo_congr
  intro i _
  rw [Nat.add_comm]

/-- The entries an indexed `flatMap` produces, summed, are the sum over the
indices of each element's entries. -/
theorem total_zipIdx {α β : Type} (d : α) (f : α × Nat → List β) (E : β → R) :
    ∀ (l : List α) (n : Nat), total (((l.zipIdx n).flatMap f).map E) =
      sumTo (fun i => total ((f (l.getD i d, n + i)).map E)) l.length
  | [], _ => rfl
  | x :: xs, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, total_append,
      total_zipIdx d f E xs (n + 1), List.length_cons, sumTo_succ_left]
    congr 1
    apply sumTo_congr
    intro i _
    rw [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 i]

/-- The part of a sum between `a` and `a + m`. -/
def window (a m : Nat) (g : Nat → R) (k : Nat) : R := if a ≤ k ∧ k < a + m then g (k - a) else zero

theorem sumTo_window (g : Nat → R) (a m n : Nat) (h : a + m ≤ n) :
    sumTo (window a m g) n = sumTo g m := by
  obtain ⟨e, rfl⟩ : ∃ e, n = a + m + e := ⟨n - (a + m), by omega⟩
  unfold window
  rw [sumTo_extend (a + m) (fun i hi => ite_eq_right (by omega)) e, sumTo_add_len,
    sumTo_eq_zero a (fun i hi => ite_eq_right (by omega)), zero_add]
  apply sumTo_congr
  intro l _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## Equality weights -/

theorem neg_two (two : ∀ x : R, add x x = zero) (x : R) : neg x = x := by
  have h : add (neg x) (add x x) = neg x := by rw [two, add_zero]
  rw [← add_assoc, add_left_neg, zero_add] at h
  exact h.symm

/-- In characteristic two `tab` is the library's equality table. -/
theorem tab_eq (two : ∀ x : R, add x x = zero) : ∀ (p : List R) (i : Nat), tab p i = eqTab p i
  | [], _ => rfl
  | p :: ps, i => by
    show mul (if i % 2 = 1 then p else add one p) (tab ps (i / 2)) =
      mul (if i % 2 = 1 then p else sub one p) (eqTab ps (i / 2))
    rw [sub_eq_add_neg, neg_two two, tab_eq two ps]

theorem sumTo_mul_unit (f : Nat → R) (a : Nat) : ∀ N, a < N →
    sumTo (fun x => mul (f x) (unit x a)) N = f a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show add (sumTo _ N) (mul (f N) (if a = N then one else zero)) = f a
    by_cases hN : a = N
    · subst hN
      rw [sumTo_eq_zero a (fun i hi => by
          show mul (f i) (if a = i then one else zero) = zero
          rw [ite_eq_right (by omega), mul_zero]),
        ite_eq_left rfl, LawfulCommRing.mul_one, zero_add]
    · rw [sumTo_mul_unit f a N (by omega), ite_eq_right hN, mul_zero, add_zero]

/-- The extension over `j` of the `a`-th entry of the unit table at `j`. -/
theorem mle_unit (w : List R) (a : Nat) (h : a < 2 ^ w.length) :
    mle (fun j => unit j a) w = eqTab w a := by
  rw [← sum_eq_mul_eq_mle]
  exact sumTo_mul_unit (eqTab w) a _ h

/-! ## The table side: one gate side's weights over the table bits -/

/-- What term `x` of a gate side puts on gate bit `b`, at a table point with
bit coordinates `V` and word coordinates `S`. -/
def termW (V S : List R) (x : Nat × SlabShiftOp) (b : Nat) : R :=
  (opBit x.2 b).elim zero fun s => mul (tab V s) (tab S x.1)

/-- The extension over the table bits of a gate side's weight on gate bit `b`,
for a side whose words are below `2 ^ S.length`. -/
theorem mle_linBit (two : ∀ x : R, add x x = zero) (V S : List R) (hV : V.length = 6)
    {l : SlabLin} (hl : ∀ x ∈ l.terms, x.1 < 2 ^ S.length) {b : Nat} (hb : b < 64) :
    mle (fun j => linBit l b (unit j)) (V ++ S) = total (l.terms.map fun x => termW V S x b) := by
  show mle (fun j => total (l.terms.map fun x => termBit b x (unit j))) (V ++ S) = _
  rw [mle_total]
  congr 1
  apply List.map_congr_left
  intro x hx
  unfold termBit termW
  cases e : opBit x.2 b with
  | none => exact mle_const zero _
  | some s =>
    have hs := opBit_lt x.2 b hb s e
    have hx := hl x hx
    show mle (fun j => unit j (64 * x.1 + s)) (V ++ S) = mul (tab V s) (tab S x.1)
    have hlt : 64 * x.1 + s < 2 ^ (V ++ S).length := by
      rw [List.length_append, hV, Nat.pow_add, show (2 : Nat) ^ 6 = 64 from rfl]
      omega
    rw [mle_unit _ _ hlt, ← tab_eq two, tab_append, hV,
      show (64 * x.1 + s) % 2 ^ 6 = s by omega, show (64 * x.1 + s) / 2 ^ 6 = x.1 by omega]

/-! ## The gate side: the ordinary rows -/

/-- **A table on the top coordinates.** A table on `ts.length` coordinates
that vanishes below index `2 ^ ts.length - 1` has extension its value there
times every coordinate. -/
theorem mle_top (Q : Nat → R) : ∀ ts : List R, (∀ i, i < 2 ^ ts.length - 1 → Q i = zero) →
    mle Q ts = ts.foldl mul (Q (2 ^ ts.length - 1))
  | [], _ => rfl
  | a :: ts, h => by
    have hN : 0 < 2 ^ ts.length := Nat.two_pow_pos _
    have h2 : 2 ^ (a :: ts).length = 2 * 2 ^ ts.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    show mle (foldLow Q a) ts = ts.foldl mul (mul (Q (2 ^ (a :: ts).length - 1)) a)
    rw [mle_top (foldLow Q a) ts fun i hi => by
      unfold foldLow
      rw [h (2 * i) (by omega), h (2 * i + 1) (by omega), sub_self, mul_zero, add_zero]]
    unfold foldLow
    rw [h (2 * (2 ^ ts.length - 1)) (by omega), sub_zero, zero_add, mul_comm a,
      show 2 * (2 ^ ts.length - 1) + 1 = 2 ^ (a :: ts).length - 1 by omega]

/-- **The extension over the gate bits of what a block of top gates puts on
each bit.** Gate bit `i` is bit `i % 64` of gate `i / 64`, and the gate point
has six bit coordinates `U`, row coordinates `T` and top coordinates `tops`.
The gates `P` selects are `st ..< st + 2 ^ T.length`, the last block of the
top coordinates, where those are all one. -/
theorem mle_gates (P : Nat → Prop) [DecidablePred P] (st : Nat) (F : Nat → Nat → R)
    (U T tops : List R) (hU : U.length = 6) (hst : st = (2 ^ tops.length - 1) * 2 ^ T.length)
    (hP : ∀ i, P i ↔ 64 * st ≤ i) :
    mle (fun i => if P i then F (i / 64) (i % 64) else zero) (U ++ (T ++ tops)) =
      tops.foldl mul (sumTo (fun k => mul (eqTab T k) (mle (F (st + k)) U)) (2 ^ T.length)) := by
  have h1 : (fun hi => mle (fun lo =>
      if P (lo + 2 ^ U.length * hi) then
        F ((lo + 2 ^ U.length * hi) / 64) ((lo + 2 ^ U.length * hi) % 64)
      else zero) U) = fun hi => if st ≤ hi then mle (F hi) U else zero := by
    funext hi
    rw [hU, show (2 : Nat) ^ 6 = 64 from rfl]
    by_cases h : st ≤ hi
    · rw [ite_eq_left h]
      apply mle_congr
      intro lo hlo
      rw [hU] at hlo
      rw [ite_eq_left ((hP _).2 (by omega))]
      congr 1 <;> omega
    · rw [ite_eq_right h, mle_congr U (w := fun _ => zero) (fun lo hlo => by
        rw [hU] at hlo
        exact ite_eq_right fun hp => h (by have := (hP _).1 hp; omega)),
        mle_const]
  rw [mle_append, h1, mle_append]
  have hR : 0 < 2 ^ T.length := Nat.two_pow_pos _
  rw [mle_top _ tops fun top ht => by
    rw [mle_congr T (w := fun _ => zero) (fun mid hmid => ite_eq_right fun hle => by
      have e1 : 2 ^ T.length * (top + 1) ≤ 2 ^ T.length * (2 ^ tops.length - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at e1
      rw [hst, Nat.mul_comm] at hle
      omega), mle_const]]
  congr 1
  rw [← sum_eq_mul_eq_mle]
  apply sumTo_congr
  intro k _
  rw [ite_eq_left (by rw [hst, Nat.mul_comm]; omega), show k + 2 ^ T.length * (2 ^ tops.length - 1) =
    st + k by rw [hst, Nat.mul_comm]; omega]

/-- `mle_gates` for S03: the ordinary gates are `start ..< start + 2^14`, the
gates whose two top coordinates are one. -/
theorem mle_ordinary (F : Nat → Nat → R) (U T : List R) (a b : R) (hU : U.length = 6)
    (hT : T.length = 14) :
    mle (fun i => if ordinaryBit i then F (i / 64) (i % 64) else zero) (U ++ (T ++ [a, b])) =
      mul b (mul a (sumTo (fun k => mul (eqTab T k) (mle (F (start + k)) U)) (2 ^ 14))) := by
  have hst : start = (2 ^ [a, b].length - 1) * 2 ^ T.length := by
    rw [hT, List.length_cons, List.length_cons, List.length_nil]
    rfl
  rw [mle_gates ordinaryBit start F U T [a, b] hU hst fun i => Iff.rfl, hT]
  show mul (mul _ a) b = _
  rw [mul_comm _ a, mul_comm]

/-! ## The inputs -/

/-- S03's top coordinates are inputs 22 and 23. -/
theorem topVal_s03 (inp : Nat → R) (x : R) : topVal s03 inp x = mul (mul x (inp 22)) (inp 23) := rfl

theorem s03_entries : s03.entries = entries := by simp only [s03]
theorem s03_constEntries : s03.constEntries = constEntries := by simp only [s03]

section Inputs
variable (u v : List R) (g : R) (pub : List (BitVec 64))

theorem point_split (hu : u.length = 22) :
    u = u.take 6 ++ ((u.drop 6).take 14 ++ [u.getD 20 zero, u.getD 21 zero]) := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

omit [LawfulIntegralDomain R] in
theorem table_split (hv : v.length = 23) : v.take 22 = v.take 6 ++ (v.drop 6).take 16 := by
  match v, hv with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem uLoV_inputs (hu : u.length = 22) : uLoV s03 (inputs u v g pub) = u.take 6 := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem rV_inputs (hu : u.length = 22) : rV s03 (inputs u v g pub) = (u.drop 6).take 14 := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem vLoV_inputs (hv : v.length = 23) : vLoV s03 (inputs u v g pub) = v.take 6 := by
  match v, hv with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem sV_inputs (hv : v.length = 23) : sV s03 (inputs u v g pub) = (v.drop 6).take 16 := by
  match v, hv with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem gamma_inputs : inputs u v g pub s03.gammaNode = g := rfl
theorem top_inputs : inputs u v g pub 22 = u.getD 20 zero ∧ inputs u v g pub 23 = u.getD 21 zero :=
  ⟨rfl, rfl⟩

/-- Input `48 + i` is statement word `i` on the bit weights of `u[0:6]`. -/
theorem pub_inputs (hu : u.length = 22) (i : Nat) :
    inputs u v g pub (48 + i) = wordVal s03 (inputs u v g pub) (pub.getD i 0#64) := by
  rw [wordVal, uLoV_inputs u v g pub hu]
  unfold inputs
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

end Inputs

/-! ## One row -/

/-- `opMap op` lists exactly the pairs `(b, s)` with `opBit op b = some s`. -/
theorem total_opMap (op : SlabShiftOp) (H : Nat → Nat → R) :
    total ((opMap op).map fun p => H p.1 p.2) = sumTo (fun b => (opBit op b).elim zero (H b)) 64 := by
  have gen : ∀ n, total (((List.range n).filterMap fun b => (opBit op b).map fun s => (b, s)).map
      fun p => H p.1 p.2) = sumTo (fun b => (opBit op b).elim zero (H b)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, total_append, ih]
      show add _ _ = add _ _
      congr 1
      rw [List.filterMap_cons, List.filterMap_nil]
      show _ = (opBit op n).elim zero (H n)
      cases opBit op n with
      | none => rfl
      | some s => exact add_zero _
  exact gen 64

/-- Summed over the gate bits, a term's table weights are its shift's
selector times the weight of its word. -/
theorem mle_termW (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R)
    (x : Nat × SlabShiftOp) :
    mle (fun b => termW (vLoV S inp) (sV S inp) x b) (uLoV S inp) =
      mul (shiftVal S inp x.2) (tab (sV S inp) x.1) := by
  rw [← sum_eq_mul_eq_mle, uLoV_length hS inp]
  unfold shiftVal
  rw [← total_map_mul_right, total_opMap x.2
    (fun b s => mul (mul (tab (uLoV S inp) b) (tab (vLoV S inp) s)) (tab (sV S inp) x.1))]
  apply sumTo_congr
  intro b _
  unfold termW
  cases opBit x.2 b with
  | none => exact mul_zero _
  | some s =>
    show mul (eqTab _ b) (mul (tab _ s) (tab _ x.1)) = mul (mul (tab _ b) (tab _ s)) (tab _ x.1)
    rw [tab_eq two (uLoV S inp) b, mul_assoc]

/-- The weights of row `r` on gate bit `b`, over the table bits. -/
def Kw (g : R) (V S : List R) (r : SlabAndRow) (b : Nat) : R :=
  add (total (r.a.terms.map fun x => termW V S x b))
    (mul g (add (total (r.b.terms.map fun x => termW V S x b))
      (mul g (total (r.c.terms.map fun x => termW V S x b)))))

/-- Row `i`'s entries, as `entries` lists them. -/
def rowEntries (row : SlabAndRow) (i : Nat) : List (Nat × SlabShiftOp × Nat × Nat) :=
  (sides row).zipIdx.flatMap fun (l, side) => l.terms.map fun (w, op) => (side, op, i, w)

theorem horner_spread (t A B C g : R) :
    mul t (add A (mul g (add B (mul g C)))) =
      add (mul one (mul t A)) (add (mul g (mul t B)) (mul (mul g g) (mul t C))) := by
  rw [left_distrib g B, left_distrib t, left_distrib t, LawfulCommRing.one_mul]
  ac_rfl

/-- **Row `k` of the matrix**: its row weight times its extension over the
gate bits is the sum of `entryVal` over its entries. -/
theorem row_matrix (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R)
    (r : SlabAndRow) (k : Nat) :
    mul (tab (rV S inp) k) (mle (Kw (inp S.gammaNode) (vLoV S inp) (sV S inp) r) (uLoV S inp)) =
      total ((rowEntries r k).map (entryVal S inp)) := by
  have side : ∀ l : SlabLin,
      mle (fun b => total (l.terms.map fun x => termW (vLoV S inp) (sV S inp) x b)) (uLoV S inp) =
        total (l.terms.map fun x => mul (shiftVal S inp x.2) (tab (sV S inp) x.1)) := by
    intro l
    rw [mle_total]
    congr 1
    apply List.map_congr_left
    intro x _
    exact mle_termW two hS inp x
  have ent : ∀ (l : SlabLin) (s : Nat),
      total ((l.terms.map fun (w, op) => (s, op, k, w)).map (entryVal S inp)) =
        mul (gPow S inp s) (mul (tab (rV S inp) k)
          (total (l.terms.map fun x => mul (shiftVal S inp x.2) (tab (sV S inp) x.1)))) := by
    intro l s
    rw [List.map_map, ← total_map_mul_left, ← total_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro ⟨w, op⟩ _
    show mul (gPow S inp s) (mul (shiftVal S inp op) (mul (tab (rV S inp) k) (tab (sV S inp) w))) = _
    ac_rfl
  have e : rowEntries r k = (r.a.terms.map fun (w, op) => (0, op, k, w)) ++
      ((r.b.terms.map fun (w, op) => (1, op, k, w)) ++
        ((r.c.terms.map fun (w, op) => (2, op, k, w)) ++ [])) := rfl
  unfold Kw
  rw [mle_horner, side, side, side, e, List.append_nil, List.map_append, List.map_append,
    total_append, total_append, ent, ent, ent, horner_spread]
  rfl

/-- The constants of row `r` on gate bit `b`. -/
def KC (g : R) (r : SlabAndRow) (b : Nat) : R :=
  add (constBit r.a b) (mul g (add (constBit r.b b) (mul g (constBit r.c b))))

/-- Row `k`'s three side constants, each as `constVal` weights it. -/
def rowConst (S : Shape) (inp : Nat → R) (k : Nat) (r : SlabAndRow) : R :=
  add (constVal S inp (0, r.a.constWord, k))
    (add (constVal S inp (1, r.b.constWord, k)) (constVal S inp (2, r.c.constWord, k)))

theorem mle_constBit (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R)
    (l : SlabLin) :
    mle (constBit l) (uLoV S inp) = wordVal S inp l.constWord := by
  rw [← sum_eq_mul_eq_mle, uLoV_length hS inp, wordVal, total_range]
  apply sumTo_congr
  intro b _
  rw [tab_eq two, mul_comm]
  rfl

/-- **Row `k` of the constant**: its row weight times its extension over the
gate bits is `rowConst`. -/
theorem row_const (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R)
    (r : SlabAndRow) (k : Nat) :
    mul (tab (rV S inp) k) (mle (KC (inp S.gammaNode) r) (uLoV S inp)) = rowConst S inp k r := by
  unfold KC
  rw [mle_horner, mle_constBit two hS, mle_constBit two hS, mle_constBit two hS, horner_spread]
  rfl

theorem wordVal_zero {S : Shape} (inp : Nat → R) : wordVal S inp 0#64 = zero := by
  rw [wordVal, total_range]
  exact sumTo_eq_zero _ fun b _ => by
    rw [BitVec.getLsbD_zero]
    exact LawfulCommRing.zero_mul _

theorem wordVal_ones (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R) :
    wordVal S inp (BitVec.allOnes 64) = one := by
  rw [wordVal, List.map_congr_left (g := tab (uLoV S inp)) fun b hb => by
    rw [BitVec.getLsbD_allOnes, decide_eq_true (List.mem_range.1 hb)]
    exact LawfulCommRing.one_mul _]
  have h := sum_tab two (uLoV S inp)
  rw [uLoV_length hS] at h
  exact h

theorem constVal_zero {S : Shape} (inp : Nat → R) (s k : Nat) : constVal S inp (s, 0#64, k) = zero := by
  rw [constVal]
  show mul _ (mul _ (wordVal S inp 0#64)) = zero
  rw [wordVal_zero, mul_zero, mul_zero]

theorem rowConst_zero {S : Shape} (inp : Nat → R) (k : Nat) : rowConst S inp k zeroRow = zero := by
  rw [rowConst]
  show add (constVal S inp (0, 0#64, k)) (add (constVal S inp (1, 0#64, k)) (constVal S inp (2, 0#64, k))) = _
  rw [constVal_zero, constVal_zero, constVal_zero, add_zero, add_zero]

theorem rowConst_fix (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R) (k x : Nat)
    (w : BitVec 64) :
    rowConst S inp k (fixRow x w) =
      add (tab (rV S inp) k) (mul (gPow S inp 2) (mul (tab (rV S inp) k) (wordVal S inp w))) := by
  rw [rowConst]
  show add (constVal S inp (0, BitVec.allOnes 64, k)) (add (constVal S inp (1, 0#64, k))
    (constVal S inp (2, w, k))) = _
  rw [constVal_zero, zero_add]
  show add (mul one (mul _ (wordVal S inp (BitVec.allOnes 64)))) _ = _
  rw [wordVal_ones two hS, LawfulCommRing.one_mul, LawfulCommRing.mul_one]
  rfl

theorem rowConst_same (two : ∀ x : R, add x x = zero) {S : Shape} (hS : S.Ok) (inp : Nat → R)
    (k x y : Nat) :
    rowConst S inp k (sameRow x y) = tab (rV S inp) k := by
  rw [rowConst]
  show add (constVal S inp (0, BitVec.allOnes 64, k)) (add (constVal S inp (1, 0#64, k))
    (constVal S inp (2, 0#64, k))) = _
  rw [constVal_zero, constVal_zero, add_zero, add_zero]
  show mul one (mul _ (wordVal S inp (BitVec.allOnes 64))) = _
  rw [wordVal_ones two hS, LawfulCommRing.one_mul, LawfulCommRing.mul_one]

/-! ## The ordinary rows by kind -/

theorem rowAt_tail (pub : List (BitVec 64)) {g : Nat} (h : publicAt + 44 < g) :
    rowAt pub g = zeroRow := by
  have hs : start = 49152 := rfl
  have hc : copyAt = 53248 := rfl
  have hq : publicAt = 53760 := rfl
  unfold rowAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The 2^14 ordinary rows by kind**: the relocated rows, the copies, the
44 statement rows and the zero row. Every other ordinary row is `zeroRow`. -/
theorem rows_split (lay : Layout) (pub : List (BitVec 64)) (F : Nat → SlabAndRow → R)
    (hz : ∀ k, F k zeroRow = zero) :
    sumTo (fun k => F k (rowAt pub (start + k))) (2 ^ 14) =
      add (add (add (sumTo (fun i => F i (words.getD i zeroRow)) words.length)
          (sumTo (fun i => F (copyRow + i)
            (sameRow (copies.getD i (0, 0)).1 (copies.getD i (0, 0)).2)) copies.length))
        (sumTo (fun i => F (publicRow + i) (fixRow (start + i) (pub.getD i 0#64))) 44))
      (F (publicRow + 44) zeroGate.2) := by
  have hs : start = 49152 := rfl
  have hc : copyAt = 53248 := rfl
  have hq : publicAt = 53760 := rfl
  have hcr : copyRow = 4096 := rfl
  have hpr : publicRow = 4608 := rfl
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have hW := words_length
  have hC : copies.length ≤ 512 := lay
  have point : ∀ k, F k (rowAt pub (start + k)) =
      add (add (add (window 0 words.length (fun i => F i (words.getD i zeroRow)) k)
          (window 4096 copies.length (fun i => F (copyRow + i)
            (sameRow (copies.getD i (0, 0)).1 (copies.getD i (0, 0)).2)) k))
        (window 4608 44 (fun i => F (publicRow + i) (fixRow (start + i) (pub.getD i 0#64))) k))
      (window 4652 1 (fun _ => F (publicRow + 44) zeroGate.2) k) := by
    intro k
    unfold window
    dsimp only
    by_cases k1 : k < 4096
    · rw [rowAt_word pub (by omega), ite_eq_right (show ¬(4096 ≤ k ∧ _) by omega),
        ite_eq_right (show ¬(4608 ≤ k ∧ _) by omega), ite_eq_right (show ¬(4652 ≤ k ∧ _) by omega),
        add_zero, add_zero, add_zero]
      by_cases k0 : k < words.length
      · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
      · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          Option.getD_none, hz]
    by_cases k2 : k < 4608
    · have e : start + k = copyAt + (k - 4096) := by omega
      rw [e, rowAt_copy pub (by omega), ite_eq_right (show ¬(0 ≤ k ∧ _) by omega),
        ite_eq_right (show ¬(4608 ≤ k ∧ _) by omega), ite_eq_right (show ¬(4652 ≤ k ∧ _) by omega),
        zero_add, add_zero, add_zero]
      by_cases k3 : k - 4096 < copies.length
      · rw [ite_eq_left ⟨by omega, by omega⟩, List.getElem?_eq_getElem k3]
        dsimp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k3, Option.getD_some,
          show copyRow + (k - 4096) = k by omega]
      · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
        dsimp only
        exact hz k
    by_cases k4 : k < 4652
    · have e : start + k = publicAt + (k - 4608) := by omega
      rw [e, rowAt_public pub (by omega), ite_eq_right (show ¬(0 ≤ k ∧ _) by omega),
        ite_eq_right (show ¬(4096 ≤ k ∧ _) by omega), ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_right (show ¬(4652 ≤ k ∧ _) by omega), zero_add, zero_add, add_zero,
        show publicRow + (k - 4608) = k by omega]
    by_cases k5 : k = 4652
    · rw [show start + k = publicAt + 44 by omega, rowAt_zero,
        ite_eq_right (show ¬(0 ≤ k ∧ _) by omega), ite_eq_right (show ¬(4096 ≤ k ∧ _) by omega),
        ite_eq_right (show ¬(4608 ≤ k ∧ _) by omega), ite_eq_left ⟨by omega, by omega⟩,
        zero_add, zero_add, zero_add, show publicRow + 44 = k by omega]
    · rw [rowAt_tail pub (by omega), hz, ite_eq_right (show ¬(0 ≤ k ∧ _) by omega),
        ite_eq_right (show ¬(4096 ≤ k ∧ _) by omega), ite_eq_right (show ¬(4608 ≤ k ∧ _) by omega),
        ite_eq_right (show ¬(4652 ≤ k ∧ _) by omega), add_zero, add_zero, add_zero]
  rw [sumTo_congr _ (fun k _ => point k), sumTo_add, sumTo_add, sumTo_add,
    sumTo_window _ 0 _ _ (by omega), sumTo_window _ 4096 _ _ (by omega),
    sumTo_window _ 4608 _ _ (by omega), sumTo_window _ 4652 _ _ (by omega)]
  show add _ (add zero _) = _
  rw [zero_add]

/-! ## The compiler's lists by row -/

private theorem add_congr {a b c d : R} (h1 : a = b) (h2 : c = d) : add a c = add b d := by
  rw [h1, h2]

/-- **`entries` is the rows' entries, row by row**, for any value of an entry. -/
theorem entries_rows (lay : Layout) (pub : List (BitVec 64)) (E : Nat × SlabShiftOp × Nat × Nat → R) :
    total (entries.map E) =
      sumTo (fun k => total ((rowEntries (rowAt pub (start + k)) k).map E)) (2 ^ 14) := by
  rw [rows_split lay pub (fun k r => total ((rowEntries r k).map E)) (fun k => rfl)]
  unfold entries
  rw [List.map_append, List.map_append, total_append, total_append, total_zipIdx zeroRow,
    total_zipIdx (0, 0), List.map_map, total_range, add_assoc _ (sumTo _ 44)]
  refine add_congr (add_congr ?_ ?_) ?_
  · apply sumTo_congr
    intro i _
    rw [Nat.zero_add]
    generalize words.getD i zeroRow = r
    rfl
  · apply sumTo_congr
    intro i _
    rw [Nat.zero_add]
    generalize copies.getD i (0, 0) = c
    rfl
  · show add (sumTo _ 44) _ = _
    refine add_congr ?_ ?_
    · apply sumTo_congr
      intro i hi
      show E (1, SlabShiftOp.id, publicRow + i, start + if i < 44 then i else PanZk.Pool.Pool5JoinSplitEvm.Ports.zeroWord) =
        add (E (1, SlabShiftOp.id, publicRow + i, start + i)) zero
      rw [ite_eq_left hi, add_zero]
    · exact (add_zero _).symm

/-- `constEntries` keeps the nonzero side constants, whose values are the
same as all three. -/
theorem total_constFilter {S : Shape} (inp : Nat → R) (k : Nat) : ∀ xs : List (SlabLin × Nat),
    total ((xs.filterMap fun (l, side) =>
        if l.constWord = 0#64 then none else some (side, l.constWord, k)).map (constVal S inp)) =
      total (xs.map fun x => constVal S inp (x.2, x.1.constWord, k))
  | [] => rfl
  | (l, s) :: xs => by
    rw [List.filterMap_cons, List.map_cons, total_cons, ← total_constFilter inp k xs]
    by_cases h : l.constWord = 0#64
    · simp only [h, ite_true]
      rw [constVal_zero, zero_add]
    · simp only [h, ite_false]
      rfl

theorem constEntries_rows (inp : Nat → R) :
    total (constEntries.map (constVal s03 inp)) =
      sumTo (fun i => rowConst s03 inp i (words.getD i zeroRow)) words.length := by
  unfold constEntries
  rw [total_zipIdx zeroRow]
  apply sumTo_congr
  intro i _
  rw [Nat.zero_add]
  generalize words.getD i zeroRow = r
  show total (([(r.a, 0), (r.b, 1), (r.c, 2)].filterMap fun (l, side) =>
      if l.constWord = 0#64 then none else some (side, l.constWord, i)).map (constVal s03 inp)) = _
  rw [total_constFilter]
  show add _ (add _ (add _ zero)) = _
  rw [add_zero]
  rfl

/-! ## The two readings agree -/

/-- What `ordWeight` puts on gate bit `i` and table bit `j`. -/
def ordW (pub : List (BitVec 64)) (g : R) (i j : Nat) : R :=
  if ordinaryBit i then
    add (linBit (rowAt pub (i / 64)).a (i % 64) (unit j))
      (mul g (add (linBit (rowAt pub (i / 64)).b (i % 64) (unit j))
        (mul g (linBit (rowAt pub (i / 64)).c (i % 64) (unit j)))))
  else zero

/-- **The matrix sum over `entries` is the ordinary gates' matrix reading.**
For every gate point `u`, table point `v`, `gamma` and statement, in every
ring of characteristic two, the sum the tape's matrix form is built from,
on the inputs the EVM interpreter places, is the extension of the ordinary
gates' weights in `P3S03Program.system` at the table point without its share
coordinate. `lay` is evaluated by `P3S03Graph.fits` on every build. -/
theorem matrixVal_spec (two : ∀ x : R, add x x = zero) (lay : Layout) (u v : List R) (g : R)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) :
    matrixVal s03 (inputs u v g pub) = ordMatrix pub u g (v.take 22) := by
  have e1 : ordMatrix pub u g (v.take 22) = mle (fun j => mle (fun i => ordW pub g i j) u) (v.take 22) :=
    rfl
  have step : ∀ i, mle (fun j => ordW pub g i j) (v.take 22) =
      if ordinaryBit i then Kw g (v.take 6) ((v.drop 6).take 16) (rowAt pub (i / 64)) (i % 64)
      else zero := by
    intro i
    unfold ordW
    by_cases h : ordinaryBit i
    · simp only [ite_eq_left h]
      have fits := rowAt_fits pub (i / 64)
      have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
      have hV : (v.take 6).length = 6 := by simp [hv]
      have hS : ((v.drop 6).take 16).length = 16 := by simp [hv]
      rw [table_split v hv, mle_horner, mle_linBit two _ _ hV (by rw [hS]; exact fits.1) hb,
        mle_linBit two _ _ hV (by rw [hS]; exact fits.2.1) hb, mle_linBit two _ _ hV (by rw [hS]; exact fits.2.2) hb]
      rfl
    · simp only [ite_eq_right h]
      exact mle_const zero _
  rw [e1, ← mle_swap (ordW pub g) u (v.take 22), show (fun i => mle (fun j => ordW pub g i j) (v.take 22)) =
    _ from funext step]
  conv => rhs; rw [point_split u hu]
  rw [mle_ordinary (fun hi lo => Kw g (v.take 6) ((v.drop 6).take 16) (rowAt pub hi) lo) _ _ _ _
    (by simp [hu]) (by simp [hu])]
  have rowk : ∀ k, mul (eqTab ((u.drop 6).take 14) k)
      (mle (Kw g (v.take 6) ((v.drop 6).take 16) (rowAt pub (start + k))) (u.take 6)) =
        total ((rowEntries (rowAt pub (start + k)) k).map (entryVal s03 (inputs u v g pub))) := by
    intro k
    rw [← row_matrix two s03_ok (inputs u v g pub), rV_inputs u v g pub hu, uLoV_inputs u v g pub hu,
      gamma_inputs, vLoV_inputs u v g pub hv, sV_inputs u v g pub hv, tab_eq two]
  rw [sumTo_congr _ (fun k _ => rowk k)]
  rw [matrixVal, topVal_s03, s03_entries, entries_rows lay pub, (top_inputs u v g pub).1, (top_inputs u v g pub).2]
  ac_rfl

/-- **The constant sum over `constEntries` and the fixed rows is the ordinary
gates' constant.** For every gate point `u`, `gamma` and statement, in every
ring of characteristic two, the sum the tape's constant form is built from,
on the inputs the EVM interpreter places, is the extension of the ordinary
gates' side constants in `P3S03Program.system`. `lay` is evaluated by
`P3S03Graph.fits` on every build. -/
theorem constantVal_spec (two : ∀ x : R, add x x = zero) (lay : Layout) (u v : List R) (g : R)
    (pub : List (BitVec 64)) (hu : u.length = 22) :
    constantVal s03 (inputs u v g pub) (fixedVal (inputs u v g pub)) = ordConst pub u g := by
  have e1 : ordConst pub u g =
      mle (fun i => if ordinaryBit i then KC g (rowAt pub (i / 64)) (i % 64) else zero) u := rfl
  rw [e1]
  conv => rhs; rw [point_split u hu]
  rw [mle_ordinary (fun hi lo => KC g (rowAt pub hi) lo) _ _ _ _ (by simp [hu]) (by simp [hu])]
  have rowk : ∀ k, mul (eqTab ((u.drop 6).take 14) k) (mle (KC g (rowAt pub (start + k))) (u.take 6)) =
      rowConst s03 (inputs u v g pub) k (rowAt pub (start + k)) := by
    intro k
    rw [← row_const two s03_ok (inputs u v g pub), rV_inputs u v g pub hu, uLoV_inputs u v g pub hu,
      gamma_inputs, tab_eq two]
  rw [sumTo_congr _ (fun k _ => rowk k), rows_split lay pub (rowConst s03 (inputs u v g pub))
    (rowConst_zero _)]
  rw [constantVal, topVal_s03, s03_constEntries, fixedVal, constEntries_rows, total_range, total_range, total_range, (top_inputs u v g pub).1,
    (top_inputs u v g pub).2]
  have copy : sumTo (fun i => rowConst s03 (inputs u v g pub) (copyRow + i)
      (sameRow (copies.getD i (0, 0)).1 (copies.getD i (0, 0)).2)) copies.length =
        sumTo (fun i => tab (rV s03 (inputs u v g pub)) (copyRow + i)) copies.length :=
    sumTo_congr _ fun i _ => rowConst_same two s03_ok _ _ _ _
  have stmt : sumTo (fun i => rowConst s03 (inputs u v g pub) (publicRow + i)
      (fixRow (start + i) (pub.getD i 0#64))) 44 =
        add (sumTo (fun i => tab (rV s03 (inputs u v g pub)) (publicRow + i)) 44)
          (mul (gPow s03 (inputs u v g pub) 2) (sumTo (fun i =>
            mul (tab (rV s03 (inputs u v g pub)) (publicRow + i)) (inputs u v g pub (48 + i))) 44)) := by
    rw [← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr
    intro i _
    rw [rowConst_fix two s03_ok _ _ _ _, pub_inputs u v g pub hu]
  have zero45 : rowConst s03 (inputs u v g pub) (publicRow + 44) zeroGate.2 =
      tab (rV s03 (inputs u v g pub)) (publicRow + 44) := by
    rw [zeroGate, rowConst_fix two s03_ok _ _ _ _, wordVal_zero, mul_zero, mul_zero, add_zero]
  rw [copy, stmt, zero45]
  show mul (mul (add _ (add (add _ (add (sumTo _ 44) (tab (rV s03 (inputs u v g pub)) (publicRow + 44))))
    _)) _) _ = _
  ac_rfl

end Dreggference.Evm.P3OrdinaryTape

open Dreggference.Evm.P3OrdinaryTape in
#assert_std_axioms matrixVal_spec constantVal_spec rows_split entries_rows
