-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingWeights

/-!
# One lane's wiring fields at the cost of the screen

`P3HidingWire.laneFields w as v V l` is the S03 wiring fields of the table
whose lane `l` holds the word `V p` at high position `p`: the share round
over the first share's entries, then 22 product rounds over the entries of
the share fold (`laneSp`), up to `2 · 64 · 256` entries in every round. This
module evaluates them the way `p3_native_hiding::make_rows` and
`WordResponses` do, and proves it equal.

**Fields of a list of entries** (`fld`, generic in the ring). Field `k` of
`sparseFields` is additive over appended entry lists (`fld_append`), scales
with an entry's value (`fld_scale`), sums over a `flatMap` (`fld_flatMap`),
splits after `m` rounds into the first `2 m` fields and the rest over the
entries folded `m` times (`fld_split`), and over the round tables of a weight
table depends on the entries only through the table they stand for
(`fld_sem`).

**One S03 lane** (`fastLane`). With `as = tables w ts`:
* field 0 is `Σ_g Σ_b bit_b(V g) · w(b + 64 (l + 256 g))`;
* the twelve fields of the six bit rounds are `(1 + s) Λ₀ + s Λ₁`, where
  `Λ_σ = Σ_g Σ_{b ∈ V(g + 256 σ)} C_k(b + 64 (l + 256 g))` and `C(i)` is the
  twelve fields of the single entry `(i, 1)` over the bit rounds (`coefT`,
  computed once per lane and shared by every word value);
* the thirty word-round fields are `sparseFields` over 256 entries, one per
  block `g`, with value `(1 + s) φ(V g) + s φ(V(g + 256))`,
  `φ(a) = Σ_{b ∈ a} eq(ts[0:6], b)`: the 64 bit entries of a word folded at
  the six bit coins and merged (`fld_sem`).

`fastLane_eq`: for every weight table, coins, lane below 256 and words `V`,
the 43 fields agree with `laneFields`, given `coefT` and the bit-coin
equality table `eb` as computed.
-/
namespace Dreggference.Evm.P3HidingFast
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3HidingWire Dreggference.Evm.P3HidingMaps
open Dreggference.Evm.P3HidingWeights (sem_cons)

/-! ## Fields of a list of entries -/

section Generic
variable {R : Type} [LawfulIntegralDomain R]

/-- Field `k` of the product rounds over a list of entries. -/
def fld (as : List (Nat → R)) (sp : List (Nat × R)) (ts : List R) (k : Nat) : R :=
  (sparseFields as sp ts).getD k zero

theorem foldr_add_append (x y : List R) :
    (x ++ y).foldr add zero = add (x.foldr add zero) (y.foldr add zero) := by
  induction x with
  | nil => exact (zero_add _).symm
  | cons a x ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, add_assoc]

theorem lowS_append (a : Nat → R) (x y : List (Nat × R)) : lowS a (x ++ y) = add (lowS a x) (lowS a y) := by
  unfold lowS
  rw [List.map_append, foldr_add_append]

theorem leadS_append (a : Nat → R) (x y : List (Nat × R)) :
    leadS a (x ++ y) = add (leadS a x) (leadS a y) := by
  unfold leadS
  rw [List.map_append, foldr_add_append]

theorem dotS_append (w : Nat → R) (x y : List (Nat × R)) : dotS w (x ++ y) = add (dotS w x) (dotS w y) := by
  unfold dotS
  rw [List.map_append, foldr_add_append]

theorem fld_append : ∀ (as : List (Nat → R)) (sp sp' : List (Nat × R)) (ts : List R) (k : Nat),
    fld as (sp ++ sp') ts k = add (fld as sp ts k) (fld as sp' ts k)
  | [], _, _, _, _ => (add_zero _).symm
  | _ :: _, _, _, [], _ => (add_zero _).symm
  | a :: _, sp, sp', _ :: _, 0 => lowS_append a sp sp'
  | a :: _, sp, sp', _ :: _, 1 => leadS_append a sp sp'
  | a :: as, sp, sp', t :: ts, k + 2 => by
    show fld as (foldS (sp ++ sp') t) ts k = add (fld as (foldS sp t) ts k) (fld as (foldS sp' t) ts k)
    rw [show foldS (sp ++ sp') t = foldS sp t ++ foldS sp' t from List.map_append]
    exact fld_append as _ _ ts k

theorem fld_nil : ∀ (as : List (Nat → R)) (ts : List R) (k : Nat), fld as [] ts k = zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: _, _ :: _, 1 => rfl
  | _ :: as, _ :: ts, k + 2 => fld_nil as ts k

theorem fld_scale : ∀ (as : List (Nat → R)) (ts : List R) (k i : Nat) (c d : R),
    fld as [(i, mul c d)] ts k = mul c (fld as [(i, d)] ts k)
  | [], _, _, _, _, _ => (mul_zero _).symm
  | _ :: _, [], _, _, _, _ => (mul_zero _).symm
  | a :: _, t :: _, 0, i, c, d => by
    show add (if i % 2 = 0 then mul (a i) (mul c d) else zero) zero =
      mul c (add (if i % 2 = 0 then mul (a i) d else zero) zero)
    rw [add_zero, add_zero]
    split
    · rw [mul_lc_aux]
    · exact (mul_zero c).symm
  | a :: _, t :: _, 1, i, c, d => by
    show add (mul (add (a (2 * (i / 2))) (a (2 * (i / 2) + 1))) (mul c d)) zero =
      mul c (add (mul (add (a (2 * (i / 2))) (a (2 * (i / 2) + 1))) d) zero)
    rw [add_zero, add_zero, mul_lc_aux]
  | a :: as, t :: ts, k + 2, i, c, d => by
    show fld as [(i / 2, if i % 2 = 1 then mul t (mul c d) else mul (add one t) (mul c d))] ts k =
      mul c (fld as [(i / 2, if i % 2 = 1 then mul t d else mul (add one t) d)] ts k)
    rw [← fld_scale as ts k (i / 2) c]
    congr 3
    split <;> exact mul_lc_aux _ _ _
where
  mul_lc_aux (x c d : R) : mul x (mul c d) = mul c (mul x d) := by
    rw [← mul_assoc, mul_comm x c, mul_assoc]

theorem fld_single (as : List (Nat → R)) (ts : List R) (k i : Nat) (c : R) :
    fld as [(i, c)] ts k = mul c (fld as [(i, one)] ts k) := by
  rw [← fld_scale, LawfulCommRing.mul_one]

theorem fld_flatMap (as : List (Nat → R)) (ts : List R) (k : Nat) (f : Nat → List (Nat × R)) :
    ∀ n, fld as ((List.range n).flatMap f) ts k = sumTo (fun g => fld as (f g) ts k) n
  | 0 => fld_nil as ts k
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, fld_append, fld_flatMap as ts k f n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

theorem dotS_flatMap (w : Nat → R) (f : Nat → List (Nat × R)) :
    ∀ n, dotS w ((List.range n).flatMap f) = sumTo (fun g => dotS w (f g)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, dotS_append, dotS_flatMap w f n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-- An entry list folded at each coin in turn. -/
def foldSs (sp : List (Nat × R)) : List R → List (Nat × R)
  | [] => sp
  | t :: ts => foldSs (foldS sp t) ts

/-- **The fields split after `m` rounds**: the first `2 m` are those of the
first `m` rounds, the rest those of the later rounds on the folded entries. -/
theorem fld_split : ∀ (m : Nat) (as : List (Nat → R)) (sp : List (Nat × R)) (ts : List R) (k : Nat),
    m ≤ as.length → m ≤ ts.length →
    fld as sp ts k = if k < 2 * m then fld (as.take m) sp (ts.take m) k
      else fld (as.drop m) (foldSs sp (ts.take m)) (ts.drop m) (k - 2 * m)
  | 0, as, sp, ts, k, _, _ => by
    rw [ite_eq_right (by omega)]
    rfl
  | m + 1, [], _, _, _, h, _ => by simp at h
  | m + 1, _ :: _, _, [], _, _, h => by simp at h
  | m + 1, _ :: _, sp, _ :: _, 0, _, _ => by
    rw [ite_eq_left (by omega)]
    rfl
  | m + 1, _ :: _, sp, _ :: _, 1, _, _ => by
    rw [ite_eq_left (by omega)]
    rfl
  | m + 1, a :: as, sp, t :: ts, k + 2, ha, ht => by
    show fld as (foldS sp t) ts k = _
    rw [fld_split m as (foldS sp t) ts k (by simpa using ha) (by simpa using ht)]
    by_cases h : k < 2 * m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (by omega), show k + 2 - 2 * (m + 1) = k - 2 * m by omega]
      rfl

theorem tables_length (a : Nat → R) : ∀ ts : List R, (tables a ts).length = ts.length
  | [] => rfl
  | t :: ts => congrArg (· + 1) (tables_length (foldLow a t) ts)

theorem tables_take : ∀ (m : Nat) (a : Nat → R) (ts : List R),
    (tables a ts).take m = tables a (ts.take m)
  | 0, _, _ => by simp [tables]
  | _ + 1, _, [] => rfl
  | m + 1, a, t :: ts => by
    show a :: (tables (foldLow a t) ts).take m = a :: tables (foldLow a t) (ts.take m)
    rw [tables_take m]

theorem tables_drop : ∀ (m : Nat) (a : Nat → R) (ts : List R),
    (tables a ts).drop m = tables (foldAll a (ts.take m)) (ts.drop m)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | m + 1, a, t :: ts => tables_drop m (foldLow a t) ts

theorem foldSs_sem (two : ∀ x : R, add x x = zero) :
    ∀ (ts : List R) (sp : List (Nat × R)), sem (foldSs sp ts) = foldAll (sem sp) ts
  | [], _ => rfl
  | t :: ts, sp => by
    show sem (foldSs (foldS sp t) ts) = foldAll (foldLow (sem sp) t) ts
    rw [foldSs_sem two ts, foldS_sem two]

theorem foldSs_lt : ∀ (ts : List R) (sp : List (Nat × R)) (n : Nat),
    (∀ e ∈ sp, e.1 < 2 ^ (n + ts.length)) → ∀ e ∈ foldSs sp ts, e.1 < 2 ^ n
  | [], _, n, h => fun e he => by
    have := h e he
    simpa using this
  | t :: ts, sp, n, h => by
    apply foldSs_lt ts (foldS sp t) n
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have := h x hx
    simp only [List.length_cons] at this
    show x.1 / 2 < 2 ^ (n + ts.length)
    rw [show n + (ts.length + 1) = (n + ts.length) + 1 by omega, Nat.pow_succ] at this
    omega

/-- **Over the round tables of a weight table, the fields of a list of entries
depend only on the table it stands for.** -/
theorem fld_sem (two : ∀ x : R, add x x = zero) (a : Nat → R) (n : Nat) (ts : List R)
    (hts : ts.length ≤ n) (sp sp' : List (Nat × R)) (b : ∀ e ∈ sp, e.1 < 2 ^ n)
    (b' : ∀ e ∈ sp', e.1 < 2 ^ n) (h : sem sp = sem sp') (k : Nat) :
    fld (tables a ts) sp ts k = fld (tables a ts) sp' ts k := by
  unfold fld
  rw [sparse_round two ts n a sp hts b, sparse_round two ts n a sp' hts b', h]

/-- `foldAll` over `m` coins as a sum against the equality table. -/
theorem foldAll_sum (f : Nat → R) (rs : List R) (j : Nat) :
    foldAll f rs j = sumTo (fun b => mul (eqTab rs b) (f (b + 2 ^ rs.length * j))) (2 ^ rs.length) := by
  rw [foldAll_eq_mle_low, sum_eq_mul_eq_mle]

end Generic

/-! ## One S03 lane -/

open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingOpening Dreggference.Evm.P3HidingCert

theorem bitF_eq_ite (t : Bool) : bitF t = if t then (one : F) else zero := rfl

theorem mul_ite_zero (c : F) (t : Bool) (x : F) :
    mul c (if t then x else zero) = if t then mul c x else zero := by
  split
  · rfl
  · exact mul_zero c

theorem sumTo_ite_mul (c : F) (f : Nat → Bool) (x : Nat → F) (n : Nat) :
    sumTo (fun b => if f b then mul c (x b) else zero) n = mul c (sumTo (fun b => if f b then x b else zero) n) := by
  rw [← sumTo_mul_left]
  exact sumTo_congr n fun b _ => (mul_ite_zero c (f b) (x b)).symm

/-- The bit-coin equality weight of a word: `φ(a) = Σ_{b ∈ a} eb b`. -/
def phi {R : Type} [LawfulIntegralDomain R] (eb : Nat → R) (a : GF2_64) : R := sumTo (fun b => if a.val.testBit b then eb b else zero) 64

/-- The share-folded value of block `g`'s word, folded at the six bit coins. -/
def zval {R : Type} [LawfulIntegralDomain R] (s : R) (eb : Nat → R) (V : Nat → GF2_64) (g : Nat) : R :=
  add (mul (add one s) (phi eb (V g))) (mul s (phi eb (V (g + 256))))

/-- One entry per block: lane `l`'s words folded at the share and bit coins. -/
def zent {R : Type} [LawfulIntegralDomain R] (s : R) (eb : Nat → R) (V : Nat → GF2_64) (l : Nat) :
    List (Nat × R) :=
  (List.range 256).flatMap fun g => [(l + 256 * g, zval s eb V g)]

/-- `Σ_g Σ_{b ∈ V(g + 256 σ)} C(g, b)`: one share's bits weighted by coefficients. -/
def bitSum {R : Type} [LawfulIntegralDomain R] (V : Nat → GF2_64) (σ : Nat) (C : Nat → Nat → R) : R :=
  sumTo (fun g => sumTo (fun b => if (V (g + 256 * σ)).val.testBit b then C g b else zero) 64) 256

/-- `Σ_g (Λ₀ g + Λ₁ g)` over the blocks whose two shares differ: on a block
whose shares agree the two terms are equal and cancel. -/
def bitSumDiff {R : Type} [LawfulIntegralDomain R] (V : Nat → GF2_64) (C : Nat → Nat → R) : R :=
  sumTo (fun g => if V g = V (g + 256) then zero else
    add (sumTo (fun b => if (V g).val.testBit b then C g b else zero) 64)
      (sumTo (fun b => if (V (g + 256)).val.testBit b then C g b else zero) 64)) 256

/-- **One share's pass where the shares agree**: `(1 + s) Λ₀ + s Λ₁ =
Λ₀ + s Σ_{g : V g ≠ V(g + 256)} (Λ₀ g + Λ₁ g)`. -/
theorem bitSum_share (s : F) (V : Nat → GF2_64) (C : Nat → Nat → F) :
    add (mul (add one s) (bitSum V 0 C)) (mul s (bitSum V 1 C)) =
      add (bitSum V 0 C) (mul s (bitSumDiff V C)) := by
  have e : bitSumDiff V C = add (bitSum V 0 C) (bitSum V 1 C) := by
    unfold bitSumDiff bitSum
    rw [← sumTo_add]
    apply sumTo_congr
    intro g _
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    split
    · rename_i h
      simp only [← h]
      exact (two _).symm
    · rfl
  rw [e]
  generalize bitSum V 0 C = A
  generalize bitSum V 1 C = B
  rw [right_distrib, LawfulCommRing.one_mul, left_distrib, add_assoc]

/-- Entrywise sum of two lists, the shorter read as zeros past its end. -/
def vadd {R : Type} [LawfulIntegralDomain R] : List R → List R → List R
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => add x y :: vadd xs ys

theorem vadd_getD {R : Type} [LawfulIntegralDomain R] : ∀ (xs ys : List R) (k : Nat),
    (vadd xs ys).getD k zero = add (xs.getD k zero) (ys.getD k zero)
  | [], ys, k => by
    show ys.getD k zero = add (([] : List R).getD k zero) _
    rw [List.getD_nil, LawfulCommRing.zero_add]
  | x :: xs, [], k => by
    show (x :: xs).getD k zero = add _ (([] : List R).getD k zero)
    rw [List.getD_nil, LawfulCommRing.add_zero]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, k + 1 => vadd_getD xs ys k

/-- `Σ_{i < n} f i`, entrywise. -/
def vsum {R : Type} [LawfulIntegralDomain R] (f : Nat → List R) : Nat → List R
  | 0 => []
  | n + 1 => vadd (vsum f n) (f n)

theorem vsum_getD {R : Type} [LawfulIntegralDomain R] (f : Nat → List R) (k : Nat) :
    ∀ n, (vsum f n).getD k zero = sumTo (fun i => (f i).getD k zero) n
  | 0 => List.getD_nil
  | n + 1 => by
    show (vadd (vsum f n) (f n)).getD k zero = add (sumTo _ n) _
    rw [vadd_getD, vsum_getD f k n]

theorem ite_getD {R : Type} [LawfulIntegralDomain R] (t : Bool) (x : List R) (k : Nat) :
    (if t then x else []).getD k zero = if t then x.getD k zero else zero := by
  cases t
  · exact List.getD_nil
  · rfl

/-- The bit sums of every field at once: `bitSum` of each entry of the lists `C g b`. -/
def vecBitSum {R : Type} [LawfulIntegralDomain R] (V : Nat → GF2_64) (σ : Nat)
    (C : Nat → Nat → List R) : List R :=
  vsum (fun g => vsum (fun b => if (V (g + 256 * σ)).val.testBit b then C g b else []) 64) 256

/-- `bitSumDiff` of every field at once. -/
def vecBitSumDiff {R : Type} [LawfulIntegralDomain R] (V : Nat → GF2_64) (C : Nat → Nat → List R) :
    List R :=
  vsum (fun g => if V g = V (g + 256) then [] else
    vadd (vsum (fun b => if (V g).val.testBit b then C g b else []) 64)
      (vsum (fun b => if (V (g + 256)).val.testBit b then C g b else []) 64)) 256

theorem vecBitSum_getD {R : Type} [LawfulIntegralDomain R] (V : Nat → GF2_64) (σ : Nat)
    (C : Nat → Nat → List R) (k : Nat) :
    (vecBitSum V σ C).getD k zero = bitSum V σ fun g b => (C g b).getD k zero := by
  unfold vecBitSum bitSum
  rw [vsum_getD]
  exact sumTo_congr _ fun g _ => by
    rw [vsum_getD]
    exact sumTo_congr _ fun b _ => ite_getD _ _ _

theorem vecBitSumDiff_getD {R : Type} [LawfulIntegralDomain R] (V : Nat → GF2_64)
    (C : Nat → Nat → List R) (k : Nat) :
    (vecBitSumDiff V C).getD k zero = bitSumDiff V fun g b => (C g b).getD k zero := by
  unfold vecBitSumDiff bitSumDiff
  rw [vsum_getD]
  refine sumTo_congr _ fun g _ => ?_
  split
  · exact List.getD_nil
  · rw [vadd_getD, vsum_getD, vsum_getD]
    congr 1 <;> exact sumTo_congr _ fun b _ => ite_getD _ _ _

/-- **Lane `l`'s 43 wiring fields, computed as the screen does.** `coefT g b`
holds the twelve bit-round fields of the single entry `(b + 64 (l + 256 g), 1)`,
`eb` the equality table of the six bit coins. The second share is read only on
blocks where it differs from the first (`bitSum_share`). -/
def fastLane {R : Type} [LawfulIntegralDomain R] (w : Nat → R) (as : List (Nat → R)) (v : List R)
    (coefT : Nat → Nat → List R) (eb : Nat → R) (V : Nat → GF2_64) (l : Nat) : List R :=
  let s := v.headD zero
  let f0 := bitSum V 0 fun g b => w (b + 64 * (l + 256 * g))
  let A := vecBitSum V 0 coefT
  let B := vecBitSumDiff V coefT
  let bitsK := fun k => add (A.getD k zero) (mul s (B.getD k zero))
  f0 :: ((List.range 12).map bitsK ++ sparseFields (as.drop 6) (zent s eb V l) (v.tail.drop 6))

private theorem getD_range_map_append (f : Nat → F) (ys : List F) (k : Nat) :
    ((List.range 12).map f ++ ys).getD k zero = if k < 12 then f k else ys.getD (k - 12) zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  simp only [List.length_map, List.length_range]
  split
  · rename_i h
    rw [List.getElem?_map, List.getElem?_range h]
    rfl
  · rw [List.getD_eq_getElem?_getD]

private theorem fld_ite (as : List (Nat → F)) (ts : List F) (k i : Nat) (t : Bool) (c : F) :
    fld as (if t then [(i, c)] else []) ts k = if t then mul c (fld as [(i, one)] ts k) else zero := by
  cases t
  · exact fld_nil as ts k
  · exact fld_single as ts k i c

private theorem dotS_ite (w : Nat → F) (t : Bool) (i : Nat) (c : F) :
    dotS w (if t then [(i, c)] else []) = if t then mul (w i) c else zero := by
  cases t
  · rfl
  · exact add_zero _

/-- The bit part: a field of the six bit rounds over a lane's entries. -/
theorem bits_fld (as : List (Nat → F)) (ts : List F) (s : F) (V : Nat → GF2_64) (l k : Nat) :
    fld as (laneSp s V l) ts k =
      add (mul (add one s) (bitSum V 0 fun g b => fld as [(b + 64 * (l + 256 * g), one)] ts k))
        (mul s (bitSum V 1 fun g b => fld as [(b + 64 * (l + 256 * g), one)] ts k)) := by
  unfold laneSp bitSum
  rw [fld_flatMap, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr
  intro g _
  rw [fld_flatMap, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr
  intro b _
  rw [fld_append, fld_ite, fld_ite]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  rw [mul_ite_zero, mul_ite_zero]

/-- Field 0 over a lane's first share. -/
theorem dot_lane (w : Nat → F) (V : Nat → GF2_64) (l : Nat) :
    dotS w (laneSp zero V l) = bitSum V 0 fun g b => w (b + 64 * (l + 256 * g)) := by
  unfold laneSp bitSum
  rw [dotS_flatMap]
  apply sumTo_congr
  intro g _
  rw [dotS_flatMap]
  apply sumTo_congr
  intro b _
  rw [dotS_append, dotS_ite, dotS_ite]
  simp only [Nat.mul_zero, Nat.add_zero, LawfulCommRing.mul_one, LawfulCommRing.mul_zero, ite_self,
    LawfulCommRing.add_zero]

/-- The six bit coins fold a lane's entries to one value per block. -/
theorem fold_lane (eb : Nat → F) (ts6 : List F) (h6 : ts6.length = 6)
    (he : ∀ b, b < 64 → eb b = eqTab ts6 b) (s : F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256) :
    sem (foldSs (laneSp s V l) ts6) = sem (zent s eb V l) := by
  rw [foldSs_sem two]
  funext W
  rw [foldAll_sum, h6, show (2 : Nat) ^ 6 = 64 from rfl]
  unfold zent
  rw [sem_flatMap]
  by_cases hw : W < 2 ^ 16 ∧ W % 256 = l
  · rw [P3HidingCert.sumTo_single _ (W / 256) 256 (by omega) (fun g _ ne => by
        show add (P3HidingWire.single _ W) zero = zero
        rw [add_zero]
        unfold P3HidingWire.single
        rw [ite_eq_right (by omega)])]
    show _ = add (P3HidingWire.single _ W) zero
    rw [add_zero]
    unfold P3HidingWire.single
    rw [ite_eq_left (by omega)]
    unfold zval phi
    rw [← sumTo_ite_mul, ← sumTo_ite_mul, ← sumTo_add]
    apply sumTo_congr
    intro b hb
    rw [laneSp_sem s V l hl, ite_eq_left ⟨by omega, by omega⟩, he b hb,
      show (b + 64 * W) / 16384 = W / 256 by omega, show (b + 64 * W) % 64 = b by omega,
      left_distrib, bitF_eq_ite, bitF_eq_ite, ← mul_assoc, ← mul_assoc]
    congr 1
    · rw [mul_comm (eqTab ts6 b), mul_assoc, mul_ite_zero, LawfulCommRing.mul_one]
      exact mul_ite_zero _ _ _
    · rw [mul_comm (eqTab ts6 b), mul_assoc, mul_ite_zero, LawfulCommRing.mul_one]
      exact mul_ite_zero _ _ _
  · rw [sumTo_eq_zero 256 (fun g _ => by
        show add (P3HidingWire.single _ W) zero = zero
        rw [add_zero]
        unfold P3HidingWire.single
        rw [ite_eq_right (by omega)])]
    apply sumTo_eq_zero
    intro b hb
    rw [laneSp_sem s V l hl, ite_eq_right (by omega), LawfulCommRing.mul_zero]

theorem zent_lt (s : F) (eb : Nat → F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256) :
    ∀ e ∈ zent s eb V l, e.1 < 2 ^ 16 := by
  intro e he
  simp only [zent, List.mem_flatMap, List.mem_range, List.mem_singleton] at he
  obtain ⟨g, hg, rfl⟩ := he
  show l + 256 * g < 2 ^ 16
  omega

/-- **`fastLane` is `laneFields`**, field by field. -/
theorem fastLane_eq (w : Nat → F) (v : List F) (hv : v.length = 23) (coefT : Nat → Nat → List F)
    (eb : Nat → F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256)
    (hc : ∀ g b, g < 256 → b < 64 →
      coefT g b = sparseFields ((tables w v.tail).take 6) [(b + 64 * (l + 256 * g), one)] (v.tail.take 6))
    (he : ∀ b, b < 64 → eb b = eqTab (v.tail.take 6) b) (k : Nat) (hk : k < 43) :
    (laneFields w (tables w v.tail) v V l).getD k zero =
      (fastLane w (tables w v.tail) v coefT eb V l).getD k zero := by
  obtain ⟨s, ts, rfl⟩ : ∃ s ts, v = s :: ts := by
    cases v with
    | nil => simp at hv
    | cons s ts => exact ⟨s, ts, rfl⟩
  have hts : ts.length = 22 := by simpa using hv
  simp only [List.tail_cons] at hc he
  unfold laneFields fastLane
  simp only [List.headD_cons, List.tail_cons]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hk, ← List.getD_eq_getElem?_getD]
  cases k with
  | zero =>
    show dotS w (laneSp zero V l) = _
    exact dot_lane w V l
  | succ k =>
    rw [List.getD_cons_succ, List.getD_cons_succ, getD_range_map_append]
    change fld (tables w ts) (laneSp s V l) ts k = _
    rw [ fld_split 6 _ _ _ k (by rw [tables_length]; omega) (by omega)]
    by_cases h : k < 12
    · rw [ite_eq_left (by omega), ite_eq_left h, bits_fld]
      have e : ∀ σ, bitSum V σ (fun g b => fld ((tables w ts).take 6) [(b + 64 * (l + 256 * g), one)]
          (ts.take 6) k) = bitSum V σ (fun g b => (coefT g b).getD k zero) := by
        intro σ
        unfold bitSum
        exact sumTo_congr _ fun g hg => sumTo_congr _ fun b hb => by
          simp only []
          rw [hc g b hg hb]
          rfl
      rw [vecBitSum_getD, vecBitSumDiff_getD, e 0, e 1, bitSum_share]
    · rw [ite_eq_right (by omega), ite_eq_right h, show k - 2 * 6 = k - 12 by omega]
      show _ = fld ((tables w ts).drop 6) (zent s eb V l) (ts.drop 6) (k - 12)
      rw [tables_drop]
      refine fld_sem two _ 16 _ (by simp [hts]) _ _ ?_ (zent_lt s eb V l hl)
        (fold_lane eb (ts.take 6) (by simp [hts]) he s V l hl) _
      apply foldSs_lt (ts.take 6) _ 16
      intro e he'
      rw [List.length_take, hts, show min 6 22 = 6 from rfl]
      exact laneSp_lt s V l hl e he'

/-! ## A generator's wiring fields from raw lane columns -/

theorem kEmb_inj {a b : GF2_64} (h : kEmb a = kEmb b) : a = b := by
  have e := congrArg (fun x => co x 0) h
  simp only [co_kEmb, ite_true] at e
  exact e

/-- A word is the sum of its set bits `X^r`. -/
theorem word_bits (y : GF2_64) :
    sumTo (fun r => if y.val.testBit r then GF2_64.ofNat (2 ^ r) else zero) 64 = y := by
  apply kEmb_inj
  rw [kEmb_sum, ← sum_bits]
  apply sumTo_congr
  intro r _
  rw [kOf, bitF_eq, ← kEmb_mul]
  congr 1
  split
  · exact (LawfulCommRing.mul_one _).symm
  · exact (LawfulCommRing.mul_zero _).symm

/-- The raw table of lane `l` at shift `r`: lane `l` holds `D p · X^r`. -/
def rawT (D : Nat → GF2_64) (l r : Nat) : Nat → Nat → GF2_64 :=
  laneT (fun p => mul (D p) (GF2_64.ofNat (2 ^ r))) l

/-- **A generator's cells are a sum of raw tables**: lane `l` at shift `r`
for every set bit `r` of `X^q · E l`. -/
theorem genT_cells (c : P3HidingCert.Cert) (i p l' : Nat) (hl' : l' < 256) :
    c.genT i p l' = sumTo (fun l => sumTo (fun r =>
      if (mul (GF2_64.ofNat (2 ^ (i % 64))) ((c.pair (i / 64)).2 l)).val.testBit r then
        rawT (c.pair (i / 64)).1 l r p l' else zero) 64) 256 := by
  rw [P3HidingCert.sumTo_single _ l' 256 hl' (fun l _ ne => sumTo_eq_zero 64 fun r _ => by
    unfold rawT laneT
    split
    · rw [ite_eq_right (Ne.symm ne)]
    · rfl)]
  have term : ∀ r, (if (mul (GF2_64.ofNat (2 ^ (i % 64))) ((c.pair (i / 64)).2 l')).val.testBit r then
      rawT (c.pair (i / 64)).1 l' r p l' else zero) = mul ((c.pair (i / 64)).1 p)
      (if (mul (GF2_64.ofNat (2 ^ (i % 64))) ((c.pair (i / 64)).2 l')).val.testBit r then
        GF2_64.ofNat (2 ^ r) else zero) := by
    intro r
    unfold rawT laneT
    rw [ite_eq_left rfl]
    split
    · rfl
    · exact (LawfulCommRing.mul_zero _).symm
  rw [sumTo_congr 64 (fun r _ => term r), sumTo_mul_left, word_bits]
  unfold P3HidingCert.Cert.genT tensor
  rw [LawfulCommRing.mul_assoc]

theorem ofCells_zero : ofCells (fun _ _ => (zero : GF2_64)) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [ofCells_bit _ hj]
  show Nat.testBit 0 (bitOf j) = (0 : BitVec s03.bits).getLsbD j
  simp

theorem ofCells_sumTo (T : Nat → Nat → Nat → GF2_64) : ∀ n,
    ofCells (fun p l => sumTo (fun k => T k p l) n) = xorTo (fun k => ofCells (T k)) n
  | 0 => ofCells_zero
  | n + 1 => by
    show ofCells (fun p l => add (sumTo (fun k => T k p l) n) (T n p l)) = xorTo _ n ^^^ ofCells (T n)
    rw [ofCells_add, ofCells_sumTo T n]

theorem ofCells_congr {T T' : Nat → Nat → GF2_64} (h : ∀ p l, l < 256 → T p l = T' p l) :
    ofCells T = ofCells T' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [ofCells_bit _ hj, ofCells_bit _ hj, h _ _ (by rw [laneOf_s03]; exact Nat.mod_lt _ (by decide))]

theorem ofCells_ite (t : Bool) (T : Nat → Nat → GF2_64) :
    ofCells (fun p l => if t then T p l else zero) = if t then ofCells T else 0 := by
  cases t
  · exact ofCells_zero
  · rfl

theorem s03W_zero (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) :
    s03W basis pub u g e v 0 = 0 := by
  have h := s03W_xor basis pub u g e v 0 0
  rw [BitVec.xor_self, BitVec.xor_self] at h
  exact h

/-- **A generator's wiring fields are the XOR of raw lane columns**: lane `l`
at shift `r` for every set bit `r` of `X^q · E l`, each the 43 fields of the
lane whose word at `p` is `D p · X^r`. -/
theorem genWire_raw (c : P3HidingCert.Cert) (free : Nat → Bool) (basis : Nat → F)
    (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) (hv : v ≠ []) (len : v.length ≤ 23)
    (i : Nat) (sym : Sym free (c.genT i)) :
    s03W basis pub u g e v (embed s03 free (pre (ofCells (c.genT i)))) =
      xorTo (fun l => xorTo (fun r =>
        if (mul (GF2_64.ofNat (2 ^ (i % 64))) ((c.pair (i / 64)).2 l)).val.testBit r then
          pack43 (laneFields ((P3S03Program.system basis pub).program.weight u g e)
            (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) v
            (fun p => mul ((c.pair (i / 64)).1 p) (GF2_64.ofNat (2 ^ r))) l)
        else 0) 64) 256 := by
  rw [embed_pre free _ sym, ofCells_congr (fun p l hl => genT_cells c i p l hl), ofCells_sumTo,
    map_xorTo _ (s03W_xor basis pub u g e v)]
  apply xorTo_congr
  intro l hl
  rw [ofCells_sumTo, map_xorTo _ (s03W_xor basis pub u g e v)]
  apply xorTo_congr
  intro r _
  rw [ofCells_ite]
  split
  · show pack43 (s03Wire basis pub u g e v (tableOf (ofCells (laneT _ l)))) = _
    rw [s03Wire_lane basis pub u g e v hv len _ l hl]
  · exact s03W_zero basis pub u g e v

/-- The 43 fields of a lane, packed, computed as the screen does. -/
theorem pack43_fast (w : Nat → F) (v : List F) (hv : v.length = 23) (coefT : Nat → Nat → List F)
    (eb : Nat → F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256)
    (hc : ∀ g b, g < 256 → b < 64 →
      coefT g b = sparseFields ((tables w v.tail).take 6) [(b + 64 * (l + 256 * g), one)] (v.tail.take 6))
    (he : ∀ b, b < 64 → eb b = eqTab (v.tail.take 6) b) :
    pack43 (laneFields w (tables w v.tail) v V l) = pack43 (fastLane w (tables w v.tail) v coefT eb V l) := by
  unfold pack43
  exact congrArg _ (funext fun k => fastLane_eq w v hv coefT eb V l hl hc he k.val k.isLt)

end Dreggference.Evm.P3HidingFast

open Dreggference.Evm.P3HidingFast in
#assert_std_axioms fld_append fld_scale fld_flatMap fld_split fld_sem foldAll_sum bits_fld dot_lane
  fold_lane bitSum_share fastLane_eq word_bits genT_cells ofCells_sumTo genWire_raw pack43_fast
