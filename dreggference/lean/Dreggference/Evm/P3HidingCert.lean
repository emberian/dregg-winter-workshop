-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3HidingOpening

/-!
# A certificate checker for the S03 hiding theorem

`P3HidingOpening.s03_hiding` is hiding at one S03 tape for the opening's
readings `openingH`, the wiring prover's fields `s03W` and the spare coins
`embed`, given a column certificate that `P3Privacy.RankColumns.check`
accepts. That check quantifies over all `2^23` committed bits. This module
states a certificate in the tensor form the screen `p3_native_hiding::rank`
works in, a checker `Cert.accepts` for it, and `check_of_accepts`: acceptance
gives `RankColumns.check` at the tape. `s03_hiding_accepted` is the hiding
theorem with the checker's acceptance as its one hypothesis.

**Cells.** `ofCells T` is the table whose word at high position `p` and low
lane `l` is `T p l`. A reading that weighs bit `b` of cell `(p, l)` by
`M p l · X^b` reads `Σ_p Σ_l M p l · T p l` (`reading_cells`, from
`sum_bits`: a word is the sum of its bits times `X^b`). The fold readings and
the row readings of the opening are of that form.

**Tensors.** `tensor D E` has cell `D p · E l`. The opening reads nothing of
it when `D` is in the kernel of every high row and the fold of `E` vanishes
(`opening_tensor`): a row reading at lane `l` is `(r · D) E l`, a fold reading
at `p` is `D p · Σ_l eq(low)[l] E l`. The rows have their values in `K`
(`highRows_eq`), so both conditions are checked over `K`.

**The image of `embed`.** `pre` turns a table into coins, and
`embed free (pre x) = x` when the two shares of `x` agree at every word
`free` does not mark (`embed_pre`, `Sym`).

**The certificate** (`Cert`) and what each check gives:
* `quietOK`: for each pair `(D, E)`, the rows kill `D`, the fold kills `E`,
  and `D` differs on the two shares of a block only where `E` vanishes off the
  spare words. Every generator `D ⊗ E · X^q` is then quiet and reached by
  `embed` (`Cert.gen_quiet`).
* `highOK` and `lowOK`: `high p` has the row readings of the unit at `p` and
  differs on the two shares only on blocks of spare words; `low g c` lies on
  the spare words of block `g` and has fold the `c`-th coordinate unit. The
  repair of the bit `X^b` at `(p, l)` is
  `high p ⊗ (X^b e_l + E) + e_p ⊗ E`, with `E` the combination of
  `low (p mod 256) c` by the coordinates of `eq(low)[l] · X^b`. It differs
  from the unit by `(high p + e_p) ⊗ (X^b e_l + E)`, which the opening does
  not read (`Cert.repair_covers`).
* `wiresOK`: for each wire bit, the generators `solve` names have wiring
  fields that sum to it. This is the third clause of `RankColumns.check`
  itself.

**Running it.** `quietOK`, `highOK` and `lowOK` cost products in `K` in the
size of the certificate (`highOK`: 512 vectors times the rows times 512).
`wiresOK` evaluates `s03W` on each of the `64 · pairs.length` generators from
its definition, a sumcheck over the whole table each; at S03's 9,216
generators that is a statement, not a computation to run. The checker that
runs is `P3HidingPlan.acceptsPlan` (`accepts_of_plan`: it accepts only what
`accepts` does): the weights as arrays (P3HidingWeights.lean), one lane's
fields with merged entries (P3HidingFast.lean) and one kernel vector's raw lane
columns shared among its pairs. P3HidingSpare.lean places the spare words the
certificate may use. `high` and `low` have no proposer yet (elimination over
`K`; the screen only tests that they exist, by its high-rank and low-rank
tests). The opening model is the one of P3HidingOpening.lean: `openingH` reads
the row groups the screen's `high` builds.
-/
namespace Dreggference.Evm.P3HidingCert
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3GatePrivacy Dreggference.Evm.P3Privacy
open Dreggference.Evm.P3HidingOpening
open Dreggference.Evm.P3OrdinaryTape (tab)

/-! ## `F` as three coordinates over `K` -/

/-- Coordinate `i` of an element of `F` over `K = GF(2^64)`. -/
def co (x : F) (i : Nat) : GF2_64 := coeff x.val i

theorem ext_co {x y : F} (h : ∀ i, i < 3 → co x i = co y i) : x = y := by
  refine induction_limbs (P := fun x => (∀ i, i < 3 → co x i = co y i) → x = y) x ?_ h
  intro a b c
  refine induction_limbs (P := fun y => (∀ i, i < 3 → co (limbs a b c) i = co y i) →
    limbs a b c = y) y ?_
  intro a' b' c' h
  have h0 : a = a' := h 0 (by decide)
  have h1 : b = b' := h 1 (by decide)
  have h2 : c = c' := h 2 (by decide)
  subst h0 h1 h2
  rfl

theorem co_add (x y : F) (i : Nat) : co (add x y) i = add (co x i) (co y i) :=
  coeff_padd _ _ _

theorem co_zero (i : Nat) : co (zero : F) i = zero := coeff_replicate_zero 3 i

theorem co_kEmb (e : GF2_64) (i : Nat) : co (kEmb e) i = if i = 0 then e else zero := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rfl

theorem one_F : (one : F) = kEmb one := by decide

theorem kEmb_red (e : GF2_64) : kEmb e = red cubic (Pol.C e) := by
  have h := K.C_mul cubic e one
  rw [LawfulCommRing.mul_one] at h
  rw [h]
  apply K.ext
  show [e, zero, zero] = psmul e (one : F).val
  rw [one_F]
  show [e, zero, zero] = [mul e one, mul e zero, mul e zero]
  rw [LawfulCommRing.mul_one, LawfulCommRing.mul_zero]

theorem co_kmul (e : GF2_64) (x : F) (i : Nat) : co (mul (kEmb e) x) i = mul e (co x i) := by
  rw [kEmb_red, K.C_mul]
  exact coeff_psmul _ _ _

theorem co_mulk (x : F) (e : GF2_64) (i : Nat) : co (mul x (kEmb e)) i = mul (co x i) e := by
  rw [LawfulCommRing.mul_comm, co_kmul, LawfulCommRing.mul_comm]

theorem kEmb_add (a b : GF2_64) : kEmb (add a b) = add (kEmb a) (kEmb b) := by
  apply ext_co
  intro i _
  rw [co_add, co_kEmb, co_kEmb, co_kEmb]
  split
  · rfl
  · exact (LawfulCommRing.add_zero _).symm

theorem kEmb_zero : kEmb zero = (zero : F) := rfl

theorem kEmb_mul (a b : GF2_64) : kEmb (mul a b) = mul (kEmb a) (kEmb b) := by
  apply ext_co
  intro i _
  rw [co_kmul, co_kEmb, co_kEmb]
  split
  · rfl
  · exact (LawfulCommRing.mul_zero _).symm

theorem kEmb_one : kEmb one = (one : F) := one_F.symm

section Sums
variable {R S : Type} [LawfulCommRing R] [LawfulCommRing S]

theorem sumTo_map (h : R → S) (h0 : h zero = zero) (hadd : ∀ a b, h (add a b) = add (h a) (h b))
    (f : Nat → R) : ∀ n, h (sumTo f n) = sumTo (fun k => h (f k)) n
  | 0 => h0
  | n + 1 => by
    show h (add (sumTo f n) (f n)) = add (sumTo _ n) (h (f n))
    rw [hadd, sumTo_map h h0 hadd f n]

theorem sumTo_swap (f : Nat → Nat → R) (a : Nat) : ∀ b,
    sumTo (fun i => sumTo (fun j => f i j) b) a = sumTo (fun j => sumTo (fun i => f i j) a) b
  | 0 => sumTo_eq_zero a (fun _ _ => rfl)
  | b + 1 => by
    show sumTo (fun i => add (sumTo (fun j => f i j) b) (f i b)) a
      = add (sumTo (fun j => sumTo (fun i => f i j) a) b) (sumTo (fun i => f i b) a)
    rw [sumTo_add, sumTo_swap f a b]

theorem mul_lc (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm a b, LawfulCommRing.mul_assoc]

theorem add_congr {a b c d : R} (h1 : a = c) (h2 : b = d) : add a b = add c d := by
  rw [h1, h2]

theorem sumTo_two (f : Nat → R) : sumTo f 2 = add (f 0) (f 1) := by
  show add (add zero (f 0)) (f 1) = _
  rw [LawfulCommRing.zero_add]

/-- A sum whose terms vanish away from `k`. -/
theorem sumTo_single (f : Nat → R) (k n : Nat) (hk : k < n) (h : ∀ i, i < n → i ≠ k → f i = zero) :
    sumTo f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    show add (sumTo f n) (f n) = f k
    by_cases e : k = n
    · subst e
      rw [sumTo_eq_zero k (fun i hi => h i (by omega) (by omega)), LawfulCommRing.zero_add]
    · rw [ih (by omega) (fun i hi => h i (by omega)), h n (by omega) (Ne.symm e),
        LawfulCommRing.add_zero]

end Sums

theorem co_sum (f : Nat → F) (i n : Nat) : co (sumTo f n) i = sumTo (fun k => co (f k) i) n :=
  sumTo_map (fun x => co x i) (co_zero i) (fun a b => co_add a b i) f n

theorem kEmb_sum (f : Nat → GF2_64) (n : Nat) : kEmb (sumTo f n) = sumTo (fun k => kEmb (f k)) n :=
  sumTo_map kEmb kEmb_zero kEmb_add f n

/-- `F` is zero when its three coordinates are. -/
theorem eq_zero_of_co {x : F} (h : ∀ i, i < 3 → co x i = zero) : x = zero :=
  ext_co fun i hi => (h i hi).trans (co_zero i).symm

/-! ## A word from its bits -/

theorem bitF_eq (t : Bool) : bitF t = kEmb (if t then one else zero) := by
  cases t
  · rfl
  · exact one_F

private theorem low_bits (a : Nat) : ∀ k, k ≤ 64 →
    (sumTo (fun b => if a.testBit b then GF2_64.ofNat (2 ^ b) else zero) k).val = a % 2 ^ k
  | 0, _ => by rw [Nat.pow_zero, Nat.mod_one]; rfl
  | k + 1, hk => by
    show (add (sumTo _ k) (if a.testBit k then GF2_64.ofNat (2 ^ k) else zero)).val = _
    rw [GF2_64.add_val, low_bits a k (by omega)]
    have pk : (2 : Nat) ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have v : (if a.testBit k then GF2_64.ofNat (2 ^ k) else zero).val =
        if a.testBit k then 2 ^ k else 0 := by
      split
      · exact Nat.mod_eq_of_lt pk
      · rfl
    rw [v]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases t : a.testBit k
    · rw [ite_eq_left t, Nat.testBit_two_pow]
      by_cases e : i = k
      · subst e; simp [t]
      · have : decide (k = i) = false := by simp; omega
        rw [this, Bool.xor_false]
        by_cases lt : i < k
        · simp [lt, show i < k + 1 by omega]
        · simp [lt, show ¬ i < k + 1 by omega]
    · rw [ite_eq_right t, Nat.zero_testBit, Bool.xor_false]
      by_cases e : i = k
      · subst e; simp [t]
      · by_cases lt : i < k
        · simp [lt, show i < k + 1 by omega]
        · simp [lt, show ¬ i < k + 1 by omega]

/-- **A word read through its bits**: `Σ_b kOf b · bit_b(a) = a` in `F`. -/
theorem sum_bits (a : GF2_64) :
    sumTo (fun b => mul (kOf b) (bitF (a.val.testBit b))) 64 = kEmb a := by
  have term : ∀ b, mul (kOf b) (bitF (a.val.testBit b)) =
      kEmb (if a.val.testBit b then GF2_64.ofNat (2 ^ b) else zero) := by
    intro b
    rw [kOf, bitF_eq, ← kEmb_mul]
    congr 1
    split
    · exact LawfulCommRing.mul_one _
    · exact LawfulCommRing.mul_zero _
  rw [sumTo_congr 64 (fun b _ => term b), ← kEmb_sum]
  congr 1
  apply GF2_64.ext
  rw [low_bits a.val 64 (Nat.le_refl _)]
  exact Nat.mod_eq_of_lt a.isLt

/-! ## The committed bits as cells -/

/-- The committed bits of a table of cells: cell `(p, l)` is the word at high
position `p` and low lane `l`. -/
def ofCells (T : Nat → Nat → GF2_64) : BitVec s03.bits :=
  ofPred s03.bits fun j => (T (highOf s03 j) (laneOf s03 j)).val.testBit (bitOf j)

theorem ofCells_bit (T : Nat → Nat → GF2_64) {j : Nat} (hj : j < s03.bits) :
    (ofCells T).getLsbD j = (T (highOf s03 j) (laneOf s03 j)).val.testBit (bitOf j) := by
  rw [ofCells, ofPred_bit, decide_eq_true hj, Bool.true_and]

theorem ofCells_add (T T' : Nat → Nat → GF2_64) :
    ofCells (fun p l => add (T p l) (T' p l)) = ofCells T ^^^ ofCells T' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_xor, ofCells_bit _ hj, ofCells_bit _ hj, ofCells_bit _ hj, GF2_64.add_val,
    Nat.testBit_xor]

private theorem index (s b l g : Nat) (hs : s < 2) (hb : b < 64) (hl : l < 256) (_hg : g < 256) :
    highOf s03 (s + 2 * (b + 64 * (l + 256 * g))) = g + 256 * s ∧
    laneOf s03 (s + 2 * (b + 64 * (l + 256 * g))) = l ∧
    bitOf (s + 2 * (b + 64 * (l + 256 * g))) = b := by
  simp only [highOf_s03, laneOf_s03, bitOf, wordOf, shareOf]
  omega

/-- The committed bits in cell order: share, then the high block `g`, the
lane `l` and the bit `b` of bit `s + 2 (b + 64 (l + 256 g))`. -/
theorem sum_cells {R : Type} [LawfulCommRing R] (f : Nat → R) :
    sumTo f (2 ^ 23) =
      add (sumTo (fun g => sumTo (fun l => sumTo (fun b =>
          f (0 + 2 * (b + 64 * (l + 256 * g)))) 64) 256) 256)
        (sumTo (fun g => sumTo (fun l => sumTo (fun b =>
          f (1 + 2 * (b + 64 * (l + 256 * g)))) 64) 256) 256) := by
  refine ((sumTo_mul_split f 2 (64 * (256 * 256))).trans
    (sumTo_swap (fun hi lo => f (lo + 2 * hi)) (64 * (256 * 256)) 2)).trans
    ((sumTo_two _).trans (add_congr ?_ ?_))
  · exact (sumTo_mul_split (fun hi => f (0 + 2 * hi)) 64 (256 * 256)).trans
      (sumTo_mul_split (fun w => sumTo (fun b => f (0 + 2 * (b + 64 * w))) 64) 256 256)
  · exact (sumTo_mul_split (fun hi => f (1 + 2 * hi)) 64 (256 * 256)).trans
      (sumTo_mul_split (fun w => sumTo (fun b => f (1 + 2 * (b + 64 * w))) 64) 256 256)

/-- **A reading of the cells.** A reading whose weight on bit `b` of cell
`(p, l)` is `M p l · kOf b` reads `Σ_p Σ_l M p l · T p l`. -/
theorem reading_cells (M : Nat → Nat → F) (T : Nat → Nat → GF2_64) :
    reading (fun j => mul (M (highOf s03 j) (laneOf s03 j)) (kOf (bitOf j))) (ofCells T) =
      sumTo (fun p => sumTo (fun l => mul (M p l) (kEmb (T p l))) 256) 512 := by
  let G : Nat → Nat → Nat → F := fun p l b =>
    mul (M p l) (mul (kOf b) (bitF ((T p l).val.testBit b)))
  have inner : ∀ p l, sumTo (G p l) 64 = mul (M p l) (kEmb (T p l)) := by
    intro p l
    simp only [G]
    rw [sumTo_mul_left, sum_bits]
  unfold reading
  have bits : ∀ j, j < 2 ^ 23 → mul (mul (M (highOf s03 j) (laneOf s03 j)) (kOf (bitOf j)))
      (bitF ((ofCells T).getLsbD j)) = G (highOf s03 j) (laneOf s03 j) (bitOf j) := by
    intro j hj
    rw [ofCells_bit _ hj, LawfulCommRing.mul_assoc]
  refine (sumTo_congr (2 ^ 23) bits).trans ?_
  have part : ∀ s, s < 2 →
      sumTo (fun g => sumTo (fun l => sumTo (fun b =>
        G (highOf s03 (s + 2 * (b + 64 * (l + 256 * g)))) (laneOf s03 (s + 2 * (b + 64 * (l + 256 * g))))
          (bitOf (s + 2 * (b + 64 * (l + 256 * g))))) 64) 256) 256 =
      sumTo (fun g => sumTo (fun l => mul (M (g + 256 * s) l) (kEmb (T (g + 256 * s) l))) 256) 256 := by
    intro s hs
    apply sumTo_congr
    intro g hg
    apply sumTo_congr
    intro l hl
    rw [← inner]
    apply sumTo_congr
    intro b hb
    obtain ⟨h1, h2, h3⟩ := index s b l g hs hb hl hg
    rw [h1, h2, h3]
  refine (sum_cells _).trans ((add_congr (part 0 (by decide)) (part 1 (by decide))).trans ?_)
  rw [show (512 : Nat) = 256 + 256 from rfl, sumTo_add_len]
  exact add_congr (sumTo_congr _ fun g _ => by rw [show g + 256 * 0 = g by omega])
    (sumTo_congr _ fun g _ => by rw [show g + 256 * 1 = 256 + g by omega])

/-! ## The opening reads a tensor through its two factors -/

/-- The table `D ⊗ E`: cell `(p, l)` is `D p · E l`. -/
def tensor (D E : Nat → GF2_64) (p l : Nat) : GF2_64 := mul (D p) (E l)

theorem pack_zero {n : Nat} : pack (fun _ : Fin n => (zero : F)) = 0 := by
  have h := pack_add (fun _ : Fin n => (zero : F)) (fun _ => zero)
  rw [BitVec.xor_self] at h
  exact (congrArg pack (funext fun _ => (two zero).symm)).trans h

theorem measure_zero {N n : Nat} (cs : Fin n → Nat → F) (x : BitVec N)
    (h : ∀ k, reading (cs k) x = zero) : P3HidingOpening.measure cs x = 0 := by
  unfold P3HidingOpening.measure
  rw [show (fun k => reading (cs k) x) = fun _ => zero from funext h]
  exact pack_zero

theorem foldCoef_cells (eqLow : Nat → F) (p : Nat) :
    foldCoef s03 eqLow p = fun j =>
      mul (if highOf s03 j = p then eqLow (laneOf s03 j) else zero) (kOf (bitOf j)) := by
  funext j
  unfold foldCoef
  split
  · exact LawfulCommRing.mul_comm _ _
  · exact (LawfulCommRing.zero_mul _).symm

theorem rowCoef_cells (r : Nat → F) (l : Nat) :
    rowCoef s03 r l = fun j =>
      mul (if laneOf s03 j = l then r (highOf s03 j) else zero) (kOf (bitOf j)) := by
  funext j
  unfold rowCoef
  split
  · rfl
  · exact (LawfulCommRing.zero_mul _).symm

private theorem getD_cases {α : Type} (l : List α) (i : Nat) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact .inr rfl
  | some x => exact .inl (List.mem_of_getElem? h)

/-- **A tensor is invisible to the opening** when its high factor is in the
kernel of every high row and its low factor in the kernel of the fold. -/
theorem opening_tensor (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (D E : Nat → GF2_64)
    (rows : ∀ r ∈ highRows s03 vHigh ood selected, sumTo (fun p => mul (r p) (kEmb (D p))) 512 = zero)
    (fold : sumTo (fun l => mul (tab low l) (kEmb (E l))) 256 = zero) :
    openingH s03 vHigh ood selected low (ofCells (tensor D E)) = 0 := by
  apply measure_zero
  intro k
  rw [openingCoefs_s03]
  split
  · rw [foldCoef_cells, reading_cells (fun p' l' => if p' = k.val then tab low l' else zero)]
    apply sumTo_eq_zero
    intro p' _
    by_cases e : p' = k.val
    · have inner : ∀ l, mul (if p' = k.val then tab low l else zero) (kEmb (tensor D E p' l)) =
          mul (kEmb (D p')) (mul (tab low l) (kEmb (E l))) := by
        intro l
        rw [ite_eq_left e, tensor, kEmb_mul, mul_lc]
      rw [sumTo_congr 256 (fun l _ => inner l), sumTo_mul_left, fold, LawfulCommRing.mul_zero]
    · apply sumTo_eq_zero
      intro l _
      rw [ite_eq_right e, LawfulCommRing.zero_mul]
  · rw [rowCoef_cells, reading_cells (fun p' l' => if l' = (k.val - 512) % 256 then
      (highRows s03 vHigh ood selected).getD ((k.val - 512) / 256) (fun _ => zero) p' else zero)]
    generalize hr : (highRows s03 vHigh ood selected).getD ((k.val - 512) / 256) (fun _ => zero) = r
    have kill : sumTo (fun p => mul (r p) (kEmb (D p))) 512 = zero := by
      rcases getD_cases (highRows s03 vHigh ood selected) ((k.val - 512) / 256) (fun _ => zero) with h | h
      · rw [hr] at h
        exact rows r h
      · rw [hr] at h
        subst h
        exact sumTo_eq_zero 512 fun _ _ => LawfulCommRing.zero_mul _
    have lane : (k.val - 512) % 256 < 256 := Nat.mod_lt _ (by decide)
    have inner : ∀ p, sumTo (fun l => mul (if l = (k.val - 512) % 256 then r p else zero)
        (kEmb (tensor D E p l))) 256 =
        mul (kEmb (E ((k.val - 512) % 256))) (mul (r p) (kEmb (D p))) := by
      intro p
      rw [sumTo_single _ ((k.val - 512) % 256) 256 lane (fun i _ ne => by
        rw [ite_eq_right ne, LawfulCommRing.zero_mul]), ite_eq_left rfl, tensor, kEmb_mul,
        LawfulCommRing.mul_comm (kEmb (D p)), mul_lc]
    rw [sumTo_congr 512 (fun p _ => inner p), sumTo_mul_left, kill, LawfulCommRing.mul_zero]

/-! ## The high rows over `K`

Every row the opening reads on the high positions has its values in `K`
(`highRows_eq`), so a high vector's readings are checked in `K`. -/

def switchRowsK (vHigh : List F) : List (Nat → GF2_64) :=
  (List.range 192).map fun j p =>
    if (coeff (tab vHigh p).val (j / 64)).val.testBit (j % 64) then one else zero

def oodRowsK (ood : List (F × Nat)) : List (Nat → GF2_64) :=
  ood.flatMap fun x =>
    let z := sqPow x.1 x.2
    let q := (List.range 9).map fun k => sqPow z k
    (List.range 3).map fun j p => coeff (tab q p).val j

def selectRowK (i p : Nat) : GF2_64 :=
  ((List.range 9).filter fun k => p.testBit k).foldl
    (fun m k => mul m (subspace (domainPoint i) k)) one

/-- The high rows of `highRows s03` with their values in `K`. -/
def highRowsK (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) : List (Nat → GF2_64) :=
  switchRowsK vHigh ++ oodRowsK ood ++ selected.map selectRowK

theorem highRows_eq (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) :
    highRows s03 vHigh ood selected = (highRowsK vHigh ood selected).map fun r p => kEmb (r p) := by
  simp only [highRows, highRowsK, List.map_append, switchRows, switchRowsK, oodRows, oodRowsK,
    List.map_map, List.map_flatMap]
  congr 2
  apply List.map_congr_left
  intro j _
  funext p
  exact bitF_eq _

/-- A vector `D` is in the kernel of the high rows, read in `K`. -/
theorem rows_kill (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) (D : Nat → GF2_64)
    (h : ∀ r ∈ highRowsK vHigh ood selected, sumTo (fun p => mul (r p) (D p)) 512 = zero) :
    ∀ r ∈ highRows s03 vHigh ood selected, sumTo (fun p => mul (r p) (kEmb (D p))) 512 = zero := by
  intro r hr
  rw [highRows_eq, List.mem_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  rw [sumTo_congr 512 (fun p _ => (kEmb_mul (r' p) (D p)).symm), ← kEmb_sum, h r' hr']
  rfl

/-- The fold of a lane vector, coordinate by coordinate over `K`. -/
theorem fold_kill (low : List F) (E : Nat → GF2_64)
    (h : ∀ c, c < 3 → sumTo (fun l => mul (co (tab low l) c) (E l)) 256 = zero) :
    sumTo (fun l => mul (tab low l) (kEmb (E l))) 256 = zero := by
  apply eq_zero_of_co
  intro c hc
  rw [co_sum, sumTo_congr 256 (fun l _ => co_mulk _ _ c)]
  exact h c hc

/-! ## The image of `embed s03` -/

/-- Coins for a table of committed bits: the second share's bits as the odd
coins, the sum of both shares as the even coins. -/
def pre (x : BitVec s03.bits) : BitVec s03.bits :=
  ofPred s03.bits fun j => if j % 2 = 1 then x.getLsbD j else x.getLsbD j ^^ x.getLsbD (j + 1)

/-- Both shares of a table of cells agree at every word `free` does not mark. -/
def Sym (free : Nat → Bool) (T : Nat → Nat → GF2_64) : Prop :=
  ∀ g l, g < 256 → l < 256 → free (256 * g + l) = false → T g l = T (g + 256) l

private theorem pair_index (j : Nat) (hj : j < s03.bits) (even : j % 2 = 0) :
    highOf s03 j < 256 ∧ laneOf s03 j < 256 ∧ highOf s03 (j + 1) = highOf s03 j + 256 ∧
      laneOf s03 (j + 1) = laneOf s03 j ∧ bitOf (j + 1) = bitOf j ∧ wordOf j = 256 * highOf s03 j + laneOf s03 j := by
  simp only [highOf_s03, laneOf_s03, bitOf, wordOf, shareOf]
  simp only [s03_bits] at hj
  omega

/-- **`embed s03` reaches every table whose shares agree off the spare words.** -/
theorem embed_pre (free : Nat → Bool) (T : Nat → Nat → GF2_64) (h : Sym free T) :
    embed s03 free (pre (ofCells T)) = ofCells T := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [embed_bit s03 free _ j hj]
  split
  · rename_i even
    have h1 : j + 1 < s03.bits := by simp only [s03_bits] at hj ⊢; omega
    have odd : (j + 1) % 2 = 1 := by omega
    rw [pre, ofPred_bit, ofPred_bit, decide_eq_true hj, decide_eq_true h1, Bool.true_and,
      Bool.true_and, ite_eq_left odd, ite_eq_right (by omega)]
    obtain ⟨hg, hl, e1, e2, e3, e4⟩ := pair_index j hj even
    cases hf : free (wordOf j)
    · rw [ofCells_bit _ h1, ofCells_bit _ hj, e1, e2, e3,
        ← h _ _ hg hl (by rw [← e4]; exact hf)]
      simp
    · cases (ofCells T).getLsbD j <;> cases (ofCells T).getLsbD (j + 1) <;> rfl
  · rename_i odd
    rw [pre, ofPred_bit, decide_eq_true hj, Bool.true_and, ite_eq_left (by omega)]

theorem sym_add (free : Nat → Bool) {T T' : Nat → Nat → GF2_64} (h : Sym free T)
    (h' : Sym free T') : Sym free (fun p l => add (T p l) (T' p l)) := by
  intro g l hg hl hf
  simp only [h g l hg hl hf, h' g l hg hl hf]

theorem sym_tensor (free : Nat → Bool) (D E : Nat → GF2_64)
    (h : ∀ g l, g < 256 → l < 256 → free (256 * g + l) = false → D g = D (g + 256) ∨ E l = zero) :
    Sym free (tensor D E) := by
  intro g l hg hl hf
  unfold tensor
  rcases h g l hg hl hf with e | e
  · rw [e]
  · rw [e, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]

/-! ## Unit bits as cells -/

/-- The unit vector at `k`. -/
def ind (k p : Nat) : GF2_64 := if p = k then one else zero

/-- The word `a` at lane `l` and zero elsewhere. -/
def lane (l : Nat) (a : GF2_64) (l' : Nat) : GF2_64 := if l' = l then a else zero

private theorem unit_bit {n : Nat} (i : Fin n) (j : Nat) (hj : j < n) :
    (RankColumns.unit i).getLsbD j = decide (j = i.val) := by
  rw [RankColumns.unit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- **Committed bit `i` is one cell**: the word `X^b` at its high position and
lane. -/
theorem unit_cells (i : Fin s03.bits) :
    RankColumns.unit i =
      ofCells (tensor (ind (highOf s03 i.val)) (lane (laneOf s03 i.val) (GF2_64.ofNat (2 ^ bitOf i.val)))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hi := i.isLt
  have hj23 : j < 2 ^ 23 := hj
  have hi23 : i.val < 2 ^ 23 := hi
  rw [unit_bit _ _ hj, ofCells_bit _ hj, tensor, ind, lane]
  have hb : bitOf i.val < 64 := by unfold bitOf; omega
  by_cases h1 : highOf s03 j = highOf s03 i.val
  · by_cases h2 : laneOf s03 j = laneOf s03 i.val
    · rw [ite_eq_left h1, ite_eq_left h2, LawfulCommRing.one_mul]
      show decide (j = i.val) = (2 ^ bitOf i.val % 2 ^ 64).testBit (bitOf j)
      rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hb), Nat.testBit_two_pow]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      clear hb
      simp only [highOf_s03, laneOf_s03, bitOf, wordOf, shareOf] at h1 h2 ⊢
      constructor
      · intro e
        rw [e]
      · intro e
        have dj : j % 128 = 2 * (j / 2 % 64) + j % 2 := by omega
        have di : i.val % 128 = 2 * (i.val / 2 % 64) + i.val % 2 := by omega
        have wj : j / 128 = 256 * (j / 128 / 256) + j / 128 % 256 := by omega
        have wi : i.val / 128 = 256 * (i.val / 128 / 256) + i.val / 128 % 256 := by omega
        have hj' : j / 128 / 256 < 256 := by omega
        have hi' : i.val / 128 / 256 < 256 := by omega
        have s1 : j % 2 = i.val % 2 := by omega
        have s2 : j / 128 / 256 = i.val / 128 / 256 := by omega
        omega
    · rw [ite_eq_right h2, LawfulCommRing.mul_zero]
      show decide (j = i.val) = Nat.testBit 0 (bitOf j)
      rw [Nat.zero_testBit, decide_eq_false]
      intro e
      exact h2 (e ▸ rfl)
  · rw [ite_eq_right h1, LawfulCommRing.zero_mul]
    show decide (j = i.val) = Nat.testBit 0 (bitOf j)
    rw [Nat.zero_testBit, decide_eq_false]
    intro e
    exact h1 (e ▸ rfl)

/-! ## The certificate and its checker -/

/-- **A column certificate in tensor form.**
* `pairs`: kernel vectors `D` (512 high positions) with lane vectors `E`
  (256 lanes); generator `64 n + q` is the table `D ⊗ E · X^q` of pair `n`.
* `high p`: a vector on the high positions with the high readings of the unit
  at `p`, whose shares differ only on blocks of spare words.
* `low g c`: a lane vector on the spare words of block `g` whose fold is the
  `c`-th coordinate unit of `F` over `K`.
* `solve j`: the generators whose wiring fields sum to wire bit `j`. -/
structure Cert where
  pairs : List ((Nat → GF2_64) × (Nat → GF2_64))
  high : Nat → Nat → GF2_64
  low : Nat → Nat → Nat → GF2_64
  solve : Nat → Nat → Bool

namespace Cert
variable (c : Cert)

def pair (n : Nat) : (Nat → GF2_64) × (Nat → GF2_64) := c.pairs.getD n (fun _ => zero, fun _ => zero)

/-- Generator `i`: `D ⊗ E · X^(i % 64)` for pair `i / 64`. -/
def genT (i : Nat) : Nat → Nat → GF2_64 :=
  tensor (fun p => mul ((c.pair (i / 64)).1 p) (GF2_64.ofNat (2 ^ (i % 64)))) (c.pair (i / 64)).2

/-- The low correction of the word `a` at lane `l` in block `g`: a lane
vector on spare words with the fold of `a` at `l`. -/
def lowFix (low : List F) (g l : Nat) (a : GF2_64) (l' : Nat) : GF2_64 :=
  sumTo (fun c' => mul (mul (co (tab low l) c') a) (c.low g c' l')) 3

/-- The repair of committed bit `i` at high position `p`, lane `l`, word
`a = X^b`: `high p ⊗ (a e_l + E) + e_p ⊗ E` with `E` the low correction. Its
difference from the unit is `(high p + e_p) ⊗ (a e_l + E)`. -/
def repT (low : List F) (i : Nat) : Nat → Nat → GF2_64 := fun p' l' =>
  add (tensor (c.high (highOf s03 i))
      (fun l' => add (lane (laneOf s03 i) (GF2_64.ofNat (2 ^ bitOf i)) l')
        (c.lowFix low (highOf s03 i % 256) (laneOf s03 i) (GF2_64.ofNat (2 ^ bitOf i)) l')) p' l')
    (tensor (ind (highOf s03 i)) (c.lowFix low (highOf s03 i % 256) (laneOf s03 i)
      (GF2_64.ofNat (2 ^ bitOf i))) p' l')

/-- The certificate as columns of `P3Privacy.RankColumns`. -/
def columns (low : List F) : RankColumns s03.bits s03.bits (192 * 43) (64 * c.pairs.length) where
  repair i := pre (ofCells (c.repT low i.val))
  generator i := pre (ofCells (c.genT i.val))
  solve j := ofPred _ (c.solve j.val)

end Cert

/-- The shares of `D ⊗ E` agree off the spare words: wherever `D` differs on
the two shares of a block, `E` vanishes on its words that are not spare. -/
def symOK (free : Nat → Bool) (D E : Nat → GF2_64) : Bool :=
  (List.range 256).all fun g =>
    D g == D (g + 256) || (List.range 256).all fun l => E l == zero || free (256 * g + l)

def killsRows (rows : List (Nat → GF2_64)) (D : Nat → GF2_64) : Bool :=
  rows.all fun r => sumTo (fun p => mul (r p) (D p)) 512 == zero

def killsFold (low : List F) (E : Nat → GF2_64) : Bool :=
  (List.range 3).all fun c => sumTo (fun l => mul (co (tab low l) c) (E l)) 256 == zero

namespace Cert
variable (c : Cert)

/-- Every generator pair is quiet for the opening and lies in the image of
`embed s03`. -/
def quietOK (free : Nat → Bool) (rows : List (Nat → GF2_64)) (low : List F) : Bool :=
  c.pairs.all fun d => killsRows rows d.1 && killsFold low d.2 && symOK free d.1 d.2

def highOK (free : Nat → Bool) (rows : List (Nat → GF2_64)) : Bool :=
  (List.range 512).all fun p =>
    (rows.all fun r => sumTo (fun p' => mul (r p') (c.high p p')) 512 == r p) &&
      symOK free (c.high p) (fun _ => one)

def lowOK (free : Nat → Bool) (low : List F) : Bool :=
  (List.range 256).all fun g => (List.range 3).all fun c' =>
    ((List.range 3).all fun c'' =>
        sumTo (fun l => mul (co (tab low l) c'') (c.low g c' l)) 256 ==
          if c'' = c' then one else zero) &&
      (List.range 256).all fun l => c.low g c' l == zero || free (256 * g + l)

/-- The wiring fields of the generators reach every wire bit through `solve`. -/
def wiresOK (free : Nat → Bool) (W : BitVec s03.bits → BitVec (192 * 43)) : Bool :=
  (List.range (192 * 43)).all fun j =>
    if h : j < 192 * 43 then
      RankColumns.mix (fun i : Fin (64 * c.pairs.length) => W (embed s03 free (pre (ofCells (c.genT i.val)))))
        (ofPred _ (c.solve j)) == RankColumns.unit (⟨j, h⟩ : Fin (192 * 43))
    else true

/-- **The checker** at an S03 tape. -/
def accepts (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F)
    (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F) : Bool :=
  let rows := highRowsK ((v.drop 15) ++ [v.headD zero]) ood selected
  c.quietOK free rows low && c.highOK free rows && c.lowOK free low &&
    c.wiresOK free (s03W basis pub u g e v)

end Cert

/-! ## Acceptance gives the column checks -/

theorem eq_of_xor_zero {n : Nat} {a b : BitVec n} (h : a ^^^ b = 0) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e := congrArg (fun x => x.getLsbD k) h
  simp only [BitVec.getLsbD_xor] at e
  revert e
  cases a.getLsbD k <;> cases b.getLsbD k <;> simp

theorem check_intro {b v h q k : Nat} (r : RankColumns b v q k) (embed : BitVec b → BitVec v)
    (H : BitVec v → BitVec h) (W : BitVec v → BitVec q)
    (h1 : ∀ i, H (embed (r.repair i)) = H (RankColumns.unit i))
    (h2 : ∀ i, H (embed (r.generator i)) = 0)
    (h3 : ∀ j, RankColumns.mix (fun i => W (embed (r.generator i))) (r.solve j) = RankColumns.unit j) :
    r.check embed H W = true := by
  unfold RankColumns.check
  exact decide_eq_true ⟨h1, h2, h3⟩

theorem two_K (x : GF2_64) : add x x = zero := GF2_64.ext (Nat.xor_self x.val)

private theorem all_range {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) {i : Nat}
    (hi : i < n) : f i = true :=
  List.all_eq_true.1 h i (List.mem_range.2 hi)

theorem symOK_spec {free : Nat → Bool} {D E : Nat → GF2_64} (h : symOK free D E = true) :
    ∀ g l, g < 256 → l < 256 → free (256 * g + l) = false → D g = D (g + 256) ∨ E l = zero := by
  intro g l hg hl hf
  have hg' := all_range h hg
  simp only [Bool.or_eq_true, beq_iff_eq] at hg'
  rcases hg' with e | e
  · exact .inl e
  · have hl' := all_range e hl
    simp only [Bool.or_eq_true, beq_iff_eq, hf] at hl'
    exact .inr (hl'.resolve_right (by simp))

/-- The conditions one generator pair meets. -/
structure PairOK (free : Nat → Bool) (rows : List (Nat → GF2_64)) (low : List F)
    (D E : Nat → GF2_64) : Prop where
  rows : ∀ r ∈ rows, sumTo (fun p => mul (r p) (D p)) 512 = zero
  fold : ∀ c, c < 3 → sumTo (fun l => mul (co (tab low l) c) (E l)) 256 = zero
  sym : ∀ g l, g < 256 → l < 256 → free (256 * g + l) = false → D g = D (g + 256) ∨ E l = zero

theorem pairOK_of_check {free : Nat → Bool} {rows : List (Nat → GF2_64)} {low : List F}
    {D E : Nat → GF2_64} (h : (killsRows rows D && killsFold low E && symOK free D E) = true) :
    PairOK free rows low D E := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hr, hf⟩, hs⟩ := h
  refine ⟨fun r hr' => ?_, fun c hc => ?_, symOK_spec hs⟩
  · have := List.all_eq_true.1 hr r hr'
    simpa using this
  · have := all_range hf hc
    simpa using this

theorem Cert.pair_ok (c : Cert) {free : Nat → Bool} {rows : List (Nat → GF2_64)} {low : List F}
    (ok : c.quietOK free rows low = true) (n : Nat) :
    PairOK free rows low (c.pair n).1 (c.pair n).2 := by
  rcases getD_cases c.pairs n (fun _ => zero, fun _ => zero) with h | h
  · exact pairOK_of_check (List.all_eq_true.1 ok _ h)
  · unfold Cert.pair
    rw [h]
    refine ⟨fun r _ => ?_, fun c _ => ?_, fun _ _ _ _ _ => .inl rfl⟩
    · exact sumTo_eq_zero 512 fun _ _ => LawfulCommRing.mul_zero _
    · exact sumTo_eq_zero 256 fun _ _ => LawfulCommRing.mul_zero _

/-- **Every generator is quiet**: the opening reads nothing of it, and
`embed s03` reaches it. -/
theorem Cert.gen_quiet (c : Cert) (free : Nat → Bool) (vHigh : List F) (ood : List (F × Nat))
    (selected : List Nat) (low : List F)
    (ok : c.quietOK free (highRowsK vHigh ood selected) low = true) (i : Nat) :
    openingH s03 vHigh ood selected low (embed s03 free (pre (ofCells (c.genT i)))) = 0 := by
  have d := c.pair_ok ok (i / 64)
  have sym : Sym free (c.genT i) := by
    apply sym_tensor
    intro g l hg hl hf
    rcases d.sym g l hg hl hf with e | e
    · exact .inl (by rw [e])
    · exact .inr e
  rw [embed_pre free _ sym]
  apply opening_tensor
  · apply rows_kill
    intro r hr
    have scale : ∀ p, mul (r p) (mul ((c.pair (i / 64)).1 p) (GF2_64.ofNat (2 ^ (i % 64)))) =
        mul (GF2_64.ofNat (2 ^ (i % 64))) (mul (r p) ((c.pair (i / 64)).1 p)) := by
      intro p
      field_alg
    rw [sumTo_congr 512 (fun p _ => scale p), sumTo_mul_left, d.rows r hr, LawfulCommRing.mul_zero]
  · exact fold_kill low _ d.fold

/-- **Every committed bit is repaired**: its repair is reached by `embed s03` and
the opening reads it as it reads the unit bit. -/
theorem Cert.repair_covers (c : Cert) (free : Nat → Bool) (vHigh : List F) (ood : List (F × Nat))
    (selected : List Nat) (low : List F)
    (hi : c.highOK free (highRowsK vHigh ood selected) = true) (lo : c.lowOK free low = true)
    (i : Fin s03.bits) :
    openingH s03 vHigh ood selected low (embed s03 free (pre (ofCells (c.repT low i.val)))) =
      openingH s03 vHigh ood selected low (RankColumns.unit i) := by
  have hi' := i.isLt
  simp only [s03_bits] at hi'
  generalize hp : highOf s03 i.val = p
  generalize hl : laneOf s03 i.val = l
  generalize ha : GF2_64.ofNat (2 ^ bitOf i.val) = a
  have p512 : p < 512 := by rw [← hp]; simp only [highOf_s03, wordOf, shareOf]; omega
  have l256 : l < 256 := by rw [← hl]; simp only [laneOf_s03, wordOf]; omega
  have g256 : p % 256 < 256 := Nat.mod_lt _ (by decide)
  have hD := all_range hi p512
  simp only [Bool.and_eq_true] at hD
  obtain ⟨hDr, hDs⟩ := hD
  have hL : ∀ c', c' < 3 →
      (∀ c'', c'' < 3 → sumTo (fun l' => mul (co (tab low l') c'') (c.low (p % 256) c' l')) 256 =
        if c'' = c' then one else zero) ∧
      ∀ l', l' < 256 → free (256 * (p % 256) + l') = false → c.low (p % 256) c' l' = zero := by
    intro c' hc'
    have h := all_range (all_range lo g256) hc'
    simp only [Bool.and_eq_true] at h
    refine ⟨fun c'' hc'' => ?_, fun l' hl' hf => ?_⟩
    · have := all_range h.1 hc''
      simpa using this
    · have := all_range h.2 hl'
      simp only [Bool.or_eq_true, beq_iff_eq, hf] at this
      exact this.resolve_right (by simp)
  let E := c.lowFix low (p % 256) l a
  let X := fun l' => add (lane l a l') (E l')
  have rep : c.repT low i.val = fun p' l' =>
      add (tensor (c.high p) X p' l') (tensor (ind p) E p' l') := by
    unfold Cert.repT
    rw [hp, hl, ha]
  have symR : Sym free (c.repT low i.val) := by
    rw [rep]
    apply sym_add
    · apply sym_tensor
      intro g l' hg hl' hf
      rcases symOK_spec hDs g l' hg hl' hf with e | e
      · exact .inl e
      · exact absurd e (by decide)
    · apply sym_tensor
      intro g l' hg hl' hf
      by_cases e : g = p % 256
      · right
        subst e
        show sumTo _ 3 = zero
        apply sumTo_eq_zero
        intro c' hc'
        rw [(hL c' hc').2 l' hl' hf, LawfulCommRing.mul_zero]
      · left
        unfold ind
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [embed_pre free _ symR, unit_cells i, hp, hl, ha]
  have diff : (fun p' l' => add (c.repT low i.val p' l') (tensor (ind p) (lane l a) p' l')) =
      tensor (fun p' => add (c.high p p') (ind p p')) X := by
    rw [rep]
    funext p' l'
    simp only [tensor, X]
    field_alg
  have zero : openingH s03 vHigh ood selected low
      (ofCells (fun p' l' => add (c.repT low i.val p' l') (tensor (ind p) (lane l a) p' l'))) = 0 := by
    rw [diff]
    apply opening_tensor
    · apply rows_kill
      intro r hr
      have one_r : sumTo (fun p' => mul (r p') (ind p p')) 512 = r p := by
        rw [sumTo_single _ p 512 p512 (fun p' _ ne => by
          rw [ind, ite_eq_right ne, LawfulCommRing.mul_zero]), ind, ite_eq_left rfl,
          LawfulCommRing.mul_one]
      have dr : sumTo (fun p' => mul (r p') (c.high p p')) 512 = r p := by
        have := List.all_eq_true.1 hDr r hr
        simpa using this
      rw [sumTo_congr 512 (fun p' _ => LawfulCommRing.left_distrib _ _ _), sumTo_add, dr, one_r,
        two_K]
    · apply fold_kill
      intro c' hc'
      have first : sumTo (fun l' => mul (co (tab low l') c') (lane l a l')) 256 =
          mul (co (tab low l) c') a := by
        rw [sumTo_single _ l 256 l256 (fun l' _ ne => by
          rw [lane, ite_eq_right ne, LawfulCommRing.mul_zero]), lane, ite_eq_left rfl]
      have second : sumTo (fun l' => mul (co (tab low l') c') (E l')) 256 =
          mul (co (tab low l) c') a := by
        have expand : ∀ l', mul (co (tab low l') c') (E l') =
            sumTo (fun c'' => mul (mul (co (tab low l) c'') a)
              (mul (co (tab low l') c') (c.low (p % 256) c'' l'))) 3 := by
          intro l'
          show mul _ (sumTo _ 3) = _
          rw [← sumTo_mul_left]
          exact sumTo_congr 3 fun c'' _ => mul_lc _ _ _
        rw [sumTo_congr 256 (fun l' _ => expand l'), sumTo_swap]
        rw [sumTo_congr 3 (fun c'' hc'' => by rw [sumTo_mul_left, (hL c'' hc'').1 c' hc'])]
        rw [sumTo_single _ c' 3 hc' (fun c'' _ ne => by
          rw [ite_eq_right (Ne.symm ne), LawfulCommRing.mul_zero]), ite_eq_left rfl,
          LawfulCommRing.mul_one]
      rw [sumTo_congr 256 (fun l' _ => LawfulCommRing.left_distrib _ _ _), sumTo_add, first,
        second, two_K]
  rw [ofCells_add, openingH_xor] at zero
  exact eq_of_xor_zero zero

/-- **The checker's acceptance gives the column checks** of
`P3Privacy.RankColumns.check` for the S03 maps at the tape. -/
theorem check_of_accepts (c : Cert) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (ok : c.accepts free basis pub u g e v ood selected low = true) :
    (c.columns low).check (embed s03 free) (s03H v ood selected low) (s03W basis pub u g e v) = true := by
  simp only [Cert.accepts, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨q, h⟩, l⟩, w⟩ := ok
  apply check_intro
  · intro i
    exact c.repair_covers free _ ood selected low h l i
  · intro i
    exact c.gen_quiet free _ ood selected low q i.val
  · intro j
    have wj := all_range w j.isLt
    simp only [j.isLt, ↓reduceDIte, beq_iff_eq] at wj
    exact wj

/-- **Hiding at one S03 tape, for an accepted certificate.** `s03_hiding`
with its column certificate discharged by the checker: the real view and the
witness-free sampler's view have the same multiplicities whenever
`c.accepts` holds at the tape. -/
theorem s03_hiding_accepted (c : Cert) (free : Nat → Bool) (basis : Nat → F)
    (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) (ood : List (F × Nat))
    (selected : List Nat) (low : List F)
    (ok : c.accepts free basis pub u g e v ood selected low = true)
    {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) (plain : Vec 3) (messages : Vec 3 → Vec 68)
    (offset : Fields (192*3) (192*68) → BitVec s03.bits)
    {O : Type} (observe : View (192*3) (192*68)
      (192 * (512 + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) → O)
    (coins : List (Coins (192*3) (192*68) s03.bits s03.bits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed s03 free c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) :=
  s03_hiding free basis pub u g e v ood selected low h₀ h₁ (c.columns low)
    (check_of_accepts c free basis pub u g e v ood selected low ok) plain messages offset observe
    coins distinct full

/-- **Hiding at one S03 tape, with the spare words of the graph.**
`s03_hiding_accepted` for `free := s03Free pub`: the even coins land on the
words no gate of `P3S03Graph.gates pub` reads and no mask field holds, so a
table that satisfies the gates still does after the coins land
(`sat_spare`). The one hypothesis is the checker's acceptance at the tape. -/
theorem s03_hiding_spare (c : Cert) (basis : Nat → F) (pub : List (BitVec 64)) (u : List F)
    (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (ok : c.accepts (s03Free pub) basis pub u g e v ood selected low = true)
    {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) (plain : Vec 3) (messages : Vec 3 → Vec 68)
    (offset : Fields (192*3) (192*68) → BitVec s03.bits)
    {O : Type} (observe : View (192*3) (192*68)
      (192 * (512 + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) → O)
    (coins : List (Coins (192*3) (192*68) s03.bits s03.bits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed s03 (s03Free pub) c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) :=
  s03_hiding_accepted c (s03Free pub) basis pub u g e v ood selected low ok h₀ h₁ plain messages
    offset observe coins distinct full

end Dreggference.Evm.P3HidingCert

open Dreggference.Evm.P3HidingCert in
#assert_std_axioms sum_bits reading_cells opening_tensor highRows_eq embed_pre unit_cells
  Cert.gen_quiet Cert.repair_covers check_of_accepts s03_hiding_accepted s03_hiding_spare
