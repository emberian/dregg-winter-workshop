-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Verify
import PanZk.Zkvm.DirectoryQuorumCert1024.Ntt56
import PanZk.Zkvm.DirectoryQuorumCert1024.Sums

/-!
# The verifier's products are the negacyclic product

`Verify.nMul` (canonical naturals, modulo `qC`) and `Verify.iMul` (integers) multiply modulo
`X^256 + 1` by Horner's rule on lists. `Dsig.Emit.MlDsa.negacyclicZ` is the same product as a sum,
which `ntt56_negacyclic` is stated for.

* `iMul_getD`: coefficient `j` of `iMul 255 a b` is `negPart a.length a b j`; for `a` of 256
  coefficients that is `negacyclicZ a b j` (`iMul_negacyclic`).
* `nMul_cong`: coefficient `j` of `nMul qC 255 a b` is congruent to it modulo `qC`
  (`nMul_negacyclic`).
* `negPart_bound`, `negPart_weight_bound`: a coefficient of a product is within `L A B` when the
  factors are within `A` and `B`, and within `(Σ |a_i|) B`: a ternary factor of weight `κ` multiplies
  the `∞` norm by at most `κ`.
-/

namespace PanZk.Zkvm.QuorumCert

open Dsig.Emit.MlDsa (sumZ negacyclicZ sumZ_ext sumZ_append sumZ_one sumZ_mul_left)
open PanZk.Zkvm.QuorumCertBook (sumTo sumTo_le sumTo_le_mul)

set_option autoImplicit false

/-! ## The product as a sum over the first `L` coefficients of the first factor -/

/-- `Σ_{i < L} a_i b_{j - i}`, with the terms that wrap round negated. -/
def negPart (L : Nat) (A B : Nat → Int) (j : Nat) : Int :=
  sumZ L fun i => if i ≤ j then A i * B (j - i) else -(A i * B (256 + j - i))

theorem negPart_full (A B : Nat → Int) (j : Nat) : negPart 256 A B j = negacyclicZ A B j := rfl

theorem negPart_cons_succ (A A' B : Nat → Int) (c : Int) (L j : Nat) (h0 : A' 0 = c)
    (hs : ∀ i, A' (i + 1) = A i) :
    negPart (L + 1) A' B (j + 1) = c * B (j + 1) + negPart L A B j := by
  unfold negPart
  rw [Nat.add_comm L 1, sumZ_append, sumZ_one, ite_eq_left (Nat.zero_le (j + 1)), Nat.sub_zero, h0]
  have hsum : (sumZ L fun i => if 1 + i ≤ j + 1 then A' (1 + i) * B (j + 1 - (1 + i))
        else -(A' (1 + i) * B (256 + (j + 1) - (1 + i)))) =
      sumZ L fun i => if i ≤ j then A i * B (j - i) else -(A i * B (256 + j - i)) :=
    sumZ_ext fun i _ => by
      show (if 1 + i ≤ j + 1 then A' (1 + i) * B (j + 1 - (1 + i))
          else -(A' (1 + i) * B (256 + (j + 1) - (1 + i)))) =
        (if i ≤ j then A i * B (j - i) else -(A i * B (256 + j - i)))
      rw [Nat.add_comm 1 i, hs i]
      by_cases h : i ≤ j
      · rw [ite_eq_left (show i + 1 ≤ j + 1 by omega), ite_eq_left h,
          show j + 1 - (i + 1) = j - i by omega]
      · rw [ite_eq_right (show ¬ i + 1 ≤ j + 1 by omega), ite_eq_right h,
          show 256 + (j + 1) - (i + 1) = 256 + j - i by omega]
  rw [hsum]

theorem negPart_cons_zero (A A' B : Nat → Int) (c : Int) (L : Nat) (hL : L ≤ 256) (h0 : A' 0 = c)
    (hs : ∀ i, A' (i + 1) = A i) :
    negPart (L + 1) A' B 0 = c * B 0 + -negPart L A B 255 := by
  unfold negPart
  rw [Nat.add_comm L 1, sumZ_append, sumZ_one, ite_eq_left (Nat.le_refl 0), Nat.sub_zero, h0]
  have hsum : (sumZ L fun i => if 1 + i ≤ 0 then A' (1 + i) * B (0 - (1 + i))
        else -(A' (1 + i) * B (256 + 0 - (1 + i)))) =
      sumZ L fun i => -1 * (if i ≤ 255 then A i * B (255 - i) else -(A i * B (256 + 255 - i))) :=
    sumZ_ext fun i hi => by
      show (if 1 + i ≤ 0 then A' (1 + i) * B (0 - (1 + i))
          else -(A' (1 + i) * B (256 + 0 - (1 + i)))) =
        -1 * (if i ≤ 255 then A i * B (255 - i) else -(A i * B (256 + 255 - i)))
      rw [Nat.add_comm 1 i, hs i, ite_eq_right (show ¬ i + 1 ≤ 0 by omega),
        ite_eq_left (show i ≤ 255 by omega), show 256 + 0 - (i + 1) = 255 - i by omega]
      omega
  rw [hsum, sumZ_mul_left]
  omega

/-! ## Lists of integers -/

theorem getD_replicate_int : ∀ (n j : Nat), (List.replicate n (0 : Int)).getD j 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => getD_replicate_int n j

theorem length_iAdd : ∀ (u v : List Int), u.length = v.length → (iAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => congrArg (· + 1) (length_iAdd xs ys (Nat.succ.inj h))
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

theorem length_iInit_cons : ∀ (x : Int) (l : List Int), (iInit (x :: l)).length = l.length
  | _, [] => rfl
  | _, y :: l => congrArg (· + 1) (length_iInit_cons y l)

theorem length_iInit : ∀ (v : List Int) (n : Nat), v.length = n + 1 → (iInit v).length = n
  | [], n, h => absurd h.symm (Nat.succ_ne_zero n)
  | x :: l, _, h => (length_iInit_cons x l).trans (Nat.succ.inj h)

theorem length_iMul (m : Nat) (b : List Int) (hb : b.length = m + 1) :
    ∀ a : List Int, (iMul m a b).length = m + 1
  | [] => List.length_replicate
  | c :: a => by
    have h1 : ((-(iLastD (iMul m a b) 0)) :: iInit (iMul m a b)).length = m + 1 :=
      congrArg (· + 1) (length_iInit _ m (length_iMul m b hb a))
    have h2 : (b.map fun x => c * x).length = m + 1 := (List.length_map _).trans hb
    show (iAdd ((-(iLastD (iMul m a b) 0)) :: iInit (iMul m a b)) (b.map fun x => c * x)).length =
      m + 1
    rw [length_iAdd _ _ (h1.trans h2.symm), h1]

theorem getD_iAdd : ∀ (u v : List Int) (j : Nat), j < u.length → j < v.length →
    (iAdd u v).getD j 0 = u.getD j 0 + v.getD j 0
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, j + 1, h1, h2 =>
    getD_iAdd xs ys j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem getD_iInit : ∀ (v : List Int) (j : Nat), j + 1 < v.length →
    (iInit v).getD j 0 = v.getD j 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], j, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
  | _ :: _ :: _, 0, _ => rfl
  | _ :: y :: l, j + 1, h => getD_iInit (y :: l) j (Nat.lt_of_succ_lt_succ h)

theorem iLastD_cons : ∀ (l : List Int) (x d : Int), iLastD (x :: l) d = (x :: l).getD l.length 0
  | [], _, _ => rfl
  | y :: l, _, d => iLastD_cons l y d

theorem iLastD_getD : ∀ (v : List Int) (d : Int) (n : Nat), v.length = n + 1 →
    iLastD v d = v.getD n 0
  | [], _, n, h => absurd h.symm (Nat.succ_ne_zero n)
  | x :: l, d, n, h => by
    have hl : l.length = n := Nat.succ.inj h
    rw [← hl]
    exact iLastD_cons l x d

theorem getD_map_mul (c : Int) : ∀ (b : List Int) (j : Nat),
    (b.map fun x => c * x).getD j 0 = c * b.getD j 0
  | [], _ => (Int.mul_zero c).symm
  | _ :: _, 0 => rfl
  | _ :: b, j + 1 => getD_map_mul c b j

/-- **The integer product, coefficient by coefficient.** -/
theorem iMul_getD (b : List Int) (hb : b.length = 256) : ∀ (a : List Int), a.length ≤ 256 →
    ∀ j, j < 256 →
      (iMul 255 a b).getD j 0 = negPart a.length (fun i => a.getD i 0) (fun i => b.getD i 0) j
  | [], _, j, _ => getD_replicate_int 256 j
  | c :: a', ha, j, hj => by
    have ha' : a'.length ≤ 255 := by
      have e : (c :: a').length = a'.length + 1 := rfl
      omega
    have hM : (iMul 255 a' b).length = 256 := length_iMul 255 b hb a'
    have hsh : ((-(iLastD (iMul 255 a' b) 0)) :: iInit (iMul 255 a' b)).length = 256 :=
      congrArg (· + 1) (length_iInit _ 255 hM)
    have hmp : (b.map fun x => c * x).length = 256 := (List.length_map _).trans hb
    have e : (iMul 255 (c :: a') b).getD j 0 =
        ((-(iLastD (iMul 255 a' b) 0)) :: iInit (iMul 255 a' b)).getD j 0 + c * b.getD j 0 := by
      show (iAdd ((-(iLastD (iMul 255 a' b) 0)) :: iInit (iMul 255 a' b))
        (b.map fun x => c * x)).getD j 0 = _
      rw [getD_iAdd _ _ j (by rw [hsh]; exact hj) (by rw [hmp]; exact hj), getD_map_mul]
    rw [e]
    show _ = negPart (a'.length + 1) (fun i => (c :: a').getD i 0) (fun i => b.getD i 0) j
    match j, hj with
    | 0, _ =>
      rw [negPart_cons_zero (fun i => a'.getD i 0) (fun i => (c :: a').getD i 0)
        (fun i => b.getD i 0) c a'.length (by omega) rfl (fun _ => rfl)]
      show -(iLastD (iMul 255 a' b) 0) + c * b.getD 0 0 =
        c * b.getD 0 0 + -negPart a'.length (fun i => a'.getD i 0) (fun i => b.getD i 0) 255
      rw [iLastD_getD _ 0 255 hM, iMul_getD b hb a' (by omega) 255 (by decide)]
      omega
    | j + 1, hj' =>
      rw [negPart_cons_succ (fun i => a'.getD i 0) (fun i => (c :: a').getD i 0)
        (fun i => b.getD i 0) c a'.length j rfl (fun _ => rfl)]
      show (iInit (iMul 255 a' b)).getD j 0 + c * b.getD (j + 1) 0 =
        c * b.getD (j + 1) 0 + negPart a'.length (fun i => a'.getD i 0) (fun i => b.getD i 0) j
      rw [getD_iInit _ j (by rw [hM]; omega), iMul_getD b hb a' (by omega) j (by omega)]
      omega

theorem iMul_negacyclic (a b : List Int) (ha : a.length = 256) (hb : b.length = 256) (j : Nat)
    (hj : j < 256) :
    (iMul 255 a b).getD j 0 = negacyclicZ (fun i => a.getD i 0) (fun i => b.getD i 0) j := by
  rw [iMul_getD b hb a (Nat.le_of_eq ha) j hj, ha]
  rfl

/-! ## Lists of canonical naturals -/

theorem getD_replicate_nat : ∀ (n j : Nat), (List.replicate n (0 : Nat)).getD j 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => getD_replicate_nat n j

theorem getD_nAdd (q : Nat) : ∀ (u v : List Nat) (j : Nat), j < u.length → j < v.length →
    (nAdd q u v).getD j 0 = (u.getD j 0 + v.getD j 0) % q
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, j + 1, h1, h2 =>
    getD_nAdd q xs ys j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem getD_nSmul (q c : Nat) : ∀ (v : List Nat) (j : Nat), j < v.length →
    (nSmul q c v).getD j 0 = c * v.getD j 0 % q
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, h => getD_nSmul q c xs j (Nat.lt_of_succ_lt_succ h)

theorem getD_nNeg (q : Nat) : ∀ (v : List Nat) (j : Nat), j < v.length →
    (nNeg q v).getD j 0 = (q - v.getD j 0 % q) % q
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, h => getD_nNeg q xs j (Nat.lt_of_succ_lt_succ h)

theorem getD_initL : ∀ (v : List Nat) (j : Nat), j + 1 < v.length →
    (initL v).getD j 0 = v.getD j 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], j, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
  | _ :: _ :: _, 0, _ => rfl
  | _ :: y :: l, j + 1, h => getD_initL (y :: l) j (Nat.lt_of_succ_lt_succ h)

theorem lastD_cons : ∀ (l : List Nat) (x d : Nat), lastD (x :: l) d = (x :: l).getD l.length 0
  | [], _, _ => rfl
  | y :: l, _, d => lastD_cons l y d

theorem lastD_getD : ∀ (v : List Nat) (d n : Nat), v.length = n + 1 → lastD v d = v.getD n 0
  | [], _, n, h => absurd h.symm (Nat.succ_ne_zero n)
  | x :: l, d, n, h => by
    have hl : l.length = n := Nat.succ.inj h
    rw [← hl]
    exact lastD_cons l x d

/-- **The verifier's product, coefficient by coefficient, modulo `qC`.** -/
theorem nMul_cong (b : List Nat) (hb : b.length = 256) : ∀ (a : List Nat), a.length ≤ 256 →
    ∀ j, j < 256 →
      Cong56 ((nMul qC 255 a b).getD j 0 : Nat)
        (negPart a.length (fun i => ((a.getD i 0 : Nat) : Int)) (fun i => ((b.getD i 0 : Nat) : Int)) j)
  | [], _, j, _ => by
    have e : (nMul qC 255 [] b).getD j 0 = 0 := getD_replicate_nat 256 j
    rw [e]
    exact Cong56.refl 0
  | c :: a', ha, j, hj => by
    have ha' : a'.length ≤ 255 := by
      have e : (c :: a').length = a'.length + 1 := rfl
      omega
    have hM : (nMul qC 255 a' b).length = 256 := length_nMul qC 255 b hb a'
    have hsh : (nShift qC (nMul qC 255 a' b)).length = 256 := length_nShift qC _ 255 hM
    have hsm : (nSmul qC c b).length = 256 := (length_nSmul qC c b).trans hb
    have e : (nMul qC 255 (c :: a') b).getD j 0 =
        ((nShift qC (nMul qC 255 a' b)).getD j 0 + (nSmul qC c b).getD j 0) % qC :=
      getD_nAdd qC (nShift qC (nMul qC 255 a' b)) (nSmul qC c b) j (by rw [hsh]; exact hj) (by rw [hsm]; exact hj)
    have e2 : (nSmul qC c b).getD j 0 = c * b.getD j 0 % qC :=
      getD_nSmul qC c b j (by rw [hb]; exact hj)
    rw [e, e2]
    have h1 : Cong56
        ((((nShift qC (nMul qC 255 a' b)).getD j 0 + c * b.getD j 0 % qC) % qC : Nat) : Int)
        ((((nShift qC (nMul qC 255 a' b)).getD j 0 : Nat) : Int) +
          ((c : Nat) : Int) * ((b.getD j 0 : Nat) : Int)) := by
      refine (Cong56.natCast_mod _).trans ?_
      rw [Int.natCast_add]
      exact Cong56.add (Cong56.refl _)
        ((Cong56.natCast_mod _).trans (Cong56.of_eq (Int.natCast_mul _ _)))
    refine h1.trans ?_
    show Cong56 _ (negPart (a'.length + 1) (fun i => (((c :: a').getD i 0 : Nat) : Int))
      (fun i => ((b.getD i 0 : Nat) : Int)) j)
    match j, hj with
    | 0, _ =>
      rw [negPart_cons_zero (fun i => ((a'.getD i 0 : Nat) : Int))
        (fun i => (((c :: a').getD i 0 : Nat) : Int)) (fun i => ((b.getD i 0 : Nat) : Int))
        ((c : Nat) : Int) a'.length (by omega) rfl (fun _ => rfl)]
      have hs0 : (nShift qC (nMul qC 255 a' b)).getD 0 0 =
          (qC - (nMul qC 255 a' b).getD 255 0 % qC) % qC := by
        show (qC - lastD (nMul qC 255 a' b) 0 % qC) % qC = _
        rw [lastD_getD _ 0 255 hM]
      rw [hs0]
      have ih := nMul_cong b hb a' (by omega) 255 (by decide)
      have h2 : Cong56 (((qC - (nMul qC 255 a' b).getD 255 0 % qC) % qC : Nat) : Int)
          (-negPart a'.length (fun i => ((a'.getD i 0 : Nat) : Int))
            (fun i => ((b.getD i 0 : Nat) : Int)) 255) :=
        ((Cong56.natCast_mod _).trans (Cong56.natCast_sub_mod _)).trans (Cong56.neg ih)
      exact (Cong56.add h2 (Cong56.refl _)).trans (Cong56.of_eq (Int.add_comm _ _))
    | j + 1, hj' =>
      rw [negPart_cons_succ (fun i => ((a'.getD i 0 : Nat) : Int))
        (fun i => (((c :: a').getD i 0 : Nat) : Int)) (fun i => ((b.getD i 0 : Nat) : Int))
        ((c : Nat) : Int) a'.length j rfl (fun _ => rfl)]
      have hs1 : (nShift qC (nMul qC 255 a' b)).getD (j + 1) 0 = (nMul qC 255 a' b).getD j 0 :=
        getD_initL _ j (by rw [hM]; omega)
      rw [hs1]
      have ih := nMul_cong b hb a' (by omega) j (by omega)
      exact (Cong56.add ih (Cong56.refl _)).trans (Cong56.of_eq (Int.add_comm _ _))

theorem nMul_negacyclic (a b : List Nat) (ha : a.length = 256) (hb : b.length = 256) (j : Nat)
    (hj : j < 256) :
    Cong56 ((nMul qC 255 a b).getD j 0 : Nat)
      (negacyclicZ (fun i => ((a.getD i 0 : Nat) : Int)) (fun i => ((b.getD i 0 : Nat) : Int)) j) := by
  have h := nMul_cong b hb a (Nat.le_of_eq ha) j hj
  rw [ha] at h
  exact h

/-! ## Norms of a product -/

theorem natAbs_sumZ_le (f : Nat → Int) : ∀ n, (sumZ n f).natAbs ≤ sumTo n fun i => (f i).natAbs
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show (sumZ n f + f n).natAbs ≤ (sumTo n fun i => (f i).natAbs) + (f n).natAbs
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (natAbs_sumZ_le f n) _)

theorem sumTo_mul_right (g : Nat → Nat) (c : Nat) :
    ∀ n, (sumTo n fun i => g i * c) = sumTo n g * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show (sumTo n fun i => g i * c) + g n * c = (sumTo n g + g n) * c
    rw [sumTo_mul_right g c n, Nat.add_mul]

/-- A term of the product is within the product of the factors' magnitudes. -/
theorem negTerm_natAbs (A B : Nat → Int) (bnd j i : Nat) (hB : ∀ k, (B k).natAbs ≤ bnd) :
    (if i ≤ j then A i * B (j - i) else -(A i * B (256 + j - i))).natAbs ≤ (A i).natAbs * bnd := by
  by_cases h : i ≤ j
  · rw [ite_eq_left h, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hB _)
  · rw [ite_eq_right h, Int.natAbs_neg, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hB _)

/-- **A factor of weight `κ` multiplies the `∞` norm by at most `κ`**: a coefficient of the product
is within `(Σ |a_i|) B`. -/
theorem negPart_weight_bound (A B : Nat → Int) (bnd L j : Nat) (hB : ∀ k, (B k).natAbs ≤ bnd) :
    (negPart L A B j).natAbs ≤ (sumTo L fun i => (A i).natAbs) * bnd := by
  rw [← sumTo_mul_right]
  exact Nat.le_trans (natAbs_sumZ_le _ L) (sumTo_le fun i _ => negTerm_natAbs A B bnd j i hB)

/-- **Any product multiplies the norms by at most the degree**: a coefficient is within `L A B`. -/
theorem negPart_bound (A B : Nat → Int) (a bnd L j : Nat) (hA : ∀ i, (A i).natAbs ≤ a)
    (hB : ∀ k, (B k).natAbs ≤ bnd) : (negPart L A B j).natAbs ≤ L * (a * bnd) :=
  Nat.le_trans (natAbs_sumZ_le _ L) (sumTo_le_mul fun i _ =>
    Nat.le_trans (negTerm_natAbs A B bnd j i hB) (Nat.mul_le_mul_right _ (hA i)))

/-! ## The premises, inhabited; and what the statements refuse -/

/-- `X · X^255 = -1` in both products: `iMul` gives `-1` exactly and `nMul` gives `qC - 1`. -/
theorem mul_witness :
    (iMul 255 (0 :: 1 :: List.replicate 254 0) (List.replicate 255 0 ++ [1])).getD 0 0 = -1 ∧
    (nMul qC 255 (0 :: 1 :: List.replicate 254 0) (List.replicate 255 0 ++ [1])).getD 0 0 =
      qC - 1 := by decide +kernel

/-- The product is not the cyclic one: the constant coefficient of `X · X^255` is not `1`. -/
#tooth tooth_mul_not_cyclic :
    (iMul 255 (0 :: 1 :: List.replicate 254 0) (List.replicate 255 0 ++ [1])).getD 0 0 ≠ 1 := by
  decide +kernel

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.iMul_getD PanZk.Zkvm.QuorumCert.iMul_negacyclic
  PanZk.Zkvm.QuorumCert.nMul_cong PanZk.Zkvm.QuorumCert.nMul_negacyclic
  PanZk.Zkvm.QuorumCert.negPart_weight_bound PanZk.Zkvm.QuorumCert.negPart_bound
  PanZk.Zkvm.QuorumCert.mul_witness PanZk.Zkvm.QuorumCert.tooth_mul_not_cyclic
