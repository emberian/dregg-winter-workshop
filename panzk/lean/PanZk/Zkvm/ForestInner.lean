import Dsig.Piop.TwistOneBit
import Dsig.Tactics.StdAxioms

/-!
Algebra of the shared inner sumcheck in Sheetpan's `prefix/forest_co.rs`.
A local table occupies the low coordinates. The slice index occupies
the high coordinates, least significant bit first within each block.
Padding slices have no local equations. Their data may be nonzero, and
the hash boundary is evaluated against the full committed table.

The results are identities for any coefficients. They do not presuppose
a successful opening, nor do they show soundness of sumcheck or the
Fiat–Shamir transformation.
-/
namespace PanZk.Zkvm.ForestInner
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type} [LawfulCommRing R]

def slice (n : Nat) (table : Nat → R) (i x : Nat) : R := table (x + 2^n * i)

def dot (n : Nat) (w table : Nat → R) : R :=
  sumTo (fun x => mul (w x) (table x)) (2^n)

/-- The word-major layout of local weights before adding the shared boundary. -/
def localWeights (n k : Nat) (scale : Nat → R) (w : Nat → Nat → R) (x : Nat) : R :=
  if x / 2^n < k then mul (scale (x / 2^n)) (w (x / 2^n) (x % 2^n)) else zero

variable (k : Nat) (scale : Nat → R) (w : Nat → Nat → R)

theorem address (n i x : Nat) (hx : x < 2^n) :
    localWeights n k scale w (x + 2^n * i) =
      if i < k then mul (scale i) (w i x) else zero := by
  unfold localWeights
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem trim (m : Nat) (hm : k ≤ m) {f g : Nat → R}
    (live : ∀ i, i < k → f i = g i) (pad : ∀ i, k ≤ i → f i = zero) :
    sumTo f m = sumTo g k := by
  rw [← Nat.add_sub_of_le hm, sumTo_extend k pad]
  exact sumTo_congr _ live

theorem local_target (n b : Nat) (hm : k ≤ 2^b) (table : Nat → R) :
    dot (n+b) (localWeights n k scale w) table =
      sumTo (fun i => mul (scale i) (dot n (w i) (slice n table i))) k := by
  unfold dot
  rw [Nat.pow_add, sumTo_mul_split]
  apply trim k _ hm
  · intro i hi
    rw [← sumTo_mul_left]
    apply sumTo_congr
    intro x hx
    rw [address k scale w n i x hx, ite_eq_left hi, mul_assoc]
    rfl
  · intro i hi
    apply sumTo_eq_zero
    intro x hx
    rw [address k scale w n i x hx, ite_eq_right (by omega), zero_mul]

theorem local_weight (low sel : List R) (hm : k ≤ 2^sel.length) :
    mle (localWeights low.length k scale w) (low ++ sel) =
      sumTo (fun i => mul (mul (eqTab sel i) (scale i)) (mle (w i) low)) k := by
  rw [mle_append, ← sum_eq_mul_eq_mle sel]
  apply trim k _ hm
  · intro i hi
    rw [mul_assoc, ← mle_scale (scale i)]
    apply congrArg (mul (eqTab sel i))
    apply mle_congr
    intro x hx
    rw [address k scale w _ i x hx, ite_eq_left hi]
  · intro i hi
    rw [← mul_zero (eqTab sel i), ← mle_const zero low]
    apply congrArg (mul (eqTab sel i))
    apply mle_congr
    intro x hx
    rw [address k scale w _ i x hx, ite_eq_right (by omega)]

#assert_std_axioms address local_target local_weight

/-- A hash reduction supplies ordered full-table claims. The boundary
    coefficient is sampled after absorption of both points and values. -/
structure Boundary (R : Type) where
  point : List R
  coeff : R
  value : R

variable (count : Nat) (B : Nat → Boundary R)

def common (x : Nat) : R :=
  sumTo (fun i => mul (B i).coeff (eqTab (B i).point x)) count

theorem common_weight (rho : List R)
    (width : ∀ i, i < count → (B i).point.length = rho.length) :
    mle (common count B) rho =
      sumTo (fun i => mul (eqPoints (B i).point rho) (B i).coeff) count := by
  unfold common
  rw [mle_sumTo (fun i x => mul (B i).coeff (eqTab (B i).point x))]
  apply sumTo_congr
  intro i hi
  rw [mle_scale, mle_eqTab _ _ (width i hi), mul_comm]

private theorem exchange (m : Nat) (F : Nat → Nat → R) :
    ∀ n, sumTo (fun x => sumTo (fun i => F x i) n) m =
      sumTo (fun i => sumTo (fun x => F x i) m) n
  | 0 => sumTo_eq_zero m (fun _ _ => rfl)
  | n+1 => by
    change sumTo (fun x => add (sumTo (fun i => F x i) n) (F x n)) m =
      add (sumTo (fun i => sumTo (fun x => F x i) m) n) (sumTo (fun x => F x n) m)
    rw [sumTo_add, exchange m F n]

theorem common_target (d : Nat) (table : Nat → R)
    (width : ∀ i, i < count → (B i).point.length = d)
    (trueClaims : ∀ i, i < count → mle table (B i).point = (B i).value) :
    dot d (common count B) table =
      sumTo (fun i => mul (B i).value (B i).coeff) count := by
  unfold dot common
  have lin (x : Nat) : mul (sumTo (fun i => mul (B i).coeff (eqTab (B i).point x)) count)
        (table x) = sumTo (fun i => mul (B i).coeff (mul (eqTab (B i).point x) (table x))) count := by
    rw [mul_comm, ← sumTo_mul_left]
    apply sumTo_congr
    intro i _
    rw [mul_comm, mul_assoc]
  simp only [lin]
  rw [exchange _ (fun x i => mul (B i).coeff (mul (eqTab (B i).point x) (table x)))]
  apply sumTo_congr
  intro i hi
  rw [sumTo_mul_left, ← width i hi, sum_eq_mul_eq_mle, trueClaims i hi, mul_comm]

/-- `Cross::add_view` contributes only on the live prefix of slices.
    `Cross::add_eq` ranges across the entire padded table. -/
def joint (n : Nat) (x : Nat) : R :=
  add (localWeights n k scale w x) (common count B x)

def target (t : Nat → R) : R :=
  add (sumTo (fun i => mul (t i) (scale i)) k)
      (sumTo (fun i => mul (B i).value (B i).coeff) count)

def evalWeight (low sel : List R) : R :=
  add (sumTo (fun i => mul (mul (eqTab sel i) (scale i)) (mle (w i) low)) k)
      (sumTo (fun i => mul (eqPoints (B i).point (low ++ sel)) (B i).coeff) count)

/-- Given correct local dot products and shared claims, the mixed target
    is the dot product on the actual concatenation. -/
theorem joint_target (n b : Nat) (hm : k ≤ 2^b) (table t : Nat → R)
    (localOK : ∀ i, i < k → dot n (w i) (slice n table i) = t i)
    (width : ∀ i, i < count → (B i).point.length = n + b)
    (hashOK : ∀ i, i < count → mle table (B i).point = (B i).value) :
    dot (n+b) (joint k scale w count B n) table = target k scale count B t := by
  have plus (d : Nat) (u v : Nat → R) :
      dot d (fun x => add (u x) (v x)) table = add (dot d u table) (dot d v table) := by
    unfold dot
    simp only [right_distrib, sumTo_add]
  unfold joint target
  rw [plus _ (localWeights n k scale w) (common count B),
    local_target k scale w n b hm, common_target count B _ _ width hashOK]
  congr 1
  apply sumTo_congr
  intro i hi
  rw [localOK i hi, mul_comm]

/-- The analytic verifier evaluates exactly the same mixed weight at each
    final point. This identity does not assume correctness of any values. -/
theorem joint_weight (low sel : List R) (hm : k ≤ 2^sel.length)
    (width : ∀ i, i < count → (B i).point.length = (low ++ sel).length) :
    mle (joint k scale w count B low.length) (low ++ sel) =
      evalWeight k scale w count B low sel := by
  unfold joint evalWeight
  rw [mle_add, local_weight k scale w low sel hm, common_weight count B _ width]

#assert_std_axioms common_weight common_target joint_target joint_weight

/-- The hash reduction indexes a contiguous packed table. In the physical
    commitment the I/O bit and fixed segment-selector bits sit between
    the hash's local point and the high view bits. -/
def packed (n : Nat) (fixed : List Bool) (table : Nat → R) (j : Nat) : R :=
  table (j % 2^n + 2^n * (bitIndex fixed + 2^fixed.length * (j / 2^n)))

theorem relocate (table : Nat → R) (low sel : List R) (fixed : List Bool) :
    mle (packed low.length fixed table) (low ++ sel) =
      mle table ((low ++ fixed.map bitVal) ++ sel) := by
  rw [mle_append low sel, mle_append (low ++ fixed.map bitVal) sel]
  apply mle_congr
  intro i _
  rw [mle_append low, mle_bits]
  apply mle_congr
  intro x hx
  unfold packed
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    List.length_append, List.length_map, Nat.pow_add, Nat.mul_add,
    Nat.add_assoc, Nat.mul_assoc]

/-- The output of the hash GKR can therefore be used as a full-table
    claim in `joint_target`, including across every padded view. -/
theorem keccak_boundary (table : Nat → R) (low sel : List R)
    (output : Bool) (segment : List Bool) (value : R)
    (hash : mle (packed low.length (output :: segment) table) (low ++ sel) = value) :
    mle table ((low ++ (output :: segment).map bitVal) ++ sel) = value := by
  rw [← relocate]
  exact hash

/-- When the sole PCS opening authenticates the table value, the final
    check on the reduced claim is precisely the last inner equation. -/
theorem terminal_iff (low sel : List R) (hm : k ≤ 2^sel.length)
    (width : ∀ i, i < count → (B i).point.length = (low ++ sel).length)
    (table : Nat → R) (last value : R) (opening : mle table (low ++ sel) = value) :
    last = mul (evalWeight k scale w count B low sel) value ↔
    last = mul (mle (joint k scale w count B low.length) (low ++ sel))
      (mle table (low ++ sel)) := by
  rw [joint_weight k scale w count B low sel hm width, opening]

#assert_std_axioms relocate keccak_boundary terminal_iff


section Mixer
variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

omit [DecidableEq F] in
private theorem lin_zeros (xs : List F) (hz : ∀ x ∈ xs, x = zero) (b : F)
    (coins : List F) : linComb b xs coins = b := by
  induction xs generalizing coins with
  | nil => rfl
  | cons x xs ih =>
    cases coins with
    | nil => rfl
    | cons g gs =>
      rw [linComb, hz x List.mem_cons_self, LawfulCommRing.mul_zero, add_zero]
      exact ih (fun y hy => hz y (List.mem_cons_of_mem x hy)) gs

/-- The first view gets coefficient one. Remaining view discrepancies,
    then boundary discrepancies, receive independent uniform coefficients.
    Conditional on fixed discrepancies, a bad batch cancels with probability
    at most 1/|S|, independent of its arity. This is the public-coin mixing
    step only. It requires binding the whole prefix before the first draw. -/
theorem mixer_count (S : List F) (nd : S.Nodup) (xs : List F) (b : F)
    (bad : b ≠ zero ∨ ∃ x ∈ xs, x ≠ zero) :
    ((tuples S xs.length).filter (fun gs => decide (linComb b xs gs = zero))).length
      * S.length ≤ S.length ^ xs.length := by
  induction xs generalizing b with
  | nil =>
    have hb : b ≠ zero := by simpa using bad
    simp [tuples, linComb, hb]
  | cons x xs ih =>
    let tail (g : F) := (tuples S xs.length).map (fun gs => g :: gs)
    let hit (gs : List F) := decide (linComb b (x :: xs) gs = zero)
    let count (g : F) := ((tail g).filter hit).length
    have step (g : F) :
        count g = ((tuples S xs.length).filter
          (fun gs => decide (linComb (add b (mul g x)) xs gs = zero))).length := by
      simp only [count, tail, hit, List.filter_map, Function.comp_def, List.length_map, linComb]
      rfl
    have any (g : F) (_ : g ∈ S) : count g ≤ S.length ^ xs.length := by
      rw [step]
      exact filter_tuples_le _ _ _
    change ((S.flatMap tail).filter hit).length * S.length ≤ S.length ^ (xs.length + 1)
    rw [length_filter_flatMap, Nat.pow_succ]
    by_cases nz : ∃ a ∈ xs, a ≠ zero
    · have h := sum_split S (fun _ => false) count (S.length ^ xs.length)
          (S.length ^ xs.length) S.length any (by
            intro g _ _
            rw [step]
            exact ih _ (.inr nz))
      have hf : S.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [hf, List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.mul_comm S.length] at h
      exact h
    · have hz : ∀ a ∈ xs, a = zero := by
        intro a ha
        exact Decidable.byContradiction (fun ne => nz ⟨a,ha,ne⟩)
      let live := linLive b (x :: xs)
      have dead : live [] = false := by
        simp only [live, linLive, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          List.all_cons]
        rcases bad with hb | ⟨a, ha, ne⟩
        · exact .inl hb
        · rcases List.mem_cons.mp ha with he | he
          · subst a; simp [ne]
          · exact absurd (hz a he) ne
      have oneHit : (S.filter (fun g => live [g])).length ≤ 1 :=
        linLive_flip S nd (x :: xs) [] b (by simp) dead
      have h := sum_split S (fun g => live [g]) count (S.length ^ xs.length)
          0 S.length any (by
            intro g _ hdead
            have hne : add b (mul g x) ≠ zero := by
              intro he
              have all : xs.all (fun a => decide (a = zero)) = true :=
                List.all_eq_true.mpr (fun a ha => decide_eq_true (hz a ha))
              change linLive (add b (mul g x)) xs [] = false at hdead
              have h0 : linLive (add b (mul g x)) xs [] =
                  (decide (add b (mul g x) = zero) && xs.all (fun a => decide (a = zero))) := by
                cases xs <;> rfl
              rw [h0, all, decide_eq_true he] at hdead
              contradiction
            rw [step]
            have hf : (tuples S xs.length).filter
                (fun gs => decide (linComb (add b (mul g x)) xs gs = zero)) = [] :=
                List.filter_eq_nil_iff.mpr (by simp [lin_zeros xs hz, hne])
            rw [hf, List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0)
      rw [Nat.mul_zero, Nat.add_zero] at h
      have hle := Nat.mul_le_mul_right (S.length ^ xs.length * S.length) oneHit
      rw [Nat.one_mul] at hle
      exact Nat.le_trans h hle

#assert_std_axioms mixer_count
end Mixer

end PanZk.Zkvm.ForestInner
