import Dsig.Spine.BinPcsVerifyEval

/-! # The final codeword at one position: the point form equals `finalCodeword`

`BinPcsVerify.finalCodeword` encodes the final polynomial (`2^finalVars` low coefficients and the
high one) on the coset domain of `2^dF` points by `finalVars + 1` butterfly layers (`fcLayer`).
Rust's `final_codeword_at` and the compiled point form (`BinPcsC.fcSteps`, `finalGo`) evaluate it
at one position instead: the low coefficients are paired step by step at the point of the
position at each round (`fcAtF`), and the high coefficient is multiplied by the point at round
`wordVars`.

* `fcT`: the layers as functions of the index, peeling the last layer (the largest half) first;
  `finalCodeword_fcT`: `finalCodeword` is `fcT` on the bit-reversed coefficients.
* `fcAtF`: the point form on a coefficient function; `fcAtF_lin` (it is linear), `fcAtF_top`
  (the top coefficient bit split off), `fcAtF_const`.
* **`fcT_at`**: `n` layers on blocks of `2^D` at a position are the point form of the
  coefficients the position's block reads, in reversed order.
* **`fcAt_eq`**: `finalCodeword`'s entry at a position below `2^dF` is the point form plus the
  high coefficient times the point at round `wordVars`, for every row with `1 ≤ logInvRate` and
  every final polynomial of at most `2^finalVars + 1` coefficients. The identity holds for every
  twiddle table: it is index algebra, not a property of the subspaces. -/

namespace Dsig.Verifier.BinPcsCFinalAt

set_option autoImplicit false

open Dsig.Spine.BinPcsVerify
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_add ofLimb0_one)
open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-! ## The twiddle bases' lengths -/

theorem twBasesGo_length : ∀ (n : Nat) (basis : List GF2_64) (shift : GF2_64), (twBasesGo n basis shift).length = n
  | 0, _, _ => rfl
  | n + 1, basis, shift => by simp [twBasesGo, twBasesGo_length n]

theorem twBasesGo_tw : ∀ (n : Nat) (basis : List GF2_64) (shift : GF2_64),
    ∀ p ∈ twBasesGo n basis shift, p.2.length ≤ basis.length
  | 0, _, _, p, hp => by simp [twBasesGo] at hp
  | n + 1, basis, shift, p, hp => by
    simp only [twBasesGo, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · have := twBasesGo_tw n _ _ p hp
      simp only [List.length_map, List.length_tail] at this
      omega

/-- The twiddle table's rows: `wordVars + 1` of them, each basis of at most `d0` words. -/
theorem twBases_facts (r : Row) :
    (twBases (d0 r) (wordVars r + 1)).toList.length = wordVars r + 1 ∧
      ∀ p ∈ (twBases (d0 r) (wordVars r + 1)).toList, p.2.length ≤ d0 r := by
  unfold twBases twBasesOnCoset
  rw [List.toList_toArray]
  refine ⟨twBasesGo_length _ _ _, fun p hp => ?_⟩
  have := twBasesGo_tw _ _ _ p hp
  simpa using this

/-! ## Bit reversal -/

/-- The low `k` bits of `c` reversed. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, c => 2 * rev k c + c / 2 ^ k % 2

theorem rev_lt (c : Nat) : ∀ k, rev k c < 2 ^ k
  | 0 => by simp [rev]
  | k + 1 => by
    have := rev_lt c k
    have : c / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [rev, Nat.pow_succ]; omega

theorem div_pow_succ (c n : Nat) : c / 2 ^ (n + 1) = c / 2 / 2 ^ n := by
  rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- An even index reverses as its half on one bit fewer. -/
theorem rev_even (k : Nat) : ∀ n, rev (n + 1) (2 * k) = rev n k
  | 0 => by simp only [rev, Nat.pow_zero, Nat.div_one]; omega
  | n + 1 => by
    rw [rev, rev_even k n, rev, div_pow_succ, show 2 * k / 2 = k by omega]

/-- An odd index reverses as its half on one bit fewer, plus the top bit. -/
theorem rev_odd (k : Nat) : ∀ n, rev (n + 1) (2 * k + 1) = 2 ^ n + rev n k
  | 0 => by simp only [rev, Nat.pow_zero, Nat.div_one]; omega
  | n + 1 => by
    rw [rev, rev_odd k n, rev, div_pow_succ, show (2 * k + 1) / 2 = k by omega, Nat.pow_succ]
    omega

theorem testBit_rev : ∀ k c i, (rev k c).testBit i = (decide (i < k) && c.testBit (k - 1 - i))
  | 0, c, i => by simp [rev]
  | k + 1, c, i => by
    have hb : c / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [rev]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq]
      simp only [show 0 < k + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      apply propext
      omega
    | succ i =>
      rw [Nat.testBit_succ, show (2 * rev k c + c / 2 ^ k % 2) / 2 = rev k c by omega, testBit_rev k c i]
      simp only [show k + 1 - 1 - (i + 1) = k - 1 - i by omega]
      congr 1

theorem testBit_bitRevGo (x bits j : Nat) : ∀ (l : List Nat) (a : Nat),
    (l.foldl (fun acc i => if x.testBit i then acc ||| 2 ^ (bits - 1 - i) else acc) a).testBit j =
      (a.testBit j || l.any fun i => x.testBit i && decide (bits - 1 - i = j))
  | [], a => by simp
  | i :: l, a => by
    rw [List.foldl_cons, testBit_bitRevGo x bits j l, List.any_cons]
    split
    · rename_i h
      rw [Nat.testBit_or, Nat.testBit_two_pow, h]
      cases a.testBit j <;> simp
    · rename_i h
      simp [h]

/-- The model's `bitRev` is `rev`. -/
theorem bitRev_eq_rev (x bits : Nat) : bitRev x bits = rev bits x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_rev, bitRev, testBit_bitRevGo]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hx, rfl⟩
    exact ⟨by omega, by rwa [show bits - 1 - (bits - 1 - i) = i by omega]⟩
  · rintro ⟨hj, hx⟩
    exact ⟨bits - 1 - j, by omega, hx, by omega⟩

theorem rev_rev (k x : Nat) (hx : x < 2 ^ k) : rev k (rev k x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_rev, testBit_rev]
  by_cases hi : i < k
  · simp only [hi, decide_true, Bool.true_and, show k - 1 - i < k by omega, show k - 1 - (k - 1 - i) = i by omega]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-! ## Ring facts -/

theorem add_add_add_comm (a b c d : E) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]

theorem mulG_add (a b : E) (g : GF2_64) : mulG (add a b) g = add (mulG a g) (mulG b g) := by
  rw [mulG_eq, mulG_eq, mulG_eq, left_distrib]

theorem mulG_mulG (b : E) (x y : GF2_64) : mulG (mulG b x) y = mulG (mulG b y) x := by
  rw [mulG_eq, mulG_eq, mulG_eq, mulG_eq, ← mul_assoc, ← mul_assoc, mul_comm (ofLimb0 y : E)]

theorem mulG_zero' (g : GF2_64) : mulG (zero : E) g = zero := by
  rw [mulG_eq]
  have h := left_distrib (ofLimb0 g) (zero : E) zero
  rw [add_zero] at h
  have := add_left_cancel (a := mul (ofLimb0 g) zero) (b := zero) (c := mul (ofLimb0 g) zero)
    (by rw [add_zero]; exact h)
  exact this.symm

/-- `(a₀ + b₀ x) + (a₁ + b₁ x) y = (a₀ + a₁ y) + (b₀ + b₁ y) x`. -/
theorem pair_swap (a0 b0 a1 b1 : E) (x y : GF2_64) :
    add (add a0 (mulG b0 x)) (mulG (add a1 (mulG b1 x)) y) =
      add (add a0 (mulG a1 y)) (mulG (add b0 (mulG b1 y)) x) := by
  rw [mulG_add, mulG_add, mulG_mulG b1 x y, add_add_add_comm]

/-- `point` at an index: the twiddle of its half plus its low bit. -/
theorem mulG_point (o : E) (tws : Subspaces) (step i : Nat) :
    mulG o (point tws step i) = if i % 2 = 0 then mulG o (twiddle tws step (i / 2)) else add (mulG o (twiddle tws step (i / 2))) o := by
  unfold point
  rw [mulG_eq, ofLimb0_add, right_distrib]
  split
  · rename_i h
    rw [h, show (GF2_64.ofNat 0 : GF2_64) = zero by decide]
    have hz : (ofLimb0 (zero : GF2_64) : E) = zero := by decide
    rw [hz, mulG_eq]
    have h0 : mul (zero : E) o = zero := by
      have h := right_distrib (zero : E) zero o
      rw [add_zero] at h
      exact (add_left_cancel (a := mul (zero : E) o) (b := zero) (c := mul (zero : E) o) (by rw [add_zero]; exact h)).symm
    rw [h0, zero_add]
  · rename_i h
    rw [show i % 2 = 1 by omega, show (GF2_64.ofNat 1 : GF2_64) = one by decide, ofLimb0_one, one_mul, mulG_eq, add_comm]

/-! ## The layers as functions of the index -/

/-- `fcLayer` on a function of the index. -/
def layerF (tws : Subspaces) (step half : Nat) (f : Nat → E) (i : Nat) : E :=
  let base := i / (2 * half) * (2 * half)
  let p := i % (2 * half)
  let j := p / 2
  let o := f (base + half + j)
  let lo := add (f (base + j)) (mulG o (twiddle tws step j))
  if p % 2 = 0 then lo else add lo o

theorem fcLayer_size (tws : Subspaces) (step half : Nat) (cur : Array E) :
    (fcLayer tws step half cur).size = cur.size := by
  simp [fcLayer]

theorem fcLayer_getD (tws : Subspaces) (step half : Nat) (cur : Array E) (i : Nat) (hi : i < cur.size) :
    (fcLayer tws step half cur).getD i zero = layerF tws step half (fun k => cur.getD k zero) i := by
  simp [fcLayer, layerF, Array.getD, hi]

/-- A layer whose blocks divide `n` reads only below `n`. -/
theorem layerF_congr (tws : Subspaces) (step half n : Nat) (f g : Nat → E) (hh : 2 * half ∣ n)
    (h : ∀ k < n, f k = g k) (i : Nat) (hi : i < n) : layerF tws step half f i = layerF tws step half g i := by
  obtain ⟨m, rfl⟩ := hh
  have h0 : 0 < 2 * half := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
  have hq : i / (2 * half) < m := (Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.mul_comm]; exact hi)
  have hb : i / (2 * half) * (2 * half) + 2 * half ≤ 2 * half * m := by
    rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hq
  have hp : i % (2 * half) / 2 < half := by
    have := Nat.mod_lt i h0; omega
  unfold layerF
  dsimp only
  rw [h _ (by omega), h _ (by omega)]

/-- **A layer at index `a + i`** of a block `a` of `2 half` entries: the entry at `i / 2` plus the
one `half` above it times the point of `i`. -/
theorem layerF_at (tws : Subspaces) (step half : Nat) (f : Nat → E) (a i : Nat) (ha : 2 * half ∣ a)
    (hi : i < 2 * half) :
    layerF tws step half f (a + i) = add (f (a + i / 2)) (mulG (f (a + half + i / 2)) (point tws step i)) := by
  obtain ⟨m, rfl⟩ := ha
  have h0 : 0 < 2 * half := by omega
  have hdiv : (2 * half * m + i) / (2 * half) = m := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt hi, Nat.zero_add]
  have hmod : (2 * half * m + i) % (2 * half) = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  unfold layerF
  dsimp only
  rw [hdiv, hmod, mulG_point, Nat.mul_comm m]
  split
  · rfl
  · rw [add_assoc]

/-- `n` layers of `finalCodeword` on blocks of `2^D` entries, the last one at step `tf` and half
`2^(D - 1)`, the ones before it `n - 1` layers on blocks of `2^(D - 1)` from step `tf + 1`. -/
def fcT (tws : Subspaces) : Nat → Nat → Nat → (Nat → E) → Nat → E
  | _, 0, _, f => f
  | tf, n + 1, D, f => layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) f)

theorem pow_dvd_pow' {a b : Nat} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b := Nat.pow_dvd_pow 2 h

/-- `fcT` reads below any length its block `2^D` divides. -/
theorem fcT_congr (tws : Subspaces) : ∀ (n tf D M : Nat) (f g : Nat → E), n ≤ D → 2 ^ D ∣ M →
    (∀ k < M, f k = g k) → ∀ i < M, fcT tws tf n D f i = fcT tws tf n D g i
  | 0, _, _, _, _, _, _, _, h => h
  | n + 1, tf, D, M, f, g, hn, hd, h => fun i hi =>
    layerF_congr tws tf _ M _ _ (by rw [show 2 * 2 ^ (D - 1) = 2 ^ D by rw [← Nat.pow_succ']; congr 1; omega]; exact hd)
      (fcT_congr tws n (tf + 1) (D - 1) M f g (by omega) (Nat.dvd_trans (pow_dvd_pow' (by omega)) hd) h) i hi

/-- The foldl of `finalCodeword`'s layers is `fcT`, on any array whose length `2^D` divides. -/
theorem foldl_fcT (tws : Subspaces) : ∀ (n tf D : Nat) (cur : Array E), n ≤ D → 2 ^ D ∣ cur.size →
    ((List.range n).reverse.foldl (fun cur s => fcLayer tws (tf + s) (2 ^ (D - s - 1)) cur) cur).size = cur.size ∧
      ∀ i < cur.size, ((List.range n).reverse.foldl (fun cur s => fcLayer tws (tf + s) (2 ^ (D - s - 1)) cur) cur).getD i zero =
        fcT tws tf n D (fun k => cur.getD k zero) i
  | 0, _, _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | n + 1, tf, D, cur, hn, hd => by
    have hinner : ((List.range n).map Nat.succ).reverse.foldl (fun cur s => fcLayer tws (tf + s) (2 ^ (D - s - 1)) cur) cur =
        (List.range n).reverse.foldl (fun cur s => fcLayer tws (tf + 1 + s) (2 ^ (D - 1 - s - 1)) cur) cur := by
      rw [← List.map_reverse, List.foldl_map]
      congr 1
      funext cur s
      rw [show tf + Nat.succ s = tf + 1 + s by omega, show D - Nat.succ s - 1 = D - 1 - s - 1 by omega]
    obtain ⟨hs, hv⟩ := foldl_fcT tws n (tf + 1) (D - 1) cur (by omega)
      (Nat.dvd_trans (pow_dvd_pow' (by omega)) hd)
    rw [List.range_succ_eq_map, List.reverse_cons, List.foldl_append, hinner]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.sub_zero]
    refine ⟨by rw [fcLayer_size, hs], fun i hi => ?_⟩
    rw [fcLayer_getD _ _ _ _ _ (by rw [hs]; exact hi)]
    show _ = layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) _) i
    refine layerF_congr tws _ _ cur.size _ _ ?_ hv i hi
    rw [show 2 * 2 ^ (D - 1) = 2 ^ D by rw [← Nat.pow_succ']; congr 1; omega]
    exact hd

/-- **`finalCodeword` as `fcT`**: with `V = finalVars + 1` variables and `dF = finalVars +
logInvRate ≥ V`, its entry at `i < 2^dF` is `fcT` of the `V` layers from step `totalFolds` on the
coefficients read at `bitRev (i / 2^(dF - V)) V`. -/
theorem finalCodeword_fcT (r : Row) (hlir : 1 ≤ r.logInvRate) (tws : Subspaces) (fc : List E) (i : Nat)
    (hi : i < 2 ^ (r.finalVars + r.logInvRate)) :
    (finalCodeword r tws fc).getD i zero =
      fcT tws (totalFolds r) (r.finalVars + 1) (r.finalVars + r.logInvRate)
        (fun k => fc.toArray.getD (bitRev (k / 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1))) (r.finalVars + 1)) zero) i := by
  unfold finalCodeword
  dsimp only
  obtain ⟨_, hv⟩ := foldl_fcT tws (r.finalVars + 1) (totalFolds r) (r.finalVars + r.logInvRate)
    ((List.range (2 ^ (r.finalVars + r.logInvRate))).toArray.map fun i =>
      fc.toArray.getD (bitRev (i / 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1))) (r.finalVars + 1)) zero)
    (by omega) (by simp)
  rw [hv i (by simpa using hi)]
  refine fcT_congr tws _ _ _ (2 ^ (r.finalVars + r.logInvRate)) _ _ (by omega) (Nat.dvd_refl _) (fun k hk => ?_) i
    (by simpa using hi)
  simp [Array.getD, hk]

/-! ## The point form -/

/-- `final_codeword_at`'s pairing on a coefficient function: `n` steps from round `step` at
position `pos`, each pairing entries `2k`, `2k + 1` at the point of the position at its round,
then halving the position. -/
def fcAtF (tws : Subspaces) : Nat → Nat → Nat → (Nat → E) → E
  | _, 0, _, c => c 0
  | step, n + 1, pos, c =>
    fcAtF tws (step + 1) n (pos / 2) (fun k => add (c (2 * k)) (mulG (c (2 * k + 1)) (point tws step pos)))

theorem fcAtF_succ (tws : Subspaces) (step n pos : Nat) (c : Nat → E) :
    fcAtF tws step (n + 1) pos c =
      fcAtF tws (step + 1) n (pos / 2) (fun k => add (c (2 * k)) (mulG (c (2 * k + 1)) (point tws step pos))) := rfl

/-- The point form reads the coefficients below `2^n`. -/
theorem fcAtF_congr (tws : Subspaces) : ∀ (n step pos : Nat) (c d : Nat → E), (∀ k < 2 ^ n, c k = d k) →
    fcAtF tws step n pos c = fcAtF tws step n pos d
  | 0, _, _, _, _, h => h 0 (by decide)
  | n + 1, step, pos, c, d, h => by
    rw [fcAtF_succ, fcAtF_succ]
    apply fcAtF_congr tws n (step + 1) (pos / 2)
    intro k hk
    have : 2 * k + 1 < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    rw [h (2 * k) (by omega), h (2 * k + 1) this]

/-- **The point form is linear**: on `a + b x` it is the point form of `a` plus that of `b`
times `x`. -/
theorem fcAtF_lin (tws : Subspaces) (x : GF2_64) : ∀ (n step pos : Nat) (a b : Nat → E),
    fcAtF tws step n pos (fun k => add (a k) (mulG (b k) x)) =
      add (fcAtF tws step n pos a) (mulG (fcAtF tws step n pos b) x)
  | 0, _, _, _, _ => rfl
  | n + 1, step, pos, a, b => by
    rw [fcAtF_succ, fcAtF_succ, fcAtF_succ]
    have ih := fcAtF_lin tws x n (step + 1) (pos / 2) (fun k => add (a (2 * k)) (mulG (a (2 * k + 1)) (point tws step pos)))
      (fun k => add (b (2 * k)) (mulG (b (2 * k + 1)) (point tws step pos)))
    rw [← ih]
    congr 1
    funext k
    exact pair_swap _ _ _ _ x _

/-- **The top coefficient bit split off**: `n + 1` steps are `n` steps on the low half plus `n`
steps on the high half times the point at round `step + n`. -/
theorem fcAtF_top (tws : Subspaces) : ∀ (n step pos : Nat) (c : Nat → E),
    fcAtF tws step (n + 1) pos c =
      add (fcAtF tws step n pos c) (mulG (fcAtF tws step n pos (fun k => c (2 ^ n + k))) (point tws (step + n) (pos / 2 ^ n)))
  | 0, step, pos, c => by
    rw [fcAtF_succ]
    simp only [fcAtF, Nat.pow_zero, Nat.add_zero, Nat.div_one, Nat.mul_zero, Nat.zero_add]
  | n + 1, step, pos, c => by
    rw [fcAtF_succ, fcAtF_top tws n (step + 1) (pos / 2), fcAtF_succ tws step n pos c,
      fcAtF_succ tws step n pos (fun k => c (2 ^ (n + 1) + k)), show step + 1 + n = step + (n + 1) by omega,
      ← div_pow_succ]
    congr 3
    funext k
    rw [show 2 * (2 ^ n + k) = 2 ^ (n + 1) + 2 * k by rw [Nat.pow_succ]; omega, Nat.add_assoc]

/-- Coefficients zero past the first: the point form is the first. -/
theorem fcAtF_const (tws : Subspaces) : ∀ (n step pos : Nat) (c : Nat → E), (∀ k, 1 ≤ k → k < 2 ^ n → c k = zero) →
    fcAtF tws step n pos c = c 0
  | 0, _, _, _, _ => rfl
  | n + 1, step, pos, c, h => by
    rw [fcAtF_succ, fcAtF_const tws n (step + 1) (pos / 2) _ (fun k hk1 hk2 => by
      have h2 : 2 * k + 1 < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      rw [h (2 * k) (by omega) (by omega), h (2 * k + 1) (by omega) h2, mulG_zero', add_zero])]
    have h1 : (1 : Nat) < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [h 1 (Nat.le_refl 1) h1, mulG_zero', add_zero]

/-! ## The layers at one position -/

/-- `fcT` on a block at `a` (a multiple of `2^D`) is `fcT` of the block's entries. -/
theorem fcT_shift (tws : Subspaces) : ∀ (n tf D : Nat) (f : Nat → E) (a i : Nat), n ≤ D → 2 ^ D ∣ a → i < 2 ^ D →
    fcT tws tf n D f (a + i) = fcT tws tf n D (fun k => f (a + k)) i
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, tf, D, f, a, i, hn, ha, hi => by
    have hD : 2 * 2 ^ (D - 1) = 2 ^ D := by rw [← Nat.pow_succ']; congr 1; omega
    have hdiv : 2 ^ (D - 1) ∣ a := Nat.dvd_trans (pow_dvd_pow' (by omega)) ha
    have hj : i / 2 < 2 ^ (D - 1) := by omega
    show layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) f) (a + i) =
      layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) (fun k => f (a + k))) i
    have h0 := layerF_at tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) (fun k => f (a + k))) 0 i
      (Nat.dvd_zero _) (by omega)
    simp only [Nat.zero_add] at h0
    rw [layerF_at tws tf _ _ a i (by rw [hD]; exact ha) (by omega), h0,
      fcT_shift tws n (tf + 1) (D - 1) f a (i / 2) (by omega) hdiv hj,
      fcT_shift tws n (tf + 1) (D - 1) f (a + 2 ^ (D - 1)) (i / 2) (by omega) (Nat.dvd_add hdiv (Nat.dvd_refl _)) hj,
      fcT_shift tws n (tf + 1) (D - 1) (fun k => f (a + k)) (2 ^ (D - 1)) (i / 2) (by omega) (Nat.dvd_refl _) hj]
    simp only [Nat.add_assoc]

/-- **`n` layers at a position are the point form** of the coefficients its block reads: entry
`rev n k · 2^(D - n) + pos / 2^n` is coefficient `k`. -/
theorem fcT_at (tws : Subspaces) : ∀ (n tf D : Nat) (f : Nat → E) (pos : Nat), n ≤ D → pos < 2 ^ D →
    fcT tws tf n D f pos = fcAtF tws tf n pos (fun k => f (rev n k * 2 ^ (D - n) + pos / 2 ^ n))
  | 0, _, _, f, pos, _, _ => by simp [fcT, fcAtF, rev]
  | n + 1, tf, D, f, pos, hn, hpos => by
    have hD : 2 * 2 ^ (D - 1) = 2 ^ D := by rw [← Nat.pow_succ']; congr 1; omega
    have hj : pos / 2 < 2 ^ (D - 1) := by omega
    show layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) f) pos = _
    have h0 := layerF_at tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) f) 0 pos (Nat.dvd_zero _) (by omega)
    simp only [Nat.zero_add] at h0
    rw [h0, fcT_shift tws n (tf + 1) (D - 1) f (2 ^ (D - 1)) (pos / 2) (by omega) (Nat.dvd_refl _) hj,
      fcT_at tws n (tf + 1) (D - 1) f (pos / 2) (by omega) hj,
      fcT_at tws n (tf + 1) (D - 1) (fun k => f (2 ^ (D - 1) + k)) (pos / 2) (by omega) hj,
      fcAtF_succ]
    have hl := fcAtF_lin tws (point tws tf pos) n (tf + 1) (pos / 2)
      (fun k => f (rev (n + 1) (2 * k) * 2 ^ (D - (n + 1)) + pos / 2 ^ (n + 1)))
      (fun k => f (rev (n + 1) (2 * k + 1) * 2 ^ (D - (n + 1)) + pos / 2 ^ (n + 1)))
    rw [hl]
    have e1 : D - (n + 1) = D - 1 - n := by omega
    congr 2
    · congr 1; funext k; rw [rev_even, e1, div_pow_succ]
    · congr 1; funext k
      rw [rev_odd, e1, div_pow_succ, Nat.add_mul, ← Nat.pow_add, show n + (D - 1 - n) = D - 1 by omega, Nat.add_assoc]

/-- **The final codeword at a position is the point form** (`final_codeword_at`): for every row
with `1 ≤ logInvRate`, every twiddle table, every final polynomial of at most `2^finalVars + 1`
coefficients and every position below `2^(finalVars + logInvRate)`, `finalCodeword`'s entry is
the low coefficients paired from round `totalFolds` (`fcAtF`) plus the high coefficient times the
point at round `totalFolds + finalVars` (`wordVars`) of the position shifted down `finalVars`. -/
theorem fcAt_eq (r : Row) (hlir : 1 ≤ r.logInvRate) (tws : Subspaces) (fc : List E)
    (hfc : fc.length ≤ 2 ^ r.finalVars + 1) (pos : Nat) (hpos : pos < 2 ^ (r.finalVars + r.logInvRate)) :
    (finalCodeword r tws fc).getD pos zero =
      add (fcAtF tws (totalFolds r) r.finalVars pos (fun k => fc.getD k zero))
        (mulG (fc.getD (2 ^ r.finalVars) zero) (point tws (totalFolds r + r.finalVars) (pos / 2 ^ r.finalVars))) := by
  rw [finalCodeword_fcT r hlir tws fc pos hpos, fcT_at tws _ _ _ _ pos (by omega) hpos,
    fcAtF_congr tws (r.finalVars + 1) _ pos _ (fun k => fc.getD k zero) (fun k hk => ?_), fcAtF_top,
    fcAtF_const tws r.finalVars _ _ (fun k => fc.getD (2 ^ r.finalVars + k) zero) (fun k hk1 _ => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]),
    Nat.add_zero]
  have hR : 2 ^ (r.finalVars + r.logInvRate) = 2 ^ (r.finalVars + 1) * 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp : pos / 2 ^ (r.finalVars + 1) < 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1)) :=
    Nat.div_lt_of_lt_mul (by rw [← hR]; exact hpos)
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp, Nat.zero_add,
    bitRev_eq_rev, rev_rev _ _ hk]
  by_cases h : k < fc.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]

/-! ## A twiddle split at its index bits -/

/-- The sum of the basis elements at the set bits of `x`, shifted up by `L`, over the first `n`
bits: the part of a twiddle the high bits of its index select. -/
def twShift (tw : List GF2_64) (L n x : Nat) : GF2_64 :=
  (List.range n).foldl (fun acc c => if x.testBit c then CommRingOps.add acc (tw.getD (L + c) CommRingOps.zero)
    else acc) CommRingOps.zero

theorem foldl_id {α β : Type} (f : α → β → α) : ∀ (l : List β) (a : α), (∀ acc, ∀ i ∈ l, f acc i = acc) →
    l.foldl f a = a
  | [], _, _ => rfl
  | i :: l, a, h => by
    rw [List.foldl_cons, h a i List.mem_cons_self]
    exact foldl_id f l a fun acc j hj => h acc j (List.mem_cons_of_mem _ hj)

theorem foldl_range_extend {α : Type} (f : α → Nat → α) (m N : Nat) (hm : m ≤ N)
    (h : ∀ acc i, m ≤ i → i < N → f acc i = acc) (a : α) :
    (List.range N).foldl f a = (List.range m).foldl f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [List.range_add, List.foldl_append, List.foldl_map]
  exact foldl_id _ _ _ fun acc i hi => h acc (m + i) (by omega) (by have := List.mem_range.mp hi; omega)

theorem foldl_zipIdx_range (P : Nat → Prop) [DecidablePred P] :
    ∀ (tw : List GF2_64) (i0 : Nat) (a : GF2_64),
      (tw.zipIdx i0).foldl (fun acc (ti : GF2_64 × Nat) => if P ti.2 then CommRingOps.add acc ti.1 else acc) a =
        (List.range tw.length).foldl (fun acc p => if P (i0 + p) then CommRingOps.add acc (tw.getD p CommRingOps.zero)
          else acc) a
  | [], _, _ => rfl
  | t :: tw, i0, a => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_zipIdx_range P tw (i0 + 1), List.length_cons,
      List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1]

/-- **The twiddle of `x · 2^L + jc`**, `jc < 2^L`, is the twiddle of `jc` plus the basis elements
at `x`'s set bits shifted up by `L` (`x < 2^n`). -/
theorem twiddle_split (tws : Subspaces) (step L n x jc : Nat) (hjc : jc < 2 ^ L) (hx : x < 2 ^ n) :
    twiddle tws step (x * 2 ^ L + jc) =
      CommRingOps.add (twiddle tws step jc) (twShift (tws.getD step (CommRingOps.zero, [])).2 L n x) := by
  unfold twiddle
  obtain ⟨o, tw⟩ := tws.getD step (CommRingOps.zero, [])
  dsimp only
  have key : ∀ (l : List (GF2_64 × Nat)) (a b : GF2_64),
      l.foldl (fun acc (ti : GF2_64 × Nat) => if (x * 2 ^ L + jc).testBit ti.2 then CommRingOps.add acc ti.1 else acc)
        (CommRingOps.add a b) =
      CommRingOps.add (l.foldl (fun acc (ti : GF2_64 × Nat) => if jc.testBit ti.2 then CommRingOps.add acc ti.1 else acc) a)
        (l.foldl (fun acc (ti : GF2_64 × Nat) => if L ≤ ti.2 ∧ x.testBit (ti.2 - L) then CommRingOps.add acc ti.1
          else acc) b) := by
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons ti l ih =>
      intro a b
      obtain ⟨t, i⟩ := ti
      simp only [List.foldl_cons]
      have hbit : (x * 2 ^ L + jc).testBit i = if i < L then jc.testBit i else x.testBit (i - L) := by
        rw [Nat.mul_comm]; exact Nat.testBit_two_pow_mul_add x hjc i
      rw [hbit]
      by_cases hi : i < L
      · have : ¬ (L ≤ i ∧ x.testBit (i - L) = true) := fun h => by omega
        simp only [hi, ↓reduceIte, this]
        split
        · rw [← ih, LawfulCommRing.add_assoc, LawfulCommRing.add_comm b t, ← LawfulCommRing.add_assoc]
        · rw [ih]
      · have hj : jc.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hjc (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hi, ↓reduceIte, hj, Bool.false_eq_true, show L ≤ i by omega, true_and]
        split
        · rw [← ih, LawfulCommRing.add_assoc]
        · rw [ih]
  rw [← LawfulCommRing.add_zero o, key, LawfulCommRing.add_zero]
  congr 1
  rw [foldl_zipIdx_range (fun i => L ≤ i ∧ x.testBit (i - L) = true)]
  unfold twShift
  simp only [Nat.zero_add]
  rw [foldl_range_extend _ tw.length (tw.length + (L + n)) (by omega) (fun acc i hi _ => by
      split
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          LawfulCommRing.add_zero]
      · rfl) _ |>.symm,
    foldl_range_extend _ (L + n) (tw.length + (L + n)) (by omega) (fun acc i hi _ => by
      have : x.testBit (i - L) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]) _,
    List.range_add, List.foldl_append, List.foldl_map,
    foldl_id _ (List.range L) _ fun acc i hi => by
      have := List.mem_range.mp hi
      simp only [show ¬ L ≤ i by omega, false_and, ↓reduceIte]]
  simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]

/-- The twiddle at index `0` is the step's offset. -/
theorem twiddle_zero (tws : Subspaces) (step : Nat) : twiddle tws step 0 = (tws.getD step (zero, [])).1 := by
  unfold twiddle
  obtain ⟨o, tw⟩ := tws.getD step (zero, [])
  dsimp only
  rw [foldl_zipIdx_range (fun i => (0 : Nat).testBit i = true)]
  exact foldl_id _ _ _ fun acc i _ => by simp

/-- **The twiddle at `2^i + j`**, `j < 2^i`, is the twiddle at `j` plus basis element `i` (zero
past the basis): how `Subspaces::twiddle` tables are filled by doubling. -/
theorem twiddle_add_pow (tws : Subspaces) (step i j : Nat) (hj : j < 2 ^ i) :
    twiddle tws step (2 ^ i + j) = add (twiddle tws step j) ((tws.getD step (zero, [])).2.getD i zero) := by
  have h := twiddle_split tws step i 1 1 j hj (by decide)
  rw [Nat.one_mul] at h
  rw [h]
  congr 1
  simp only [twShift, List.range_one, List.foldl_cons, List.foldl_nil, Nat.testBit_zero, Nat.add_zero]
  exact LawfulCommRing.zero_add _

#assert_std_axioms twBasesGo_length twBasesGo_tw twBases_facts rev_lt div_pow_succ rev_even rev_odd testBit_rev testBit_bitRevGo bitRev_eq_rev rev_rev
  add_add_add_comm mulG_add mulG_mulG mulG_zero' pair_swap mulG_point fcLayer_size fcLayer_getD layerF_congr
  layerF_at pow_dvd_pow' fcT_congr foldl_fcT finalCodeword_fcT fcAtF_succ fcAtF_congr fcAtF_lin fcAtF_top
  fcAtF_const fcT_shift fcT_at fcAt_eq foldl_id foldl_range_extend foldl_zipIdx_range twiddle_split twiddle_zero
  twiddle_add_pow

end Dsig.Verifier.BinPcsCFinalAt
