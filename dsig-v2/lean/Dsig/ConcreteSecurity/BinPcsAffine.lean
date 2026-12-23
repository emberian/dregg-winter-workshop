import Dsig.ConcreteSecurity.Frac
import Dsig.Tactics.StdAxioms

/-!
# `BinPcs` at the affine fold: the proximity accounting in exact arithmetic

The transparent opening (`crates/dsig-binfield/src/pcs.rs`) folds with the affine combiner
`f + (alpha + beta x) g` of `[CWYZ26]` (Chiesa, Weissenberg, Yogev, Zheng, "Affine Combiners for
Reed-Solomon Proximity Gaps", arXiv 2611.15128) and is analysed inside the Johnson radius. This
module is `crates/dsig-binfield/src/accounting.rs` over `Nat`, function for function, so that the
kernel decides it on every plan row:

* `ceilSqrt` (`ceil_sqrt`), `interpolationM` (`interpolation_m`, `[CWYZ26]` (4.1)),
  `interpolationHolds` (`interpolation_holds`, the closed form of the interpolation inequality
  (4.5)), `johnsonList` (`johnson_list`, Lemma 3.2), `levelBound` (`level_bound`, Theorem 4.10's
  bound (4.13) times `q^2`);
* `level` and `listBound?` (`FoldShape::level`, `FoldShape::list`): a shape with `w` word
  variables, rate `2^-r` and `f` final variables has `k = w - f` folds; fold `j - 1` lands on level
  `j`, the code of degree `d_j = 2^(w-j)` on `n_j = 2^(w-j+r)` points, held to
  `A_j = ceil(c n_j / 2^20) - (2^(k-j+1) - 2)` agreements at query agreement `theta = c / 2^20`;
  level `0` has witnesses of degree `2^w` at `A_L = ceil(c n_0 / 2^20) - (2^(k+1) - 2)` agreements
  and at most `johnsonList n_0 A_L 2^w` of them;
* `proximity` (`proximity`): the list bound `l` and `mca = sum_j N_j` (each fold's MCA error is
  at most `N_j / q^2`, `q = 2^320`), when every level's hypotheses hold with one interpolation
  pair `(m, D)`.

`interpolationSums` is (4.5) as the paper writes it, as two sums, and
`interpolationHolds_isSome_eq_sums` proves the closed form decides exactly it.
`remark_5_3_instance` is the paper's own worked instance.
-/

namespace Dsig.ConcreteSecurity.BinPcsAffine

/-- `log2 |E|`, `E = GF(2^320)` the challenge field (`LOG_FIELD`). -/
def logField : Nat := 320

/-- The query agreement is `theta = c / 2^agreementBits` (`AGREEMENT_BITS`). -/
def agreementBits : Nat := 20

/-- `ceil(x / y)` for `y > 0`. -/
def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

/-- Bisection for `floor(sqrt x)` with invariant `lo^2 <= x < hi^2`, `fuel` halvings. -/
def isqrtGo (x : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid ≤ x then isqrtGo x fuel mid hi else isqrtGo x fuel lo mid
    else lo

/-- `floor(sqrt x)` for `x < 2^256` (256 halvings of `[0, x + 1)`). -/
def floorSqrt (x : Nat) : Nat := isqrtGo x 256 0 (x + 1)

/-- `ceil(sqrt x)` (`ceil_sqrt`). `levelBound` checks the result with `IsCeilSqrt`, so a wrong
value would make a level fail rather than pass. -/
def ceilSqrt (x : Nat) : Nat :=
  let s := floorSqrt x
  if s * s = x then s else s + 1

/-- `s = ceil(sqrt x)`. -/
def IsCeilSqrt (x s : Nat) : Prop := x ≤ s * s ∧ (s = 0 ∨ (s - 1) * (s - 1) < x)

instance (x s : Nat) : Decidable (IsCeilSqrt x s) := by unfold IsCeilSqrt; infer_instance

/-- `(sum_{j <= J} 1, sum j, sum j^2)`. -/
def powerSums (j : Nat) : Nat × Nat × Nat :=
  (j + 1, j * (j + 1) / 2, j * (j + 1) * (2 * j + 1) / 6)

/-- `M = min(D, floor((m A - D - 1) / d))` when `m A >= D + 1` and `M >= 1` (`[CWYZ26]` (4.1)). -/
def interpolationM (d a m bigD : Nat) : Option Nat :=
  if m * a < bigD + 1 then none
  else
    let bigM := min bigD ((m * a - bigD - 1) / d)
    if 1 ≤ bigM then some bigM else none

/-- The interpolation inequality `[CWYZ26]` (4.5) in closed form (`interpolation_holds`):
`c e S0 + d S2 + n (m + e) T1 > (c + d e) S1 + n (m e T0 + T2)` with `c = m A - D`, `e = D + 1`,
`S` the power sums to `M` and `T` those to `min(m - 1, M)`; `M` when it holds. -/
def interpolationHolds (n d a m bigD : Nat) : Option Nat :=
  match interpolationM d a m bigD with
  | none => none
  | some bigM =>
    let c := m * a - bigD
    let e := bigD + 1
    let s := powerSums bigM
    let t := powerSums (min (m - 1) bigM)
    if (c + d * e) * s.2.1 + n * (m * e * t.1 + t.2.2) < c * e * s.1 + d * s.2.2 + n * (m + e) * t.2.1
    then some bigM else none

/-- (4.5) as two sums: `sum_{j=0}^{M} (m A - D - d j)(D - j + 1) > n sum_{s=0}^{min(m-1, M)} (m - s)(D - s + 1)`. -/
def interpolationSums (n d a m bigD bigM : Nat) : Bool :=
  let lhs := ((List.range (bigM + 1)).map fun j => (m * a - bigD - d * j) * (bigD - j + 1)).sum
  let rhs := n * ((List.range (min (m - 1) bigM + 1)).map fun s => (m - s) * (bigD - s + 1)).sum
  decide (rhs < lhs)

/-! ### The closed form is the interpolation inequality -/
theorem sum_range_succ_nat (f : Nat → Nat) (N : Nat) :
    ((List.range (N + 1)).map f).sum = ((List.range N).map f).sum + f N := by
  rw [List.range_succ, List.map_append, List.sum_append]; simp

theorem two_mul_sum_range (N : Nat) : 2 * ((List.range (N + 1)).map fun j => j).sum = N * (N + 1) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_range_succ_nat, Nat.mul_add, ih]; grind

theorem six_mul_sum_range_sq (N : Nat) :
    6 * ((List.range (N + 1)).map fun j => j * j).sum = N * (N + 1) * (2 * N + 1) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_range_succ_nat, Nat.mul_add, ih]; grind

theorem powerSums_eq (M : Nat) : powerSums M =
    (M + 1, ((List.range (M + 1)).map fun j => j).sum, ((List.range (M + 1)).map fun j => j * j).sum) := by
  have h1 := two_mul_sum_range M
  have h2 := six_mul_sum_range_sq M
  simp only [powerSums, Prod.mk.injEq, true_and]
  constructor
  · exact Nat.div_eq_of_eq_mul_left (by decide) (by rw [← h1, Nat.mul_comm])
  · exact Nat.div_eq_of_eq_mul_left (by decide) (by rw [← h2, Nat.mul_comm])

/-- `sum_{j<N} (c - d j)(e - j) + (c + d e) sum j = c e N + d sum j^2` while `d j ≤ c` and `j ≤ e`. -/
theorem sum_unknowns (c d e : Nat) : ∀ N, (∀ j, j < N → d * j ≤ c ∧ j ≤ e) →
    ((List.range N).map fun j => (c - d * j) * (e - j)).sum +
      (c + d * e) * ((List.range N).map fun j => j).sum =
      c * e * N + d * ((List.range N).map fun j => j * j).sum
  | 0, _ => by simp
  | N + 1, h => by
    have ih := sum_unknowns c d e N fun j hj => h j (Nat.lt_succ_of_lt hj)
    obtain ⟨h1, h2⟩ := h N (Nat.lt_succ_self N)
    rw [sum_range_succ_nat, sum_range_succ_nat, sum_range_succ_nat]
    obtain ⟨x, hx⟩ : ∃ x, c = x + d * N := ⟨c - d * N, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, e = y + N := ⟨e - N, by omega⟩
    have hcx : c - d * N = x := by omega
    have hey : e - N = y := by omega
    rw [hcx, hey]
    subst hx hy
    grind

/-- **The closed form is (4.5).** Where `interpolationM` gives `M`, `interpolationHolds` holds exactly
when the two sums of (4.5) do: `sum_{j<=M} (mA - D - dj)(D - j + 1) > n sum_{s<=min(m-1,M)} (m - s)(D - s + 1)`. -/
theorem interpolationHolds_isSome_eq_sums (n d a m bigD bigM : Nat)
    (h : interpolationM d a m bigD = some bigM) :
    (interpolationHolds n d a m bigD).isSome = interpolationSums n d a m bigD bigM := by
  have h0 := h
  unfold interpolationM at h
  have hD1 : bigD + 1 ≤ m * a := by
    by_cases hlt : m * a < bigD + 1
    · simp [hlt] at h
    · omega
  have hlt : ¬ m * a < bigD + 1 := by omega
  simp only [hlt, ↓reduceIte] at h
  have hM1 : 1 ≤ min bigD ((m * a - bigD - 1) / d) := by
    by_cases hp : 1 ≤ min bigD ((m * a - bigD - 1) / d)
    · exact hp
    · simp [hp] at h
  simp only [hM1, ↓reduceIte, Option.some.injEq] at h
  subst h
  have hMD : min bigD ((m * a - bigD - 1) / d) ≤ bigD := Nat.min_le_left _ _
  have hMd : d * min bigD ((m * a - bigD - 1) / d) ≤ m * a - bigD - 1 :=
    Nat.le_trans (Nat.mul_le_mul_left d (Nat.min_le_right _ _)) (Nat.mul_div_le _ _)
  generalize min bigD ((m * a - bigD - 1) / d) = M at hM1 hMD hMd h0 ⊢
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp at hD1
    · exact hm
  simp only [interpolationHolds, h0, interpolationSums]
  rw [powerSums_eq, powerSums_eq]
  dsimp only
  -- the two sums of (4.5), in the form of `sum_unknowns`
  have hU := sum_unknowns (m * a - bigD) d (bigD + 1) (M + 1) fun j hj =>
    ⟨Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_of_lt_succ hj)) (by omega), by omega⟩
  have hE := sum_unknowns m 1 (bigD + 1) (min (m - 1) M + 1) fun j hj =>
    ⟨by have := Nat.le_of_lt_succ hj; have := Nat.min_le_left (m - 1) M; omega,
     by have := Nat.le_of_lt_succ hj; have := Nat.min_le_right (m - 1) M; omega⟩
  have hUeq : ((List.range (M + 1)).map fun j => (m * a - bigD - d * j) * (bigD - j + 1)).sum =
      ((List.range (M + 1)).map fun j => (m * a - bigD - d * j) * (bigD + 1 - j)).sum := by
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := Nat.le_of_lt_succ (List.mem_range.mp hj)
    congr 1; omega
  have hEeq : ((List.range (min (m - 1) M + 1)).map fun s => (m - s) * (bigD - s + 1)).sum =
      ((List.range (min (m - 1) M + 1)).map fun s => (m - s) * (bigD + 1 - s)).sum := by
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have := Nat.le_of_lt_succ (List.mem_range.mp hs)
    have := Nat.min_le_right (m - 1) M
    congr 1; omega
  rw [hUeq, hEeq]
  simp only [Nat.one_mul] at hE
  generalize ((List.range (M + 1)).map fun j => (m * a - bigD - d * j) * (bigD + 1 - j)).sum = U at hU ⊢
  generalize ((List.range (min (m - 1) M + 1)).map fun s => (m - s) * (bigD + 1 - s)).sum = E at hE ⊢
  generalize ((List.range (M + 1)).map fun j => j).sum = S1 at hU ⊢
  generalize ((List.range (M + 1)).map fun j => j * j).sum = S2 at hU ⊢
  generalize ((List.range (min (m - 1) M + 1)).map fun j => j).sum = T1 at hE ⊢
  generalize ((List.range (min (m - 1) M + 1)).map fun j => j * j).sum = T2 at hE ⊢
  generalize m * a - bigD = c at hU ⊢
  have key : (c + d * (bigD + 1)) * S1 + n * (m * (bigD + 1) * (min (m - 1) M + 1) + T2) <
      c * (bigD + 1) * (M + 1) + d * S2 + n * (m + (bigD + 1)) * T1 ↔ n * E < U := by
    rw [← hU, ← hE, Nat.mul_add n, Nat.mul_assoc n (m + (bigD + 1)) T1]
    omega
  by_cases hc : n * E < U
  · simp [key.mpr hc, hc]
  · simp [mt key.mp hc, hc]

/-- `[CWYZ26]` Lemma 3.2 (`johnson_list`): at most `floor(n (a - b) / (a^2 - n b))` subsets of
`[n]` of size at least `a` with pairwise intersections at most `b`, when `a > b` and `a^2 > n b`. -/
def johnsonList (n agree inter : Nat) : Option Nat :=
  if agree ≤ inter then none
  else if agree * agree ≤ n * inter then none
  else some (n * (agree - inter) / (agree * agree - n * inter))

/-- `B = ceil((A + ceil(sqrt(d n))) / 2) - 1`, Theorem 4.10's `ceil((sqrt rho + eta/2) n) - 1` at the
largest `eta` with `ceil((sqrt rho + eta) n) = A`. -/
def levelB (n d a : Nat) : Nat := (a + ceilSqrt (d * n) + 1) / 2 - 1

/-- One level's `[CWYZ26]` Theorem 4.10 at `RS[n, d]`, threshold `a`, interpolation pair `(m, D)`
(`level_bound`): `none` unless every hypothesis holds (`a <= n <= 2^64`, `d + 1 < B < a`,
`B^2 > n (d + 1)`, `M >= 1` and (4.5)); otherwise the `N` with `eps <= N / q^2`:
`N = l_B q + D^2 + ceil(4 d^2 M^2 D^3 n^2 / (a - B)^2)`,
`l_B = floor(n (B - d - 1) / (B^2 - n (d + 1)))`, at `q = 2^logField`, where
`max(q, C(n, 2)) = q` as `n <= 2^64`. `levelBoundAt` is the bound at another width. -/
def levelBound (n d a m bigD : Nat) : Option Nat :=
  if n < a ∨ 2 ^ 64 < n then none
  else if ¬ IsCeilSqrt (d * n) (ceilSqrt (d * n)) then none
  else
    let b := levelB n d a
    if d + 1 < b ∧ b < a then
      match johnsonList n b (d + 1), interpolationHolds n d a m bigD with
      | some lB, some bigM =>
        some (lB * 2 ^ logField + bigD * bigD +
          ceilDiv (4 * d * d * bigM * bigM * bigD ^ 3 * n * n) ((a - b) * (a - b)))
      | _, _ => none
    else none

/-- `(n_j, d_j, A_j)` of level `j` (`FoldShape::level`) for `w` word variables, rate `2^-r`, `f`
final variables, agreement `c`: `A_j = ceil(c n_j / 2^20) - (2^(k-j+1) - 2)`, `k = w - f`. -/
def level (w r f c j : Nat) : Option (Nat × Nat × Nat) :=
  let n := 2 ^ (w - j + r)
  let loss := 2 ^ (w - f - j + 1) - 2
  let a0 := ceilDiv (c * n) (2 ^ agreementBits)
  if a0 < loss then none else some (n, 2 ^ (w - j), a0 - loss)

/-- Level `0`'s list bound (`FoldShape::list`): witnesses of degree `2^w` agreeing on
`A_L = ceil(c n_0 / 2^20) - (2^(k+1) - 2)` of `n_0 = 2^(w+r)` points number at most
`johnsonList n_0 A_L 2^w`. -/
def listBound? (w r f c : Nat) : Option Nat :=
  let n := 2 ^ (w + r)
  let loss := 2 ^ (w - f + 1) - 2
  let a0 := ceilDiv (c * n) (2 ^ agreementBits)
  if a0 < loss then none else johnsonList n (a0 - loss) (2 ^ w)

/-- `sum_{j=1}^{k} N_j`, when every level's `levelBound` holds. -/
def mcaSum (w r f c m bigD : Nat) : Option Nat :=
  (List.range (w - f)).foldl
    (fun acc i => match acc, level w r f c (i + 1) with
      | some s, some (n, d, a) => (levelBound n d a m bigD).map (s + ·)
      | _, _ => none)
    (some 0)

/-- The proximity analysis (`proximity`): `(l, mca)` when `c <= 2^20`, `0 < f < w`, the list is
bounded and every level's Theorem 4.10 hypotheses hold with `(m, D)`. -/
def proximity (w r f c m bigD : Nat) : Option (Nat × Nat) :=
  if 2 ^ agreementBits < c ∨ f = 0 ∨ w ≤ f then none
  else match listBound? w r f c, mcaSum w r f c m bigD with
    | some l, some mca => some (l, mca)
    | _, _ => none

/-- Theorem 4.10's numerator `N` (`eps <= N / q^2`) at `q = 2^logF`: `levelBound`'s, whose
`l_B max(q, C(n, 2))` term is `l_B 2^logField`, with that term at `2^logF`. The maximum is kept:
it is `2^logF` from `logF = 128` on (`levelBoundAt_wide`, as `n <= 2^64`), and `C(n, 2)` where a
narrower field has fewer elements than the domain has pairs. -/
def levelBoundAt (logF n d a m bigD : Nat) : Option Nat := do
  let big ← levelBound n d a m bigD
  let lB ← johnsonList n (levelB n d a) (d + 1)
  return big - lB * 2 ^ logField + lB * max (2 ^ logF) (n * (n - 1) / 2)

/-- `sum_(j = 1)^k N_j` at `q = 2^logF`, when every level's bound exists: the folds' MCA numerator
over a challenge field of `logF` bits. -/
def mcaSumAt (logF w r f c m bigD : Nat) : Option Nat :=
  (List.range (w - f)).foldl
    (fun acc i => match acc, level w r f c (i + 1) with
      | some s, some (n, d, a) => (levelBoundAt logF n d a m bigD).map (s + ·)
      | _, _ => none)
    (some 0)

/-- A level bound that exists has its Johnson list bound, at most the bound's `l_B q` term. -/
theorem johnsonList_of_levelBound {n d a m bigD big : Nat} (h : levelBound n d a m bigD = some big) :
    ∃ lB, johnsonList n (levelB n d a) (d + 1) = some lB ∧ lB * 2 ^ logField ≤ big := by
  unfold levelBound at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases hj : johnsonList n (levelB n d a) (d + 1) with
    | none => rw [hj] at h; cases h
    | some lB =>
      rw [hj] at h
      cases hi : interpolationHolds n d a m bigD with
      | none => rw [hi] at h; cases h
      | some bigM =>
        rw [hi] at h
        simp only [Option.some.injEq] at h
        refine ⟨lB, rfl, ?_⟩
        rw [← h]
        exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  · cases h

/-- A level bound that exists is at a domain of at most `2^64` points. -/
theorem le_of_levelBound {n d a m bigD big : Nat} (h : levelBound n d a m bigD = some big) : n ≤ 2 ^ 64 := by
  unfold levelBound at h
  dsimp only at h
  split at h
  · cases h
  · omega

/-- `max(q, C(n, 2)) = q` at `q = 2^logF`, `128 <= logF`, for a domain of at most `2^64` points. -/
theorem max_pow_pairs {logF n : Nat} (hF : 128 ≤ logF) (hn : n ≤ 2 ^ 64) :
    max (2 ^ logF) (n * (n - 1) / 2) = 2 ^ logF := by
  have h1 : n * (n - 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul hn (Nat.le_trans (Nat.sub_le n 1) hn)
  have h2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  have h3 : (2 : Nat) ^ 128 ≤ 2 ^ logF := Nat.pow_le_pow_right (by decide) hF
  exact Nat.max_eq_left (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (h2 ▸ h1) h3))

/-- **From 128 bits on the numerator is `C + l_B 2^logF`**: where the level bound exists,
`max(q, C(n, 2)) = q` and `levelBoundAt` is `levelBound` with its `l_B 2^logField` at `2^logF`. -/
theorem levelBoundAt_wide {logF n d a m bigD big lB : Nat} (hF : 128 ≤ logF)
    (h : levelBound n d a m bigD = some big) (hj : johnsonList n (levelB n d a) (d + 1) = some lB) :
    levelBoundAt logF n d a m bigD = some (big - lB * 2 ^ logField + lB * 2 ^ logF) := by
  unfold levelBoundAt
  simp only [h, hj, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    max_pow_pairs hF (le_of_levelBound h)]

/-- **A narrow field pays for the domain's pairs**: below `2^logF = C(n, 2)` the numerator's list
term is `l_B C(n, 2)`, above the `l_B 2^logF` a bound without the maximum would give. -/
theorem levelBoundAt_narrow {logF n d a m bigD big lB : Nat} (hF : 2 ^ logF ≤ n * (n - 1) / 2)
    (h : levelBound n d a m bigD = some big) (hj : johnsonList n (levelB n d a) (d + 1) = some lB) :
    levelBoundAt logF n d a m bigD = some (big - lB * 2 ^ logField + lB * (n * (n - 1) / 2)) := by
  unfold levelBoundAt
  simp only [h, hj, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Nat.max_eq_right hF]

theorem levelBoundAt_320 (n d a m bigD : Nat) : levelBoundAt 320 n d a m bigD = levelBound n d a m bigD := by
  cases h : levelBound n d a m bigD with
  | none => unfold levelBoundAt; rw [h]; rfl
  | some big =>
    obtain ⟨lB, hj, hle⟩ := johnsonList_of_levelBound h
    have e : levelBoundAt 320 n d a m bigD = some (big - lB * 2 ^ logField + lB * 2 ^ logField) :=
      levelBoundAt_wide (logF := logField) (by decide) h hj
    rw [e, Nat.sub_add_cancel hle]

/-- The bound at `q = 2^logF` exists exactly when Theorem 4.10's hypotheses hold, whatever `logF`. -/
theorem levelBoundAt_isSome (logF n d a m bigD : Nat) :
    (levelBoundAt logF n d a m bigD).isSome = (levelBound n d a m bigD).isSome := by
  unfold levelBoundAt
  cases h : levelBound n d a m bigD with
  | none => rfl
  | some big =>
    obtain ⟨lB, hj, _⟩ := johnsonList_of_levelBound h
    simp only [Option.bind_eq_bind, Option.bind_some, hj, Option.pure_def, Option.isSome_some]

theorem foldl_isSome_congr {β : Type} (f g : Option Nat → β → Option Nat)
    (hfg : ∀ a b i, a.isSome = b.isSome → (f a i).isSome = (g b i).isSome) :
    ∀ (L : List β) (a b : Option Nat), a.isSome = b.isSome → (L.foldl f a).isSome = (L.foldl g b).isSome
  | [], _, _, h => h
  | i :: L, a, b, h => foldl_isSome_congr f g hfg L (f a i) (g b i) (hfg a b i h)

/-- The folds' numerator at `q = 2^logF` exists exactly when it does at `2^logField`. -/
theorem mcaSumAt_isSome (logF w r f c m bigD : Nat) :
    (mcaSumAt logF w r f c m bigD).isSome = (mcaSum w r f c m bigD).isSome := by
  unfold mcaSumAt mcaSum
  refine foldl_isSome_congr _ _ (fun a b i h => ?_) _ _ _ rfl
  cases a with
  | none => cases b with
    | none => rfl
    | some _ => exact absurd h (by simp)
  | some s => cases b with
    | none => exact absurd h (by simp)
    | some s' =>
      cases level w r f c (i + 1) with
      | none => rfl
      | some x =>
        obtain ⟨n, d, a⟩ := x
        simp only [Option.isSome_map]
        exact levelBoundAt_isSome logF n d a m bigD

theorem mcaSumAt_320 (w r f c m bigD : Nat) : mcaSumAt 320 w r f c m bigD = mcaSum w r f c m bigD := by
  unfold mcaSumAt mcaSum
  congr 1
  funext acc i
  cases acc <;> cases level w r f c (i + 1) <;> simp [levelBoundAt_320]

/-- **`[CWYZ26]` Remark 5.3's instance** (`remark_5_3_instance` in `accounting.rs`): `n = 2^20`,
`d = 2^18`, `A = 576717`, `m = 3`, `D = 49` satisfy (4.5) with `M = 6`, in closed form and as sums;
the paper's `B = 567980` has `l_B = 6`; one less multiplicity (`m = 2`, `D = 49`) fails. -/
theorem remark_5_3_instance :
    interpolationHolds (2 ^ 20) (2 ^ 18) 576717 3 49 = some 6 ∧
    interpolationSums (2 ^ 20) (2 ^ 18) 576717 3 49 6 = true ∧
    johnsonList (2 ^ 20) 567980 (2 ^ 18 + 1) = some 6 ∧
    interpolationHolds (2 ^ 20) (2 ^ 18) 576717 2 49 = none := by
  decide +kernel

/-- `ceilSqrt` on squares, their neighbours and a 128-bit value. -/
theorem ceilSqrt_samples :
    ceilSqrt 0 = 0 ∧ ceilSqrt 1 = 1 ∧ ceilSqrt 15 = 4 ∧ ceilSqrt 16 = 4 ∧ ceilSqrt 17 = 5 ∧
    ceilSqrt (2 ^ 100) = 2 ^ 50 ∧ ceilSqrt (2 ^ 100 + 1) = 2 ^ 50 + 1 ∧
    IsCeilSqrt (2 ^ 127 * 3 + 12345) (ceilSqrt (2 ^ 127 * 3 + 12345)) := by
  decide +kernel

#assert_std_axioms remark_5_3_instance ceilSqrt_samples interpolationHolds_isSome_eq_sums levelBoundAt_320
  mcaSumAt_320 johnsonList_of_levelBound levelBoundAt_isSome mcaSumAt_isSome le_of_levelBound max_pow_pairs
  levelBoundAt_wide levelBoundAt_narrow

end Dsig.ConcreteSecurity.BinPcsAffine
