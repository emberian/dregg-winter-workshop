import Hfhss.DarkPouw
import Dsig.Tactics.StdAxioms

/-!
# Checking a fixed trajectory by random projection

Rows index returned tokens. Each error matrix is fixed before the challenges.
Counts below enumerate the whole product space over the prime field, including
zero vectors. A pair is shared across layers, with a separate equality test at
each layer. Repetitions draw fresh independent pairs. Neither challenge generation
nor binding a prover to the matrices is proved here.

For a right-only check, r independent output channels give error at most
p^(-r). The rank certificate is a right inverse for the chosen rows. The
count is exact if those rows span the remaining rows. The scalar two-sided
test retains an error floor of 1/p regardless of rank.
-/

namespace Hfhss.TrajectoryProbe

open Hfhss.DarkPouw Lean.Grind

private theorem natSum_eq_ringSum (n : Nat) (f : Fin n → Nat) :
    natSum n f = ringSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natSum, ringSum_succ, ih]

private theorem first_tight : ∀ (p : Nat) [NeZero p] (f : Fin p → Nat) (b : Nat),
    (∀ x, f x ≤ b) → natSum p f = p * b → f 0 = b
  | 0, h, _, _, _, _ => absurd rfl h.out
  | p+1, _, f, b, h, he => by
    have hl := natSum_le p (fun i => f i.succ) (fun _ => b) (fun i => h i.succ)
    rw [natSum_const] at hl
    change f 0 + natSum p (fun i => f i.succ) = (p+1) * b at he
    rw [Nat.succ_mul] at he
    have := h 0
    omega

variable {p m n L : Nat} [NeZero p]

def dot (a v : Fin n → Fin p) : Fin p := ringSum n (fun j => a j * v j)

/-- Each target has at most the average number of preimages, so the zero
fiber has exactly that many. This avoids assuming an inverse oracle. -/
theorem dot_count (hp : IsPrime p) (a : Fin n → Fin p) (ha : ∃ j, a j ≠ 0) :
    vecCount p n (fun v => decide (dot a v = 0)) * p = p ^ n := by
  obtain ⟨j, hj⟩ := ha
  let cnt (t : Fin p) := vecCount p n (fun v => decide (dot a v = t))
  apply first_tight p (fun t => cnt t * p) (p ^ n)
  · intro t
    apply vecCount_mul_le_of_coord_unique p n j
    intro v w hvw hv hw
    have hd : dot a v = dot a w :=
      (_root_.of_decide_eq_true hv).trans (_root_.of_decide_eq_true hw).symm
    apply eq_of_sub_eq_zero'
    apply fin_prime_eq_zero_of_mul hp _ _ hj
    rw [← ringSum_single n (fun k => a k * (v k - w k)) j
      (fun k hk => by rw [hvw k hk, sub_self']; exact Semiring.mul_zero _)]
    rw [ringSum_congr (fun k => mul_sub' (a k) (v k) (w k)), ringSum_sub]
    change dot a v - dot a w = 0
    rw [hd, sub_self']
  · have hpart : natSum p cnt = p ^ n := by
      unfold cnt vecCount
      rw [← vecSum_natSum_comm p p n (fun t v => if decide (dot a v = t) then 1 else 0)]
      have hone (v : Fin n → Fin p) :
          natSum p (fun t => if decide (dot a v = t) then 1 else 0) = 1 := by
        rw [natSum_eq_ringSum, ringSum_single p _ (dot a v)
          (fun t ht => by simp [Ne.symm ht])]
        simp
      simp only [hone, vecSum_const, Nat.mul_one]
    rw [natSum_mul_const, hpart, Nat.mul_comm]

def rowAccept (E : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) : Bool :=
  allFin m (fun i => decide (DarkPouw.matVec E v i = 0))

private theorem allFin_intro {k : Nat} (f : Fin k → Bool) (h : ∀ i, f i = true) :
    allFin k f = true := by
  rw [show f = fun _ => true from funext h]
  clear h f
  induction k with
  | zero => rfl
  | succ k ih => rw [allFin, ih]; rfl

theorem rowAccept_iff (E : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) :
    rowAccept E v = true ↔ ∀ i, DarkPouw.matVec E v i = 0 := by
  constructor
  · exact fun h i => _root_.of_decide_eq_true (allFin_spec m _ h i)
  · exact fun h => allFin_intro _ (fun i => _root_.decide_eq_true (h i))

/-- A single right vector checked on every row gives false acceptance at most 1/p. -/
theorem row_bound (hp : IsPrime p) (E : DarkPouw.Mat (Fin p) m n) (hne : ∃ i j, E i j ≠ 0) :
    vecCount p n (rowAccept E) * p ≤ p ^ n := by
  obtain ⟨i, hi⟩ := hne
  rw [← dot_count hp (E i) hi]
  apply Nat.mul_le_mul_right
  exact vecCount_le_of_imp p n _ _ (fun v h =>
    _root_.decide_eq_true ((rowAccept_iff E v).mp h i))

/-- Baseline when the verifier can check all m equalities for each right probe. -/
theorem row_sound (hp : IsPrime p) (E : DarkPouw.Mat (Fin p) m n)
    (hne : ∃ i j, E i j ≠ 0) (q : Nat) :
    tupleCount p n q (allProbes (rowAccept E) q) * p ^ q ≤ p ^ (n * q) :=
  tupleCount_allProbes_le p n _ (row_bound hp E hne) q

/-- Probe order is right vector first, then left vector. -/
def probe (E : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) (u : Fin m → Fin p) : Bool :=
  decide (dot (DarkPouw.matVec E v) u = 0)

theorem probe_iff (E : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) (u : Fin m → Fin p) :
    probe E v u = true ↔ ringSum m (fun i => u i * DarkPouw.matVec E v i) = 0 := by
  unfold probe dot
  rw [ringSum_congr (fun i => CommSemiring.mul_comm (DarkPouw.matVec E v i) (u i))]
  exact decide_eq_true_iff

def pairCount (acc : (Fin n → Fin p) → (Fin m → Fin p) → Bool) : Nat :=
  vecSum p n (fun v => vecCount p m (acc v))

private theorem sum_add (q : Nat) : ∀ (d : Nat) (f g : (Fin d → Fin q) → Nat),
    vecSum q d (fun v => f v + g v) = vecSum q d f + vecSum q d g
  | 0, _, _ => rfl
  | d+1, f, g => by
    rw [vecSum, vecSum, vecSum, ← natSum_add]
    exact natSum_congr (fun x => sum_add q d (fun v => f (vcons x v)) (fun v => g (vcons x v)))

/-- Condition on v. If E v = 0 then every u works. Otherwise exactly 1/p do. -/
theorem pair_count_exact (hp : IsPrime p) (E : DarkPouw.Mat (Fin p) m n) :
    pairCount (probe E) * p =
      p ^ n * p ^ m + vecCount p n (rowAccept E) * ((p - 1) * p ^ m) := by
  have slice (v : Fin n → Fin p) :
      vecCount p m (probe E v) * p =
        p ^ m + (if rowAccept E v then 1 else 0) * ((p - 1) * p ^ m) := by
    by_cases hz : rowAccept E v = true
    · have ha : probe E v = fun _ => true := by
        funext u
        apply (probe_iff E v u).mpr
        simp only [(rowAccept_iff E v).mp hz, Semiring.mul_zero, ringSum_zero]
      rw [ha, vecCount, vecSum_const, ite_eq_left hz, Nat.one_mul]
      change p ^ m * 1 * p = _
      have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp.1
      rw [Nat.mul_one, Nat.mul_comm, Nat.add_comm, ← Nat.succ_mul, ← Nat.add_one, Nat.sub_add_cancel hp1]
    · have hn : ∃ i, DarkPouw.matVec E v i ≠ 0 := by
        apply Classical.byContradiction
        intro h
        exact hz ((rowAccept_iff E v).mpr (fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩)))
      rw [ite_eq_right hz, Nat.zero_mul, Nat.add_zero]
      exact dot_count hp _ hn
  unfold pairCount
  rw [← vecSum_mul_const, show (fun v => vecCount p m (probe E v) * p) = _ from funext slice]
  rw [sum_add, vecSum_const, vecSum_mul_const]
  rfl

/-- The precise loss relative to a right-only check. -/
theorem pair_count_scaled (hp : IsPrime p) (E : DarkPouw.Mat (Fin p) m n) :
    pairCount (probe E) * p ^ 2 =
      (p ^ n * p + (vecCount p n (rowAccept E) * p) * (p - 1)) * p ^ m := by
  rw [Nat.pow_two, ← Nat.mul_assoc, pair_count_exact hp, Nat.add_mul, Nat.add_mul,
    Nat.mul_right_comm (p ^ n) (p ^ m) p,
    Nat.mul_right_comm (vecCount p n (rowAccept E)) _ p, Nat.mul_assoc _ (p - 1) (p ^ m)]

theorem pair_bound (hp : IsPrime p) (E : DarkPouw.Mat (Fin p) m n)
    (hne : ∃ i j, E i j ≠ 0) :
    pairCount (probe E) * p ^ 2 ≤ (2 * p - 1) * p ^ (n + m) := by
  rw [pair_count_scaled hp]
  have h : 2 * p - 1 = p + (p - 1) := by have := hp.1; omega
  rw [h, Nat.pow_add, ← Nat.mul_assoc (p + _), Nat.mul_comm (p + _), Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (row_bound hp E hne)) _)

def outer (a : Fin m → Fin p) (b : Fin n → Fin p) : DarkPouw.Mat (Fin p) m n :=
  fun i j => a i * b j

theorem outer_mv (a : Fin m → Fin p) (b v : Fin n → Fin p) (i : Fin m) :
    DarkPouw.matVec (outer a b) v i = a i * dot b v := by
  unfold DarkPouw.matVec outer dot
  rw [mul_ringSum]
  exact ringSum_congr (fun j => Semiring.mul_assoc _ _ _)

/-- Every right challenge passes if the left challenge kills the row factor. -/
theorem fixed_left_cancels (a u : Fin m → Fin p) (b v : Fin n → Fin p)
    (hu : dot u a = 0) : probe (outer a b) v u = true := by
  apply (probe_iff _ _ _).mpr
  simp only [outer_mv, ← Semiring.mul_assoc, ← ringSum_mul]
  change dot u a * dot b v = 0
  rw [hu, Semiring.zero_mul]

/-- Reusing one random left vector across repetitions leaves at least a
1/p chance of missing a rank-one error, for *any* list of right vectors.
This differs from sharing a fresh pair across layers within each repetition. -/
theorem reused_left_floor (hp : IsPrime p) (a : Fin m → Fin p) (b : Fin n → Fin p)
    (ha : ∃ i, a i ≠ 0) {q : Nat} (V : Fin q → Fin n → Fin p) :
    p ^ m ≤ vecCount p m (fun u => allFin q (fun t => probe (outer a b) (V t) u)) * p := by
  rw [← dot_count hp a ha]
  apply Nat.mul_le_mul_right
  apply vecCount_le_of_imp
  intro u hu
  apply allFin_intro
  intro t
  apply fixed_left_cancels
  unfold dot
  rw [ringSum_congr (fun i => CommSemiring.mul_comm (u i) (a i))]
  exact _root_.of_decide_eq_true hu

private theorem one_ne_zero (hp : IsPrime p) : (1 : Fin p) ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  change 1 % p = 0 % p at h1
  rw [Nat.mod_eq_of_lt hp.1, Nat.zero_mod] at h1
  contradiction

/-- Even arbitrary weighting of two rows fails when disclosed before the
errors are chosen. No number of fresh right probes repairs this. -/
theorem fixed_left_counterexample (hp : IsPrime p) (u : Fin 2 → Fin p) :
    ∃ E : DarkPouw.Mat (Fin p) 2 1, (∃ i j, E i j ≠ 0) ∧ ∀ v, probe E v u = true := by
  by_cases h : u 1 = 0
  · refine ⟨outer (fun i => if i = 0 then 0 else 1) (fun _ => 1), ⟨1, 0, ?_⟩, fun v => ?_⟩
    · change (1 : Fin p) * 1 ≠ 0
      rw [Semiring.mul_one]
      exact one_ne_zero hp
    · apply fixed_left_cancels
      change u 0 * 0 + (u 1 * 1 + 0) = 0
      rw [h, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero, Semiring.add_zero]
  · refine ⟨outer (fun i => if i = 0 then u 1 else -u 0) (fun _ => 1), ⟨0, 0, ?_⟩, fun v => ?_⟩
    · change u 1 * 1 ≠ 0
      rw [Semiring.mul_one]
      exact h
    · apply fixed_left_cancels
      change u 0 * u 1 + (u 1 * -u 0 + 0) = 0
      rw [Semiring.add_zero, Ring.mul_neg, CommSemiring.mul_comm, add_neg_cancel']

/-- Opposite errors in two tokens defeat fixed summation, for every v. -/
theorem fixed_sum_counterexample (hp : IsPrime p) :
    let E := outer (p := p) (m := 2) (n := 1) (fun i => if i = 0 then 1 else -1) (fun _ => 1)
    E 0 0 ≠ 0 ∧ ∀ v, probe E v (fun _ => 1) = true := by
  intro E
  constructor
  · change (1 : Fin p) * 1 ≠ 0
    rw [Semiring.mul_one]
    exact one_ne_zero hp
  · intro v
    apply fixed_left_cancels
    change (1 : Fin p) * 1 + (1 * -1 + 0) = 0
    rw [Semiring.one_mul, Semiring.one_mul, Semiring.add_zero, add_neg_cancel']

/-- Sharp for every nonzero outer product. -/
theorem rank_one_exact (hp : IsPrime p) (a : Fin m → Fin p) (b : Fin n → Fin p)
    (ha : ∃ i, a i ≠ 0) (hb : ∃ j, b j ≠ 0) :
    pairCount (probe (outer a b)) * p ^ 2 = (2 * p - 1) * p ^ (n + m) := by
  obtain ⟨i, hi⟩ := ha
  have rows : rowAccept (outer a b) = fun v => decide (dot b v = 0) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [rowAccept_iff, decide_eq_true_iff]
    constructor
    · intro h
      exact fin_prime_eq_zero_of_mul hp _ _ hi (by rw [← outer_mv]; exact h i)
    · intro h k
      rw [outer_mv, h, Semiring.mul_zero]
  have h : 2 * p - 1 = p + (p - 1) := by have := hp.1; omega
  rw [pair_count_scaled hp, rows, dot_count hp b hb, ← Nat.mul_add, h, Nat.pow_add,
    Nat.mul_comm (p ^ n), Nat.mul_assoc]

/-- A single pair reused at every layer. Acceptance requires each residual
to vanish separately, so terms cannot cancel across layers. -/
def shared (E : Fin L → DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p)
    (u : Fin m → Fin p) : Bool := allFin L (fun l => probe (E l) v u)

theorem shared_bound (hp : IsPrime p) (E : Fin L → DarkPouw.Mat (Fin p) m n)
    (hne : ∃ l i j, E l i j ≠ 0) :
    pairCount (shared E) * p ^ 2 ≤ (2 * p - 1) * p ^ (n + m) := by
  obtain ⟨l, hl⟩ := hne
  apply Nat.le_trans _ (pair_bound hp (E l) hl)
  apply Nat.mul_le_mul_right
  exact vecSum_le p n _ _ (fun v => vecCount_le_of_imp p m _ _
    (fun u hu => allFin_spec L _ hu l))

abbrev Coin (p n m : Nat) := (Fin n → Fin p) × (Fin m → Fin p)

/-- Direct enumeration of q independent pairs. -/
def coinsSum (p n m : Nat) : (q : Nat) → ((Fin q → Coin p n m) → Nat) → Nat
  | 0, f => f (fun i => i.elim0)
  | q+1, f => vecSum p n (fun v => vecSum p m (fun u =>
      coinsSum p n m q (fun c => f (vcons (v,u) c))))

def passes (acc : (Fin n → Fin p) → (Fin m → Fin p) → Bool) :
    (q : Nat) → (Fin q → Coin p n m) → Bool
  | 0, _ => true
  | q+1, c => acc (c 0).1 (c 0).2 && passes acc q (vtail c)

def passesCount (acc : (Fin n → Fin p) → (Fin m → Fin p) → Bool) (q : Nat) : Nat :=
  coinsSum p n m q (fun c => if passes acc q c then 1 else 0)

omit [NeZero p] in
private theorem coinsSum_zero (q : Nat) : coinsSum p n m q (fun _ => 0) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [coinsSum, ih, vecSum_const, Nat.mul_zero]

omit [NeZero p] in
theorem passesCount_pow (acc : (Fin n → Fin p) → (Fin m → Fin p) → Bool) (q : Nat) :
    passesCount acc q = pairCount acc ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have step (v : Fin n → Fin p) (u : Fin m → Fin p) :
        coinsSum p n m q (fun c => if passes acc (q+1) (vcons (v,u) c) then 1 else 0) =
          (if acc v u then 1 else 0) * passesCount acc q := by
      change coinsSum p n m q (fun c => if acc v u && passes acc q c then 1 else 0) = _
      cases acc v u with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]
        exact coinsSum_zero _
      | true => simp only [Bool.true_and, ite_true, Nat.one_mul]; rfl
    rw [Nat.pow_succ, Nat.mul_comm, ← ih]
    unfold passesCount
    rw [coinsSum]
    simp only [step, vecSum_mul_const]
    rfl

/-- With q fresh pairs, false acceptance is at most ((2p−1)/p²)^q.
No independence between layers is assumed. -/
theorem shared_sound (hp : IsPrime p) (E : Fin L → DarkPouw.Mat (Fin p) m n)
    (hne : ∃ l i j, E l i j ≠ 0) (q : Nat) :
    DarkPouw.RatProb.le ⟨passesCount (shared E) q, p ^ ((n + m) * q)⟩
      ⟨(2 * p - 1) ^ q, (p ^ 2) ^ q⟩ := by
  have h := Nat.pow_le_pow_left (shared_bound hp E hne) q
  rw [Nat.mul_pow, Nat.mul_pow (2 * p - 1), ← Nat.pow_mul p (n + m)] at h
  rw [passesCount_pow]
  exact h

theorem rank_one_repeated (hp : IsPrime p) (a : Fin m → Fin p) (b : Fin n → Fin p)
    (ha : ∃ i, a i ≠ 0) (hb : ∃ j, b j ≠ 0) (q : Nat) :
    passesCount (probe (outer a b)) q * (p ^ 2) ^ q =
      (2 * p - 1) ^ q * p ^ ((n + m) * q) := by
  rw [passesCount_pow, ← Nat.mul_pow, rank_one_exact hp a b ha hb, Nat.mul_pow,
    ← Nat.pow_mul]

variable {d : Nat}

/-- Fold token rows before applying the weights. -/
def foldRows (u : Fin m → Fin p) (X : DarkPouw.Mat (Fin p) m d) : Fin d → Fin p :=
  fun k => ringSum m (fun i => u i * X i k)

/-- The verifier folds X and Y and compares two dot products. It can reuse
W v wherever that same W and v occur. -/
def check (X : DarkPouw.Mat (Fin p) m d) (W : DarkPouw.Mat (Fin p) d n)
    (Y : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) (u : Fin m → Fin p) : Bool :=
  decide (dot (foldRows u Y) v = dot (foldRows u X) (DarkPouw.matVec W v))

/-- The scalar equality computed without materializing X W is exactly the
probe of the residual. This assumes all arithmetic is in the prime field. -/
theorem check_eq_probe (X : DarkPouw.Mat (Fin p) m d) (W : DarkPouw.Mat (Fin p) d n)
    (Y : DarkPouw.Mat (Fin p) m n) :
    check X W Y = probe (Y - X * W) := by
  funext v u
  apply Bool.eq_iff_iff.mpr
  rw [probe_iff, check, decide_eq_true_iff]
  unfold dot foldRows
  rw [ringSum_assoc_core m n u Y v, ringSum_assoc_core m d u X (DarkPouw.matVec W v)]
  simp only [DarkPouw.matVec_sub, ← DarkPouw.matVec_assoc, mul_sub', ringSum_sub]
  constructor
  · intro h
    exact h.symm ▸ sub_self' _
  · exact eq_of_sub_eq_zero'

def checkLayers (X : Fin L → DarkPouw.Mat (Fin p) m d)
    (W : Fin L → DarkPouw.Mat (Fin p) d n) (Y : Fin L → DarkPouw.Mat (Fin p) m n)
    (v : Fin n → Fin p) (u : Fin m → Fin p) : Bool :=
  allFin L (fun l => check (X l) (W l) (Y l) v u)

theorem checkLayers_complete (X : Fin L → DarkPouw.Mat (Fin p) m d)
    (W : Fin L → DarkPouw.Mat (Fin p) d n) (q : Nat) (c : Fin q → Coin p n m) :
    passes (checkLayers X W (fun l => X l * W l)) q c = true := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [passes, ih, Bool.and_true]
    apply allFin_intro
    intro l
    rw [check_eq_probe, probe_iff]
    simp only [DarkPouw.matVec_sub, sub_self', Semiring.mul_zero, ringSum_zero]

/-- All fixed matrix-product claims are checked using the same q probe pairs.
Any incorrect entry in any layer suffices for the bound. -/
theorem checkLayers_sound (hp : IsPrime p) (X : Fin L → DarkPouw.Mat (Fin p) m d)
    (W : Fin L → DarkPouw.Mat (Fin p) d n) (Y : Fin L → DarkPouw.Mat (Fin p) m n)
    (hne : ∃ l i j, Y l i j ≠ (X l * W l) i j) (q : Nat) :
    DarkPouw.RatProb.le ⟨passesCount (checkLayers X W Y) q, p ^ ((n + m) * q)⟩
      ⟨(2 * p - 1) ^ q, (p ^ 2) ^ q⟩ := by
  have he : checkLayers X W Y = shared (fun l => Y l - X l * W l) := by
    funext v u
    simp only [checkLayers, shared, check_eq_probe]
  rw [he]
  obtain ⟨l, i, j, h⟩ := hne
  exact shared_sound hp _ ⟨l, i, j, fun hz => h (eq_of_sub_eq_zero' hz)⟩ q

/-! ## Right probes with certified independent output channels -/

section Rank

open Classical
variable {r : Nat}

omit [NeZero p] in
private theorem sum_swap (f : (Fin n → Fin p) → (Fin r → Fin p) → Nat) :
    vecSum p n (fun v => vecSum p r (f v)) =
      vecSum p r (fun y => vecSum p n (fun v => f v y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vecSum, show (fun y => vecSum p (n+1) (fun v => f v y)) =
        (fun y => natSum p (fun a => vecSum p n (fun v => f (vcons a v) y))) from rfl,
      vecSum_natSum_comm p p r (fun a y => vecSum p n (fun v => f (vcons a v) y))]
    exact natSum_congr (fun a => ih (fun v => f (vcons a v)))

omit [NeZero p] in
private theorem sum_at (f : (Fin n → Fin p) → Nat) (w : Fin n → Fin p) :
    vecSum p n (fun v => if v = w then f v else 0) = f w := by
  induction n with
  | zero =>
    have hz : (fun i : Fin 0 => (i.elim0 : Fin p)) = w := funext (fun i => i.elim0)
    rw [vecSum, hz, ite_eq_left rfl]
  | succ n ih =>
    have split : vcons (w 0) (vtail w) = w := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [vecSum, natSum_eq_ringSum, ringSum_single p _ (w 0)]
    · have test (v : Fin n → Fin p) : vcons (w 0) v = w ↔ v = vtail w :=
        ⟨fun h => congrArg vtail h, fun h => h ▸ split⟩
      simp only [test]
      rw [ih (fun v => f (vcons (w 0) v)) (vtail w), split]
    · intro x hx
      have miss (v : Fin n → Fin p) : vcons x v ≠ w :=
        fun h => hx (congrFun h 0)
      simp only [miss, ite_false, vecSum_const, Nat.mul_zero]

private theorem sum_shift (f : (Fin n → Fin p) → Nat) (w : Fin n → Fin p) :
    vecSum p n (fun v => f (fun i => v i + w i)) = vecSum p n f := by
  let g (v z : Fin n → Fin p) := if z = (fun i => v i + w i) then f z else 0
  have hg (v : Fin n → Fin p) : vecSum p n (g v) = f (fun i => v i + w i) :=
    sum_at f _
  have hg' (z : Fin n → Fin p) : vecSum p n (fun v => g v z) = f z := by
    have ht (v : Fin n → Fin p) : z = (fun i => v i + w i) ↔ v = (fun i => z i - w i) := by
      constructor
      · intro h
        funext i
        rw [h, add_sub_cancel_right']
      · intro h
        funext i
        rw [h, sub_add_cancel']
    simp only [g, ht]
    exact sum_at (fun _ => f z) _
  simpa only [hg, hg'] using sum_swap g

/-- If every syndrome occurs then translation by a preimage pairs the
kernel with each fiber. No primality is needed once surjectivity is known. -/
theorem row_count_surjective (E : DarkPouw.Mat (Fin p) r n)
    (h : ∀ y, ∃ w, DarkPouw.matVec E w = y) :
    vecCount p n (rowAccept E) * p ^ r = p ^ n := by
  let f (y : Fin r → Fin p) (v : Fin n → Fin p) :=
    if y = DarkPouw.matVec E v then 1 else 0
  have fiber (y : Fin r → Fin p) : vecSum p n (f y) = vecCount p n (rowAccept E) := by
    obtain ⟨w, rfl⟩ := h y
    rw [← sum_shift _ w]
    unfold vecCount
    apply congrArg (vecSum p n)
    funext v
    have he (i : Fin r) : DarkPouw.matVec E (fun j => v j + w j) i =
        DarkPouw.matVec E v i + DarkPouw.matVec E w i := by
      simp only [DarkPouw.matVec, Semiring.left_distrib, ringSum_add]
    have ht : DarkPouw.matVec E w = DarkPouw.matVec E (fun j => v j + w j) ↔
        rowAccept E v = true := by
      rw [rowAccept_iff]
      constructor
      · intro hv i
        have hi := congrFun hv i
        rw [he] at hi
        exact (eq_sub_of_add_eq' hi.symm).trans (sub_self' _)
      · intro hv
        funext i
        rw [he, hv i, sr_zero_add]
    simp only [f, ht]
  have total (v : Fin n → Fin p) : vecSum p r (fun y => f y v) = 1 :=
    sum_at (fun _ => 1) _
  have ht := sum_swap f
  simp only [fiber, total, vecSum_const, Nat.mul_one] at ht
  rw [Nat.mul_comm]
  exact ht

/-- A checkable full-row-rank certificate. Column j of R is a preimage
of the j-th standard basis vector. -/
theorem row_count_right_inverse (E : DarkPouw.Mat (Fin p) r n)
    (R : DarkPouw.Mat (Fin p) n r) (h : E * R = DarkPouw.matOne r) :
    vecCount p n (rowAccept E) * p ^ r = p ^ n := by
  apply row_count_surjective
  intro y
  refine ⟨DarkPouw.matVec R y, ?_⟩
  funext i
  rw [DarkPouw.matVec_assoc, h]
  unfold DarkPouw.matVec DarkPouw.matOne
  rw [ringSum_single r _ i (fun k hk => by
    rw [ite_eq_right (Ne.symm hk), Semiring.zero_mul]), ite_eq_left rfl, Semiring.one_mul]

def rows (E : DarkPouw.Mat (Fin p) m n) (idx : Fin r → Fin m) :
    DarkPouw.Mat (Fin p) r n := fun i => E (idx i)

/-- Pick r pivot rows. A right inverse of those rows witnesses independent
syndrome channels. The remaining rows need not be dependent. -/
theorem row_rank_bound (E : DarkPouw.Mat (Fin p) m n) (idx : Fin r → Fin m)
    (R : DarkPouw.Mat (Fin p) n r) (h : rows E idx * R = DarkPouw.matOne r) :
    vecCount p n (rowAccept E) * p ^ r ≤ p ^ n := by
  rw [← row_count_right_inverse _ R h]
  apply Nat.mul_le_mul_right
  apply vecCount_le_of_imp
  intro v hv
  exact (rowAccept_iff _ _).mpr (fun i => (rowAccept_iff E v).mp hv (idx i))

/-- If the pivot rows also span the whole matrix, the exponent is exact.
The two certificate identities can be checked by matrix multiplication. -/
theorem row_rank_exact (E : DarkPouw.Mat (Fin p) m n) (idx : Fin r → Fin m)
    (R : DarkPouw.Mat (Fin p) n r) (C : DarkPouw.Mat (Fin p) m r)
    (h : rows E idx * R = DarkPouw.matOne r) (span : C * rows E idx = E) :
    vecCount p n (rowAccept E) * p ^ r = p ^ n := by
  apply Nat.le_antisymm (row_rank_bound E idx R h)
  rw [← row_count_right_inverse _ R h]
  apply Nat.mul_le_mul_right
  apply vecCount_le_of_imp
  intro v hv
  have hz := (rowAccept_iff _ _).mp hv
  apply (rowAccept_iff _ _).mpr
  intro i
  calc DarkPouw.matVec E v i = DarkPouw.matVec (C * rows E idx) v i :=
         congrArg (fun A => DarkPouw.matVec A v i) span.symm
    _ = DarkPouw.matVec C (DarkPouw.matVec (rows E idx) v) i :=
         (DarkPouw.matVec_assoc C _ _ i).symm
    _ = 0 := by
      change ringSum r (fun j => C i j * DarkPouw.matVec (rows E idx) v j) = 0
      simp only [hz, Semiring.mul_zero, ringSum_zero]

/-- Executable equality check for the matrix identities above. -/
def agrees (A B : DarkPouw.Mat (Fin p) m n) : Bool :=
  allFin m (fun i => allFin n (fun j => decide (A i j = B i j)))

omit [NeZero p] in
theorem agrees_eq {A B : DarkPouw.Mat (Fin p) m n} (h : agrees A B = true) : A = B :=
  mat_ext (fun i j => _root_.of_decide_eq_true (allFin_spec n _ (allFin_spec m _ h i) j))

/-- A rank-two residual with a dependent third row over F₃. Check both
certificate identities and compare the theorem with direct enumeration. -/
example :
    let E : DarkPouw.Mat (Fin 3) 3 3 := fun i j =>
      if j = 2 then 0 else if i = j ∨ i = 2 then 1 else 0
    vecCount 3 3 (rowAccept E) * 3 ^ 2 = 3 ^ 3 ∧ vecCount 3 3 (rowAccept E) = 3 := by
  intro E
  let idx (i : Fin 2) : Fin 3 := i.castSucc
  let R : DarkPouw.Mat (Fin 3) 3 2 := fun j k => if j = idx k then 1 else 0
  let C : DarkPouw.Mat (Fin 3) 3 2 := fun i j => E i (idx j)
  constructor
  · apply row_rank_exact E idx R C
    · exact agrees_eq (by decide +kernel)
    · exact agrees_eq (by decide +kernel)
  · decide +kernel

omit [NeZero p] in
private theorem tupleCount_pow (acc : (Fin n → Fin p) → Bool) (q : Nat) :
    tupleCount p n q (allProbes acc q) = vecCount p n acc ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have step (v : Fin n → Fin p) :
        tupleSum p n q (fun c => if allProbes acc (q+1) (vcons v c) then 1 else 0) =
          (if acc v then 1 else 0) * tupleCount p n q (allProbes acc q) := by
      change tupleSum p n q (fun c => if acc v && allProbes acc q c then 1 else 0) = _
      cases acc v with
      | false =>
        have h0 := tupleSum_const_mul p n q (fun _ => 0) 0
        simp only [Nat.zero_mul] at h0
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]
        exact h0
      | true => simp only [Bool.true_and, ite_true, Nat.one_mul]; rfl
    rw [Nat.pow_succ, Nat.mul_comm, ← ih]
    unfold tupleCount
    rw [tupleSum]
    simp only [step, vecSum_mul_const]
    rfl

omit [NeZero p] in
private theorem repeat_right_bound (acc : (Fin n → Fin p) → Bool)
    (h : vecCount p n acc * p ^ r ≤ p ^ n) (q : Nat) :
    tupleCount p n q (allProbes acc q) * p ^ (r * q) ≤ p ^ (n * q) := by
  rw [tupleCount_pow, Nat.pow_mul, ← Nat.mul_pow, Nat.pow_mul]
  exact Nat.pow_le_pow_left h q

/-- q independent right probes achieve false acceptance at most p^(-rq)
given r certified independent rows in the fixed residual. -/
theorem row_rank_sound (E : DarkPouw.Mat (Fin p) m n) (idx : Fin r → Fin m)
    (R : DarkPouw.Mat (Fin p) n r) (h : rows E idx * R = DarkPouw.matOne r) (q : Nat) :
    tupleCount p n q (allProbes (rowAccept E) q) * p ^ (r * q) ≤ p ^ (n * q) :=
  repeat_right_bound _ (row_rank_bound E idx R h) q

/-- Every two-sided scalar projection retains at least 1/p error, even
when all m rows are independent. -/
theorem scalar_floor (hp : IsPrime p) (E : DarkPouw.Mat (Fin p) m n) :
    p ^ (n + m) ≤ pairCount (probe E) * p := by
  rw [pair_count_exact hp, Nat.pow_add]
  exact Nat.le_add_right _ _

/-- Share v across layers of common output width. Each layer checks every
row of Y v = X (W v) separately. The inner dimensions may differ. -/
def checkRows {width : Fin L → Nat}
    (X : (l : Fin L) → DarkPouw.Mat (Fin p) m (width l))
    (W : (l : Fin L) → DarkPouw.Mat (Fin p) (width l) n)
    (Y : Fin L → DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) : Bool :=
  allFin L (fun l => freivaldsAccept (X l) (W l) (Y l) v)

/-- The certificate may select channels from different layers. Their
*joint* right inverse is required since each layer sees the same v.
No multiplication of single-layer probabilities is justified by reuse. -/
theorem checkRows_rank_sound {width : Fin L → Nat}
    (X : (l : Fin L) → DarkPouw.Mat (Fin p) m (width l))
    (W : (l : Fin L) → DarkPouw.Mat (Fin p) (width l) n)
    (Y : Fin L → DarkPouw.Mat (Fin p) m n)
    (layer : Fin r → Fin L) (token : Fin r → Fin m)
    (R : DarkPouw.Mat (Fin p) n r)
    (h : (show DarkPouw.Mat (Fin p) r n from
      fun i => (Y (layer i) - X (layer i) * W (layer i)) (token i)) * R = DarkPouw.matOne r)
    (q : Nat) :
    tupleCount p n q (allProbes (checkRows X W Y) q) * p ^ (r * q) ≤ p ^ (n * q) := by
  apply repeat_right_bound
  rw [← row_count_right_inverse _ R h]
  apply Nat.mul_le_mul_right
  apply vecCount_le_of_imp
  intro v hv
  apply (rowAccept_iff _ _).mpr
  intro i
  have hl := allFin_spec L _ hv (layer i)
  have ht := _root_.of_decide_eq_true (allFin_spec m _ hl (token i))
  change DarkPouw.matVec (Y (layer i) - X (layer i) * W (layer i)) v (token i) = 0
  rw [DarkPouw.matVec_sub, ht, DarkPouw.matVec_assoc, sub_self']

#assert_std_axioms agrees_eq row_count_surjective row_count_right_inverse row_rank_bound
  row_rank_exact row_rank_sound scalar_floor checkRows_rank_sound

end Rank

#assert_std_axioms dot_count row_bound row_sound probe_iff pair_count_exact pair_bound
  fixed_left_cancels reused_left_floor fixed_left_counterexample fixed_sum_counterexample
  rank_one_exact shared_sound rank_one_repeated check_eq_probe checkLayers_complete checkLayers_sound

end Hfhss.TrajectoryProbe
