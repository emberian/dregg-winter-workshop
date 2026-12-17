/-!
# Real-logarithm model and certified `log2` enclosures (`ConcreteSecurity/RealLog.lean`)

The lattice cost models of `ConcreteSecurity/LatticeModel.lean` are functions of real numbers
(`log2`, `2^x`, `π`, `e`). Lean core has no real numbers, so every statement is made over an arbitrary
linearly ordered field `K` carrying a `RealLog K` structure:

* `log2 : K → K`, additive on products of positives, strictly increasing on positives, `log2 2 = 1`;
* `exp2 : K → K`, positive, with `log2 (exp2 x) = x`;
* constants `pi`, `e` with 15-digit rational enclosures.

`(ℝ, Real.logb 2, (2 : ℝ) ^ ·, Real.pi, Real.exp 1)` satisfies these laws. No instance is constructed in
this repository: a theorem `∀ K (R : RealLog K), …` is a statement about every such structure, and the
concrete-security audit lists `RealLog` as a model assumption of every lattice bound.

What is proved here, from those laws alone:

1. `log2_lower` / `log2_upper`: `2^L ≤ a^M → L ≤ M · log2 a` and `a^M ≤ 2^U → M · log2 a ≤ U`.
2. `log2Lo`, `log2Hi`: a repeated-squaring algorithm on naturals with outward rounding, and
   `log2Lo_spec`, `log2Hi_spec`: `2^(log2Lo a) ≤ a^(2^40) ≤ 2^(log2Hi a)` for `a ≥ 1`. Hence
   `log2_nat_encl`: `log2Lo a ≤ 2^40 · log2 a ≤ log2Hi a` in `K`.
3. `Iv`: integer intervals at scale `2^40` with `Iv.Encl i x := i.lo ≤ 2^40 · x ≤ i.hi`, closed under
   the linear operations the lattice checkers use.
-/

namespace Hfhss.ConcreteSecurity

/-- `List.rec` by structural recursion. The compiler has no code for recursors; `listRec_eq_compiled`
    lets definitions written with `List.rec` (which the kernel reduces with fewer steps than a
    structurally recursive definition) compile, as `Nat.rec_eq_recCompiled` does for `Nat.rec`. -/
def listRecCompiled.{u, v} {α : Type v} {motive : List α → Sort u} (nil : motive [])
    (cons : (a : α) → (l : List α) → motive l → motive (a :: l)) : (l : List α) → motive l
  | [] => nil
  | a :: l => cons a l (listRecCompiled nil cons l)

@[csimp] theorem listRec_eq_compiled : @List.rec = @listRecCompiled :=
  funext fun _ => funext fun _ => funext fun _ => funext fun cons => funext fun l =>
    List.recOn l rfl (fun a l ih => congrArg (cons a l) ih)

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/-- The laws of `log2`, `2^x`, `π`, `e` that the lattice bounds use. -/
structure RealLog (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] where
  log2 : K → K
  exp2 : K → K
  log2_mul : ∀ x y : K, 0 < x → 0 < y → log2 (x * y) = log2 x + log2 y
  log2_lt : ∀ x y : K, 0 < x → x < y → log2 x < log2 y
  log2_two : log2 2 = 1
  exp2_pos : ∀ x : K, 0 < exp2 x
  log2_exp2 : ∀ x : K, log2 (exp2 x) = x
  pi : K
  e : K
  pi_gt : ((3141592653589793 : Nat) : K) < ((1000000000000000 : Nat) : K) * pi
  pi_lt : ((1000000000000000 : Nat) : K) * pi < ((3141592653589794 : Nat) : K)
  e_gt : ((2718281828459045 : Nat) : K) < ((1000000000000000 : Nat) : K) * e
  e_lt : ((1000000000000000 : Nat) : K) * e < ((2718281828459046 : Nat) : K)

/-! ## 1. Power certificates for `log2` -/

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem pow_pos' {x : K} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | n + 1 => by rw [Semiring.pow_succ]; exact OrderedRing.mul_pos (pow_pos' hx n) hx

theorem natCast_pos' {a : Nat} (ha : 0 < a) : (0 : K) < (a : K) :=
  OrderedRing.pos_natCast_of_pos a ha

theorem two_pos' : (0 : K) < 2 := by grind

namespace RealLog

variable (R : RealLog K)

theorem log2_mono (x y : K) (hx : 0 < x) (h : x ≤ y) : R.log2 x ≤ R.log2 y := by
  rcases LinearOrder.trichotomy x y with h' | h' | h'
  · exact Preorder.le_of_lt (R.log2_lt x y hx h')
  · rw [h']; exact Std.le_refl _
  · grind

theorem log2_one : R.log2 1 = 0 := by
  have h := R.log2_mul 1 1 OrderedRing.zero_lt_one OrderedRing.zero_lt_one
  rw [Semiring.mul_one] at h
  grind

theorem log2_pow {x : K} (hx : 0 < x) : ∀ n : Nat, R.log2 (x ^ n) = (n : K) * R.log2 x
  | 0 => by rw [Semiring.pow_zero, R.log2_one]; grind
  | n + 1 => by
    rw [Semiring.pow_succ, R.log2_mul _ _ (pow_pos' hx n) hx, log2_pow hx n, Semiring.natCast_succ]
    grind

theorem log2_two_pow (L : Nat) : R.log2 ((2 : K) ^ L) = (L : K) := by
  rw [R.log2_pow two_pos', R.log2_two]; grind

/-- `2^L ≤ a^M` certifies `L ≤ M · log2 a`. -/
theorem log2_lower {a M L : Nat} (ha : 0 < a) (h : 2 ^ L ≤ a ^ M) :
    (L : K) ≤ (M : K) * R.log2 (a : K) := by
  have hc : ((2 ^ L : Nat) : K) ≤ ((a ^ M : Nat) : K) := OrderedRing.natCast_le_natCast_of_le _ _ h
  rw [Semiring.natCast_pow, Semiring.natCast_pow] at hc
  have h2 : ((2 : Nat) : K) = 2 := by grind
  rw [h2] at hc
  have := R.log2_mono _ _ (pow_pos' two_pos' L) hc
  rwa [R.log2_two_pow, R.log2_pow (natCast_pos' ha)] at this

/-- `a^M ≤ 2^U` certifies `M · log2 a ≤ U`. -/
theorem log2_upper {a M U : Nat} (ha : 0 < a) (h : a ^ M ≤ 2 ^ U) :
    (M : K) * R.log2 (a : K) ≤ (U : K) := by
  have hc : ((a ^ M : Nat) : K) ≤ ((2 ^ U : Nat) : K) := OrderedRing.natCast_le_natCast_of_le _ _ h
  rw [Semiring.natCast_pow, Semiring.natCast_pow] at hc
  have h2 : ((2 : Nat) : K) = 2 := by grind
  rw [h2] at hc
  have := R.log2_mono _ _ (pow_pos' (natCast_pos' ha) M) hc
  rwa [R.log2_two_pow, R.log2_pow (natCast_pos' ha)] at this

end RealLog

end Field

/-! ## `Nat.log2` by halving the exponent

`Nat.log2` peels one bit per step, so the kernel spends one reduction step per bit of its argument
(the `rhoLo` arguments have thousands of bits). `log2Fast` tests `n >>> 2^j = 0` for
`j = k - 1, …, 0`: eight steps for `n < 2^256` (`k = 8`), twenty for `n < 2^(2^20)`, `Nat.log2`
above that. `log2Fast_eq` proves it
equals `Nat.log2`. The loop is a `Nat.rec` with `cond`, which the kernel reduces without the
`brecOn` and matcher layers of a structurally recursive definition. -/

/-- `acc + log2 n` for `n < 2^(2^k)` (`log2Halve_eq`). -/
def log2Halve (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun j ih n acc => cond (Nat.beq (n >>> 2 ^ j) 0) (ih n acc) (ih (n >>> 2 ^ j) (acc + 2 ^ j))) k

/-- `Nat.log2 n` (`log2Fast_eq`), in eight kernel steps for `n < 2^256`. -/
def log2Fast (n : Nat) : Nat :=
  cond (Nat.beq (n >>> 2 ^ 8) 0) (log2Halve 8 n 0)
    (cond (Nat.beq (n >>> 2 ^ 20) 0) (log2Halve 20 n 0) n.log2)

theorem lt_of_div_eq_zero {n M : Nat} (hM : 0 < M) (h : n / M = 0) : n < M := by
  have h1 := Nat.div_add_mod n M
  have h2 := Nat.mod_lt n hM
  rw [h, Nat.mul_zero, Nat.zero_add] at h1
  omega

theorem log2_eq_add_log2_div (e n : Nat) (h : n / 2 ^ e ≠ 0) : n.log2 = e + (n / 2 ^ e).log2 := by
  have hA : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hn : n ≠ 0 := by intro h0; rw [h0, Nat.zero_div] at h; exact h rfl
  generalize hq : n / 2 ^ e = q at h
  have hlo := Nat.log2_self_le h
  have hhi : q < 2 ^ (q.log2 + 1) := Nat.lt_log2_self
  rw [Nat.log2_eq_iff hn]
  constructor
  · rw [Nat.pow_add]
    calc 2 ^ e * 2 ^ q.log2 ≤ 2 ^ e * q := Nat.mul_le_mul_left _ hlo
      _ ≤ n := by rw [← hq]; exact Nat.mul_div_le n (2 ^ e)
  · have h1 := Nat.div_add_mod n (2 ^ e)
    have h2 := Nat.mod_lt n hA
    rw [hq] at h1
    have h3 : n < 2 ^ e * (q + 1) := by rw [Nat.mul_succ]; omega
    calc n < 2 ^ e * (q + 1) := h3
      _ ≤ 2 ^ e * 2 ^ (q.log2 + 1) := Nat.mul_le_mul_left _ hhi
      _ = 2 ^ (e + q.log2 + 1) := by rw [Nat.add_assoc, ← Nat.pow_add]

theorem log2Halve_eq : ∀ (k n acc : Nat), n < 2 ^ 2 ^ k → log2Halve k n acc = acc + n.log2
  | 0, n, acc, h => by
    have h2 : n < 2 := by simpa using h
    show acc = acc + n.log2
    rw [Nat.log2_def, ite_eq_right (by omega)]; rfl
  | j + 1, n, acc, h => by
    show cond (Nat.beq (n >>> 2 ^ j) 0) (log2Halve j n acc) (log2Halve j (n >>> 2 ^ j) (acc + 2 ^ j))
      = acc + n.log2
    have hM : 0 < 2 ^ 2 ^ j := Nat.pow_pos (by decide)
    have hsq : 2 ^ 2 ^ (j + 1) = 2 ^ 2 ^ j * 2 ^ 2 ^ j := by
      rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
    rw [hsq] at h
    rw [Nat.shiftRight_eq_div_pow]
    cases hb : Nat.beq (n / 2 ^ 2 ^ j) 0
    · have hz : n / 2 ^ 2 ^ j ≠ 0 := fun h0 => by rw [h0] at hb; exact absurd hb (by decide)
      rw [Bool.cond_false, log2Halve_eq j _ _ ((Nat.div_lt_iff_lt_mul hM).mpr h),
        log2_eq_add_log2_div (2 ^ j) n hz, Nat.add_assoc]
    · rw [Bool.cond_true, log2Halve_eq j n acc (lt_of_div_eq_zero hM (Nat.eq_of_beq_eq_true hb))]

theorem log2Halve_eq_of_shift {k n : Nat} (h : Nat.beq (n >>> 2 ^ k) 0 = true) :
    log2Halve k n 0 = n.log2 := by
  rw [Nat.shiftRight_eq_div_pow] at h
  rw [log2Halve_eq k n 0 (lt_of_div_eq_zero (Nat.two_pow_pos _) (Nat.eq_of_beq_eq_true h)), Nat.zero_add]

theorem log2Fast_eq (n : Nat) : log2Fast n = n.log2 := by
  unfold log2Fast
  cases hb : Nat.beq (n >>> 2 ^ 8) 0
  · rw [Bool.cond_false]
    cases hb' : Nat.beq (n >>> 2 ^ 20) 0
    · rfl
    · rw [Bool.cond_true, log2Halve_eq_of_shift hb']
  · rw [Bool.cond_true, log2Halve_eq_of_shift hb]

/-! ## 2. Repeated squaring with outward rounding

State `(m, e)`: mantissa `m` at scale `2^p` and binary exponent `e`. The lower track maintains
`m · 2^e ≤ X · 2^p`, the upper track `X · 2^p ≤ m · 2^e`, where `X` is squared at every step. -/

namespace Log2Cert

theorem sq_lo {m a X b t : Nat} (hb : 0 < b) (h : m * a ≤ X * b) (ht : t * b ≤ m * m) :
    t * (a * a) ≤ X * X * b := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc t * (a * a) * b = (t * b) * (a * a) := by ac_rfl
    _ ≤ (m * m) * (a * a) := Nat.mul_le_mul_right _ ht
    _ = (m * a) * (m * a) := by ac_rfl
    _ ≤ (X * b) * (X * b) := Nat.mul_le_mul h h
    _ = X * X * b * b := by ac_rfl

theorem sq_hi {m a X b t : Nat} (hb : 0 < b) (h : X * b ≤ m * a) (ht : m * m ≤ t * b) :
    X * X * b ≤ t * (a * a) := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc X * X * b * b = (X * b) * (X * b) := by ac_rfl
    _ ≤ (m * a) * (m * a) := Nat.mul_le_mul h h
    _ = (m * m) * (a * a) := by ac_rfl
    _ ≤ (t * b) * (a * a) := Nat.mul_le_mul_right _ ht
    _ = t * (a * a) * b := by ac_rfl

/-- `⌈x / y⌉`. -/
def cdiv (x y : Nat) : Nat := (x + (y - 1)) / y

theorem le_cdiv_mul (x : Nat) {y : Nat} (hy : 0 < y) : x ≤ cdiv x y * y := by
  unfold cdiv
  have h1 := Nat.div_add_mod (x + (y - 1)) y
  have h2 := Nat.mod_lt (x + (y - 1)) hy
  have h3 : (x + (y - 1)) / y * y = y * ((x + (y - 1)) / y) := Nat.mul_comm _ _
  omega

def stepLo (p : Nat) (s : Nat × Nat) : Nat × Nat :=
  let t := (s.1 * s.1) / 2 ^ p
  if 2 ^ (p + 1) ≤ t then (t / 2, 2 * s.2 + 1) else (t, 2 * s.2)

def stepHi (p : Nat) (s : Nat × Nat) : Nat × Nat :=
  let t := cdiv (s.1 * s.1) (2 ^ p)
  if 2 ^ (p + 1) < t then (cdiv t 2, 2 * s.2 + 1) else (t, 2 * s.2)

def LoInv (p X : Nat) (s : Nat × Nat) : Prop := s.1 * 2 ^ s.2 ≤ X * 2 ^ p
def HiInv (p X : Nat) (s : Nat × Nat) : Prop := X * 2 ^ p ≤ s.1 * 2 ^ s.2

theorem two_pow_double (e : Nat) : 2 ^ (2 * e) = 2 ^ e * 2 ^ e := by
  rw [Nat.two_mul, Nat.pow_add]

theorem stepLo_inv {p X : Nat} {s : Nat × Nat} (h : LoInv p X s) : LoInv p (X * X) (stepLo p s) := by
  have hb : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have ht : (s.1 * s.1) / 2 ^ p * 2 ^ p ≤ s.1 * s.1 := Nat.div_mul_le_self _ _
  have key := sq_lo hb h ht
  unfold stepLo LoInv
  simp only
  split
  · show (s.1 * s.1) / 2 ^ p / 2 * 2 ^ (2 * s.2 + 1) ≤ X * X * 2 ^ p
    rw [Nat.pow_succ, two_pow_double]
    have h2 : (s.1 * s.1) / 2 ^ p / 2 * 2 ≤ (s.1 * s.1) / 2 ^ p := Nat.div_mul_le_self _ _
    calc (s.1 * s.1) / 2 ^ p / 2 * (2 ^ s.2 * 2 ^ s.2 * 2)
        = ((s.1 * s.1) / 2 ^ p / 2 * 2) * (2 ^ s.2 * 2 ^ s.2) := by ac_rfl
      _ ≤ (s.1 * s.1) / 2 ^ p * (2 ^ s.2 * 2 ^ s.2) := Nat.mul_le_mul_right _ h2
      _ ≤ X * X * 2 ^ p := key
  · show (s.1 * s.1) / 2 ^ p * 2 ^ (2 * s.2) ≤ X * X * 2 ^ p
    rw [two_pow_double]; exact key

theorem stepHi_inv {p X : Nat} {s : Nat × Nat} (h : HiInv p X s) : HiInv p (X * X) (stepHi p s) := by
  have hb : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have ht : s.1 * s.1 ≤ cdiv (s.1 * s.1) (2 ^ p) * 2 ^ p := le_cdiv_mul _ hb
  have key := sq_hi hb h ht
  unfold stepHi HiInv
  simp only
  split
  · show X * X * 2 ^ p ≤ cdiv (cdiv (s.1 * s.1) (2 ^ p)) 2 * 2 ^ (2 * s.2 + 1)
    rw [Nat.pow_succ, two_pow_double]
    have h2 : cdiv (s.1 * s.1) (2 ^ p) ≤ cdiv (cdiv (s.1 * s.1) (2 ^ p)) 2 * 2 := le_cdiv_mul _ (by decide)
    calc X * X * 2 ^ p ≤ cdiv (s.1 * s.1) (2 ^ p) * (2 ^ s.2 * 2 ^ s.2) := key
      _ ≤ (cdiv (cdiv (s.1 * s.1) (2 ^ p)) 2 * 2) * (2 ^ s.2 * 2 ^ s.2) := Nat.mul_le_mul_right _ h2
      _ = cdiv (cdiv (s.1 * s.1) (2 ^ p)) 2 * (2 ^ s.2 * 2 ^ s.2 * 2) := by ac_rfl
  · show X * X * 2 ^ p ≤ cdiv (s.1 * s.1) (2 ^ p) * 2 ^ (2 * s.2)
    rw [two_pow_double]; exact key

def iter (f : Nat × Nat → Nat × Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | k + 1, s => iter f k (f s)

theorem pow_two_pow_succ (X k : Nat) : X ^ 2 ^ (k + 1) = (X * X) ^ 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul, Nat.pow_two]

theorem iterLo_inv {p : Nat} : ∀ (k X : Nat) (s : Nat × Nat), LoInv p X s →
    LoInv p (X ^ 2 ^ k) (iter (stepLo p) k s)
  | 0, X, s, h => by simpa [iter] using h
  | k + 1, X, s, h => by
    rw [pow_two_pow_succ]; exact iterLo_inv k (X * X) _ (stepLo_inv h)

theorem iterHi_inv {p : Nat} : ∀ (k X : Nat) (s : Nat × Nat), HiInv p X s →
    HiInv p (X ^ 2 ^ k) (iter (stepHi p) k s)
  | 0, X, s, h => by simpa [iter] using h
  | k + 1, X, s, h => by
    rw [pow_two_pow_succ]; exact iterHi_inv k (X * X) _ (stepHi_inv h)

/-- Lower bound for `2^k · log2 a` at mantissa precision `p`. -/
def lo (k p a : Nat) : Nat :=
  let s := iter (stepLo p) k ((a * 2 ^ p) / 2 ^ log2Fast a, log2Fast a)
  if 2 ^ p ≤ s.1 then s.2 else 0

/-- Upper bound for `2^k · log2 a` at mantissa precision `p`. -/
def hi (k p a : Nat) : Nat :=
  let s := iter (stepHi p) k (cdiv (a * 2 ^ p) (2 ^ log2Fast a), log2Fast a)
  if s.1 ≤ 2 ^ (p + 1) then s.2 + 1 else s.2 + s.1

theorem lo_spec (k p : Nat) {a : Nat} (ha : 0 < a) : 2 ^ lo k p a ≤ a ^ 2 ^ k := by
  have h0 : LoInv p a ((a * 2 ^ p) / 2 ^ log2Fast a, log2Fast a) := Nat.div_mul_le_self _ _
  have h := iterLo_inv k a _ h0
  unfold lo
  simp only
  split
  · rename_i hm
    unfold LoInv at h
    have hb : 0 < 2 ^ p := Nat.pow_pos (by decide)
    apply Nat.le_of_mul_le_mul_left _ hb
    calc 2 ^ p * 2 ^ _ ≤ _ * 2 ^ _ := Nat.mul_le_mul_right _ hm
      _ ≤ a ^ 2 ^ k * 2 ^ p := h
      _ = 2 ^ p * a ^ 2 ^ k := Nat.mul_comm _ _
  · exact Nat.pow_pos ha

theorem hi_spec (k p : Nat) {a : Nat} : a ^ 2 ^ k ≤ 2 ^ hi k p a := by
  have h0 : HiInv p a (cdiv (a * 2 ^ p) (2 ^ log2Fast a), log2Fast a) := le_cdiv_mul _ (Nat.pow_pos (by decide))
  have h := iterHi_inv k a _ h0
  unfold hi
  simp only
  unfold HiInv at h
  have hb : 0 < 2 ^ p := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hb
  split
  · rename_i hm
    calc a ^ 2 ^ k * 2 ^ p ≤ _ * 2 ^ _ := h
      _ ≤ 2 ^ (p + 1) * 2 ^ _ := Nat.mul_le_mul_right _ hm
      _ = 2 ^ (_ + 1) * 2 ^ p := by rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  · calc a ^ 2 ^ k * 2 ^ p ≤ _ * 2 ^ _ := h
      _ ≤ 2 ^ _ * 2 ^ _ := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ ≤ 2 ^ (_ + _) * 2 ^ p := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ _)]; exact Nat.le_mul_of_pos_right _ hb

end Log2Cert

/-- Fixed-point scale exponent: enclosures are of `2^40 · x`. -/
def scaleBits : Nat := 40

/-- Fixed-point scale `2^40`. -/
def scale : Nat := 2 ^ scaleBits

/-- Mantissa precision of the squaring loop. -/
def mantBits : Nat := 100

/-- `log2Lo a ≤ 2^40 · log2 a`. -/
def log2Lo (a : Nat) : Nat := Log2Cert.lo scaleBits mantBits a

/-- `2^40 · log2 a ≤ log2Hi a`. -/
def log2Hi (a : Nat) : Nat := Log2Cert.hi scaleBits mantBits a

theorem log2Lo_spec {a : Nat} (ha : 0 < a) : 2 ^ log2Lo a ≤ a ^ scale := Log2Cert.lo_spec _ _ ha

theorem log2Hi_spec (a : Nat) : a ^ scale ≤ 2 ^ log2Hi a := Log2Cert.hi_spec _ _

/-! ## 3. Intervals at scale `2^40` -/

/-- An integer interval `[lo, hi]` enclosing `2^40 · x`. -/
structure Iv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace Iv

def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
def sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
/-- Multiplication by a natural number. -/
def smul (c : Nat) (a : Iv) : Iv := ⟨c * a.lo, c * a.hi⟩
/-- The integer constant `c`. -/
def const (c : Int) : Iv := ⟨c * scale, c * scale⟩
/-- `log2 a` for a natural `a ≥ 1`. -/
def log2 (a : Nat) : Iv := ⟨log2Lo a, log2Hi a⟩

end Iv

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- `i` encloses `2^40 · x`. -/
def Iv.Encl (i : Iv) (x : K) : Prop := (i.lo : K) ≤ (scale : K) * x ∧ (scale : K) * x ≤ (i.hi : K)

namespace Iv.Encl

theorem add {a b : Iv} {x y : K} (ha : a.Encl x) (hb : b.Encl y) : (a.add b).Encl (x + y) := by
  unfold Iv.Encl Iv.add at *
  simp only [Ring.intCast_add]
  grind

theorem neg {a : Iv} {x : K} (ha : a.Encl x) : a.neg.Encl (-x) := by
  unfold Iv.Encl Iv.neg at *
  simp only [Ring.intCast_neg]
  grind

theorem sub {a b : Iv} {x y : K} (ha : a.Encl x) (hb : b.Encl y) : (a.sub b).Encl (x - y) := by
  unfold Iv.Encl Iv.sub at *
  simp only [Ring.intCast_sub]
  grind

theorem smul (c : Nat) {a : Iv} {x : K} (ha : a.Encl x) : (a.smul c).Encl ((c : K) * x) := by
  unfold Iv.Encl Iv.smul at *
  simp only [Ring.intCast_mul, Ring.intCast_natCast]
  have hc : (0 : K) ≤ (c : K) := OrderedRing.natCast_nonneg
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left ha.1 hc
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left ha.2 hc
  constructor <;> grind

theorem const (c : Int) : (Iv.const c).Encl ((c : K)) := by
  unfold Iv.Encl Iv.const
  simp only [Ring.intCast_mul, Ring.intCast_natCast]
  constructor <;> grind

theorem log2 (R : RealLog K) {a : Nat} (ha : 0 < a) : (Iv.log2 a).Encl (R.log2 (a : K)) := by
  unfold Iv.Encl Iv.log2
  simp only [Ring.intCast_natCast]
  exact ⟨R.log2_lower ha (log2Lo_spec ha), R.log2_upper ha (log2Hi_spec a)⟩

end Iv.Encl

end Field

/-! ## 4. A certified lower bound for `2^y`

`expTab` lists pairs `(c, w)` with `c / 2^60 ≤ 2^(w / 2^40)`, `w = 2^39, 2^38, …`. The chain condition
`c_{i+1}² ≤ c_i · 2^60` (checked by evaluation) proves each entry from the previous one. -/

def expBits : Nat := 60

def expTab : List (Nat × Nat) :=
  [(1630477228166597776, 549755813888),
   (1371062456318104877, 274877906944),
   (1257269815929830108, 137438953472),
   (1203965700457697122, 68719476736),
   (1178167198179750970, 34359738368),
   (1165475996665667821, 17179869184),
   (1159181754367685996, 8589934592),
   (1156047391917129429, 4294967296),
   (1154483390303177193, 2147483648),
   (1153702183144312516, 1073741824),
   (1153311777820267001, 536870912),
   (1153116624702523243, 268435456),
   (1153019060527275926, 134217728),
   (1152970281535252808, 67108864),
   (1152945892813103187, 33554432),
   (1152933698645489087, 16777216),
   (1152927601610046618, 8388608),
   (1152924553104416454, 4194304),
   (1152923028854624130, 2097152),
   (1152922266730483657, 1048576),
   (1152921885668602342, 524288),
   (1152921695137708915, 262144),
   (1152921599872274009, 131072),
   (1152921552239559508, 65536)]

/-- Chain condition: each mantissa squares below its predecessor and each weight halves. -/
def expChainOK : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | pc, pw, (c, w) :: rest =>
    (c * c ≤ pc * 2 ^ expBits) && (2 ^ expBits ≤ c) && (2 * w == pw) && expChainOK c w rest

theorem expTab_ok : expChainOK (2 * 2 ^ expBits) scale expTab = true := by decide +kernel

/-- Greedy product: consume table weights from the remainder `r`, multiplying the mantissa `M`.
    Written with `List.rec` and `cond` (`expMul_cons`), which the kernel reduces in a third of the
    steps of the structurally recursive form. -/
def expMul (t : List (Nat × Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat) (fun r M => (r, M))
    (fun cw _ ih r M => cond (Nat.ble cw.2 r) (ih (r - cw.2) (M * cw.1 / 2 ^ expBits)) (ih r M)) t

theorem expMul_cons (c w : Nat) (rest : List (Nat × Nat)) (r M : Nat) :
    expMul ((c, w) :: rest) r M
      = cond (Nat.ble w r) (expMul rest (r - w) (M * c / 2 ^ expBits)) (expMul rest r M) := rfl

/-- Mantissa at scale `2^60` with `mant / 2^60 ≤ 2^(f / 2^40)`. -/
def expMant (f : Nat) : Nat := (expMul expTab f (2 ^ expBits)).2

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

namespace RealLog

variable (R : RealLog K)

/-- Every table entry satisfies `2^40 · (log2 c - 60) ≤ w`. -/
def TabOK (t : List (Nat × Nat)) : Prop :=
  ∀ cw ∈ t, 2 ^ expBits ≤ cw.1 ∧ (scale : K) * (R.log2 (cw.1 : K) - (expBits : K)) ≤ (cw.2 : K)

theorem log2_natMul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    R.log2 ((a * b : Nat) : K) = R.log2 (a : K) + R.log2 (b : K) := by
  rw [Semiring.natCast_mul]; exact R.log2_mul _ _ (natCast_pos' ha) (natCast_pos' hb)

theorem log2_two_pow_nat (L : Nat) : R.log2 ((2 ^ L : Nat) : K) = (L : K) := by
  rw [Semiring.natCast_pow]
  have h2 : ((2 : Nat) : K) = 2 := by grind
  rw [h2]; exact R.log2_two_pow L

theorem log2_natCast_mono {a b : Nat} (ha : 0 < a) (h : a ≤ b) : R.log2 (a : K) ≤ R.log2 (b : K) :=
  R.log2_mono _ _ (natCast_pos' ha) (OrderedRing.natCast_le_natCast_of_le _ _ h)

theorem tabOK_of_chain : ∀ (t : List (Nat × Nat)) (pc pw : Nat), 0 < pc →
    (scale : K) * (R.log2 (pc : K) - (expBits : K)) ≤ (pw : K) →
    expChainOK pc pw t = true → R.TabOK t
  | [], _, _, _, _, _ => by intro cw h; cases h
  | (c, w) :: rest, pc, pw, hpc, hp, h => by
    simp only [expChainOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hsq, hge⟩, hw⟩, hrest⟩ := h
    have hcpos : 0 < c := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hge
    have hlog : R.log2 (c : K) + R.log2 (c : K) ≤ R.log2 (pc : K) + (expBits : K) := by
      have := R.log2_natCast_mono (Nat.mul_pos hcpos hcpos) hsq
      rwa [R.log2_natMul hcpos hcpos, R.log2_natMul hpc (Nat.pow_pos (by decide)), R.log2_two_pow_nat] at this
    have hwK : (pw : K) = 2 * (w : K) := by rw [← hw, Semiring.natCast_mul]; grind
    have hsc : (0 : K) ≤ (scale : K) := OrderedRing.natCast_nonneg
    have hc : (scale : K) * (R.log2 (c : K) - (expBits : K)) ≤ (w : K) := by
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hlog hsc
      grind
    intro cw hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hge, hc⟩
    · exact tabOK_of_chain rest c w hcpos hc hrest cw hmem

theorem expTab_tabOK : R.TabOK expTab := by
  refine R.tabOK_of_chain expTab (2 * 2 ^ expBits) scale (by decide) ?_ expTab_ok
  rw [R.log2_natMul (by decide) (Nat.pow_pos (by decide)), R.log2_two_pow_nat]
  have h2 : R.log2 ((2 : Nat) : K) = 1 := by
    have : ((2 : Nat) : K) = 2 := by grind
    rw [this]; exact R.log2_two
  rw [h2]
  have hsc : (0 : K) ≤ (scale : K) := OrderedRing.natCast_nonneg
  grind

theorem expMul_inv : ∀ (t : List (Nat × Nat)) (r M : Nat), R.TabOK t → 2 ^ expBits ≤ M →
    2 ^ expBits ≤ (expMul t r M).2 ∧
    (scale : K) * R.log2 (((expMul t r M).2 : Nat) : K) + ((expMul t r M).1 : K)
      ≤ (scale : K) * R.log2 (M : K) + (r : K)
  | [], r, M, _, hM => ⟨hM, Std.le_refl _⟩
  | (c, w) :: rest, r, M, ht, hM => by
    have hrest : R.TabOK rest := fun cw h => ht cw (List.mem_cons_of_mem _ h)
    obtain ⟨hc, hcw⟩ := ht (c, w) (List.mem_cons_self ..)
    simp only at hc hcw
    rw [expMul_cons]
    cases hble : Nat.ble w r
    · exact expMul_inv rest r M hrest hM
    · have hwr : w ≤ r := Nat.le_of_ble_eq_true hble
      rw [Bool.cond_true]
      have hb : 0 < 2 ^ expBits := Nat.pow_pos (by decide)
      have hM' : 2 ^ expBits ≤ M * c / 2 ^ expBits := by
        rw [Nat.le_div_iff_mul_le hb]; exact Nat.mul_le_mul hM hc
      have hMpos : 0 < M := Nat.lt_of_lt_of_le hb hM
      have hcpos : 0 < c := Nat.lt_of_lt_of_le hb hc
      obtain ⟨h1, h2⟩ := expMul_inv rest (r - w) (M * c / 2 ^ expBits) hrest hM'
      refine ⟨h1, ?_⟩
      have hfl : M * c / 2 ^ expBits * 2 ^ expBits ≤ M * c := Nat.div_mul_le_self _ _
      have hlog := R.log2_natCast_mono (Nat.mul_pos (Nat.lt_of_lt_of_le hb hM') hb) hfl
      rw [R.log2_natMul (Nat.lt_of_lt_of_le hb hM') hb, R.log2_natMul hMpos hcpos, R.log2_two_pow_nat] at hlog
      have hsc : (0 : K) ≤ (scale : K) := OrderedRing.natCast_nonneg
      have hlog' := OrderedRing.mul_le_mul_of_nonneg_left hlog hsc
      have hrw : ((r - w : Nat) : K) = (r : K) - (w : K) := by
        have : ((r - w + w : Nat) : K) = (r : K) := by rw [Nat.sub_add_cancel hwr]
        rw [Semiring.natCast_add] at this; grind
      rw [hrw] at h2
      grind

/-- `expMant f / 2^60 ≤ 2^(f / 2^40)`, in logarithmic form. -/
theorem expMant_spec (f : Nat) :
    2 ^ expBits ≤ expMant f ∧
    (scale : K) * (R.log2 ((expMant f : Nat) : K) - (expBits : K)) ≤ (f : K) := by
  obtain ⟨h1, h2⟩ := R.expMul_inv expTab f (2 ^ expBits) R.expTab_tabOK (Nat.le_refl _)
  refine ⟨h1, ?_⟩
  rw [R.log2_two_pow_nat] at h2
  have hr : (0 : K) ≤ (((expMul expTab f (2 ^ expBits)).1 : Nat) : K) := OrderedRing.natCast_nonneg
  unfold expMant
  grind

/-- `x ≤ exp2 y` follows from `log2 x ≤ y`. -/
theorem le_exp2_of_log2_le {x y : K} (h : R.log2 x ≤ y) : x ≤ R.exp2 y := by
  rcases LinearOrder.trichotomy x (R.exp2 y) with h' | h' | h'
  · exact Preorder.le_of_lt h'
  · rw [h']; exact Std.le_refl _
  · have := R.log2_lt _ _ (R.exp2_pos y) h'
    rw [R.log2_exp2] at this
    grind

end RealLog

end Field

end Hfhss.ConcreteSecurity
