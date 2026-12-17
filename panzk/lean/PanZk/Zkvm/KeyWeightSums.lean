import PanZk.Zkvm.KeyWeight
import Dsig.Tactics.StdAxioms

/-! # The kernels of `KeyWeight` are their plain sums

`KeyWeight.shifted`, `rangeSum` and `strided` compute their sums by a digit
recursion: one pass over the coordinates from the low bit, carrying the
carry of the shifted index and whether the prefix read so far is at least
the range's start and below its end. Here each is proved equal to the sum
it stands for, over every commutative ring of characteristic two:

* `shifted_eq`: `shifted r ρ a b n = Σ_{t < n} eq(r, a + t) · eq(ρ, b + t)`
  when `r` and `ρ` have one length `ℓ` and `a + n ≤ 2^ℓ`;
* `rangeSum_eq`: `rangeSum r a n = Σ_{t < n} eq(r, a + t)` when
  `a + n ≤ 2^ℓ`;
* `strided_eq`: `strided τ ρ a s n = Σ_{t < n} eq(τ, t) · eq(ρ, a + t · 2^s)`
  when the `n` instances fit `τ` and every addressed word lies in `ρ`'s cube.

`eq(xs, i)` is `KeyWeight.eqIdx`: bit `u` of `i` against `xs[u]`, reading
the low `xs.length` bits of `i`.

The proofs read each recursion from its end: `sVal` (and `rVal`) is the sum
that the remaining coordinates contribute from one automaton state, and one
step of the recursion is one bit of that sum (`sVal_cons`). -/

namespace PanZk.Zkvm.KeyWeightSums

open PanZk.Zkvm.KeyWeight

set_option autoImplicit false

variable {R : Type} [Lean.Grind.CommRing R]

/-! ## Sums over lists -/

section sums

variable {α β : Type}

@[simp] theorem sumMap_nil (f : α → R) : sumMap [] f = 0 := rfl

@[simp] theorem sumMap_cons (a : α) (xs : List α) (f : α → R) :
    sumMap (a :: xs) f = f a + sumMap xs f := rfl

theorem sumMap_append (xs ys : List α) (f : α → R) :
    sumMap (xs ++ ys) f = sumMap xs f + sumMap ys f := by
  induction xs with
  | nil => simp only [List.nil_append, sumMap_nil]; grind
  | cons a xs ih => simp only [List.cons_append, sumMap_cons, ih]; grind

theorem sumMap_map (xs : List α) (g : α → β) (f : β → R) :
    sumMap (xs.map g) f = sumMap xs (fun a => f (g a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, sumMap_cons, ih]

theorem sumMap_add (xs : List α) (f g : α → R) :
    sumMap xs (fun a => f a + g a) = sumMap xs f + sumMap xs g := by
  induction xs with
  | nil => simp only [sumMap_nil]; grind
  | cons a xs ih => simp only [sumMap_cons, ih]; grind

theorem mul_sumMap (c : R) (xs : List α) (f : α → R) :
    c * sumMap xs f = sumMap xs (fun a => c * f a) := by
  induction xs with
  | nil => simp only [sumMap_nil]; grind
  | cons a xs ih => simp only [sumMap_cons, ← ih]; grind

theorem sumMap_mul (xs : List α) (f : α → R) (c : R) :
    sumMap xs f * c = sumMap xs (fun a => f a * c) := by
  induction xs with
  | nil => simp only [sumMap_nil]; grind
  | cons a xs ih => simp only [sumMap_cons, ← ih]; grind

theorem sumMap_congr {xs : List α} {f g : α → R} (h : ∀ a ∈ xs, f a = g a) :
    sumMap xs f = sumMap xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumMap_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sumMap_zero (xs : List α) : sumMap xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumMap_cons, ih]; grind

theorem sumMap_comm (xs : List α) (ys : List β) (f : α → β → R) :
    sumMap xs (fun a => sumMap ys (f a)) = sumMap ys (fun b => sumMap xs (fun a => f a b)) := by
  induction xs with
  | nil => simp only [sumMap_nil, sumMap_zero]
  | cons a xs ih => simp only [sumMap_cons, ih, sumMap_add]

theorem sumMap_bool (f : Bool → R) : sumMap [false, true] f = f false + f true := by
  simp only [sumMap_cons, sumMap_nil]; grind

/-- `Σ_{s < n} [g = s] f s` is `f g` when `g < n`. -/
theorem sumMap_range_ite (n g : Nat) (f : Nat → R) (hg : g < n) :
    sumMap (List.range n) (fun s => if g = s then f s else 0) = f g := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, sumMap_append]
    simp only [sumMap_cons, sumMap_nil]
    by_cases h : g = n
    · subst h
      rw [sumMap_congr (g := fun _ => 0) (fun s hs => by
        have : s < g := List.mem_range.1 hs
        rw [ite_eq_right (by omega)]), sumMap_zero]
      grind
    · rw [ih (by omega), ite_eq_right h]; grind

theorem sumMap_range_ite' (n g : Nat) (f : Nat → R) (hg : g < n) :
    sumMap (List.range n) (fun s => if s = g then f s else 0) = f g := by
  rw [← sumMap_range_ite n g f hg]
  apply sumMap_congr
  intro s _
  by_cases h : s = g
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The even and odd halves of a range of `2 m`. -/
theorem sumMap_range_two_mul (m : Nat) (F : Nat → R) :
    sumMap (List.range (2 * m)) F =
      sumMap (List.range m) (fun y => sumMap [false, true] fun xb => F (2 * y + xb.toNat)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.range_succ, sumMap_append, sumMap_append, sumMap_append, ih]
    simp only [sumMap_cons, sumMap_nil, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    grind

/-- A window `[lo, lo + cnt)` of a range of `n ≥ lo + cnt`. -/
theorem sumMap_range_window (n lo cnt : Nat) (h : lo + cnt ≤ n) (F : Nat → R) :
    sumMap (List.range n) (fun y => if lo ≤ y ∧ y < lo + cnt then F y else 0) =
      sumMap (List.range cnt) (fun t => F (lo + t)) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, n = lo + cnt + rest := ⟨n - (lo + cnt), by omega⟩
  rw [List.range_add, List.range_add, sumMap_append, sumMap_append, sumMap_map, sumMap_map]
  rw [sumMap_congr (xs := List.range lo) (g := fun _ => 0) (fun y hy => by
      have := List.mem_range.1 hy; rw [ite_eq_right (by omega)]),
    sumMap_congr (xs := List.range rest) (g := fun _ => 0) (fun y _ => by rw [ite_eq_right (by omega)]),
    sumMap_congr (xs := List.range cnt) (g := fun t => F (lo + t)) (fun y hy => by
      have := List.mem_range.1 hy; rw [ite_eq_left (by omega)]),
    sumMap_zero, sumMap_zero]
  grind

theorem at8_map_range (n t : Nat) (f : Nat → R) (ht : t < n) :
    at8 ((List.range n).map f) t = f t := by
  unfold at8
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rfl

end sums

/-! ## Equality weights -/

section eq

variable [Lean.Grind.IsCharP R 2]

omit [Lean.Grind.IsCharP R 2] in
theorem eqIdx_cons (x : R) (xs : List R) (i : Nat) :
    eqIdx (x :: xs) i = eqBit x (i % 2 == 1) * eqIdx xs (i / 2) := rfl

omit [Lean.Grind.IsCharP R 2] in
theorem eqIdx_cons_bit (x : R) (xs : List R) (y : Nat) (xb : Bool) :
    eqIdx (x :: xs) (2 * y + xb.toNat) = eqBit x xb * eqIdx xs y := by
  rw [eqIdx_cons]
  cases xb <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
    rw [show (2 * y + _) / 2 = y by omega] <;> simp

omit [Lean.Grind.IsCharP R 2] in
/-- `eq(xs, i)` reads the low `xs.length` bits of `i`. -/
theorem eqIdx_mod (xs : List R) (i : Nat) : eqIdx xs i = eqIdx xs (i % 2 ^ xs.length) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [eqIdx_cons, eqIdx_cons, List.length_cons, Nat.pow_succ', Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ih (i / 2), ← ih]

omit [Lean.Grind.IsCharP R 2] in
theorem eqIdx_congr (xs : List R) {i j : Nat} (h : i % 2 ^ xs.length = j % 2 ^ xs.length) :
    eqIdx xs i = eqIdx xs j := by
  rw [eqIdx_mod, h, ← eqIdx_mod]

omit [Lean.Grind.IsCharP R 2] in
theorem eqIdx_append (xs ys : List R) (i : Nat) :
    eqIdx (xs ++ ys) i = eqIdx xs i * eqIdx ys (i / 2 ^ xs.length) := by
  induction xs generalizing i with
  | nil => simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.div_one]; show _ = 1 * _; grind
  | cons x xs ih =>
    rw [List.cons_append, eqIdx_cons, eqIdx_cons, ih, List.length_cons, Nat.pow_succ',
      Nat.div_div_eq_div_mul]
    grind

theorem eqIdx_replicate_zero (m : Nat) : eqIdx (List.replicate m (0 : R)) 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, eqIdx_cons, Nat.zero_div, ih]
    simp only [Nat.zero_mod, eqBit]; grind

theorem eqIdx_padTo (n : Nat) (xs : List R) {i : Nat} (hi : i < 2 ^ xs.length) :
    eqIdx (padTo n xs) i = eqIdx xs i := by
  unfold padTo
  rw [eqIdx_append, Nat.div_eq_of_lt hi, eqIdx_replicate_zero]
  grind

omit [Lean.Grind.IsCharP R 2] in
theorem length_padTo (n : Nat) (xs : List R) : (padTo n xs).length = max n xs.length := by
  unfold padTo; simp only [List.length_append, List.length_replicate]; omega

/-- The weights of the cube sum to one. -/
theorem sum_eqIdx (r : List R) : sumMap (List.range (2 ^ r.length)) (eqIdx r) = 1 := by
  induction r with
  | nil => show eqIdx ([] : List R) 0 + 0 = 1; show (1 : R) + 0 = 1; grind
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ', sumMap_range_two_mul]
    rw [sumMap_congr (g := fun y => eqIdx xs y) (fun y _ => by
      rw [sumMap_bool, eqIdx_cons_bit, eqIdx_cons_bit]; simp only [eqBit]; grind), ih]

/-- `Σ_{t < 2^ℓ} eq(r, t) eq(ρ, t) = Π (1 + r_u + ρ_u)`. -/
theorem sum_eqIdx_pair (r rho : List R) (h : rho.length = r.length) :
    sumMap (List.range (2 ^ r.length)) (fun t => eqIdx r t * eqIdx rho t) = eqPair r rho := by
  induction r generalizing rho with
  | nil =>
    cases rho with
    | nil => show eqIdx ([] : List R) 0 * eqIdx ([] : List R) 0 + 0 = 1; show (1 : R) * 1 + 0 = 1; grind
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases rho with
    | nil => simp at h
    | cons z zs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.length_cons, Nat.pow_succ', sumMap_range_two_mul]
      rw [sumMap_congr (g := fun y => (1 + x + z) * (eqIdx xs y * eqIdx zs y)) (fun y _ => by
        rw [sumMap_bool, eqIdx_cons_bit, eqIdx_cons_bit, eqIdx_cons_bit, eqIdx_cons_bit]
        simp only [eqBit]; grind), ← mul_sumMap, ih zs h]
      rfl

end eq

/-! ## `shifted` -/

section shifted

variable [Lean.Grind.IsCharP R 2]

/-- The sum the coordinates `rs` and `hs` (bits `u, u + 1, …`) contribute
    from the state of `shiftedStep` with carry `c` into the shifted index,
    `g` (the bits below `u` are at least `lo`'s) and `lt` (below `hi`'s). -/
def sVal (δ lo hi : Nat) (full : Bool) (u : Nat) (rs hs : List R) (c : Nat) (g lt : Bool) : R :=
  sumMap (List.range (2 ^ rs.length)) fun y =>
    if (lo / 2 ^ u % 2 ^ rs.length < y ∨ (lo / 2 ^ u % 2 ^ rs.length = y ∧ g = true)) ∧
        ((full = true ∧ (lt = true ∨ 0 < rs.length)) ∨
          (full = false ∧ (y < hi / 2 ^ u % 2 ^ rs.length ∨
            (y = hi / 2 ^ u % 2 ^ rs.length ∧ lt = true))))
    then eqIdx rs y * eqIdx hs (y + δ / 2 ^ u + c) else 0

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem ge_step (xb g : Bool) (a L y : Nat) (ha : a < 2) :
    (a + 2 * L < 2 * y + xb.toNat ∨ (a + 2 * L = 2 * y + xb.toNat ∧ g = true)) ↔
      (L < y ∨ (L = y ∧
        (if (xb && !decide (a = 1)) = true then true
          else if (!xb && decide (a = 1)) = true then false else g) = true)) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> cases xb <;> cases g <;> simp <;> omega

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem lt_step (xb lt : Bool) (b H y : Nat) (hb : b < 2) :
    (2 * y + xb.toNat < b + 2 * H ∨ (2 * y + xb.toNat = b + 2 * H ∧ lt = true)) ↔
      (y < H ∨ (y = H ∧
        (if (!xb && decide (b = 1)) = true then true
          else if (xb && !decide (b = 1)) = true then false else lt) = true)) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> cases xb <;> cases lt <;> simp <;> omega

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem toNat_decide_mod_two (k : Nat) : (decide (k % 2 = 1)).toNat = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem div_two_mul_pow (x u : Nat) : x / (2 * 2 ^ u) = x / 2 ^ u / 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- One bit of `sVal`: the step `shiftedStep` takes from one state. -/
theorem sVal_cons (δ lo hi : Nat) (full : Bool) (u : Nat) (ru hu : R) (rs hs : List R)
    (c : Nat) (g lt : Bool) :
    sVal δ lo hi full u (ru :: rs) (hu :: hs) c g lt =
      sumMap [false, true] fun xb =>
        let d := δ.testBit u
        let lob := lo.testBit u
        let hib := full || hi.testBit u
        let sum := xb.toNat + d.toNat + c
        let nge := if xb && !lob then true else if !xb && lob then false else g
        let nlt := if full then true else if !xb && hib then true else if xb && !hib then false else lt
        eqBit ru xb * eqBit hu (sum % 2 == 1) * sVal δ lo hi full (u + 1) rs hs (sum / 2) nge nlt := by
  unfold sVal
  simp only [List.length_cons, Nat.pow_succ', sumMap_range_two_mul, mul_sumMap]
  rw [sumMap_comm [false, true]]
  apply sumMap_congr
  intro y _
  apply sumMap_congr
  intro xb _
  rw [eqIdx_cons_bit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, div_two_mul_pow δ, div_two_mul_pow lo, div_two_mul_pow hi,
    Nat.mod_mul, Nat.mod_mul (x := hi / 2 ^ u)]
  generalize δ / 2 ^ u = D
  generalize lo / 2 ^ u = A
  generalize hi / 2 ^ u = B
  have hidx : eqIdx (hu :: hs) (2 * y + xb.toNat + D + c) =
      eqBit hu ((xb.toNat + (decide (D % 2 = 1)).toNat + c) % 2 == 1) *
        eqIdx hs (y + D / 2 + (xb.toNat + (decide (D % 2 = 1)).toNat + c) / 2) := by
    rw [eqIdx_cons, toNat_decide_mod_two]
    congr 3
    · omega
    · omega
  rw [hidx]
  have hA := ge_step xb g (A % 2) (A / 2 % 2 ^ rs.length) y (Nat.mod_lt _ (by omega))
  have hB := lt_step xb lt (B % 2) (B / 2 % 2 ^ rs.length) y (Nat.mod_lt _ (by omega))
  cases full
  · simp only [Bool.false_eq_true, false_and, true_and, false_or, Bool.false_or]
    by_cases h1 : (A / 2 % 2 ^ rs.length < y ∨ (A / 2 % 2 ^ rs.length = y ∧
        (if (xb && !decide (A % 2 = 1)) = true then true
          else if (!xb && decide (A % 2 = 1)) = true then false else g) = true))
    · by_cases h2 : (y < B / 2 % 2 ^ rs.length ∨ (y = B / 2 % 2 ^ rs.length ∧
          (if (!xb && decide (B % 2 = 1)) = true then true
            else if (xb && !decide (B % 2 = 1)) = true then false else lt) = true))
      · rw [ite_eq_left ⟨hA.2 h1, hB.2 h2⟩, ite_eq_left ⟨h1, h2⟩]; grind
      · rw [ite_eq_right (fun h => h2 (hB.1 h.2)), ite_eq_right (fun h => h2 h.2)]; grind
    · rw [ite_eq_right (fun h => h1 (hA.1 h.1)), ite_eq_right (fun h => h1 h.1)]; grind
  · simp only [Bool.true_or, Nat.zero_lt_succ, or_true, and_true, ite_true, true_or]
    by_cases h1 : (A / 2 % 2 ^ rs.length < y ∨ (A / 2 % 2 ^ rs.length = y ∧
        (if (xb && !decide (A % 2 = 1)) = true then true
          else if (!xb && decide (A % 2 = 1)) = true then false else g) = true))
    · rw [ite_eq_left (hA.2 h1), ite_eq_left h1]; grind
    · rw [ite_eq_right (fun h => h1 (hA.1 h)), ite_eq_right h1]; grind

theorem sVal_nil (δ lo hi : Nat) (full : Bool) (u c : Nat) (g lt : Bool) :
    sVal δ lo hi full u ([] : List R) [] c g lt = if g = true ∧ lt = true then 1 else 0 := by
  unfold sVal
  simp only [List.length_nil, Nat.pow_zero, Nat.mod_one, show List.range 1 = [0] from rfl,
    sumMap_cons, sumMap_nil, Nat.lt_irrefl, false_or, true_and, Nat.lt_irrefl, or_false]
  cases full <;> cases g <;> cases lt <;> simp [eqIdx] <;> grind

omit [Lean.Grind.IsCharP R 2] in
theorem ite_zero_mul {p : Prop} [Decidable p] (a b : R) :
    (if p then a else 0) * b = if p then a * b else 0 := by
  split <;> grind

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem decode_carry (x y z a b : Bool) :
    ((4 * ((x.toNat + y.toNat + z.toNat) / 2) + 2 * a.toNat + b.toNat) / 4 % 2 == 1).toNat =
      (x.toNat + y.toNat + z.toNat) / 2 := by
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> rfl

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem decode_ge (q : Nat) (a b : Bool) : ((4 * q + 2 * a.toNat + b.toNat) / 2 % 2 == 1) = a := by
  cases a <;> cases b <;> simp <;> omega

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem decode_lt (q : Nat) (a b : Bool) : ((4 * q + 2 * a.toNat + b.toNat) % 2 == 1) = b := by
  cases a <;> cases b <;> simp <;> omega

omit [Lean.Grind.IsCharP R 2] in
/-- `shiftedStep` against any function of the next state. -/
theorem step_sum (dp : List R) (p : Bool → Bool → R) (d lo hi full : Bool) (V : Nat → R) :
    sumMap (List.range 8) (fun t => at8 (shiftedStep dp p d lo hi full) t * V t) =
      sumMap (List.range 8) fun s => sumMap [false, true] fun xb =>
        let carry := s / 4 % 2 == 1
        let ge := s / 2 % 2 == 1
        let lt := s % 2 == 1
        let sum := xb.toNat + d.toNat + carry.toNat
        let nge := if xb && !lo then true else if !xb && lo then false else ge
        let nlt := if full then true else if !xb && hi then true else if xb && !hi then false else lt
        at8 dp s * p xb (sum % 2 == 1) * V (4 * (sum / 2) + 2 * nge.toNat + nlt.toNat) := by
  rw [sumMap_congr (fun t ht => by rw [shiftedStep, at8_map_range _ _ _ (List.mem_range.1 ht)])]
  simp only [sumMap_mul]
  rw [sumMap_comm (List.range 8) (List.range 8)]
  apply sumMap_congr
  intro s _
  rw [sumMap_comm (List.range 8) [false, true]]
  apply sumMap_congr
  intro xb _
  simp only [ite_zero_mul, beq_iff_eq]
  apply sumMap_range_ite
  have := Bool.toNat_le xb
  have := Bool.toNat_le d
  have := Bool.toNat_le (s / 4 % 2 == 1)
  have := Bool.toNat_le (if xb && !lo then true else if !xb && lo then false else s / 2 % 2 == 1)
  have := Bool.toNat_le (if full then true else if !xb && hi then true
    else if xb && !hi then false else s % 2 == 1)
  omega

/-- What `shiftedRun` leaves in the accepting states, from any state vector. -/
theorem run_eq (δ lo hi : Nat) (full : Bool) : ∀ (rs hs : List R) (u : Nat) (dp : List R),
    hs.length = rs.length →
    at8 (shiftedRun δ lo hi full u rs hs dp) 3 + at8 (shiftedRun δ lo hi full u rs hs dp) 7 =
      sumMap (List.range 8) fun s =>
        at8 dp s * sVal δ lo hi full u rs hs (s / 4 % 2 == 1).toNat (s / 2 % 2 == 1) (s % 2 == 1)
  | [], hs, u, dp, h => by
    rw [List.length_nil, List.length_eq_zero_iff] at h
    subst h
    rw [sumMap_congr (fun s _ => by rw [sVal_nil])]
    show at8 dp 3 + at8 dp 7 = _
    simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, sumMap_cons, sumMap_nil]
    simp
    grind
  | _ :: _, [], _, _, h => by simp at h
  | ru :: rs, hu :: hs, u, dp, h => by
    have h' : hs.length = rs.length := by simpa using h
    show at8 (shiftedRun δ lo hi full (u + 1) rs hs _) 3 +
      at8 (shiftedRun δ lo hi full (u + 1) rs hs _) 7 = _
    rw [run_eq δ lo hi full rs hs (u + 1) _ h', step_sum]
    apply sumMap_congr
    intro s _
    rw [sVal_cons, mul_sumMap]
    apply sumMap_congr
    intro xb _
    simp only [decode_carry, decode_ge, decode_lt]
    grind

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem shift_mod (M b ρ y : Nat) (hb : b < M) (hy : b ≤ y) :
    (y + (ρ + M - b % M) % M) % M = (ρ + (y - b)) % M := by
  rw [Nat.mod_eq_of_lt hb, Nat.add_mod_mod, show y + (ρ + M - b) = ρ + (y - b) + M by omega,
    Nat.add_mod_right]

/-- **`shifted` is its sum.** For `r` and `ρ` of one length `ℓ` and a row range
    `[a, a + n)` inside the cube of `2^ℓ` rows:
    `shifted r ρ a b n = Σ_{t < n} eq(r, a + t) · eq(ρ, b + t)`, the shifted index
    `b + t` read on its low `ℓ` bits. -/
theorem shifted_eq (r rho : List R) (baseR baseRho count : Nat) (hlen : rho.length = r.length)
    (hfit : baseR + count ≤ 2 ^ r.length) :
    shifted r rho baseR baseRho count =
      sumMap (List.range count) fun t => eqIdx r (baseR + t) * eqIdx rho (baseRho + t) := by
  unfold shifted
  dsimp only
  by_cases h0 : count = 0
  · subst h0; rw [ite_eq_left rfl]; rfl
  rw [ite_eq_right h0]
  by_cases hl : r.length = 0
  · rw [ite_eq_left hl]
    rw [List.length_eq_zero_iff] at hl
    subst hl
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    obtain rfl : count = 1 := by simp at hfit; omega
    show (1 : R) = (1 : R) * 1 + 0
    grind
  rw [ite_eq_right hl]
  split
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [← sum_eqIdx_pair r rho hlen]
    apply sumMap_congr
    intro t _
    simp only [Nat.zero_add]
  · rw [run_eq _ _ _ _ r rho 0 _ hlen]
    rw [sumMap_congr (fun s hs => by
      rw [at8_map_range _ _ _ (List.mem_range.1 hs), ite_zero_mul])]
    simp only [beq_iff_eq]
    rw [sumMap_range_ite' 8 (2 + (baseR + count == 2 ^ r.length).toNat) _
      (by have := Bool.toNat_le (baseR + count == 2 ^ r.length); omega), Lean.Grind.Semiring.one_mul]
    have hdec : ∀ f : Bool, ((2 + f.toNat) / 4 % 2 == 1).toNat = 0 ∧
        ((2 + f.toNat) / 2 % 2 == 1) = true ∧ ((2 + f.toNat) % 2 == 1) = f := by
      intro f; cases f <;> decide
    obtain ⟨h1, h2, h3⟩ := hdec (baseR + count == 2 ^ r.length)
    rw [h1, h2, h3]
    unfold sVal
    have hW := sumMap_range_window (2 ^ r.length) baseR count hfit
      (fun y => eqIdx r y * eqIdx rho (baseRho + (y - baseR)))
    simp only [Nat.add_sub_cancel_left] at hW
    rw [← hW]
    apply sumMap_congr
    intro y hy
    have hy := List.mem_range.1 hy
    have hpos : 0 < 2 ^ r.length := Nat.two_pow_pos _
    have hlo : baseR % 2 ^ r.length = baseR := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero, hlo, and_true]
    by_cases hw : baseR ≤ y ∧ y < baseR + count
    · rw [ite_eq_left hw]
      have hidx : eqIdx rho (y + (baseRho + 2 ^ r.length - baseR % 2 ^ r.length) % 2 ^ r.length) =
          eqIdx rho (baseRho + (y - baseR)) :=
        eqIdx_congr rho (by rw [hlen]; exact shift_mod _ _ _ _ (by omega) hw.1)
      rw [hlo] at hidx
      rw [ite_eq_left, hidx]
      refine ⟨by omega, ?_⟩
      by_cases hf : baseR + count = 2 ^ r.length
      · left; simp [hf]
      · right
        refine ⟨by simp [hf], Or.inl ?_⟩
        rw [Nat.mod_eq_of_lt (a := baseR + count) (by omega)]; exact hw.2
    · rw [ite_eq_right hw, ite_eq_right]
      intro hc
      apply hw
      refine ⟨by omega, ?_⟩
      by_cases hf : baseR + count = 2 ^ r.length
      · omega
      · rcases hc.2 with ⟨hf', _⟩ | ⟨_, hc2⟩
        · simp [hf] at hf'
        · rw [Nat.mod_eq_of_lt (a := baseR + count) (by omega)] at hc2
          rcases hc2 with h | ⟨_, h'⟩
          · exact h
          · simp [hf] at h'

end shifted

/-! ## `rangeSum` -/

section range

variable [Lean.Grind.IsCharP R 2]

/-- The sum the coordinates `rs` (bits `u, u + 1, …`) contribute from the
    state of `rangeStep` with `g` (the bits below `u` are at least `lo`'s) and
    `lt` (below `hi`'s). -/
def rVal (lo hi : Nat) (full : Bool) (u : Nat) (rs : List R) (g lt : Bool) : R :=
  sumMap (List.range (2 ^ rs.length)) fun y =>
    if (lo / 2 ^ u % 2 ^ rs.length < y ∨ (lo / 2 ^ u % 2 ^ rs.length = y ∧ g = true)) ∧
        ((full = true ∧ (lt = true ∨ 0 < rs.length)) ∨
          (full = false ∧ (y < hi / 2 ^ u % 2 ^ rs.length ∨
            (y = hi / 2 ^ u % 2 ^ rs.length ∧ lt = true))))
    then eqIdx rs y else 0

omit [Lean.Grind.IsCharP R 2] in
/-- One bit of `rVal`: the step `rangeStep` takes from one state. -/
theorem rVal_cons (lo hi : Nat) (full : Bool) (u : Nat) (ru : R) (rs : List R) (g lt : Bool) :
    rVal lo hi full u (ru :: rs) g lt =
      sumMap [false, true] fun xb =>
        let lob := lo.testBit u
        let hib := full || hi.testBit u
        let nge := if xb && !lob then true else if !xb && lob then false else g
        let nlt := if full then true else if !xb && hib then true else if xb && !hib then false else lt
        eqBit ru xb * rVal lo hi full (u + 1) rs nge nlt := by
  unfold rVal
  simp only [List.length_cons, Nat.pow_succ', sumMap_range_two_mul, mul_sumMap]
  rw [sumMap_comm [false, true]]
  apply sumMap_congr
  intro y _
  apply sumMap_congr
  intro xb _
  rw [eqIdx_cons_bit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    div_two_mul_pow lo, div_two_mul_pow hi, Nat.mod_mul, Nat.mod_mul (x := hi / 2 ^ u)]
  generalize lo / 2 ^ u = A
  generalize hi / 2 ^ u = B
  have hA := ge_step xb g (A % 2) (A / 2 % 2 ^ rs.length) y (Nat.mod_lt _ (by omega))
  have hB := lt_step xb lt (B % 2) (B / 2 % 2 ^ rs.length) y (Nat.mod_lt _ (by omega))
  cases full
  · simp only [Bool.false_eq_true, false_and, true_and, false_or, Bool.false_or]
    by_cases h1 : (A / 2 % 2 ^ rs.length < y ∨ (A / 2 % 2 ^ rs.length = y ∧
        (if (xb && !decide (A % 2 = 1)) = true then true
          else if (!xb && decide (A % 2 = 1)) = true then false else g) = true))
    · by_cases h2 : (y < B / 2 % 2 ^ rs.length ∨ (y = B / 2 % 2 ^ rs.length ∧
          (if (!xb && decide (B % 2 = 1)) = true then true
            else if (xb && !decide (B % 2 = 1)) = true then false else lt) = true))
      · rw [ite_eq_left ⟨hA.2 h1, hB.2 h2⟩, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right (fun h => h2 (hB.1 h.2)), ite_eq_right (fun h => h2 h.2)]; grind
    · rw [ite_eq_right (fun h => h1 (hA.1 h.1)), ite_eq_right (fun h => h1 h.1)]; grind
  · simp only [Bool.true_or, Nat.zero_lt_succ, or_true, and_true, ite_true, true_or]
    by_cases h1 : (A / 2 % 2 ^ rs.length < y ∨ (A / 2 % 2 ^ rs.length = y ∧
        (if (xb && !decide (A % 2 = 1)) = true then true
          else if (!xb && decide (A % 2 = 1)) = true then false else g) = true))
    · rw [ite_eq_left (hA.2 h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (hA.1 h)), ite_eq_right h1]; grind

omit [Lean.Grind.IsCharP R 2] in
theorem rVal_nil (lo hi : Nat) (full : Bool) (u : Nat) (g lt : Bool) :
    rVal lo hi full u ([] : List R) g lt = if g = true ∧ lt = true then 1 else 0 := by
  unfold rVal
  simp only [List.length_nil, Nat.pow_zero, Nat.mod_one, show List.range 1 = [0] from rfl,
    sumMap_cons, sumMap_nil, Nat.lt_irrefl, false_or, true_and, Nat.lt_irrefl, or_false]
  cases full <;> cases g <;> cases lt <;> simp [eqIdx] <;> grind

omit [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] in
theorem decode2 (a b : Bool) :
    ((2 * a.toNat + b.toNat) / 2 % 2 == 1) = a ∧ ((2 * a.toNat + b.toNat) % 2 == 1) = b := by
  cases a <;> cases b <;> decide

omit [Lean.Grind.IsCharP R 2] in
/-- `rangeStep` against any function of the next state. -/
theorem rstep_sum (dp : List R) (ru : R) (lo hi full : Bool) (V : Nat → R) :
    sumMap (List.range 4) (fun t => at8 (rangeStep dp ru lo hi full) t * V t) =
      sumMap (List.range 4) fun s => sumMap [false, true] fun xb =>
        let ge := s / 2 % 2 == 1
        let lt := s % 2 == 1
        let nge := if xb && !lo then true else if !xb && lo then false else ge
        let nlt := if full then true else if !xb && hi then true else if xb && !hi then false else lt
        at8 dp s * eqBit ru xb * V (2 * nge.toNat + nlt.toNat) := by
  rw [sumMap_congr (fun t ht => by rw [rangeStep, at8_map_range _ _ _ (List.mem_range.1 ht)])]
  simp only [sumMap_mul]
  rw [sumMap_comm (List.range 4) (List.range 4)]
  apply sumMap_congr
  intro s _
  rw [sumMap_comm (List.range 4) [false, true]]
  apply sumMap_congr
  intro xb _
  simp only [ite_zero_mul, beq_iff_eq]
  apply sumMap_range_ite
  have := Bool.toNat_le (if xb && !lo then true else if !xb && lo then false else s / 2 % 2 == 1)
  have := Bool.toNat_le (if full then true else if !xb && hi then true
    else if xb && !hi then false else s % 2 == 1)
  omega

/-- What `rangeRun` leaves in the accepting state, from any state vector. -/
theorem rrun_eq (lo hi : Nat) (full : Bool) : ∀ (rs : List R) (u : Nat) (dp : List R),
    at8 (rangeRun lo hi full u rs dp) 3 =
      sumMap (List.range 4) fun s => at8 dp s * rVal lo hi full u rs (s / 2 % 2 == 1) (s % 2 == 1)
  | [], u, dp => by
    rw [sumMap_congr (fun s _ => by rw [rVal_nil])]
    show at8 dp 3 = _
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, sumMap_cons, sumMap_nil]
    try simp
    grind
  | ru :: rs, u, dp => by
    show at8 (rangeRun lo hi full (u + 1) rs _) 3 = _
    rw [rrun_eq lo hi full rs (u + 1) _, rstep_sum]
    apply sumMap_congr
    intro s _
    rw [rVal_cons, mul_sumMap]
    apply sumMap_congr
    intro xb _
    simp only [(decode2 _ _).1, (decode2 _ _).2]
    grind

/-- **`rangeSum` is its sum.** For a range `[a, a + n)` inside the cube of
    `2^ℓ` indices, `ℓ = r.length`: `rangeSum r a n = Σ_{t < n} eq(r, a + t)`. -/
theorem rangeSum_eq (r : List R) (base count : Nat) (hfit : base + count ≤ 2 ^ r.length) :
    rangeSum r base count = sumMap (List.range count) fun t => eqIdx r (base + t) := by
  unfold rangeSum
  dsimp only
  by_cases h0 : count = 0
  · subst h0; rw [ite_eq_left rfl]; rfl
  rw [ite_eq_right h0]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [← sum_eqIdx r]
    apply sumMap_congr
    intro t _
    simp only [Nat.zero_add]
  · rw [rrun_eq]
    rw [sumMap_congr (fun s hs => by
      rw [at8_map_range _ _ _ (List.mem_range.1 hs), ite_zero_mul])]
    simp only [beq_iff_eq]
    rw [sumMap_range_ite' 4 (2 + (base + count == 2 ^ r.length).toNat) _
      (by have := Bool.toNat_le (base + count == 2 ^ r.length); omega), Lean.Grind.Semiring.one_mul]
    have hdec : ∀ f : Bool, ((2 + f.toNat) / 2 % 2 == 1) = true ∧ ((2 + f.toNat) % 2 == 1) = f := by
      intro f; cases f <;> decide
    obtain ⟨h2, h3⟩ := hdec (base + count == 2 ^ r.length)
    rw [h2, h3]
    unfold rVal
    have hW := sumMap_range_window (2 ^ r.length) base count hfit (fun y => eqIdx r y)
    rw [← hW]
    apply sumMap_congr
    intro y hy
    have hy := List.mem_range.1 hy
    have hpos : 0 < 2 ^ r.length := Nat.two_pow_pos _
    have hlo : base % 2 ^ r.length = base := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.pow_zero, Nat.div_one, hlo, and_true]
    by_cases hw : base ≤ y ∧ y < base + count
    · rw [ite_eq_left hw, ite_eq_left]
      refine ⟨by omega, ?_⟩
      by_cases hf : base + count = 2 ^ r.length
      · left; simp [hf]
      · right
        refine ⟨by simp [hf], Or.inl ?_⟩
        rw [Nat.mod_eq_of_lt (a := base + count) (by omega)]; exact hw.2
    · rw [ite_eq_right hw, ite_eq_right]
      intro hc
      apply hw
      refine ⟨by omega, ?_⟩
      by_cases hf : base + count = 2 ^ r.length
      · omega
      · rcases hc.2 with ⟨hf', _⟩ | ⟨_, hc2⟩
        · simp [hf] at hf'
        · rw [Nat.mod_eq_of_lt (a := base + count) (by omega)] at hc2
          rcases hc2 with h | ⟨_, h'⟩
          · exact h
          · simp [hf] at h'

end range

/-! ## `strided` -/

section strided

variable [Lean.Grind.IsCharP R 2]

omit [Lean.Grind.IsCharP R 2] in
/-- `eq(ρ, i)` splits at bit `s`: the low `s` coordinates read `i mod 2^s`, the
    rest `i / 2^s`. -/
theorem eqIdx_split (rho : List R) (s i : Nat) (hs : s ≤ rho.length) :
    eqIdx rho i = eqIdx (rho.take s) (i % 2 ^ s) * eqIdx (rho.drop s) (i / 2 ^ s) := by
  conv => lhs; rw [← List.take_append_drop s rho]
  rw [eqIdx_append, List.length_take, Nat.min_eq_left hs, eqIdx_mod (rho.take s) i,
    List.length_take, Nat.min_eq_left hs]

/-- **`strided` is its sum.** `count` instances `t < count` of the word at
    `base + t · 2^stride`: `strided τ ρ a s n = Σ_{t < n} eq(τ, t) · eq(ρ, a + t · 2^s)`,
    when `τ` indexes every instance (`n ≤ 2^τ.length`) and every addressed word lies
    in `ρ`'s cube (`a / 2^s + n ≤ 2^(ρ.length - s)`, `s ≤ ρ.length`). -/
theorem strided_eq (tauL rhoHi : List R) (base stride count : Nat) (hs : stride ≤ rhoHi.length)
    (hc : count ≤ 2 ^ tauL.length) (hw : base / 2 ^ stride + count ≤ 2 ^ (rhoHi.length - stride)) :
    strided tauL rhoHi base stride count =
      sumMap (List.range count) fun t => eqIdx tauL t * eqIdx rhoHi (base + t * 2 ^ stride) := by
  unfold strided
  dsimp only
  by_cases h0 : count = 0
  · subst h0; rw [ite_eq_left rfl]; rfl
  rw [ite_eq_right h0]
  simp only [List.length_drop]
  have hlenT := length_padTo (max tauL.length (rhoHi.length - stride)) tauL
  have hlenH := length_padTo (max tauL.length (rhoHi.length - stride)) (rhoHi.drop stride)
  simp only [List.length_drop] at hlenT hlenH
  have hmT : max (max tauL.length (rhoHi.length - stride)) tauL.length =
      max tauL.length (rhoHi.length - stride) := by omega
  have hmH : max (max tauL.length (rhoHi.length - stride)) (rhoHi.length - stride) =
      max tauL.length (rhoHi.length - stride) := by omega
  rw [hmT] at hlenT
  rw [hmH] at hlenH
  have hpow : 2 ^ tauL.length ≤ 2 ^ max tauL.length (rhoHi.length - stride) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [shifted_eq _ _ 0 _ count (by rw [hlenT, hlenH]) (by rw [hlenT]; omega), mul_sumMap]
  apply sumMap_congr
  intro t ht
  have ht := List.mem_range.1 ht
  have hpS : 0 < 2 ^ stride := Nat.two_pow_pos _
  rw [Nat.zero_add, eqIdx_padTo _ _ (by omega),
    eqIdx_padTo _ _ (by rw [List.length_drop]; omega),
    eqIdx_split rhoHi stride _ hs, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hpS]
  grind

end strided

#assert_std_axioms shifted_eq rangeSum_eq strided_eq

end PanZk.Zkvm.KeyWeightSums
