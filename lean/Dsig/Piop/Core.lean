/-
# `Dsig.Piop.Core` — Multi-Sorted `PiopIr`, Inverse-Free `LogUp`, Range-Safe `Before` & `LinMem`

Constructive algebraic and
relational PIOP core for `dsig-v2`:
1. Polymorphic `CommRingOps`, `LawfulCommRing`, `LawfulIntegralDomain`, and `LawfulField`, plus
   constructive Proth primality of the 61-bit Riesel/Proth prime
   $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$ (`p61_isPrime`) and `Fp61` field ops.
2. Univariate polynomials `UniPoly R`, Ruffini division, and constructive Schwartz–Zippel root
   bound (`schwartzZippel_roots_le_deg`) over any `LawfulIntegralDomain`.
3. Cleared-polynomial inverse-free `LogUp` equivalence (`clearedLogUp_complete` &
   `clearedLogUp_sound` over any `LawfulIntegralDomain` + concrete `Fp61` instantiation
   `clearedLogUp_fp61_sound` & `falsifier_clearedLogUp_forged_query_rejected`).
4. `Before` range-safe strict inequality weld (`0 ≤ b - a - 1 < 2^W` with `2^{W+1} < p61`
   $\iff a < b$: `beforeBound_iff_lt`, plus wrap-around refutation `falsifier_before_wraparound_rejected`).
5. `LinMem` multiset balance / permutation soundness via characteristic polynomial evaluation
   (`charPoly_eq_iff_perm`, `linMemBus_sound`, `linMemBus_complete`, `falsifier_linMem_unbalanced_rejected`).
6. Multi-sorted `PiopIr` constraint grammar (`PolyGate`, `LookupPull`, `LinMemBus`, `BeforeBound`,
   `KeccakGkrCall`) and `PiopDescriptor` / `PiopSystem` semantics + injective tuple packing.
-/

namespace Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Polymorphic Commutative Ring, Integral Domain & Field Classes -/

class CommRingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R

class LawfulCommRing (R : Type) extends CommRingOps R where
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

namespace LawfulCommRing
variable {R : Type} [LawfulCommRing R]
open CommRingOps

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : add a c = add b c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, add_comm c b]
  exact h

theorem sub_self (a : R) : sub a a = zero := by
  rw [sub_eq_add_neg, add_right_neg]

theorem neg_zero (R : Type) [LawfulCommRing R] : neg (zero : R) = zero := by
  apply add_left_cancel (a := zero)
  rw [add_right_neg, add_zero]

theorem sub_zero (a : R) : sub a zero = a := by
  rw [sub_eq_add_neg, neg_zero R, add_zero]

theorem zero_sub (a : R) : sub zero a = neg a := by
  rw [sub_eq_add_neg, zero_add]

theorem mul_zero (a : R) : mul a zero = zero := by
  apply add_left_cancel (a := mul a zero)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_neg (a : R) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_right_neg, add_left_neg]

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_right_neg, add_assoc a b (add (neg a) (neg b)),
      ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← left_distrib, add_right_neg, mul_zero, add_right_neg]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem add_sub_cancel_left (a b : R) : add a (sub b a) = b := by
  rw [sub_eq_add_neg, add_comm b (neg a), ← add_assoc, add_right_neg, zero_add]

theorem sub_add_cancel (a b : R) : add (sub a b) b = a := by
  rw [add_comm, add_sub_cancel_left]

theorem eq_of_sub_eq_zero {a b : R} (h : sub a b = zero) : a = b := by
  have h1 := congrArg (fun z => add z b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem add_add_add_comm (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem add_sub_sub_comm (a b c d : R) :
    add (sub a b) (sub c d) = sub (add a c) (add b d) := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg c d, add_add_add_comm,
      ← neg_add, ← sub_eq_add_neg]

end LawfulCommRing

class LawfulIntegralDomain (R : Type) extends LawfulCommRing R where
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

namespace LawfulIntegralDomain
variable {R : Type} [LawfulIntegralDomain R]
open CommRingOps

theorem mul_eq_zero_iff (a b : R) : mul a b = zero ↔ a = zero ∨ b = zero :=
  ⟨mul_eq_zero a b, fun h => by
    rcases h with rfl | rfl
    · exact LawfulCommRing.zero_mul b
    · exact LawfulCommRing.mul_zero a⟩

theorem mul_ne_zero {a b : R} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero :=
  fun h => (mul_eq_zero a b h).elim ha hb

theorem sub_eq_zero_iff (a b : R) : sub a b = zero ↔ a = b :=
  ⟨LawfulCommRing.eq_of_sub_eq_zero, fun h => h ▸ LawfulCommRing.sub_self a⟩

theorem mul_left_cancel {a b c : R} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have hsub : mul a (sub b c) = zero := by
    rw [LawfulCommRing.mul_sub, h, LawfulCommRing.sub_self]
  exact (mul_eq_zero a (sub b c) hsub).elim (fun h0 => absurd h0 ha) LawfulCommRing.eq_of_sub_eq_zero

theorem mul_right_cancel {a b c : R} (hc : c ≠ zero) (h : mul a c = mul b c) : a = b := by
  apply mul_left_cancel hc
  rw [LawfulCommRing.mul_comm c a, LawfulCommRing.mul_comm c b]
  exact h

end LawfulIntegralDomain

class LawfulField (F : Type) extends LawfulIntegralDomain F where
  inv : F → F
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

abbrev instCommRingOpsInt : CommRingOps Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)
attribute [instance] instCommRingOpsInt

instance : LawfulCommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  sub_eq_add_neg _ _ := Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

instance : LawfulIntegralDomain Int where
  zero_ne_one := by decide
  mul_eq_zero a b h := Int.mul_eq_zero.mp h

def natToRing {R : Type} [CommRingOps R] : Nat → R
  | 0 => CommRingOps.zero
  | n + 1 => CommRingOps.add CommRingOps.one (natToRing n)

theorem natToRing_add {R : Type} [LawfulCommRing R] :
    ∀ (a b : Nat), natToRing (R := R) (a + b) = CommRingOps.add (natToRing a) (natToRing b)
  | 0, _ => by simp [natToRing, LawfulCommRing.zero_add]
  | a + 1, b => by
    rw [Nat.succ_add, natToRing, natToRing, natToRing_add a b, LawfulCommRing.add_assoc]

def ringPow {R : Type} [CommRingOps R] (x : R) : Nat → R
  | 0 => CommRingOps.one
  | k + 1 => CommRingOps.mul x (ringPow x k)

/-! ## 2. Constructive Proth Primality of $p_{61} = 2^{61} - 2^{54} + 1$ & `Fp61` Field -/

/-- Canonical 61-bit Proth prime $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$. -/
def p61 : Nat := 2287828610704211969

theorem p61_eq : p61 = 2 ^ 61 - 2 ^ 54 + 1 := by decide

def powModSpec (b : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (powModSpec b e m * (b % m)) % m

private theorem powModSpec_lt {b : Nat} : ∀ {e m : Nat}, 0 < m → powModSpec b e m < m
  | 0, _, hm => Nat.mod_lt 1 hm
  | _ + 1, _, hm => Nat.mod_lt _ hm

private theorem powModSpec_self_mod (b : Nat) : ∀ (e m : Nat), powModSpec b e m % m = powModSpec b e m
  | 0, m => Nat.mod_mod 1 m
  | _ + 1, m => Nat.mod_mod _ m

private theorem powModSpec_add (b e₁ : Nat) :
    ∀ (e₂ m : Nat), powModSpec b (e₁ + e₂) m = (powModSpec b e₁ m * powModSpec b e₂ m) % m
  | 0, m => by
    rw [Nat.add_zero, powModSpec, Nat.mul_mod_mod, Nat.mul_one]
    exact (powModSpec_self_mod b e₁ m).symm
  | k + 1, m => by
    rw [← Nat.add_assoc, powModSpec, powModSpec, powModSpec_add b e₁ k m,
        Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod]

private theorem powModSpec_mul (b e₁ : Nat) :
    ∀ (e₂ m : Nat), powModSpec b (e₁ * e₂) m = powModSpec (powModSpec b e₁ m) e₂ m
  | 0, _ => rfl
  | k + 1, m => by
    rw [Nat.mul_succ, powModSpec_add, powModSpec_mul b e₁ k m, powModSpec,
        powModSpec_self_mod, Nat.mul_comm]

private theorem powModSpec_one_base : ∀ (e m : Nat), powModSpec 1 e m = 1 % m
  | 0, _ => rfl
  | k + 1, m => by rw [powModSpec, powModSpec_one_base k m, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]

private theorem powModSpec_mod_of_dvd {b e p q : Nat} (hdvd : q ∣ p) :
    powModSpec b e p % q = powModSpec (b % q) e q := by
  rcases hdvd with ⟨k, hp⟩
  rw [Nat.mul_comm] at hp
  subst hp
  induction e with
  | zero =>
    simp only [powModSpec]
    exact Nat.mod_mul_left_mod 1 k q
  | succ n ih =>
    simp only [powModSpec]
    rw [Nat.mod_mul_left_mod, Nat.mul_mod (powModSpec b n (k * q)), ih,
        Nat.mod_mul_left_mod b k q, Nat.mod_mod]

private theorem powModSpec_mod_base (b e m : Nat) : powModSpec (b % m) e m = powModSpec b e m := by
  induction e with
  | zero => rfl
  | succ k ih => simp [powModSpec, ih]

def sqModIter : Nat → Nat → Nat → Nat
  | x, 0, m => x % m
  | x, k + 1, m => sqModIter ((x * x) % m) k m

private theorem sqModIter_eq : ∀ (k x m : Nat), sqModIter x k m = powModSpec x (2 ^ k) m
  | 0, x, m => by
    simp only [sqModIter, Nat.pow_zero, powModSpec]
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]
  | k + 1, x, m => by
    rw [sqModIter, sqModIter_eq k ((x * x) % m) m, powModSpec_mod_base,
        show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm], powModSpec_mul]
    have h2 : powModSpec x 2 m = (x * x) % m := by
      change ((1 % m * (x % m)) % m * (x % m)) % m = (x * x) % m
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod, Nat.one_mul, ← Nat.mul_mod]
    rw [h2, powModSpec_mod_base]

/-- Primitive $2^{54}$-th root of unity $3^{127} \bmod p_{61}$. -/
def p61Root2Pow54 : Nat := 878887558841786394

private theorem p61_proth_euler :
    powModSpec p61Root2Pow54 (2 ^ 53) p61 = p61 - 1 := by
  have s1 : powModSpec p61Root2Pow54 (2 ^ 8) p61 = 695185272209312706 := by
    rw [← sqModIter_eq]; decide
  have s2 : powModSpec 695185272209312706 (2 ^ 8) p61 = 1910892570806265342 := by
    rw [← sqModIter_eq]; decide
  have s3 : powModSpec 1910892570806265342 (2 ^ 8) p61 = 260894429432946577 := by
    rw [← sqModIter_eq]; decide
  have s4 : powModSpec 260894429432946577 (2 ^ 8) p61 = 1570695227058798111 := by
    rw [← sqModIter_eq]; decide
  have s5 : powModSpec 1570695227058798111 (2 ^ 8) p61 = 461943026149316666 := by
    rw [← sqModIter_eq]; decide
  have s6 : powModSpec 461943026149316666 (2 ^ 8) p61 = 1955462408591190358 := by
    rw [← sqModIter_eq]; decide
  have s7 : powModSpec 1955462408591190358 (2 ^ 5) p61 = p61 - 1 := by
    rw [← sqModIter_eq]; decide
  rw [show (2 : Nat) ^ 53 = 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 5 by decide,
      powModSpec_mul, powModSpec_mul, powModSpec_mul, powModSpec_mul, powModSpec_mul, powModSpec_mul,
      s1, s2, s3, s4, s5, s6, s7]

private theorem dvd_two_pow_dichotomy {d : Nat} :
    ∀ n : Nat, d ∣ 2 ^ (n + 1) → d = 2 ^ (n + 1) ∨ d ∣ 2 ^ n
  | 0, ⟨k, hk⟩ => by
    match d with
    | 0 => simp at hk
    | 1 => exact .inr ⟨1, rfl⟩
    | 2 => exact .inl rfl
    | d' + 3 =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        have : 3 ≤ (d' + 3) * (k' + 1) := by rw [Nat.mul_succ]; omega
        simp at hk; omega
  | n + 1, hd => by
    have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases heven : d % 2 = 0
    · have hdEq : d = 2 * (d / 2) := by have := Nat.div_add_mod d 2; omega
      have hd' : (d / 2) ∣ 2 ^ (n + 1) := by
        rcases hd with ⟨k, hk⟩
        rw [hpow2, hdEq, Nat.mul_assoc] at hk
        exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk⟩
      rcases dvd_two_pow_dichotomy n hd' with hEq | ⟨m, hm⟩
      · left; rw [hdEq, hEq, ← hpow2]
      · right; exact ⟨m, by rw [hpow1, hdEq, hm, Nat.mul_assoc]⟩
    · right
      have hcop : Nat.Coprime d 2 := by
        unfold Nat.Coprime
        have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right d 2)
        have := Nat.gcd_pos_of_pos_right d (by decide : 0 < 2)
        have : Nat.gcd d 2 ≠ 2 := fun h2 => by
          rcases (h2 ▸ Nat.gcd_dvd_left d 2 : 2 ∣ d) with ⟨_, rfl⟩; omega
        omega
      exact hcop.dvd_of_dvd_mul_right (show d ∣ 2 ^ (n + 1) * 2 from hd)

/-- Extract a member by decidable equality. Keeping the permutation provides
membership, cardinality and non-repetition facts with constructive proofs. -/
theorem perm_extract {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    by_cases he : b = a
    · subst b; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (fun h => he (eq_of_beq h))]
      exact ((ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))).cons b).trans (.swap a b _)

theorem perm_cons_erase_of_mem {α : Type} [DecidableEq α] {a : α} {xs : List α}
    (h : a ∈ xs) : xs.Perm (a :: xs.erase a) :=
  perm_extract h

theorem mem_erase_other {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (ne : a ≠ b) : a ∈ l.erase b ↔ a ∈ l := by
  by_cases hb : b ∈ l
  · have h := (perm_extract hb).mem_iff (a := a)
    simpa only [List.mem_cons, ne, false_or] using h.symm
  · rw [List.erase_of_not_mem hb]

theorem length_erase_member {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : (l.erase a).length = l.length - 1 := by
  have h := (perm_extract hm).length_eq
  simp only [List.length_cons] at h
  omega

private theorem filter_empty_of_false {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (.head _), Bool.false_eq_true, ↓reduceIte]
    exact ih fun y hy => h y (.tail _ hy)

theorem nodup_sublist_len_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha := hsub a List.mem_cons_self
    have hle := nodup_sublist_len_le as (l₂.erase a) hnd.2 fun z hz =>
      (mem_erase_other (fun heq => by subst heq; exact hnd.1 hz)).mpr
        (hsub z (List.mem_cons_of_mem a hz))
    have := length_erase_member ha
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem exists_min_nat {P : Nat → Prop} [DecidablePred P] :
    ∀ (n : Nat), P n → ∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases hfilt : (List.range n).filter (fun k => decide (P k)) with
    | nil =>
      refine ⟨n, Nat.le_refl n, hn, fun k hk hkP => ?_⟩
      have hmem : k ∈ (List.range n).filter (fun x => decide (P x)) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hkP⟩
      rw [hfilt] at hmem
      cases hmem
    | cons k _ =>
      have hkMem : k ∈ (List.range n).filter (fun x => decide (P x)) := by
        rw [hfilt]; exact List.mem_cons_self
      rw [List.mem_filter] at hkMem
      obtain ⟨m, hmk, hmP, hmMin⟩ := ih k (List.mem_range.mp hkMem.1) (of_decide_eq_true hkMem.2)
      exact ⟨m, by have := List.mem_range.mp hkMem.1; omega, hmP, hmMin⟩

theorem nodup_map_of_lt_inj {β : Type} (f : Nat → β) :
    ∀ (l : List Nat), l.Pairwise (· < ·) → (∀ i ∈ l, ∀ j ∈ l, i < j → f i ≠ f j) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hpw, hinj => by
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hfy⟩ => hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) (hpw.1 y hy) hfy.symm,
      nodup_map_of_lt_inj f xs hpw.2 (fun i hi j hj =>
        hinj i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj))⟩

theorem pairwise_lt_range : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact List.mem_range.mp ha

/-- **Constructive Proth Primality Theorem for `p61` ($2^{61} - 2^{54} + 1$)**. -/
theorem p61_isPrime (d : Nat) (hd : d ∣ p61) : d = 1 ∨ d = p61 := by
  have hpPos : 0 < p61 := by decide
  have _hdPos : 0 < d := Nat.pos_of_dvd_of_pos hd hpPos
  by_cases hd1 : d = 1
  · exact .inl hd1
  by_cases hdp : d = p61
  · exact .inr hdp
  exfalso
  rcases hd with ⟨e, he⟩
  have heGt1 : 1 < e := by
    by_cases he0 : e = 0
    · subst he0; unfold p61 at he; omega
    by_cases he1 : e = 1
    · subst he1; simp at he; exact absurd he.symm hdp
    omega
  have hSmall : ∃ q, 1 < q ∧ q < 2 ^ 31 ∧ q ∣ p61 := by
    by_cases hdSmall : d < 2 ^ 31
    · exact ⟨d, by omega, hdSmall, ⟨e, he⟩⟩
    · refine ⟨e, heGt1, Decidable.byContradiction fun heBig => ?_, ⟨d, by rw [Nat.mul_comm]; exact he⟩⟩
      have hge := Nat.mul_le_mul (show 2 ^ 31 ≤ d by omega) (show 2 ^ 31 ≤ e by omega)
      have hpLt : p61 < 2 ^ 31 * 2 ^ 31 := by decide
      omega
  rcases hSmall with ⟨q, hqGt1, hqLt31, hqDvd⟩
  have _hqGe3 : 3 ≤ q := by
    by_cases hq2 : q = 2
    · subst hq2
      rcases hqDvd with ⟨m, hm⟩
      have hodd : p61 % 2 = 1 := by decide
      rw [hm, Nat.mul_mod_right] at hodd
      contradiction
    · omega
  let a := p61Root2Pow54 % q
  have haHalf : powModSpec a (2 ^ 53) q = q - 1 := by
    rw [← powModSpec_mod_of_dvd hqDvd, p61_proth_euler]
    rcases hqDvd with ⟨m, hm⟩
    have _hmPos : 0 < m := by
      by_cases hm0 : m = 0
      · subst hm0; unfold p61 at hm; omega
      omega
    have hRewrite : p61 - 1 = (q - 1) + q * (m - 1) := by
      have : q * m = q * 1 + q * (m - 1) := by rw [← Nat.left_distrib]; congr 1; omega
      omega
    rw [hRewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have haFull : powModSpec a (2 ^ 54) q = 1 := by
    rw [show (2 : Nat) ^ 54 = (2 ^ 53) * 2 by decide, powModSpec_mul, haHalf,
        powModSpec, powModSpec, powModSpec]
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt hqGt1
    have hqm : (q - 1) % q = q - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1q, hqm, Nat.one_mul, hqm]
    have hsq : (q - 1) * (q - 1) = 1 + q * (q - 2) := by
      match q with
      | 0 | 1 | 2 => omega
      | q2 + 3 =>
        change (q2 + 2) * (q2 + 2) = 1 + (q2 + 3) * (q2 + 1)
        calc (q2 + 2) * (q2 + 2) = (q2 + 2) * (q2 + 1) + (q2 + 2) := rfl
          _ = 1 + (q2 + 3) * (q2 + 1) := by
            rw [show (q2 + 3) = (q2 + 2) + 1 from rfl, Nat.add_mul (q2 + 2) 1 (q2 + 1), Nat.one_mul]
            omega
    rw [hsq, Nat.add_mul_mod_self_left, h1q]
  obtain ⟨d₀, _, ⟨hd₀Pos, hd₀Eq1⟩, hd₀Min⟩ :=
    exists_min_nat (P := fun k => 0 < k ∧ powModSpec a k q = 1) (2 ^ 54) ⟨by decide, haFull⟩
  have hd₀Dvd : d₀ ∣ 2 ^ 54 := by
    refine ⟨2 ^ 54 / d₀, ?_⟩
    by_cases hrem0 : 2 ^ 54 % d₀ = 0
    · have := Nat.div_add_mod (2 ^ 54) d₀; omega
    · exfalso
      have h1 := haFull
      rw [(Nat.div_add_mod (2 ^ 54) d₀).symm, powModSpec_add, powModSpec_mul, hd₀Eq1,
          powModSpec_one_base, Nat.mod_eq_of_lt hqGt1, Nat.one_mul,
          Nat.mod_eq_of_lt (powModSpec_lt (by omega))] at h1
      exact hd₀Min (2 ^ 54 % d₀) (Nat.mod_lt _ hd₀Pos) ⟨Nat.pos_of_ne_zero hrem0, h1⟩
  have _hd₀Eq54 : d₀ = 2 ^ 54 := by
    rcases dvd_two_pow_dichotomy 53 hd₀Dvd with hEq | ⟨k, hk⟩
    · exact hEq
    · exfalso
      have hHalf1 : powModSpec a (2 ^ 53) q = 1 := by
        rw [hk, powModSpec_mul, hd₀Eq1, powModSpec_one_base, Nat.mod_eq_of_lt hqGt1]
      rw [haHalf] at hHalf1; omega
  let orb := (List.range (2 ^ 54)).map (fun i => powModSpec a i q)
  have horbNodup : orb.Nodup := by
    apply nodup_map_of_lt_inj _ (List.range (2 ^ 54)) (pairwise_lt_range _)
    intro i hi j hj _hij hEq
    rw [List.mem_range] at hi hj
    have hmul : (powModSpec a i q * powModSpec a (2 ^ 54 - j) q) % q =
        (powModSpec a j q * powModSpec a (2 ^ 54 - j) q) % q := by rw [hEq]
    rw [← powModSpec_add, ← powModSpec_add, show j + (2 ^ 54 - j) = 2 ^ 54 by omega, haFull] at hmul
    exact hd₀Min (i + (2 ^ 54 - j)) (by omega) ⟨by omega, hmul⟩
  have horbBounds : ∀ y ∈ orb, y ∈ (List.range q).erase 0 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hne0 : powModSpec a i q ≠ 0 := fun hz => by
      have h1 : powModSpec a (i + (2 ^ 54 - i)) q = 1 := by
        rw [show i + (2 ^ 54 - i) = 2 ^ 54 by omega, haFull]
      rw [powModSpec_add, hz, Nat.zero_mul, Nat.zero_mod] at h1; omega
    exact (mem_erase_other hne0).mpr (List.mem_range.mpr (powModSpec_lt (by omega)))
  have hLenLe := nodup_sublist_len_le orb ((List.range q).erase 0) horbNodup horbBounds
  rw [length_erase_member (List.mem_range.mpr (by omega)), List.length_range] at hLenLe
  simp only [orb, List.length_map, List.length_range] at hLenLe
  have hPowCmp : (2 : Nat) ^ 31 < 2 ^ 54 := by decide
  omega

theorem p61_dvd_mul {a b : Nat} (h : p61 ∣ a * b) : p61 ∣ a ∨ p61 ∣ b := by
  by_cases ha : a % p61 = 0
  · exact .inl (Nat.dvd_of_mod_eq_zero ha)
  · right
    have hnot : ¬ (p61 ∣ a) := fun ⟨k, hk⟩ => ha (by rw [hk, Nat.mul_mod_right])
    have hcop : Nat.Coprime p61 a :=
      (p61_isPrime _ (Nat.gcd_dvd_left p61 a)).resolve_right
        fun hp => hnot (hp ▸ Nat.gcd_dvd_right p61 a)
    exact hcop.dvd_of_dvd_mul_left h

/-- Canonical element of $\mathbb{F}_{p_{61}}$. -/
structure Fp61 where
  val : Nat
  isLt : val < p61
  deriving Repr

abbrev instDecidableEqFp61 : DecidableEq Fp61 := fun a b =>
  if h : a.val = b.val then
    isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else
    isFalse (fun heq => h (congrArg Fp61.val heq))
attribute [instance] instDecidableEqFp61

namespace Fp61

theorem ext {a b : Fp61} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

def ofNat (n : Nat) : Fp61 := ⟨n % p61, Nat.mod_lt n (by decide)⟩
def zero : Fp61 := ⟨0, by decide⟩
def one : Fp61 := ⟨1, by decide⟩
def add (a b : Fp61) : Fp61 := ⟨(a.val + b.val) % p61, Nat.mod_lt _ (by decide)⟩
def sub (a b : Fp61) : Fp61 := ⟨(a.val + p61 - b.val) % p61, Nat.mod_lt _ (by decide)⟩
def neg (a : Fp61) : Fp61 := sub zero a
def mul (a b : Fp61) : Fp61 := ⟨(a.val * b.val) % p61, Nat.mod_lt _ (by decide)⟩

theorem add_val (a b : Fp61) : (add a b).val = (a.val + b.val) % p61 := rfl
theorem sub_val (a b : Fp61) : (sub a b).val = (a.val + p61 - b.val) % p61 := rfl
theorem neg_val (a : Fp61) : (neg a).val = (p61 - a.val) % p61 := by
  simp [neg, sub, zero]
theorem mul_val (a b : Fp61) : (mul a b).val = (a.val * b.val) % p61 := rfl

theorem ofNat_add (x y : Nat) : ofNat (x + y) = add (ofNat x) (ofNat y) := by
  apply ext; simp [ofNat, add, Nat.add_mod]

abbrev instCommRingOps : CommRingOps Fp61 where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  sub := sub
attribute [instance] instCommRingOps

theorem ofNat_add_ring (x y : Nat) : ofNat (x + y) = CommRingOps.add (ofNat x) (ofNat y) :=
  ofNat_add x y

instance : LawfulCommRing Fp61 where
  add_assoc a b c := by
    apply ext
    simp only [CommRingOps.add, add_val, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  add_comm a b := by
    apply ext
    simp only [CommRingOps.add, add_val, Nat.add_comm]
  zero_add a := by
    apply ext
    simp only [CommRingOps.add, CommRingOps.zero, add_val, zero, Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply ext
    simp only [CommRingOps.add, CommRingOps.zero, add_val, zero, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply ext
    simp only [CommRingOps.add, CommRingOps.neg, CommRingOps.zero, add_val, neg_val, zero]
    by_cases ha0 : a.val = 0
    · simp [ha0]
    · have haLt := a.isLt
      rw [Nat.mod_eq_of_lt (by omega : p61 - a.val < p61),
          show p61 - a.val + a.val = p61 by omega, Nat.mod_self]
  sub_eq_add_neg a b := by
    apply ext
    simp only [CommRingOps.sub, CommRingOps.add, CommRingOps.neg, sub_val, add_val, neg_val]
    have hbLt := b.isLt
    by_cases hb0 : b.val = 0
    · simp [hb0, Nat.add_mod_right]
    · rw [Nat.mod_eq_of_lt (by omega : p61 - b.val < p61),
          show a.val + p61 - b.val = a.val + (p61 - b.val) by omega]
  mul_assoc a b c := by
    apply ext
    simp only [CommRingOps.mul, mul_val, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply ext
    simp only [CommRingOps.mul, mul_val, Nat.mul_comm]
  one_mul a := by
    apply ext
    simp only [CommRingOps.mul, CommRingOps.one, mul_val, one, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply ext
    simp only [CommRingOps.mul, CommRingOps.one, mul_val, one, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply ext
    simp only [CommRingOps.mul, CommRingOps.add, mul_val, add_val]
    rw [Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod, Nat.left_distrib, Nat.add_mod]
  right_distrib a b c := by
    apply ext
    simp only [CommRingOps.mul, CommRingOps.add, mul_val, add_val]
    rw [Nat.mul_mod _ c.val, Nat.mod_mod, ← Nat.mul_mod, Nat.right_distrib, Nat.add_mod]

instance : LawfulIntegralDomain Fp61 where
  zero_ne_one h := by
    have hv := congrArg Fp61.val h
    simp [CommRingOps.zero, CommRingOps.one, zero, one] at hv
  mul_eq_zero a b h := by
    have hv : (mul a b).val = 0 := congrArg Fp61.val h
    rw [mul_val] at hv
    rcases p61_dvd_mul (Nat.dvd_of_mod_eq_zero hv) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; apply ext; have := a.isLt
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; exact hk
      · have := Nat.mul_le_mul_left p61 (show 1 ≤ k by omega); omega
    · right; apply ext; have := b.isLt
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; exact hk
      · have := Nat.mul_le_mul_left p61 (show 1 ≤ k by omega); omega

def extGcd (m n : Nat) : Int × Int :=
  if _hm : m = 0 then (0, 1)
  else let (u, v) := extGcd (n % m) m; (v - (n / m : Nat) * u, u)
termination_by m
decreasing_by exact Nat.mod_lt n (Nat.pos_of_ne_zero _hm)

theorem extGcd_bezout (m n : Nat) :
    (m : Int) * (extGcd m n).1 + (n : Int) * (extGcd m n).2 = (Nat.gcd m n : Int) := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    rw [extGcd.eq_def]
    by_cases hm : m = 0
    · subst hm; simp [Nat.gcd_zero_left]
    simp only [hm, ↓reduceDIte]
    rw [Nat.gcd_rec m n, ← ih (n % m) (Nat.mod_lt n (Nat.pos_of_ne_zero hm)) m]
    let u := (extGcd (n % m) m).1
    let v := (extGcd (n % m) m).2
    change (m : Int) * (v - (n / m : Nat) * u) + (n : Int) * u =
      ((n % m : Nat) : Int) * u + (m : Int) * v
    have hdivInt : (m : Int) * ((n / m : Nat) : Int) + ((n % m : Nat) : Int) = (n : Int) := by
      exact_mod_cast Nat.div_add_mod n m
    rw [Int.mul_sub, ← Int.mul_assoc, ← hdivInt, Int.add_mul]
    let mqu := (m : Int) * ((n / m : Nat) : Int) * u
    change (m : Int) * v - mqu + (mqu + ((n % m : Nat) : Int) * u) =
      ((n % m : Nat) : Int) * u + (m : Int) * v
    omega

def inv (a : Fp61) : Fp61 :=
  if a.val = 0 then zero
  else ofNat (Int.toNat ((extGcd a.val p61).1 % (p61 : Int)))

theorem mul_inv_cancel (a : Fp61) (hne : a ≠ zero) : mul a (inv a) = one := by
  have ha0 : a.val ≠ 0 := fun hz => hne (ext hz)
  apply ext
  rw [mul_val]; unfold inv
  simp only [ha0, ↓reduceIte, ofNat, one]
  let u := (extGcd a.val p61).1
  let v := (extGcd a.val p61).2
  have hgcd : Nat.gcd a.val p61 = 1 :=
    (p61_isPrime _ (Nat.gcd_dvd_right a.val p61)).resolve_right fun hp =>
      Nat.not_le_of_lt a.isLt (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (hp ▸ Nat.gcd_dvd_left a.val p61))
  have hbez := extGcd_bezout a.val p61
  rw [hgcd] at hbez
  have humodNonneg : 0 ≤ u % (p61 : Int) := Int.emod_nonneg u (by decide)
  have _humodLt : u % (p61 : Int) < (p61 : Int) := Int.emod_lt_of_pos u (by decide)
  let rNat := Int.toNat (u % (p61 : Int))
  have hrInt : (rNat : Int) = u % (p61 : Int) := Int.toNat_of_nonneg humodNonneg
  rw [Nat.mod_eq_of_lt (by omega : rNat < p61)]
  have hdivU := Int.mul_ediv_add_emod u (p61 : Int)
  have hprodMod : ((a.val * rNat : Nat) : Int) % (p61 : Int) = 1 := by
    rw [Int.natCast_mul, hrInt]
    let k := (a.val : Int) * (u / (p61 : Int)) + v
    have hEq1 : (a.val : Int) * (u % (p61 : Int)) + (p61 : Int) * k = 1 := by
      have h1 : (a.val : Int) * (u % (p61 : Int)) +
          (a.val : Int) * ((p61 : Int) * (u / (p61 : Int))) = (a.val : Int) * u := by
        rw [← Int.mul_add, Int.add_comm (u % _), hdivU]
      calc (a.val : Int) * (u % (p61 : Int)) +
             (p61 : Int) * ((a.val : Int) * (u / (p61 : Int)) + v)
        _ = (a.val : Int) * (u % (p61 : Int)) +
            ((a.val : Int) * ((p61 : Int) * (u / (p61 : Int))) + (p61 : Int) * v) := by
          rw [Int.mul_add, ← Int.mul_assoc (p61 : Int) (a.val : Int),
              Int.mul_comm (p61 : Int) (a.val : Int), Int.mul_assoc]
        _ = (a.val : Int) * u + (p61 : Int) * v := by rw [← Int.add_assoc, h1]
        _ = 1 := hbez
    rw [show (a.val : Int) * (u % (p61 : Int)) = 1 + (p61 : Int) * (-k) by rw [Int.mul_neg]; omega,
        Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by decide) (by decide)
  rw [← Int.natCast_emod] at hprodMod
  exact Int.ofNat.inj hprodMod

instance : LawfulField Fp61 where
  inv := inv
  inv_zero := by change inv zero = zero; unfold inv; rfl
  mul_inv_cancel := mul_inv_cancel

end Fp61

theorem natToRing_fp61 (n : Nat) : natToRing (R := Fp61) n = Fp61.ofNat n := by
  induction n with
  | zero => apply Fp61.ext; rfl
  | succ k ih =>
    simp only [natToRing, ih]
    have h1 : (CommRingOps.one : Fp61) = Fp61.ofNat 1 := by apply Fp61.ext; decide
    rw [h1]
    change Fp61.add (Fp61.ofNat 1) (Fp61.ofNat k) = Fp61.ofNat (k + 1)
    rw [← Fp61.ofNat_add, Nat.add_comm]

/-! ## 3. Univariate Polynomials, Ruffini Division & Schwartz–Zippel -/

structure UniPoly (R : Type) where
  coeffs : List R
  deriving DecidableEq, Repr

namespace UniPoly

def evalCoeffs {R : Type} [CommRingOps R] : List R → R → R
  | [], _ => CommRingOps.zero
  | c :: cs, x => CommRingOps.add c (CommRingOps.mul x (evalCoeffs cs x))

def eval {R : Type} [CommRingOps R] (p : UniPoly R) (x : R) : R :=
  evalCoeffs p.coeffs x

def addCoeffs {R : Type} [CommRingOps R] : List R → List R → List R
  | [], qs => qs
  | ps, [] => ps
  | c :: cs, d :: ds => CommRingOps.add c d :: addCoeffs cs ds

def subCoeffs {R : Type} [CommRingOps R] : List R → List R → List R
  | [], ds => ds.map CommRingOps.neg
  | c :: cs, [] => c :: cs
  | c :: cs, d :: ds => CommRingOps.sub c d :: subCoeffs cs ds

def add {R : Type} [CommRingOps R] (p q : UniPoly R) : UniPoly R := ⟨addCoeffs p.coeffs q.coeffs⟩
def sub {R : Type} [CommRingOps R] (p q : UniPoly R) : UniPoly R := ⟨subCoeffs p.coeffs q.coeffs⟩
def scale {R : Type} [CommRingOps R] (s : R) (p : UniPoly R) : UniPoly R := ⟨p.coeffs.map (CommRingOps.mul s)⟩

def mulCoeffs {R : Type} [CommRingOps R] : List R → List R → List R
  | [], _ => []
  | c :: cs, qs => addCoeffs (qs.map (CommRingOps.mul c)) (CommRingOps.zero :: mulCoeffs cs qs)

def mul {R : Type} [CommRingOps R] (p q : UniPoly R) : UniPoly R := ⟨mulCoeffs p.coeffs q.coeffs⟩

theorem addCoeffs_length_le {R : Type} [CommRingOps R] :
    ∀ (ps qs : List R), (addCoeffs ps qs).length ≤ max ps.length qs.length
  | [], _ => by simp [addCoeffs]
  | _ :: _, [] => by simp [addCoeffs]
  | _ :: cs, _ :: ds => by
    have ih := addCoeffs_length_le cs ds
    simp only [addCoeffs, List.length_cons]; omega

theorem subCoeffs_length_le {R : Type} [CommRingOps R] :
    ∀ (cs ds : List R), (subCoeffs cs ds).length ≤ max cs.length ds.length
  | [], ds => by simp [subCoeffs]
  | _ :: cs, [] => by simp [subCoeffs]
  | _ :: cs, _ :: ds => by
    have ih := subCoeffs_length_le cs ds
    simp only [subCoeffs, List.length_cons]; omega

theorem mulCoeffs_length_le {R : Type} [CommRingOps R] :
    ∀ {ps qs : List R} {A B : Nat},
      ps.length ≤ A → qs.length ≤ B + 1 → (mulCoeffs ps qs).length ≤ A + B
  | [], _, _, _, _, _ => Nat.zero_le _
  | _ :: _, _, 0, _, hA, _ => by simp at hA
  | c :: cs, qs, A + 1, _, hA, hB => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hA
    have hadd := addCoeffs_length_le (qs.map (CommRingOps.mul c)) (CommRingOps.zero :: mulCoeffs cs qs)
    have ih := mulCoeffs_length_le hA hB
    simp only [List.length_map, List.length_cons] at hadd
    simp only [mulCoeffs]; omega

theorem evalCoeffs_add {R : Type} [LawfulCommRing R] :
    ∀ (ps qs : List R) (x : R),
      evalCoeffs (addCoeffs ps qs) x = CommRingOps.add (evalCoeffs ps x) (evalCoeffs qs x)
  | [], _, _ => by simp [addCoeffs, evalCoeffs, LawfulCommRing.zero_add]
  | _ :: _, [], _ => by simp [addCoeffs, evalCoeffs, LawfulCommRing.add_zero]
  | _ :: cs, _ :: ds, x => by
    simp only [addCoeffs, evalCoeffs, evalCoeffs_add cs ds x,
      LawfulCommRing.left_distrib, LawfulCommRing.add_add_add_comm]

theorem eval_add {R : Type} [LawfulCommRing R] (p q : UniPoly R) (x : R) :
    (p.add q).eval x = CommRingOps.add (p.eval x) (q.eval x) :=
  evalCoeffs_add p.coeffs q.coeffs x

private theorem evalCoeffs_map_neg {R : Type} [LawfulCommRing R] (x : R) :
    ∀ ds : List R, evalCoeffs (ds.map CommRingOps.neg) x = CommRingOps.neg (evalCoeffs ds x)
  | [] => by simp [evalCoeffs, LawfulCommRing.neg_zero]
  | d :: ds => by
    simp only [List.map_cons, evalCoeffs, evalCoeffs_map_neg x ds,
      LawfulCommRing.mul_neg, LawfulCommRing.neg_add]

theorem evalCoeffs_sub {R : Type} [LawfulCommRing R] :
    ∀ (ps qs : List R) (x : R),
      evalCoeffs (subCoeffs ps qs) x = CommRingOps.sub (evalCoeffs ps x) (evalCoeffs qs x)
  | [], qs, x => by
    simp [subCoeffs, evalCoeffs_map_neg, evalCoeffs, LawfulCommRing.zero_sub]
  | c :: cs, [], x => by
    simp [subCoeffs, evalCoeffs, LawfulCommRing.sub_zero]
  | c :: cs, d :: ds, x => by
    simp only [subCoeffs, evalCoeffs, evalCoeffs_sub cs ds x,
      LawfulCommRing.mul_sub, LawfulCommRing.add_sub_sub_comm]

theorem eval_sub {R : Type} [LawfulCommRing R] (p q : UniPoly R) (x : R) :
    (p.sub q).eval x = CommRingOps.sub (p.eval x) (q.eval x) :=
  evalCoeffs_sub p.coeffs q.coeffs x

theorem evalCoeffs_scale {R : Type} [LawfulCommRing R] (s x : R) :
    ∀ ps : List R, evalCoeffs (ps.map (CommRingOps.mul s)) x = CommRingOps.mul s (evalCoeffs ps x)
  | [] => by simp [evalCoeffs, LawfulCommRing.mul_zero]
  | _ :: cs => by
    simp only [List.map_cons, evalCoeffs, evalCoeffs_scale s x cs, LawfulCommRing.left_distrib]
    congr 1
    rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm x s, LawfulCommRing.mul_assoc]

theorem eval_scale {R : Type} [LawfulCommRing R] (s : R) (p : UniPoly R) (x : R) :
    (p.scale s).eval x = CommRingOps.mul s (p.eval x) :=
  evalCoeffs_scale s x p.coeffs

theorem evalCoeffs_mul {R : Type} [LawfulCommRing R] :
    ∀ (ps qs : List R) (x : R),
      evalCoeffs (mulCoeffs ps qs) x = CommRingOps.mul (evalCoeffs ps x) (evalCoeffs qs x)
  | [], _, _ => by simp [mulCoeffs, evalCoeffs, LawfulCommRing.zero_mul]
  | _ :: cs, qs, x => by
    simp only [mulCoeffs, evalCoeffs_add, evalCoeffs_scale, evalCoeffs,
      evalCoeffs_mul cs qs x, LawfulCommRing.zero_add, LawfulCommRing.right_distrib, LawfulCommRing.mul_assoc]

theorem eval_mul {R : Type} [LawfulCommRing R] (p q : UniPoly R) (x : R) :
    (p.mul q).eval x = CommRingOps.mul (p.eval x) (q.eval x) :=
  evalCoeffs_mul p.coeffs q.coeffs x

theorem evalCoeffs_eq_zero_of_all_zero {R : Type} [LawfulCommRing R] (x : R) :
    ∀ (cs : List R), (∀ c ∈ cs, c = CommRingOps.zero) → evalCoeffs cs x = CommRingOps.zero
  | [], _ => rfl
  | c :: cs, hz => by
    simp only [evalCoeffs, hz c List.mem_cons_self,
      evalCoeffs_eq_zero_of_all_zero x cs (fun y hy => hz y (List.mem_cons_of_mem c hy)),
      LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

end UniPoly

def mulLinFactorAux {R : Type} [CommRingOps R] (prev a : R) : List R → List R
  | [] => [prev]
  | c :: cs => CommRingOps.sub prev (CommRingOps.mul a c) :: mulLinFactorAux c a cs

def mulLinFactor {R : Type} [CommRingOps R] (a : R) (p : UniPoly R) : UniPoly R :=
  ⟨mulLinFactorAux CommRingOps.zero a p.coeffs⟩

theorem mulLinFactorAux_length {R : Type} [CommRingOps R] (prev a : R) :
    ∀ cs : List R, (mulLinFactorAux prev a cs).length = cs.length + 1
  | [] => rfl
  | _ :: cs => by simp [mulLinFactorAux, mulLinFactorAux_length _ a cs]

theorem mulLinFactor_length {R : Type} [CommRingOps R] (a : R) (p : UniPoly R) :
    (mulLinFactor a p).coeffs.length = p.coeffs.length + 1 :=
  mulLinFactorAux_length CommRingOps.zero a p.coeffs

theorem evalCoeffs_mulLinFactorAux {R : Type} [LawfulCommRing R] (a x : R) :
    ∀ (cs : List R) (prev : R),
      UniPoly.evalCoeffs (mulLinFactorAux prev a cs) x =
        CommRingOps.add prev (CommRingOps.mul (CommRingOps.sub x a) (UniPoly.evalCoeffs cs x))
  | [], prev => by
    simp [mulLinFactorAux, UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | c :: cs, prev => by
    simp only [mulLinFactorAux, UniPoly.evalCoeffs, evalCoeffs_mulLinFactorAux a x cs c]
    rw [LawfulCommRing.left_distrib, ← LawfulCommRing.add_assoc]
    have hhead : CommRingOps.add (CommRingOps.sub prev (CommRingOps.mul a c)) (CommRingOps.mul x c) =
        CommRingOps.add prev (CommRingOps.mul (CommRingOps.sub x a) c) := by
      rw [LawfulCommRing.sub_mul, LawfulCommRing.sub_eq_add_neg prev _,
          LawfulCommRing.add_assoc, LawfulCommRing.add_comm (CommRingOps.neg (CommRingOps.mul a c)),
          ← LawfulCommRing.sub_eq_add_neg]
    have htail : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub x a) (UniPoly.evalCoeffs cs x)) =
        CommRingOps.mul (CommRingOps.sub x a) (CommRingOps.mul x (UniPoly.evalCoeffs cs x)) := by
      rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm x (CommRingOps.sub x a), LawfulCommRing.mul_assoc]
    rw [hhead, htail, LawfulCommRing.add_assoc, ← LawfulCommRing.left_distrib]

theorem eval_mulLinFactor {R : Type} [LawfulCommRing R] (a : R) (p : UniPoly R) (x : R) :
    (mulLinFactor a p).eval x = CommRingOps.mul (CommRingOps.sub x a) (p.eval x) := by
  unfold mulLinFactor UniPoly.eval
  rw [evalCoeffs_mulLinFactorAux, LawfulCommRing.zero_add]

theorem mulLinFactorAux_inj_of_len {R : Type} [LawfulCommRing R] (a : R) :
    ∀ {cs₁ cs₂ : List R} {prev₁ prev₂ : R},
      cs₁.length = cs₂.length →
      mulLinFactorAux prev₁ a cs₁ = mulLinFactorAux prev₂ a cs₂ → prev₁ = prev₂ ∧ cs₁ = cs₂
  | [], [], _, _, _, h => by simp only [mulLinFactorAux, List.cons.injEq] at h; exact ⟨h.1, rfl⟩
  | c₁ :: cs₁, c₂ :: cs₂, _, _, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [mulLinFactorAux, List.cons.injEq] at h
    obtain ⟨hc, hcs⟩ := mulLinFactorAux_inj_of_len a hlen h.2
    subst hc hcs
    have h1 := congrArg (fun z => CommRingOps.add z (CommRingOps.mul a c₁)) h.1
    rw [LawfulCommRing.sub_add_cancel, LawfulCommRing.sub_add_cancel] at h1
    exact ⟨h1, rfl⟩

theorem mulLinFactor_injective {R : Type} [LawfulCommRing R] (a : R) {p q : UniPoly R}
    (h : mulLinFactor a p = mulLinFactor a q) : p = q := by
  have hc : mulLinFactorAux CommRingOps.zero a p.coeffs = mulLinFactorAux CommRingOps.zero a q.coeffs :=
    congrArg UniPoly.coeffs h
  have hlenEq := congrArg List.length hc
  rw [mulLinFactorAux_length, mulLinFactorAux_length] at hlenEq
  obtain ⟨_, hcs⟩ := mulLinFactorAux_inj_of_len a (Nat.succ.inj hlenEq) hc
  cases p; cases q; simp only at hcs; subst hcs; rfl

private theorem sub_sub_cancel_add {R : Type} [LawfulCommRing R] (x y z : R) :
    CommRingOps.sub x (CommRingOps.sub y z) = CommRingOps.add (CommRingOps.sub x y) z := by
  apply LawfulCommRing.add_left_cancel (a := CommRingOps.sub y z)
  rw [LawfulCommRing.add_sub_cancel_left]
  rw [← LawfulCommRing.add_assoc, LawfulCommRing.add_comm (CommRingOps.sub y z) (CommRingOps.sub x y),
      LawfulCommRing.add_assoc, LawfulCommRing.sub_add_cancel, LawfulCommRing.sub_add_cancel]

private theorem sub_right_comm {R : Type} [LawfulCommRing R] (x y z : R) :
    CommRingOps.sub (CommRingOps.sub x y) z = CommRingOps.sub (CommRingOps.sub x z) y := by
  rw [LawfulCommRing.sub_eq_add_neg (CommRingOps.sub x y) z, LawfulCommRing.sub_eq_add_neg x y,
      LawfulCommRing.add_assoc, LawfulCommRing.add_comm (CommRingOps.neg y) (CommRingOps.neg z),
      ← LawfulCommRing.add_assoc, ← LawfulCommRing.sub_eq_add_neg, ← LawfulCommRing.sub_eq_add_neg]

private theorem mulLinFactorAux_comm_gen {R : Type} [LawfulCommRing R] (a b : R) :
    ∀ (cs : List R) (prev pA pB : R),
      CommRingOps.sub pA (CommRingOps.mul a prev) = CommRingOps.sub pB (CommRingOps.mul b prev) →
      mulLinFactorAux pA a (mulLinFactorAux prev b cs) = mulLinFactorAux pB b (mulLinFactorAux prev a cs)
  | [], _, _, _, hInv => by simp only [mulLinFactorAux, List.cons.injEq, and_true]; exact hInv
  | c :: cs, prev, pA, pB, hInv => by
    simp only [mulLinFactorAux, List.cons.injEq]
    refine ⟨?_, mulLinFactorAux_comm_gen a b cs c
      (CommRingOps.sub prev (CommRingOps.mul b c)) (CommRingOps.sub prev (CommRingOps.mul a c))
      (sub_right_comm prev (CommRingOps.mul b c) (CommRingOps.mul a c))⟩
    rw [LawfulCommRing.mul_sub, LawfulCommRing.mul_sub, sub_sub_cancel_add, sub_sub_cancel_add,
        hInv, ← LawfulCommRing.mul_assoc a b c, LawfulCommRing.mul_comm a b, LawfulCommRing.mul_assoc]

theorem mulLinFactor_comm {R : Type} [LawfulCommRing R] (a b : R) (p : UniPoly R) :
    mulLinFactor a (mulLinFactor b p) = mulLinFactor b (mulLinFactor a p) := by
  unfold mulLinFactor; congr 1; apply mulLinFactorAux_comm_gen
  rw [LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]

def divByLinearAux {R : Type} [CommRingOps R] (r c : R) : List R → List R × R
  | [] => ([], c)
  | c' :: cs =>
    let (q, rem) := divByLinearAux r c' cs
    (rem :: q, CommRingOps.add c (CommRingOps.mul r rem))

theorem divByLinearAux_len {R : Type} [CommRingOps R] (r : R) :
    ∀ (c : R) (cs : List R), (divByLinearAux r c cs).1.length = cs.length
  | _, [] => rfl
  | _, c' :: cs => by simp [divByLinearAux, divByLinearAux_len r c' cs]

theorem divByLinearAux_rem {R : Type} [LawfulCommRing R] (r : R) :
    ∀ (c : R) (cs : List R), (divByLinearAux r c cs).2 = UniPoly.evalCoeffs (c :: cs) r
  | _, [] => by simp [divByLinearAux, UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | _, c' :: cs => by simp [divByLinearAux, UniPoly.evalCoeffs, divByLinearAux_rem r c' cs]

theorem divByLinearAux_spec {R : Type} [LawfulCommRing R] (r : R) :
    ∀ (c : R) (cs : List R),
      mulLinFactorAux (divByLinearAux r c cs).2 r (divByLinearAux r c cs).1 = c :: cs
  | _, [] => rfl
  | c, c' :: cs => by
    simp only [divByLinearAux, mulLinFactorAux, divByLinearAux_spec r c' cs, List.cons.injEq, and_true]
    apply LawfulCommRing.add_left_cancel (a := CommRingOps.mul r (divByLinearAux r c' cs).2)
    rw [LawfulCommRing.add_sub_cancel_left, LawfulCommRing.add_comm]

private theorem mulLinFactorAux_all_zero {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (cs : List R) (prev : R),
      prev = CommRingOps.zero → (∀ c ∈ cs, c = CommRingOps.zero) →
      ∀ z ∈ mulLinFactorAux prev a cs, z = CommRingOps.zero
  | [], _, hp, _, z, hz => by simp [mulLinFactorAux, hp] at hz; exact hz
  | c :: cs, _, hp, hcs, z, hz => by
    have hc0 : c = CommRingOps.zero := hcs c List.mem_cons_self
    rcases List.mem_cons.mp hz with rfl | htail
    · rw [hp, hc0, LawfulCommRing.mul_zero, LawfulCommRing.sub_self]
    · exact mulLinFactorAux_all_zero a cs c hc0 (fun y hy => hcs y (List.mem_cons_of_mem c hy)) z htail

theorem exists_ne_zero_of_all_false {R : Type} [CommRingOps R] [DecidableEq R] :
    ∀ (l : List R), l.all (fun c => decide (c = CommRingOps.zero)) = false → ∃ c ∈ l, c ≠ CommRingOps.zero
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    rcases h with hne | hrest
    · exact ⟨x, List.mem_cons_self, hne⟩
    · obtain ⟨c, hc, hne⟩ := exists_ne_zero_of_all_false xs hrest
      exact ⟨c, List.mem_cons_of_mem x hc, hne⟩

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | _ :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter p hnd.2⟩
    · exact nodup_filter p hnd.2

/-- **Constructive Univariate Schwartz–Zippel Root Bound (`schwartzZippel_roots_le_deg`)**. -/
theorem schwartzZippel_roots_le_deg {R : Type} [LawfulIntegralDomain R] [DecidableEq R] :
    ∀ (d : Nat) (p : UniPoly R) (S : List R),
      S.Nodup → p.coeffs.length ≤ d + 1 → (∃ c ∈ p.coeffs, c ≠ CommRingOps.zero) →
      (S.filter fun r => decide (p.eval r = CommRingOps.zero)).length ≤ d
  | 0, ⟨cs⟩, S, _, hlen, ⟨c, hcMem, hcNe⟩ => by
    cases cs with
    | nil => cases hcMem
    | cons _ tl =>
      cases tl with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.mem_singleton] at hcMem; subst hcMem
        have hnone : S.filter (fun r => decide ((⟨[c]⟩ : UniPoly R).eval r = CommRingOps.zero)) = [] := by
          apply filter_empty_of_false; intro r _
          simp [UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero, hcNe]
        rw [hnone]; exact Nat.zero_le _
  | d + 1, ⟨cs⟩, S, hnd, hlen, hnz => by
    let pred : R → Bool := fun r => decide ((⟨cs⟩ : UniPoly R).eval r = CommRingOps.zero)
    cases hroots : S.filter pred with
    | nil => exact Nat.zero_le _
    | cons r₀ restRoots =>
      have hr₀Mem : r₀ ∈ S.filter pred := by rw [hroots]; exact List.mem_cons_self
      have hr₀Eval : (⟨cs⟩ : UniPoly R).eval r₀ = CommRingOps.zero :=
        of_decide_eq_true (List.mem_filter.mp hr₀Mem).2
      cases cs with
      | nil => rcases hnz with ⟨_, hm, _⟩; cases hm
      | cons c₀ csTail =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
        let q : UniPoly R := ⟨(divByLinearAux r₀ c₀ csTail).1⟩
        have hfCoeffs : mulLinFactorAux CommRingOps.zero r₀ q.coeffs = c₀ :: csTail := by
          change mulLinFactorAux CommRingOps.zero r₀ (divByLinearAux r₀ c₀ csTail).1 = c₀ :: csTail
          rw [← (show (divByLinearAux r₀ c₀ csTail).2 = CommRingOps.zero by
            rw [divByLinearAux_rem]; exact hr₀Eval)]
          exact divByLinearAux_spec r₀ c₀ csTail
        have hFactor : mulLinFactor r₀ q = ⟨c₀ :: csTail⟩ := congrArg UniPoly.mk hfCoeffs
        have hqLen : q.coeffs.length ≤ d + 1 := by unfold q; rw [divByLinearAux_len]; exact hlen
        have hqNz : ∃ c' ∈ q.coeffs, c' ≠ CommRingOps.zero := by
          cases hqb : q.coeffs.all (fun y => decide (y = CommRingOps.zero)) with
          | false => exact exists_ne_zero_of_all_false q.coeffs hqb
          | true =>
            exfalso; rcases hnz with ⟨c, hcMem, hcNe⟩
            have hcAll := mulLinFactorAux_all_zero r₀ q.coeffs CommRingOps.zero rfl
              (fun y hy => of_decide_eq_true (List.all_eq_true.mp hqb y hy))
            rw [hfCoeffs] at hcAll; exact hcNe (hcAll c hcMem)
        have hRootsNd : (r₀ :: restRoots).Nodup := hroots ▸ nodup_filter pred hnd
        rw [List.nodup_cons] at hRootsNd
        have hSub : ∀ r ∈ restRoots, r ∈ (S.erase r₀).filter (fun x => decide (q.eval x = CommRingOps.zero)) := by
          intro r hr
          have hrInFilter : r ∈ S.filter pred := by rw [hroots]; exact List.mem_cons_of_mem r₀ hr
          rw [List.mem_filter] at hrInFilter ⊢
          have hrNe : r ≠ r₀ := fun heq => hRootsNd.1 (heq ▸ hr)
          refine ⟨(mem_erase_other hrNe).mpr hrInFilter.1, decide_eq_true ?_⟩
          have h0 : (mulLinFactor r₀ q).eval r = CommRingOps.zero := by
            rw [hFactor]; exact of_decide_eq_true hrInFilter.2
          rw [eval_mulLinFactor] at h0
          exact (LawfulIntegralDomain.mul_eq_zero _ _ h0).resolve_left
            fun hsub0 => hrNe ((LawfulIntegralDomain.sub_eq_zero_iff r r₀).mp hsub0)
        have hRestLe := nodup_sublist_len_le restRoots _ hRootsNd.2 hSub
        have ih := schwartzZippel_roots_le_deg d q (S.erase r₀) (hnd.erase r₀) hqLen hqNz
        simp only [List.length_cons]; omega

theorem all_zero_of_roots_gt_deg {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (d : Nat) (p : UniPoly R) (S : List R)
    (hS : S.Nodup) (hlen : p.coeffs.length ≤ d + 1)
    (hgt : d < (S.filter fun r => decide (p.eval r = CommRingOps.zero)).length) :
    ∀ c ∈ p.coeffs, c = CommRingOps.zero := by
  cases hb : p.coeffs.all (fun c => decide (c = CommRingOps.zero)) with
  | true => exact fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc)
  | false =>
    exfalso
    have hle := schwartzZippel_roots_le_deg d p S hS hlen (exists_ne_zero_of_all_false _ hb)
    omega

/-! ## 4. `LinMem` Characteristic Polynomials & Multiset Permutation Soundness -/

def charPoly {R : Type} [CommRingOps R] : List R → UniPoly R
  | [] => ⟨[CommRingOps.one]⟩
  | a :: as => mulLinFactor a (charPoly as)

@[simp] theorem charPoly_nil (R : Type) [CommRingOps R] :
    charPoly ([] : List R) = ⟨[CommRingOps.one]⟩ := rfl
@[simp] theorem charPoly_cons {R : Type} [CommRingOps R] (a : R) (as : List R) :
    charPoly (a :: as) = mulLinFactor a (charPoly as) := rfl

theorem charPoly_length {R : Type} [CommRingOps R] :
    ∀ as : List R, (charPoly as).coeffs.length = as.length + 1
  | [] => rfl
  | _ :: as => by simp [charPoly, mulLinFactor, mulLinFactorAux_length, charPoly_length as]

theorem charPoly_eval_eq_zero_iff {R : Type} [LawfulIntegralDomain R] (x : R) :
    ∀ as : List R, (charPoly as).eval x = CommRingOps.zero ↔ x ∈ as
  | [] => by
    simp [charPoly, UniPoly.eval, UniPoly.evalCoeffs,
      LawfulCommRing.mul_zero, LawfulCommRing.add_zero, Ne.symm LawfulIntegralDomain.zero_ne_one]
  | a :: as => by
    rw [charPoly, eval_mulLinFactor, LawfulIntegralDomain.mul_eq_zero_iff,
        LawfulIntegralDomain.sub_eq_zero_iff, charPoly_eval_eq_zero_iff x as, List.mem_cons]

theorem charPoly_eval_ne_zero_of_not_mem {R : Type} [LawfulIntegralDomain R] {x : R} {as : List R}
    (h : x ∉ as) : (charPoly as).eval x ≠ CommRingOps.zero :=
  fun hz => h ((charPoly_eval_eq_zero_iff x as).mp hz)

theorem charPoly_perm {R : Type} [LawfulCommRing R] {as bs : List R} (h : as.Perm bs) :
    charPoly as = charPoly bs := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (mulLinFactor x) ih
  | swap x y l => exact mulLinFactor_comm y x (charPoly l)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Exact Algebraic Multiset Equivalence (`charPoly_eq_iff_perm`)**. -/
theorem charPoly_eq_iff_perm {R : Type} [LawfulIntegralDomain R] [DecidableEq R] :
    ∀ (as bs : List R), charPoly as = charPoly bs ↔ as.Perm bs
  | [], bs =>
    ⟨fun h => by
      have hlen := congrArg (fun p => p.coeffs.length) h
      rw [charPoly_length, charPoly_length] at hlen
      cases bs with
      | nil => exact .nil
      | cons _ _ => exact False.elim (Nat.noConfusion (Nat.succ.inj hlen)), charPoly_perm⟩
  | a :: as, bs =>
    ⟨fun h => by
      have haEval : (charPoly bs).eval a = CommRingOps.zero := by
        rw [← h, charPoly, eval_mulLinFactor, LawfulCommRing.sub_self, LawfulCommRing.zero_mul]
      have hPermErase : bs.Perm (a :: bs.erase a) :=
        perm_extract ((charPoly_eval_eq_zero_iff a bs).mp haEval)
      rw [charPoly, charPoly_perm hPermErase] at h
      exact ((charPoly_eq_iff_perm as (bs.erase a)).mp (mulLinFactor_injective a h)).cons a
        |>.trans hPermErase.symm,
     charPoly_perm⟩

private theorem subCoeffs_all_zero_monic_eq {R : Type} [LawfulIntegralDomain R] :
    ∀ (cs ds : List R), cs.getLast? = some CommRingOps.one → ds.getLast? = some CommRingOps.one →
      (∀ z ∈ UniPoly.subCoeffs cs ds, z = CommRingOps.zero) → cs = ds
  | [], _, h1, _, _ => by cases h1
  | _, [], _, h2, _ => by cases h2
  | [c], [d], h1, h2, _ => by simp at h1 h2; subst h1 h2; rfl
  | [_], _ :: d2 :: ds2, _, h2, hz => by
    exfalso
    have hneg0 : CommRingOps.neg (CommRingOps.one : R) = CommRingOps.zero :=
      hz _ (by
        change _ ∈ CommRingOps.sub _ _ :: (d2 :: ds2).map CommRingOps.neg
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_getLast? h2)))
    have h01 := congrArg (CommRingOps.add CommRingOps.one) hneg0
    rw [LawfulCommRing.add_right_neg, LawfulCommRing.add_zero] at h01
    exact LawfulIntegralDomain.zero_ne_one h01
  | _ :: c2 :: cs2, [_], h1, _, hz => by
    exfalso
    have h10 : (CommRingOps.one : R) = CommRingOps.zero :=
      hz _ (by
        change _ ∈ CommRingOps.sub _ _ :: c2 :: cs2
        exact List.mem_cons_of_mem _ (List.mem_of_getLast? h1))
    exact LawfulIntegralDomain.zero_ne_one h10.symm
  | c :: c2 :: cs2, d :: d2 :: ds2, h1, h2, hz => by
    change ∀ z ∈ CommRingOps.sub c d :: UniPoly.subCoeffs (c2 :: cs2) (d2 :: ds2), z = CommRingOps.zero at hz
    have hcd : c = d := LawfulCommRing.eq_of_sub_eq_zero (hz _ List.mem_cons_self)
    have htail : c2 :: cs2 = d2 :: ds2 := subCoeffs_all_zero_monic_eq (c2 :: cs2) (d2 :: ds2) h1 h2
      (fun z hm => hz z (List.mem_cons_of_mem _ hm))
    rw [hcd, htail]

private theorem mulLinFactorAux_getLast {R : Type} [CommRingOps R] (a : R) :
    ∀ (cs : List R) (prev : R), cs ≠ [] → (mulLinFactorAux prev a cs).getLast? = cs.getLast?
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | _ :: v :: vs, _, _ => mulLinFactorAux_getLast a (v :: vs) _ (by simp)

private theorem charPoly_monic {R : Type} [CommRingOps R] :
    ∀ l : List R, (charPoly l).coeffs.getLast? = some CommRingOps.one
  | [] => rfl
  | a :: as => by
    simp only [charPoly, mulLinFactor]
    rw [mulLinFactorAux_getLast a (charPoly as).coeffs CommRingOps.zero
      (fun he => by have hl := charPoly_length as; rw [he] at hl; exact Nat.noConfusion hl)]
    exact charPoly_monic as

/-- **`LinMem` Completeness (`linMemBus_complete`)** over any `LawfulCommRing`. -/
theorem linMemBus_complete {R : Type} [LawfulCommRing R]
    (init pushes pops final : List R)
    (hPerm : (init ++ pushes).Perm (pops ++ final)) (γ : R) :
    (charPoly (init ++ pushes)).eval γ = (charPoly (pops ++ final)).eval γ := by
  rw [charPoly_perm hPerm]

/-- **`LinMem` Soundness (`linMemBus_sound`)** over any `LawfulIntegralDomain`. -/
theorem linMemBus_sound {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (init pushes pops final S : List R) (hS : S.Nodup)
    (hBound : max (init ++ pushes).length (pops ++ final).length < S.length)
    (hEval : ∀ γ ∈ S, (charPoly (init ++ pushes)).eval γ = (charPoly (pops ++ final)).eval γ) :
    (init ++ pushes).Perm (pops ++ final) := by
  let lhs := init ++ pushes
  let rhs := pops ++ final
  let N := max lhs.length rhs.length
  let diff := (charPoly lhs).sub (charPoly rhs)
  have hDiffLen : diff.coeffs.length ≤ N + 1 := by
    have hl := UniPoly.subCoeffs_length_le (charPoly lhs).coeffs (charPoly rhs).coeffs
    rw [charPoly_length, charPoly_length] at hl
    unfold diff UniPoly.sub; dsimp only; omega
  have hAllRoots : S.filter (fun γ => decide (diff.eval γ = CommRingOps.zero)) = S := by
    rw [List.filter_eq_self]
    intro γ hγ
    unfold diff
    rw [UniPoly.eval_sub]
    exact decide_eq_true ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr (hEval γ hγ))
  have hZeroCoeffs : ∀ c ∈ diff.coeffs, c = CommRingOps.zero :=
    all_zero_of_roots_gt_deg N diff S hS hDiffLen (by rw [hAllRoots]; exact hBound)
  have hEqCoeffs := subCoeffs_all_zero_monic_eq _ _ (charPoly_monic lhs) (charPoly_monic rhs) hZeroCoeffs
  have hPolyEq : charPoly lhs = charPoly rhs := by
    cases hp1 : charPoly lhs with | mk cs1 =>
    cases hp2 : charPoly rhs with | mk cs2 =>
    rw [hp1, hp2] at hEqCoeffs
    exact congrArg UniPoly.mk hEqCoeffs
  exact (charPoly_eq_iff_perm lhs rhs).mp hPolyEq

/-- `theorem` refutation: unbalanced `LinMem` pop of an unpushed frame is rejected at $\gamma = 10$. -/
theorem falsifier_linMem_unbalanced_rejected :
    let init : List Fp61 := []
    let pushes : List Fp61 := [Fp61.ofNat 3]
    let badPops : List Fp61 := [Fp61.ofNat 4]
    let final : List Fp61 := []
    (charPoly (init ++ pushes)).eval (Fp61.ofNat 10) ≠
      (charPoly (badPops ++ final)).eval (Fp61.ofNat 10) := by
  decide

/-! ## 5. Cleared-Polynomial Inverse-Free `LogUp` Equivalence over Any `LawfulIntegralDomain` -/

def logUpTablePoly {R : Type} [CommRingOps R] : List (R × Nat) → UniPoly R × UniPoly R
  | [] => (⟨[]⟩, ⟨[CommRingOps.one]⟩)
  | (t, m) :: rest =>
    let (num, den) := logUpTablePoly rest
    (UniPoly.add (UniPoly.scale (natToRing m) den) (mulLinFactor t num), mulLinFactor t den)

def logUpQueryPoly {R : Type} [CommRingOps R] : List R → UniPoly R × UniPoly R
  | [] => (⟨[]⟩, ⟨[CommRingOps.one]⟩)
  | q :: qs =>
    let (num, den) := logUpQueryPoly qs
    (UniPoly.add den (mulLinFactor q num), mulLinFactor q den)

def clearedLogUpIdentity {R : Type} [CommRingOps R]
    (T : List R) (M : List Nat) (Q : List R) (γ : R) : Prop :=
  let (nT, dT) := logUpTablePoly (T.zip M)
  let (nQ, dQ) := logUpQueryPoly Q
  CommRingOps.mul (nT.eval γ) (dQ.eval γ) = CommRingOps.mul (nQ.eval γ) (dT.eval γ)

instance {R : Type} [CommRingOps R] [DecidableEq R]
    (T : List R) (M : List Nat) (Q : List R) (γ : R) :
    Decidable (clearedLogUpIdentity T M Q γ) := by
  unfold clearedLogUpIdentity; infer_instance

theorem logUpTablePoly_den_eq_charPoly {R : Type} [CommRingOps R] :
    ∀ pairs : List (R × Nat), (logUpTablePoly pairs).2 = charPoly (pairs.map Prod.fst)
  | [] => rfl
  | (_, _) :: rest => by simp [logUpTablePoly, logUpTablePoly_den_eq_charPoly rest]

theorem logUpQueryPoly_den_eq_charPoly {R : Type} [CommRingOps R] :
    ∀ qs : List R, (logUpQueryPoly qs).2 = charPoly qs
  | [] => rfl
  | _ :: qs => by simp [logUpQueryPoly, logUpQueryPoly_den_eq_charPoly qs]

theorem logUpTablePoly_num_length {R : Type} [CommRingOps R] :
    ∀ pairs : List (R × Nat), (logUpTablePoly pairs).1.coeffs.length ≤ pairs.length
  | [] => Nat.zero_le _
  | (t, m) :: rest => by
    simp only [logUpTablePoly, List.length_cons, UniPoly.add]
    have hadd := UniPoly.addCoeffs_length_le
      (UniPoly.scale (natToRing m) (logUpTablePoly rest).2).coeffs
      (mulLinFactor t (logUpTablePoly rest).1).coeffs
    have hden : (logUpTablePoly rest).2.coeffs.length = rest.length + 1 := by
      rw [logUpTablePoly_den_eq_charPoly, charPoly_length, List.length_map]
    have ih := logUpTablePoly_num_length rest
    simp only [UniPoly.scale, List.length_map, hden, mulLinFactor_length] at hadd ⊢; omega

theorem logUpQueryPoly_num_length {R : Type} [CommRingOps R] :
    ∀ qs : List R, (logUpQueryPoly qs).1.coeffs.length ≤ qs.length
  | [] => Nat.zero_le _
  | q :: qs => by
    simp only [logUpQueryPoly, List.length_cons, UniPoly.add]
    have hadd := UniPoly.addCoeffs_length_le
      (logUpQueryPoly qs).2.coeffs (mulLinFactor q (logUpQueryPoly qs).1).coeffs
    have hden : (logUpQueryPoly qs).2.coeffs.length = qs.length + 1 := by
      rw [logUpQueryPoly_den_eq_charPoly, charPoly_length]
    have ih := logUpQueryPoly_num_length qs
    simp only [hden, mulLinFactor_length] at hadd ⊢; omega

private theorem logUpTablePoly_zero_mults_eval {R : Type} [LawfulCommRing R] (γ : R) :
    ∀ T : List R, (logUpTablePoly (T.map fun t => (t, 0))).1.eval γ = CommRingOps.zero
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale, eval_mulLinFactor,
      natToRing, LawfulCommRing.zero_mul, logUpTablePoly_zero_mults_eval γ ts,
      LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

private theorem logUpTablePoly_bump_one {R : Type} [LawfulCommRing R] [DecidableEq R]
    (q γ : R) (f : R → Nat) :
    ∀ (T : List R), T.Nodup → q ∈ T →
      CommRingOps.mul (CommRingOps.sub γ q)
        ((logUpTablePoly (T.map fun t => (t, if t = q then f t + 1 else f t))).1.eval γ) =
      CommRingOps.add ((charPoly T).eval γ)
        (CommRingOps.mul (CommRingOps.sub γ q)
          ((logUpTablePoly (T.map fun t => (t, f t))).1.eval γ))
  | [], _, hq => nomatch hq
  | t₀ :: ts, hNd, hq => by
    rw [List.nodup_cons] at hNd
    by_cases htq : t₀ = q
    · subst htq
      have htsEq : (ts.map fun t => (t, if t = t₀ then f t + 1 else f t)) =
          ts.map (fun t => (t, f t)) :=
        List.map_congr_left fun t ht => by
          have hne : t ≠ t₀ := fun he => hNd.1 (he ▸ ht); simp [hne]
      simp only [List.map_cons, ↓reduceIte, htsEq, logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale,
        eval_mulLinFactor, logUpTablePoly_den_eq_charPoly, charPoly_cons]
      have hMapFst : (ts.map fun t => (t, f t)).map Prod.fst = ts := by simp [Function.comp_def]
      rw [hMapFst]
      change CommRingOps.mul (CommRingOps.sub γ t₀)
        (CommRingOps.add (CommRingOps.mul (CommRingOps.add CommRingOps.one (natToRing (f t₀))) ((charPoly ts).eval γ))
          (CommRingOps.mul (CommRingOps.sub γ t₀) ((logUpTablePoly (ts.map fun t => (t, f t))).1.eval γ))) = _
      rw [LawfulCommRing.right_distrib, LawfulCommRing.one_mul, LawfulCommRing.add_assoc,
          LawfulCommRing.left_distrib]
    · have hqTs : q ∈ ts := (List.mem_cons.mp hq).resolve_left (Ne.symm htq)
      have ih := logUpTablePoly_bump_one q γ f ts hNd.2 hqTs
      have htq' : ¬ (t₀ = q) := htq
      simp only [List.map_cons, htq', ↓reduceIte, logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale,
        eval_mulLinFactor, logUpTablePoly_den_eq_charPoly, charPoly_cons]
      have hFst1 : (ts.map fun t => (t, if t = q then f t + 1 else f t)).map Prod.fst = ts := by
        simp [Function.comp_def]
      have hFst2 : (ts.map fun t => (t, f t)).map Prod.fst = ts := by simp [Function.comp_def]
      rw [hFst1, hFst2, LawfulCommRing.left_distrib]
      have hComm : CommRingOps.mul (CommRingOps.sub γ q)
          (CommRingOps.mul (CommRingOps.sub γ t₀)
            ((logUpTablePoly (ts.map fun t => (t, if t = q then f t + 1 else f t))).1.eval γ)) =
          CommRingOps.mul (CommRingOps.sub γ t₀)
            (CommRingOps.mul (CommRingOps.sub γ q)
              ((logUpTablePoly (ts.map fun t => (t, if t = q then f t + 1 else f t))).1.eval γ)) := by
        rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (CommRingOps.sub γ q), LawfulCommRing.mul_assoc]
      rw [hComm, ih, LawfulCommRing.left_distrib]
      rw [LawfulCommRing.add_comm (CommRingOps.mul (CommRingOps.sub γ q) _)
            (CommRingOps.add (CommRingOps.mul (CommRingOps.sub γ t₀) ((charPoly ts).eval γ)) _),
          LawfulCommRing.add_assoc, LawfulCommRing.left_distrib]
      congr 1; rw [LawfulCommRing.add_comm]; congr 1
      rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (CommRingOps.sub γ t₀), LawfulCommRing.mul_assoc]

private theorem zip_map_self {α β : Type} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map (fun a => (a, f a))
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self f as]

private theorem logUpTablePoly_map_den {R : Type} [CommRingOps R] (T : List R) (f : R → Nat) :
    (logUpTablePoly (T.map fun t => (t, f t))).2 = charPoly T := by
  rw [logUpTablePoly_den_eq_charPoly]; congr 1; simp [Function.comp_def]

/-- **Cleared-Polynomial Inverse-Free `LogUp` Completeness (`clearedLogUp_complete`)**
    over any `LawfulCommRing` (and hence any `LawfulIntegralDomain`). -/
theorem clearedLogUp_complete {R : Type} [LawfulCommRing R] [DecidableEq R]
    (T Q : List R) (hNd : T.Nodup) (hSub : ∀ q ∈ Q, q ∈ T) (γ : R) :
    clearedLogUpIdentity T (T.map (fun t => Q.count t)) Q γ := by
  unfold clearedLogUpIdentity
  dsimp only
  rw [zip_map_self, logUpTablePoly_map_den]
  induction Q with
  | nil =>
    have h0 : (T.map fun t => (t, ([] : List R).count t)) = T.map (fun t => (t, 0)) := by simp
    rw [h0, logUpTablePoly_zero_mults_eval]
    simp [logUpQueryPoly, UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.zero_mul]
  | cons q qs ih =>
    have hqT : q ∈ T := hSub q List.mem_cons_self
    have ih' := ih (fun y hy => hSub y (List.mem_cons_of_mem q hy))
    have hCountMap : (T.map fun t => (t, (q :: qs).count t)) =
        T.map (fun t => (t, if t = q then qs.count t + 1 else qs.count t)) := by
      apply List.map_congr_left; intro t _
      by_cases htq : t = q
      · subst htq; simp [List.count_cons_self]
      · simp [htq, List.count_cons_of_ne (Ne.symm htq)]
    rw [hCountMap]; simp only [logUpQueryPoly, eval_mulLinFactor, UniPoly.eval_add]
    rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm _ (CommRingOps.sub γ q),
        logUpTablePoly_bump_one q γ (fun t => qs.count t) T hNd hqT, LawfulCommRing.right_distrib,
        LawfulCommRing.mul_comm ((charPoly T).eval γ) ((logUpQueryPoly qs).2.eval γ),
        LawfulCommRing.mul_assoc (CommRingOps.sub γ q), ih', ← LawfulCommRing.mul_assoc,
        ← LawfulCommRing.right_distrib]

/-! ### Inverse-Free Polynomial Cancellation for `clearedLogUp_sound` over Any `LawfulIntegralDomain` -/

/-- Two univariate polynomials agree at every evaluation point over `R`. -/
def PolyEvalEq {R : Type} [CommRingOps R] (p q : UniPoly R) : Prop :=
  ∀ x : R, p.eval x = q.eval x

/-- Over an infinite or sufficiently large sample set `S`, `PolyEvalEq` on `S` forces `sub` to have all zero coefficients. -/
def PolyZeroEq {R : Type} [CommRingOps R] (p q : UniPoly R) : Prop :=
  ∀ c ∈ (p.sub q).coeffs, c = CommRingOps.zero

theorem polyZeroEq_eval {R : Type} [LawfulCommRing R] {p q : UniPoly R}
    (h : PolyZeroEq p q) (x : R) : p.eval x = q.eval x := by
  have hz : (p.sub q).eval x = CommRingOps.zero := UniPoly.evalCoeffs_eq_zero_of_all_zero x _ h
  rw [UniPoly.eval_sub] at hz
  exact LawfulCommRing.eq_of_sub_eq_zero hz

theorem polyZeroEq_of_eval_zero_diff {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    {p q : UniPoly R} (d : Nat) (S : List R) (hS : S.Nodup)
    (hlen : (p.sub q).coeffs.length ≤ d + 1) (hgt : d < S.length)
    (hEval : ∀ γ ∈ S, p.eval γ = q.eval γ) : PolyZeroEq p q := by
  have hAllRoots : S.filter (fun γ => decide ((p.sub q).eval γ = CommRingOps.zero)) = S := by
    rw [List.filter_eq_self]; intro γ hγ
    rw [UniPoly.eval_sub]
    exact decide_eq_true ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr (hEval γ hγ))
  exact all_zero_of_roots_gt_deg d (p.sub q) S hS hlen (by rw [hAllRoots]; exact hgt)

private def getCoeff {R : Type} [CommRingOps R] : List R → Nat → R
  | [], _ => CommRingOps.zero
  | c :: _, 0 => c
  | _ :: cs, i + 1 => getCoeff cs i

private theorem getCoeff_ge_len {R : Type} [CommRingOps R] :
    ∀ (cs : List R) (i : Nat), cs.length ≤ i → getCoeff cs i = CommRingOps.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, i + 1, h => getCoeff_ge_len cs i (by simp at h; omega)

private theorem getCoeff_map_neg {R : Type} [LawfulCommRing R] :
    ∀ (ds : List R) (i : Nat), getCoeff (ds.map CommRingOps.neg) i = CommRingOps.neg (getCoeff ds i)
  | [], _ => by simp [getCoeff, LawfulCommRing.neg_zero]
  | _ :: _, 0 => rfl
  | _ :: ds, i + 1 => getCoeff_map_neg ds i

private theorem getCoeff_sub {R : Type} [LawfulCommRing R] :
    ∀ (cs ds : List R) (i : Nat),
      getCoeff (UniPoly.subCoeffs cs ds) i = CommRingOps.sub (getCoeff cs i) (getCoeff ds i)
  | [], ds, i => by
    simp [UniPoly.subCoeffs, getCoeff_map_neg, getCoeff, LawfulCommRing.zero_sub]
  | c :: cs, [], 0 => by simp [UniPoly.subCoeffs, getCoeff, LawfulCommRing.sub_zero]
  | c :: cs, [], i + 1 => by simp [UniPoly.subCoeffs, getCoeff, LawfulCommRing.sub_zero]
  | c :: _, d :: _, 0 => rfl
  | _ :: cs, _ :: ds, i + 1 => getCoeff_sub cs ds i

private theorem subCoeffs_self_all_zero {R : Type} [LawfulCommRing R] :
    ∀ (cs : List R), ∀ z ∈ UniPoly.subCoeffs cs cs, z = CommRingOps.zero
  | [], _, hm => by simp [UniPoly.subCoeffs] at hm
  | c :: cs, z, hm => by
    change z ∈ CommRingOps.sub c c :: UniPoly.subCoeffs cs cs at hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact LawfulCommRing.sub_self c
    · exact subCoeffs_self_all_zero cs z ht

theorem polyZeroEq_refl {R : Type} [LawfulCommRing R] (p : UniPoly R) : PolyZeroEq p p :=
  subCoeffs_self_all_zero p.coeffs

private theorem all_zero_iff_getCoeff {R : Type} [CommRingOps R] :
    ∀ (cs : List R), (∀ c ∈ cs, c = CommRingOps.zero) ↔ ∀ i : Nat, getCoeff cs i = CommRingOps.zero
  | [] => ⟨fun _ _ => rfl, fun _ _ hm => nomatch hm⟩
  | c :: cs =>
    ⟨fun h i => by
      cases i with
      | zero => exact h c List.mem_cons_self
      | succ j => exact (all_zero_iff_getCoeff cs).mp (fun y hy => h y (List.mem_cons_of_mem c hy)) j,
     fun h y hy => by
      rcases List.mem_cons.mp hy with rfl | ht
      · exact h 0
      · exact (all_zero_iff_getCoeff cs).mpr (fun j => h (j + 1)) y ht⟩

theorem polyZeroEq_iff_getCoeff {R : Type} [LawfulCommRing R] (p q : UniPoly R) :
    PolyZeroEq p q ↔ ∀ i : Nat, getCoeff p.coeffs i = getCoeff q.coeffs i := by
  unfold PolyZeroEq UniPoly.sub; dsimp only
  rw [all_zero_iff_getCoeff]
  constructor
  · intro h i
    have hi := h i; rw [getCoeff_sub] at hi
    exact LawfulCommRing.eq_of_sub_eq_zero hi
  · intro h i
    rw [getCoeff_sub, h i, LawfulCommRing.sub_self]

theorem polyZeroEq_symm {R : Type} [LawfulCommRing R] {p q : UniPoly R} (h : PolyZeroEq p q) :
    PolyZeroEq q p := by
  rw [polyZeroEq_iff_getCoeff] at h ⊢; exact fun i => (h i).symm

theorem polyZeroEq_trans {R : Type} [LawfulCommRing R] {p q r : UniPoly R}
    (h1 : PolyZeroEq p q) (h2 : PolyZeroEq q r) : PolyZeroEq p r := by
  rw [polyZeroEq_iff_getCoeff] at h1 h2 ⊢; exact fun i => (h1 i).trans (h2 i)

private theorem getCoeff_add {R : Type} [LawfulCommRing R] :
    ∀ (cs ds : List R) (i : Nat),
      getCoeff (UniPoly.addCoeffs cs ds) i = CommRingOps.add (getCoeff cs i) (getCoeff ds i)
  | [], _, _ => by simp [UniPoly.addCoeffs, getCoeff, LawfulCommRing.zero_add]
  | _ :: _, [], 0 => by simp [UniPoly.addCoeffs, getCoeff, LawfulCommRing.add_zero]
  | _ :: _, [], _ + 1 => by simp [UniPoly.addCoeffs, getCoeff, LawfulCommRing.add_zero]
  | _ :: _, _ :: _, 0 => rfl
  | _ :: cs, _ :: ds, i + 1 => getCoeff_add cs ds i

/-- Zero-extended coefficient interface for polynomial identities at open ports. -/
def UniPoly.coeff {R : Type} [CommRingOps R] (p : UniPoly R) (i : Nat) := getCoeff p.coeffs i

theorem UniPoly.coeff_add {R : Type} [LawfulCommRing R] (p q : UniPoly R) (i : Nat) :
    (p.add q).coeff i = CommRingOps.add (p.coeff i) (q.coeff i) := getCoeff_add _ _ _

theorem UniPoly.coeff_sub {R : Type} [LawfulCommRing R] (p q : UniPoly R) (i : Nat) :
    (p.sub q).coeff i = CommRingOps.sub (p.coeff i) (q.coeff i) := getCoeff_sub _ _ _

private theorem getCoeff_scale {R : Type} [LawfulCommRing R] (s : R) :
    ∀ (cs : List R) (i : Nat),
      getCoeff (cs.map (CommRingOps.mul s)) i = CommRingOps.mul s (getCoeff cs i)
  | [], _ => by simp [getCoeff, LawfulCommRing.mul_zero]
  | _ :: _, 0 => rfl
  | _ :: cs, i + 1 => getCoeff_scale s cs i

private theorem getCoeff_mulLinFactorAux {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (cs : List R) (prev : R) (i : Nat),
      getCoeff (mulLinFactorAux prev a cs) i =
        match i with
        | 0 => CommRingOps.sub prev (CommRingOps.mul a (getCoeff cs 0))
        | j + 1 => CommRingOps.sub (getCoeff cs j) (CommRingOps.mul a (getCoeff cs (j + 1)))
  | [], prev, 0 => by simp [mulLinFactorAux, getCoeff, LawfulCommRing.mul_zero, LawfulCommRing.sub_zero]
  | [], prev, _ + 1 => by simp [mulLinFactorAux, getCoeff, LawfulCommRing.mul_zero, LawfulCommRing.sub_zero]
  | _ :: _, _, 0 => rfl
  | c :: cs, _, j + 1 => by
    simp only [mulLinFactorAux, getCoeff]
    rw [getCoeff_mulLinFactorAux a cs c j]
    cases j <;> rfl

theorem polyZeroEq_cancel_mulLinFactor {R : Type} [LawfulCommRing R] (a : R) {p q : UniPoly R}
    (h : PolyZeroEq (mulLinFactor a p) (mulLinFactor a q)) : PolyZeroEq p q := by
  rw [polyZeroEq_iff_getCoeff] at h ⊢
  let B := max p.coeffs.length q.coeffs.length
  have down : ∀ (rem i : Nat), B - i ≤ rem → getCoeff p.coeffs i = getCoeff q.coeffs i := by
    intro rem
    induction rem with
    | zero =>
      intro i hrem
      have hiB : B ≤ i := by omega
      rw [getCoeff_ge_len p.coeffs i (by omega), getCoeff_ge_len q.coeffs i (by omega)]
    | succ r ihr =>
      intro i hrem
      by_cases hiB : B ≤ i
      · rw [getCoeff_ge_len p.coeffs i (by omega), getCoeff_ge_len q.coeffs i (by omega)]
      · have hNext : getCoeff p.coeffs (i + 1) = getCoeff q.coeffs (i + 1) :=
          ihr (i + 1) (by omega)
        have hStep := h (i + 1)
        simp only [mulLinFactor, getCoeff_mulLinFactorAux] at hStep
        rw [hNext] at hStep
        have hAdd := congrArg (fun z => CommRingOps.add z (CommRingOps.mul a (getCoeff q.coeffs (i + 1)))) hStep
        rwa [LawfulCommRing.sub_add_cancel, LawfulCommRing.sub_add_cancel] at hAdd
  exact fun i => down (B - i) i (Nat.le_refl _)

def powLinFactor {R : Type} [CommRingOps R] (a : R) : Nat → UniPoly R → UniPoly R
  | 0, p => p
  | k + 1, p => mulLinFactor a (powLinFactor a k p)

theorem polyZeroEq_cancel_powLinFactor {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (k : Nat) {p q : UniPoly R},
      PolyZeroEq (powLinFactor a k p) (powLinFactor a k q) → PolyZeroEq p q
  | 0, _, _, h => h
  | k + 1, _, _, h => polyZeroEq_cancel_powLinFactor a k (polyZeroEq_cancel_mulLinFactor a h)

theorem polyZeroEq_add {R : Type} [LawfulCommRing R] {p₁ p₂ q₁ q₂ : UniPoly R}
    (h1 : PolyZeroEq p₁ p₂) (h2 : PolyZeroEq q₁ q₂) : PolyZeroEq (p₁.add q₁) (p₂.add q₂) := by
  rw [polyZeroEq_iff_getCoeff] at h1 h2 ⊢
  intro i; simp only [UniPoly.add, getCoeff_add, h1 i, h2 i]

theorem polyZeroEq_scale {R : Type} [LawfulCommRing R] (s : R) {p q : UniPoly R}
    (h : PolyZeroEq p q) : PolyZeroEq (p.scale s) (q.scale s) := by
  rw [polyZeroEq_iff_getCoeff] at h ⊢
  intro i; simp only [UniPoly.scale, getCoeff_scale, h i]

theorem polyZeroEq_mulLinFactor {R : Type} [LawfulCommRing R] (a : R) {p q : UniPoly R}
    (h : PolyZeroEq p q) : PolyZeroEq (mulLinFactor a p) (mulLinFactor a q) := by
  rw [polyZeroEq_iff_getCoeff] at h ⊢
  intro i; simp only [mulLinFactor, getCoeff_mulLinFactorAux]
  cases i with
  | zero => dsimp only; rw [h 0]
  | succ j => dsimp only; rw [h j, h (j + 1)]

theorem polyZeroEq_powLinFactor {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (k : Nat) {p q : UniPoly R}, PolyZeroEq p q → PolyZeroEq (powLinFactor a k p) (powLinFactor a k q)
  | 0, _, _, h => h
  | k + 1, _, _, h => polyZeroEq_mulLinFactor a (polyZeroEq_powLinFactor a k h)

theorem powLinFactor_succ_right {R : Type} [CommRingOps R] (z : R) :
    ∀ (k : Nat) (p : UniPoly R), powLinFactor z (k + 1) p = powLinFactor z k (mulLinFactor z p)
  | 0, _ => rfl
  | k + 1, p => congrArg (mulLinFactor z) (powLinFactor_succ_right z k p)

private theorem getCoeff_mul_right {R : Type} [LawfulCommRing R] :
    ∀ (ps qs₁ qs₂ : List R),
      (∀ i, getCoeff qs₁ i = getCoeff qs₂ i) →
      ∀ i, getCoeff (UniPoly.mulCoeffs ps qs₁) i = getCoeff (UniPoly.mulCoeffs ps qs₂) i
  | [], _, _, _, _ => rfl
  | c :: cs, qs₁, qs₂, hq, i => by
    simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale]
    rw [hq i]
    congr 1
    cases i with
    | zero => rfl
    | succ j => exact getCoeff_mul_right cs qs₁ qs₂ hq j

private theorem mulCoeffs_zero_left_all_zero {R : Type} [LawfulCommRing R] :
    ∀ (ps qs : List R), (∀ c ∈ ps, c = CommRingOps.zero) →
      ∀ i, getCoeff (UniPoly.mulCoeffs ps qs) i = CommRingOps.zero
  | [], _, _, _ => rfl
  | c :: cs, qs, hp, i => by
    have hc0 : c = CommRingOps.zero := hp c List.mem_cons_self
    have ih := mulCoeffs_zero_left_all_zero cs qs (fun y hy => hp y (List.mem_cons_of_mem c hy))
    simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, hc0,
      LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem getCoeff_mul_left {R : Type} [LawfulCommRing R] :
    ∀ (ps₁ ps₂ qs : List R),
      (∀ i, getCoeff ps₁ i = getCoeff ps₂ i) →
      ∀ i, getCoeff (UniPoly.mulCoeffs ps₁ qs) i = getCoeff (UniPoly.mulCoeffs ps₂ qs) i
  | [], ps₂, qs, hp, i => by
    have hz : ∀ c ∈ ps₂, c = CommRingOps.zero :=
      (all_zero_iff_getCoeff ps₂).mpr fun j => (hp j).symm
    exact (mulCoeffs_zero_left_all_zero ps₂ qs hz i).symm
  | ps₁, [], qs, hp, i => by
    have hz : ∀ c ∈ ps₁, c = CommRingOps.zero := (all_zero_iff_getCoeff ps₁).mpr hp
    exact mulCoeffs_zero_left_all_zero ps₁ qs hz i
  | c₁ :: cs₁, c₂ :: cs₂, qs, hp, i => by
    have hc : c₁ = c₂ := hp 0
    subst hc
    simp only [UniPoly.mulCoeffs, getCoeff_add]
    congr 1
    cases i with
    | zero => rfl
    | succ j => exact getCoeff_mul_left cs₁ cs₂ qs (fun k => hp (k + 1)) j

theorem polyZeroEq_mul {R : Type} [LawfulCommRing R] {p₁ p₂ q₁ q₂ : UniPoly R}
    (hp : PolyZeroEq p₁ p₂) (hq : PolyZeroEq q₁ q₂) : PolyZeroEq (p₁.mul q₁) (p₂.mul q₂) := by
  rw [polyZeroEq_iff_getCoeff] at hp hq ⊢
  intro i
  exact (getCoeff_mul_left p₁.coeffs p₂.coeffs q₁.coeffs hp i).trans
    (getCoeff_mul_right p₂.coeffs q₁.coeffs q₂.coeffs hq i)

private theorem polyZeroEq_mul_mulLinFactor_right {R : Type} [LawfulCommRing R]
    (a : R) (p q : UniPoly R) :
    PolyZeroEq (p.mul (mulLinFactor a q)) (mulLinFactor a (p.mul q)) := by
  rw [polyZeroEq_iff_getCoeff]
  obtain ⟨ps⟩ := p; obtain ⟨qs⟩ := q
  simp only [UniPoly.mul, mulLinFactor]
  induction ps with
  | nil =>
    intro i
    cases i <;> simp [UniPoly.mulCoeffs, mulLinFactorAux, getCoeff]
  | cons c cs ih =>
    intro i
    cases i with
    | zero =>
      simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, getCoeff_mulLinFactorAux, getCoeff,
        LawfulCommRing.add_zero, LawfulCommRing.mul_sub, LawfulCommRing.mul_zero]
      congr 1
      rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm c a, LawfulCommRing.mul_assoc]
    | succ j =>
      simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, getCoeff_mulLinFactorAux, getCoeff]
      rw [ih j]
      cases j with
      | zero =>
        simp only [getCoeff_mulLinFactorAux, getCoeff,
          LawfulCommRing.add_zero, LawfulCommRing.mul_sub,
          LawfulCommRing.left_distrib]
        rw [← LawfulCommRing.mul_assoc c a, LawfulCommRing.mul_comm c a, LawfulCommRing.mul_assoc,
            LawfulCommRing.sub_eq_add_neg, LawfulCommRing.sub_eq_add_neg CommRingOps.zero,
            LawfulCommRing.zero_add, LawfulCommRing.add_assoc,
            ← LawfulCommRing.neg_add, ← LawfulCommRing.sub_eq_add_neg]
      | succ k =>
        simp only [getCoeff_mulLinFactorAux, getCoeff,
          LawfulCommRing.mul_sub, LawfulCommRing.left_distrib]
        rw [← LawfulCommRing.mul_assoc c a, LawfulCommRing.mul_comm c a, LawfulCommRing.mul_assoc,
            LawfulCommRing.sub_eq_add_neg (CommRingOps.mul c _),
            LawfulCommRing.sub_eq_add_neg (getCoeff (UniPoly.mulCoeffs cs qs) k),
            LawfulCommRing.add_add_add_comm, ← LawfulCommRing.neg_add, ← LawfulCommRing.sub_eq_add_neg]

private theorem getCoeff_mul_comm_step {R : Type} [LawfulCommRing R] :
    ∀ (qs : List R) (c : R) (i : Nat),
      getCoeff (UniPoly.mulCoeffs qs [c]) i = CommRingOps.mul c (getCoeff qs i)
  | [], _, _ => by simp [UniPoly.mulCoeffs, getCoeff, LawfulCommRing.mul_zero]
  | q :: qs, c, 0 => by
    simp [UniPoly.mulCoeffs, getCoeff_add, getCoeff, LawfulCommRing.add_zero, LawfulCommRing.mul_comm]
  | _ :: qs, c, i + 1 => by
    simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, getCoeff,
      LawfulCommRing.mul_zero, LawfulCommRing.zero_add]
    exact getCoeff_mul_comm_step qs c i

private theorem getCoeff_mul_shift {R : Type} [LawfulCommRing R] :
    ∀ (qs cs : List R) (i : Nat),
      getCoeff (UniPoly.mulCoeffs qs (CommRingOps.zero :: cs)) i =
        match i with
        | 0 => CommRingOps.zero
        | j + 1 => getCoeff (UniPoly.mulCoeffs qs cs) j
  | [], _, 0 => rfl
  | [], _, _ + 1 => rfl
  | q :: qs, cs, 0 => by
    simp [UniPoly.mulCoeffs, getCoeff_add, getCoeff, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | q :: qs, cs, j + 1 => by
    simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, getCoeff]
    rw [getCoeff_mul_shift qs cs j]
    cases j <;> rfl

private theorem getCoeff_mul_add_right {R : Type} [LawfulCommRing R] :
    ∀ (ps qs₁ qs₂ : List R) (i : Nat),
      getCoeff (UniPoly.mulCoeffs ps (UniPoly.addCoeffs qs₁ qs₂)) i =
        CommRingOps.add (getCoeff (UniPoly.mulCoeffs ps qs₁) i) (getCoeff (UniPoly.mulCoeffs ps qs₂) i)
  | [], _, _, _ => by simp [UniPoly.mulCoeffs, getCoeff, LawfulCommRing.add_zero]
  | c :: cs, qs₁, qs₂, 0 => by
    simp [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, getCoeff,
      LawfulCommRing.add_zero, LawfulCommRing.left_distrib]
  | c :: cs, qs₁, qs₂, j + 1 => by
    simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale, getCoeff]
    rw [getCoeff_mul_add_right cs qs₁ qs₂ j, LawfulCommRing.left_distrib, LawfulCommRing.add_add_add_comm]

private theorem mulCoeffs_nil_right {R : Type} [LawfulCommRing R] :
    ∀ (qs : List R) (i : Nat), getCoeff (UniPoly.mulCoeffs qs []) i = CommRingOps.zero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: qs, j + 1 => by
    simp only [UniPoly.mulCoeffs, List.map_nil, UniPoly.addCoeffs, getCoeff]
    exact mulCoeffs_nil_right qs j

theorem polyZeroEq_mul_comm {R : Type} [LawfulCommRing R] (p q : UniPoly R) :
    PolyZeroEq (p.mul q) (q.mul p) := by
  rw [polyZeroEq_iff_getCoeff]
  obtain ⟨ps⟩ := p; obtain ⟨qs⟩ := q
  simp only [UniPoly.mul]
  induction ps with
  | nil =>
    intro i
    exact (mulCoeffs_nil_right qs i).symm
  | cons c cs ih =>
    intro i
    have hsplit : ∀ k, getCoeff (c :: cs) k =
        getCoeff (UniPoly.addCoeffs [c] (CommRingOps.zero :: cs)) k := by
      intro k
      cases k with
      | zero => simp [UniPoly.addCoeffs, getCoeff, LawfulCommRing.add_zero]
      | succ m => simp [UniPoly.addCoeffs, getCoeff]
    rw [getCoeff_mul_right qs (c :: cs) _ hsplit i, getCoeff_mul_add_right, getCoeff_mul_comm_step,
        getCoeff_mul_shift]
    simp only [UniPoly.mulCoeffs, getCoeff_add, getCoeff_scale]
    congr 1
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem polyZeroEq_mul_mulLinFactor_left {R : Type} [LawfulCommRing R]
    (a : R) (p q : UniPoly R) :
    PolyZeroEq ((mulLinFactor a p).mul q) (mulLinFactor a (p.mul q)) :=
  polyZeroEq_trans (polyZeroEq_mul_comm (mulLinFactor a p) q)
    (polyZeroEq_trans (polyZeroEq_mul_mulLinFactor_right a q p)
      (polyZeroEq_mulLinFactor a (polyZeroEq_mul_comm q p)))

private theorem polyZeroEq_mul_powLinFactor_right {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (k : Nat) (p q : UniPoly R),
      PolyZeroEq (p.mul (powLinFactor a k q)) (powLinFactor a k (p.mul q))
  | 0, p, q => polyZeroEq_refl (p.mul q)
  | k + 1, p, q =>
    polyZeroEq_trans (polyZeroEq_mul_mulLinFactor_right a p (powLinFactor a k q))
      (polyZeroEq_mulLinFactor a (polyZeroEq_mul_powLinFactor_right a k p q))

private theorem polyZeroEq_mul_powLinFactor_left {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (k : Nat) (p q : UniPoly R),
      PolyZeroEq ((powLinFactor a k p).mul q) (powLinFactor a k (p.mul q))
  | 0, p, q => polyZeroEq_refl (p.mul q)
  | k + 1, p, q =>
    polyZeroEq_trans (polyZeroEq_mul_mulLinFactor_left a (powLinFactor a k p) q)
      (polyZeroEq_mulLinFactor a (polyZeroEq_mul_powLinFactor_left a k p q))

private theorem polyZeroEq_add_mulLinFactor {R : Type} [LawfulCommRing R] (a : R) (p q : UniPoly R) :
    PolyZeroEq ((mulLinFactor a p).add (mulLinFactor a q)) (mulLinFactor a (p.add q)) := by
  rw [polyZeroEq_iff_getCoeff]; intro i
  simp only [UniPoly.add, mulLinFactor, getCoeff_add, getCoeff_mulLinFactorAux]
  cases i with
  | zero =>
    dsimp only
    rw [LawfulCommRing.left_distrib, LawfulCommRing.sub_eq_add_neg CommRingOps.zero,
        LawfulCommRing.sub_eq_add_neg CommRingOps.zero, LawfulCommRing.sub_eq_add_neg CommRingOps.zero,
        LawfulCommRing.zero_add, LawfulCommRing.zero_add, LawfulCommRing.zero_add,
        LawfulCommRing.neg_add]
  | succ j =>
    dsimp only
    rw [LawfulCommRing.left_distrib,
        LawfulCommRing.sub_eq_add_neg (getCoeff p.coeffs j),
        LawfulCommRing.sub_eq_add_neg (getCoeff q.coeffs j),
        LawfulCommRing.add_add_add_comm, ← LawfulCommRing.neg_add, ← LawfulCommRing.sub_eq_add_neg]

private theorem polyZeroEq_add_powLinFactor {R : Type} [LawfulCommRing R] (a : R) :
    ∀ (k : Nat) (p q : UniPoly R),
      PolyZeroEq ((powLinFactor a k p).add (powLinFactor a k q)) (powLinFactor a k (p.add q))
  | 0, p, q => polyZeroEq_refl (p.add q)
  | k + 1, p, q =>
    polyZeroEq_trans (polyZeroEq_add_mulLinFactor a (powLinFactor a k p) (powLinFactor a k q))
      (polyZeroEq_mulLinFactor a (polyZeroEq_add_powLinFactor a k p q))

private theorem powLinFactor_mulLinFactor_comm {R : Type} [LawfulCommRing R] (a b : R) :
    ∀ (k : Nat) (p : UniPoly R),
      mulLinFactor b (powLinFactor a k p) = powLinFactor a k (mulLinFactor b p)
  | 0, _ => rfl
  | k + 1, p => by
    simp only [powLinFactor]
    rw [mulLinFactor_comm b a, powLinFactor_mulLinFactor_comm a b k p]

private theorem polyZeroEq_scale_add {R : Type} [LawfulCommRing R] (s₁ s₂ : R) (p : UniPoly R) :
    PolyZeroEq ((p.scale s₁).add (p.scale s₂)) (p.scale (CommRingOps.add s₁ s₂)) := by
  rw [polyZeroEq_iff_getCoeff]; intro i
  simp only [UniPoly.add, UniPoly.scale, getCoeff_add, getCoeff_scale, LawfulCommRing.right_distrib]

private theorem polyZeroEq_scale_one {R : Type} [LawfulCommRing R] (p : UniPoly R) :
    PolyZeroEq p (p.scale CommRingOps.one) := by
  rw [polyZeroEq_iff_getCoeff]; intro i
  simp only [UniPoly.scale, getCoeff_scale, LawfulCommRing.one_mul]

private theorem polyZeroEq_scale_mulLinFactor {R : Type} [LawfulCommRing R] (s a : R) (p : UniPoly R) :
    PolyZeroEq ((mulLinFactor a p).scale s) (mulLinFactor a (p.scale s)) := by
  rw [polyZeroEq_iff_getCoeff]; intro i
  simp only [UniPoly.scale, mulLinFactor, getCoeff_scale, getCoeff_mulLinFactorAux]
  cases i with
  | zero =>
    rw [LawfulCommRing.mul_sub, LawfulCommRing.mul_zero,
        ← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm s a, LawfulCommRing.mul_assoc]
  | succ j =>
    rw [LawfulCommRing.mul_sub,
        ← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm s a, LawfulCommRing.mul_assoc]

/-- Exact polynomial factorization of `logUpQueryPoly Q` around any root `z : R`. -/
private theorem logUpQueryPoly_factor_at {R : Type} [LawfulCommRing R] [DecidableEq R] (z : R) :
    ∀ (Q : List R),
      let Q' := Q.filter (fun q => decide (q ≠ z))
      let c := Q.count z
      PolyZeroEq (logUpQueryPoly Q).2 (powLinFactor z c (logUpQueryPoly Q').2) ∧
      (∀ k : Nat, c = k + 1 →
        PolyZeroEq (logUpQueryPoly Q).1
          (powLinFactor z k
            (UniPoly.add (UniPoly.scale (natToRing (k + 1)) (logUpQueryPoly Q').2)
              (mulLinFactor z (logUpQueryPoly Q').1))))
  | [] => ⟨polyZeroEq_refl _, fun _ hk => by exact Nat.noConfusion hk⟩
  | q :: qs => by
    obtain ⟨ihDen, ihNum⟩ := logUpQueryPoly_factor_at z qs
    by_cases hqz : q = z
    · subst hqz
      have hFilt : (q :: qs).filter (fun y => decide (y ≠ q)) = qs.filter (fun y => decide (y ≠ q)) := by
        simp
      have hCnt : (q :: qs).count q = qs.count q + 1 := List.count_cons_self
      refine ⟨?_, ?_⟩
      · rw [hFilt, hCnt]
        simp only [logUpQueryPoly, powLinFactor]
        exact polyZeroEq_mulLinFactor q ihDen
      · intro k hk
        rw [hCnt] at hk
        have hkeq : qs.count q = k := Nat.succ.inj hk
        rw [hFilt]
        simp only [logUpQueryPoly]
        cases k with
        | zero =>
          rw [hkeq] at ihDen
          simp only [powLinFactor] at ihDen ⊢
          have h0 : qs.filter (fun y => decide (y ≠ q)) = qs := by
            rw [List.filter_eq_self]; intro y hy
            exact decide_eq_true (fun heq => by
              subst heq; have := List.count_pos_iff.mpr hy; omega)
          rw [h0]
          have h1 : natToRing (R := R) 1 = CommRingOps.one :=
            LawfulCommRing.add_zero CommRingOps.one
          rw [h1]
          exact polyZeroEq_add (polyZeroEq_scale_one _) (polyZeroEq_refl _)
        | succ m =>
          have ihN := ihNum m hkeq
          rw [hkeq] at ihDen
          have hStep2 : PolyZeroEq (mulLinFactor q (logUpQueryPoly qs).1)
              (powLinFactor q (m + 1)
                (UniPoly.add (UniPoly.scale (natToRing (m + 1)) (logUpQueryPoly (qs.filter fun y => decide (y ≠ q))).2)
                  (mulLinFactor q (logUpQueryPoly (qs.filter fun y => decide (y ≠ q))).1))) :=
            polyZeroEq_mulLinFactor q ihN
          refine polyZeroEq_trans (polyZeroEq_add ihDen hStep2) ?_
          let dQ' := (logUpQueryPoly (qs.filter fun y => decide (y ≠ q))).2
          let nQ' := (logUpQueryPoly (qs.filter fun y => decide (y ≠ q))).1
          refine polyZeroEq_trans
            (polyZeroEq_add (polyZeroEq_powLinFactor q (m + 1) (polyZeroEq_scale_one dQ'))
              (polyZeroEq_refl _)) ?_
          refine polyZeroEq_trans (polyZeroEq_add_powLinFactor q (m + 1) _ _) ?_
          apply polyZeroEq_powLinFactor q (m + 1)
          have hAssoc : PolyZeroEq
              ((dQ'.scale CommRingOps.one).add ((dQ'.scale (natToRing (m + 1))).add (mulLinFactor q nQ')))
              (((dQ'.scale CommRingOps.one).add (dQ'.scale (natToRing (m + 1)))).add (mulLinFactor q nQ')) := by
            rw [polyZeroEq_iff_getCoeff]; intro i
            simp only [UniPoly.add, getCoeff_add, LawfulCommRing.add_assoc]
          exact polyZeroEq_trans hAssoc
            (polyZeroEq_add (polyZeroEq_scale_add CommRingOps.one (natToRing (m + 1)) dQ') (polyZeroEq_refl _))
    · have hFilt : (q :: qs).filter (fun y => decide (y ≠ z)) =
          q :: qs.filter (fun y => decide (y ≠ z)) := by simp [hqz]
      have hCnt : (q :: qs).count z = qs.count z := by
        simp [hqz]
      refine ⟨?_, ?_⟩
      · rw [hFilt, hCnt]
        simp only [logUpQueryPoly]
        have hStep := polyZeroEq_mulLinFactor q ihDen
        rw [powLinFactor_mulLinFactor_comm z q (qs.count z)] at hStep
        exact hStep
      · intro k hk
        rw [hCnt] at hk
        rw [hFilt]
        simp only [logUpQueryPoly]
        rw [hk] at ihDen
        have ihN := ihNum k hk
        let dQs' := (logUpQueryPoly (qs.filter fun y => decide (y ≠ z))).2
        let nQs' := (logUpQueryPoly (qs.filter fun y => decide (y ≠ z))).1
        have hTerm2 : PolyZeroEq (mulLinFactor q (logUpQueryPoly qs).1)
            (powLinFactor z k (mulLinFactor q
              (UniPoly.add (UniPoly.scale (natToRing (k + 1)) dQs') (mulLinFactor z nQs')))) := by
          have h1 := polyZeroEq_mulLinFactor q ihN
          rw [powLinFactor_mulLinFactor_comm z q k] at h1
          exact h1
        have hTerm1 : PolyZeroEq (logUpQueryPoly qs).2 (powLinFactor z k (mulLinFactor z dQs')) := by
          rwa [powLinFactor_succ_right z k dQs'] at ihDen
        refine polyZeroEq_trans (polyZeroEq_add hTerm1 hTerm2) ?_
        refine polyZeroEq_trans (polyZeroEq_add_powLinFactor z k _ _) ?_
        apply polyZeroEq_powLinFactor z k
        -- Need: (X - z) dQs' + (X - q) ((k+1) dQs' + (X - z) nQs')
        --     ≈ (k+1) ((X - q) dQs') + (X - z) (dQs' + (X - q) nQs')
        rw [polyZeroEq_iff_getCoeff]; intro i
        have hDistQ := polyZeroEq_symm (polyZeroEq_add_mulLinFactor q (dQs'.scale (natToRing (k + 1))) (mulLinFactor z nQs'))
        have hDistZ := polyZeroEq_symm (polyZeroEq_add_mulLinFactor z dQs' (mulLinFactor q nQs'))
        have hScQ := polyZeroEq_symm (polyZeroEq_scale_mulLinFactor (natToRing (k + 1)) q dQs')
        rw [polyZeroEq_iff_getCoeff] at hDistQ hDistZ hScQ
        simp only [UniPoly.add, getCoeff_add] at hDistQ hDistZ ⊢
        rw [hDistQ i, hDistZ i, hScQ i, mulLinFactor_comm q z nQs']
        rw [← LawfulCommRing.add_assoc,
            LawfulCommRing.add_comm (getCoeff (mulLinFactor z dQs').coeffs i),
            LawfulCommRing.add_assoc]

/-- Exact polynomial factorization of `logUpTablePoly pairs` at a unique table key `z`. -/
private theorem logUpTablePoly_factor_at {R : Type} [LawfulCommRing R] [DecidableEq R]
    (z : R) (m : Nat) :
    ∀ (pairs : List (R × Nat)),
      (pairs.map Prod.fst).Nodup → (z, m) ∈ pairs →
      let rest := pairs.filter (fun p => decide (p.1 ≠ z))
      PolyZeroEq (logUpTablePoly pairs).2 (mulLinFactor z (logUpTablePoly rest).2) ∧
      PolyZeroEq (logUpTablePoly pairs).1
        (UniPoly.add (UniPoly.scale (natToRing m) (logUpTablePoly rest).2)
          (mulLinFactor z (logUpTablePoly rest).1))
  | [], _, hm => nomatch hm
  | (t₀, m₀) :: tl, hNd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hm with hEq | hTail
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hRestEq : ((z, m) :: tl).filter (fun p => decide (p.1 ≠ z)) = tl := by
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self]
        intro p hp
        exact decide_eq_true (fun heq => hNd.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hp))
      dsimp only
      rw [hRestEq]
      exact ⟨polyZeroEq_refl _, polyZeroEq_refl _⟩
    · have hzMem : z ∈ tl.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hTail
      have hne : t₀ ≠ z := fun he => hNd.1 (he ▸ hzMem)
      obtain ⟨ihDen, ihNum⟩ := logUpTablePoly_factor_at z m tl hNd.2 hTail
      have hRestEq : ((t₀, m₀) :: tl).filter (fun p => decide (p.1 ≠ z)) =
          (t₀, m₀) :: tl.filter (fun p => decide (p.1 ≠ z)) := by simp [hne]
      dsimp only
      rw [hRestEq]
      simp only [logUpTablePoly]
      refine ⟨?_, ?_⟩
      · have h1 := polyZeroEq_mulLinFactor t₀ ihDen
        rw [mulLinFactor_comm t₀ z] at h1
        exact h1
      · let dR := (logUpTablePoly (tl.filter fun p => decide (p.1 ≠ z))).2
        let nR := (logUpTablePoly (tl.filter fun p => decide (p.1 ≠ z))).1
        have h1 : PolyZeroEq ((logUpTablePoly tl).2.scale (natToRing m₀))
            ((mulLinFactor z dR).scale (natToRing m₀)) := polyZeroEq_scale (natToRing m₀) ihDen
        have h2 : PolyZeroEq (mulLinFactor t₀ (logUpTablePoly tl).1)
            (mulLinFactor t₀ ((dR.scale (natToRing m)).add (mulLinFactor z nR))) :=
          polyZeroEq_mulLinFactor t₀ ihNum
        refine polyZeroEq_trans (polyZeroEq_add h1 h2) ?_
        rw [polyZeroEq_iff_getCoeff]; intro i
        have hScT := polyZeroEq_scale_mulLinFactor (natToRing m₀) z dR
        have hScM := polyZeroEq_symm (polyZeroEq_scale_mulLinFactor (natToRing m) t₀ dR)
        have hDistT := polyZeroEq_symm (polyZeroEq_add_mulLinFactor t₀ (dR.scale (natToRing m)) (mulLinFactor z nR))
        have hDistZ := polyZeroEq_symm (polyZeroEq_add_mulLinFactor z (dR.scale (natToRing m₀)) (mulLinFactor t₀ nR))
        rw [polyZeroEq_iff_getCoeff] at hScT hScM hDistT hDistZ
        simp only [UniPoly.add, getCoeff_add] at hDistT hDistZ ⊢
        rw [hScT i, hDistT i, hDistZ i, hScM i, mulLinFactor_comm t₀ z nR]
        rw [← LawfulCommRing.add_assoc,
            LawfulCommRing.add_comm (getCoeff (mulLinFactor z (dR.scale (natToRing m₀))).coeffs i),
            LawfulCommRing.add_assoc]

private theorem getElem_pair_mem_zip {α β : Type} :
    ∀ (xs : List α) (ys : List β) (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
      (xs[i], ys[i]) ∈ xs.zip ys
  | _ :: _, _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, _ :: ys, i + 1, hx, hy =>
    List.mem_cons_of_mem _ (getElem_pair_mem_zip xs ys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy))

/-- **Inverse-Free Polynomial `LogUp` Soundness (`clearedLogUp_poly_sound`)** over ANY `LawfulIntegralDomain`. -/
theorem clearedLogUp_poly_sound {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (T : List R) (M : List Nat) (Q : List R)
    (hNd : T.Nodup) (hLen : M.length = T.length)
    (hPoly : PolyZeroEq
      (UniPoly.mul (logUpTablePoly (T.zip M)).1 (logUpQueryPoly Q).2)
      (UniPoly.mul (logUpQueryPoly Q).1 (logUpTablePoly (T.zip M)).2)) :
    (∀ q ∈ Q, natToRing (R := R) (Q.count q) ≠ CommRingOps.zero → q ∈ T) ∧
    (∀ (i : Nat) (hti : i < T.length) (hmi : i < M.length),
      natToRing (R := R) M[i] = natToRing (R := R) (Q.count T[i])) := by
  have hMapFst : (T.zip M).map Prod.fst = T := List.map_fst_zip (by omega)
  have hNdZip : ((T.zip M).map Prod.fst).Nodup := by rw [hMapFst]; exact hNd
  refine ⟨?_, ?_⟩
  · intro q hq hCntNz
    exact Decidable.byContradiction fun hqNotT => by
      have hPos : 0 < Q.count q := List.count_pos_iff.mpr hq
      obtain ⟨k, hk⟩ : ∃ k, Q.count q = k + 1 := ⟨Q.count q - 1, by omega⟩
      obtain ⟨hDenQ, hNumQ⟩ := logUpQueryPoly_factor_at q Q
      have hNumQk := hNumQ k hk
      rw [hk] at hDenQ hCntNz
      let Q' := Q.filter (fun y => decide (y ≠ q))
      let dQ' := (logUpQueryPoly Q').2
      let nQ' := (logUpQueryPoly Q').1
      let nT := (logUpTablePoly (T.zip M)).1
      let dT := (logUpTablePoly (T.zip M)).2
      rw [powLinFactor_succ_right q k dQ'] at hDenQ
      have hLhs : PolyZeroEq (nT.mul (logUpQueryPoly Q).2) (powLinFactor q k (nT.mul (mulLinFactor q dQ'))) :=
        polyZeroEq_trans (polyZeroEq_mul (polyZeroEq_refl nT) hDenQ)
          (polyZeroEq_mul_powLinFactor_right q k nT (mulLinFactor q dQ'))
      let coreQ := (dQ'.scale (natToRing (k + 1))).add (mulLinFactor q nQ')
      have hRhs : PolyZeroEq ((logUpQueryPoly Q).1.mul dT) (powLinFactor q k (coreQ.mul dT)) :=
        polyZeroEq_trans (polyZeroEq_mul hNumQk (polyZeroEq_refl dT))
          (polyZeroEq_mul_powLinFactor_left q k coreQ dT)
      have hEqPow : PolyZeroEq (powLinFactor q k (nT.mul (mulLinFactor q dQ')))
          (powLinFactor q k (coreQ.mul dT)) :=
        polyZeroEq_trans (polyZeroEq_symm hLhs) (polyZeroEq_trans hPoly hRhs)
      have hCanceled := polyZeroEq_cancel_powLinFactor q k hEqPow
      have hAtQ := polyZeroEq_eval hCanceled q
      simp only [coreQ, UniPoly.eval_mul, eval_mulLinFactor, UniPoly.eval_add, UniPoly.eval_scale,
        LawfulCommRing.sub_self, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero,
        LawfulCommRing.add_zero] at hAtQ
      have hdQ'Ne : dQ'.eval q ≠ CommRingOps.zero := by
        unfold dQ'
        rw [logUpQueryPoly_den_eq_charPoly]
        exact charPoly_eval_ne_zero_of_not_mem fun hm =>
          of_decide_eq_true (List.mem_filter.mp hm).2 rfl
      have hdTNe : dT.eval q ≠ CommRingOps.zero := by
        unfold dT
        rw [logUpTablePoly_den_eq_charPoly, hMapFst]
        exact charPoly_eval_ne_zero_of_not_mem hqNotT
      have hProdZero : CommRingOps.mul (CommRingOps.mul (natToRing (k + 1)) (dQ'.eval q)) (dT.eval q) =
          CommRingOps.zero := hAtQ.symm
      have h1 := (LawfulIntegralDomain.mul_eq_zero _ _ hProdZero).resolve_right hdTNe
      have h2 := (LawfulIntegralDomain.mul_eq_zero _ _ h1).resolve_right hdQ'Ne
      exact hCntNz h2
  · intro i hti hmi
    let z := T[i]
    have hPair : (z, M[i]) ∈ T.zip M := getElem_pair_mem_zip T M i hti hmi
    obtain ⟨hDenT, hNumT⟩ := logUpTablePoly_factor_at z M[i] (T.zip M) hNdZip hPair
    let pairs' := (T.zip M).filter (fun p => decide (p.1 ≠ z))
    let dT' := (logUpTablePoly pairs').2
    let nT' := (logUpTablePoly pairs').1
    have hdT'Ne : dT'.eval z ≠ CommRingOps.zero := by
      unfold dT'
      rw [logUpTablePoly_den_eq_charPoly]
      exact charPoly_eval_ne_zero_of_not_mem fun hm => by
        rcases List.mem_map.mp hm with ⟨p, hp, hpEq⟩
        exact of_decide_eq_true (List.mem_filter.mp hp).2 hpEq
    cases hCnt : Q.count z with
    | zero =>
      have hAtZ := polyZeroEq_eval hPoly z
      have hnTz := polyZeroEq_eval hNumT z
      have hdTz := polyZeroEq_eval hDenT z
      rw [UniPoly.eval_mul, UniPoly.eval_mul, hnTz, hdTz] at hAtZ
      simp only [UniPoly.eval_add, UniPoly.eval_scale, eval_mulLinFactor,
        LawfulCommRing.sub_self, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero,
        LawfulCommRing.add_zero] at hAtZ
      have hdQzNe : (logUpQueryPoly Q).2.eval z ≠ CommRingOps.zero := by
        rw [logUpQueryPoly_den_eq_charPoly]
        exact charPoly_eval_ne_zero_of_not_mem fun hm => by
          have := List.count_pos_iff.mpr hm; omega
      have h1 := (LawfulIntegralDomain.mul_eq_zero _ _ hAtZ).resolve_right hdQzNe
      exact (LawfulIntegralDomain.mul_eq_zero _ _ h1).resolve_right hdT'Ne
    | succ k =>
      obtain ⟨hDenQ, hNumQ⟩ := logUpQueryPoly_factor_at z Q
      have hNumQk := hNumQ k hCnt
      rw [hCnt] at hDenQ
      let Q' := Q.filter (fun y => decide (y ≠ z))
      let dQ' := (logUpQueryPoly Q').2
      let nQ' := (logUpQueryPoly Q').1
      let coreT := (dT'.scale (natToRing M[i])).add (mulLinFactor z nT')
      let coreQ := (dQ'.scale (natToRing (k + 1))).add (mulLinFactor z nQ')
      have hLhs : PolyZeroEq ((logUpTablePoly (T.zip M)).1.mul (logUpQueryPoly Q).2)
          (powLinFactor z (k + 1) (coreT.mul dQ')) :=
        polyZeroEq_trans (polyZeroEq_mul hNumT hDenQ)
          (polyZeroEq_mul_powLinFactor_right z (k + 1) coreT dQ')
      have hRhs1 : PolyZeroEq ((logUpQueryPoly Q).1.mul (logUpTablePoly (T.zip M)).2)
          ((powLinFactor z k coreQ).mul (mulLinFactor z dT')) :=
        polyZeroEq_mul hNumQk hDenT
      have hRhs2 : PolyZeroEq ((powLinFactor z k coreQ).mul (mulLinFactor z dT'))
          (powLinFactor z (k + 1) (coreQ.mul dT')) := by
        have hstep1 := polyZeroEq_mul_mulLinFactor_right z (powLinFactor z k coreQ) dT'
        have hstep2 := polyZeroEq_mulLinFactor z (polyZeroEq_mul_powLinFactor_left z k coreQ dT')
        exact polyZeroEq_trans hstep1 hstep2
      have hEqPow : PolyZeroEq (powLinFactor z (k + 1) (coreT.mul dQ'))
          (powLinFactor z (k + 1) (coreQ.mul dT')) :=
        polyZeroEq_trans (polyZeroEq_symm hLhs) (polyZeroEq_trans hPoly (polyZeroEq_trans hRhs1 hRhs2))
      have hCanceled := polyZeroEq_cancel_powLinFactor z (k + 1) hEqPow
      have hAtZ := polyZeroEq_eval hCanceled z
      simp only [coreT, coreQ, UniPoly.eval_mul, UniPoly.eval_add, UniPoly.eval_scale, eval_mulLinFactor,
        LawfulCommRing.sub_self, LawfulCommRing.zero_mul, LawfulCommRing.add_zero] at hAtZ
      have hdQ'Ne : dQ'.eval z ≠ CommRingOps.zero := by
        unfold dQ'
        rw [logUpQueryPoly_den_eq_charPoly]
        exact charPoly_eval_ne_zero_of_not_mem fun hm =>
          of_decide_eq_true (List.mem_filter.mp hm).2 rfl
      have hReord : CommRingOps.mul (CommRingOps.mul (natToRing M[i]) (dT'.eval z)) (dQ'.eval z) =
          CommRingOps.mul (CommRingOps.mul (natToRing (k + 1)) (dT'.eval z)) (dQ'.eval z) := by
        rw [LawfulCommRing.mul_assoc (natToRing (k + 1)),
            LawfulCommRing.mul_comm (dT'.eval z) (dQ'.eval z),
            ← LawfulCommRing.mul_assoc, ← hAtZ]
      exact LawfulIntegralDomain.mul_right_cancel hdT'Ne
        (LawfulIntegralDomain.mul_right_cancel hdQ'Ne hReord)

/-- **Cleared-Polynomial Inverse-Free `LogUp` Soundness (`clearedLogUp_sound`)**
    over ANY `LawfulIntegralDomain` given evaluation agreement on $> |T| + |Q|$ distinct points. -/
theorem clearedLogUp_sound {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (T : List R) (M : List Nat) (Q S : List R)
    (hS : S.Nodup) (hNd : T.Nodup) (hLen : M.length = T.length)
    (hBound : T.length + Q.length < S.length)
    (hEval : ∀ γ ∈ S, clearedLogUpIdentity T M Q γ) :
    (∀ q ∈ Q, natToRing (R := R) (Q.count q) ≠ CommRingOps.zero → q ∈ T) ∧
    (∀ (i : Nat) (hti : i < T.length) (hmi : i < M.length),
      natToRing (R := R) M[i] = natToRing (R := R) (Q.count T[i])) := by
  let pT := logUpTablePoly (T.zip M)
  let pQ := logUpQueryPoly Q
  have hMapFst : (T.zip M).map Prod.fst = T := List.map_fst_zip (by omega)
  have hnTLen : pT.1.coeffs.length ≤ T.length := by
    have hl := logUpTablePoly_num_length (T.zip M); simp [hLen] at hl; exact hl
  have hdQLen : pQ.2.coeffs.length ≤ Q.length + 1 := by
    rw [logUpQueryPoly_den_eq_charPoly, charPoly_length]; exact Nat.le_refl _
  have hnQLen : pQ.1.coeffs.length ≤ Q.length := logUpQueryPoly_num_length Q
  have hdTLen : pT.2.coeffs.length ≤ T.length + 1 := by
    rw [logUpTablePoly_den_eq_charPoly, hMapFst, charPoly_length]; exact Nat.le_refl _
  have hL1 := UniPoly.mulCoeffs_length_le hnTLen hdQLen
  have hL2 := UniPoly.mulCoeffs_length_le hnQLen hdTLen
  have hSub := UniPoly.subCoeffs_length_le (pT.1.mul pQ.2).coeffs (pQ.1.mul pT.2).coeffs
  have hDiffLen : ((pT.1.mul pQ.2).sub (pQ.1.mul pT.2)).coeffs.length ≤ (T.length + Q.length) + 1 := by
    unfold UniPoly.sub UniPoly.mul at hSub ⊢; simp only at hSub ⊢; omega
  have hPoly : PolyZeroEq (pT.1.mul pQ.2) (pQ.1.mul pT.2) := by
    apply polyZeroEq_of_eval_zero_diff (T.length + Q.length) S hS hDiffLen hBound
    intro γ hγ
    simp only [UniPoly.eval_mul]
    exact hEval γ hγ
  exact clearedLogUp_poly_sound T M Q hNd hLen hPoly

/-- Concrete `Fp61` instantiation of `clearedLogUp_sound`: exact `Nat` multiplicities & membership! -/
theorem clearedLogUp_fp61_sound
    (T : List Fp61) (M : List Nat) (Q S : List Fp61)
    (hS : S.Nodup) (hNd : T.Nodup) (hLen : M.length = T.length)
    (hQLt : Q.length < p61) (hMBound : ∀ m ∈ M, m < p61)
    (hBound : T.length + Q.length < S.length)
    (hEval : ∀ γ ∈ S, clearedLogUpIdentity T M Q γ) :
    (∀ q ∈ Q, q ∈ T) ∧
    (∀ (i : Nat) (hti : i < T.length) (hmi : i < M.length), M[i] = Q.count T[i]) := by
  obtain ⟨hMem, hMult⟩ := clearedLogUp_sound T M Q S hS hNd hLen hBound hEval
  refine ⟨fun q hq => hMem q hq ?_, fun i hti hmi => ?_⟩
  · intro hz
    rw [natToRing_fp61] at hz
    have hpos : 0 < Q.count q := List.count_pos_iff.mpr hq
    have hle : Q.count q ≤ Q.length := List.count_le_length
    have hv := congrArg Fp61.val hz
    simp only [Fp61.ofNat, CommRingOps.zero, Fp61.zero,
      Nat.mod_eq_of_lt (by omega : Q.count q < p61)] at hv
    omega
  · have hEq := hMult i hti hmi
    rw [natToRing_fp61, natToRing_fp61] at hEq
    have hmLt : M[i] < p61 := hMBound M[i] (List.getElem_mem hmi)
    have hle : Q.count T[i] ≤ Q.length := List.count_le_length
    have hv := congrArg Fp61.val hEq
    simp only [Fp61.ofNat, Nat.mod_eq_of_lt hmLt,
      Nat.mod_eq_of_lt (by omega : Q.count T[i] < p61)] at hv
    exact hv

/-- `theorem` refutation: a forged `LogUp` query outside table `T` is rejected! -/
theorem falsifier_clearedLogUp_forged_query_rejected :
    let T : List Fp61 := [Fp61.ofNat 1, Fp61.ofNat 2]
    let M : List Nat := [1, 0]
    let badQ : List Fp61 := [Fp61.ofNat 99]
    ¬ clearedLogUpIdentity T M badQ (Fp61.ofNat 7) := by
  decide

/-! ## 6. `Before` Range-Safe Strict Inequality Weld ($0 \le b - a - 1 < 2^W$ with $2^{W+1} < p_{61}$) -/

structure BeforeConstraint where
  lhs : Nat
  rhs : Nat
  bitWidth : Nat
  deriving DecidableEq, Repr

/-- Range-safety condition $2^{W+1} < p_{61}$ preventing wrap-around modulo $p_{61}$. -/
def beforeWidthSafeP61 (W : Nat) : Bool := decide (2 ^ (W + 1) < p61)

theorem beforeWidthSafeP61_bounds {W : Nat} (h : beforeWidthSafeP61 W = true) :
    2 ^ W < p61 ∧ 2 * (2 ^ W) < p61 := by
  have hlt : 2 ^ (W + 1) < p61 := of_decide_eq_true h
  rw [Nat.pow_succ, Nat.mul_comm] at hlt
  have := Nat.two_pow_pos W
  exact ⟨by omega, hlt⟩

def boolBitResidual (bit : Fp61) : Fp61 :=
  CommRingOps.mul bit (CommRingOps.sub bit CommRingOps.one)

theorem boolBitResidual_eq_zero_iff (bit : Fp61) :
    boolBitResidual bit = CommRingOps.zero ↔ bit = CommRingOps.zero ∨ bit = CommRingOps.one := by
  unfold boolBitResidual
  rw [LawfulIntegralDomain.mul_eq_zero_iff, LawfulIntegralDomain.sub_eq_zero_iff]

def packedBitsFp61 : List Fp61 → Fp61
  | [] => CommRingOps.zero
  | b :: bs => CommRingOps.add b (CommRingOps.mul (Fp61.ofNat 2) (packedBitsFp61 bs))

def bitsFp61ToNat : List Fp61 → Nat
  | [] => 0
  | b :: bs => b.val + 2 * bitsFp61ToNat bs

theorem bitsFp61ToNat_lt_two_pow :
    ∀ (bits : List Fp61),
      (∀ b ∈ bits, boolBitResidual b = CommRingOps.zero) → bitsFp61ToNat bits < 2 ^ bits.length
  | [], _ => by decide
  | b :: bs, hbool => by
    have hb := (boolBitResidual_eq_zero_iff b).mp (hbool b List.mem_cons_self)
    have hbs := bitsFp61ToNat_lt_two_pow bs (fun x hx => hbool x (List.mem_cons_of_mem b hx))
    have hbLe : b.val ≤ 1 := by rcases hb with rfl | rfl <;> decide
    simp only [bitsFp61ToNat, List.length_cons, Nat.pow_succ]; omega

theorem packedBitsFp61_val_of_bool :
    ∀ (bits : List Fp61), 2 ^ bits.length ≤ p61 →
      (∀ b ∈ bits, boolBitResidual b = CommRingOps.zero) →
      (packedBitsFp61 bits).val = bitsFp61ToNat bits
  | [], _, _ => rfl
  | b :: bs, hpow, hbool => by
    simp only [List.length_cons, Nat.pow_succ] at hpow
    have hb := (boolBitResidual_eq_zero_iff b).mp (hbool b List.mem_cons_self)
    have hbsBool : ∀ x ∈ bs, boolBitResidual x = CommRingOps.zero :=
      fun x hx => hbool x (List.mem_cons_of_mem b hx)
    have ih := packedBitsFp61_val_of_bool bs (by omega) hbsBool
    have hbsLt := bitsFp61ToNat_lt_two_pow bs hbsBool
    have hbLe : b.val ≤ 1 := by rcases hb with rfl | rfl <;> decide
    simp only [packedBitsFp61, bitsFp61ToNat]
    change (Fp61.add b (Fp61.mul (Fp61.ofNat 2) (packedBitsFp61 bs))).val = _
    rw [Fp61.add_val, Fp61.mul_val, ih, show (Fp61.ofNat 2).val = 2 by decide,
        Nat.mod_eq_of_lt (by omega : 2 * bitsFp61ToNat bs < p61), Nat.mod_eq_of_lt (by omega)]

def beforeSlackResidual (a b : Nat) (bits : List Fp61) : Fp61 :=
  CommRingOps.sub (CommRingOps.sub (Fp61.ofNat b) (Fp61.ofNat a))
    (CommRingOps.add CommRingOps.one (packedBitsFp61 bits))

def compileBeforeBits : Nat → Nat → List Fp61
  | 0, _ => []
  | W + 1, s =>
    (if s % 2 = 1 then CommRingOps.one else CommRingOps.zero) :: compileBeforeBits W (s / 2)

def compileBeforeWitness (c : BeforeConstraint) : List Fp61 :=
  compileBeforeBits c.bitWidth (c.rhs - c.lhs - 1)

theorem compileBeforeBits_spec :
    ∀ (W s : Nat), s < 2 ^ W →
      (compileBeforeBits W s).length = W ∧
      (∀ b ∈ compileBeforeBits W s, boolBitResidual b = CommRingOps.zero) ∧
      bitsFp61ToNat (compileBeforeBits W s) = s
  | 0, s, hs => by
    have hs0 : s = 0 := by simp at hs; exact hs
    subst hs0; simp [compileBeforeBits, bitsFp61ToNat]
  | W + 1, s, hs => by
    simp only [Nat.pow_succ] at hs
    obtain ⟨hlen, hbool, hval⟩ := compileBeforeBits_spec W (s / 2) (by omega)
    refine ⟨by simp [compileBeforeBits, hlen], ?_, ?_⟩
    · intro b hb; rcases List.mem_cons.mp hb with rfl | htail
      · split <;> decide
      · exact hbool b htail
    · simp only [compileBeforeBits, bitsFp61ToNat, hval]
      by_cases hm : s % 2 = 1
      · simp only [hm, ↓reduceIte, show (CommRingOps.one : Fp61).val = 1 by decide]; omega
      · simp only [hm, ↓reduceIte, show (CommRingOps.zero : Fp61).val = 0 by decide]; omega

private theorem compileBeforeBits_slack_zero {a b W s : Nat}
    (hPow : 2 ^ W ≤ p61) (hsLt : s < 2 ^ W)
    (hbEq : Fp61.ofNat b = Fp61.ofNat (a + (1 + s))) :
    beforeSlackResidual a b (compileBeforeBits W s) = CommRingOps.zero := by
  obtain ⟨hlen, hbool, hval⟩ := compileBeforeBits_spec W s hsLt
  have hpackEq : packedBitsFp61 (compileBeforeBits W s) = Fp61.ofNat s := by
    apply Fp61.ext
    rw [packedBitsFp61_val_of_bool _ (by rw [hlen]; exact hPow) hbool, hval]
    simp only [Fp61.ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  unfold beforeSlackResidual
  have hOneEq : (CommRingOps.one : Fp61) = Fp61.ofNat 1 := by apply Fp61.ext; decide
  rw [hpackEq, hbEq, Fp61.ofNat_add_ring a (1 + s), Fp61.ofNat_add_ring 1 s, ← hOneEq]
  have hc : CommRingOps.sub
      (CommRingOps.add (Fp61.ofNat a) (CommRingOps.add CommRingOps.one (Fp61.ofNat s)))
      (Fp61.ofNat a) = CommRingOps.add CommRingOps.one (Fp61.ofNat s) := by
    apply LawfulCommRing.add_left_cancel (a := Fp61.ofNat a)
    rw [LawfulCommRing.add_sub_cancel_left]
  rw [hc, LawfulCommRing.sub_self]

/-- **Main `Before` Range-Safe Strict Inequality Equivalence (`beforeBound_iff_lt`)**:
    Under `2^{W+1} < p61`, `a < 2^W`, `b ≤ 2^W`, $0 \le b - a - 1 < 2^W \pmod{p_{61}} \iff a < b$. -/
theorem beforeBound_iff_lt (a b W : Nat)
    (hSafe : beforeWidthSafeP61 W = true) (ha : a < 2 ^ W) (hb : b ≤ 2 ^ W) :
    (∃ bits : List Fp61,
      bits.length = W ∧
      (∀ bit ∈ bits, boolBitResidual bit = CommRingOps.zero) ∧
      beforeSlackResidual a b bits = CommRingOps.zero) ↔ a < b := by
  obtain ⟨_, hTwoPowLt⟩ := beforeWidthSafeP61_bounds hSafe
  constructor
  · rintro ⟨bits, hlen, hbool, hslack⟩
    have hsLt : bitsFp61ToNat bits < 2 ^ W := by rw [← hlen]; exact bitsFp61ToNat_lt_two_pow _ hbool
    have hpackVal := packedBitsFp61_val_of_bool bits (by rw [hlen]; omega) hbool
    have hEq1 : CommRingOps.sub (Fp61.ofNat b) (Fp61.ofNat a) =
        CommRingOps.add CommRingOps.one (packedBitsFp61 bits) :=
      LawfulCommRing.eq_of_sub_eq_zero hslack
    have hEq2 : Fp61.ofNat b =
        CommRingOps.add (Fp61.ofNat a) (CommRingOps.add CommRingOps.one (packedBitsFp61 bits)) := by
      have h := congrArg (CommRingOps.add (Fp61.ofNat a)) hEq1
      rwa [LawfulCommRing.add_sub_cancel_left] at h
    have hPackedOfNat : packedBitsFp61 bits = Fp61.ofNat (bitsFp61ToNat bits) := by
      apply Fp61.ext; rw [hpackVal]; simp only [Fp61.ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have hOneEq : (CommRingOps.one : Fp61) = Fp61.ofNat 1 := by apply Fp61.ext; decide
    rw [hPackedOfNat, hOneEq, ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring] at hEq2
    have hValEq : b % p61 = (a + (1 + bitsFp61ToNat bits)) % p61 := congrArg Fp61.val hEq2
    rw [Nat.mod_eq_of_lt (by omega : b < p61),
        Nat.mod_eq_of_lt (by omega : a + (1 + bitsFp61ToNat bits) < p61)] at hValEq
    omega
  · intro hlt
    let s := b - a - 1
    have hsLt : s < 2 ^ W := by omega
    obtain ⟨hlen, hbool, _⟩ := compileBeforeBits_spec W s hsLt
    exact ⟨compileBeforeBits W s, hlen, hbool,
      compileBeforeBits_slack_zero (by omega) hsLt (by congr 1; omega)⟩

def checkBeforeBound (c : BeforeConstraint) (bits : List Fp61) : Bool :=
  beforeWidthSafeP61 c.bitWidth &&
  decide (c.lhs < 2 ^ c.bitWidth) &&
  decide (c.rhs ≤ 2 ^ c.bitWidth) &&
  decide (bits.length = c.bitWidth) &&
  bits.all (fun b => decide (boolBitResidual b = CommRingOps.zero)) &&
  decide (beforeSlackResidual c.lhs c.rhs bits = CommRingOps.zero)

theorem checkBeforeBound_sound {c : BeforeConstraint} {bits : List Fp61}
    (h : checkBeforeBound c bits = true) : c.lhs < c.rhs := by
  simp only [checkBeforeBound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hW, ha⟩, hb⟩, hlen⟩, hall⟩, hslack⟩
  exact (beforeBound_iff_lt c.lhs c.rhs c.bitWidth hW ha hb).mp ⟨bits, hlen, hall, hslack⟩

theorem checkBeforeBound_complete (c : BeforeConstraint)
    (hSafe : beforeWidthSafeP61 c.bitWidth = true)
    (ha : c.lhs < 2 ^ c.bitWidth) (hb : c.rhs ≤ 2 ^ c.bitWidth) (hlt : c.lhs < c.rhs) :
    checkBeforeBound c (compileBeforeWitness c) = true := by
  obtain ⟨_, hTwoPowLt⟩ := beforeWidthSafeP61_bounds hSafe
  have hsLt : c.rhs - c.lhs - 1 < 2 ^ c.bitWidth := by omega
  obtain ⟨hlen, hbool, _⟩ := compileBeforeBits_spec c.bitWidth (c.rhs - c.lhs - 1) hsLt
  have hall := List.all_eq_true.mpr fun b hm => decide_eq_true (hbool b hm)
  have hslack := compileBeforeBits_slack_zero (a := c.lhs) (b := c.rhs)
    (by omega) hsLt (by congr 1; omega)
  unfold checkBeforeBound compileBeforeWitness
  simp [hSafe, ha, hb, hlen, hall, hslack]

/-- `theorem` wrap-around exploit when $2^{W+1} < p_{61}$ is omitted ($W = 60$, $2^{60} < p_{61} < 2^{61}$),
    paired with rejection by `checkBeforeBound`! -/
theorem falsifier_before_wraparound_rejected :
    let a := p61 - 2 ^ 60
    let forgedBits := compileBeforeBits 60 (p61 - a - 1)
    2 ^ 60 < p61 ∧ ¬ (a < 0) ∧
    forgedBits.length = 60 ∧
    (∀ bit ∈ forgedBits, boolBitResidual bit = CommRingOps.zero) ∧
    beforeSlackResidual a 0 forgedBits = CommRingOps.zero ∧
    checkBeforeBound ⟨a, 0, 60⟩ forgedBits = false := by
  have hp60 : 2 ^ 60 < p61 := by decide
  have haLt : p61 - 2 ^ 60 < 2 ^ 60 := by decide
  let a := p61 - 2 ^ 60
  let s := p61 - a - 1
  have hsLt : s < 2 ^ 60 := by omega
  obtain ⟨hlen, hbool, _⟩ := compileBeforeBits_spec 60 s hsLt
  have hslack : beforeSlackResidual a 0 (compileBeforeBits 60 s) = CommRingOps.zero := by
    apply compileBeforeBits_slack_zero (by omega) hsLt
    apply Fp61.ext
    have hsum : a + (1 + s) = p61 := by omega
    simp [Fp61.ofNat, hsum]
  have hRej : checkBeforeBound ⟨a, 0, 60⟩ (compileBeforeBits 60 s) = false := by
    have hUnsafe : beforeWidthSafeP61 60 = false := by decide
    simp [checkBeforeBound, hUnsafe]
  exact ⟨hp60, by omega, hlen, hbool, hslack, hRej⟩

/-- Seam 2 `theorem` (`falsifier_before_wrap_mod_p61`):
    Omitting the $2^{W+1} < p_{61}$ width bound ($W = 60$) wraps `0 - (p61 - 2^60) - 1` modulo $p_{61}$
    into `[0, 2^60)` even though `p61 - 2^60 > 0`, whereas `checkBeforeBound` rejects `W = 60`. -/
theorem falsifier_before_wrap_mod_p61 :
    let a := p61 - 2 ^ 60
    let forgedBits := compileBeforeBits 60 (p61 - a - 1)
    ¬ (a < 0) ∧
    beforeSlackResidual a 0 forgedBits = CommRingOps.zero ∧
    checkBeforeBound ⟨a, 0, 60⟩ forgedBits = false := by
  obtain ⟨_, hNotLt, _, _, hSlack, hRej⟩ := falsifier_before_wraparound_rejected
  exact ⟨hNotLt, hSlack, hRej⟩

/-! ## 7. Injective Tuple Packing & Multi-Sorted `PiopIr` Constraint Grammar -/

def packTupleNat (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * packTupleNat base xs

theorem packTupleNat_lt (base : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x < base) → packTupleNat base xs < base ^ xs.length
  | [], _ => by simp [packTupleNat]
  | x :: xs, hb => by
    have hx : x < base := hb x List.mem_cons_self
    have ih := packTupleNat_lt base xs (fun y hy => hb y (List.mem_cons_of_mem x hy))
    simp only [packTupleNat, List.length_cons, Nat.pow_succ]
    have hpowPos : 1 ≤ base ^ xs.length := Nat.pow_pos (by omega)
    have hmul : base * packTupleNat base xs ≤ base * (base ^ xs.length - 1) :=
      Nat.mul_le_mul_left base (by omega)
    calc x + base * packTupleNat base xs
      _ < base + base * (base ^ xs.length - 1) := by omega
      _ = base * (1 + (base ^ xs.length - 1)) := by rw [Nat.left_distrib, Nat.mul_one]
      _ = base * base ^ xs.length := by congr 1; omega
      _ = base ^ xs.length * base := Nat.mul_comm _ _

theorem packTupleNat_injective {base : Nat} (hbase : 0 < base) :
    ∀ {xs ys : List Nat},
      xs.length = ys.length →
      (∀ x ∈ xs, x < base) → (∀ y ∈ ys, y < base) →
      packTupleNat base xs = packTupleNat base ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hbx, hby, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [packTupleNat] at heq
    have hx : x < base := hbx x List.mem_cons_self
    have hy : y < base := hby y List.mem_cons_self
    have hmod : (x + base * packTupleNat base xs) % base = (y + base * packTupleNat base ys) % base :=
      congrArg (· % base) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    subst hmod
    have hdiv : base * packTupleNat base xs = base * packTupleNat base ys := by omega
    have htailEq := Nat.eq_of_mul_eq_mul_left hbase hdiv
    rw [packTupleNat_injective hbase hlen
      (fun u hu => hbx u (List.mem_cons_of_mem x hu))
      (fun v hv => hby v (List.mem_cons_of_mem x hv)) htailEq]

def packTupleFp61 (base : Nat) (xs : List Nat) : Fp61 :=
  Fp61.ofNat (packTupleNat base xs)

theorem packTupleFp61_injective {base arity : Nat}
    (hbase : 0 < base) (hFit : base ^ arity ≤ p61)
    {xs ys : List Nat}
    (hxLen : xs.length = arity) (hyLen : ys.length = arity)
    (hbx : ∀ x ∈ xs, x < base) (hby : ∀ y ∈ ys, y < base)
    (heq : packTupleFp61 base xs = packTupleFp61 base ys) : xs = ys := by
  have hxLt : packTupleNat base xs < p61 := by
    have h := packTupleNat_lt base xs hbx; rw [hxLen] at h; omega
  have hyLt : packTupleNat base ys < p61 := by
    have h := packTupleNat_lt base ys hby; rw [hyLen] at h; omega
  have hv := congrArg Fp61.val heq
  simp only [packTupleFp61, Fp61.ofNat, Nat.mod_eq_of_lt hxLt, Nat.mod_eq_of_lt hyLt] at hv
  exact packTupleNat_injective hbase (hxLen.trans hyLen.symm) hbx hby hv

/-- Wire / column expression inside a multi-sorted PIOP gate or tuple projection. -/
inductive ColExpr where
  | const (val : Nat)
  | col (sortId : Nat) (colIdx : Nat) (rowOffset : Nat := 0)
  | add (a b : ColExpr)
  | sub (a b : ColExpr)
  | mul (a b : ColExpr)
  deriving DecidableEq, Repr

/-- Multi-sorted relational PIOP constraint grammar (`Law #1` canonical IR). -/
inductive PiopIr where
  | PolyGate (name : String) (sortId : Nat) (rowScope : Option Nat) (expr : ColExpr)
  | LookupPull (name : String) (sortId : Nat) (tableId : Nat) (guard : ColExpr) (tuple : List ColExpr)
  | LinMemBus (name : String) (busId : Nat)
      (pushes : List (Nat × ColExpr × List ColExpr))
      (pops : List (Nat × ColExpr × List ColExpr))
  | BeforeBound (name : String) (sortId : Nat) (guard : ColExpr)
      (lhs : ColExpr) (rhs : ColExpr) (bitWidth : Nat)
  | KeccakGkrCall (name : String) (callId : Nat) (rounds : Nat) (capacityBits : Nat)
      (sortId : Nat) (inputCols : List Nat) (outputCols : List Nat)
  deriving DecidableEq, Repr

/-- Sort (trace table) declaration in a multi-sorted PIOP descriptor. -/
structure SortDecl where
  sortId : Nat
  name : String
  width : Nat
  deriving DecidableEq, Repr

/-- Public / committed static relation table for `Shape B` multiplicity-carrying `LookupPull` constraints
    (`∑_queries 1/(γ - q_i) = ∑_table mult[r]/(γ - t_r)` in cleared polynomial form, never `exactPublicRows`). -/
structure StaticTableDecl where
  tableId : Nat
  name : String
  arity : Nat
  multMode : String := "prover_supplied_mult"
  rows : List (List Nat)
  deriving DecidableEq, Repr

/-- Complete `Law #1` PIOP Descriptor emitted by Lean 4 and interpreted by Rust. -/
structure PiopDescriptor where
  schemaVersion : Nat := 1
  name : String
  primeModulus : Nat := p61
  extensionDegree : Nat := 5
  sorts : List SortDecl
  staticTables : List StaticTableDecl
  constraints : List PiopIr
  deriving DecidableEq, Repr

/-- Total committed witness column width across all sorts of a `PiopDescriptor`. -/
def PiopDescriptor.totalWidth (d : PiopDescriptor) : Nat :=
  d.sorts.foldr (fun s acc => s.width + acc) 0

/-- Evaluate a `ColExpr` over `Fp61` at row `r` of a multi-sorted trace ` Nat → List (List Nat) `. -/
def evalColExprFp61 (rowsOf : Nat → List (List Nat)) (r : Nat) : ColExpr → Fp61
  | .const v => Fp61.ofNat v
  | .col sortId colIdx off =>
    match (rowsOf sortId)[r + off]? with
    | some row => Fp61.ofNat (row[colIdx]?.getD 0)
    | none => Fp61.zero
  | .add a b => Fp61.add (evalColExprFp61 rowsOf r a) (evalColExprFp61 rowsOf r b)
  | .sub a b => Fp61.sub (evalColExprFp61 rowsOf r a) (evalColExprFp61 rowsOf r b)
  | .mul a b => Fp61.mul (evalColExprFp61 rowsOf r a) (evalColExprFp61 rowsOf r b)

/-- Evaluate a `ColExpr` as a raw `Nat` when reading natural-valued witness cells (e.g. `Before` / tuples). -/
def evalColExprNat (rowsOf : Nat → List (List Nat)) (r : Nat) : ColExpr → Nat
  | .const v => v
  | .col sortId colIdx off =>
    match (rowsOf sortId)[r + off]? with
    | some row => row[colIdx]?.getD 0
    | none => 0
  | .add a b => evalColExprNat rowsOf r a + evalColExprNat rowsOf r b
  | .sub a b => evalColExprNat rowsOf r a - evalColExprNat rowsOf r b
  | .mul a b => evalColExprNat rowsOf r a * evalColExprNat rowsOf r b

/-! ## 8. Exact Rational Probabilities (`RatProb`) & Layer-1 Hash-Free Round-by-Round Soundness -/

/-- Exact non-negative rational probability / error bound `num / den` with mandatory `0 < den`. -/
structure RatProb where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatProb

def zero : RatProb := ⟨0, 1, Nat.zero_lt_one⟩
def one : RatProb := ⟨1, 1, Nat.zero_lt_one⟩

/-- Exact cross-multiplied inequality `p.num / p.den ≤ q.num / q.den`. -/
def le (p q : RatProb) : Prop := p.num * q.den ≤ q.num * p.den

instance (p q : RatProb) : Decidable (p.le q) :=
  inferInstanceAs (Decidable (p.num * q.den ≤ q.num * p.den))

/-- Exact cross-multiplied rational equivalence `p.num / p.den = q.num / q.den`. -/
def eqv (p q : RatProb) : Prop := p.num * q.den = q.num * p.den

def add (p q : RatProb) : RatProb :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def mul (p q : RatProb) : RatProb :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def sumList : List RatProb → RatProb
  | [] => zero
  | p :: ps => add p (sumList ps)

private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hgt : b + 1 ≤ a := by omega
    have hm := Nat.mul_le_mul_right c hgt
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

theorem eqv_refl (p : RatProb) : eqv p p := rfl

theorem eqv_symm {p q : RatProb} (h : eqv p q) : eqv q p := h.symm

theorem le_refl (p : RatProb) : le p p := Nat.le_refl _

theorem le_of_eqv {p q : RatProb} (h : eqv p q) : le p q := Nat.le_of_eq h

theorem eqv_of_le_antisymm {p q : RatProb} (h1 : le p q) (h2 : le q p) : eqv p q :=
  Nat.le_antisymm h1 h2

theorem le_trans {p q r : RatProb} (hpq : le p q) (hqr : le q r) : le p r := by
  unfold le at *
  apply nat_le_of_mul_le_mul_right q.den_pos
  have h1 : (p.num * r.den) * q.den = (p.num * q.den) * r.den := by
    rw [Nat.mul_assoc, Nat.mul_comm r.den q.den, ← Nat.mul_assoc]
  have h2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by
    rw [Nat.mul_assoc, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
  have h3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by
    rw [Nat.mul_assoc, Nat.mul_comm q.den p.den, ← Nat.mul_assoc]
  calc (p.num * r.den) * q.den
    _ = (p.num * q.den) * r.den := h1
    _ ≤ (q.num * p.den) * r.den := Nat.mul_le_mul_right r.den hpq
    _ = (q.num * r.den) * p.den := h2
    _ ≤ (r.num * q.den) * p.den := Nat.mul_le_mul_right p.den hqr
    _ = (r.num * p.den) * q.den := h3

theorem le_congr {p₁ p₂ q₁ q₂ : RatProb} (hp : eqv p₁ p₂) (hq : eqv q₁ q₂) (h : le p₁ q₁) :
    le p₂ q₂ :=
  le_trans (le_of_eqv (eqv_symm hp)) (le_trans h (le_of_eqv hq))

theorem add_le_add {a₁ a₂ b₁ b₂ : RatProb} (ha : le a₁ a₂) (hb : le b₁ b₂) :
    le (add a₁ b₁) (add a₂ b₂) := by
  unfold le add at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
      _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
      _ ≤ (a₂.num * a₁.den) * (b₁.den * b₂.den) := Nat.mul_le_mul_right _ ha
      _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
  · calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
      _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
      _ ≤ (b₂.num * b₁.den) * (a₁.den * a₂.den) := Nat.mul_le_mul_right _ hb
      _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl

end RatProb

/-- Hash-free Layer-1 `numRounds`-round public-coin Interactive Oracle Proof (`PublicCoinIop`). -/
structure PublicCoinIop (Stmt Msg : Type) (numRounds : Nat) where
  challengeCard : Fin numRounds → Nat
  h_chal_pos : ∀ r : Fin numRounds, 0 < challengeCard r
  inLang : Stmt → Prop
  verify : Stmt → List (Msg × Nat) → Bool

/-- Layer-1 Round-by-Round (`RBR`) soundness state function with explicit root/flip count `badCard r`. -/
structure RbrStateFunction {Stmt Msg : Type} {numRounds : Nat}
    (iop : PublicCoinIop Stmt Msg numRounds) where
  Live : Stmt → List (Msg × Nat) → Prop
  badCard : Fin numRounds → Nat
  doomed_init : ∀ x : Stmt, ¬ iop.inLang x → ¬ Live x []
  accept_implies_live :
    ∀ (x : Stmt) (tr : List (Msg × Nat)),
      tr.length = numRounds → iop.verify x tr = true → Live x tr
  round_flip_bound :
    ∀ (x : Stmt) (r : Fin numRounds) (pref : List (Msg × Nat)) (m : Msg),
      pref.length = r.1 →
      ¬ Live x pref →
      ∀ (L : List (Fin (iop.challengeCard r))), L.Nodup →
        (∀ ch ∈ L, ¬¬ Live x (pref ++ [(m, ch.1)])) →
        L.length ≤ badCard r

/-- Exact per-round RBR soundness error `badCard(r) / challengeCard(r)` as a `RatProb`. -/
def rbrRoundError {Stmt Msg : Type} {numRounds : Nat}
    {iop : PublicCoinIop Stmt Msg numRounds}
    (rbr : RbrStateFunction iop) (r : Fin numRounds) : RatProb :=
  ⟨rbr.badCard r, iop.challengeCard r, iop.h_chal_pos r⟩

/-- Degree-bounded univariate polynomial identity statement over `Fp61` (Layer 1, ideal oracle). -/
structure PolyZeroStmt (d : Nat) where
  poly : UniPoly Fp61
  len_le : poly.coeffs.length ≤ d + 1

/-- Single-round Schwartz–Zippel public-coin IOP checking `poly(γ) = 0` over `Fp61`. -/
def uniPolyIop (d : Nat) : PublicCoinIop (PolyZeroStmt d) Unit 1 where
  challengeCard := fun _ => p61
  h_chal_pos := fun _ => by decide
  inLang := fun s => ∀ c ∈ s.poly.coeffs, c = CommRingOps.zero
  verify := fun s tr =>
    match tr with
    | [((), ch)] =>
      if h : ch < p61 then decide (s.poly.eval ⟨ch, h⟩ = CommRingOps.zero) else false
    | _ => false

/-- Constructive Layer-1 `RbrStateFunction` for `uniPolyIop d` proving `badCard ≤ d` (`d / p61` in `RatProb`)
    with zero hash assumptions and zero collision disjuncts. -/
def uniPolyRbrState (d : Nat) : RbrStateFunction (uniPolyIop d) where
  Live := fun s tr =>
    match tr with
    | [] => s.poly.coeffs.all (fun c => decide (c = CommRingOps.zero)) = true
    | _ => (uniPolyIop d).verify s tr = true
  badCard := fun _ => d
  doomed_init := fun s hNotIn hAll => by
    rw [List.all_eq_true] at hAll
    exact hNotIn (fun c hc => of_decide_eq_true (hAll c hc))
  accept_implies_live := fun s tr hLen hVer => by
    cases tr with
    | nil => simp at hLen
    | cons _ _ => exact hVer
  round_flip_bound := fun s r pref m hPrefLen hDoomed L hNd hLiveNext => by
    cases pref with
    | cons _ _ =>
      simp at hPrefLen
    | nil =>
      have hAllFalse : s.poly.coeffs.all (fun c => decide (c = CommRingOps.zero)) = false := by
        cases hB : s.poly.coeffs.all (fun c => decide (c = CommRingOps.zero))
        · rfl
        · exact False.elim (hDoomed hB)
      obtain ⟨c, hcMem, hcNe⟩ := exists_ne_zero_of_all_false s.poly.coeffs hAllFalse
      let pts : List Fp61 := L.map (fun ch => ⟨ch.1, ch.2⟩)
      have hPtsNd : pts.Nodup :=
        List.Pairwise.map _
          (fun a b hab hEq => hab (Fin.ext (congrArg Fp61.val hEq))) hNd
      have hAllRoots : pts.filter (fun x => decide (s.poly.eval x = CommRingOps.zero)) = pts := by
        apply List.filter_eq_self.mpr
        intro x hx
        rcases List.mem_map.mp hx with ⟨ch, hchL, rfl⟩
        have hVer : (uniPolyIop d).verify s [(m, ch.1)] = true :=
          Decidable.of_not_not (hLiveNext ch hchL)
        have hchLt : ch.1 < p61 := ch.2
        cases m
        dsimp only [uniPolyIop] at hVer
        rwa [dite_eq_left hchLt] at hVer
      have hSz := schwartzZippel_roots_le_deg d s.poly pts hPtsNd s.len_le ⟨c, hcMem, hcNe⟩
      rw [hAllRoots] at hSz
      simpa [pts] using hSz

theorem uniPolyRbrState_ratProb (d : Nat) :
    rbrRoundError (uniPolyRbrState d) ⟨0, Nat.zero_lt_one⟩ = ⟨d, p61, by decide⟩ := rfl

end Dsig.Piop
