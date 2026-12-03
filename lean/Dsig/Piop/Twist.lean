/-
# `Dsig.Piop.Twist` — memory consistency and the pointwise Twist identities

The read/write memory relation proved by `crates/dsig-twist` (construction in
`notes/twist.md`), over any `LawfulCommRing` of values:

    mem_0 = init,   rv_j = mem_j[ra_j],   mem_{j+1} = mem_j[wa_j := wv_j].

1. `memAt` is the memory semantics and `val` the increment-defined memory
   `Val(k, j) = init k + Σ_{j' < j} [wa j' = k] · inc j'`.
2. `twist_identities_iff`: the identities (R) `rv j = Val (ra j) j` and
   (W) `wv j = inc j + Val (wa j) j` hold on all cycles iff `inc` is the true increment
   sequence and every read returns the last write.
3. `unitVector_iff_orth_sum`: a 0/1 vector is a unit vector iff its distinct entries multiply to
   zero (O) and its entries sum to one (S); `falsifier_char2_sum_one_not_unit` shows that (S) alone
   does not suffice when `1 + 1 = 0`.
4. Falsifiers: a stale read, a write to the wrong cell, a forged initial memory and a time-reversed
   trace each violate the identities and each satisfy one named weakening of them.
-/
import Dsig.Piop.Core

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. Semantics -/

/-- One cycle: read cell `ra` obtaining `rv`, then write `wv` to cell `wa`. -/
structure Cycle (R : Type) where
  ra : Nat
  rv : R
  wa : Nat
  wv : R

section Semantics

variable {R : Type} [LawfulCommRing R]

/-- The memory before cycle `j`: `mem_0 = init`, `mem_{j+1} = mem_j[wa_j := wv_j]`. -/
def memAt (init : Nat → R) (tr : Nat → Cycle R) : Nat → Nat → R
  | 0 => init
  | j + 1 => fun k => if k = (tr j).wa then (tr j).wv else memAt init tr j k

/-- `Val(k, j) = init k + Σ_{j' < j} [wa j' = k] · inc j'`, for an arbitrary column `inc`. -/
def val (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (k : Nat) : Nat → R
  | 0 => init k
  | j + 1 => add (val init tr inc k j) (if (tr j).wa = k then inc j else zero)

/-- Identity (R) on the first `T` cycles. -/
abbrev ReadId (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (T : Nat) : Prop :=
  ∀ j, j < T → (tr j).rv = val init tr inc (tr j).ra j

/-- Identity (W) on the first `T` cycles. -/
abbrev WriteId (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (T : Nat) : Prop :=
  ∀ j, j < T → (tr j).wv = add (inc j) (val init tr inc (tr j).wa j)

/-- Every read of the first `T` cycles returns the value last written to its cell. -/
abbrev Consistent (init : Nat → R) (tr : Nat → Cycle R) (T : Nat) : Prop :=
  ∀ j, j < T → (tr j).rv = memAt init tr j (tr j).ra

/-- `inc` is the true increment sequence: new value minus the value it overwrites. -/
abbrev TrueInc (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (T : Nat) : Prop :=
  ∀ j, j < T → inc j = sub (tr j).wv (memAt init tr j (tr j).wa)

theorem val_eq_memAt_of_writeId (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) :
    ∀ j, WriteId init tr inc j → ∀ k, val init tr inc k j = memAt init tr j k
  | 0, _, _ => rfl
  | j + 1, hW, k => by
    have ih := val_eq_memAt_of_writeId init tr inc j
      (fun j' hj' => hW j' (Nat.lt_succ_of_lt hj'))
    show add (val init tr inc k j) (if (tr j).wa = k then inc j else zero)
        = if k = (tr j).wa then (tr j).wv else memAt init tr j k
    by_cases h : (tr j).wa = k
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, hW j (Nat.lt_succ_self j), add_comm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm), add_zero, ih k]

theorem val_eq_memAt_of_trueInc (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) :
    ∀ j, TrueInc init tr inc j → ∀ k, val init tr inc k j = memAt init tr j k
  | 0, _, _ => rfl
  | j + 1, hI, k => by
    have ih := val_eq_memAt_of_trueInc init tr inc j
      (fun j' hj' => hI j' (Nat.lt_succ_of_lt hj'))
    show add (val init tr inc k j) (if (tr j).wa = k then inc j else zero)
        = if k = (tr j).wa then (tr j).wv else memAt init tr j k
    by_cases h : (tr j).wa = k
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, ih, hI j (Nat.lt_succ_self j), add_sub_cancel_left]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm), add_zero, ih k]

/-- **Memory consistency is equivalent to the pointwise Twist identities.**  For any column
`inc`, (R) and (W) hold on the first `T` cycles iff `inc` is the true increment sequence and
every read returns the last write. -/
theorem twist_identities_iff (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (T : Nat) :
    (ReadId init tr inc T ∧ WriteId init tr inc T) ↔
      (TrueInc init tr inc T ∧ Consistent init tr T) := by
  constructor
  · rintro ⟨hR, hW⟩
    have hv : ∀ j, j < T → ∀ k, val init tr inc k j = memAt init tr j k := fun j hj =>
      val_eq_memAt_of_writeId init tr inc j (fun j' hj' => hW j' (Nat.lt_trans hj' hj))
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have h := hW j hj
      rw [hv j hj] at h
      apply add_right_cancel (c := memAt init tr j (tr j).wa)
      rw [sub_add_cancel]
      exact h.symm
    · rw [hR j hj, hv j hj]
  · rintro ⟨hI, hC⟩
    have hv : ∀ j, j < T → ∀ k, val init tr inc k j = memAt init tr j k := fun j hj =>
      val_eq_memAt_of_trueInc init tr inc j (fun j' hj' => hI j' (Nat.lt_trans hj' hj))
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hC j hj, hv j hj]
    · rw [hv j hj, hI j hj, sub_add_cancel]

/-- A trace given as a list of cycles, padded with an idle cycle at cell 0. -/
def ofList (l : List (Cycle R)) : Nat → Cycle R :=
  fun j => l.getD j ⟨0, zero, 0, zero⟩

/-- `twist_identities_iff` for a trace given as a list. -/
theorem twist_identities_iff_list (init : Nat → R) (l : List (Cycle R)) (inc : Nat → R) :
    (ReadId init (ofList l) inc l.length ∧ WriteId init (ofList l) inc l.length) ↔
      (TrueInc init (ofList l) inc l.length ∧ Consistent init (ofList l) l.length) :=
  twist_identities_iff init (ofList l) inc l.length

/-! ## 2. `Val` as a sum over an order relation -/

/-- `Σ_{i < n} f i`. -/
def sumTo (f : Nat → R) : Nat → R
  | 0 => zero
  | n + 1 => add (sumTo f n) (f n)

theorem sumTo_congr {f g : Nat → R} : ∀ n, (∀ i, i < n → f i = g i) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show add (sumTo f n) (f n) = add (sumTo g n) (g n)
    rw [sumTo_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_eq_zero {f : Nat → R} : ∀ n, (∀ i, i < n → f i = zero) → sumTo f n = zero
  | 0, _ => rfl
  | n + 1, h => by
    show add (sumTo f n) (f n) = zero
    rw [sumTo_eq_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
      add_zero]

/-- Terms that vanish from `m` on do not contribute: `Σ_{i < m + e} f i = Σ_{i < m} f i`. -/
theorem sumTo_extend {f : Nat → R} (m : Nat) (h : ∀ i, m ≤ i → f i = zero) :
    ∀ e, sumTo f (m + e) = sumTo f m
  | 0 => rfl
  | e + 1 => by
    show add (sumTo f (m + e)) (f (m + e)) = sumTo f m
    rw [sumTo_extend m h e, h (m + e) (Nat.le_add_right m e), add_zero]

/-- The memory defined through an arbitrary order relation on cycles over a horizon `T`:
`init k + Σ_{j' < T, before j' j} [wa j' = k] · inc j'`. -/
def valOrd (before : Nat → Nat → Bool) (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R)
    (T k j : Nat) : R :=
  add (init k) (sumTo (fun j' => if before j' j = true ∧ (tr j').wa = k then inc j' else zero) T)

/-- The sum-check form of `Val` (the cycle sum-check of `notes/twist.md`, with `before` the
strict order `LT`) agrees with `val` on every cycle up to the horizon. -/
theorem val_eq_valOrd_lt (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (T k j : Nat)
    (hj : j ≤ T) :
    val init tr inc k j = valOrd (fun a b => decide (a < b)) init tr inc T k j := by
  have hpre : ∀ n, n ≤ j → val init tr inc k n = add (init k)
      (sumTo (fun j' => if decide (j' < j) = true ∧ (tr j').wa = k then inc j' else zero) n) := by
    intro n
    induction n with
    | zero => intro _; exact (add_zero _).symm
    | succ n ih =>
      intro hn
      show add (val init tr inc k n) (if (tr n).wa = k then inc n else zero) = add (init k)
        (add (sumTo _ n) (if decide (n < j) = true ∧ (tr n).wa = k then inc n else zero))
      rw [ih (Nat.le_of_succ_le hn), add_assoc]
      have hlt : decide (n < j) = true := decide_eq_true hn
      by_cases h : (tr n).wa = k
      · rw [ite_eq_left h, ite_eq_left ⟨hlt, h⟩]
      · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.2)]
  obtain ⟨e, rfl⟩ : ∃ e, T = j + e := ⟨T - j, by omega⟩
  unfold valOrd
  rw [sumTo_extend j (fun i hi => ite_eq_right (fun hh => by
    have : i < j := of_decide_eq_true hh.1
    omega)) e]
  exact hpre j (Nat.le_refl j)

/-! ## 3. One-hot vectors: (S) and (O) -/

/-- `a` restricted to `k < N` is a unit vector. -/
abbrev IsUnitVector (a : Nat → R) (N : Nat) : Prop :=
  ∃ k₀, k₀ < N ∧ ∀ k, k < N → a k = if k = k₀ then one else zero

theorem all_zero_or_exists_one {a : Nat → R} :
    ∀ N, (∀ k, k < N → a k = zero ∨ a k = one) →
      (∀ k, k < N → a k = zero) ∨ ∃ k, k < N ∧ a k = one
  | 0, _ => Or.inl (fun _ hk => absurd hk (Nat.not_lt_zero _))
  | N + 1, h => by
    rcases all_zero_or_exists_one N (fun k hk => h k (Nat.lt_succ_of_lt hk)) with hz | ⟨k, hk, h1⟩
    · rcases h N (Nat.lt_succ_self N) with hN | hN
      · left
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hz k hlt
        · exact hN
      · exact Or.inr ⟨N, Nat.lt_succ_self N, hN⟩
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, h1⟩

theorem sumTo_indicator (k₀ : Nat) :
    ∀ N, sumTo (fun k => if k = k₀ then (one : R) else zero) N = if k₀ < N then one else zero
  | 0 => by rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  | N + 1 => by
    show add (sumTo _ N) (if N = k₀ then (one : R) else zero) = _
    rw [sumTo_indicator k₀ N]
    by_cases h : N = k₀
    · subst h
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), zero_add]
    · rw [ite_eq_right h, add_zero]
      by_cases hlt : k₀ < N
      · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- **One-hot check.**  A 0/1-valued vector over a ring with `1 ≠ 0` is a unit vector iff
distinct entries multiply to zero (the Boolean-point form of (O)) and the entries sum to one
(S). -/
theorem unitVector_iff_orth_sum (hne : (one : R) ≠ zero) (a : Nat → R) (N : Nat)
    (h01 : ∀ k, k < N → a k = zero ∨ a k = one) :
    IsUnitVector a N ↔
      ((∀ k l, k < N → l < N → k ≠ l → mul (a k) (a l) = zero) ∧ sumTo a N = one) := by
  constructor
  · rintro ⟨k₀, hk₀, hu⟩
    refine ⟨fun k l hk hl hkl => ?_, ?_⟩
    · rw [hu k hk, hu l hl]
      by_cases h : k = k₀
      · have hl' : ¬ l = k₀ := fun e => hkl (h.trans e.symm)
        rw [show (if l = k₀ then (one : R) else zero) = zero from ite_eq_right hl',
          LawfulCommRing.mul_zero]
      · rw [ite_eq_right h, LawfulCommRing.zero_mul]
    · rw [sumTo_congr N hu, sumTo_indicator, ite_eq_left hk₀]
  · rintro ⟨hO, hS⟩
    rcases all_zero_or_exists_one N h01 with hz | ⟨k₀, hk₀, h1⟩
    · exact absurd (hS.symm.trans (sumTo_eq_zero N hz)) hne
    · refine ⟨k₀, hk₀, fun k hk => ?_⟩
      by_cases h : k = k₀
      · rw [ite_eq_left h, h, h1]
      · rw [ite_eq_right h]
        have := hO k k₀ hk hk₀ h
        rwa [h1, mul_one] at this

end Semantics

/-! ## 4. Characteristic 2: (S) alone is not a one-hot check -/

/-- `GF(2)`: `Bool` with `xor` and `and`. -/
abbrev boolRing : LawfulCommRing Bool where
  zero := false
  one := true
  add := xor
  mul := and
  neg := id
  sub := xor
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

attribute [local instance] boolRing

/-- The weight-3 vector `(1, 1, 1, 0)` over `GF(2)`. -/
def weight3 : Nat → Bool := fun k => decide (k < 3)

/-- Over `GF(2)` a vector of Hamming weight 3 passes the sum-is-one check (S)… -/
theorem falsifier_char2_sum_one_weight3 : sumTo weight3 4 = (one : Bool) := by decide

/-- …although it is not a unit vector… -/
theorem falsifier_char2_sum_one_not_unit : ¬ IsUnitVector weight3 4 := by decide

/-- …and the orthogonality check (O) is what rejects it. -/
theorem falsifier_char2_orth_rejects_weight3 :
    ¬ (∀ k l, k < 4 → l < 4 → k ≠ l → mul (weight3 k) (weight3 l) = (zero : Bool)) :=
  fun h => absurd (h 0 1 (by decide) (by decide) (by decide)) (by decide)

/-! ## 5. Falsifiers: four forged traces, each rejected by the identities and accepted by one
weakening of them -/

namespace Falsifiers

/-- Zero memory. -/
def init0 : Nat → Int := fun _ => 0

/-- Honest two-cycle trace on cell 0: read 0 and write 5, then read 5 and write 7. -/
def honest : Nat → Cycle Int
  | 0 => ⟨0, 0, 0, 5⟩
  | _ => ⟨0, 5, 0, 7⟩

def honestInc : Nat → Int
  | 0 => 5
  | _ => 2

theorem honest_accepted : ReadId init0 honest honestInc 2 ∧ WriteId init0 honest honestInc 2 := by
  decide

/-- Stale read: the second read returns the initial 0 instead of the 5 just written. -/
def stale : Nat → Cycle Int
  | 0 => ⟨0, 0, 0, 5⟩
  | _ => ⟨0, 0, 0, 7⟩

theorem falsifier_stale_read_rejected : ¬ ReadId init0 stale honestInc 2 := by decide

/-- A checker without (R) accepts the stale read. -/
theorem falsifier_stale_read_passes_without_read_check : WriteId init0 stale honestInc 2 := by decide

/-- Memory with 2 in cell 1 and 0 elsewhere. -/
def init1 : Nat → Int := fun k => if k = 1 then 2 else 0

/-- Write to the wrong cell: cycle 0 claims to write 5 to cell 0 but its increment `5 - 2` is
taken against cell 1, so cell 0 silently becomes 3, which the next read then returns. -/
def wrongCell : Nat → Cycle Int
  | 0 => ⟨0, 0, 0, 5⟩
  | _ => ⟨0, 3, 0, 3⟩

def wrongCellInc : Nat → Int
  | 0 => 3
  | _ => 0

theorem falsifier_wrong_cell_rejected : ¬ WriteId init1 wrongCell wrongCellInc 2 := by decide

/-- A checker without (W) accepts the write to the wrong cell. -/
theorem falsifier_wrong_cell_passes_without_write_check : ReadId init1 wrongCell wrongCellInc 2 := by
  decide

/-- Forged initial memory: the trace reads 9 from cell 0 of a zero memory. -/
def forged : Nat → Cycle Int
  | 0 => ⟨0, 9, 0, 9⟩
  | _ => ⟨0, 9, 0, 9⟩

def zeroInc : Nat → Int := fun _ => 0

theorem falsifier_forged_init_rejected :
    ¬ (ReadId init0 forged zeroInc 2 ∧ WriteId init0 forged zeroInc 2) := by decide

/-- A checker that lets the prover choose the initial memory accepts it. -/
theorem falsifier_forged_init_passes_with_free_init :
    ∃ init' : Nat → Int, ReadId init' forged zeroInc 2 ∧ WriteId init' forged zeroInc 2 :=
  ⟨fun _ => 9, by decide⟩

/-- Reordered trace: the honest trace with its two cycles exchanged. -/
def reversed : Nat → Cycle Int
  | 0 => ⟨0, 5, 0, 7⟩
  | _ => ⟨0, 0, 0, 5⟩

def reversedInc : Nat → Int
  | 0 => 2
  | _ => 5

theorem falsifier_reordered_rejected :
    ¬ (ReadId init0 reversed reversedInc 2 ∧ WriteId init0 reversed reversedInc 2) := by decide

/-- A checker whose order relation is `>` instead of `<` accepts the reordered trace. -/
theorem falsifier_reordered_passes_with_gt :
    (∀ j, j < 2 → (reversed j).rv
        = valOrd (fun a b => decide (b < a)) init0 reversed reversedInc 2 (reversed j).ra j) ∧
    (∀ j, j < 2 → (reversed j).wv = add (reversedInc j)
        (valOrd (fun a b => decide (b < a)) init0 reversed reversedInc 2 (reversed j).wa j)) := by
  decide

/-- With the real order `<` the same `valOrd` checker rejects it (`val_eq_valOrd_lt`). -/
theorem falsifier_reordered_rejected_valOrd :
    ¬ (∀ j, j < 2 → (reversed j).rv
        = valOrd (fun a b => decide (a < b)) init0 reversed reversedInc 2 (reversed j).ra j) := by
  decide

end Falsifiers

end Dsig.Piop.Twist
