import Dsig.Infer.Compile

/-! # `Dsig.Infer.Gadgets`: each advice gadget pins the instruction's value

`compile` defines the result of `shr`, `clamp`, `isqrt` and `divf` from advice limbs and ties it
to the instruction by zero wires and range checks (`Dsig.Infer.Compile`). The theorems here are
the integer facts those constraints rest on: whatever limbs a prover supplies, constraints that
hold leave one value, the one `Instr.exec` computes.

* `shr_pins`: `a = q 2^s + r` with `0 ≤ r < 2^s` gives `q = a / 2^s`.
* `clamp_pins`: flags in `{0, 1}`, `o = a - hi a - lo a + hi MAX + lo MIN` inside `[MIN, MAX]`,
  and `hi (a - MAX - 1) ≥ 0`, `lo (MIN - 1 - a) ≥ 0` give `o = clampInt MIN MAX a`.
* `divf_pins`: `a = q b + r` with `0 ≤ r ≤ b - 1` gives `q = a / b`.
* `isqrt_pins`: `0 ≤ a - s² ≤ 2 s` gives `s = floorSqrt a` (`sqrt_pins`, `sqrt_unique`,
  `floorSqrt_spec`).
* `limbVal_lt`: the limbs of a range check, each below its table's length, hold a value below
  `2^bits`.
* `ofInt_add`, `ofInt_mul`, `ofInt_inj`: `ofInt` is a ring homomorphism into `F_p` and is
  injective on `|z| ≤ 2^59`, the bound `Prog.bounds` keeps (`limit`): an equation between
  field wires that hold bounded integers is the equation between the integers.

They are stated over the integers the wires hold. That the wires of `compile p` do hold those
integers, edge by edge, is the induction over `compileInstr` that joins them to
`Net.Holds`; it is not in this file.
-/
namespace Dsig.Infer

open Dsig.Piop

set_option autoImplicit false

theorem shr_pins (a q r : Int) (s : Nat) (h : a = q * 2 ^ s + r) (h0 : 0 ≤ r) (h1 : r < 2 ^ s) :
    q = a / 2 ^ s := by
  have hp : (2 : Int) ^ s ≠ 0 := by
    have : (0 : Int) < 2 ^ s := Int.pow_pos (by decide)
    omega
  rw [h, Int.add_comm, Int.add_mul_ediv_right _ _ hp, Int.ediv_eq_zero_of_lt h0 h1]
  omega

theorem divf_pins (a b q r : Int) (h : a = q * b + r) (h0 : 0 ≤ r) (h1 : r ≤ b - 1) : q = a / b := by
  have hb : b ≠ 0 := by omega
  rw [h, Int.add_comm, Int.add_mul_ediv_right _ _ hb, Int.ediv_eq_zero_of_lt h0 (by omega)]
  omega

theorem clamp_pins (a o lo hi fh fl : Int) (hle : lo ≤ hi)
    (hfh : fh = 0 ∨ fh = 1) (hfl : fl = 0 ∨ fl = 1)
    (ho : o = a - fh * a - fl * a + fh * hi + fl * lo)
    (hlo : lo ≤ o) (hhi : o ≤ hi)
    (habove : 0 ≤ fh * (a - hi - 1)) (hbelow : 0 ≤ fl * (lo - 1 - a)) :
    o = clampInt lo hi a := by
  unfold clampInt
  rcases hfh with rfl | rfl <;> rcases hfl with rfl | rfl <;> simp only [Int.zero_mul, Int.one_mul] at * <;>
    split <;> (try split) <;> omega

/-- The range checks of `isqrt` say `s` is a floor square root of `a`. -/
theorem sqrt_pins (a s : Int) (hd : 0 ≤ a - s * s) (he : a - s * s ≤ 2 * s) :
    s * s ≤ a ∧ a < (s + 1) * (s + 1) := by
  refine ⟨by omega, ?_⟩
  have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  omega

/-- A floor square root is unique. -/
theorem sqrt_unique (a s t : Int) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : s * s ≤ a) (h2 : a < (s + 1) * (s + 1)) (h3 : t * t ≤ a) (h4 : a < (t + 1) * (t + 1)) :
    s = t := by
  have mono : ∀ x y : Int, 0 ≤ x → x + 1 ≤ y → (x + 1) * (x + 1) ≤ y * y := fun x y hx hxy =>
    Int.mul_le_mul hxy hxy (by omega) (by omega)
  rcases Int.lt_trichotomy s t with h | h | h
  · have := mono s t hs (by omega); omega
  · exact h
  · have := mono t s ht (by omega); omega

/-- The value of little-endian limbs in base `256`. -/
def limbVal : List Nat → Nat
  | [] => 0
  | v :: vs => v + 256 * limbVal vs

/-- **A range check is a range.** Limbs read through identity tables of `256` entries, the top
one through a table of `2^m` entries, hold a value below `2^(8 n + m)`: what `rangeCheck v bits`
ties `v` to lies in `[0, 2^bits)`. -/
theorem limbVal_lt : ∀ (vs : List Nat) (v m : Nat), (∀ x ∈ vs, x < 256) → v < 2 ^ m →
    limbVal (vs ++ [v]) < 2 ^ (8 * vs.length + m)
  | [], v, m, _, hv => by simpa [limbVal] using hv
  | x :: vs, v, m, hx, hv => by
    have ih := limbVal_lt vs v m (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hv
    have h0 : x < 256 := hx x (List.mem_cons_self ..)
    have hp : 2 ^ (8 * (x :: vs).length + m) = 256 * 2 ^ (8 * vs.length + m) := by
      rw [List.length_cons, show 8 * (vs.length + 1) + m = 8 + (8 * vs.length + m) by omega, Nat.pow_add]
    simp only [List.cons_append, limbVal]
    rw [hp]
    omega

theorem floorSqrtGo_spec (n : Nat) : ∀ (k r : Nat), r * r ≤ n → n < (r + 2 ^ k) * (r + 2 ^ k) →
    floorSqrtGo n k r * floorSqrtGo n k r ≤ n ∧ n < (floorSqrtGo n k r + 1) * (floorSqrtGo n k r + 1)
  | 0, r, h1, h2 => by simpa [floorSqrtGo] using ⟨h1, h2⟩
  | k + 1, r, h1, h2 => by
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    unfold floorSqrtGo
    split
    · rename_i hle
      exact floorSqrtGo_spec n k (r + 2 ^ k) hle (by rw [Nat.add_assoc, ← hp]; exact h2)
    · rename_i hgt
      exact floorSqrtGo_spec n k r h1 (by omega)

/-- `floorSqrt n` is the floor square root of any `n < 2^64`. -/
theorem floorSqrt_spec (n : Nat) (h : n < 2 ^ 64) :
    floorSqrt n * floorSqrt n ≤ n ∧ n < (floorSqrt n + 1) * (floorSqrt n + 1) :=
  floorSqrtGo_spec n 32 0 (by omega) (by simpa using h)

/-- **`isqrt` is pinned**: a nonnegative `s` passing the instruction's two range checks on an
`a` in `[0, 2^64)` is the value `Instr.exec` computes. -/
theorem isqrt_pins (a s : Int) (ha : 0 ≤ a) (hlt : a < 2 ^ 64) (hs : 0 ≤ s)
    (hd : 0 ≤ a - s * s) (he : a - s * s ≤ 2 * s) : s = (floorSqrt a.toNat : Nat) := by
  have hn : a.toNat < 2 ^ 64 := by omega
  obtain ⟨f1, f2⟩ := floorSqrt_spec a.toNat hn
  obtain ⟨s1, s2⟩ := sqrt_pins a s hd he
  have ha' : ((a.toNat : Nat) : Int) = a := Int.toNat_of_nonneg ha
  refine sqrt_unique a s (floorSqrt a.toNat : Nat) hs (Int.natCast_nonneg _) s1 s2 ?_ ?_
  · rw [← ha']; exact_mod_cast f1
  · rw [← ha']; exact_mod_cast f2

/-! ## `ofInt` is a ring homomorphism, injective on bounded integers -/

theorem p61_eq : p61 = 2287828610704211969 := by decide

theorem ofInt_val (z : Int) : ((ofInt z).val : Int) = z % 2287828610704211969 := by
  unfold ofInt
  split
  · simp only [Fp61.ofNat, p61_eq]
    omega
  · rw [Fp61.neg_val]
    simp only [Fp61.ofNat, p61_eq]
    omega

theorem ofInt_add (a b : Int) : ofInt (a + b) = Fp61.add (ofInt a) (ofInt b) := by
  apply Fp61.ext
  have h1 := ofInt_val (a + b)
  have h2 := ofInt_val a
  have h3 := ofInt_val b
  have h4 := Fp61.add_val (ofInt a) (ofInt b)
  rw [p61_eq] at h4
  omega

theorem ofInt_mul (a b : Int) : ofInt (a * b) = Fp61.mul (ofInt a) (ofInt b) := by
  apply Fp61.ext
  have h1 := ofInt_val (a * b)
  have h2 := ofInt_val a
  have h3 := ofInt_val b
  have h4 : (((Fp61.mul (ofInt a) (ofInt b)).val : Nat) : Int) =
      (((ofInt a).val : Int) * ((ofInt b).val : Int)) % 2287828610704211969 := by
    rw [Fp61.mul_val, p61_eq]; omega
  rw [h2, h3, ← Int.mul_emod] at h4
  omega

/-- Integers within `limit` that agree in the field are equal. -/
theorem ofInt_inj (a b : Int) (ha : -limit ≤ a ∧ a ≤ limit) (hb : -limit ≤ b ∧ b ≤ limit)
    (h : ofInt a = ofInt b) : a = b := by
  have hv : a % 2287828610704211969 = b % 2287828610704211969 := by rw [← ofInt_val, ← ofInt_val, h]
  have hl : limit = 576460752303423488 := by decide
  omega

end Dsig.Infer
