-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.MultiLevelBitz

/-!
# Integer arithmetic over the virtual bit views of multi-level BitZ

Binary Jolt §§6.1–6.4 and 6.8. The class equations below are for the 64-bit
instructions. The two exceptional DIV results, the sign of REM, and the range
guard on a modular result are part of the statements.

The integer lemmas take exact equations. The modular versions retain the
bad-prime event for the *fixed* residual and bound the number of distinct
primes in it. The guard and comparison hypotheses are separate. The level
checks below are individual linear queries into the source words. Batching
those queries, routing pointers to the right cycle and proving the guards by
sum-check are outside these statements.
-/

set_option autoImplicit false

namespace Dsig.Crypto.MultiLevelBitz.Arithmetic

open Dsig.Spine.IntMulBitzLevels
open Dsig.Spine.IntMulBitz (wsum selSum)
open Dsig.Spine.IntMulExponent (bitsVal bitsVal_testBit)
open Dsig.Sidecar.Prime (IsPrime)

abbrev Word := BitVec 64

/-- The third view is the written result, recovered by xor on the base trace. -/
structure Views (α : Type) where
  a : α
  b : α
  o : α

def fromTrace (rs1 rs2 rdPre inc : Word) : Views Word :=
  ⟨rs1, rs2, rdPre ^^^ inc⟩

/-- W is the one advice word. The other inputs here are trace flags. -/
structure Advice where
  w : Word
  zero : Bool
  overflow : Bool
  k : BitVec 6

def Advice.quot (d : Advice) : Nat := d.w.toNat / 2 ^ d.k.toNat
def Advice.gap (d : Advice) : Nat := d.w.toNat % 2 ^ d.k.toNat

inductive Op where
  | mul | mulh | div | rem

/-- Table 12 with the sign-controlled complement evaluated over the integers. -/
def residual (v : Views Word) (d : Advice) : Op → Int
  | .mul => Int.ofNat (v.a.toNat * v.b.toNat) - Int.ofNat (v.o.toNat + 2^64 * d.w.toNat)
  | .mulh => v.a.toInt * v.b.toInt - (↑d.w.toNat + 2^64 * v.o.toInt)
  | .div => v.b.toInt * v.o.toInt -
      (v.a.toInt - (if v.a.toInt < 0 then -(d.w.toNat : Int) else ↑d.w.toNat) +
        (if d.overflow then 2^64 else 0))
  | .rem => Int.ofNat (v.b.toInt.natAbs * d.quot + v.o.toInt.natAbs) - Int.ofNat v.a.toInt.natAbs

/-- Boolean selectors expressed by cases. In the REM nonzero branch the gap
equation simultaneously enforces the strict bound on the remainder. -/
def guards (v : Views Word) (d : Advice) : Op → Prop
  | .mul | .mulh => True
  | .div =>
      (if d.zero then v.b.toInt = 0 ∧ v.o.toInt = -1
       else d.w.toNat < v.b.toInt.natAbs) ∧
      (d.overflow = true → v.b.toInt = -1)
  | .rem =>
      (if d.zero then v.b.toInt = 0 ∧ d.gap = 0
       else v.b.toInt.natAbs = v.o.toInt.natAbs + d.gap + 1) ∧
      (v.o.toInt ≠ 0 → (v.o.toInt < 0 ↔ v.a.toInt < 0))

/-- RISC-V signed division truncates toward zero. Its two exceptional cases
are division by zero and the overflow of MIN / -1. -/
def div64 (a b : Int) : Int :=
  if b = 0 then -1 else if a = -(2^63) ∧ b = -1 then -(2^63) else a.tdiv b

/-- MULH rounds down. REM uses truncated division, including tmod a 0 = a. -/
def correct (v : Views Word) : Op → Prop
  | .mul => v.o.toNat = v.a.toNat * v.b.toNat % 2^64
  | .mulh => v.o.toInt = v.a.toInt * v.b.toInt / 2^64
  | .div => v.o.toInt = div64 v.a.toInt v.b.toInt
  | .rem => v.o.toInt = v.a.toInt.tmod v.b.toInt

private theorem div_unique {a b o : Int} {w : Nat} {ν : Bool}
    (ha : -(2^63) ≤ a) (ho : -(2^63) ≤ o) (ho' : o < 2^63)
    (hw : w < b.natAbs) (hν : ν = true → b = -1)
    (he : b * o = a - (if a < 0 then -(w : Int) else ↑w) + (if ν then 2^64 else 0)) :
    o = div64 a b := by
  have hb : b ≠ 0 := by omega
  rw [div64, ite_eq_right hb]
  cases ν with
  | true =>
    have hm := hν rfl
    subst b
    have hw0 : w = 0 := by omega
    simp [hw0] at he
    have ha0 : a = -(2^63) := by omega
    rw [ite_eq_left ⟨ha0, rfl⟩]
    omega
  | false =>
    have ht : a.tdiv b = o := by
      by_cases hs : a < 0
      · simp only [ite_eq_left hs, Bool.false_eq_true, ite_false] at he
        exact ((Int.tdiv_tmod_unique' (r := -(w : Int)) (by omega : a ≤ 0) hb).2
          ⟨by omega, by omega, by omega⟩).1
      · simp only [ite_eq_right hs, Bool.false_eq_true, ite_false] at he
        exact ((Int.tdiv_tmod_unique (r := (w : Int)) (by omega : 0 ≤ a) hb).2
          ⟨by omega, by omega, by omega⟩).1
    split
    · next h =>
        rw [h.1, h.2, show (-(2^63) : Int).tdiv (-1) = 2^63 by decide +kernel] at ht
        omega
    · exact ht.symm

private theorem rem_unique {a b o : Int} {Q : Nat}
    (he : b.natAbs * Q + o.natAbs = a.natAbs)
    (hlt : b = 0 ∨ o.natAbs < b.natAbs)
    (hs : o ≠ 0 → (o < 0 ↔ a < 0)) : o = a.tmod b := by
  have habs : (a.tmod b).natAbs = o.natAbs := by
    rw [Int.natAbs_tmod]
    rcases hlt with h0 | hlt
    · simp [h0] at he ⊢
      exact he.symm
    · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  by_cases h : o = 0
  · omega
  have hsign := hs h
  by_cases ha : 0 ≤ a
  · have := Int.tmod_nonneg b ha
    omega
  · have hn := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at hn
    omega

/-- The integer implication of Lemma 6.1 for four RV64M classes. -/
theorem rv64m_integer (v : Views Word) (d : Advice) (op : Op)
    (he : residual v d op = 0) (hg : guards v d op) : correct v op := by
  cases op <;> simp only [Int.ofNat_eq_natCast, residual, guards, correct] at he hg ⊢
  · have eq : v.a.toNat * v.b.toNat = v.o.toNat + 2^64 * d.w.toNat := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.o.isLt]
  · symm
    apply (Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 2^64)).2
    have hw := d.w.isLt
    rw [Int.mul_comm v.o.toInt]
    omega
  · rcases hg with ⟨hz, hν⟩
    split at hz
    · rw [hz.2, div64, ite_eq_left hz.1]
    · exact div_unique (BitVec.le_toInt _) (BitVec.le_toInt _) BitVec.toInt_lt hz hν (by omega)
  · rcases hg with ⟨hz, hs⟩
    apply rem_unique (Q := d.quot) (by omega) _ hs
    split at hz
    · exact .inl hz.1
    · exact .inr (by omega)

theorem rv64m_bound (v : Views Word) (d : Advice) (op : Op) :
    (residual v d op).natAbs < 2^128 := by
  have ho := v.o.isLt
  have hw := d.w.isLt
  have hao := BitVec.le_toInt v.o
  have hbo := BitVec.toInt_lt (x := v.o)
  cases op <;> simp only [Int.ofNat_eq_natCast, residual]
  · have hp := Nat.mul_lt_mul_of_lt_of_lt v.a.isLt v.b.isLt
    omega
  · have hp := BitVec.toInt_mul_toInt_le (x := v.a) (y := v.b)
    have hn := BitVec.le_toInt_mul_toInt (x := v.a) (y := v.b)
    omega
  · have hp := BitVec.toInt_mul_toInt_le (x := v.b) (y := v.o)
    have hn := BitVec.le_toInt_mul_toInt (x := v.b) (y := v.o)
    have ha := BitVec.le_toInt v.a
    have ha' := BitVec.toInt_lt (x := v.a)
    split <;> split <;> omega
  · have ha := BitVec.le_toInt v.a
    have ha' := BitVec.toInt_lt (x := v.a)
    have hb := BitVec.le_toInt v.b
    have hb' := BitVec.toInt_lt (x := v.b)
    have hq : d.quot ≤ d.w.toNat := Nat.div_le_self _ _
    have hp := Nat.mul_le_mul (show v.b.toInt.natAbs ≤ 2^63 by omega)
      (show d.quot ≤ 2^64 by omega)
    omega

/-! ## Four-limb modular operations (§6.8) -/

abbrev Block := Fin 4 → Word

/-- Four little-endian words of the RAM port. -/
def unpack (b : Block) : Nat :=
  (b 0).toNat + 2^64 * ((b 1).toNat + 2^64 * ((b 2).toNat + 2^64 * (b 3).toNat))

theorem unpack_lt (b : Block) : unpack b < 2^256 := by
  have := (b 0).isLt
  have := (b 1).isLt
  have := (b 2).isLt
  have := (b 3).isLt
  unfold unpack
  omega

inductive BigOp where
  | mul | inv

def bigResidual (v : Views Block) (p Q : Nat) : BigOp → Int
  | .mul => Int.ofNat (unpack v.a * unpack v.b) - Int.ofNat (p * Q + unpack v.o)
  | .inv => Int.ofNat (unpack v.o * unpack v.b) - Int.ofNat (p * Q + 1)

def bigCorrect (v : Views Block) (p : Nat) : BigOp → Prop
  | .mul => unpack v.o = unpack v.a * unpack v.b % p
  | .inv => unpack v.o < p ∧ unpack v.o * unpack v.b % p = 1 ∧ ¬p ∣ unpack v.b

/-- The unsigned slack rules out a noncanonical answer even when the equation
alone would hold. A multiple of p cannot satisfy the inversion equation. -/
theorem modular_integer (v : Views Block) (op : BigOp) {p Q S : Nat} (hp : 1 < p)
    (he : bigResidual v p Q op = 0) (hg : unpack v.o + S + 1 = p) :
    bigCorrect v p op := by
  have ho : unpack v.o < p := by omega
  cases op <;> simp only [Int.ofNat_eq_natCast, bigResidual, bigCorrect] at he ⊢
  · have eq : unpack v.a * unpack v.b = p * Q + unpack v.o := by omega
    rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]
  · have eq : unpack v.o * unpack v.b = p * Q + 1 := by omega
    have one : unpack v.o * unpack v.b % p = 1 := by
      rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    refine ⟨ho, one, ?_⟩
    intro h
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd h (unpack v.o))
    omega

/-- For multiplication take ℓ equal to the modulus bit length. For inversion
take ℓ = 256 and the 256-bit quotient fits the same (looser) bound. -/
theorem modular_bound (v : Views Block) (op : BigOp) {p Q S ℓ : Nat}
    (hp : 1 < p) (hpw : p < 2^ℓ) (hℓ : ℓ ≤ 256)
    (hQ : Q < 2^(513 - ℓ)) (hg : unpack v.o + S + 1 = p) :
    (bigResidual v p Q op).natAbs < 2^513 := by
  have upper : p * Q + p < 2^513 := by
    have h := Nat.mul_lt_mul_of_lt_of_le hpw (show Q + 1 ≤ 2^(513 - ℓ) by omega)
      (Nat.two_pow_pos _)
    rw [Nat.mul_succ, ← Nat.pow_add, Nat.add_sub_of_le (by omega : ℓ ≤ 513)] at h
    exact h
  cases op <;> simp only [Int.ofNat_eq_natCast, bigResidual]
  · have := Nat.mul_lt_mul_of_lt_of_lt (unpack_lt v.a) (unpack_lt v.b)
    omega
  · have := Nat.mul_lt_mul_of_lt_of_lt (unpack_lt v.o) (unpack_lt v.b)
    omega

/-! ## Prime collisions for a fixed nonzero residual (Lemma 6.3) -/

def Collision (q : Nat) (δ : Int) : Prop := δ ≠ 0 ∧ q ∣ δ.natAbs

theorem zero_or_collision {q : Nat} {δ : Int} (hm : δ % (q : Int) = 0) :
    δ = 0 ∨ Collision q δ := by
  by_cases h : δ = 0
  · exact .inl h
  · exact .inr ⟨h, Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr hm)⟩

private theorem prime_mem_product {p : Nat} (hp : IsPrime p) {ps : List Nat}
    (hps : ∀ r ∈ ps, IsPrime r) (hd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons r rs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul hd with hr | hrs
    · exact List.mem_cons.mpr (.inl (hp.eq_of_dvd (hps r (by simp)) hr))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => hps x (by simp [hx])) hrs))

private theorem distinct_product {ps : List Nat} {δ : Int} (hn : ps.Nodup)
    (hs : ∀ p ∈ ps, IsPrime p ∧ 2^114 ≤ p ∧ Collision p δ) :
    ps.prod ∣ δ.natAbs ∧ (2^114)^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    have tail : ∀ r ∈ ps, IsPrime r ∧ 2^114 ≤ r ∧ Collision r δ :=
      fun r hr => hs r (by simp [hr])
    obtain ⟨hd, hl⟩ := ih hn' tail
    obtain ⟨hp, hmin, _, hpδ⟩ := hs p (by simp)
    have hc := hp.coprime_of_not_dvd (fun h => hnot (prime_mem_product hp
      (ps := ps) (fun r hr => (tail r hr).1) h))
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ (2^114), List.prod_cons]
    exact ⟨hc.mul_dvd_of_dvd_of_dvd hpδ hd, Nat.mul_le_mul hmin hl⟩

/-- The bound is independent of the number of records. A fixed failing
record must vanish for any prime making the whole table vanish. -/
theorem prime_count {ps : List Nat} {δ : Int} {D k : Nat}
    (hn : ps.Nodup) (hs : ∀ p ∈ ps, IsPrime p ∧ 2^114 ≤ p ∧ Collision p δ)
    (hδ : δ.natAbs < 2^D) (hcap : 2^D ≤ (2^114)^(k+1)) : ps.length ≤ k := by
  by_cases h0 : ps = []
  · simp [h0]
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps h0
  have hne := (hs p hp).2.2.1
  obtain ⟨hd, hl⟩ := distinct_product hn hs
  have hle := Nat.le_of_dvd (show 0 < δ.natAbs by omega) hd
  apply Nat.le_of_not_gt
  intro h
  have := Nat.pow_le_pow_right (show 0 < 2^114 by decide) h
  omega

theorem rv64m_prime_count (v : Views Word) (d : Advice) (op : Op) {ps : List Nat}
    (hn : ps.Nodup) (hs : ∀ p ∈ ps, IsPrime p ∧ 2^114 ≤ p ∧ Collision p (residual v d op)) :
    ps.length ≤ 1 :=
  prime_count hn hs (rv64m_bound v d op) (by decide +kernel)

theorem modular_prime_count (v : Views Block) (op : BigOp) {p Q S ℓ : Nat}
    (hp : 1 < p) (hpw : p < 2^ℓ) (hℓ : ℓ ≤ 256)
    (hQ : Q < 2^(513 - ℓ)) (hg : unpack v.o + S + 1 = p)
    {ps : List Nat} (hn : ps.Nodup)
    (hs : ∀ r ∈ ps, IsPrime r ∧ 2^114 ≤ r ∧ Collision r (bigResidual v p Q op)) :
    ps.length ≤ 4 :=
  prime_count hn hs (modular_bound v op hp hpw hℓ hQ hg) (by decide +kernel)

/-! ## Selecting a virtual word from the initial bit table -/

/-- The selector is the multilinear equality weight at a Boolean address.
After XOR by that address, it is one at column 0 and zero elsewhere. -/
def wordLevel (q n : Nat) (i : Fin (2^n)) (x : Nat → Word) : Level where
  Y := 64
  C := 2^n
  a y := 2^y % q
  c j := 0^j
  x y j := (x (i.val ^^^ j)).toNat.testBit y

private theorem selected (f : Nat → Nat) (m : Nat) :
    wsum (fun j => 0^j) f (m+1) = f 0 := by
  induction m with
  | zero => simp [wsum]
  | succ m ih => rw [wsum, ih]; simp

private theorem bits_mod (q m : Nat) (b : Nat → Bool) :
    selSum b (fun j => 2^j % q) m % q = bitsVal b m % q := by
  rw [selSum_eq_natSum, bitsVal_eq_natSum]
  apply natSum_mod_congr
  intro j _
  split <;> simp

theorem wordLevel_sum (q n : Nat) (i : Fin (2^n)) (x : Nat → Word) :
    (wordLevel q n i x).sum % q = (x i.val).toNat % q := by
  let f := colSum (wordLevel q n i x).a (wordLevel q n i x).x 64
  have h : wsum (fun j => 0^j) f (2^n) = f 0 := by
    have hp := Nat.two_pow_pos n
    have := selected f (2^n - 1)
    rwa [Nat.sub_add_cancel hp] at this
  change wsum (fun j => 0^j) f (2^n) % q = _
  rw [h]
  simp only [f, colSum, wordLevel, Nat.xor_zero, bits_mod, bitsVal_testBit,
    Nat.mod_eq_of_lt (x i.val).isLt]

variable {q n : Nat} {i : Fin (2^n)}

/-- The virtual address transformation stays inside the trace. -/
theorem wordLevel_address (i : Fin (2^n)) (j : Nat) (hj : j < 2^n) :
    i.val ^^^ j < 2^n := Nat.xor_lt_two_pow i.isLt hj

/-- A selector at height n has n intermediate packed tables and one final
sum. The source is a trace column. The claim is a word, not a new table. -/
def Read (q : Nat) (i : Fin (2^n)) (x : Nat → Word) (word : Word) : Prop :=
  Levels generator q word.toNat (wordLevel q n i x) n

/-- The modulus can fit the partial sums while being strictly larger than
every word. No operand or trace length occurs in its lower bound. -/
theorem Read.exact {x : Nat → Word} {word : Word}
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) (h : Read q i x word) :
    word = x i.val := by
  have he := Levels.sound h generator_hasOrder hq'
  rw [wordLevel_sum, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le word.isLt hq),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (x i.val).isLt hq)] at he
  exact BitVec.eq_of_toNat_eq he.symm

/-- The same linear read applied to each word of a RAM port. -/
def ReadBlock (q : Nat) (i : Fin (2^n)) (x : Nat → Block) (b : Block) : Prop :=
  ∀ k, Read q i (fun j => x j k) (b k)

theorem ReadBlock.exact {x : Nat → Block} {b : Block}
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) (h : ReadBlock q i x b) :
    b = x i.val :=
  funext fun k => Read.exact hq hq' (h k)

/-- A, B and O are all views of the same index. For RV64M the source
function can be built pointwise with `fromTrace`. -/
def Reads {α : Type} (P : (Nat → α) → α → Prop) (x : Nat → Views α) (v : Views α) : Prop :=
  P (fun j => (x j).a) v.a ∧ P (fun j => (x j).b) v.b ∧ P (fun j => (x j).o) v.o

private theorem Reads.exact {α : Type} {P : (Nat → α) → α → Prop} {x : Nat → Views α}
    {v : Views α} {j : Nat} (hp : ∀ {y z}, P y z → z = y j) (h : Reads P x v) : v = x j := by
  have ha := hp h.1
  have hb := hp h.2.1
  have ho := hp h.2.2
  cases v
  simp only at ha hb ho
  rw [ha, hb, ho]

/-- The main equation is checked modulo q. The comparisons and guards in
this algebraic statement are exact. All reads run on the supplied trace. -/
def RVAccept (q : Nat) (i : Fin (2^n)) (x : Nat → Views Word) (d : Advice) (op : Op) : Prop :=
  ∃ v, Reads (Read q i) x v ∧ guards v d op ∧ residual v d op % (q : Int) = 0

theorem rv64m_sound {x : Nat → Views Word} {d : Advice} {op : Op}
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) (h : RVAccept q i x d op) :
    correct (x i.val) op ∨ Collision q (residual (x i.val) d op) := by
  obtain ⟨v, hr, hg, he⟩ := h
  have hv := Reads.exact (j := i.val) (fun h => Read.exact hq hq' h) hr
  subst v
  exact (zero_or_collision he).imp_left fun hz => rv64m_integer _ _ _ hz hg

def BigAccept (q : Nat) (i : Fin (2^n)) (x : Nat → Views Block) (p Q S : Nat) (op : BigOp) : Prop :=
  ∃ v, Reads (ReadBlock q i) x v ∧ unpack v.o + S + 1 = p ∧
    bigResidual v p Q op % (q : Int) = 0

theorem modular_sound {x : Nat → Views Block} {p Q S : Nat} {op : BigOp}
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) (hp : 1 < p) (h : BigAccept q i x p Q S op) :
    bigCorrect (x i.val) p op ∨ Collision q (bigResidual (x i.val) p Q op) := by
  obtain ⟨v, hr, hg, he⟩ := h
  have hv := Reads.exact (j := i.val) (fun h => ReadBlock.exact hq hq' h) hr
  subst v
  exact (zero_or_collision he).imp_left fun hz => modular_integer _ _ hp hz hg

/-- Fix the trace and advice before sampling the prime. The extracted claims
and the auxiliary tables may still depend on it. Every accepted incorrect
record accounts for at most one prime in the indicated interval. -/
theorem rv64m_errors {x : Nat → Views Word} {d : Advice} {op : Op} {ps : List Nat}
    (hf : ¬correct (x i.val) op) (hn : ps.Nodup)
    (hs : ∀ q ∈ ps, IsPrime q ∧ 2^114 ≤ q ∧ q ≤ 2^116 ∧ RVAccept q i x d op) :
    ps.length ≤ 1 := by
  apply rv64m_prime_count (x i.val) d op hn
  intro q hq
  obtain ⟨hp, hlo, hhi, h⟩ := hs q hq
  exact ⟨hp, hlo, (rv64m_sound (by omega) hhi h).resolve_left hf⟩

/-- The analogous statement for a fixed modular operation, including the
quotient and slack, charges at most four primes. -/
theorem modular_errors {x : Nat → Views Block} {p Q S ℓ : Nat} {op : BigOp}
    (hp : 1 < p) (hpw : p < 2^ℓ) (hℓ : ℓ ≤ 256) (hQ : Q < 2^(513 - ℓ))
    {ps : List Nat} (hf : ¬bigCorrect (x i.val) p op) (hn : ps.Nodup)
    (hs : ∀ q ∈ ps, IsPrime q ∧ 2^114 ≤ q ∧ q ≤ 2^116 ∧ BigAccept q i x p Q S op) :
    ps.length ≤ 4 := by
  by_cases he : ps = []
  · simp [he]
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil ps he
  obtain ⟨_, hlo, hhi, v, hr, hg, _⟩ := hs q hq
  have hv := Reads.exact (j := i.val) (fun h => ReadBlock.exact (by omega : 2^64 ≤ q) hhi h) hr
  subst v
  apply modular_prime_count (x i.val) op hp hpw hℓ hQ hg hn
  intro r hr
  obtain ⟨hpr, hl, hu, h⟩ := hs r hr
  exact ⟨hpr, hl, (modular_sound (by omega) hu hp h).resolve_left hf⟩

/-! ## Completeness of the reads and a fixed-prime example -/

/-- Honest packed bits work for every trace exponent and every address.
The prover reaches a single terminal column after n intermediate tables. -/
theorem Read.complete (x : Nat → Word) (i : Fin (2^n)) (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) :
    Read q i x (x i.val) := by
  have shape : Shape q (wordLevel q n i x) :=
    ⟨show 0 < 64 by decide, show 64 ≤ 2^12 by decide, Nat.two_pow_pos _,
      fun _ => Nat.mod_lt _ (by omega)⟩
  have h := geometric_complete (t := 0) (n := n) hq' shape rfl (fun _ => rfl)
  rw [wordLevel_sum, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (x i.val).isLt hq)] at h
  exact h

/-- Each limb is read from the same trace address, with its own packed sums. -/
theorem ReadBlock.complete (x : Nat → Block) (i : Fin (2^n))
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) : ReadBlock q i x (x i.val) :=
  fun k => Read.complete (fun j => x j k) i hq hq'

/-- Three honest source queries at a shared cycle give the actual record. -/
theorem Reads.complete {α : Type} {P : (Nat → α) → α → Prop}
    (x : Nat → Views α) (j : Nat) (h : ∀ y, P y (y j)) : Reads P x (x j) :=
  ⟨h (fun r => (x r).a), h (fun r => (x r).b), h (fun r => (x r).o)⟩

/-- The checked column count applies to reads at every address. -/
theorem Read.terminal_one {x : Nat → Word} {w : Word} (h : Read q i x w) :
    ∃ E T, Path generator q (wordLevel q n i x) n E ∧
      Terminal generator q E T w.toNat ∧ E.C = 1 :=
  Levels.terminal_one h rfl

theorem rv64m_complete {x : Nat → Views Word} {d : Advice} {op : Op}
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) (hg : guards (x i.val) d op)
    (he : residual (x i.val) d op % (q : Int) = 0) : RVAccept q i x d op :=
  ⟨x i.val, Reads.complete x i.val (fun y => Read.complete y i hq hq'), hg, he⟩

theorem modular_complete {x : Nat → Views Block} {p Q S : Nat} {op : BigOp}
    (hq : 2^64 ≤ q) (hq' : q ≤ 2^116) (hg : unpack (x i.val).o + S + 1 = p)
    (he : bigResidual (x i.val) p Q op % (q : Int) = 0) : BigAccept q i x p Q S op :=
  ⟨x i.val, Reads.complete x i.val (fun y => ReadBlock.complete y i hq hq'), hg, he⟩

/-- With a prime chosen in advance, 0 * 0 can be reported as 1 by choosing
the high word so the complete product claim equals the prime. This passes
every level and the parity tests. Random prime selection addresses a
different issue from parity. -/
#tooth fixed_prime_alias :
    let p := 15 * 2^112 + 1
    let row := fromTrace 0 0 0 1
    let d : Advice := ⟨BitVec.ofNat 64 (15 * 2^48), false, false, 0⟩
    IsPrime p ∧ 2^114 ≤ p ∧ p < 2^116 ∧
      RVAccept p (n := 3) ⟨0, by decide⟩ (fun _ => row) d .mul ∧ ¬correct row .mul := by
  intro p row d
  have cert : IsPrime p :=
    Dsig.Sidecar.Prime.check_sound (c := ⟨p, [.trial 2, .pock p 7 [(2, 112)]]⟩) (by decide +kernel)
  refine ⟨cert, by decide +kernel, by decide +kernel,
    rv64m_complete (by decide +kernel) (by decide +kernel) trivial (by decide +kernel), ?_⟩
  unfold correct
  decide +kernel

/-! ## Per-attempt error arithmetic in §6.7

For the interval [2^114, 2^116) there are 3·2^113 odd candidates. The
condition on P is the explicit density assumption Nodd/P ≤ 45 of §6.3.
For b bad primes out of P and a separate composite error at most 2⁻¹²⁸,
the desired bound is (b/P + 2⁻¹²⁸)/2^g ≤ 2⁻¹²⁸. These are cross-multiplied
inequalities. The prime density, sampling law and grinding model are external.
-/

private theorem prime_density {P : Nat} (hp : 3 * 2^113 ≤ 45 * P) : 2^113 / 15 ≤ P := by
  omega

theorem rv64m_attempt_bound {x : Nat → Views Word} {d : Advice} {op : Op} {ps : List Nat}
    (hf : ¬correct (x i.val) op) (hn : ps.Nodup)
    (hs : ∀ q ∈ ps, IsPrime q ∧ 2^114 ≤ q ∧ q ≤ 2^116 ∧ RVAccept q i x d op)
    {P : Nat} (hdensity : 3 * 2^113 ≤ 45 * P) :
    ps.length * 2^128 + P ≤ P * 2^19 := by
  apply primeDraw_budget
  exact Nat.le_trans (Nat.mul_le_mul_right _ (rv64m_errors hf hn hs))
    (Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_right _ (prime_density hdensity)))

theorem modular_attempt_bound {x : Nat → Views Block} {p Q S ℓ : Nat} {op : BigOp}
    (hp : 1 < p) (hpw : p < 2^ℓ) (hℓ : ℓ ≤ 256) (hQ : Q < 2^(513 - ℓ))
    {ps : List Nat} (hf : ¬bigCorrect (x i.val) p op) (hn : ps.Nodup)
    (hs : ∀ q ∈ ps, IsPrime q ∧ 2^114 ≤ q ∧ q ≤ 2^116 ∧ BigAccept q i x p Q S op)
    {P : Nat} (hdensity : 3 * 2^113 ≤ 45 * P) :
    ps.length * 2^128 + P ≤ P * 2^21 := by
  apply primeDraw_budget
  exact Nat.le_trans (Nat.mul_le_mul_right _ (modular_errors hp hpw hℓ hQ hf hn hs))
    (Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_right _ (prime_density hdensity)))

#assert_std_axioms rv64m_integer rv64m_bound modular_integer modular_bound
  prime_count rv64m_prime_count modular_prime_count wordLevel_sum Read.exact Read.complete
  ReadBlock.complete Reads.complete Read.terminal_one
  rv64m_sound modular_sound rv64m_errors modular_errors rv64m_complete modular_complete
  fixed_prime_alias rv64m_attempt_bound modular_attempt_bound

end Dsig.Crypto.MultiLevelBitz.Arithmetic
