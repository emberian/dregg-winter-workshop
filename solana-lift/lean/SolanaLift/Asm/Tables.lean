-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Tower
import SolanaLift.Asm.Exec
import SolanaLift.Asm.Phi

/-!
# A product of limbs is one read

`TablesOk b` says of the bytes `b` what the program needs of its two tables: that the powers are those of the
generator, that a logarithm is the exponent of its limb and is zero for the limb zero only, and which two constants
are at the offsets it uses. From them, `power_read`: at the address of a prepared limb, plus twice the logarithm of
the other, plus a constant's offset, is the product of the three.
-/

namespace SolanaLift.Asm.Tower
open Trjitt.Sbpf SolanaLift.Asm Dsig.BinField

set_option autoImplicit false

abbrev Bytes := UInt64 → UInt8

/-- The logarithm of a limb, and a power, as the tables have them. -/
def lg (b : Bytes) (x : UInt64) : UInt64 := get16 b (2 * x)
def pw (b : Bytes) (i : UInt64) : UInt64 := get16 b (131072 + 2 * i)

theorem get16_lt (b : Bytes) (a : UInt64) : get16 b a < 65536 := by
  rw [get16, UInt64.lt_iff_toNat_lt, UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have hx := (b a).toNat_lt; have hy := (b (a + 1)).toNat_lt
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  exact Nat.or_lt_two_pow (n := 16) (by omega) (by omega)

theorem get16_toNat (b : Bytes) (a : UInt64) : (get16 b a).toNat < 65536 := UInt64.lt_iff_toNat_lt.mp (get16_lt b a)

structure TablesOk (b : Bytes) : Prop where
  one : phi (pw b 0) = 1
  succ : ∀ i : UInt64, i < 135150 → phi (pw b (i + 1)) = phi (pw b i) * phi (UInt64.ofNat gen)
  log0 : lg b 0 = 0
  log : ∀ x : UInt64, x ≠ 0 → x < 65536 → lg b x ≠ 0 ∧ phi (pw b (lg b x)) = phi x
  x3 : phi (pw b 4080) = x3
  x3sq1 : phi (pw b 225) = 1 + SolanaLift.Asm.x3 * SolanaLift.Asm.x3

theorem ofNat_succ (i : Nat) : UInt64.ofNat (i + 1) = UInt64.ofNat i + 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]; omega

theorem TablesOk.pow {b : Bytes} (T : TablesOk b) : ∀ i : Nat, i ≤ 135150 →
    phi (pw b (UInt64.ofNat i)) = phi (UInt64.ofNat gen) ^ i
  | 0, _ => by rw [show UInt64.ofNat 0 = 0 from rfl, T.one]; grind
  | i + 1, h => by
    rw [ofNat_succ, T.succ _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', show (135150 : UInt64).toNat = 135150 from rfl]; omega),
      T.pow i (by omega)]
    grind

theorem TablesOk.pw_add {b : Bytes} (T : TablesOk b) {i j : UInt64} (h : i.toNat + j.toNat ≤ 135150) :
    phi (pw b (i + j)) = phi (pw b i) * phi (pw b j) := by
  have e : ∀ k : UInt64, k = UInt64.ofNat k.toNat := fun k => by simp
  have s : i + j = UInt64.ofNat (i.toNat + j.toNat) := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  have pi := T.pow i.toNat (by omega)
  have pj := T.pow j.toNat (by omega)
  rw [← e i] at pi
  rw [← e j] at pj
  rw [s, T.pow _ h, pi, pj]
  exact Lean.Grind.Semiring.pow_add _ _ _

/-- `p` is the limb `x` prepared: the address of the powers from its logarithm on, or of zeros. -/
def Cooked (b : Bytes) (p x : UInt64) : Prop :=
  x < 65536 ∧ if x = 0 then p = UInt64.ofNat zeros else p = 131072 + 2 * lg b x

/-- The part of the stack no frame reaches is zero. -/
def ZerosOk (b : Bytes) : Prop := ∀ i : UInt64, i < 139264 → b (UInt64.ofNat zeros + i) = 0

/-- By the logarithm `c` of a constant the program uses, the constant. -/
def gamma (c : Nat) : GF2_64 :=
  if c = 0 then 1 else if c = logX3 then x3 else 1 + x3 * x3

theorem TablesOk.gamma {b : Bytes} (T : TablesOk b) {c : Nat} (h : c = 0 ∨ c = logX3 ∨ c = logX3sq1) :
    phi (pw b (UInt64.ofNat c)) = gamma c := by
  rcases h with rfl | rfl | rfl
  · exact T.one
  · exact T.x3
  · exact T.x3sq1

/-- The two bytes at `a` are in the tables, or in the zeros. -/
def InTables (a : UInt64) : Prop := a < 401375 ∨ (UInt64.ofNat zeros ≤ a ∧ a < UInt64.ofNat zeros + 139263)

/-- Where a logarithm is read. -/
theorem inTables_log {x : UInt64} (h : x < 65536) : InTables (2 * x) := by
  left
  have := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat] at *
  omega

theorem power_read {b : Bytes} (T : TablesOk b) (Z : ZerosOk b) {p x y : UInt64} (hp : Cooked b p x) (hy : y ≠ 0)
    (hy' : y < 65536) {c : Nat} (h : c = 0 ∨ c = logX3 ∨ c = logX3sq1) :
    phi (get16 b (p + 2 * lg b y + UInt64.ofNat (2 * c))) = gamma c * phi x * phi y ∧
      InTables (p + 2 * lg b y + UInt64.ofNat (2 * c)) := by
  obtain ⟨hx, hp⟩ := hp
  obtain ⟨-, ey⟩ := T.log y hy hy'
  have ly := get16_toNat b (2 * y)
  have hc : c ≤ 4080 := by rcases h with rfl | rfl | rfl <;> decide
  have hz : (UInt64.ofNat zeros).toNat = 0x20001E000 := rfl
  by_cases x0 : x = 0
  · subst x0
    rw [ite_eq_left rfl] at hp
    subst hp
    have n : (2 * lg b y + UInt64.ofNat (2 * c)).toNat = 2 * (lg b y).toNat + 2 * c := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
      simp only [UInt64.reduceToNat, lg]; omega
    have n1 : (2 * lg b y + UInt64.ofNat (2 * c) + 1).toNat = 2 * (lg b y).toNat + 2 * c + 1 := by
      rw [UInt64.toNat_add, n]; simp only [UInt64.reduceToNat, lg]; omega
    constructor
    · have z0 := Z (2 * lg b y + UInt64.ofNat (2 * c)) (by
        rw [UInt64.lt_iff_toNat_lt, n]; simp only [UInt64.reduceToNat, lg]; omega)
      have z1 := Z (2 * lg b y + UInt64.ofNat (2 * c) + 1) (by
        rw [UInt64.lt_iff_toNat_lt, n1]; simp only [UInt64.reduceToNat, lg]; omega)
      simp only [get16, UInt64.add_assoc] at z0 z1 ⊢
      rw [z0, z1, show ((0 : UInt8).toUInt64 ||| (0 : UInt8).toUInt64 <<< 8) = 0 from rfl, phi_zero]; grind
    · right
      rw [UInt64.add_assoc]
      generalize 2 * lg b y + UInt64.ofNat (2 * c) = q at n
      rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, n, hz,
        show (UInt64.ofNat zeros + 139263).toNat = 0x20001E000 + 139263 from rfl]
      simp only [lg]; omega
  · rw [ite_eq_right x0] at hp
    obtain ⟨-, ex⟩ := T.log x x0 hx
    have lx := get16_toNat b (2 * x)
    subst hp
    have hk : (UInt64.ofNat c).toNat = c := by rw [UInt64.toNat_ofNat']; omega
    have e : 131072 + 2 * lg b x + 2 * lg b y + UInt64.ofNat (2 * c) = 131072 + 2 * (lg b x + lg b y + UInt64.ofNat c) := by
      rw [show UInt64.ofNat (2 * c) = 2 * UInt64.ofNat c from by rw [UInt64.ofNat_mul]; rfl]
      grind
    have s : (lg b x + lg b y).toNat = (lg b x).toNat + (lg b y).toNat := by
      rw [UInt64.toNat_add]; simp only [lg]; omega
    rw [e]
    constructor
    · show phi (pw b _) = _
      rw [T.pw_add (by rw [s, hk]; simp only [lg]; omega), T.pw_add (by simp only [lg]; omega)]
      show phi (pw b (lg b x)) * phi (pw b (lg b y)) * _ = _
      rw [ex, ey, T.gamma h]
      grind
    · left
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, s, hk]
      simp only [UInt64.reduceToNat, lg]; omega

/-- Where a power is read. -/
theorem inTables_pow {i : UInt64} (h : i.toNat ≤ 135150) : InTables (131072 + 2 * i) := by
  left
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

/-- Bytes that are the tables' where the tables are read are tables. -/
theorem TablesOk.congr {b b' : Bytes} (T : TablesOk b) (h : ∀ a, InTables a → get16 b' a = get16 b a) : TablesOk b' := by
  have hp : ∀ i : UInt64, i.toNat ≤ 135150 → pw b' i = pw b i := fun i hi => h _ (inTables_pow hi)
  have hl : ∀ x : UInt64, x < 65536 → lg b' x = lg b x := fun x hx => h _ (inTables_log hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp 0 (by decide)]; exact T.one
  · intro i hi
    have := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at this
    rw [hp i (by omega), hp (i + 1) (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)]
    exact T.succ i hi
  · rw [hl 0 (by decide)]; exact T.log0
  · intro x x0 hx
    rw [hl x hx, hp _ (by have := get16_toNat b (2 * x); simp only [lg]; omega)]
    exact T.log x x0 hx
  · rw [hp 4080 (by decide)]; exact T.x3
  · rw [hp 225 (by decide)]; exact T.x3sq1

/-- A byte of the zeros is one of two that `InTables` has. -/
theorem zeros_in (i : UInt64) (hi : i < 139264) :
    ∃ a j, InTables a ∧ j < 2 ∧ UInt64.ofNat zeros + i = a + j := by
  have hz : (UInt64.ofNat zeros).toNat = 0x20001E000 := rfl
  have h := UInt64.lt_iff_toNat_lt.mp hi
  simp only [UInt64.reduceToNat] at h
  by_cases l : i.toNat < 139263
  · refine ⟨UInt64.ofNat zeros + i, 0, .inr ⟨?_, ?_⟩, by decide, by rw [UInt64.add_zero]⟩
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hz]; omega
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hz, show (UInt64.ofNat zeros + 139263).toNat = 0x20001E000 + 139263 from rfl]
      omega
  · have e : i = 139263 := UInt64.toNat_inj.mp (by simp only [UInt64.reduceToNat]; omega)
    subst e
    exact ⟨UInt64.ofNat zeros + 139262, 1, .inr ⟨by decide, by decide⟩, by decide, by decide⟩

/-- The three reads of a product of limbs: the product, and it times each of the two constants. -/
theorem power_reads {b : Bytes} (T : TablesOk b) (Z : ZerosOk b) {p x y : UInt64} (hp : Cooked b p x) (hy : y ≠ 0)
    (hy' : y < 65536) :
    (phi (get16 b (p + 2 * lg b y)) = phi x * phi y ∧ InTables (p + 2 * lg b y)) ∧
    (phi (get16 b (p + 2 * lg b y + 8160)) = x3 * phi x * phi y ∧ InTables (p + 2 * lg b y + 8160)) ∧
    (phi (get16 b (p + 2 * lg b y + 450)) = (1 + x3 * x3) * phi x * phi y ∧ InTables (p + 2 * lg b y + 450)) := by
  have r0 := power_read T Z hp hy hy' (c := 0) (.inl rfl)
  have r1 := power_read T Z hp hy hy' (c := logX3) (.inr (.inl rfl))
  have r2 := power_read T Z hp hy hy' (c := logX3sq1) (.inr (.inr rfl))
  rw [show UInt64.ofNat (2 * 0) = 0 from rfl, UInt64.add_zero, show gamma 0 = 1 from rfl] at r0
  rw [show UInt64.ofNat (2 * logX3) = 8160 from rfl, show gamma logX3 = x3 from rfl] at r1
  rw [show UInt64.ofNat (2 * logX3sq1) = 450 from rfl, show gamma logX3sq1 = 1 + x3 * x3 from rfl] at r2
  refine ⟨⟨?_, r0.2⟩, r1, r2⟩
  rw [r0.1]; grind

end SolanaLift.Asm.Tower
