-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Field
import SolanaLift.Asm.Step

/-!
# What the field's functions of the last proof's program compute

The functions of `SolanaLift.LastProof.Field` are straight-line code. An `Exec` of straight-line code is the one run of its
instructions (`exec_ops`, from `Op.det`), so what such a function leaves is read off `run`.

The product computes each word of the result as a sum of products of words with remainders between; that none of the sums
leaves the 64 bits of a register is checked once for each word, by reflection: `WE` is the expression the instructions make,
`WE.sound` says that where every node's bound is below `2^64` the register holds the expression's value in whole numbers.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## Straight-line code runs one way -/

theorem _root_.SolanaLift.Asm.Op.det : ∀ {i : Insn} {s t : St}, Op i s t → t = step i s
  | _, _, _, .aluImm op d i s v e => by
    show _ = s.set d ((evalAlu64 .v3 op true (s.reg d) (sext32To64 i)).getD 0); rw [e]; rfl
  | _, _, _, .aluReg op d r s v e => by
    show _ = s.set d ((evalAlu64 .v3 op false (s.reg d) (s.reg r)).getD 0); rw [e]; rfl
  | _, _, _, .const _ _ _ => rfl
  | _, _, _, .ld64 _ _ _ _ _ => rfl
  | _, _, _, .ld16 _ _ _ _ _ => rfl
  | _, _, _, .st64 _ _ _ _ _ => rfl
  | _, _, _, .ld8 _ _ _ _ _ => rfl
  | _, _, _, .ld32 _ _ _ _ _ => rfl
  | _, _, _, .st32 _ _ _ _ _ => rfl

theorem _root_.SolanaLift.Asm.Ops.det {is : List Insn} {s t : St} (h : Ops is s t) : t = run is s := by
  induction h with
  | nil => rfl
  | cons o _ ih => rw [ih, o.det]; rfl

/-- **An `Exec` of instructions without a system call is their run.** -/
theorem exec_ops {fs : List Code} {d : Nat} {is : List Insn} {s t : St} {n : Nat} (h : Exec fs d (.ops is) s n t)
    (hs : ∀ k, is ≠ [.callSyscall k]) : n = is.length ∧ t = run is s := by
  cases h with
  | ops o => exact ⟨rfl, o.det⟩
  | sys _ => exact absurd rfl (hs _)

/-- The register an instruction writes. -/
def _root_.Trjitt.Sbpf.Insn.dst : Insn → Option Reg
  | .alu64Imm _ d _ => some d
  | .alu64Reg _ d _ => some d
  | .lddw d _ => some d
  | .ldx _ d _ _ => some d
  | _ => none

theorem step_reg (i : Insn) (s : St) (q : Reg) (h : i.dst ≠ some q) : (step i s).reg q = s.reg q := by
  have hs : ∀ (d : Reg) (v : UInt64), d ≠ q → (s.set d v).reg q = s.reg q := fun d v hd => Regs.set_ne _ _ (Ne.symm hd)
  cases i with
  | alu64Imm op d im => exact hs _ _ (fun e => h (congrArg some e))
  | alu64Reg op d r => exact hs _ _ (fun e => h (congrArg some e))
  | lddw d v => exact hs _ _ (fun e => h (congrArg some e))
  | ldx w d r o =>
    cases w with
    | b1 => exact hs _ _ (fun e => h (congrArg some e))
    | b2 => exact hs _ _ (fun e => h (congrArg some e))
    | b4 => exact hs _ _ (fun e => h (congrArg some e))
    | b8 => exact hs _ _ (fun e => h (congrArg some e))
  | stx w d r o => cases w <;> rfl
  | _ => rfl

theorem step_rd (i : Insn) (s : St) : (step i s).mem.rd = s.mem.rd := by
  cases i with
  | ldx w d r o => cases w <;> rfl
  | stx w d r o => cases w <;> rfl
  | _ => rfl

theorem step_wr (i : Insn) (s : St) : (step i s).mem.wr = s.mem.wr := by
  cases i with
  | ldx w d r o => cases w <;> rfl
  | stx w d r o => cases w <;> rfl
  | _ => rfl

theorem run_rd : ∀ (is : List Insn) (s : St), (run is s).mem.rd = s.mem.rd
  | [], _ => rfl
  | i :: is, s => (run_rd is (step i s)).trans (step_rd i s)

theorem run_wr : ∀ (is : List Insn) (s : St), (run is s).mem.wr = s.mem.wr
  | [], _ => rfl
  | i :: is, s => (run_wr is (step i s)).trans (step_wr i s)

/-- A register no instruction of the list writes is kept. -/
theorem run_reg (q : Reg) : ∀ (is : List Insn) (s : St), is.all (fun i => i.dst != some q) = true → (run is s).reg q = s.reg q
  | [], _, _ => rfl
  | i :: is, s, h => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact (run_reg q is (step i s) (by simpa using h.2)).trans (step_reg i s q h.1)

/-! ## The instructions `asm` does not name -/

section
variable (d r : Reg) (i : Int32) (s : St)

theorem mul_next : step (mul d r) s = s.set d (s.reg d * s.reg r) := (rfl)
theorem sub_next : step (sub d r) s = s.set d (s.reg d - s.reg r) := (rfl)
theorem muli_next : step (muli d i) s = s.set d (s.reg d * sext32To64 i) := (rfl)

theorem P_word : sext32To64 P = 2013265921 := by decide

theorem modp_next : step (modp d) s = s.set d (s.reg d % 2013265921) := by
  have e : evalAlu64 .v3 .mod true (s.reg d) (sext32To64 P) = some (s.reg d % 2013265921) := by
    simp [evalAlu64, Version.enablePqr, P_word]
  show s.set d ((evalAlu64 .v3 .mod true (s.reg d) (sext32To64 P)).getD 0) = _
  rw [e]; rfl
end

/-! ## Words read where others were written -/

theorem get32_put32_far {b : UInt64 → UInt8} {a a' v : UInt64} (h : ∀ i, i < 4 → ¬ (a' + i - a < 4)) :
    get32 (put32 b a v) a' = get32 b a' :=
  get32_congr fun i hi => put32_apart b (h i hi)

/-- Two words at offsets `c` and `c'` from one address, `c'` at least four past `c` or before it. -/
theorem off_far (R c c' : UInt64) (h : 4 ≤ (c' - c).toNat ∧ (c' - c).toNat ≤ 18446744073709551612) (i : UInt64) (hi : i < 4) :
    ¬ (R + c' + i - (R + c) < 4) := by
  have e : R + c' + i - (R + c) = (c' - c) + i := by grind
  have := UInt64.lt_iff_toNat_lt.mp hi
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at *
  omega

/-- A word in the 24 bytes at `R3` is none of the 24 at `R1`, where the two are apart. -/
theorem apart_far {R1 R3 c c' : UInt64} (hsep : ∀ x, x - R3 < 24 → ¬ (x - R1 < 24)) (hc : c.toNat ≤ 20) (hc' : c'.toNat ≤ 20)
    (i : UInt64) (hi : i < 4) : ¬ (R3 + c' + i - (R1 + c) < 4) := by
  intro h
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  have h' := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at hi' h'
  apply hsep (R3 + c' + i)
  · have e : R3 + c' + i - R3 = c' + i := by grind
    rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega
  · have e : R3 + c' + i - R1 = (R3 + c' + i - (R1 + c)) + c := by grind
    rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega

/-- The low half of a word below `2^32` is the word. -/
theorem and_low (v : UInt64) (h : v.toNat < 4294967296) : v &&& 0xffffffff = v := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

/-! ## Expressions of words, and when a register holds their value -/

/-- What a register holds: atoms, constants, sums, products and remainders modulo `p`. -/
inductive WE where
  | at (i : Nat)
  | k (n : Nat)
  | add (a b : WE)
  | mul (a b : WE)
  | md (a : WE)

namespace WE

def u (x : Nat → UInt64) : WE → UInt64
  | .at i => x i
  | .k n => UInt64.ofNat n
  | .add a b => a.u x + b.u x
  | .mul a b => a.u x * b.u x
  | .md a => a.u x % 2013265921

def n (y : Nat → Nat) : WE → Nat
  | .at i => y i
  | .k c => c
  | .add a b => a.n y + b.n y
  | .mul a b => a.n y * b.n y
  | .md a => a.n y % 2013265921

/-- A bound on the value, where every atom is below `p`. -/
def hi : WE → Nat
  | .at _ => 2013265920
  | .k c => c
  | .add a b => a.hi + b.hi
  | .mul a b => a.hi * b.hi
  | .md _ => 2013265920

/-- Every atom is one of the first `N`, and no node's bound reaches `2^64`. -/
def ok (N : Nat) : WE → Bool
  | .at i => decide (i < N)
  | .k c => decide (c < 18446744073709551616)
  | .add a b => a.ok N && b.ok N && decide (a.hi + b.hi < 18446744073709551616)
  | .mul a b => a.ok N && b.ok N && decide (a.hi * b.hi < 18446744073709551616)
  | .md a => a.ok N

/-- Without the remainders. -/
def flat : WE → WE
  | .add a b => .add a.flat b.flat
  | .mul a b => .mul a.flat b.flat
  | .md a => a.flat
  | e => e

theorem sound (N : Nat) (x : Nat → UInt64) (hx : ∀ i, i < N → (x i).toNat < 2013265921) :
    ∀ e : WE, e.ok N = true → (e.u x).toNat = e.n (fun i => (x i).toNat) ∧ e.n (fun i => (x i).toNat) ≤ e.hi
  | .at i, h => by
    simp only [ok, decide_eq_true_eq] at h
    have := hx i h
    exact ⟨rfl, by simp only [n, hi]; omega⟩
  | .k c, h => by
    simp only [ok, decide_eq_true_eq] at h
    refine ⟨?_, by simp [n, hi]⟩
    simp only [u, n]
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt h
  | .add a b, h => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ea, la⟩ := sound N x hx a h.1.1
    obtain ⟨eb, lb⟩ := sound N x hx b h.1.2
    simp only [u, n, hi]
    rw [UInt64.toNat_add, ea, eb, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩
  | .mul a b, h => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ea, la⟩ := sound N x hx a h.1.1
    obtain ⟨eb, lb⟩ := sound N x hx b h.1.2
    have hm : a.n (fun i => (x i).toNat) * b.n (fun i => (x i).toNat) ≤ a.hi * b.hi := Nat.mul_le_mul la lb
    simp only [u, n, hi]
    rw [UInt64.toNat_mul, ea, eb, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, hm⟩
  | .md a, h => by
    simp only [ok] at h
    obtain ⟨ea, _⟩ := sound N x hx a h
    simp only [u, n, hi]
    rw [UInt64.toNat_mod, ea, show (2013265921 : UInt64).toNat = 2013265921 from rfl]
    exact ⟨rfl, by have := Nat.mod_lt (a.n fun i => (x i).toNat) (show 0 < 2013265921 by decide); omega⟩

theorem n_flat (y : Nat → Nat) : ∀ e : WE, e.n y % 2013265921 = e.flat.n y % 2013265921
  | .at _ => rfl
  | .k _ => rfl
  | .add a b => by
    simp only [n, flat]
    rw [Nat.add_mod, n_flat y a, n_flat y b, ← Nat.add_mod]
  | .mul a b => by
    simp only [n, flat]
    rw [Nat.mul_mod, n_flat y a, n_flat y b, ← Nat.mul_mod]
  | .md a => by
    simp only [n, flat]
    rw [Nat.mod_mod, n_flat y a]

end WE

/-! ## The product

`productF plus` loads the first factor into `r0, r4 .. r8` and then makes the six words of the result one after another
(`prodBlock`), each from the second factor's words in memory and ending with its store. -/

/-- The offset of word `k`. -/
def cOf : Nat → UInt64
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 12
  | 4 => 16
  | _ => 20

def prodLoads : List Insn := [ld32 r0 r2 0, ld32 r4 r2 4, ld32 r5 r2 8, ld32 r6 r2 12, ld32 r7 r2 16, ld32 r8 r2 20]

/-- The end of word `k`'s code: the word that is there added, for `plus`; the remainder; the store. -/
def prodEnd (plus : Bool) (o : Int16) : List Insn := (if plus then [ld32 r2 r1 o, add r9 r2] else []) ++ [modp r9, st32 r1 o r9]

/-- Word `k` of the product, as `productF` makes it. -/
def prodBlock (plus : Bool) : Nat → List Insn
  | 0 => [ld32 r9 r3 20, mul r9 r4, ld32 r2 r3 16, mul r2 r5, add r9 r2, ld32 r2 r3 12, mul r2 r6, add r9 r2, ld32 r2 r3 8,
      mul r2 r7, add r9 r2, modp r9, ld32 r2 r3 4, mul r2 r8, add r9 r2, modp r9, muli r9 31, ld32 r2 r3 0, mul r2 r0, add r9 r2]
      ++ prodEnd plus 0
  | 1 => [ld32 r9 r3 20, mul r9 r5, ld32 r2 r3 16, mul r2 r6, add r9 r2, ld32 r2 r3 12, mul r2 r7, add r9 r2, ld32 r2 r3 8,
      mul r2 r8, add r9 r2, modp r9, muli r9 31, ld32 r2 r3 4, mul r2 r0, add r9 r2, ld32 r2 r3 0, mul r2 r4, add r9 r2]
      ++ prodEnd plus 4
  | 2 => [ld32 r9 r3 20, mul r9 r6, ld32 r2 r3 16, mul r2 r7, add r9 r2, ld32 r2 r3 12, mul r2 r8, add r9 r2, modp r9,
      muli r9 31, ld32 r2 r3 8, mul r2 r0, add r9 r2, ld32 r2 r3 4, mul r2 r4, add r9 r2, ld32 r2 r3 0, mul r2 r5, add r9 r2]
      ++ prodEnd plus 8
  | 3 => [ld32 r9 r3 20, mul r9 r7, ld32 r2 r3 16, mul r2 r8, add r9 r2, modp r9, muli r9 31, ld32 r2 r3 12, mul r2 r0,
      add r9 r2, ld32 r2 r3 8, mul r2 r4, add r9 r2, ld32 r2 r3 4, mul r2 r5, add r9 r2, ld32 r2 r3 0, mul r2 r6, add r9 r2]
      ++ prodEnd plus 12
  | 4 => [ld32 r9 r3 20, mul r9 r8, modp r9, muli r9 31, ld32 r2 r3 16, mul r2 r0, add r9 r2, ld32 r2 r3 12, mul r2 r4,
      add r9 r2, ld32 r2 r3 8, mul r2 r5, add r9 r2, ld32 r2 r3 4, mul r2 r6, add r9 r2, modp r9, ld32 r2 r3 0, mul r2 r7,
      add r9 r2] ++ prodEnd plus 16
  | _ => [ld32 r9 r3 20, mul r9 r0, ld32 r2 r3 16, mul r2 r4, add r9 r2, ld32 r2 r3 12, mul r2 r5, add r9 r2, ld32 r2 r3 8,
      mul r2 r6, add r9 r2, modp r9, ld32 r2 r3 4, mul r2 r7, add r9 r2, ld32 r2 r3 0, mul r2 r8, add r9 r2]
      ++ prodEnd plus 20

theorem productF_eq (plus : Bool) : productF plus = .ops (prodLoads ++ prodBlock plus 0 ++ prodBlock plus 1 ++
    prodBlock plus 2 ++ prodBlock plus 3 ++ prodBlock plus 4 ++ prodBlock plus 5) := by
  cases plus <;> rfl

/-- Atom `j` of the second factor times atom `i` of the first: atoms `0 .. 5` are the first factor's words, `6 .. 11` the
second's, `12 + k` word `k` of what is there for `plus`. -/
def WE.m (j i : Nat) : WE := .mul (.at (6 + j)) (.at i)

/-- What `prodBlock false k` leaves in `r9` before its store. -/
def prodE : Nat → WE
  | 0 => .md (.add (.mul (.md (.add (.md (.add (.add (.add (.m 5 1) (.m 4 2)) (.m 3 3)) (.m 2 4))) (.m 1 5))) (.k 31)) (.m 0 0))
  | 1 => .md (.add (.add (.mul (.md (.add (.add (.add (.m 5 2) (.m 4 3)) (.m 3 4)) (.m 2 5))) (.k 31)) (.m 1 0)) (.m 0 1))
  | 2 => .md (.add (.add (.add (.mul (.md (.add (.add (.m 5 3) (.m 4 4)) (.m 3 5))) (.k 31)) (.m 2 0)) (.m 1 1)) (.m 0 2))
  | 3 => .md (.add (.add (.add (.add (.mul (.md (.add (.m 5 4) (.m 4 5))) (.k 31)) (.m 3 0)) (.m 2 1)) (.m 1 2)) (.m 0 3))
  | 4 => .md (.add (.md (.add (.add (.add (.add (.mul (.md (.m 5 5)) (.k 31)) (.m 4 0)) (.m 3 1)) (.m 2 2)) (.m 1 3))) (.m 0 4))
  | _ => .md (.add (.add (.md (.add (.add (.add (.m 5 0) (.m 4 1)) (.m 3 2)) (.m 2 3))) (.m 1 4)) (.m 0 5))

/-- What `prodBlock plus k` leaves: for `plus`, word `k` of what is there added before the last remainder. -/
def prodEP (plus : Bool) (k : Nat) : WE :=
  match plus, prodE k with
  | true, .md a => .md (.add a (.at (12 + k)))
  | _, e => e

theorem prodEP_ok (plus : Bool) (k : Nat) (hk : k < 6) : (prodEP plus k).ok 18 = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases plus <;> decide

/-- The words the product reads, as a function of the atom's number: `s` holds them where `prodBlock` reads them. -/
structure Inp (s : St) (x : Nat → UInt64) : Prop where
  a0 : s.reg 0 = x 0
  a1 : s.reg 4 = x 1
  a2 : s.reg 5 = x 2
  a3 : s.reg 6 = x 3
  a4 : s.reg 7 = x 4
  a5 : s.reg 8 = x 5
  b0 : get32 s.mem.byte (s.reg 3) = x 6
  b1 : get32 s.mem.byte (s.reg 3 + 4) = x 7
  b2 : get32 s.mem.byte (s.reg 3 + 8) = x 8
  b3 : get32 s.mem.byte (s.reg 3 + 12) = x 9
  b4 : get32 s.mem.byte (s.reg 3 + 16) = x 10
  b5 : get32 s.mem.byte (s.reg 3 + 20) = x 11

/-- **Word `k` of the product**: `prodBlock plus k` writes `prodEP plus k` of the words at word `k` of the result. -/
theorem prodBlock_mem (plus : Bool) (k : Nat) (hk : k < 6) (s : St) (x : Nat → UInt64) (I : Inp s x)
    (ho : plus = true → get32 s.mem.byte (s.reg 1 + cOf k) = x (12 + k)) :
    (run (prodBlock plus k) s).mem.byte = put32 s.mem.byte (s.reg 1 + cOf k) ((prodEP plus k).u x) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5⟩ := I
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases plus <;>
  first
  | (have o := ho rfl
     simp only [cOf, UInt64.add_zero] at o
     asm [prodBlock, prodEnd, prodEP, prodE, WE.m, WE.u, cOf, ld32, st32, mul_next, muli_next, modp_next, a0, a1, a2, a3, a4, a5,
       b0, b1, b2, b3, b4, b5, o]
     <;> rfl)
  | (asm [prodBlock, prodEnd, prodEP, prodE, WE.m, WE.u, cOf, ld32, st32, mul_next, muli_next, modp_next, a0, a1, a2, a3, a4, a5,
       b0, b1, b2, b3, b4, b5]
     <;> rfl)

theorem prodBlock_keeps (plus : Bool) (k : Nat) (hk : k < 6) (q : Reg) (hq : q ≠ 2 ∧ q ≠ 9) :
    (prodBlock plus k).all (fun i => i.dst != some q) = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases plus <;>
    simp [prodBlock, prodEnd, Insn.dst, ld32, st32, mul, modp, muli, add, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, hq.1.symm, hq.2.symm]

/-! ## The six words together -/

/-- The atoms of `productF`: the first factor's six words at `R2`, the second's at `R3`, what is at `R1`. -/
def prodAtoms (b : UInt64 → UInt8) (R1 R2 R3 : UInt64) (i : Nat) : UInt64 :=
  if i < 6 then get32 b (R2 + cOf i) else if i < 12 then get32 b (R3 + cOf (i - 6)) else if i < 18 then get32 b (R1 + cOf (i - 12)) else 0

theorem cOf_le (k : Nat) : (cOf k).toNat ≤ 20 := by
  unfold cOf; split <;> decide

theorem cOf_far (R : UInt64) (j k : Nat) (hj : j < 6) (hk : k < 6) (hne : j ≠ k) (i : UInt64) (hi : i < 4) :
    ¬ (R + cOf k + i - (R + cOf j) < 4) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | exact off_far R _ _ (by decide) i hi

/-- A byte outside the 24 at `R1` is none of the four of word `k`. -/
theorem out_far {R1 z c : UInt64} (hc : c.toNat ≤ 20) (hz : ¬ (z - R1 < 24)) : ¬ (z - (R1 + c) < 4) := by
  intro h
  apply hz
  have e : z - R1 = (z - (R1 + c)) + c := by grind
  have h' := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at h'
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  omega

/-- Between the words: `k` of them are made. -/
structure Mid (plus : Bool) (s : St) (x : Nat → UInt64) (k : Nat) (t : St) : Prop where
  inp : Inp t x
  r1 : t.reg 1 = s.reg 1
  r3 : t.reg 3 = s.reg 3
  fp : t.reg 10 = s.reg 10
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr
  old : ∀ j, k ≤ j → j < 6 → get32 t.mem.byte (s.reg 1 + cOf j) = get32 s.mem.byte (s.reg 1 + cOf j)
  done : ∀ j, j < k → get32 t.mem.byte (s.reg 1 + cOf j) = (prodEP plus j).u x &&& 0xffffffff
  out : ∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z

theorem mid_step (plus : Bool) (s : St) (x : Nat → UInt64) (k : Nat) (hk : k < 6) (t : St)
    (hsep : ∀ z, z - s.reg 3 < 24 → ¬ (z - s.reg 1 < 24))
    (hx : plus = true → ∀ j, j < 6 → x (12 + j) = get32 s.mem.byte (s.reg 1 + cOf j))
    (M : Mid plus s x k t) : Mid plus s x (k + 1) (run (prodBlock plus k) t) := by
  have hm := prodBlock_mem plus k hk t x M.inp (fun hp => by rw [M.r1, M.old k (Nat.le_refl _) hk, hx hp k hk])
  rw [M.r1] at hm
  have keep (q : Reg) (hq : q ≠ 2 ∧ q ≠ 9) : (run (prodBlock plus k) t).reg q = t.reg q :=
    run_reg q _ t (prodBlock_keeps plus k hk q hq)
  have bfar (c' : UInt64) (hc' : c'.toNat ≤ 20) :
      get32 (run (prodBlock plus k) t).mem.byte (s.reg 3 + c') = get32 t.mem.byte (s.reg 3 + c') := by
    rw [hm]; exact get32_put32_far (apart_far hsep (cOf_le k) hc')
  obtain ⟨a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5⟩ := M.inp
  have r3' : (run (prodBlock plus k) t).reg 3 = s.reg 3 := (keep 3 ⟨by decide, by decide⟩).trans M.r3
  refine ⟨⟨(keep 0 ⟨by decide, by decide⟩).trans a0, (keep 4 ⟨by decide, by decide⟩).trans a1,
    (keep 5 ⟨by decide, by decide⟩).trans a2, (keep 6 ⟨by decide, by decide⟩).trans a3,
    (keep 7 ⟨by decide, by decide⟩).trans a4, (keep 8 ⟨by decide, by decide⟩).trans a5, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (keep 1 ⟨by decide, by decide⟩).trans M.r1, r3', (keep 10 ⟨by decide, by decide⟩).trans M.fp,
    (run_rd _ t).trans M.rd, (run_wr _ t).trans M.wr, ?_, ?_, ?_⟩
  · have e := bfar 0 (by decide)
    simp only [UInt64.add_zero] at e
    rw [r3', e, ← M.r3, b0]
  · rw [r3', bfar 4 (by decide), ← M.r3, b1]
  · rw [r3', bfar 8 (by decide), ← M.r3, b2]
  · rw [r3', bfar 12 (by decide), ← M.r3, b3]
  · rw [r3', bfar 16 (by decide), ← M.r3, b4]
  · rw [r3', bfar 20 (by decide), ← M.r3, b5]
  · intro j hj hj6
    rw [hm, get32_put32_far (cOf_far (s.reg 1) k j hk hj6 (by omega))]
    exact M.old j (by omega) hj6
  · intro j hj
    rw [hm]
    by_cases e : j = k
    · subst e; exact get32_put32 _ _ _
    · rw [get32_put32_far (cOf_far (s.reg 1) k j hk (by omega) (Ne.symm e))]
      exact M.done j (by omega)
  · intro z hz
    rw [hm, put32_apart _ (out_far (cOf_le k) hz)]
    exact M.out z hz

theorem mid_start (plus : Bool) (s : St) :
    Mid plus s (prodAtoms s.mem.byte (s.reg 1) (s.reg 2) (s.reg 3)) 0 (run prodLoads s) := by
  have m : (run prodLoads s).mem = s.mem := by asm [prodLoads, ld32]
  have g (q : Reg) (hq : q ≠ 0 ∧ q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 8) : (run prodLoads s).reg q = s.reg q :=
    run_reg q _ s (by simp [prodLoads, Insn.dst, ld32, r0, r2, r4, r5, r6, r7, r8, hq.1.symm, hq.2.1.symm, hq.2.2.1.symm,
      hq.2.2.2.1.symm, hq.2.2.2.2.1.symm, hq.2.2.2.2.2.symm])
  have r3 := g 3 (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g 1 (by decide), r3, g 10 (by decide), by rw [m], by rw [m],
    fun j _ _ => by rw [m], fun j hj => absurd hj (Nat.not_lt_zero _), fun z _ => by rw [m]⟩
  all_goals simp (config := { decide := true }) only [prodAtoms, cOf, UInt64.add_zero]
  all_goals first
    | (asm [prodLoads, ld32]; done)
    | (rw [m, r3])

/-- The value `prodBlock` writes, in whole numbers: the expression with its atoms' values. -/
theorem prodEP_val (plus : Bool) (k : Nat) (hk : k < 6) (x : Nat → UInt64)
    (hx : ∀ i, i < (if plus then 18 else 12) → (x i).toNat < 2013265921) :
    ((prodEP plus k).u x &&& 0xffffffff).toNat = (prodEP plus k).flat.n (fun i => (x i).toNat) % 2013265921 := by
  have ok : (prodEP plus k).ok (if plus then 18 else 12) = true := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases plus <;> decide
  obtain ⟨e, _⟩ := WE.sound _ x hx _ ok
  have top : ∃ a, prodEP plus k = .md a := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases plus <;> exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := top
  have lt : ((prodEP plus k).u x).toNat < 2013265921 := by
    rw [e, ha]; exact Nat.mod_lt _ (by decide)
  rw [and_low _ (by omega), e, ← WE.n_flat, ha]
  simp only [WE.n, Nat.mod_mod]

/-- What `productF plus` leaves at `R1`: word `k` is `prodEP plus k` of the words at `R2`, `R3` and `R1`, and nothing else
is changed. -/
theorem productF_run {fs : List Code} {d : Nat} {plus : Bool} {s t : St} {n : Nat} (h : Exec fs d (productF plus) s n t)
    (hsep : ∀ z, z - s.reg 3 < 24 → ¬ (z - s.reg 1 < 24)) :
    n = (if plus then 145 else 133) ∧
    (∀ k, k < 6 → get32 t.mem.byte (s.reg 1 + cOf k) =
      (prodEP plus k).u (prodAtoms s.mem.byte (s.reg 1) (s.reg 2) (s.reg 3)) &&& 0xffffffff) ∧
    (∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z) ∧
    t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧ t.reg 1 = s.reg 1 ∧ t.reg 3 = s.reg 3 ∧ t.reg 10 = s.reg 10 := by
  rw [productF_eq] at h
  obtain ⟨hn, ht⟩ := exec_ops h (fun k e => by have := congrArg List.length e; cases plus <;> simp [prodLoads, prodBlock, prodEnd] at this)
  have hx : plus = true → ∀ j, j < 6 →
      prodAtoms s.mem.byte (s.reg 1) (s.reg 2) (s.reg 3) (12 + j) = get32 s.mem.byte (s.reg 1 + cOf j) := by
    intro _ j hj
    simp only [prodAtoms, show ¬ 12 + j < 6 by omega, show ¬ 12 + j < 12 by omega, show 12 + j < 18 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have M := mid_step plus s _ 5 (by decide) _ hsep hx (mid_step plus s _ 4 (by decide) _ hsep hx
    (mid_step plus s _ 3 (by decide) _ hsep hx (mid_step plus s _ 2 (by decide) _ hsep hx
    (mid_step plus s _ 1 (by decide) _ hsep hx (mid_step plus s _ 0 (by decide) _ hsep hx (mid_start plus s))))))
  simp only [run_append] at ht
  rw [← ht] at M
  refine ⟨by rw [hn]; cases plus <;> rfl, fun k hk => M.done k hk, M.out, M.rd, M.wr, M.r1, M.r3, M.fp⟩

end SolanaLift.LastProof
