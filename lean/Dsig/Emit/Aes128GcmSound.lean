import Dsig.Emit.Aes128GcmDescriptor
import Dsig.Ir.IntReflect

/-! # Soundness of the AES-128-GCM descriptor -/

namespace Dsig.Emit.Aes128Gcm

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## Bits and bytes -/

/-- A bit as an integer. -/
def bi (b : Bool) : Int := (b.toNat : Int)

theorem bi_cases (b : Bool) : bi b = 0 ∨ bi b = 1 := by cases b <;> decide

theorem bi_inj {a b : Bool} (h : bi a = bi b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

theorem eq_bi {z : Int} (h : z = 0 ∨ z = 1) : z = bi (decide (z = 1)) := by
  rcases h with h | h <;> subst h <;> decide

def xorAll : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorAll bs

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

theorem byteVal_eq (f : Nat → Bool) :
    byteVal f = (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat +
      16 * (f 4).toNat + 32 * (f 5).toNat + 64 * (f 6).toNat + 128 * (f 7).toNat := by
  simp only [byteVal, range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem byteVal_lt (f : Nat → Bool) : byteVal f < 256 := by
  rw [byteVal_eq]
  have h := fun t => Bool.toNat_le (f t)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  omega

theorem testBit_byteVal (f : Nat → Bool) (t : Nat) (ht : t < 8) : (byteVal f).testBit t = f t := by
  rw [byteVal_eq]
  have key : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
      ∀ t < 8, (x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat + 16 * x4.toNat +
        32 * x5.toNat + 64 * x6.toNat + 128 * x7.toNat).testBit t =
        [x0, x1, x2, x3, x4, x5, x6, x7].getD t false := by decide +kernel
  rw [key (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) t ht]
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem byteVal_testBit : ∀ x < 256, byteVal x.testBit = x := by decide +kernel

/-- The weighted sum of eight integers. -/
def byteZ (z : Nat → Int) : Int :=
  z 0 + 2 * z 1 + 4 * z 2 + 8 * z 3 + 16 * z 4 + 32 * z 5 + 64 * z 6 + 128 * z 7

theorem byteZ_bi (f : Nat → Bool) : byteZ (fun t => bi (f t)) = (byteVal f : Int) := by
  simp only [byteZ, bi, byteVal_eq]
  omega

theorem byteZ_congr {z z' : Nat → Int} (h : ∀ t < 8, z t = z' t) : byteZ z = byteZ z' := by
  simp only [byteZ, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Bits that pack to the byte `x` are the bits of `x`. -/
theorem bits_of_byte {z : Nat → Int} {x : Nat} (hz : ∀ t < 8, z t = 0 ∨ z t = 1) (hx : x < 256)
    (h : byteZ z = (x : Int)) : ∀ t < 8, z t = bi (x.testBit t) := by
  have e : byteZ z = byteZ (fun t => bi (decide (z t = 1))) := byteZ_congr fun t ht => eq_bi (hz t ht)
  rw [e, byteZ_bi] at h
  have hx' : byteVal (fun t => decide (z t = 1)) = x := Int.ofNat.inj h
  intro t ht
  rw [eq_bi (hz t ht), ← hx', testBit_byteVal _ t ht]

theorem byte_of_bits {z : Nat → Int} {f : Nat → Bool} (hz : ∀ t < 8, z t = bi (f t)) :
    byteZ z = (byteVal f : Int) := by
  rw [byteZ_congr hz, byteZ_bi]

/-! ## Integer evaluation of the expression helpers -/

section Eval

variable (env : String → Int)

theorem evalZ_bitE (w : String) (n : Nat) : evalZ env (bitE w n) = env (bitCol w n) := by
  simp only [bitE, evalZ]

theorem evalZ_byteE (w : String) (n : Nat) : evalZ env (byteE w n) = env (bitCol w n) := by
  simp only [byteE, evalZ]

theorem evalZ_sgnE (e : EmitExpr) : evalZ env (sgnE e) = 1 - 2 * evalZ env e := by
  simp only [sgnE, evalZ, evalZMul]
  omega

theorem evalZ_sel (s : String) (e : EmitExpr) : evalZ env (sel s e) = env s * evalZ env e := by
  simp only [sel, evalZ, evalZMul, Int.mul_one]

theorem evalZ_xor2E {x y : EmitExpr} {a b : Bool} (hx : evalZ env x = bi a) (hy : evalZ env y = bi b) :
    evalZ env (xor2E x y) = bi (a ^^ b) := by
  simp only [xor2E, evalZ, evalZAdd, evalZMul, hx, hy]
  cases a <;> cases b <;> decide

theorem evalZ_and {x y : EmitExpr} {a b : Bool} (hx : evalZ env x = bi a) (hy : evalZ env y = bi b) :
    evalZ env (.mul [x, y]) = bi (a && b) := by
  simp only [evalZ, evalZMul, hx, hy]
  cases a <;> cases b <;> decide

theorem evalZ_byteLE (f : Nat → EmitExpr) :
    evalZ env (byteLE f) = byteZ fun t => evalZ env (f t) := by
  simp only [byteLE, range8, List.map_cons, List.map_nil, scaled, evalZ, evalZAdd, evalZMul, byteZ]
  simp
  omega

theorem evalZ_prodE (xs : List EmitExpr) : evalZ env (prodE xs) = evalZMul env xs := by
  unfold prodE
  split
  · simp only [evalZMul, Int.mul_one]
  · simp only [evalZ]

theorem evalZMul_sgn : ∀ l : List (EmitExpr × Bool), (∀ p ∈ l, evalZ env p.1 = bi p.2) →
    evalZMul env ((l.map (·.1)).map sgnE) = 1 - 2 * bi (xorAll (l.map (·.2)))
  | [], _ => by decide
  | p :: l, h => by
    have ih := evalZMul_sgn l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    simp only [List.map_cons, evalZMul, evalZ_sgnE, ih, hp, xorAll]
    cases p.2 <;> cases xorAll (l.map (·.2)) <;> decide

/-- A satisfied XOR gate whose inputs are bits forces its output. -/
theorem xorEq_sound {out : EmitExpr} (l : List (EmitExpr × Bool))
    (hl : ∀ p ∈ l, evalZ env p.1 = bi p.2)
    (h0 : 0 ≤ evalZ env out) (h1 : evalZ env out < 2287828610704211969)
    (h : evalZ env (xorEq out (l.map (·.1))) % (p61 : Int) = 0) :
    evalZ env out = bi (xorAll (l.map (·.2))) := by
  rw [p61_cast] at h
  simp only [xorEq, evalZ, evalZ_prodE, evalZ_sgnE, evalZMul_sgn env l hl] at h
  rcases bi_cases (xorAll (l.map (·.2))) with e | e <;> rw [e] at h ⊢ <;> omega

theorem sel_xorEq_sound {s : String} {out : EmitExpr} (l : List (EmitExpr × Bool))
    (hs : env s = 1) (hl : ∀ p ∈ l, evalZ env p.1 = bi p.2)
    (h0 : 0 ≤ evalZ env out) (h1 : evalZ env out < 2287828610704211969)
    (h : evalZ env (sel s (xorEq out (l.map (·.1)))) % (p61 : Int) = 0) :
    evalZ env out = bi (xorAll (l.map (·.2))) := by
  rw [evalZ_sel, hs, Int.one_mul] at h
  exact xorEq_sound env l hl h0 h1 h

end Eval

/-! ## Reading the tables -/

section Tables

variable (m : Nat) (pub w : TableAssignment)

/-- Row `r` of `aes` over the integers. -/
abbrev za (r : Nat) (c : String) : Int := rowZ (d := aes128GcmDescriptor m) pub w aesTable r c
/-- Row `r` of `sbox`. -/
abbrev zs (r : Nat) (c : String) : Int := rowZ (d := aes128GcmDescriptor m) pub w sbTable r c
/-- Row `r` of `gh`. -/
abbrev zg (r : Nat) (c : String) : Int := rowZ (d := aes128GcmDescriptor m) pub w (ghTable m) r c

theorem find_aes : (aes128GcmDescriptor m).tables.find? (fun t => t.name == "aes") = some aesTable := rfl
theorem find_sb : (aes128GcmDescriptor m).tables.find? (fun t => t.name == "sbox") = some sbTable := rfl
theorem find_gh : (aes128GcmDescriptor m).tables.find? (fun t => t.name == "gh") = some (ghTable m) := rfl

theorem rowZ_of_eq {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable} {r : Nat}
    {c : String} {n : Nat} (h : evalEmitColAt (d := d) pub w t r c = Fp61.ofNat n) (hn : n < p61) :
    rowZ (d := d) pub w t r c = (n : Int) := by
  unfold rowZ
  rw [h]
  show ((n % p61 : Nat) : Int) = _
  rw [Nat.mod_eq_of_lt hn]

theorem mask_get (T : Nat) (p : Nat → Bool) (r : Nat) (hr : r < T) :
    (mask T p)[r]?.getD 0 = if p r then 1 else 0 := by
  simp [mask, hr]

theorem za_idx (r : Nat) (hr : r < 16) : za m pub w r "idx" = (r : Int) :=
  rowZ_of_eq (t := aesTable) (c := "idx") rfl (Nat.lt_trans hr (by decide))

theorem za_rnd (r : Nat) (hr : r < 16) :
    za m pub w r "rnd" = ((if (decide (1 ≤ r) && decide (r ≤ 10)) then 1 else 0 : Nat) : Int) := by
  refine rowZ_of_eq (t := aesTable) (c := "rnd") (n := if (decide (1 ≤ r) && decide (r ≤ 10)) then 1 else 0)
    ?_ (by split <;> decide)
  rw [← mask_get 16 (fun r => decide (1 ≤ r) && decide (r ≤ 10)) r hr]
  rfl

theorem za_mc (r : Nat) (hr : r < 16) :
    za m pub w r "mc" = ((if (decide (1 ≤ r) && decide (r ≤ 9)) then 1 else 0 : Nat) : Int) := by
  refine rowZ_of_eq (t := aesTable) (c := "mc") (n := if (decide (1 ≤ r) && decide (r ≤ 9)) then 1 else 0)
    ?_ (by split <;> decide)
  rw [← mask_get 16 (fun r => decide (1 ≤ r) && decide (r ≤ 9)) r hr]
  rfl

theorem za_fr : za m pub w 10 "fr" = 1 := rowZ_of_eq (t := aesTable) (c := "fr") (n := 1) rfl (by decide)
theorem za_r0 : za m pub w 0 "r0" = 1 := rowZ_of_eq (t := aesTable) (c := "r0") (n := 1) rfl (by decide)
theorem za_fin : za m pub w 11 "fin" = 1 := rowZ_of_eq (t := aesTable) (c := "fin") (n := 1) rfl (by decide)

end Tables

end Dsig.Emit.Aes128Gcm
