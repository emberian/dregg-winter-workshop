import SolanaLift.Path.LowerWord

/-!
# Products by a constant as shifts and additions

`mulOpW n x y ak bk` lowers the low `n` bits of `x * y` (`n = 64` for `mul64`, `n = 32` for
`mul32`). When an operand is a constant `c` (`ak`, `bk`: the left and right operands' constants),
the product is the other operand shifted by the positions of the signed digits of `c` and added
or subtracted (`mulDigits`: the non-adjacent form of `c mod 2 ^ n`, so a run of ones `2^a - 2^b`
is one subtraction); shifts of a form of bare words are wiring, so the product costs one carry
word and one carry row per digit after the first positive one, and no multiplication row:

| constant                 | words | AND rows | multiplication rows |
|--------------------------|-------|----------|---------------------|
| `0`                      | 0     | 0        | 0                   |
| `2 ^ a` (`1` included)   | 0     | 0        | 0                   |
| `k` signed digits        | k - 1 | k - 1    | 0                   |
| no positive digit        | k     | k        | 0                   |
| otherwise (`mulL`)       | 2 (+1 for a constant operand) | 0 (+1) | 1 |

plus one committed word (and its row) when the shifted operand has a term that is not a bare
word (`baseW`). The digits are used when they cost less than the multiplication row
(`shiftsPay`, with the prices in its doc): for every constant of at most 30 digits.

`mulOpW_sound`: for every witness of the emitted rows, every operand value and every constant,
the result's low `n` bits are the product's (`mulDigits_val`: the digits' value is `c` modulo
`2 ^ n`). Its completeness, `mulOpW_comp`, is in `SolanaLift.Path.Complete`.

The high word of a product (`uhmul`) keeps the multiplication row: the slot's census found no
`uhmul` or `shmul` with a constant operand (`solana-lift-rewrite-census`).
-/

namespace SolanaLift.Path
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Signed digits -/

/-- The non-adjacent form of `x * 2 ^ i`: signed digits `(s, positive)`, lowest first, no two
at adjacent positions. -/
def nafFrom (i x : Nat) : List (Nat × Bool) :=
  if x = 0 then []
  else if x % 2 = 0 then nafFrom (i + 1) (x / 2)
  else if x % 4 = 1 then (i, true) :: nafFrom (i + 1) (x / 2)
  else (i, false) :: nafFrom (i + 1) (x / 2 + 1)
termination_by x
decreasing_by all_goals omega

/-- The value of one signed digit `(s, positive)`: `± 2 ^ s` modulo `2 ^ 64`. -/
def digitVal (d : Nat × Bool) : BitVec 64 :=
  if d.2 then BitVec.twoPow 64 d.1 else -BitVec.twoPow 64 d.1

/-- `v` with the sign of a digit: `v` when `p`, else `-v`. -/
def digitVal' (p : Bool) (v : BitVec 64) : BitVec 64 := if p then v else -v

/-- The value of a list of signed digits modulo `2 ^ 64`. -/
def digitsVal : List (Nat × Bool) → BitVec 64
  | [] => 0#64
  | d :: ds => digitVal d + digitsVal ds

theorem twoPow_ofNat (s : Nat) : BitVec.twoPow 64 s = BitVec.ofNat 64 (2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

theorem digitsVal_nafFrom : ∀ (x i : Nat), digitsVal (nafFrom i x) = BitVec.ofNat 64 (x * 2 ^ i) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro i
    rw [nafFrom]
    by_cases h0 : x = 0
    · subst h0; simp [digitsVal]
    simp only [h0, ↓reduceIte]
    by_cases h2 : x % 2 = 0
    · simp only [h2, ↓reduceIte]
      rw [ih (x / 2) (by omega)]
      obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q := ⟨x / 2, by omega⟩
      rw [show 2 * q / 2 = q by omega, Nat.pow_succ]
      congr 1; ac_rfl
    simp only [h2, ↓reduceIte]
    by_cases h4 : x % 4 = 1
    · simp only [h4, ↓reduceIte]
      rw [digitsVal, ih (x / 2) (by omega)]
      obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q + 1 := ⟨x / 4, by omega⟩
      rw [show (4 * q + 1) / 2 = 2 * q by omega]
      simp only [digitVal, ↓reduceIte]
      rw [twoPow_ofNat, ← BitVec.ofNat_add, Nat.pow_succ]
      congr 1
      rw [Nat.mul_comm (2 ^ i) 2, ← Nat.mul_assoc, Nat.add_comm (2 ^ i), ← Nat.succ_mul]
      congr 1; omega
    · simp only [h4, ↓reduceIte]
      rw [digitsVal, ih (x / 2 + 1) (by omega)]
      obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q + 3 := ⟨x / 4, by omega⟩
      rw [show (4 * q + 3) / 2 + 1 = 2 * q + 2 by omega]
      simp only [digitVal, Bool.false_eq_true, ↓reduceIte]
      rw [twoPow_ofNat, Nat.pow_succ,
        show (2 * q + 2) * (2 ^ i * 2) = (4 * q + 3) * 2 ^ i + 2 ^ i by
          rw [Nat.mul_comm (2 ^ i) 2, ← Nat.mul_assoc, ← Nat.succ_mul]
          congr 1; omega,
        BitVec.ofNat_add, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

theorem digitsVal_append (l₁ l₂ : List (Nat × Bool)) :
    digitsVal (l₁ ++ l₂) = digitsVal l₁ + digitsVal l₂ := by
  induction l₁ with
  | nil => simp [digitsVal, BitVec.zero_add]
  | cons d l ih => rw [List.cons_append, digitsVal, digitsVal, ih, BitVec.add_assoc]

theorem digitsVal_split (ds : List (Nat × Bool)) :
    digitsVal (ds.filter (·.2) ++ ds.filter (!·.2)) = digitsVal ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [digitsVal_append] at ih ⊢
    cases hd : d.2
    · rw [List.filter_cons_of_neg (by simp [hd]), List.filter_cons_of_pos (by simp [hd]), digitsVal,
        digitsVal, ← ih, ← BitVec.add_assoc, BitVec.add_comm (digitsVal _) (digitVal d),
        BitVec.add_assoc]
    · rw [List.filter_cons_of_pos (by simp [hd]), List.filter_cons_of_neg (by simp [hd]), digitsVal,
        digitsVal, ← ih, BitVec.add_assoc]

/-- A digit at position `s ≥ n` is `0` in the low `n` bits. -/
theorem digitVal_high (d : Nat × Bool) (n : Nat) (hn : n ≤ 64) (hs : n ≤ d.1) :
    (digitVal d).setWidth n = 0#n := by
  have hT : (BitVec.twoPow 64 d.1).setWidth n = 0#n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_twoPow, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hs)
  unfold digitVal
  split
  · exact hT
  · rw [BitVec.neg_eq_neg_one_mul, BitVec.setWidth_mul _ _ hn, hT, BitVec.mul_zero]

theorem digitsVal_filter (n : Nat) (hn : n ≤ 64) (ds : List (Nat × Bool)) :
    (digitsVal (ds.filter (·.1 < n))).setWidth n = (digitsVal ds).setWidth n := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d.1 < n
    · rw [List.filter_cons_of_pos (by simpa using hd), digitsVal, digitsVal,
        BitVec.setWidth_add _ _ hn, BitVec.setWidth_add _ _ hn, ih]
    · rw [List.filter_cons_of_neg (by simpa using hd), ih, digitsVal, BitVec.setWidth_add _ _ hn,
        digitVal_high d n hn (by omega), BitVec.zero_add]

/-- The signed digits `x * c` is built from, for the low `n` bits of the product: the
non-adjacent form of `c mod 2 ^ n` without its digits at `n` and above, positive digits first. -/
def mulDigits (n : Nat) (c : UInt64) : List (Nat × Bool) :=
  let ds := (nafFrom 0 (c.toNat % 2 ^ n)).filter (·.1 < n)
  ds.filter (·.2) ++ ds.filter (!·.2)

theorem mulDigits_val (n : Nat) (hn : n ≤ 64) (c : UInt64) :
    (digitsVal (mulDigits n c)).setWidth n = c.toBitVec.setWidth n := by
  rw [mulDigits, digitsVal_split, digitsVal_filter n hn, digitsVal_nafFrom, Nat.pow_zero,
    Nat.mul_one]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn), Nat.mod_mod, UInt64.toNat_toBitVec]

theorem mulDigits_lt (n : Nat) (c : UInt64) : ∀ d ∈ mulDigits n c, d.1 < n := by
  intro d hd
  simp only [mulDigits, List.mem_append, List.mem_filter] at hd
  rcases hd with h | h
  · simpa using h.1.2
  · simpa using h.1.2

/-! ## The gadget -/

/-- `x` with every term a bare word: `x` itself when it is, else one committed word. -/
def bareW (x : SlabLin) : SlabM SlabLin :=
  if idTerms x then pure x else do
    let i ← asWordW x
    return SlabLin.word i

/-- `x <<< s`: `x` itself for `s = 0`. -/
def shlW (s : Nat) (x : SlabLin) : SlabM SlabLin :=
  if s = 0 then pure x else shiftW (.sll (UInt8.ofNat s)) x

/-- `acc + t` when `p`, else `acc - t`: one carry row. -/
def addSubW (p : Bool) (acc t : SlabLin) : SlabM SlabLin :=
  if p then add64 acc t else sub64 acc t

/-- `acc` plus `x` times the digits: one carry row per digit. -/
def accDigits (x acc : SlabLin) : List (Nat × Bool) → SlabM SlabLin
  | [] => pure acc
  | (s, p) :: ds => shlW s x >>= fun t => addSubW p acc t >>= fun a => accDigits x a ds

/-- `t` when `p`, else `-t` (one carry row). -/
def signW (p : Bool) (t : SlabLin) : SlabM SlabLin :=
  if p then pure t else sub64 SlabLin.zero t

/-- `x` times the digits: the first digit is wiring when positive. -/
def sumDigits (x : SlabLin) : List (Nat × Bool) → SlabM SlabLin
  | [] => pure SlabLin.zero
  | (s, p) :: ds => shlW s x >>= fun t => signW p t >>= fun a => accDigits x a ds

/-- `x` as the base of shifts by the digits `ds`: made of bare words first when a digit shifts it
(`shiftW` would otherwise commit a word for each shift). -/
def baseW (ds : List (Nat × Bool)) (x : SlabLin) : SlabM SlabLin :=
  if ds.any (·.1 != 0) then bareW x else pure x

/-- `x` times the digits `ds`, by shifts of `x` and additions. -/
def mulDigitsW (x : SlabLin) (ds : List (Nat × Bool)) : SlabM SlabLin :=
  baseW ds x >>= fun b => sumDigits b ds

/-- **When shifts and additions replace a multiplication row**, by the prices of one core in tenths
of a microsecond: an AND row 3, a committed word 4, a 64x64 multiplication row 196. A product by a
constant as one multiplication row (`mulL`) costs the row, its two product words and the
committed word of the constant (with its defining row): `196 + 2 * 4 + (4 + 3) = 211`. As `k`
signed digits it costs at most `k` additions or subtractions (one carry word and one carry row
each, `7`): `k - 1` when a digit is positive, one more for the negation when none is. The digits
are used when `7 k ≤ 211`, that is for every constant with at most 30 digits; the non-adjacent
form of a 64-bit constant has at most 32. -/
def shiftsPay (k : Nat) : Bool := 7 * k ≤ 196 + 2 * 4 + (4 + 3)

/-- The digits a multiplication by the constant `c` is lowered to, when they pay. -/
def constDigits (n : Nat) : Option UInt64 → Option (List (Nat × Bool))
  | some c => if shiftsPay (mulDigits n c).length then some (mulDigits n c) else none
  | none => none

/-- The low `n` bits of `x * y` (`n ≤ 64`; the 64-bit product's value for `n = 64`): `ak`, `bk` are
the operands' values when they are constants. A constant operand whose digits pay
(`constDigits`) is lowered as shifts and additions of the other operand, with no multiplication
row; otherwise one multiplication row (`mulL`). -/
def mulOpW (n : Nat) (x y : SlabLin) (ak bk : Option UInt64) : SlabM SlabLin :=
  match constDigits n bk, constDigits n ak with
  | some ds, _ => mulDigitsW x ds
  | none, some ds => mulDigitsW y ds
  | none, none => do let p ← mulL x y; return p.1

/-! ## Soundness -/

theorem bareW_sound (w : Nat → BitVec 64) (x : SlabLin) :
    SlabSound w (bareW x) (fun r => r.eval w = x.eval w) := by
  unfold bareW
  split
  · exact SlabSound.pure w _ rfl
  · apply (asWordW_sound w x).step; intro i hi
    exact SlabSound.pure w _ (by rw [eval_word, hi])

theorem shlW_sound (w : Nat → BitVec 64) (s : Nat) (hs : s < 64) (x : SlabLin) :
    SlabSound w (shlW s x) (fun r => r.eval w = x.eval w * BitVec.twoPow 64 s) := by
  unfold shlW
  split
  · rename_i h
    subst h
    exact SlabSound.pure w _ (by rw [BitVec.twoPow_zero, BitVec.mul_one])
  · exact (shiftW_sound w _ (sll_linear _) x).weaken fun r hr => by
      rw [hr, eval_sll' hs, BitVec.shiftLeft_eq_mul_twoPow]

theorem addSubW_sound (w : Nat → BitVec 64) (p : Bool) (acc t : SlabLin) :
    SlabSound w (addSubW p acc t) (fun r => r.eval w = acc.eval w + digitVal' p (t.eval w)) := by
  unfold addSubW digitVal'
  cases p
  · exact (sub64_sound w acc t).weaken fun r hr => by
      rw [hr, BitVec.sub_eq_add_neg]; rfl
  · exact add64_sound w acc t

theorem signW_sound (w : Nat → BitVec 64) (p : Bool) (t : SlabLin) :
    SlabSound w (signW p t) (fun r => r.eval w = digitVal' p (t.eval w)) := by
  unfold signW digitVal'
  cases p
  · exact (sub64_sound w SlabLin.zero t).weaken fun r hr => by
      rw [hr, eval_zero, BitVec.zero_sub]; rfl
  · exact SlabSound.pure w _ rfl

theorem digitVal'_mul (X : BitVec 64) (d : Nat × Bool) :
    digitVal' d.2 (X * BitVec.twoPow 64 d.1) = X * digitVal d := by
  unfold digitVal' digitVal
  cases d.2
  · exact (BitVec.mul_neg _ _).symm
  · rfl

theorem accDigits_sound (w : Nat → BitVec 64) (x : SlabLin) :
    ∀ (acc : SlabLin) (ds : List (Nat × Bool)), (∀ d ∈ ds, d.1 < 64) →
    SlabSound w (accDigits x acc ds) (fun r => r.eval w = acc.eval w + x.eval w * digitsVal ds)
  | acc, [], _ => SlabSound.pure w _ (by rw [digitsVal, BitVec.mul_zero, BitVec.add_zero])
  | acc, (s, p) :: ds, hds => by
    unfold accDigits
    apply (shlW_sound w s (hds _ List.mem_cons_self) x).step; intro t ht
    apply (addSubW_sound w p acc t).step; intro a ha
    refine (accDigits_sound w x a ds fun d hd => hds d (List.mem_cons_of_mem _ hd)).weaken
      fun r hr => ?_
    rw [hr, ha, ht, digitVal'_mul (x.eval w) (s, p), digitsVal, BitVec.mul_add, BitVec.add_assoc]

theorem sumDigits_sound (w : Nat → BitVec 64) (x : SlabLin) :
    ∀ (ds : List (Nat × Bool)), (∀ d ∈ ds, d.1 < 64) →
    SlabSound w (sumDigits x ds) (fun r => r.eval w = x.eval w * digitsVal ds)
  | [], _ => SlabSound.pure w _ (by rw [eval_zero, digitsVal, BitVec.mul_zero])
  | (s, p) :: ds, hds => by
    unfold sumDigits
    apply (shlW_sound w s (hds _ List.mem_cons_self) x).step; intro t ht
    apply (signW_sound w p t).step; intro a ha
    refine (accDigits_sound w x a ds fun d hd => hds d (List.mem_cons_of_mem _ hd)).weaken
      fun r hr => ?_
    rw [hr, ha, ht, digitVal'_mul (x.eval w) (s, p), digitsVal, BitVec.mul_add]

theorem baseW_sound (w : Nat → BitVec 64) (ds : List (Nat × Bool)) (x : SlabLin) :
    SlabSound w (baseW ds x) (fun r => r.eval w = x.eval w) := by
  unfold baseW
  split
  · exact bareW_sound w x
  · exact SlabSound.pure w _ rfl

theorem mulDigitsW_sound (w : Nat → BitVec 64) (x : SlabLin) (ds : List (Nat × Bool))
    (hds : ∀ d ∈ ds, d.1 < 64) :
    SlabSound w (mulDigitsW x ds) (fun r => r.eval w = x.eval w * digitsVal ds) := by
  unfold mulDigitsW
  apply (baseW_sound w ds x).step; intro b hb
  exact (sumDigits_sound w b ds hds).weaken fun r hr => by rw [hr, hb]

theorem constDigits_spec {n : Nat} {k : Option UInt64} {ds : List (Nat × Bool)}
    (h : constDigits n k = some ds) : ∃ c, k = some c ∧ ds = mulDigits n c := by
  cases k with
  | none => simp [constDigits] at h
  | some c =>
    simp only [constDigits] at h
    split at h
    · cases h; exact ⟨c, rfl, rfl⟩
    · cases h

/-- **A product lowered by `mulOpW` has the product's low `n` bits**, for every witness, every
operand value and every constant: when an operand is a constant `c` (`hak`, `hbk`: its form holds
`c`), shifts and additions of the other operand by the signed digits of `c` (`mulDigits_val`),
else the multiplication row. -/
theorem mulOpW_sound (w : Nat → BitVec 64) (n : Nat) (hn : n ≤ 64) (x y : SlabLin)
    (ak bk : Option UInt64) (hak : ∀ c, ak = some c → x.eval w = c.toBitVec)
    (hbk : ∀ c, bk = some c → y.eval w = c.toBitVec) :
    SlabSound w (mulOpW n x y ak bk)
      (fun r => (r.eval w).setWidth n = (x.eval w * y.eval w).setWidth n) := by
  unfold mulOpW
  split
  · rename_i ds _ h
    obtain ⟨c, hc, rfl⟩ := constDigits_spec h
    refine (mulDigitsW_sound w x _ fun d hd => Nat.lt_of_lt_of_le (mulDigits_lt n c d hd) hn).weaken
      fun r hr => ?_
    rw [hr, hbk c hc, BitVec.setWidth_mul _ _ hn, BitVec.setWidth_mul _ _ hn, mulDigits_val n hn]
  · rename_i ds _ h
    obtain ⟨c, hc, rfl⟩ := constDigits_spec h
    refine (mulDigitsW_sound w y _ fun d hd => Nat.lt_of_lt_of_le (mulDigits_lt n c d hd) hn).weaken
      fun r hr => ?_
    rw [hr, hak c hc, BitVec.setWidth_mul _ _ hn, BitVec.setWidth_mul _ _ hn, mulDigits_val n hn,
      BitVec.mul_comm]
  · apply (mulL_sound w x y).step; intro p ⟨hp, _⟩
    exact SlabSound.pure w _ (by rw [hp])

theorem mulOpW_sound64 (w : Nat → BitVec 64) (x y : SlabLin) (ak bk : Option UInt64)
    (hak : ∀ c, ak = some c → x.eval w = c.toBitVec)
    (hbk : ∀ c, bk = some c → y.eval w = c.toBitVec) :
    SlabSound w (mulOpW 64 x y ak bk) (fun r => r.eval w = x.eval w * y.eval w) :=
  (mulOpW_sound w 64 (Nat.le_refl _) x y ak bk hak hbk).weaken fun r hr => by
    simpa [BitVec.setWidth_eq] using hr

theorem bareW_noPub (x : SlabLin) : NoPub (bareW x) := by
  unfold bareW; split
  · exact NoPub.pure _
  · exact NoPub.bind (noPub_asWordW x) fun _ => NoPub.pure _

theorem shlW_noPub (s : Nat) (x : SlabLin) : NoPub (shlW s x) := by
  unfold shlW; split
  · exact NoPub.pure _
  · exact shiftW_noPub _ _

theorem accDigits_noPub (x : SlabLin) :
    ∀ (acc : SlabLin) (ds : List (Nat × Bool)), NoPub (accDigits x acc ds)
  | _, [] => NoPub.pure _
  | acc, (s, p) :: ds => by
    unfold accDigits
    refine NoPub.bind (shlW_noPub s x) fun t => NoPub.bind ?_ fun a => accDigits_noPub x a ds
    unfold addSubW; split
    · exact add64_noPub _ _
    · exact sub64_noPub _ _

theorem sumDigits_noPub (x : SlabLin) : ∀ (ds : List (Nat × Bool)), NoPub (sumDigits x ds)
  | [] => NoPub.pure _
  | (s, p) :: ds => by
    unfold sumDigits
    refine NoPub.bind (shlW_noPub s x) fun t => NoPub.bind ?_ fun a => accDigits_noPub x a ds
    unfold signW; split
    · exact NoPub.pure _
    · exact sub64_noPub _ _

theorem mulDigitsW_noPub (x : SlabLin) (ds : List (Nat × Bool)) : NoPub (mulDigitsW x ds) := by
  unfold mulDigitsW
  refine NoPub.bind ?_ fun b => sumDigits_noPub b ds
  unfold baseW; split
  · exact bareW_noPub x
  · exact NoPub.pure _

theorem mulOpW_noPub (n : Nat) (x y : SlabLin) (ak bk : Option UInt64) :
    NoPub (mulOpW n x y ak bk) := by
  unfold mulOpW
  split
  · exact mulDigitsW_noPub _ _
  · exact mulDigitsW_noPub _ _
  · exact NoPub.bind (mulL_noPub _ _) fun _ => NoPub.pure _

#guard mulDigits 64 9 == [(0, true), (3, true)]
#guard mulDigits 64 0 == []
#guard (mulDigits 64 0xc6).length == 4
#guard (mulDigits 64 0x8d3dcb09).length == 12
#guard mulDigits 32 0xFFFFFFFF == [(0, false)]

end SolanaLift.Path
